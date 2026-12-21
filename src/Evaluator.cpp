#include "Evaluator.h"
#include "Analyzer.h"
#include "Exception.h"

#include <ostream>
#include <stdexcept>
#include <utility>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <string>

namespace {
    /*
    [[noreturn]] void evaluation_not_implemented()
    {
        throw std::logic_error("TODO Evaluation: evaluator is not implemented");
    } */
    using namespace Datum_Utility;
    using namespace Evaluator;

    [[noreturn]] void wrong_args(const std::string& name)
    {
        throw SchemeException::Evaluator_Error("Wrong number of arguments for " + name);
    }

    [[noreturn]] void type_error(const std::string& msg)
    {
        throw SchemeException::Unexpected_Type(msg);
    }

    bool is_false(const Datum& d)
    {
        if (d.getType() != Datum_Type::D_Boolean) {
            return false;
        }
        return !std::static_pointer_cast<BooleanDatum>(d.base)->value;
    }

    struct Number {
        long long num;
        long long den;
    };

    Number to_number(const Datum& d)
    {
        if (d.getType() == Datum_Type::D_Integer) {
            auto v = std::static_pointer_cast<IntegerDatum>(d.base)->value;
            return {v, 1};
        }
        if (d.getType() == Datum_Type::D_Rational) {
            auto p = std::static_pointer_cast<RationalNumberDatum>(d.base)->value;
            return {p.first, p.second};
        }
        type_error("Expected number");
    }

    Number normalize(long long num, long long den)
    {
        if (den == 0) {
            throw SchemeException::Evaluator_Error("Division by zero");
        }
        if (den < 0) {
            num = -num; den = -den;
        }

        long long g = std::gcd(num < 0 ? -num : num, den);
        if (g == 0) {
            g = 1;
        }

        return {num / g, den / g};
    }

    Datum from_number(Number n)
    {
        n = normalize(n.num, n.den);
        if (n.num < INT32_MIN || n.num > INT32_MAX || n.den > INT32_MAX) {
            throw SchemeException::Evaluator_Error("Number out of range");
        }
        if (n.den == 1) {
            return Datum(std::make_shared<IntegerDatum>(static_cast<int>(n.num)));
        }

        return Datum(std::make_shared<RationalNumberDatum>(std::pair<int, int>(static_cast<int>(n.num), static_cast<int>(n.den))));
    }

    bool equal_datum(const Datum& a, const Datum& b)
    {
        const bool a_is_number = ( a.getType() == Datum_Type::D_Integer || a.getType() == Datum_Type::D_Rational );
        const bool b_is_number = ( b.getType() == Datum_Type::D_Integer || b.getType() == Datum_Type::D_Rational );

        if (a_is_number && b_is_number) {
            Number na = to_number(a);
            Number nb = to_number(b);
            return na.num * nb.den == nb.num * na.den;
        }

        if (a.getType() != b.getType()) {
            return false;
        }

        switch (a.getType()) {
        case Datum_Type::D_Boolean:
            return std::static_pointer_cast<BooleanDatum>(a.base)->value ==
                   std::static_pointer_cast<BooleanDatum>(b.base)->value;
        case Datum_Type::D_Integer:
            return std::static_pointer_cast<IntegerDatum>(a.base)->value ==
                   std::static_pointer_cast<IntegerDatum>(b.base)->value;
        case Datum_Type::D_Rational: {
            Number na = to_number(a);
            Number nb = to_number(b);
            return na.num * nb.den == nb.num * na.den;
        }
        case Datum_Type::D_Character:
            return std::static_pointer_cast<CharacterDatum>(a.base)->value ==
                   std::static_pointer_cast<CharacterDatum>(b.base)->value;
        case Datum_Type::D_String:
            return std::static_pointer_cast<StringDatum>(a.base)->value ==
                   std::static_pointer_cast<StringDatum>(b.base)->value;
        case Datum_Type::D_Symbol:
            return std::static_pointer_cast<SymbolDatum>(a.base)->value ==
                   std::static_pointer_cast<SymbolDatum>(b.base)->value;
        case Datum_Type::D_NIL:
            return true;
        case Datum_Type::D_Pair: {
            auto pa = std::static_pointer_cast<PairDatum>(a.base)->value;
            auto pb = std::static_pointer_cast<PairDatum>(b.base)->value;
            return equal_datum(pa.first, pb.first) && equal_datum(pa.second, pb.second);
        }
        default:
            return a.base == b.base;
        }
    }

    bool is_proper_list(const Datum& d)
    {
        Datum cur = d;
        while (cur.getType() == Datum_Type::D_Pair) {
            cur = std::static_pointer_cast<PairDatum>(cur.base)->value.second;
        }

        return cur.getType() == Datum_Type::D_NIL;
    }

    void check_arity(const std::vector<Datum>& args, size_t n, const std::string& name)
    {
        if (args.size() != n) {
            wrong_args(name);
        }
    }

    void check_number(const Datum& d)
    {
        if (d.getType() != Datum_Type::D_Integer && d.getType() != Datum_Type::D_Rational) {
            type_error("Expected number");
        }
    }
}

namespace Evaluator {
    EvalResult::EvalResult(Datum value) : result(std::move(value)) {}
    EvalResult::EvalResult(TailCall call) : result(std::move(call)) {}
    EvalResult EvalResult::tail_call(Datum procedure, std::vector<Datum> arguments,
                                     std::shared_ptr<Env> environment)
    {
        return TailCall{std::move(procedure), std::move(arguments), std::move(environment)};
    }

    ProcedureDatum::ProcedureDatum(Datum_Type type) : DatumBase(type) {}
    void ProcedureDatum::write(std::ostream& output) const { output << "#<procedure>"; }

    PrimitiveProcedure::PrimitiveProcedure(
        std::string name, std::function<Datum(const std::vector<Datum>&)> function)
        : ProcedureDatum(Datum_Type::D_Primitive), name(std::move(name)),
          function(std::move(function)) {}
    EvalResult PrimitiveProcedure::apply(const std::vector<Datum>& arguments, Env&) const
    {
        // TODO Evaluation: validate arguments and invoke the primitive.
        // evaluation_not_implemented();
        return EvalResult(function(arguments));
    }

    ClosureProcedure::ClosureProcedure(std::vector<std::string> parameters,
                                       std::optional<std::string> rest_parameter,
                                       std::vector<ASTNode> body,
                                       std::shared_ptr<Env> captured_environment)
        : ProcedureDatum(Datum_Type::D_Closure), parameters(std::move(parameters)),
          rest_parameter(std::move(rest_parameter)), body(std::move(body)),
          captured_environment(std::move(captured_environment)) {}
    EvalResult ClosureProcedure::apply(const std::vector<Datum>& arguments, Env&) const
    {
        // TODO Evaluation: bind arguments in the captured lexical environment.
        // evaluation_not_implemented();
        const size_t fixed = parameters.size();
        if (rest_parameter) {
            if (arguments.size() < fixed) {
                throw SchemeException::Evaluator_Error("Too few arguments");
            }
        }
        else {
            if (arguments.size() != fixed) {
                throw SchemeException::Evaluator_Error("Wrong number of arguments"); 
            }
        }

        auto frame = std::make_shared<Env>(captured_environment);
        for (size_t i = 0; i < fixed; i++) {
            frame->add(arguments[i]);
        }

        if (rest_parameter) {
            Datum list(NilAccessor::nil_datum());
            for (size_t i = arguments.size(); i > fixed; ) {
                --i;
                list = Datum(std::make_shared<PairDatum>(std::make_pair(arguments[i], list)));
            }
            frame->add(list);
        }

        if (body.empty()) {
            return EvalResult(Datum(std::make_shared<VoidDatum>()));
        }

        for (size_t i = 0; i + 1 < body.size(); i++) {
            (void)Evaluator::evaluate(*body[i].get(), *frame, false);
        }

        return body.back()->eval(*frame, true);
    }

    namespace {
        Datum force_value(EvalResult result)
        {
            while (auto* tail = std::get_if<TailCall>(&result.result)) {
                Datum procedure = tail->procedure;
                std::vector<Datum> arguments = std::move(tail->arguments);
                std::shared_ptr<Env> environment = std::move(tail->environment);

                if (procedure.getType() != Datum_Type::D_Primitive && procedure.getType() != Datum_Type::D_Closure) {
                    type_error("Attempt to call non-procedure");
                }

                if (!environment) {
                    throw SchemeException::Evaluator_Error("Tail call without environment");
                }

                auto proc = std::static_pointer_cast<ProcedureDatum>(procedure.base);
                result = proc->apply(arguments, *environment);
            }

            return std::get<Datum>(result.result);
        }
    }

    Datum evaluate(const ASTNodeBase& node, Env& env, bool tail_position)
    {
        // TODO Evaluation: evaluate an AST, including tail calls if implemented.
        // evaluation_not_implemented();
        return force_value(node.eval(env, tail_position));
    }

    Datum apply(const Datum& procedure, const std::vector<Datum>& arguments, Env& env)
    {
        // TODO Evaluation: validate and invoke a procedure.
        // evaluation_not_implemented();
        if (procedure.getType() != Datum_Type::D_Primitive && procedure.getType() != Datum_Type::D_Closure) {
            type_error("Attempt to call non-procedure");
        }

        auto proc = std::static_pointer_cast<ProcedureDatum>(procedure.base);
        return force_value(proc->apply(arguments, env));
    }

    std::shared_ptr<Env> make_global_environment(CompileEnv& compile_env)
    {
        // TODO Evaluation: install primitive names and values in matching slots.
        // evaluation_not_implemented();
        auto env = std::make_shared<Env>();

        auto install = [&](const std::string& name, std::function<Datum(const std::vector<Datum>&)> fn) {
            compile_env.add(name);
            env->add(Datum(std::make_shared<PrimitiveProcedure>(name, std::move(fn))));
        };

        install("+", [](const std::vector<Datum>& args) {
            Number acc{0, 1};
            for (const auto& a : args) {
                check_number(a);
                Number n = to_number(a);
                acc = normalize(acc.num * n.den + n.num * acc.den, acc.den * n.den);
            }
            return from_number(acc);
        });

        install("-", [](const std::vector<Datum>& args) {
            if (args.empty()) {
                wrong_args("-");
            }

            check_number(args[0]);
            Number acc = to_number(args[0]);
            if (args.size() == 1) {
                return from_number(normalize(-acc.num, acc.den));
            }

            for (size_t i = 1; i < args.size(); i++) {
                check_number(args[i]);
                Number n = to_number(args[i]);
                acc = normalize(acc.num * n.den - n.num * acc.den, acc.den * n.den);
            }

            return from_number(acc);
        });

        install("*", [](const std::vector<Datum>& args) {
            Number acc{1, 1};
            for (const auto& a : args) {
                check_number(a);
                Number n = to_number(a);
                acc = normalize(acc.num * n.num, acc.den * n.den);
            }
            return from_number(acc);
        });

        install("/", [](const std::vector<Datum>& args) {
            if (args.empty()) {
                wrong_args("/");
            }

            check_number(args[0]);
            Number acc = to_number(args[0]);
            if (args.size() == 1) {
                return from_number(normalize(acc.den, acc.num));
            }

            for (size_t i = 1; i < args.size(); i++) {
                check_number(args[i]);
                Number n = to_number(args[i]);
                if (n.num == 0) {
                    throw SchemeException::Evaluator_Error("Division by zero");
                }
                acc = normalize(acc.num * n.den, acc.den * n.num);
            }
            return from_number(acc);
        });

        auto compare = [](const std::vector<Datum>& args, auto pred) {
            if (args.size() < 2) {
                wrong_args("comparison");
            }

            Number prev = to_number(args[0]);
            for (size_t i = 1; i < args.size(); i++) {
                Number cur = to_number(args[i]);
                long long lhs = prev.num * cur.den;
                long long rhs = cur.num * prev.den;
                if (!pred(lhs, rhs)) {
                    return Datum(std::make_shared<BooleanDatum>(false));
                }
                prev = cur;
            }
            return Datum(std::make_shared<BooleanDatum>(true));
        };

        install("=", [&](const std::vector<Datum>& a) {
            return compare(a, [](long long x, long long y){
                return x == y;
            });
        });
        install("<", [&](const std::vector<Datum>& a) {
            return compare(a, [](long long x, long long y){
                return x < y;
            });
        });
        install(">", [&](const std::vector<Datum>& a) {
            return compare(a, [](long long x, long long y){
                return x > y;
            });
        });
        install("<=", [&](const std::vector<Datum>& a) {
            return compare(a, [](long long x, long long y){
                return x <= y;
            });
        });
        install(">=", [&](const std::vector<Datum>& a) {
            return compare(a, [](long long x, long long y){
                return x >= y;
            });
        });

        install("cons", [](const std::vector<Datum>& args) {
            check_arity(args, 2, "cons");
            return Datum(std::make_shared<PairDatum>(std::make_pair(args[0], args[1])));
        });
        install("car", [](const std::vector<Datum>& args) {
            check_arity(args, 1, "car");
            if (args[0].getType() != Datum_Type::D_Pair) {
                type_error("car expects pair");
            }
            return std::static_pointer_cast<PairDatum>(args[0].base)->value.first;
        });
        install("cdr", [](const std::vector<Datum>& args) {
            check_arity(args, 1, "cdr");
            if (args[0].getType() != Datum_Type::D_Pair) {
                type_error("cdr expects pair");
            }
            return std::static_pointer_cast<PairDatum>(args[0].base)->value.second;
        });
        install("list", [](const std::vector<Datum>& args) {
            Datum result(NilAccessor::nil_datum());
            for (size_t i = args.size(); i > 0; ) {
                --i;
                result = Datum(std::make_shared<PairDatum>(std::make_pair(args[i], result)));
            }
            return result;
        });

        install("pair?", [](const std::vector<Datum>& args) {
            check_arity(args, 1, "pair?");
            return Datum(std::make_shared<BooleanDatum>(args[0].getType() == Datum_Type::D_Pair));
        });
        install("null?", [](const std::vector<Datum>& args) {
            check_arity(args, 1, "null?");
            return Datum(std::make_shared<BooleanDatum>(args[0].getType() == Datum_Type::D_NIL));
        });
        install("list?", [](const std::vector<Datum>& args) {
            check_arity(args, 1, "list?");
            return Datum(std::make_shared<BooleanDatum>(is_proper_list(args[0])));
        });
        install("not", [](const std::vector<Datum>& args) {
            check_arity(args, 1, "not");
            return Datum(std::make_shared<BooleanDatum>(is_false(args[0])));
        });
        install("boolean?", [](const std::vector<Datum>& args) {
            check_arity(args, 1, "boolean?");
            return Datum(std::make_shared<BooleanDatum>(args[0].getType() == Datum_Type::D_Boolean));
        });
        install("number?", [](const std::vector<Datum>& args) {
            check_arity(args, 1, "number?");
            const auto t = args[0].getType();
            return Datum(std::make_shared<BooleanDatum>(t == Datum_Type::D_Integer || t == Datum_Type::D_Rational));
        });
        install("symbol?", [](const std::vector<Datum>& args) {
            check_arity(args, 1, "symbol?");
            return Datum(std::make_shared<BooleanDatum>(args[0].getType() == Datum_Type::D_Symbol));
        });

        auto eq_impl = [](const Datum& a, const Datum& b) -> bool {
            if (a.getType() == Datum_Type::D_Integer && b.getType() == Datum_Type::D_Integer) {
                return std::static_pointer_cast<IntegerDatum>(a.base)->value ==
                       std::static_pointer_cast<IntegerDatum>(b.base)->value;
            }
            if (a.getType() == Datum_Type::D_Boolean && b.getType() == Datum_Type::D_Boolean) {
                return std::static_pointer_cast<BooleanDatum>(a.base)->value ==
                       std::static_pointer_cast<BooleanDatum>(b.base)->value;
            }
            if (a.getType() == Datum_Type::D_Symbol && b.getType() == Datum_Type::D_Symbol) {
                return std::static_pointer_cast<SymbolDatum>(a.base)->value ==
                       std::static_pointer_cast<SymbolDatum>(b.base)->value;
            }
            if (a.getType() == Datum_Type::D_NIL && b.getType() == Datum_Type::D_NIL) {
                return true;
            }
            return a.base == b.base;
        };

        install("eq?", [eq_impl](const std::vector<Datum>& args) {
            check_arity(args, 2, "eq?");
            return Datum(std::make_shared<BooleanDatum>(eq_impl(args[0], args[1])));
        });
        install("equal?", [](const std::vector<Datum>& args) {
            check_arity(args, 2, "equal?");
            return Datum(std::make_shared<BooleanDatum>(equal_datum(args[0], args[1])));
        });

        install("write", [](const std::vector<Datum>& args) {
            check_arity(args, 1, "write");
            args[0].base->write(std::cout);
            return Datum(std::make_shared<VoidDatum>());
        });
        install("newline", [](const std::vector<Datum>& args) {
            check_arity(args, 0, "newline");
            std::cout << '\n';
            return Datum(std::make_shared<VoidDatum>());
        });

        return env;
    }
}