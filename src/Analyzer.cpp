#include "Analyzer.h"
#include "Exception.h"

#include <utility>
#include <optional>
#include <stdexcept>
#include <string>
#include <unordered_set>
#include <vector>

namespace AST {
    ASTNode::ASTNode(ASTNodeBase* value) : root(value) {}
    ASTNode::ASTNode(std::shared_ptr<ASTNodeBase> value) : root(std::move(value)) {}
    ASTNodeBase* ASTNode::operator->() const { return root.get(); }
    ASTNodeBase& ASTNode::operator*() const { return *root; }
    ASTNodeBase* ASTNode::get() const { return root.get(); }

    namespace {
        using namespace Datum_Utility;
        using Evaluator::EvalResult;

        /*
        [[noreturn]] void eval_not_implemented()
        {
            throw std::logic_error("TODO Evaluation: AST eval is not implemented");
        } */

        class LiteralNode : public ASTNodeBase {
        public:
            Datum value;
            explicit LiteralNode(Datum v) : value(std::move(v)) {}
            EvalResult eval(Frame::Env&, bool) const override {
                // eval_not_implemented();
                return EvalResult(value);
            }
        };

        class QuoteNode : public ASTNodeBase {
        public:
            Datum value;
            explicit QuoteNode(Datum v) : value(std::move(v)) {}
            EvalResult eval(Frame::Env&, bool) const override {
                //eval_not_implemented();
                return EvalResult(value);
            }
        };

        class VariableNode : public ASTNodeBase {
        public:
            int depth;
            int index;
            VariableNode(int d, int i) : depth(d), index(i) {}
            EvalResult eval(Frame::Env& env, bool) const override {
                // eval_not_implemented();
                return EvalResult(env.get(depth, index));
            }
        };

        class IfNode : public ASTNodeBase {
        public:
            ASTNode test;
            ASTNode consequent;
            std::optional<ASTNode> alternative;
            IfNode(ASTNode t, ASTNode c, std::optional<ASTNode> a) : test(std::move(t)), consequent(std::move(c)), alternative(std::move(a)) {}
            EvalResult eval(Frame::Env& env, bool tail_position) const override {
                // eval_not_implemented();
                Datum condition = std::get<Datum>(test->eval(env, false).result);
                if (condition.getType() == Datum_Type::D_Boolean && !std::static_pointer_cast<BooleanDatum>(condition.base)->value) {
                    if (alternative) {
                        return (*alternative)->eval(env, tail_position);
                    }
                    return EvalResult(Datum(std::make_shared<VoidDatum>()));
                }
                return consequent->eval(env, tail_position);
            }
        };

        class BeginNode : public ASTNodeBase {
        public:
            std::vector<ASTNode> exprs;
            explicit BeginNode(std::vector<ASTNode> e) : exprs(std::move(e)) {}
            EvalResult eval(Frame::Env& env, bool tail_position) const override {
                // eval_not_implemented();
                for (size_t i = 0; i + 1 < exprs.size(); i++) {
                    (void)exprs[i]->eval(env, false);
                }
                return exprs.back()->eval(env, tail_position);}
        };

        class DefineNode : public ASTNodeBase {
        public:
            int index;
            ASTNode value;
            DefineNode(int i, ASTNode v) : index(i), value(std::move(v)) {}
            EvalResult eval(Frame::Env& env, bool) const override {
                // eval_not_implemented();
                Datum val = std::get<Datum>(value->eval(env, false).result);
                env.add(val);
                return EvalResult(Datum(std::make_shared<VoidDatum>()));
            }
        };

        class SetNode : public ASTNodeBase {
        public:
            int depth;
            int index;
            ASTNode value;
            SetNode(int d, int i, ASTNode v) : depth(d), index(i), value(std::move(v)) {}
            EvalResult eval(Frame::Env& env, bool) const override {
                // eval_not_implemented();
                Datum val = std::get<Datum>(value->eval(env, false).result);
                env.set(depth, index, val);
                return EvalResult(Datum(std::make_shared<VoidDatum>()));
            }
        };

        class LambdaNode : public ASTNodeBase {
        public:
            std::vector<std::string> parameters;
            std::optional<std::string> rest_parameter;
            std::vector<ASTNode> body;
            LambdaNode(std::vector<std::string> p, std::optional<std::string> r, std::vector<ASTNode> b)
                : parameters(std::move(p)), rest_parameter(std::move(r)), body(std::move(b)) {}
            EvalResult eval(Frame::Env& env, bool) const override {
                // eval_not_implemented();
                auto closure = std::make_shared<Evaluator::ClosureProcedure>(parameters, rest_parameter, body, env.shared_from_this());
                return EvalResult(Datum(closure));
            }
        };

        class CallNode : public ASTNodeBase {
        public:
            ASTNode op;
            std::vector<ASTNode> args;
            CallNode(ASTNode o, std::vector<ASTNode> a) : op(std::move(o)), args(std::move(a)) {}

            EvalResult eval(Frame::Env& env, bool tail_position) const override {
                Datum procedure = std::get<Datum>(op->eval(env, false).result);

                std::vector<Datum> evaluated;
                evaluated.reserve(args.size());
                for (const auto& arg : args) {
                    evaluated.push_back(std::get<Datum>(arg->eval(env, false).result));
                }

                if (tail_position) {
                    return EvalResult::tail_call(procedure, std::move(evaluated), env.shared_from_this());
                }

                return EvalResult(Evaluator::apply(procedure, evaluated, env));
            }
        };

        std::vector<Datum> list_elements(const Datum& datum, Datum& tail)
        {
            std::vector<Datum> elems;
            Datum current = datum;
            while (current.getType() == Datum_Type::D_Pair) {
                auto pair = std::static_pointer_cast<PairDatum>(current.base);
                elems.push_back(pair->value.first);
                current = pair->value.second;
            }
            tail = current;
            return elems;
        }

        std::string symbol_name(const Datum& d)
        {
            auto s = std::static_pointer_cast<SymbolDatum>(d.base);
            return s->value;
        }

        AST::ASTNode analyze_inner(const Datum& datum, Frame::CompileEnv& env);

        void parse_formals(const Datum& formals, std::vector<std::string>& params, std::optional<std::string>& rest) {
            if (formals.getType() == Datum_Type::D_Symbol) {
                rest = symbol_name(formals);
                return;
            }
            if (formals.getType() == Datum_Type::D_NIL) {
                return;
            }
            if (formals.getType() != Datum_Type::D_Pair) {
                throw SchemeException::Analyzer_Error("Invalid lambda parameter list");
            }

            Datum tail(NilAccessor::nil_datum());
            auto elems = list_elements(formals, tail);
            for (const auto& e : elems) {
                if (e.getType() != Datum_Type::D_Symbol) {
                    throw SchemeException::Analyzer_Error("Lambda parameter must be symbol");
                }
                params.push_back(symbol_name(e));
            }
            if (tail.getType() != Datum_Type::D_NIL) {
                if (tail.getType() != Datum_Type::D_Symbol) {
                    throw SchemeException::Analyzer_Error("Invalid rest parameter");
                }
                rest = symbol_name(tail);
            }
        }

        AST::ASTNode analyze_lambda(const std::vector<Datum>& items, Frame::CompileEnv& env)
        {
            if (items.size() < 3) {
                throw SchemeException::Analyzer_Error("Lambda needs formals and body");
            }

            std::vector<std::string> params;
            std::optional<std::string> rest;
            parse_formals(items[1], params, rest);
            std::unordered_set<std::string> seen;
            for (const auto& p : params) {
                if (!seen.insert(p).second) {
                    throw SchemeException::Analyzer_Error("Duplicate lambda parameter");
                }
            }
            if (rest && !seen.insert(*rest).second) {
                throw SchemeException::Analyzer_Error("Duplicate lambda parameter");
            }

            std::vector<std::string> locals = params;
            if (rest) {
                locals.push_back(*rest);
            }
            Frame::CompileEnv child(&env, locals);

            std::vector<ASTNode> body;
            for (size_t i = 2; i < items.size(); i++) {
                body.push_back(analyze_inner(items[i], child));
            }
            return ASTNode(std::make_shared<LambdaNode>(std::move(params), std::move(rest), std::move(body)));
        }

        AST::ASTNode analyze_define(const std::vector<Datum>& items, Frame::CompileEnv& env)
        {
            if (!env.is_global()) {
                throw SchemeException::Analyzer_Error("define only allowed at top level");
            }
            if (items.size() < 3) {
                throw SchemeException::Analyzer_Error("Invalid define form");
            }

            std::string name;
            Datum value_expr(NilAccessor::nil_datum());
            if (items[1].getType() == Datum_Type::D_Symbol) {
                if (items.size() != 3) {
                    throw SchemeException::Analyzer_Error("Invalid define form");
                }

                name = symbol_name(items[1]);
                value_expr = items[2];
            }
            else if (items[1].getType() == Datum_Type::D_Pair) {
                Datum tail(NilAccessor::nil_datum());
                auto sig = list_elements(items[1], tail);

                if (sig.empty() || sig[0].getType() != Datum_Type::D_Symbol){
                    throw SchemeException::Analyzer_Error("Invalid define signature");
                }
                name = symbol_name(sig[0]);

                Datum formals(NilAccessor::nil_datum());
                if (sig.size() == 1) {
                    formals = NilAccessor::nil_datum();
                }
                else {
                    Datum list = tail;
                    for (size_t i = sig.size(); i > 1; ) {
                        --i;
                        list = Datum(std::make_shared<PairDatum>(std::make_pair(sig[i], list)));
                    }
                    formals = list;
                }

                Datum lambda_list(NilAccessor::nil_datum());
                for (size_t i = items.size(); i > 2; ) {
                    --i;
                    lambda_list = Datum(std::make_shared<PairDatum>(std::make_pair(items[i], lambda_list)));
                }
                lambda_list = Datum(std::make_shared<PairDatum>(std::make_pair(formals, lambda_list)));
                lambda_list = Datum(std::make_shared<PairDatum>(std::make_pair(Datum(std::make_shared<SymbolDatum>("lambda")), lambda_list)));
                value_expr = lambda_list;
            }
            else {
                throw SchemeException::Analyzer_Error("Invalid define target");
            }

            for (const auto& existing : env.local_vars) {
                if (existing == name) {
                    throw SchemeException::Analyzer_Error("Duplicate top-level definition");
                }
            }

            env.add(name);
            try {
                ASTNode value = analyze_inner(value_expr, env);
                int index = static_cast<int>(env.local_vars.size()) - 1;
                return ASTNode(std::make_shared<DefineNode>(index, std::move(value)));
            }
            catch (...) {
                env.remove_last();
                throw;
            }
        }

        AST::ASTNode analyze_inner(const Datum& datum, Frame::CompileEnv& env)
        {
            const auto type = datum.getType();
            if (type == Datum_Type::D_Boolean || type == Datum_Type::D_Integer ||
                type == Datum_Type::D_Rational || type == Datum_Type::D_Character ||
                type == Datum_Type::D_String) {
                return ASTNode(std::make_shared<LiteralNode>(datum));
            }
            if (type == Datum_Type::D_Symbol) {
                const std::string name = symbol_name(datum);
                auto [depth, index] = env.resolve(name);
                if (depth < 0) {
                    throw SchemeException::Analyzer_Error("Unbound variable: " + name);
                }
                return ASTNode(std::make_shared<VariableNode>(depth, index));
            }
            if (type == Datum_Type::D_NIL) {
                throw SchemeException::Analyzer_Error("Empty list is not an expression");
            }
            if (type != Datum_Type::D_Pair) {
                throw SchemeException::Analyzer_Error("Invalid expression datum");
            }

            Datum tail(NilAccessor::nil_datum());
            auto items = list_elements(datum, tail);
            if (items.empty()) {
                throw SchemeException::Analyzer_Error("Empty call expression");
            }
            if (tail.getType() != Datum_Type::D_NIL) {
                throw SchemeException::Analyzer_Error("Improper list in expression position");
            }

            if (items[0].getType() == Datum_Type::D_Symbol) {
                const std::string head = symbol_name(items[0]);
                if (head == "quote") {
                    if (items.size() != 2) {
                        throw SchemeException::Analyzer_Error("quote expects one argument");
                    }
                    return ASTNode(std::make_shared<QuoteNode>(items[1]));
                }

                if (head == "if") {
                    if (items.size() != 3 && items.size() != 4) {
                        throw SchemeException::Analyzer_Error("Invalid if form");
                    }

                    ASTNode test = analyze_inner(items[1], env);
                    ASTNode yes = analyze_inner(items[2], env);
                    std::optional<ASTNode> no;
                    if (items.size() == 4) {
                        no = analyze_inner(items[3], env);
                    }
                    return ASTNode(std::make_shared<IfNode>(std::move(test), std::move(yes), std::move(no)));
                }

                if (head == "begin") {
                    if (items.size() < 2) {
                        throw SchemeException::Analyzer_Error("begin needs at least one expression");
                    }

                    std::vector<ASTNode> exprs;
                    for (size_t i = 1; i < items.size(); i++) {
                        exprs.push_back(analyze_inner(items[i], env));
                    }
                    return ASTNode(std::make_shared<BeginNode>(std::move(exprs)));
                }

                if (head == "define") {
                    return analyze_define(items, env);
                }
                if (head == "set!") {
                    if (items.size() != 3 || items[1].getType() != Datum_Type::D_Symbol) {
                        throw SchemeException::Analyzer_Error("Invalid set! form");
                    }

                    const std::string name = symbol_name(items[1]);
                    auto [depth, index] = env.resolve(name);
                    if (depth < 0) {
                        throw SchemeException::Analyzer_Error("set! on unbound variable");
                    }

                    ASTNode value = analyze_inner(items[2], env);
                    return ASTNode(std::make_shared<SetNode>(depth, index, std::move(value)));
                }
                if (head == "lambda") {
                    return analyze_lambda(items, env);
                }
            }

            ASTNode op = analyze_inner(items[0], env);
            std::vector<ASTNode> args;
            for (size_t i = 1; i < items.size(); i++) {
                args.push_back(analyze_inner(items[i], env));
            }
            return ASTNode(std::make_shared<CallNode>(std::move(op), std::move(args)));
        }
    }
}

namespace Analyzer {
    AST::ASTNode analyze(const Datum_Utility::Datum& datum, Frame::CompileEnv& env)
    {
        // TODO Analyzer: design the AST and analyze the core language.
        // throw SchemeException::Analyzer_Error("Analyzer implementation is incomplete");
        return AST::analyze_inner(datum, env);
    }
}