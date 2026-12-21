#include "Expander.h"
#include "Exception.h"

#include <algorithm>
#include <cctype>
#include <optional>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

namespace Expander {
    using namespace Datum_Utility;

    struct Expander::Impl {
        // TODO Expander: design persistent macro, definition-section and hygiene state.
        struct MacroRule {
            Datum pattern;
            Datum templ;
        };
        struct Macro {
            std::vector<std::string> literals;
            std::vector<MacroRule> rules;
        };
        struct Capture {
            bool is_list = false;
            Datum datum{NilAccessor::nil_datum()};
            std::vector<Capture> items;
        };

        using Bindings = std::unordered_map<std::string, Capture>;

        static bool capture_equal(const Capture& a, const Capture& b)
        {
            if (a.is_list != b.is_list) {
                return false;
            }
            if (!a.is_list) {
                return equal_datums(a.datum, b.datum);
            }
            if (a.items.size() != b.items.size()) {
                return false;
            }
            for (size_t i = 0; i < a.items.size(); i++)
                if (!capture_equal(a.items[i], b.items[i])) {
                    return false;
                }
            return true;
        }

        static bool merge_bindings(Bindings& into, const Bindings& from)
        {
            for (const auto& kv : from) {
                auto it = into.find(kv.first);
                if (it == into.end()) {
                    into[kv.first] = kv.second;
                }
                else if (!capture_equal(it->second, kv.second)) {
                    return false;
                }
            }
            return true;
        }

        std::unordered_map<std::string, Macro> macros;
        bool seen_ordinary = false;
        int gensym_counter = 0;
        std::unordered_map<std::string, std::string> aliases;
        std::unordered_map<std::string, std::string> hygiene_map;

        static Datum make_symbol(const std::string& s)
        {
            return Datum(std::make_shared<SymbolDatum>(s));
        }
        static Datum make_bool(bool b)
        {
            return Datum(std::make_shared<BooleanDatum>(b));
        }
        static Datum make_list(const std::vector<Datum>& elems, Datum tail = NilAccessor::nil_datum())
        {
            Datum result = tail;
            for (size_t i = elems.size(); i > 0; ) {
                --i;
                result = Datum(std::make_shared<PairDatum>(std::make_pair(elems[i], result)));
            }
            return result;
        }

        static bool is_symbol(const Datum& d)
        {
            return d.getType() == Datum_Type::D_Symbol;
        }
        static std::string sym_name(const Datum& d)
        {
            return std::static_pointer_cast<SymbolDatum>(d.base)->value;
        }
        static bool is_nil(const Datum& d) {
            return d.getType() == Datum_Type::D_NIL;
        }
        static bool is_pair(const Datum& d) {
            return d.getType() == Datum_Type::D_Pair;
        }
        static bool is_ellipsis(const Datum& d)
        {
            return is_symbol(d) && sym_name(d) == "...";
        }
        static bool is_wildcard(const Datum& d)
        {
            return is_symbol(d) && sym_name(d) == "_";
        }
        static bool head_is(const Datum& d, const std::string& name)
        {
            if (!is_pair(d)) {
                return false;
            }
            auto p = std::static_pointer_cast<PairDatum>(d.base);
            return is_symbol(p->value.first) && sym_name(p->value.first) == name;
        }
        static void split_list(const Datum& d, std::vector<Datum>& elems, Datum& tail)
        {
            elems.clear();
            Datum cur = d;
            while (is_pair(cur)) {
                auto p = std::static_pointer_cast<PairDatum>(cur.base);
                elems.push_back(p->value.first);
                cur = p->value.second;
            }
            tail = cur;
        }
        static bool equal_datums(const Datum& a, const Datum& b)
        {
            const bool a_num = a.getType() == Datum_Type::D_Integer ||
                               a.getType() == Datum_Type::D_Rational;
            const bool b_num = b.getType() == Datum_Type::D_Integer ||
                               b.getType() == Datum_Type::D_Rational;

            if (a_num && b_num) {
                auto fraction = [](const Datum& d) -> std::pair<long long, long long> {
                    if (d.getType() == Datum_Type::D_Integer) {
                        return {std::static_pointer_cast<IntegerDatum>(d.base)->value, 1};
                    }

                    auto p = std::static_pointer_cast<RationalNumberDatum>(d.base)->value;
                    return {p.first, p.second};
                };
                
                auto pa = fraction(a);
                auto pb = fraction(b);
                return pa.first * pb.second == pb.first * pa.second;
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
                auto pa = std::static_pointer_cast<RationalNumberDatum>(a.base)->value;
                auto pb = std::static_pointer_cast<RationalNumberDatum>(b.base)->value;
                return pa.first == pb.first && pa.second == pb.second;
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
                return equal_datums(pa.first, pb.first) && equal_datums(pa.second, pb.second);
            }
            default:
                return a.base == b.base;
            }
        }

        bool is_pattern_var(const Datum& d, const std::unordered_set<std::string>& lit_set) const
        {
            if (!is_symbol(d)) {
                return false;
            }
            const std::string& s = sym_name(d);
            if (s == "..." || s == "_") {
                return false;
            }
            return lit_set.count(s) == 0;
        }

        void collect_pattern_vars(const Datum& pat, const std::unordered_set<std::string>& lit_set, std::vector<std::string>& out) const
        {
            if (is_symbol(pat)) {
                if (is_pattern_var(pat, lit_set)) {
                    out.push_back(sym_name(pat));
                }
                return;
            }
            if (is_pair(pat)) {
                auto p = std::static_pointer_cast<PairDatum>(pat.base);
                collect_pattern_vars(p->value.first, lit_set, out);
                collect_pattern_vars(p->value.second, lit_set, out);
            }
        }

        static bool is_core_keyword(const std::string& s)
        {
            return s == "quote" || s == "if" || s == "begin" || s == "define" ||
                   s == "set!" || s == "lambda" || s == "let" || s == "letrec" ||
                   s == "cond" || s == "and" || s == "or" || s == "else" ||
                   s == "=>" || s == "define-syntax" || s == "syntax-rules";
        }

        static bool is_quote_form(const Datum& d)
        {
            return head_is(d, "quote");
        }

        static void collect_formals(const Datum& formals, std::vector<std::string>& out)
        {
            if (is_symbol(formals)) {
                out.push_back(sym_name(formals));
                return;
            }

            if (!is_pair(formals)) {
                return;
            }

            Datum cur = formals;
            while (is_pair(cur)) {
                auto p = std::static_pointer_cast<PairDatum>(cur.base);
                if (is_symbol(p->value.first)) {
                    out.push_back(sym_name(p->value.first));
                }
                cur = p->value.second;
            }

            if (is_symbol(cur)) {
                out.push_back(sym_name(cur));
            }
        }

        // 找出模板中由 let / letrec / lambda 引入的绑定名
        static void collect_template_binders(const Datum& t, std::vector<std::string>& out)
        {
            if (!is_pair(t)) {
                return;
            }

            if (is_quote_form(t)) {
                return;
            }

            std::vector<Datum> items;
            Datum tail(NilAccessor::nil_datum());
            split_list(t, items, tail);

            if (!items.empty() && is_symbol(items[0])) {
                const std::string head = sym_name(items[0]);
                if ((head == "let" || head == "letrec") && items.size() >= 2) {
                    std::vector<Datum> bindings;
                    Datum btail(NilAccessor::nil_datum());
                    split_list(items[1], bindings, btail);

                    for (const auto& b : bindings) {
                        std::vector<Datum> pair;
                        Datum ptail(NilAccessor::nil_datum());
                        split_list(b, pair, ptail);

                        if (!pair.empty() && is_symbol(pair[0])) {
                            out.push_back(sym_name(pair[0]));
                        }
                    }
                }
                else if (head == "lambda" && items.size() >= 2) {
                    collect_formals(items[1], out);
                }
            }

            for (const auto& item : items) {
                collect_template_binders(item, out);
            }
            if (!is_nil(tail)) {
                collect_template_binders(tail, out);
            }
        }

        // 找出模板中的自由标识符：不是模式变量、不是模板自己绑定的名字、不是核心语法/宏名，且不在 quote 数据中
        void collect_template_free(const Datum& t, const Bindings& bindings,
                                   const std::unordered_set<std::string>& bound,
                                   const std::unordered_set<std::string>& reserved,
                                   std::vector<std::string>& out) const
        {
            if (is_symbol(t)) {
                const std::string s = sym_name(t);

                if (s == "..." || s == "_" || bindings.count(s) ||
                    bound.count(s) || reserved.count(s) || is_core_keyword(s)) {
                    return;
                }

                out.push_back(s);
                return;
            }

            if (!is_pair(t) || is_quote_form(t)) {
                return;
            }

            auto p = std::static_pointer_cast<PairDatum>(t.base);
            collect_template_free(p->value.first, bindings, bound, reserved, out);
            collect_template_free(p->value.second, bindings, bound, reserved, out);
        }

        bool match_pattern(const Datum& pat, const Datum& input,
                           const std::unordered_set<std::string>& lit_set,
                           Bindings& bindings) const
        {
            if (is_wildcard(pat)) {
                return true;
            }
            if (is_symbol(pat)) {
                if (is_ellipsis(pat)) {
                    return false;
                }

                const std::string& s = sym_name(pat);
                if (lit_set.count(s)) {
                    return is_symbol(input) && sym_name(input) == s;
                }

                Capture c;
                c.datum = input;
                auto [it, inserted] = bindings.emplace(s, c);
                if (!inserted) {
                    return !it->second.is_list && equal_datums(it->second.datum, input);
                }

                return true;
            }

            if (is_nil(pat)) {
                return is_nil(input);
            }

            if (is_pair(pat)) {
                if (!is_pair(input) && !is_nil(input)) {
                    return false;
                }

                std::vector<Datum> pat_items;
                Datum pat_tail(NilAccessor::nil_datum());
                split_list(pat, pat_items, pat_tail);
                std::vector<Datum> in_items;
                Datum in_tail(NilAccessor::nil_datum());
                split_list(input, in_items, in_tail);

                size_t ellipsis_pos = 0;
                bool has_ellipsis = false;
                for (size_t i = 0; i < pat_items.size(); i++) {
                    if (is_ellipsis(pat_items[i])) {
                        has_ellipsis = true;
                        ellipsis_pos = i;
                        break;
                    }
                }

                if (!has_ellipsis) {
                    if (pat_items.size() != in_items.size()) {
                        return false;
                    }
                    for (size_t i = 0; i < pat_items.size(); i++) {
                        if (!match_pattern(pat_items[i], in_items[i], lit_set, bindings)) {
                            return false;
                        }
                    }
                    return match_pattern(pat_tail, in_tail, lit_set, bindings);
                }

                const size_t fixed_prefix = ellipsis_pos - 1;
                const size_t fixed_suffix = pat_items.size() - ellipsis_pos - 1;
                if (in_items.size() < fixed_prefix + fixed_suffix) {
                    return false;
                }

                for (size_t i = 0; i < fixed_prefix; i++)
                    if (!match_pattern(pat_items[i], in_items[i], lit_set, bindings)) {
                        return false;
                    }

                const size_t rep_count = in_items.size() - fixed_prefix - fixed_suffix;
                const Datum& rep_pat = pat_items[fixed_prefix];

                std::vector<std::string> rep_vars;
                collect_pattern_vars(rep_pat, lit_set, rep_vars);

                std::unordered_map<std::string, std::vector<Capture>> captured_lists;
                for (size_t i = 0; i < rep_count; i++) {
                    Bindings sub;
                    if (!match_pattern(rep_pat, in_items[fixed_prefix + i], lit_set, sub)) {
                        return false;
                    }
                    for (const auto& var : rep_vars) {
                        auto it = sub.find(var);
                        if (it == sub.end()) {
                            return false;
                        }

                        captured_lists[var].push_back(it->second);
                    }
                }

                for (const auto& var : rep_vars) {
                    Capture c;
                    c.is_list = true;
                    c.items = std::move(captured_lists[var]);
                    auto [it, inserted] = bindings.emplace(var, c);
                    if (!inserted) {
                        return false;
                    }
                }

                for (size_t i = 0; i < fixed_suffix; i++) {
                    if (!match_pattern(pat_items[ellipsis_pos + 1 + i], in_items[in_items.size() - fixed_suffix + i], lit_set, bindings)) {
                        return false;
                    }
                }
                return match_pattern(pat_tail, in_tail, lit_set, bindings);
            }
            return equal_datums(pat, input);
        }

        Datum instantiate(const Datum& templ, const Bindings& bindings, int ellipsis_depth = 0, bool quoted = false)
        {
            if (is_symbol(templ)) {
                const std::string& s = sym_name(templ);

                if (is_ellipsis(templ)) {
                    throw SchemeException::Expander_Error("Misplaced ellipsis in template");
                }

                auto it = bindings.find(s);
                if (it != bindings.end()) {
                    if (it->second.is_list) {
                        throw SchemeException::Expander_Error("Pattern variable used without ellipsis");
                    }
                    return it->second.datum;
                }

                // quote 数据中的符号为数据，不做卫生性重命名
                if (quoted) {
                    return templ;
                }

                auto hm = hygiene_map.find(s);
                if (hm != hygiene_map.end()) {
                    return make_symbol(hm->second);
                }

                return templ;
            }

            if (is_nil(templ)) {
                return NilAccessor::nil_datum();
            }

            if (is_pair(templ)) {
                std::vector<Datum> items;
                Datum tail(NilAccessor::nil_datum());
                split_list(templ, items, tail);

                const bool quote_form = !quoted && !items.empty() && is_symbol(items[0]) && sym_name(items[0]) == "quote";

                auto is_quoted_position = [&](size_t index) {
                    return quoted || (quote_form && index >= 1);
                };

                std::vector<Datum> out;
                size_t i = 0;
                while (i < items.size()) {
                    size_t ell_count = 0;
                    size_t j = i + 1;
                    while (j < items.size() && is_ellipsis(items[j])) {
                        ++ell_count;
                        ++j;
                    }

                    if (ell_count == 0) {
                        out.push_back(instantiate(items[i], bindings, ellipsis_depth, is_quoted_position(i)));
                        ++i;
                    }
                    else {
                        std::vector<std::string> vars;
                        collect_pattern_vars(items[i], {}, vars);

                        std::vector<std::string> list_vars;
                        size_t rep_count = 0;
                        bool found = false;
                        for (const auto& v : vars) {
                            auto it = bindings.find(v);
                            if (it != bindings.end() && it->second.is_list) {
                                list_vars.push_back(v);

                                if (!found) {
                                    rep_count = it->second.items.size();
                                    found = true;
                                }

                                else if (rep_count != it->second.items.size()) {
                                    throw SchemeException::Expander_Error("Mismatched ellipsis lengths");
                                }
                            }
                        }

                        if (!found) {
                            throw SchemeException::Expander_Error("Ellipsis without repeated pattern variable");
                        }

                        std::vector<Datum> layer;
                        for (size_t k = 0; k < rep_count; ++k) {
                            Bindings sub = bindings;
                            for (const auto& v : list_vars) {
                                sub[v] = bindings.at(v).items[k];
                            }

                            layer.push_back(instantiate(items[i], sub, ellipsis_depth + 1, is_quoted_position(i)));
                        }

                        for (auto& d : layer) {
                            out.push_back(d);
                        }

                        i = j;
                    }
                }

                Datum out_tail = instantiate(tail, bindings, ellipsis_depth, quoted || quote_form);
                return make_list(out, out_tail);
            }

            return templ;
        }

        Datum expand_and_or(const std::vector<Datum>& items, bool is_and, int depth)
        {
            if (items.size() == 1) {
                return make_bool(is_and);
            }
            if (items.size() == 2) {
                return expand_datum(items[1], depth + 1);
            }

            if (is_and) {
                std::vector<Datum> tail_items;
                tail_items.push_back(make_symbol("and"));
                for (size_t i = 2; i < items.size(); i++) {
                    tail_items.push_back(items[i]);
                }

                Datum if_expr = make_list({make_symbol("if"), items[1], make_list(tail_items), make_bool(false)});
                
                return expand_datum(if_expr, depth + 1);
            }
            else {
                std::string tmp = "__or_tmp_" + std::to_string(gensym_counter++);
                std::vector<Datum> or_tail;
                or_tail.push_back(make_symbol("or"));

                for (size_t i = 2; i < items.size(); i++) {
                    or_tail.push_back(items[i]);
                }

                Datum let_expr = make_list({
                    make_symbol("let"),
                    make_list({make_list({make_symbol(tmp), items[1]})}),
                    make_list({make_symbol("if"), make_symbol(tmp), make_symbol(tmp), make_list(or_tail)})
                });

                return expand_datum(let_expr, depth + 1);
            }
        }

        Datum expand_cond_clauses(const std::vector<Datum>& clauses, int depth)
        {
            if (clauses.empty()) {
                return make_list({make_symbol("if"), make_bool(false), make_bool(false)});
            }
            const Datum& clause = clauses[0];
            std::vector<Datum> parts;
            Datum tail(NilAccessor::nil_datum());
            split_list(clause, parts, tail);

            if (parts.empty()) {
                throw SchemeException::Expander_Error("Empty cond clause");
            }
            if (!is_nil(tail)) {
                throw SchemeException::Expander_Error("Improper cond clause");
            }

            if (is_symbol(parts[0]) && sym_name(parts[0]) == "else") {
                if (clauses.size() != 1) {
                    throw SchemeException::Expander_Error("else must be last cond clause");
                }
                if (parts.size() < 2) {
                    throw SchemeException::Expander_Error("else clause needs body");
                }
                if (parts.size() == 2) {
                    return expand_datum(parts[1], depth + 1);
                }

                std::vector<Datum> begin_items;
                begin_items.push_back(make_symbol("begin"));
                for (size_t i = 1; i < parts.size(); i++) {
                    begin_items.push_back(parts[i]);
                }

                return expand_datum(make_list(begin_items), depth + 1);
            }

            bool arrow = false;
            size_t arrow_pos = 0;
            for (size_t i = 0; i < parts.size(); i++) {
                if (is_symbol(parts[i]) && sym_name(parts[i]) == "=>") {
                    arrow = true; arrow_pos = i; break;
                }
            }

            std::vector<Datum> rest_clauses(clauses.begin() + 1, clauses.end());
            Datum rest = expand_cond_clauses(rest_clauses, depth + 1);

            if (arrow) {
                if (arrow_pos != 1 || parts.size() != 3) {
                    throw SchemeException::Expander_Error("Invalid => cond clause");
                }

                std::string tmp = "__cond_tmp_" + std::to_string(gensym_counter++);
                Datum let_expr = make_list({
                    make_symbol("let"),
                    make_list({make_list({make_symbol(tmp), parts[0]})}),
                    make_list({make_symbol("if"), make_symbol(tmp), make_list({parts[2], make_symbol(tmp)}), rest})
                });

                return expand_datum(let_expr, depth + 1);
            }

            if (parts.size() == 1) {
                std::string tmp = "__cond_tmp_" + std::to_string(gensym_counter++);
                Datum let_expr = make_list({
                    make_symbol("let"),
                    make_list({make_list({make_symbol(tmp), parts[0]})}),
                    make_list({make_symbol("if"), make_symbol(tmp), make_symbol(tmp), rest})
                });

                return expand_datum(let_expr, depth + 1);
            }

            Datum body(NilAccessor::nil_datum());
            if (parts.size() == 2) {
                body = parts[1];
            }
            else {
                std::vector<Datum> begin_items;
                begin_items.push_back(make_symbol("begin"));
                for (size_t i = 1; i < parts.size(); i++) {
                    begin_items.push_back(parts[i]);
                }

                body = make_list(begin_items);
            }

            Datum if_expr = make_list({make_symbol("if"), parts[0], body, rest});
            return expand_datum(if_expr, depth + 1);
        }

        Datum expand_let(const std::vector<Datum>& items, int depth, bool is_letrec)
        {
            if (items.size() < 3) {
                throw SchemeException::Expander_Error("Invalid let/letrec form");
            }

            std::vector<Datum> bindings;
            Datum tail(NilAccessor::nil_datum());
            split_list(items[1], bindings, tail);
            if (!is_nil(tail)) {
                throw SchemeException::Expander_Error("Invalid binding list");
            }

            std::vector<Datum> names;
            std::vector<Datum> inits;
            for (const auto& b : bindings) {
                std::vector<Datum> pair;
                Datum btail(NilAccessor::nil_datum());
                split_list(b, pair, btail);
                if (pair.size() != 2 || !is_symbol(pair[0]) || !is_nil(btail)) {
                    throw SchemeException::Expander_Error("Invalid let binding");
                }

                names.push_back(pair[0]);
                inits.push_back(pair[1]);
            }

            std::unordered_set<std::string> seen;
            for (const auto& n : names)
                if (!seen.insert(sym_name(n)).second) {
                    throw SchemeException::Expander_Error("Duplicate let binding");
                }

            if (is_letrec) {
                std::vector<Datum> new_bindings;
                for (const auto& n : names) {
                    new_bindings.push_back(make_list({n, make_bool(false)}));
                }

                std::vector<Datum> body_items;
                for (size_t i = 0; i < names.size(); i++) {
                    body_items.push_back(make_list({make_symbol("set!"), names[i], inits[i]}));
                }
                for (size_t i = 2; i < items.size(); i++) {
                    body_items.push_back(items[i]);
                }

                std::vector<Datum> let_items;
                let_items.push_back(make_symbol("let"));
                let_items.push_back(make_list(new_bindings));
                for (const auto& b : body_items) {
                    let_items.push_back(b);
                }

                return expand_let(let_items, depth + 1, false);
            }

            Datum formals = make_list(names);
            std::vector<Datum> lambda_items;
            lambda_items.push_back(make_symbol("lambda"));
            lambda_items.push_back(formals);
            for (size_t i = 2; i < items.size(); i++) {
                lambda_items.push_back(items[i]);
            }
            Datum lambda = make_list(lambda_items);

            std::vector<Datum> call_items;
            call_items.push_back(lambda);
            for (const auto& init : inits) {
                call_items.push_back(init);
            }

            return expand_datum(make_list(call_items), depth + 1);
        }

        Datum expand_datum(const Datum& d, int depth)
        {
            if (depth > 1000) {
                throw SchemeException::Expander_Error("Macro expansion too deep");
            }

            if (!is_pair(d)) {
                return d;
            }
            if (head_is(d, "quote")) {
                return d;
            }

            std::vector<Datum> items;
            Datum tail(NilAccessor::nil_datum());
            split_list(d, items, tail);
            if (items.empty()) {
                return d;
            }

            if (is_symbol(items[0])) {
                const std::string head = sym_name(items[0]);

                if (head == "and" || head == "or") {
                    return expand_and_or(items, head == "and", depth);
                }
                if (head == "cond") {
                    std::vector<Datum> clauses(items.begin() + 1, items.end());
                    return expand_cond_clauses(clauses, depth);
                }
                if (head == "let") {
                    return expand_let(items, depth, false);
                }
                if (head == "letrec") {
                    return expand_let(items, depth, true);
                }
                if (head == "define-syntax") {
                    throw SchemeException::Expander_Error("define-syntax only allowed at top level");
                }

                auto mit = macros.find(head);
                if (mit != macros.end()) {
                    const Macro& macro = mit->second;
                    std::unordered_set<std::string> lit_set(macro.literals.begin(), macro.literals.end());
                    for (const auto& rule : macro.rules) {
                        std::vector<Datum> pat_items;
                        Datum pat_tail(NilAccessor::nil_datum());
                        split_list(rule.pattern, pat_items, pat_tail);
                        if (pat_items.empty()) {
                            continue;
                        }

                        std::vector<Datum> pat_rest(pat_items.begin() + 1, pat_items.end());
                        Datum pat_args = make_list(pat_rest, pat_tail);

                        std::vector<Datum> in_rest(items.begin() + 1, items.end());
                        Datum in_args = make_list(in_rest, tail);
                        
                        Bindings bindings;
                        if (match_pattern(pat_args, in_args, lit_set, bindings)) {
                            hygiene_map.clear();

                            std::vector<std::string> bound_vec;
                            collect_template_binders(rule.templ, bound_vec);
                            std::unordered_set<std::string> bound(bound_vec.begin(), bound_vec.end());

                            for (const auto& name : bound) {
                                std::string fresh = name + "__" + std::to_string(gensym_counter++);
                                hygiene_map[name] = fresh;
                                aliases[fresh] = name;
                            }

                            std::unordered_set<std::string> reserved;
                            for (const auto& kv : macros) {
                                reserved.insert(kv.first);
                            }

                            std::vector<std::string> free_names;
                            collect_template_free(rule.templ, bindings, bound, reserved, free_names);

                            std::unordered_set<std::string> seen_free;
                            for (const auto& name : free_names) {
                                if (!seen_free.insert(name).second) {
                                    continue;
                                }
                                if (hygiene_map.count(name)) {
                                    continue;
                                }
                                std::string fresh = name + "__" + std::to_string(gensym_counter++);
                                hygiene_map[name] = fresh;
                                aliases[fresh] = name;
                            }

                            Datum expanded = instantiate(rule.templ, bindings);
                            hygiene_map.clear();
                            return expand_datum(expanded, depth + 1);
                        }
                    }

                    throw SchemeException::Expander_Error("No matching syntax-rules clause for " + head);
                }
            }

            std::vector<Datum> out;
            for (const auto& item : items) {
                out.push_back(expand_datum(item, depth + 1));
            }

            return make_list(out, expand_datum(tail, depth + 1));
        }

        void parse_define_syntax(const Datum& d)
        {
            if (!is_pair(d)) {
                throw SchemeException::Expander_Error("Invalid define-syntax");
            }

            std::vector<Datum> items;
            Datum tail(NilAccessor::nil_datum());
            split_list(d, items, tail);
            if (!is_nil(tail) || items.size() != 3) {
                throw SchemeException::Expander_Error("Invalid define-syntax form");
            }
            if (!is_symbol(items[1])) {
                throw SchemeException::Expander_Error("Invalid macro name");
            }

            const std::string macro_name = sym_name(items[1]);
            if (macros.count(macro_name)) {
                throw SchemeException::Expander_Error("Duplicate macro definition");
            }

            const Datum& transformer = items[2];
            if (!head_is(transformer, "syntax-rules")) {
                throw SchemeException::Expander_Error("Only syntax-rules supported");
            }

            std::vector<Datum> sr_items;
            Datum sr_tail(NilAccessor::nil_datum());
            split_list(transformer, sr_items, sr_tail);
            if (!is_nil(sr_tail) || sr_items.size() < 2) {
                throw SchemeException::Expander_Error("Invalid syntax-rules");
            }

            std::vector<Datum> lit_items;
            Datum lit_tail(NilAccessor::nil_datum());
            split_list(sr_items[1], lit_items, lit_tail);
            if (!is_nil(lit_tail)) {
                throw SchemeException::Expander_Error("Invalid literal list");
            }

            std::vector<std::string> literals;
            for (const auto& l : lit_items) {
                if (!is_symbol(l)) {
                    throw SchemeException::Expander_Error("Literal must be symbol");
                }
                literals.push_back(sym_name(l));
            }

            Macro macro;
            macro.literals = literals;
            for (size_t i = 2; i < sr_items.size(); i++) {
                std::vector<Datum> rule_items;
                Datum rule_tail(NilAccessor::nil_datum());
                split_list(sr_items[i], rule_items, rule_tail);
                if (!is_nil(rule_tail) || rule_items.size() != 2) {
                    throw SchemeException::Expander_Error("Invalid syntax-rules clause");
                }

                macro.rules.push_back({rule_items[0], rule_items[1]});
            }

            if (macro.rules.empty()) {
                throw SchemeException::Expander_Error("syntax-rules needs at least one rule");
            }

            macros[macro_name] = macro;
        }
    };

    Expander::Expander() : impl_(std::make_unique<Impl>()) {}
    Expander::~Expander() = default;
    Expander::Expander(Expander&&) noexcept = default;
    Expander& Expander::operator=(Expander&&) noexcept = default;

    std::optional<Datum_Utility::Datum>
    Expander::expand_top_level(const Datum_Utility::Datum& datum)
    {
        // TODO Expander: use impl_ to expand one datum or record a macro definition.
        // Default pass-through lets core-only INTEGRATION tests run before Subtask 5.
        // return datum;
        if (Impl::head_is(datum, "define-syntax")) {
            if (impl_->seen_ordinary) {
                throw SchemeException::Expander_Error("define-syntax after ordinary expression");
            }
            impl_->parse_define_syntax(datum);
            return std::nullopt;
        }
        impl_->seen_ordinary = true;
        return impl_->expand_datum(datum, 0);
    }

    void Expander::register_aliases(Frame::CompileEnv& compile_env) const
    {
        // TODO Expander: register definition-site aliases from impl_ in the compile environment.
        for (const auto& kv : impl_->aliases) {
            compile_env.add_alias(kv.first, kv.second);
        }
    }
}
