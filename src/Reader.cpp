#include "Reader.h"
#include "Exception.h"

#include <stdexcept>
#include <cctype>
#include <limits>
#include <numeric>
#include <vector>
#include <functional>

namespace Lexer {
    bool validSymbol(const std::string& symbol)
    {
        // TODO Reader: Which ordinary and peculiar identifiers are valid?
        // throw std::logic_error("Reader identifier recognition is not implemented");
        if (symbol.empty()) {
            return false;
        }
        if (symbol == "+" || symbol == "-" || symbol == "...") {
            return true;
        }
        if (!CharSets::is_initial(symbol[0])) {
            return false;
        }

        for (size_t i = 1; i < symbol.size(); ++i) {
            const char ch = symbol[i];
            if (!(CharSets::is_initial(ch) || CharSets::is_digit(ch) || CharSets::is_special_subsequent(ch))) {
                return false;
            }
        }
        return true;
    }

    bool CharSets::is_digit(char ch)
    {
        // TODO Reader: Which characters are ASCII decimal digits?
        // throw std::logic_error("Reader digit recognition is not implemented");
        return ch >= '0' && ch <= '9';
    }

    bool CharSets::is_hex_digit(char ch)
    {
        // TODO Reader: Which characters are hexadecimal digits?
        // throw std::logic_error("Reader hexadecimal digit recognition is not implemented");
        return is_digit(ch) || (ch >= 'a' && ch <= 'f') || (ch >= 'A' && ch <= 'F');
    }

    bool CharSets::is_initial(char ch)
    {
        // TODO Reader: Which characters may begin an identifier?
        // throw std::logic_error("Reader identifier character rules are not implemented");
        if ((ch >= 'a' && ch <= 'z') || (ch >= 'A' && ch <= 'Z')) {
            return true;
        }

        switch (ch) {
        case '!': case '$': case '%': case '&': case '*': case '/':
        case ':': case '<': case '=': case '>': case '?': case '^':
        case '_': case '~':
            return true;
        default:
            return false;
        }
    }

    bool CharSets::is_special_subsequent(char ch)
    {
        // TODO Reader: Which punctuation may follow an identifier's first character?
        // throw std::logic_error("Reader identifier character rules are not implemented");
        return ch == '+' || ch == '-' || ch == '.' || ch == '@';
    }

    bool CharSets::is_peculiar_identifier(char ch)
    {
        // TODO Reader: Which single special characters are identifiers?
        // throw std::logic_error("Reader peculiar identifiers are not implemented");
        return ch == '+' || ch == '-';
    }

    bool CharSets::is_delimiter(char ch)
    {
        // TODO Reader: Which whitespace and punctuation characters delimit tokens?
        // throw std::logic_error("Reader delimiter recognition is not implemented");
        const unsigned char uc = static_cast<unsigned char>(ch);
        if (std::isspace(uc)) {
            return true;
        }

        switch (ch) {
        case '(': case ')': case '"': case ';': case '\'':
            return true;
        default:
            return false;
        }
    }

    bool digit_check(size_t radix, char ch)
    {
        // TODO Reader: How should a digit be checked against the selected radix?
        // throw std::logic_error("Reader radix digit recognition is not implemented");
        switch (radix) {
        case 2:  return ch == '0' || ch == '1';
        case 8:  return ch >= '0' && ch <= '7';
        case 10: return CharSets::is_digit(ch);
        case 16: return CharSets::is_hex_digit(ch);
        default: return false;
        }
    }

    std::optional<std::variant<int, std::pair<int, int>>>
    validNumber(const std::string& number)
    {
        // TODO Reader: How should integers and exact rational numbers be distinguished?
        // throw std::logic_error("Reader number parsing is not implemented");
        if (number.empty()) {
            return std::nullopt;
        }

        size_t pos = 0;
        size_t radix = 10;
        if (number[0] == '#') {
            if (number.size() < 2) {
                return std::nullopt;
            }
            switch (number[1]) {
            case 'b': radix = 2; break;
            case 'o': radix = 8; break;
            case 'd': radix = 10; break;
            case 'x': radix = 16; break;
            default: return std::nullopt;
            }
            pos = 2;
        }

        bool negative = false;
        if (pos < number.size() && (number[pos] == '+' || number[pos] == '-')) {
            negative = (number[pos] == '-');
            pos++;
        }

        size_t slash = number.find('/', pos);
        if (slash != std::string::npos) {
            if (number.find('/', slash + 1) != std::string::npos) {
                return std::nullopt;
            }
        }

        auto parse_digits = [&](size_t begin, size_t end) -> std::optional<long long> {
            if (begin >= end) {
                return std::nullopt;
            }

            long long value = 0;
            for (size_t i = begin; i < end; i++) {
                const char ch = number[i];
                if (!digit_check(radix, ch)) {
                    return std::nullopt;
                }

                int d;
                if (ch >= '0' && ch <= '9') {
                    d = ch - '0';
                }
                else if (ch >= 'a' && ch <= 'f') {
                    d = ch - 'a' + 10;
                }
                else {
                    d = ch - 'A' + 10;
                }

                value = value * static_cast<long long>(radix) + d;
                if (value > static_cast<long long>(std::numeric_limits<int>::max()) + 1) {
                    return std::nullopt;
                }
            }
            return value;
        };

        if (slash == std::string::npos) {
            auto num = parse_digits(pos, number.size());
            if (!num) {
                return std::nullopt;
            }

            long long v = negative ? -(*num) : *num;
            if (v < std::numeric_limits<int>::min() || v > std::numeric_limits<int>::max()) {
                return std::nullopt;
            }

            return std::variant<int, std::pair<int, int>>(static_cast<int>(v));
        }
        else {
            auto num = parse_digits(pos, slash);
            if (!num) {
                return std::nullopt;
            }

            auto den = parse_digits(slash + 1, number.size());
            if (!den || *den == 0) {
                return std::nullopt;
            }

            if (*den > std::numeric_limits<int>::max()) {
                return std::nullopt;
            }

            long long n = negative ? -(*num) : *num;
            if (n < std::numeric_limits<int>::min() || n > std::numeric_limits<int>::max()) {
                return std::nullopt;
            }

            long long d = *den;
            long long g = std::gcd(n < 0 ? -n : n, d);

            n /= g;
            d /= g;
            if (d > std::numeric_limits<int>::max()) {
                return std::nullopt;
            }

            return std::variant<int, std::pair<int, int>>(std::pair<int, int>(static_cast<int>(n), static_cast<int>(d)));
        }
    }
}

namespace Reader {
    CharStream::CharStream(std::istream& input) : in_(input) {}

    int CharStream::peek() const
    {
        return in_.peek();
    }

    int CharStream::get()
    {
        const int character = in_.get();
        if (character == '\n') ++line_;
        return character;
    }

    Datum read_datum(CharStream& stream)
    {
        // TODO Reader: How should atoms, lists, comments, and abbreviations be read?
        // throw SchemeException::Reader_Error("Reader implementation is incomplete");
        using namespace Datum_Utility;

        auto is_delim_or_eof = [&]() -> bool {
            const int ch = stream.peek();
            if (ch == -1) {
                return true;
            }
            return Lexer::CharSets::is_delimiter(static_cast<char>(ch));
        };

        auto skip_ws_and_comments = [&]() {
            while (stream.peek() != -1) {
                const int ch = stream.peek();
                if (std::isspace(static_cast<unsigned char>(ch))) {
                    stream.get();
                }
                else if (ch == ';') {
                    while (stream.peek() != -1 && stream.get() != '\n') {}
                }
                else {
                    break;
                }
            }
        };

        auto make_list = [&](const std::vector<Datum>& elements, const Datum& tail) -> Datum {
            Datum result = tail;
            for (auto it = elements.rbegin(); it != elements.rend(); it++) {
                result = Datum(std::make_shared<PairDatum>(std::make_pair(*it, result)));
            }
            return result;
        };

        auto read_token = [&]() -> std::string {
            std::string token;
            while (stream.peek() != -1) {
                const int ch = stream.peek();
                if (ch == '(' || ch == ')' || ch == '"' || ch == ';' || ch == '\'' || std::isspace(static_cast<unsigned char>(ch))) {
                    break;
                }
                token.push_back(static_cast<char>(stream.get()));
            }
            return token;
        };

        auto read_string = [&]() -> std::string {
            std::string result;
            while (true) {
                const int ch = stream.get();
                if (ch == -1) {
                    throw SchemeException::Reader_Error("Unterminated string");
                }
                if (ch == '"') {
                    break;
                }
                if (ch == '\\') {
                    const int esc = stream.get();
                    if (esc == -1) {
                        throw SchemeException::Reader_Error("Unterminated escape in string");
                    }

                    switch (esc) {
                    case 'n': result.push_back('\n'); break;
                    case 't': result.push_back('\t'); break;
                    case '\\': result.push_back('\\'); break;
                    case '"': result.push_back('"'); break;
                    default: throw SchemeException::Reader_Error("Invalid escape in string");
                    }
                }
                else {
                    result.push_back(static_cast<char>(ch));
                }
            }
            return result;
        };

        std::function<Datum()> read_any;

        read_any = [&]() -> Datum {
            skip_ws_and_comments();
            const int ch = stream.peek();
            if (ch == -1) {
                throw SchemeException::Reader_Error("Unexpected EOF while reading datum");
            }

            if (ch == '(') {
                stream.get();
                std::vector<Datum> elements;
                Datum tail(NilAccessor::nil_datum());
                bool has_dot = false;

                while (true) {
                    skip_ws_and_comments();
                    const int c = stream.peek();
                    if (c == -1) {
                        throw SchemeException::Reader_Error("Unterminated list");
                    }
                    if (c == ')') {
                        stream.get();
                        break;
                    }
                    if (c == '.') {
                        stream.get();
                        if (!is_delim_or_eof()) {
                            std::string token = ".";
                            token += read_token();

                            if (Lexer::validSymbol(token)) {
                                elements.push_back(Datum(std::make_shared<SymbolDatum>(token)));
                                continue;
                            }

                            throw SchemeException::Reader_Error("Invalid token: " + token);
                        }

                        if (has_dot || elements.empty()) {
                            throw SchemeException::Reader_Error("Invalid dotted pair");
                        }

                        has_dot = true;
                        skip_ws_and_comments();
                        if (stream.peek() == -1) {
                            throw SchemeException::Reader_Error("Missing datum after dot");
                        }

                        tail = read_any();
                        skip_ws_and_comments();
                        if (stream.peek() != ')') {
                            throw SchemeException::Reader_Error("Expected ')' after dotted tail");
                        }

                        stream.get();
                        break;
                    }
                    
                    elements.push_back(read_any());
                }
                return make_list(elements, tail);
            }
            if (ch == ')') {
                throw SchemeException::Reader_Error("Unexpected ')'");
            }
            if (ch == '"') {
                stream.get();
                return Datum(std::make_shared<StringDatum>(read_string()));
            }
            if (ch == '\'') {
                stream.get();
                skip_ws_and_comments();
                if (stream.peek() == -1) {
                    throw SchemeException::Reader_Error("Missing datum after quote");
                }

                Datum quoted = read_any();
                Datum quote_sym(std::make_shared<SymbolDatum>("quote"));
                return Datum(std::make_shared<PairDatum>(
                    std::make_pair(quote_sym, Datum(
                        std::make_shared<PairDatum>(
                            std::make_pair(quoted, NilAccessor::nil_datum()))))));
            }

            // 原子：布尔、字符、数字、符号
            if (ch == '#') {
                stream.get();
                const int next = stream.peek();
                if (next == -1) {
                    throw SchemeException::Reader_Error("Incomplete # token");
                }
                if (next == 't' || next == 'f') {
                    stream.get();
                    if (!is_delim_or_eof()) {
                        throw SchemeException::Reader_Error("Boolean must end at delimiter");
                    }
                    return Datum(std::make_shared<BooleanDatum>(next == 't'));
                }
                if (next == '\\') {
                    stream.get();
                    const int c = stream.get();
                    if (c == -1) {
                        throw SchemeException::Reader_Error("Incomplete character literal");
                    }
                    return Datum(std::make_shared<CharacterDatum>(static_cast<char>(c)));
                }

                std::string token = "#";
                token += read_token();

                auto num = Lexer::validNumber(token);
                if (num) {
                    if (std::holds_alternative<int>(*num)) {
                        return Datum(std::make_shared<IntegerDatum>(std::get<int>(*num)));
                    }

                    auto p = std::get<std::pair<int, int>>(*num);
                    return Datum(std::make_shared<RationalNumberDatum>(p));
                }
                throw SchemeException::Reader_Error("Invalid # token: " + token);
            }

            std::string token = read_token();
            if (token.empty()) {
                throw SchemeException::Reader_Error("Empty token");
            }

            auto num = Lexer::validNumber(token);
            if (num) {
                if (std::holds_alternative<int>(*num)) {
                    return Datum(std::make_shared<IntegerDatum>(std::get<int>(*num)));
                }

                auto p = std::get<std::pair<int, int>>(*num);
                return Datum(std::make_shared<RationalNumberDatum>(p));
            }

            if (Lexer::validSymbol(token)) {
                return Datum(std::make_shared<SymbolDatum>(token));
            }

            throw SchemeException::Reader_Error("Invalid token: " + token);
        };

        return read_any();
    }
}