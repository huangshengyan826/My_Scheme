#include "Analyzer.h"
#include "Datum.h"
#include "Evaluator.h"
#include "Exception.h"
#include "Frame.h"
#include "Reader.h"
#include "Expander.h"

#include <iostream>
#include <cctype>
#include <cstdio>
#include <memory>
#include <optional>
#include <string>

#ifdef _WIN32
#include <io.h>
#else
#include <unistd.h>
#endif

namespace {
    using namespace Datum_Utility;

    bool skip_trivia(Reader::CharStream& input)
    {
        while (input.peek() != -1) {
            const int character = input.peek();
            if (std::isspace(static_cast<unsigned char>(character))) {
                input.get();
            } else if (character == ';') {
                while (input.peek() != -1 && input.get() != '\n') {}
            } else {
                return true;
            }
        }
        return false;
    }

    bool read_next(Reader::CharStream& input, Datum& value)
    {
        if (!skip_trivia(input)) return false;
        value = Reader::read_datum(input);
        return true;
    }
}

int main()
{
    // Bonus 选项 A：尾递归


    // TODO main interactive loop: connect Reader, Analyzer and Evaluation.
    // After Subtask 5, expand each datum before analysis.
    // std::cerr << "TODO main interactive loop: not implemented\n";
    // return 1;
    const bool interactive =
#ifdef _WIN32
        _isatty(_fileno(stdin)) != 0;
#else
        isatty(fileno(stdin)) != 0;
#endif

    Reader::CharStream input(std::cin);

    Frame::CompileEnv compile_environment;
    std::shared_ptr<Frame::Env> environment;
    try {
        environment = Evaluator::make_global_environment(compile_environment);
    }
    catch (const std::exception& e) {
        std::cerr << "Failed to initialize global environment: " << e.what() << '\n';
        return 1;
    }

    Expander::Expander expander;

    Datum source(NilAccessor::nil_datum());

    while (true) {
        if (interactive) std::cout << "scheme> " << std::flush;
        if (input.peek() == -1) break;
        if (!interactive) std::cout << "scheme> " << std::flush;

        try {
            if (!read_next(input, source)) {
                break;
            }

            auto expanded = expander.expand_top_level(source);
            if (!expanded) {
                continue;
            }

            expander.register_aliases(compile_environment);

            auto ast = Analyzer::analyze(*expanded, compile_environment);
            Datum value = Evaluator::evaluate(*ast.get(), *environment, true);

            if (value.getType() != Datum_Type::D_Void) {
                value.base->write(std::cout);
                std::cout << '\n';
            }
        }
        catch (const std::exception& e) {
            std::cerr << "Error: " << e.what() << '\n';
        }
    }

    return 0;
}