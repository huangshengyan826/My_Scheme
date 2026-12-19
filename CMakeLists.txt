cmake_minimum_required(VERSION 4.1.2)
project(Scheme_Pro LANGUAGES CXX)

# TODO Subtask 0: configure C++23, libraries, include paths and the executable.
# message(FATAL_ERROR "Subtask 0: complete CMakeLists.txt before building")

set(CMAKE_CXX_STANDARD 23)
set(CMAKE_CXX_STANDARD_REQUIRED ON)
set(CMAKE_CXX_EXTENSIONS OFF)

#基础工具层
add_library(UTILITY
    src/Exception.cpp
    src/Frame.cpp
    src/Datum.cpp
)
target_include_directories(UTILITY PUBLIC ${CMAKE_CURRENT_SOURCE_DIR}/include)

# 解释器主体库
add_library(SCHEME_LIB
    src/Reader.cpp
    src/Analyzer.cpp
    src/Evaluator.cpp
    src/Expander.cpp
)
target_include_directories(SCHEME_LIB PUBLIC ${CMAKE_CURRENT_SOURCE_DIR}/include)
target_link_libraries(SCHEME_LIB PUBLIC UTILITY)

# 交互式解释器程序 REPL
add_executable(SCHEME_INT src/main.cpp)
target_link_libraries(SCHEME_INT PRIVATE SCHEME_LIB)

# code: OJ 驱动入口，输出到仓库根目录
add_executable(code src/oj_main.cpp)
target_link_libraries(code PRIVATE SCHEME_LIB)
set_target_properties(code PROPERTIES RUNTIME_OUTPUT_DIRECTORY ${CMAKE_SOURCE_DIR})