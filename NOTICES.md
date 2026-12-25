# Libraries and notices

The [MIT license](LICENSE) covers the original contributions to this artifact,
including the verification driver, review file, documentation and new proof
code. Pre-existing library code remains subject to its own terms. In particular,
the root license does not grant additional rights to the libraries listed below.

This distribution contains the proof sources and the subset of their supporting libraries used to build the paper's results. The directory names below match the load paths in [_CoqProject](_CoqProject).

| Directory | Purpose | Included notice |
| --- | --- | --- |
| `sets/` | Sets and relations | [MIT, Qinxiang Cao](sets/LICENSE) |
| `fixedpoints/` | Fixed points and order theory | [MIT, Qinxiang Cao](fixedpoints/LICENSE) |
| `coq-record-update/src/` | Record updates | [MIT, Tej Chajed](coq-record-update/LICENSE) |
| `ListLib/`, `MaxMinLib/` | Lists and extrema | No separate license file supplied |
| `graph_lib/` | Graphs, paths and algorithm specifications | No separate license file supplied |
| `monadlib/` | Monadic programs and Hoare logic | No separate license file supplied |

The licenses linked above apply to their respective components. The formalization builds on Chengxi Yang, Shushu Wu, and Qinxiang Cao, [A Formal Framework for Naturally Specifying and Verifying Sequential Algorithms](https://doi.org/10.1007/978-3-031-98208-8_4), TASE 2025.
