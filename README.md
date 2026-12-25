# Trace-based reasoning in algorithmic proofs

This repository accompanies **A Trace-Based Proof Interface for Mechanizing Across-Execution-Time Reasoning in Algorithmic Proofs** by Kan Liu, Chengxi Yang, and Qinxiang Cao.

The Rocq development proves partial correctness of depth-first search (DFS), breadth-first search (BFS), and Dijkstra's algorithm. It formalizes how to record facts at selected execution points, use them later, and transfer the result back to the source program. The proofs concern terminating executions of abstract sequential programs. They make no termination or running-time claim.

## Reproduce the results

Use **Coq 8.20.1** (the release name before the switch to Rocq) with its standard library, and Python 3.9 or later. The tested configuration uses Windows, Coq 8.20.1, OCaml 4.14.2, and Python 3.13. All project libraries needed by the proofs are included. No external datasets, Python packages, network access, or editor extensions are needed during verification.

Start in a fresh checkout or an extracted source archive. Put `coqc`, `coqdep` and `coqchk` from the same installation on `PATH`. Run one command from the repository root.

**Windows**

```powershell
.\build-review.cmd -Check
```

If Coq is outside `PATH`, use `.\build-review.cmd -Check -CoqBin "C:\path\to\Coq\bin"`. The wrapper calls `python.exe`. You can also invoke the Python script directly.

**Python entry point**

```sh
python3 verify.py
```

The script checks the source counts, determines the local dependency order with `coqdep`, rebuilds the sources with `coqc`, and runs `coqchk` on all 31 modules counted in Table 1 and their dependencies. It then compiles [Review.v](Review.v) to report theorem types and assumptions. A successful run exits with status 0 and prints **Verification passed**.

- `.build/sources.txt` lists the 82 source files in compilation order.
- `.build/assumptions.txt` records the output of `Check` and `Print Assumptions`. Each theorem type is followed by its assumptions. Of 27 results checked with Coq 8.20.1, 9 are closed under the global context and 18 report only `Classical_Prop.classic`.
- [_CoqProject](_CoqProject) contains the logical load paths. To inspect a proof interactively, open this repository as the editor workspace after building.

## Where to look

| Paper | Source | Entry points |
| --- | --- | --- |
| §2.1, §6.3 · DFS reachability | [DFS_trace.v](algorithms/DFS/DFS_trace.v) | `DFS_neighbor_visited` proves closure under outgoing edges. `DFS_visited_reachable` establishes reachability. |
| §2.2, §6.2 · Dijkstra | [Dijkstra_natural.v](algorithms/Dijkstra/Dijkstra_natural.v) | Follow `natural_path_induction` through to `Dijkstra_natural_correct`. |
| §2.3, §6.3 · BFS | [BFS.v](algorithms/BFS/BFS.v) | `snapshot_loop_BFS_IH_step` supports the layer induction in `BFS_trace_IH_have`. `BFS_correct` gives the final distance specification. |
| §4 · Ghost state and transfer | [GhostCode.v](tracelib/GhostCode.v) | `Gequiv_fix`, `Gequiv_while`, `Hoare_fromG` |
| §4 · Trace assertions | [TraceLogic.v](tracelib/TraceLogic.v) | Definitions and reasoning rules for historical assertions |
| §4 · Recursive calls | [TraceRecur.v](tracelib/TraceRecur.v) | `Hoare_trace_in_implies_at` |
| §4 · Statement snapshots | [TraceStatement.v](tracelib/TraceStatement.v) | `Hoare_trace_statement_family_preserve`, `Hoare_trace_statement_context_empty` |
| §4 · Loop boundaries | [TraceLoop.v](tracelib/TraceLoop.v) | `snapshot_loop_initial_have`, `snapshot_loop_step_have`, `snapshot_loop_inner_have`, `snapshot_loop_have_final` |
| §5 · Undirected DFS trees | [DFS_tree.v](algorithms/DFS/DFS_tree.v) | `dfs_tree_paper_no_cross_edge` combines the historical facts. `dfs_tree_spec_no_cross_edge` transfers the result to the source program. |

The Dijkstra proofs share [the source program and specification](algorithms/DijkstraSupport/Dijkstra_program.v). The interface proof uses `Dijkstra_run_evidence` from [Dijkstra_trace.v](algorithms/Dijkstra/Dijkstra_trace.v) and proves its own path induction. Compare this with `Dijkstra_traditional_correct` in [Dijkstra_traditional.v](algorithms/Dijkstra/Dijkstra_traditional.v). The [traditional DFS proof](algorithms/DFS/DFS_traditional.v) uses an explicit stack. The BFS case study has one layer-based proof.

## Reproduce Table 1 separately

Run `python verify.py --count-only` (or `python3 verify.py --count-only`). This needs only Python. The script reads the sources, counts blank lines and comments, and fails if a count differs from the paper.

| Component | Files counted | Lines |
| --- | --- | ---: |
| Trace framework | All `.v` files in `tracelib/`, including the program-model variants | 5,497 |
| DFS | `algorithms/DFS/` | 3,289 |
| BFS | `algorithms/BFS/` | 1,133 |
| Dijkstra | `algorithms/Dijkstra/` and `algorithms/DijkstraSupport/` | 3,100 |
| Algorithm utilities | `algorithms/MapLib.v` and `algorithms/Tactics.v` | 34 |
| **Total** | **31 files** | **13,053** |

The 51 library dependencies and the inspection file `Review.v` are outside the table. In particular, `graph_lib/examples/tarjan.v` provides definitions used by `DFS_tree.v`.

The original contributions are available under the [MIT license](LICENSE).
See [NOTICES.md](NOTICES.md) for the included libraries and
[CITATION.cff](CITATION.cff) for citation metadata.
