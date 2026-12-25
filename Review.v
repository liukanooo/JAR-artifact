(* Inspect the types and logical assumptions of results used in the paper. *)
From Algorithms.Dijkstra Require Import Dijkstra_natural Dijkstra_trace Dijkstra_traditional.
From Algorithms.DFS Require Import DFS_trace DFS_traditional DFS_tree.
From Algorithms.BFS Require Import BFS.
Require Import TraceRecur TraceStatement GhostCode TraceLoop.

(* Ghost equivalence and transfer *)
Check Gequiv_fix.
Print Assumptions Gequiv_fix.
Check Gequiv_while.
Print Assumptions Gequiv_while.
Check Hoare_fromG.
Print Assumptions Hoare_fromG.
Check keepG_while.
Print Assumptions keepG_while.

(* Frames and statement snapshots *)
Check Hoare_trace_in_implies_at.
Print Assumptions Hoare_trace_in_implies_at.
Check Hoare_trace_in_implies_preserve.
Print Assumptions Hoare_trace_in_implies_preserve.
Check Hoare_trace_statement_implies_preserve.
Print Assumptions Hoare_trace_statement_implies_preserve.
Check Hoare_trace_statement_family_preserve.
Print Assumptions Hoare_trace_statement_family_preserve.
Check Hoare_trace_statement_context_empty.
Print Assumptions Hoare_trace_statement_context_empty.

(* Loop boundaries *)
Check Gequiv_snapshot_loop.
Print Assumptions Gequiv_snapshot_loop.
Check snapshot_loop_initial_have.
Print Assumptions snapshot_loop_initial_have.
Check snapshot_loop_step_have.
Print Assumptions snapshot_loop_step_have.
Check snapshot_loop_inner_have.
Print Assumptions snapshot_loop_inner_have.
Check snapshot_loop_have_final.
Print Assumptions snapshot_loop_have_final.

(* DFS reachability and the no-cross-edge proof *)
Check DFS_trace.DFS_visited_reachable.
Print Assumptions DFS_trace.DFS_visited_reachable.
Check DFS_traditional.DFSProof.ContradictionProof.DFS_visited_reachable.
Print Assumptions DFS_traditional.DFSProof.ContradictionProof.DFS_visited_reachable.
Check dfs_tree_spec_local_subtree.
Print Assumptions dfs_tree_spec_local_subtree.
Check dfs_tree_spec_global_subtree.
Print Assumptions dfs_tree_spec_global_subtree.
Check dfs_tree_paper_no_cross_edge.
Print Assumptions dfs_tree_paper_no_cross_edge.
Check dfs_tree_spec_no_cross_edge.
Print Assumptions dfs_tree_spec_no_cross_edge.

(* BFS *)
Check BFS_trace_IH_have.
Print Assumptions BFS_trace_IH_have.
Check BFS_correct.
Print Assumptions BFS_correct.

(* Dijkstra *)
Check Dijkstra_run_evidence.
Print Assumptions Dijkstra_run_evidence.
Check natural_path_induction.
Print Assumptions natural_path_induction.
Check Dijkstra_natural_correct.
Print Assumptions Dijkstra_natural_correct.
Check Dijkstra_trace_only_correct.
Print Assumptions Dijkstra_trace_only_correct.
Check Dijkstra_traditional_correct.
Print Assumptions Dijkstra_traditional_correct.
