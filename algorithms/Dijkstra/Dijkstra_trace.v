(** Dijkstra：第二个审核文件，直接操作 trace 的完整证明。

    三个审核入口：
      Dijkstra_natural.v     使用 have / statement snapshot 接口，按自然证明展开；
      Dijkstra_trace.v       本文件，显式取快照并比较发生顺序；
      Dijkstra_traditional.v 当前状态不变量与传统贪心论证。

    建议先读本文件的 path_prefix_upper_bound，再看 transport_prefix_bound。
    完整源程序正确性入口是文件末尾的 Dijkstra_trace_only_correct。
    后半部保留数值稳定性、路径实现、执行证据及 ghost 擦除的完整证明，
    分节组织，审核主路径归纳时可以折叠。这里不要求跳到多个辅助文件。
    三个版本共享的程序定义与历史基础引理位于 DijkstraSupport/Dijkstra_program.v。
    Dijkstra_natural.v 仅复用本文件的执行证据，不调用这里的路径上界或最终正确性。
*)
(** Dijkstra：按路径归纳，引用执行中记录的松弛前后状态。

    这里对应 rebuttal A.5–10 的自然语言论证。建议先读本文件的
    path_prefix_upper_bound；遇到 N3，再回看 transport_prefix_bound。
    辅助引理在文件中先出现，是 Rocq 的定义依赖要求，不是论证的阅读顺序。

    自然语言主线及代码位置：
      N1 空路径／源点 → path_prefix_upper_bound 的基例；
      N2 对较短前缀使用归纳假设 → 同一定理中的 IH；
      N3 将前缀上界传到下一条边松弛前 → transport_prefix_bound 的两个分支；
      N4 用局部松弛保证扩展一条边 → path_prefix_upper_bound 的 Hlocal；
      N5 将最后一次松弛后的上界传到终态 → final_distance_below_every_path；
      N6 用距离的路径实现性质补足另一方向 → path_trace_distance_correct。
    本文件的执行证据部分 负责 N0（证明这些执行事实确实成立）和
    N7（擦除记录用的 ghost 状态，得到原程序的正确性）。

    当前正文采用同一个加强：对任意有效路径 p 证明 dist <= weight(p)，
    再取最小值；取 p 为最短路径就是文中的上界。这个加强避免另证
    “最短路径的前缀仍最短”。归纳沿路径结构进行，并不要求松弛按路径顺序发生。

    当前历史接口使用具体的 In (tag, state) tr 见证，未在本文件中直接调用
    论文的 have／Trace-Statement-Implies 规则；局部保证与事件存在性由
    本文件后半部的 Hoare 证明提供。这里体现的是论证步骤与依赖的对应。
    本文件不调用旧的 cut／贪心最短性定理。
*)
Require Import Coq.Lists.List.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Logic.Classical_Prop.
Require Import Coq.micromega.Psatz.
Require Import SetsClass.SetsClass.
From MonadLib.StateRelMonad Require Import StateRelBasic StateRelHoare.
From GraphLib Require Import graph_basic reachable_basic path epath Zweight.
From MaxMinLib Require Import MaxMin Interface.
From Algorithms.DijkstraSupport Require Import Dijkstra_program.

Import SetsNotation.
Local Open Scope sets.
Local Open Scope Z.

(** ** 一次真实松弛的语义与成对记录
    transition 写的是赋值的精确效果，尚未推导任何上界。
    occurrence 除了两个 tag，还要求：同一条边、同一次更新、同一个连续
    trace 片段。不能用两个各自存在的同名 tag 代替这个发生性证据。 *)
Section OccurrenceSemantics.
Context {G V E: Type} {pg: Graph G V E} {ew: EdgeWeight G E} (g: G).

Definition relaxation_transition (u: V) (e: E) (v: V)
    (before after: @St V): Prop :=
  visited after = visited before /\
  dist after v = Z_op_min (dist before v)
    (Z_op_plus (dist before u) (weight g e)) /\
  forall x, x <> v -> dist after x = dist before x.

Record relaxation_occurrence (tr: list (@Tag V E * @St V))
    (u: V) (e: E) (v: V) (before after: @St V): Prop := {
  occurrence_edge: step_aux g e u v;
  occurrence_selected: visited before u;
  occurrence_update: relaxation_transition u e v before after;
  occurrence_segment: exists prefix suffix,
    tr = prefix ++ (RelaxBefore u e v, before) ::
                   (RelaxAfter u e v, after) :: suffix
}.

(** 每个已记录标签都属于一个完整语句片段。
    不变量只在完整松弛语句的边界维护；单独 emit before 的中间状态尚不满足它。 *)
Definition certified_history (tr: list (@Tag V E * @St V)): Prop :=
  forall tag snapshot, In (tag, snapshot) tr ->
    match tag with
    | RelaxBefore u e v => exists after, relaxation_occurrence tr u e v snapshot after
    | RelaxAfter u e v => exists before, relaxation_occurrence tr u e v before snapshot
    end.

Lemma occurrence_extend:
  forall tr more u e v before after,
    relaxation_occurrence tr u e v before after ->
    relaxation_occurrence (tr ++ more) u e v before after.
Proof.
  intros tr more u e v before after [Hedge Hselected Hupdate [prefix [suffix Htr]]].
  constructor; auto.
  exists prefix, (suffix ++ more). rewrite Htr.
  repeat rewrite <- app_assoc. reflexivity.
Qed.

Lemma occurrence_members:
  forall tr u e v before after,
    relaxation_occurrence tr u e v before after ->
    In (RelaxBefore u e v, before) tr /\ In (RelaxAfter u e v, after) tr.
Proof.
  intros tr u e v before after [_ _ _ [prefix [suffix Htr]]].
  rewrite Htr. split; apply in_or_app; right; simpl; auto.
Qed.

Lemma transition_local_bound:
  forall u e v before after,
    relaxation_transition u e v before after ->
    Z_op_le (dist after v) (Z_op_plus (dist before u) (weight g e)).
Proof.
  intros u e v before after [_ [Htarget _]].
  rewrite Htarget. apply Z_op_le_min_le_r.
Qed.

Lemma certified_history_append_relaxation:
  forall tr u e v before after,
    certified_history tr -> step_aux g e u v -> visited before u ->
    relaxation_transition u e v before after ->
    certified_history
      ((tr ++ (RelaxBefore u e v, before)::nil) ++
       (RelaxAfter u e v, after)::nil).
Proof.
  intros tr u e v before after Hhistory Hedge Hselected Hupdate.
  assert (Hocc: relaxation_occurrence
    ((tr ++ (RelaxBefore u e v, before)::nil) ++
     (RelaxAfter u e v, after)::nil) u e v before after).
  { constructor; auto. exists tr, nil.
    rewrite <- app_assoc. reflexivity. }
  intros tag snapshot Hin.
  apply in_app_iff in Hin as [Hin|Hin].
  - apply in_app_iff in Hin as [Hin|Hin].
    + specialize (Hhistory tag snapshot Hin).
      destruct tag as [x ed y|x ed y]; destruct Hhistory as [other Hold];
        exists other; apply occurrence_extend, occurrence_extend; exact Hold.
    + destruct Hin as [Heq|[]]. inversion Heq; subst.
      exists after; exact Hocc.
  - destruct Hin as [Heq|[]]. inversion Heq; subst.
    exists before; exact Hocc.
Qed.
End OccurrenceSemantics.

Section PathProof.
Context {G V E: Type}
        {pg: Graph G V E} {gv: GValid G}
        {P: Type} {path: Path G V E P}
        {emptypath: EmptyPath G V E P path}
        {singlepath: SinglePath G V E P path}
        {concatpath: ConcatPath G V E P path}
        {destruct1npath: Destruct1nPath G V E P path emptypath singlepath concatpath}
        {ew: EdgeWeight G E}
        (g: G) (src: V).

(** 固定一次已终止执行的终态 final 和完整记录 tr，再做下面的数学归纳。
    这不是沿程序运行的各轮循环归纳，也不在这里证明程序一定终止。
    dist 的类型是 option Z：Some z 表示有限值 z，None 表示正无穷；
    所有不等式／加法均使用库中的扩展整数运算。 *)
Context (final: @St V) (tr: list (@Tag V E * @St V)).

(** N0：主论证需要的八项执行事实。这里将它们作为一个接口使用；
    本文件的执行证据部分 的 Dijkstra_run_evidence 逐项证明该接口，
    所以最终程序正确性定理不会额外假设 run_evidence。
    尤其不能用“已选中顶点的距离已经最短”证明稳定性，否则会循环论证；
    re_selected_stable 来自 visited／unvisited 的数值次序与非负边权。 *)
Record run_evidence: Prop := {
  (* 两部分：记录中较晚的距离 <= 较早的距离；终态距离 <= 每个记录值。 *)
  re_monotone: dist_monotonicity_inv (final, tr);
  (* 某快照中已选中的顶点，距离从该快照到终态不变；N3 的逆序分支用它。 *)
  re_selected_stable:
    forall tag s v,
      In (tag, s) tr -> visited s v -> dist final v = dist s v;
  (* N1：源点初始化为 0，此后距离只降不升，因此在任意快照都 <= 0。 *)
  re_source_history:
    forall tag s, In (tag, s) tr -> Z_op_le (dist s src) (Some 0);
  re_source_final: Z_op_le (dist final src) (Some 0);
  (* 覆盖性只交付 before 标签存在。完整调用与前后状态另由 re_history 还原，
     局部不等式随后从调用的精确更新推出，不在这里预先打包。 *)
  re_relaxation_tags:
    forall u e v,
      visited final u -> step_aux g e u v ->
      exists before, In (RelaxBefore u e v, before) tr;
  (* N6：每个有限距离都有一条真实路径实现该权重，提供“不能低于最短值”。 *)
  re_paths: dist_has_path g src final;
  (* N2 取事件时使用：每个可达顶点最终都已选中；来源是程序退出条件。 *)
  re_coverage: reachable_visited g src final;
  (* 标签真实性：每个 tag 都能还原成完整的一次松弛，包含精确更新及成对边界。 *)
  re_history: certified_history g tr
}.

(** 给直接 trace 版保留的便捷引理。
    现在顺序是：标签存在 -> 标签真实性 -> 同一次松弛 -> 推导局部上界。 *)
Lemma recorded_relaxation_bounds:
  run_evidence -> forall u e v,
  visited final u -> step_aux g e u v ->
  exists before after,
    In (RelaxBefore u e v, before) tr /\
    In (RelaxAfter u e v, after) tr /\ visited before u /\
    Z_op_le (dist after v) (Z_op_plus (dist before u) (weight g e)).
Proof.
  intros Hrun u e v Hvisited Hstep.
  destruct (re_relaxation_tags Hrun u e v Hvisited Hstep) as [before Hb].
  destruct (re_history Hrun _ _ Hb) as [after Hocc].
  pose proof (occurrence_members g tr u e v before after Hocc) as [Hbefore Hafter].
  destruct Hocc as [Hedge Hselected Hupdate Hsegment].
  exists before, after; split; [exact Hbefore|].
  split; [exact Hafter|]. split; [exact Hselected|].
  eapply transition_local_bound; exact Hupdate.
Qed.

(** N3 的记录列表工具：两个已有见证要么相同，要么有一个先于另一个。
    trace_event_before 表示记录中的先后位置；不需要假设事件唯一。
    此处对 tr 的列表归纳仅用于比较位置，不是算法正确性的主归纳。 *)
Lemma recorded_events_order:
  forall first second,
    In first tr -> In second tr ->
    first = second \/
    trace_event_before first second tr \/
    trace_event_before second first tr.
Proof.
  intros first second.
  induction tr as [|head tail IH]; simpl; intros Hfirst Hsecond.
  - contradiction.
  - destruct Hfirst as [Hfirst | Hfirst];
      destruct Hsecond as [Hsecond | Hsecond].
    + left; congruence.
    + subst head. right; left.
      exists nil, tail; simpl; auto.
    + subst head. right; right.
      exists nil, tail; simpl; auto.
    + destruct (IH Hfirst Hsecond) as [Heq | [Horder | Horder]].
      * left; exact Heq.
      * right; left.
        destruct Horder as [prefix [suffix [Htail Hin]]].
        exists (head :: prefix), suffix; simpl; subst; auto.
      * right; right.
        destruct Horder as [prefix [suffix [Htail Hin]]].
        exists (head :: prefix), suffix; simpl; subst; auto.
Qed.

(** N3：对应“还需证明 dist_{t_-(x,y)}(x) <= d(src,x)”这一句。
    变量对照（edge 是边标识；图可能有多条边，不能只记端点）：
      prefix_state = 前缀上界所使用的、进入 x 的某次松弛后快照；
                     自然证明取前缀末边对应的 t_+(u,x)；
      before       = t_-(x,y)：当前要扩展的边松弛前的快照；
      bound        = 前缀路径权重；若前缀最短，就是 d(src,x)；
      Hbound       = 归纳假设已经提供的 dist_prefix_state(x) <= bound。
    目标是把 Hbound 改写成 dist_before(x) <= bound。
    两个快照的存在先由 N0 给出；下面才比较它们的时间顺序。 *)
Lemma transport_prefix_bound:
  run_evidence ->
  forall u previous_edge x next_edge y prefix_state before bound,
    In (RelaxAfter u previous_edge x, prefix_state) tr ->
    In (RelaxBefore x next_edge y, before) tr ->
    visited before x ->
    Z_op_le (dist prefix_state x) bound ->
    Z_op_le (dist before x) bound.
Proof.
  intros Hevidence u previous_edge x next_edge y prefix_state before bound
    Hprefix Hbefore Hselected Hbound.
  destruct (recorded_events_order
    (RelaxAfter u previous_edge x, prefix_state)
    (RelaxBefore x next_edge y, before) Hprefix Hbefore)
    as [Heq | [Hforward | Hreverse]].
  (* RelaxAfter 与 RelaxBefore 是不同的标签构造子，因此不会是同一事件。 *)
  { discriminate Heq. }
  - (* N3a：t_+(u,x) 在前，t_-(x,y) 在后。
       距离单调不增直接给出：
         dist_before(x) <= dist_prefix_state(x) <= bound。 *)
    eapply Z_op_le_trans; [|exact Hbound].
    pose proof (Dist_Monotonicity tr _ _
      (proj1 (re_monotone Hevidence)) Hforward) as Hdecrease.
    exact (Hdecrease x).
  - (* N3b：t_-(x,y) 反而在前，t_+(u,x) 在后。
       单调性只能给出相反方向，不能单独把上界往前传。
       此时 x 在 before 中已选中，用稳定性得到 dist_before(x)=dist_final(x)。
       再用单调性夹住中间值：
         dist_final(x) <= dist_prefix_state(x) <= dist_before(x)。
       因此两个快照中 x 的距离相等，Hbound 才能传回 before。 *)
    assert (Hsame: dist prefix_state x = dist before x).
    {
      apply Z_op_le_antisym.
      - (* 较晚的 prefix_state <= 较早的 before。 *)
        pose proof (Dist_Monotonicity tr _ _
          (proj1 (re_monotone Hevidence)) Hreverse) as Hdecrease.
        exact (Hdecrease x).
      - (* before = final <= prefix_state；等号来自已选中后的稳定性。 *)
        rewrite <- (re_selected_stable Hevidence _ _ x Hbefore Hselected).
        exact ((proj2 (re_monotone Hevidence)) _ Hprefix x).
    }
    rewrite <- Hsame; exact Hbound.
Qed.

(** N1–N4 的归纳命题，保存两类证据之一：p 为空且 v=src；或者存在一个
    进入 v 的松弛后快照，其中 dist(v) <= weight(p)。后一类保存历史上界，
    其类型本身没有要求 p 非空。
    注意：这个谓词本身没有规定见证边 e 一定是 p 的最后一条边；
    下方归纳步用 exists x, edge, after 构造的见证确实来自新添的最后一条边。
    归纳过程中不需要维护“所有已选中顶点都已得到最短距离”。 *)
Definition path_prefix_bound (p: list E) (v: V): Prop :=
  (p = nil /\ v = src) \/
  exists u e snapshot,
    In (RelaxAfter u e v, snapshot) tr /\
    Z_op_le (dist snapshot v) (epath_weight g p).

(** 主阅读入口：沿 src --prefix--> x --edge--> y，从前缀扩展一条边。
    IH 是路径归纳假设，与程序当前处理了多少轮／哪些顶点无关。 *)
Theorem path_prefix_upper_bound:
  run_evidence ->
  forall p v, valid_epath g src p v -> path_prefix_bound p v.
Proof.
  intros Hevidence p v Hpath.
  (* 库的路径归纳规则允许任意起点 start；额外传 start=src，
     使归纳假设可以使用同一个源点。这里没有改变我们要证明的路径起点。 *)
  assert (Hgeneral:
    forall start p v,
      valid_epath g start p v -> start = src -> path_prefix_bound p v).
  {
    apply (valid_epath_ind_n1 g
      (fun start p v => start = src -> path_prefix_bound p v)).
    - (* N1：空路径停在 src。此处保存空路径这一事实；真正需要数值上界时，
         使用源点距离 <= 0（见下面空前缀分支，以及 N5 的空路径分支）。 *)
      intros start Hstart. left; split; auto.
    - (* N2：给定有效前缀 prefix: src -> x、归纳假设 IH 和边 edge: x -> y。
         这是对路径“追加最后一条边”的归纳步。 *)
      intros start prefix x y edge Hprefix IH Hstep Hstart.
      subst start.
      specialize (IH eq_refl).
      (* 对应“终止执行中，可达顶点都会被选中，其出边都会被松弛”。
         prefix 证明 x 可达；退出覆盖性先给出最终 visited x，
         再取当前边的 before / after。这里只获得事件，不预设它们的顺序。 *)
      assert (Hvisited: visited final x).
      { apply (re_coverage Hevidence).
        eapply valid_epath_reachable; exact Hprefix. }
      destruct (recorded_relaxation_bounds Hevidence x edge y Hvisited Hstep)
        as [before [after [Hbefore [Hafter [Hselected Hlocal]]]]].
      (* 单独提出本次松弛起点 x 的上界：dist_before(x) <= weight(prefix)。 *)
      assert (Hsource_bound:
        Z_op_le (dist before x) (epath_weight g prefix)).
      {
        destruct IH as [[Hnil Hx] | [u [previous_edge [snapshot [Hsnapshot Hbound]]]]].
        - (* N1 的数值部分：prefix 为空，则 x=src、权重=0；
             初始化加单调性给出该 before 快照中的源点上界。 *)
          subst prefix x. rewrite epath_weight_nil.
          exact (re_source_history Hevidence _ _ Hbefore).
        - (* N3：IH 给出前缀某次松弛后的上界；调用上面的 N3a / N3b
             两个时间分支，把它传到当前边的 before。 *)
          eapply transport_prefix_bound; eauto.
      }
      (* N4：把当前边松弛后的 after 作为扩展路径的见证。
         Hlocal 给 dist_after(y) <= dist_before(x)+w(edge)；
         Hsource_bound 给 dist_before(x) <= weight(prefix)；
         合并得到 dist_after(y) <= weight(prefix)+w(edge)
                              = weight(prefix ++ [edge])。
         上界证明到此完成一步，没有调用“选择最小顶点即已最短”的结论。 *)
      right; exists x, edge, after; split; [exact Hafter|].
      rewrite epath_weight_app_assoc, epath_weight_single.
      eapply Z_op_le_trans; [exact Hlocal|].
      apply Z_op_plus_mono; [exact Hsource_bound|apply Z_op_le_refl].
  }
  eapply Hgeneral; eauto.
Qed.

(** N5：对应“距离单调性再给出终态上界”。
    路径归纳先得到历史快照中的上界，再统一传到 final。
    由此得到对每条有效路径 p 都成立的 dist_final(v) <= weight(p)。 *)
Theorem final_distance_below_every_path:
  run_evidence ->
  forall p v, valid_epath g src p v ->
    Z_op_le (dist final v) (epath_weight g p).
Proof.
  intros Hevidence p v Hpath.
  destruct (path_prefix_upper_bound Hevidence p v Hpath)
    as [[Hp Hv] | [u [e [snapshot [Hin Hbound]]]]].
  - (* 空路径没有最后一条边，直接使用终态源点距离 <= 0。 *)
    subst p v. rewrite epath_weight_nil.
    exact (re_source_final Hevidence).
  - (* 历史见证分支：dist_final(v) <= dist_snapshot(v) <= weight(p)。 *)
    eapply Z_op_le_trans; [|exact Hbound].
    exact ((proj2 (re_monotone Hevidence)) _ Hin v).
Qed.

(** N6：对应“另一方向由每个有限距离都是真实路径的权重得到”。
    N5 已证明终态距离 <= 所有路径权重；若终态距离有限，re_paths 给出
    一条权重正好等于它的路径，因此该距离就是路径权重的最小值。
    distance_correct 沿用原 artifact 的最小值关系，结论针对可达顶点。
    这里保留库允许的 None／正无穷分支，没有另加所有边权有限的假设。 *)
Theorem path_trace_distance_correct:
  run_evidence -> distance_correct g src final.
Proof.
  intros Hevidence v Hreachable.
  destruct (dist final v) as [z|] eqn:Hdistance.
  - (* 有限值 z：取实现 z 的路径 p；对任意竞争路径 q 用 N5，证明 p 最小。 *)
    destruct (re_paths Hevidence v z Hdistance) as [p [Hpath Hweight]].
    left; split.
    + exists p; split; [split|]; auto.
      intros q Hq.
      rewrite Hweight, <- Hdistance.
      apply final_distance_below_every_path; auto.
    + apply Z_op_le_none_r.
  - (* 正无穷：N5 说明每条路径的权重都 >= 正无穷，
         因而满足同一个扩展整数最小值规格中的无穷分支。 *)
    right; split; [|reflexivity].
    intros p Hp.
    rewrite <- Hdistance.
    apply final_distance_below_every_path; auto.
Qed.

End PathProof.


(* 主线之后的辅助部分 N0：选点顺序与已选距离的稳定性。

   本文件回答主证明 N3 中的一句自然语言推理：
     “如果 x 已经被选中过，那么后续松弛不会再改变它的距离。”
   这里必须先独立证明这句话，不能以“x 的距离已经最短”为理由，
   否则用它证明最短性会形成循环。下面只比较当前距离数值，
   不使用路径、最短距离不变量或原来的最终正确性定理。

   证明链是：选择未访问顶点中的最小者 -> 得到 pivot_max ->
   非负边上的松弛保持所有已访问距离 -> 后续步骤继续保持此性质。
   本文件的执行证据部分 再把这些单步事实串成整段执行的稳定性，
   本文件的路径归纳部分 的 N3 才使用那一整段执行的结论。

   Some z 表示有限距离 z，None 表示无穷大；所有比较、加法和最小值
   都使用原程序的 option Z 运算，因此这里没有额外假定距离或边权有限。 *)
Require Import Coq.ZArith.ZArith.
Require Import Coq.micromega.Lia.
Require Import SetsClass.SetsClass.
From RecordUpdate Require Import RecordUpdate.
From MaxMinLib Require Import MaxMin Interface.
From TraceLib Require Import MapLib.
From Algorithms.DijkstraSupport Require Import Dijkstra_program.

Import SetsNotation.
Local Open Scope sets.
Local Open Scope map_scope.
Local Open Scope Z.

Section SelectionOrder.
Context {V : Type} {eq_dec : EqDec V eq}.

(* 任一已访问点的距离 <= 任一未访问点的距离。
   这是“两个集合之间的数值次序”，不是“已访问点已经最短”。 *)
Definition separated (s : @St V) : Prop :=
  forall x y, visited s x -> ~ visited s y ->
    Z_op_le (dist s x) (dist s y).

(* u 是本轮刚选中并标为 visited 的点。
   它的距离 >= 所有已访问点的距离，包括 u 自身。
   u 原先在未访问集合中取最小，加入已访问集合后却取最大；
   两句话对应不同的集合，并不矛盾。 *)
Definition pivot_max (u : V) (s : @St V) : Prop :=
  visited s u /\ forall x, visited s x -> Z_op_le (dist s x) (dist s u).

(* 以下两个定义是 visit 和一次 relax 的状态更新结果：
   visit 只增加 visited，relax 只将目标 v 的距离取更小值。 *)
Definition visit_state (u : V) (s : @St V) : St :=
  s <| visited ::= fun vs => vs ∪ [u] |>.

Definition relax_state (u v : V) (w : option Z) (s : @St V) : St :=
  s <| dist ::= fun d => v !-> Z_op_min (d v) (Z_op_plus (d u) w); d |>.

(* 三个数值事实分别对应：较小候选不变、非负加法不减、
   若两个候选都 >= x，那么其最小值也 >= x。它们包含 None 情形。 *)
Lemma option_min_absorb_left :
  forall a b, Z_op_le a b -> Z_op_min a b = a.
Proof.
  intros [a|] [b|]; simpl; intros H; try contradiction; try reflexivity.
  now rewrite Z.min_l.
Qed.

Lemma option_plus_nonnegative :
  forall a w, Z_op_le (Some 0) w -> Z_op_le a (Z_op_plus a w).
Proof.
  intros [a|] [w|]; simpl; intros; auto; lia.
Qed.

Lemma option_min_lower_bound :
  forall x a b,
    Z_op_le x a -> Z_op_le x b -> Z_op_le x (Z_op_min a b).
Proof.
  intros [x|] [a|] [b|]; simpl; intros; auto; try contradiction.
  apply Z.min_glb; assumption.
Qed.

(* 初态没有已访问点，所以 separated 在初态真空成立。 *)
Lemma initial_separated (src : V) : separated (initSt src).
Proof.
  unfold separated, initSt; simpl.
  intros x y Hx; contradiction.
Qed.

(* 选点步骤：原有 separated 加上“u 是未访问点中的最小者”，
   足以在标记 u 后同时得到新的 separated 与本轮 pivot_max。
   这里还没有处理 u 的任何出边，也没有作最短性推理。 *)
Lemma visit_minimum_preserves_selection_order :
  forall s u,
    separated s ->
    min_object_of_subset Z_op_le (unvisited s) (dist s) u ->
    separated (visit_state u s) /\ pivot_max u (visit_state u s).
Proof.
  intros s u Hsep [Hu Hmin].
  unfold separated, pivot_max, visit_state; simpl.
  unfold unvisited in Hu, Hmin.
  sets_unfold in Hu.
  sets_unfold in Hmin.
  sets_unfold.
  split.
  (* 新的已访问点 x 分两种：原先就在集合中，或刚加入的 u。 *)
  - intros x y [Hx|Hx] Hy.
    + apply Hsep; tauto.
    + subst x. apply Hmin; tauto.
  - split; [right; reflexivity|].
    (* 原已访问点 <= 原未访问点 u，来自旧 separated；
       x = u 时只需距离的自反性。 *)
    intros x [Hx|Hx].
    + apply Hsep; assumption.
    + subst x; apply Z_op_le_refl.
Qed.

(* 松弛不会改变 visited 集合。 *)
Lemma relax_visited_unchanged :
  forall s u v w, visited (relax_state u v w s) = visited s.
Proof. reflexivity. Qed.

(* 独立稳定性的关键单步结论：本轮从 u 松弛任意目标 v 时，
   所有已访问点 x 的距离都不变。证明只需 pivot_max 与边权非负，
   连 separated 都不是这一条引理的前提。 *)
Lemma relax_selected_distance_stable :
  forall s u v w,
    pivot_max u s ->
    Z_op_le (Some 0) w ->
    forall x, visited s x -> dist (relax_state u v w s) x = dist s x.
Proof.
  intros s u v w [Hu Hmax] Hw x Hx.
  unfold relax_state; simpl; unfold t_set.
  destruct (equiv_dec v x) as [Heq|Hneq].
  (* 若本次恰好更新已访问点 x，则
       dist x <= dist u <= dist u + w，
     所以 min (dist x) (dist u + w) = dist x。
     第一处 <= 来自 pivot_max，第二处来自 w >= 0。 *)
  - assert (v = x) by congruence; subst v.
    apply option_min_absorb_left.
    eapply Z_op_le_trans; [apply Hmax; exact Hx|].
    apply option_plus_nonnegative; exact Hw.
  (* 若更新目标不是 x，映射更新根本不触及 dist x。 *)
  - reflexivity.
Qed.

(* 还需恢复 separated，下一轮才能继续从相同的前提出发。 *)
Lemma relax_preserves_separated :
  forall s u v w,
    separated s -> pivot_max u s -> Z_op_le (Some 0) w ->
    separated (relax_state u v w s).
Proof.
  intros s u v w Hsep Hp Hw x y Hx Hy.
  change (visited s x) in Hx.
  change (~ visited s y) in Hy.
  (* 已访问点 x 的左端距离先用刚证明的稳定性还原。 *)
  rewrite (relax_selected_distance_stable s u v w Hp Hw x Hx).
  unfold relax_state; simpl; unfold t_set.
  destruct (equiv_dec v y) as [Heq|Hneq].
  (* 如果未访问点 y 被更新，新的 dist y 是两个候选的最小值。
     旧 dist y >= dist x 来自 separated；
     新候选 dist u + w >= dist x 来自 pivot_max 与非负边权。
     因此取最小后仍然 >= dist x。 *)
  - assert (v = y) by congruence; subst v.
    apply option_min_lower_bound.
    + apply Hsep; assumption.
    + destruct Hp as [Hu Hmax].
      eapply Z_op_le_trans; [apply Hmax; exact Hx|].
      apply option_plus_nonnegative; exact Hw.
  (* y 未被更新时，直接沿用原来的 separated。 *)
  - apply Hsep; assumption.
Qed.

(* 本轮处理其余出边还需要 pivot_max：已访问 x 和 u 都不变，
   因而 dist x <= dist u 继续成立。 *)
Lemma relax_preserves_pivot_max :
  forall s u v w,
    pivot_max u s -> Z_op_le (Some 0) w ->
    pivot_max u (relax_state u v w s).
Proof.
  intros s u v w Hp Hw.
  destruct Hp as [Hu Hmax].
  split; [exact Hu|].
  intros x Hx.
  change (visited s x) in Hx.
  rewrite (relax_selected_distance_stable s u v w (conj Hu Hmax) Hw x Hx).
  rewrite (relax_selected_distance_stable s u v w (conj Hu Hmax) Hw u Hu).
  apply Hmax; exact Hx.
Qed.

(* 将四项单步结果打包交给实际程序证明：
   集合间次序、本轮 pivot 次序、visited 不变、所有已访问距离不变。
   它们支持 N0 的执行不变量；主路径归纳不在本文件中进行。 *)
Lemma relax_preserves_selection_order :
  forall s u v w,
    separated s -> pivot_max u s -> Z_op_le (Some 0) w ->
    separated (relax_state u v w s) /\
    pivot_max u (relax_state u v w s) /\
    visited (relax_state u v w s) = visited s /\
    (forall x, visited s x -> dist (relax_state u v w s) x = dist s x).
Proof.
  intros s u v w Hsep Hp Hw.
  split; [apply relax_preserves_separated; assumption|].
  split; [apply relax_preserves_pivot_max; assumption|].
  split; [apply relax_visited_unchanged|].
  apply relax_selected_distance_stable; assumption.
Qed.

End SelectionOrder.


(** 辅助部分 N0：路径实现与终态覆盖。

    主文件 本文件的路径归纳部分 从任意路径出发，最终证明
    “终态距离 <= 每条路径的权重”（N1--N5）。本文件准备两项配套事实：

    1. Dijkstra_path_realization：每个有限距离确实是一条路径的权重。
       这排除“距离小于所有路径，却不是任何路径的长度”的情况，供 N6
       把“距离不超过任意路径权重”与实现该数值的路径合起来，得到最小值。
    2. Dijkstra_trace_coverage：终态访问过所有从源点可达的顶点。
       N2--N4 处理路径的下一条边时，先用它确认前缀端点已被选中过，
       再由 本文件的执行证据部分 提供该出边的真实松弛记录。

    本文件复用旧文件中的局部路径保持引理与退出覆盖定理，
    不使用“已选顶点距离最短”的旧不变量，也不调用 cut 正确性定理。
    这里是辅助的程序循环证明；主论证的路径结构归纳在 trace_path 中。 *)
Require Import Coq.Lists.List.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Classes.Morphisms.
Require Import Coq.Logic.Classical_Prop.
Require Import Coq.Logic.Classical_Pred_Type.
Require Import Coq.micromega.Psatz.
Require Import SetsClass.SetsClass.
From RecordUpdate Require Import RecordUpdate.
From MonadLib.StateRelMonad Require Import StateRelBasic StateRelHoare FixpointLib.
From TraceLib Require Import TraceBasic TraceLogic TraceStatement CommonTactics MapLib.
From GraphLib Require Import graph_basic reachable_basic path path_basic epath Zweight.
From GraphLib Require Import floyd dijkstra.
From MaxMinLib Require Import MaxMin Interface.

Import SetsNotation.
Import MonadNotation.
Local Open Scope sets.
Local Open Scope monad.
Local Open Scope map_scope.
Local Open Scope Z.

From Algorithms.DijkstraSupport Require Import Dijkstra_program.

Section PathSupport.

Context {G V E: Type}
        {pg: Graph G V E}
        {gv: GValid G}
        {step_valid: StepValid G V E}
        {step_aux_unique: StepUniqueDirected G V E}
        {simple_graph: SimpleGraph G V E}
        (g: G)
        {g_valid: gvalid g}
        {eq_dec: EqDec V eq}.

Context {P: Type}
        {path: Path G V E P}
        {emptypath: EmptyPath G V E P path}
        {singlepath: SinglePath G V E P path}
        {concatpath: ConcatPath G V E P path}
        {destruct1npath: Destruct1nPath G V E P path emptypath singlepath concatpath}.

Context {ew: EdgeWeight G E}.

Notation step := (step g).
Notation reachable := (reachable g).

(* 源点：算法开始执行的顶点 *)
Context (src: V)
        (valid_src: vvalid g src).

(* 与主算法保持同一背景假设：所有边权非负。
   None 仍表示无穷大，没有在这里额外假定所有边权有限。 *)
Context {weight_nonneg: forall e, Z_op_le (Some 0) (weight g e)}.

Local Open Scope ghost.

(* 只查看当前程序状态，不查看历史 tr：
   dist s v = Some z 时，存在 src 到 v 的有效路径且权重恰为 Some z。
   对 dist s v = None 不要求提供有限路径，也没有声称 z 已经最短。 *)
Definition path_realization (st: @St V * list (@Tag V E * @St V)): Prop :=
  dist_has_path g src (fst st).

(* 外层循环的一次 body' 保持路径实现事实。 *)
Lemma body'_path_realization:
  Hoare path_realization
        (body' g src)
        (fun _ => path_realization).
Proof.
  unfold body', select_min_vertex, visit.
  intro_state_pair.
  hoare_auto_G.
  (* 继续执行分支：select 只读取距离，visit 只改变 visited。
     真正会改距离的是对本轮顶点出边的松弛循环。 *)
  - destruct H0 as [Hx _]; destruct H1 as [Hx0 _]; subst x x0.
    eapply Hoare_bind.
    {
      (* 此处复用的是局部引理 Dijkstra_forset_dist_has_path：
         松弛保留旧距离时沿用原路径；采用 dist u + weight e 时，
         在实现 dist u 的路径末尾接上 e。原引理逐次证明这一事实，
         不依赖最短性或全局 cut 推理。 *)
      hoare_cons_pre (Dijkstra_forset_dist_has_path g src a).
      intros [s2 tr] Hstate; inversion Hstate; subst.
      exact H.
    }
    intros process_result.
    apply Hoare_ret'. intros [sf tf] HP; exact HP.
  (* 停止分支不改状态，原路径见证直接保留。 *)
  - destruct H0 as [Hx _]; subst x; subst s0; exact H.
Qed.

(* 将“初态成立”和“一轮保持”合成整段执行的性质。
   这是 N6 所需的路径实现证据；不是主证明中的路径归纳结论。 *)
Theorem Dijkstra_path_realization:
  Hoare (fun '(s,tr) => s = initSt src /\ tr = nil)
        (Dijkstra' g src)
        (fun _ '(s,tr) => dist_has_path g src s).
Proof.
  unfold Dijkstra'.
  eapply Hoare_conseq_pre.
  2: {
    (* 普通循环不变量在每次 continue 与最终 break 后都成立。
       这只说明执行若终止，则终态满足性质；没有证明算法终止。 *)
    eapply Hoare_repeat_break with (P := fun _ => path_realization).
    intros.
    hoare_cons_post body'_path_realization.
    intros [continue | break] [s tr] Hpath; exact Hpath.
  }
  intros [s tr] [Hs Htr]; subst.
  unfold path_realization; simpl.
  (* 初态源点距离为 0，由空路径实现；其他点距离为无穷大，
     因而不触发 dist_has_path 对有限数值的要求。 *)
  apply initSt_dist_has_path; assumption.
Qed.

(* 终态覆盖：每个可达点都已访问。
   依赖的是本抽象程序的退出条件 unvisited_no_reachable：
   “不存在尚未访问但从源点可达的点”。它不是从距离最短性推出的。
   原 Dijkstra_reachable_visited 使用 True 作为循环不变量，
   只在停止分支把此退出条件改写为 reachable_visited。

   因此，这里没有证明具体优先队列的停止检测，也没有证明终止；
   它证明的是当前抽象程序的部分正确性。 *)
Theorem Dijkstra_trace_coverage:
  Hoare (fun '(s,tr) => s = initSt src /\ tr = nil)
        (Dijkstra' g src)
        (fun _ '(s,tr) => reachable_visited g src s).
Proof.
  (* 已有原程序的退出覆盖结论，通过 ghost 等价提升至插桩程序。
     添加历史记录不改变原程序状态的执行关系。 *)
  eapply Hoare_toG.
  - apply Gequiv_Dijkstra.
  - apply Dijkstra_reachable_visited.
  - intros s tr [Hs Htr]; exact Hs.
Qed.

End PathSupport.


Require Import Coq.Lists.List.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Classes.Morphisms.
Require Import Coq.Logic.Classical_Prop.
Require Import Coq.Logic.Classical_Pred_Type.
Require Import Coq.micromega.Psatz.
Require Import SetsClass.SetsClass.
From RecordUpdate Require Import RecordUpdate.
From MonadLib.StateRelMonad Require Import StateRelBasic StateRelHoare FixpointLib.
From TraceLib Require Import TraceBasic TraceLogic TraceStatement CommonTactics MapLib.
From GraphLib Require Import graph_basic reachable_basic path path_basic epath Zweight.
From GraphLib Require Import floyd dijkstra.
From MaxMinLib Require Import MaxMin Interface.

Import SetsNotation.
Import MonadNotation.
Local Open Scope sets.
Local Open Scope monad.
Local Open Scope map_scope.
Local Open Scope Z.

From Algorithms.DijkstraSupport Require Import Dijkstra_program.

Section PathExecution.

Context {G V E: Type}
        {pg: Graph G V E}
        {gv: GValid G}
        {step_valid: StepValid G V E}
        {step_aux_unique: StepUniqueDirected G V E}
        {simple_graph: SimpleGraph G V E}
        (g: G)
        {g_valid: gvalid g}
        {eq_dec: EqDec V eq}.

Context {P: Type}
        {path: Path G V E P}
        {emptypath: EmptyPath G V E P path}
        {singlepath: SinglePath G V E P path}
        {concatpath: ConcatPath G V E P path}
        {destruct1npath: Destruct1nPath G V E P path emptypath singlepath concatpath}.

Context {ew: EdgeWeight G E}.

Notation step := (step g).
Notation reachable := (reachable g).

(* 源点：算法开始执行的顶点 *)
Context (src: V)
        (valid_src: vvalid g src).

(* Dijkstra成立的充分条件：没有负边 *)
Context {weight_nonneg: forall e, Z_op_le (Some 0) (weight g e)}.

(* Context {weight_valid: forall e, } *)


(** 中文阅读导航：本文件负责 N0「执行事实准备」和 N7「回到源程序」。

    自然证明会说：“取前一条边松弛后的时刻”“取下一条边松弛前的时刻”
    “已选中顶点的距离此后不变”。这些句子需要真实的执行证据。
    本文件用程序的 Hoare 证明产生这些证据，再交给 本文件的路径归纳部分：
      N1 源点／空路径；N2 路径前缀的归纳假设；
      N3 把前缀上界传到下一条边松弛前，区分两个时间顺序；
      N4 本次松弛给出更长路径的上界；N5 把上界移到终态；
      N6 与路径实现性合并，得到最小路径权重。
    N2--N4 的入口是 path_prefix_upper_bound，其中 N3 单独写成
    transport_prefix_bound；N5 是 final_distance_below_every_path；
    N6 是 path_trace_distance_correct。可先读那里的主论证，再回来查证据。

    这里按程序循环维护的 execution_inv / processing_inv 只保证选择顺序、
    历史稳定性和松弛事件存在；它们没有“已选中顶点的距离已经最短”这一项。
    因此本文件的循环证明是 N0 的准备工作，不是 N2--N6 的路径归纳。
    本实现用 trace 中的具体快照成员见证表达历史事实；下面展开插桩包装器，
    并没有把每一步都包装成论文的高层历史查询规则。
*)
Local Open Scope ghost.
Local Notation S := (@St V).
Local Notation T := (@Tag V E).
Local Notation TS := (S * list (T * S))%type.

(** N0：history_ok 的三项含义（s 是当前状态，old 是已记录的状态）：
    1. 当前源点距离 <= 0，为 N1 的空路径以及 N5 的空路径分支准备上界。
    2. 每个已记录快照中的源点距离也 <= 0；N4 处理第一条边时，
       要在“该边松弛前”使用这个上界，见 re_source_history。
    3. 若 x 在 old 中已被选中，那么它在 s 中仍被选中，且距离没有改变。
       “仍被选中”使下一次状态更新能继续应用局部稳定性引理；距离等式
       最终给出 re_selected_stable，供 N3 的逆时间顺序分支使用。
    这里量化的是 tr 中实际记录的快照，不是所有任意状态；也没有预设最短性。 *)
Definition history_ok (st: TS): Prop :=
  let '(s,tr) := st in
  Z_op_le (dist s src) (Some 0) /\
  forall tag old,
    In (tag,old) tr ->
    Z_op_le (dist old src) (Some 0) /\
    forall x, visited old x -> visited s x /\ dist s x = dist old x.

(** 记录当前状态不会破坏历史事实：旧快照仍有效，新快照与当前状态相同。
    这个引理只处理追加记录；程序更新本身由下一个引理处理。 *)
Lemma history_ok_append:
  forall s tr tag,
    history_ok (s,tr) -> history_ok (s, tr ++ (tag,s)::nil).
Proof.
  intros s tr tag [Hsrc Hhist]. split; [exact Hsrc|].
  intros t old Hin. apply in_app_iff in Hin.
  destruct Hin as [Hin|[Heq|[]]].
  - eapply Hhist; exact Hin.
  - inversion Heq; subst. split; auto.
Qed.

(** 状态从 s 变为 s' 时需要两项实质义务：所有距离只减不增；已选中顶点
    继续被选中且距离不变。于是源点上界向前传，old -> s -> s' 的等式串联。
    “只减不增”本身不能推出“已选中距离不变”，后者须另证。 *)
Lemma history_ok_step:
  forall s s' tr,
    history_ok (s,tr) -> dist_state_le s' s ->
    (forall x, visited s x -> visited s' x /\ dist s' x = dist s x) ->
    history_ok (s',tr).
Proof.
  intros s s' tr [Hsrc Hhist] Hdec Hkeep. split.
  - eapply Z_op_le_trans; [apply Hdec|exact Hsrc].
  - intros tag old Hin. destruct (Hhist tag old Hin) as [Hbound Hpast].
    split; [exact Hbound|]. intros x Hx.
    destruct (Hpast x Hx) as [Hvis Heq].
    destruct (Hkeep x Hvis) as [Hvis' Heq']. split; auto; congruence.
Qed.

(** 发生性覆盖只保存 before tag 的存在，不预先打包两个状态和不等式。
    标签真实性另外由 certified_history 保证，局部上界另外从精确更新推出。 *)
Definition relaxation_witness (tr: list (T * S)) (u: V) (e: E) (v: V): Prop :=
  exists before, In (RelaxBefore u e v,before) tr.

(** 已有松弛见证在追加任意后续记录后仍存在；历史快照及其局部不等式不变。 *)
Lemma relaxation_witness_extend:
  forall tr more u e v,
    relaxation_witness tr u e v -> relaxation_witness (tr ++ more) u e v.
Proof.
  intros tr more u e v [before Hb].
  exists before. apply in_or_app; auto.
Qed.

(** 外层一次完整迭代结束后：每个已选中顶点的每条出边都有松弛见证。
    刚刚选中 u、尚未遍历完它的出边时，这一断言通常还不成立，
    因而内层必须使用下面更精细的 processing_inv。 *)
Definition all_relaxations (s:S) (tr:list(T*S)): Prop :=
  forall u e v, visited s u -> step_aux g e u v -> relaxation_witness tr u e v.

(** 外层循环边界的不变量：
    certified_history 先保证每个标签均属于完整、配对的一次松弛；
    separated 表示任一已选中顶点的当前距离 <= 任一未选中顶点的当前距离；
    history_ok 保存上述历史信息；all_relaxations 表示已选中顶点的出边已处理。
    separated 是当前暂定距离之间的大小关系，不是与最短路径权重的比较。 *)
Definition execution_inv (st:TS): Prop :=
  let '(s,tr):=st in certified_history g tr /\
    separated s /\ history_ok (s,tr) /\ all_relaxations s tr.

(** 内层出边遍历的不变量：当前 pivot 为 u，done 是已处理出边的数学集合。
    done 是 Hoare_forset 的证明参数，不是源程序新增加的变量或 trace 列表。
    最前面的 certified_history 保证已记录语句片段完整；其后五项依次为：
    1. separated：已选中／未选中的距离顺序仍保持；
    2. pivot_max：u 已选中，而且所有已选中顶点 x 满足 d(x) <= d(u)；
       这解释了非负边松弛为什么不能再降低任何已选中顶点的距离；
    3. history_ok：已记录时刻的源点上界与已选中顶点稳定性仍有效；
    4. 除当前 u 外的已选中顶点，其出边见证早已齐备；
    5. 当前 u 只要求 done 中的出边有见证，余下出边由本轮逐一补齐。
    不可把 pivot_max 读成“u 已经最短”：这里只比较程序当前存储的距离。 *)
Definition processing_inv (u:V) (done:E->Prop) (st:TS): Prop :=
  let '(s,tr):=st in
  certified_history g tr /\ separated s /\ pivot_max u s /\ history_ok (s,tr) /\
  (forall x e v, visited s x -> x<>u -> step_aux g e x v -> relaxation_witness tr x e v) /\
  (forall e v, done e -> step_aux g e u v -> relaxation_witness tr u e v).

(** min 更新的第一项基本事实：新距离 <= 旧距离，其他坐标不变。 *)
Lemma relax_state_decreases:
  forall s u v w, dist_state_le (relax_state u v w s) s.
Proof.
  intros s u v w x. unfold relax_state; simpl; unfold t_set.
  destruct (equiv_dec v x) as [Heq|Hneq].
  - assert (v=x) by congruence; subst. apply Z_op_le_min_le_l.
  - apply Z_op_le_refl.
Qed.

(** min 更新的第二项基本事实：新 d(v) <= 旧 d(u) + w。
    这正是 N4 要与“松弛前的前缀上界”相加组合的局部结果。 *)
Lemma relax_state_bound:
  forall s u v w,
    Z_op_le (dist (relax_state u v w s) v) (Z_op_plus (dist s u) w).
Proof.
  intros. unfold relax_state; simpl; unfold t_set.
  destruct (equiv_dec v v) as [Heq|Hneq].
  - apply Z_op_le_min_le_r.
  - exfalso; apply Hneq; reflexivity.
Qed.

(** 本次实际赋值满足精确状态关系，尚未推导局部距离上界。 *)
Lemma relax_state_transition:
  forall s u e v,
    relaxation_transition g u e v s (relax_state u v (weight g e) s).
Proof.
  intros s u e v. split; [reflexivity|]. split.
  - unfold relax_state; simpl; unfold t_set.
    destruct (equiv_dec v v) as [_|Hneq]; [reflexivity|].
    exfalso; apply Hneq; reflexivity.
  - intros x Hneq. unfold relax_state; simpl; unfold t_set.
    destruct (equiv_dec v x) as [Heq|_]; [congruence|reflexivity].
Qed.

(** 同一条赋值的局部 Hoare 规格。它不需要起点已最短，也不需要边权非负。
    调用证据中的 occurrence_update 保存精确赋值效果；自然语言版在定位
    两个状态之后，才通过 transition_local_bound 使用这个数值后置条件。 *)
Lemma relax_update_local_spec:
  forall u e v before,
    Hoare (fun s => s = before)
      (update' (relax_state u v (weight g e)))
      (fun _ after => Z_op_le (dist after v)
        (Z_op_plus (dist before u) (weight g e))).
Proof.
  intros u e v before.
  hoare_cons_post (Hoare_update' before (relax_state u v (weight g e))).
  intros _ after Heq. subst after. apply relax_state_bound.
Qed.

(** N0：完成 u --e--> v 的一次“记录前态、更新、记录后态”。
    目标同时把 e 加入 done，并把这一次更新的两个真实状态追加到 trace。
    需要证明三类义务：选择顺序不变；所有旧历史事实保留；为 e 增添新见证。 *)
Lemma processing_inv_relax:
  forall s tr u done e v,
    processing_inv u done (s,tr) -> step_aux g e u v ->
    processing_inv u (done ∪ [e])
      (relax_state u v (weight g e) s,
       (tr ++ (RelaxBefore u e v,s)::nil) ++
       (RelaxAfter u e v,relax_state u v (weight g e) s)::nil).
Proof.
  intros s tr u done e v [Hcert [Hsep [Hpivot [Hhist [Hold Hdone]]]]] Hstep.
  split.
  { apply certified_history_append_relaxation; auto.
    - exact (proj1 Hpivot).
    - apply relax_state_transition. }
  (* 选择顺序的证明在 本文件的数值稳定性部分。
     非负边权 + pivot_max 保证已选中顶点不会被此次松弛降低；
     这里没有调用旧的 selected_correct 或最短路径切割定理。 *)
  pose proof (relax_preserves_selection_order s u v (weight g e)
    Hsep Hpivot (weight_nonneg e)) as [Hsep' [Hpivot' _]].
  split; [exact Hsep'|]. split; [exact Hpivot'|]. split.
  (* 先记录 before，再用距离下降及已选中距离稳定处理更新，最后记录 after。
     这三步分别对应历史追加、程序状态变化、历史追加，不能省掉中间稳定性义务。 *)
  - apply history_ok_append. eapply history_ok_step.
    + apply history_ok_append; exact Hhist.
    + apply relax_state_decreases.
    + intros x Hx. split; [exact Hx|].
      eapply relax_selected_distance_stable; eauto.
  - split.
    (* 其他已选中顶点的见证以及 done 中已有的见证，只需保留在更长 trace 中。 *)
    + intros x ed y Hx Hneq Hxy.
      apply relaxation_witness_extend, relaxation_witness_extend.
      apply Hold; auto.
    + intros ed y Hmem Hxy.
      destruct Hmem as [Hmem|Hmem].
      * apply relaxation_witness_extend, relaxation_witness_extend.
        apply Hdone; auto.
      * sets_unfold in Hmem; subst ed.
        (* 覆盖性在这里仅需记录本次 before tag；两个边界及精确更新的真实性
           已在本引理最前面的 certified_history 分支单独证明。 *)
        pose proof (graph_basic.step_aux_unique g e u v u y g_valid Hstep Hxy) as [_ Heq]. subst y.
        exists s.
        apply in_or_app; left. apply in_or_app; right; simpl; auto.
Qed.

(** 把上面的纯状态引理接到真正的 relax_edge' 程序：先读取并检查边端点，
    再通过两次 Hoare_track_s 记录实际更新前后的状态。
    因而这些见证来自程序执行，不是为了完成路径归纳而任意假设的历史状态。 *)
Lemma relax_edge_processing:
  forall u done e,
    Hoare (processing_inv u done) (relax_edge' g u e)
          (fun _ => processing_inv u (done ∪ [e])).
Proof.
  intros u done e.
  unfold relax_edge', trace_statement_unit.
  intro_state_pair.
  hoare_auto_G.
  destruct H0 as [Hx _]; destruct H1 as [Hx0 Hstep]; subst x x0.
  hoare_bind' Hoare_track_s.
  hoare_auto_G.
  hoare_cons_post Hoare_track_s.
  intros _ [s1 tr1] Hfinal; inversion Hfinal; subst; clear Hfinal.
  eapply processing_inv_relax; eauto.
Qed.

(** N0：遍历 u 的所有出边。从 done = 空集开始，每处理一条边调用
    relax_edge_processing；遍历结束时 done 已覆盖 u 的全部出边。
    此时“其他已选中顶点的完整见证”与“u 的完整见证”合并，恢复 execution_inv。
    这解释了为什么内层结束后才可以重新声称 all_relaxations。 *)
Lemma process_vertex_execution:
  forall u,
    Hoare (processing_inv u ∅) (process_vertex' g u)
          (fun _ => execution_inv).
Proof.
  intros u. unfold process_vertex'.
  eapply Hoare_conseq_post.
  2: {
    eapply Hoare_forset with (P:=processing_inv u).
    (* Hoare_forset 还要求不变量只依赖 done 的集合内容，不依赖集合的写法；
       这一段是集合等价下的不变性，不承担路径正确性的数学推理。 *)
    - intros d1 d2 Hd [s1 tr1] [s2 tr2] Hst; inversion Hst; subst.
      unfold processing_inv. split; intros [Hcert [Hsep [Hpiv [Hhist [Hold Hdone]]]]].
      + split; [exact Hcert|]. split; [exact Hsep|]. split; [exact Hpiv|].
        split; [exact Hhist|]. split; [exact Hold|].
        intros e v He Hstep. apply Hdone; [|exact Hstep].
        change (e ∈ d1). rewrite Hd; exact He.
      + split; [exact Hcert|]. split; [exact Hsep|]. split; [exact Hpiv|].
        split; [exact Hhist|]. split; [exact Hold|].
        intros e v He Hstep. apply Hdone; [|exact Hstep].
        change (e ∈ d2). rewrite <- Hd; exact He.
    - intros done e _ _ _. apply relax_edge_processing.
  }
  intros _ [s tr] [Hcert [Hsep [Hpiv [Hhist [Hold Hdone]]]]].
  split; [exact Hcert|]. split; [exact Hsep|]. split; [exact Hhist|].
  (* 当前已选中顶点 x 若是 u，用本轮完成的 Hdone；否则用进入本轮前的 Hold。 *)
  intros x e v Hx Hstep. destruct (classic (x=u)) as [->|Hneq].
  - apply Hdone; [exists v; exact Hstep|exact Hstep].
  - apply Hold; auto.
Qed.


(** N0：在未选中顶点中取最小暂定距离的 u，然后只把 u 加入 visited。
    visit_minimum_preserves_selection_order 建立新 separated 和 pivot_max；
    距离没有更新，所以历史等式保留。旧顶点已有全部出边见证；u 尚无待交付的
    见证，因为新一轮 done = 空集。随后由 process_vertex_execution 补齐。 *)
Lemma execution_visit:
  forall s tr u,
    execution_inv (s,tr) ->
    min_object_of_subset Z_op_le (unvisited s) (dist s) u ->
    processing_inv u ∅ (visit_state u s,tr).
Proof.
  intros s tr u [Hcert [Hsep [Hhist Hrelax]]] Hmin.
  destruct (visit_minimum_preserves_selection_order s u Hsep Hmin)
    as [Hsep' Hpiv].
  split; [exact Hcert|]. split; [exact Hsep'|]. split; [exact Hpiv|]. split.
  - eapply history_ok_step; [exact Hhist| |].
    + intros x; apply Z_op_le_refl.
    + intros x Hx. split; [left; exact Hx|reflexivity].
  - split.
    + intros x e v Hx Hneq Hstep.
      destruct Hx as [Hx|Hx].
      * apply Hrelax; assumption.
      * sets_unfold in Hx. subst x; contradiction.
    + intros e v Hnone. contradiction.
Qed.

(** N0 的初始化：visited 与 trace 均为空，源点距离为 0。
    选择顺序、历史快照及出边见证的量化义务此时为空；源点上界直接成立。 *)
Lemma execution_initial:
  execution_inv (initSt src,nil).
Proof.
  split; [intros tag snapshot Hnone; contradiction|].
  split; [apply initial_separated|]. split.
  - split.
    + unfold initSt; simpl. destruct (eq_dec src src) as [Heq|Hneq].
      * apply Z_op_le_refl.
      * exfalso; apply Hneq; reflexivity.
    + intros tag old Hnone; contradiction.
  - intros u e v Hnone; contradiction.
Qed.

(** 一轮外层程序的拼接：继续分支依次“选最小值、标记 u、遍历 u 的出边”，
    通过 execution_visit 和 process_vertex_execution 回到同一边界不变量；
    退出分支保持状态。这是执行事实的循环保持证明，不是对路径长度的归纳。 *)
Lemma body_execution_inv:
  Hoare execution_inv (body' g src) (fun _ => execution_inv).
Proof.
  unfold body', select_min_vertex, visit.
  intro_state_pair.
  hoare_auto_G.
  - destruct H0 as [Hx _]; destruct H1 as [Hx0 Hmin]; subst x x0.
    eapply Hoare_bind.
    + hoare_cons_pre process_vertex_execution.
      intros [s2 tr] Hstate; inversion Hstate; subst.
      apply execution_visit; assumption.
    + intros process_result. apply Hoare_ret'; auto.
  - destruct H0 as [Hx _]; subst x; subst s0; exact H.
Qed.

(** Hoare_repeat_break 把初始化与单轮保持组合成整个插桩程序的执行事实。
    结论针对程序的终止执行；这里没有额外证明 Dijkstra 必定终止。 *)
Theorem Dijkstra_execution_inv:
  Hoare (fun '(s,tr) => s = initSt src /\ tr = nil)
        (Dijkstra' g src) (fun _ => execution_inv).
Proof.
  unfold Dijkstra'. eapply Hoare_conseq_pre.
  2: {
    eapply Hoare_repeat_break with (P:=fun _ => execution_inv).
    intros. hoare_cons_post body_execution_inv.
  }
  intros [s tr] [Hs Htr]; subst. apply execution_initial.
Qed.


(** N0 的出口：解除 本文件的路径归纳部分 中 run_evidence 的全部八项前提。
    Hoare_conj 合并的是同一个程序、同一个初始条件下的后置性质：
    得到的 s 与 tr 来自同一次执行，不是从不同执行分别挑选有利的见证。

    下面 constructor 的八项与 run_evidence 字段顺序一一对应：
    1. re_monotone <- Dijkstra_trace.v 的 Dijkstra_dist_monotonicity：
       距离沿 trace 只减不增，且每个记录的距离都不小于终态距离；
    2. re_selected_stable <- 本文件 history_ok 的历史已选中距离等式；
    3. re_source_history <- history_ok 的每个快照源点上界；
    4. re_source_final <- history_ok 的当前源点上界，在这里当前状态就是终态；
    5. re_relaxation_tags <- all_relaxations，只保证每条所需出边的 before tag 存在；
    6. re_paths <- 本文件的路径实现部分 的 Dijkstra_path_realization：
       终态每个有限距离由一条真实路径实现，供 N6 排除“凭空过小的距离”；
    7. re_coverage <- 同文件 Dijkstra_trace_coverage：
       终态已访问所有可达顶点，保证 N2--N4 中路径前缀端点的出边确实处理过。
    8. re_history <- 新增的 certified_history 不变量：每个标签都对应同一次
       真实更新的完整成对片段；定位时刻与局部数值推导现在可以分开审核。
    单调性、路径实现性、覆盖性均有各自的 Hoare 证明；不是由历史查询自动获得。
    最终没有把这些字段留作调用者必须另行假设的公理。 *)
Theorem Dijkstra_run_evidence:
  Hoare (fun '(s,tr) => s = initSt src /\ tr = nil)
        (Dijkstra' g src)
        (fun _ '(s,tr) => run_evidence g src s tr).
Proof.
  eapply Hoare_conseq_post.
  2: {
    eapply Hoare_conj.
    - apply Dijkstra_execution_inv.
    - eapply Hoare_conj.
      + apply Dijkstra_dist_monotonicity.
      + eapply Hoare_conj.
        * eapply Dijkstra_path_realization; eauto.
        * apply Dijkstra_trace_coverage.
  }
  intros _ [s tr] [Hex [Hmono [Hpaths Hcoverage]]].
  destruct Hex as [Hcert [Hsep [[Hsrc Hhist] Hrelax]]].
  constructor.
  (* 1. 同一执行的距离单调性。 *)
  - exact Hmono.
  (* 2. 历史快照中已选中顶点的距离一直保持到终态。 *)
  - intros tag old x Hin Hvisited.
    exact (proj2 ((proj2 (Hhist tag old Hin)) x Hvisited)).
  (* 3--4. 松弛前快照与终态中的源点上界。 *)
  - intros tag old Hin. exact (proj1 (Hhist tag old Hin)).
  - exact Hsrc.
  (* 5--7. 所需松弛事件、有限距离的路径实现性、可达顶点覆盖性。 *)
  - exact Hrelax.
  - exact Hpaths.
  - exact Hcoverage.
  (* 8. 每个标签对应完整的一次真实赋值与成对记录。 *)
  - exact Hcert.
Qed.

(** 把 N0 和 N1--N6 接起来：Dijkstra_run_evidence 从实际执行产生 Hevidence，
    path_trace_distance_correct 消耗这些证据完成路径归纳路线的正确性证明。
    所以这里的 Hoare 定理已不再以 run_evidence 为外部前提；调用者只需提供
    标准初始化状态和空 trace。核心的路径归纳及两个时间分支位于
    本文件的路径归纳部分，而不是被这两行调用省略成未证明的假设。 *)
Theorem Dijkstra_temporal_instrumented_correct:
  Hoare (fun '(s,tr) => s = initSt src /\ tr = nil)
        (Dijkstra' g src)
        (fun _ '(s,tr) => distance_correct g src s).
Proof.
  hoare_cons_post Dijkstra_run_evidence.
  intros _ [s tr] Hevidence.
  eapply path_trace_distance_correct; exact Hevidence.
Qed.

(** N7：用 Hoare_fromG 擦除 ghost trace，回到未插桩的源程序 Dijkstra。
    三个义务依次是：Gequiv_Dijkstra 证明插桩保持源程序行为；
    上一个定理证明插桩程序正确；空 trace 是合法的初始 ghost 状态。
    最终结论只提源状态 s，不再提任何历史见证或 trace。
    此定理与 Dijkstra_traditional.v 的 Dijkstra_traditional_correct
    使用同一源程序及 distance_correct 后置条件，便于对比证明组织方式；
    若比较完整定理类型，还需分别查看各自实际保留的图与源点假设。 *)
Theorem Dijkstra_trace_only_correct:
  Hoare (fun s => s = initSt src)
        (Dijkstra g src)
        (fun _ s => distance_correct g src s).
Proof.
  eapply Hoare_fromG.
  - apply Gequiv_Dijkstra.
  - apply Dijkstra_temporal_instrumented_correct.
  - intros s Hs. exists nil; auto.
Qed.

End PathExecution.


