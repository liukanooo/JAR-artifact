(** * 第一个审核文件：用我们的历史断言接口还原自然语言证明

    建议从 natural_path_induction 开始读：每个编号对应一段自然语言论证。
    完整源程序正确性入口为文件末尾的 Dijkstra_natural_correct。
    Before / After 是“确实在该语句前／后记录过这个状态”；AfterBound 是
    “曾在这条边松弛后，目标距离不超过某个上界”。它们使用库中已有的
    have、statement_before_snapshot、statement_snapshot 和 statement_trace_implies。

    主归纳只使用下面几条历史查询规则，不展开列表位置或 In 见证。
    规则实现仍须证明：尤其 N3 的两个时间分支和 N4 的局部保证不可省略。
    这些实现保留在本文件的前半部，中文注释说明它们承担的数学义务。

    与第二个文件 Dijkstra_trace.v 的关系：只复用它已证明的执行证据
    Dijkstra_run_evidence，以及执行证据的 record 定义；不使用它的路径
    归纳、上界定理或最终正确性。这是同一程序事实之上的两种证明组织。
    本文件不是只给第二个版本的最终定理换一个名字。

    为避免另证“最短路径前缀仍最短”，归纳证明任意路径的上界；取最短路径
    即得到原自然论证的最短路径特例；当前正文也明确采用这个加强。
    None 表示正无穷，结论是终止执行的部分正确性。
*)
Require Import Coq.Lists.List Coq.ZArith.ZArith Coq.micromega.Psatz.
Require Import Coq.Classes.EquivDec.
Require Import SetsClass.SetsClass.
From MonadLib.StateRelMonad Require Import StateRelBasic StateRelHoare.
From GraphLib Require Import graph_basic reachable_basic path epath Zweight.
From MaxMinLib Require Import MaxMin Interface.
From TraceLib Require Import TraceBasic TraceLogic TraceStatement CommonTactics.
From Algorithms.DijkstraSupport Require Import Dijkstra_program.
From Algorithms.Dijkstra Require Import Dijkstra_trace.

Import SetsNotation.
Local Open Scope sets.
Local Open Scope Z.
Local Open Scope trace_scope.
#[local] Existing Instance Dijkstra_relax_statement_trace.

(** ** 1. 历史接口的语义桥梁
    这一条只说明库中的 have 确实表示“记录中存在满足条件的状态”。
    展开列表索引的技术细节集中在这里；主路径归纳不再处理这些细节。 *)
Lemma have_tag_iff {V E: Type} (tr: list (@Tag V E * @St V)) tag P:
  (tr |= have (tsAtom tag P)) <->
  exists snapshot, In (tag, snapshot) tr /\ P snapshot.
Proof.
  unfold last_satisfy, have, TraceLogic.lift.
  split.
  - intros [j [[Hpositive Hlength] Hatom]].
    destruct (nth_error tr (j-1)) as [[t snapshot]|] eqn:Hnth;
      [|contradiction].
    destruct Hatom as [Htag HP]. subst t.
    exists snapshot; split; [eapply nth_error_In; exact Hnth|exact HP].
  - intros [snapshot [Hin HP]].
    apply In_nth_error in Hin as [n Hnth].
    exists (S n); split.
    + split; [lia|].
      assert (n < length tr)%nat.
      { apply nth_error_Some. rewrite Hnth; discriminate. }
      lia.
    + replace (S n - 1)%nat with n by lia.
      rewrite Hnth. split; [reflexivity|exact HP].
Qed.

Section NaturalArgument.
Context {G V E: Type}
        {pg: Graph G V E} {gv: GValid G}
        {P: Type} {path: Path G V E P}
        {emptypath: EmptyPath G V E P path}
        {singlepath: SinglePath G V E P path}
        {concatpath: ConcatPath G V E P path}
        {destruct1npath: Destruct1nPath G V E P path emptypath singlepath concatpath}
        {ew: EdgeWeight G E}
        (g: G) (src: V) (final: @St V) (tr: list (@Tag V E * @St V)).

Definition Before u e v snapshot :=
  statement_before_snapshot (RelaxStmtOf u e v) (fun s => s = snapshot) tr.
Definition After u e v snapshot :=
  statement_snapshot (RelaxStmtOf u e v) (fun s => s = snapshot) tr.
Definition AfterBound u e v bound :=
  statement_snapshot (RelaxStmtOf u e v)
    (fun s => Z_op_le (dist s v) bound) tr.

(** ** 2a. 先证明松弛 tag 存在
    这一步只给标签，不取两个状态，也不交付松弛不等式。
    依据是：可达点最终被选中，出边遍历为每条已处理边记录 before tag。 *)
Definition RelaxationTag u e v := tr |= have (tAtom (RelaxBefore u e v)).

Lemma Reachable_Relaxation_Tag:
  run_evidence g src final tr ->
  forall u e v, reachable g src u -> step_aux g e u v ->
    RelaxationTag u e v.
Proof.
  intros Hrun u e v Hreachable Hstep.
  destruct (re_relaxation_tags g src final tr Hrun u e v
    (re_coverage g src final tr Hrun u Hreachable) Hstep) as [before Hb].
  apply (have_tsatom_tatom tr (RelaxBefore u e v) (fun _ => True)).
  apply have_tag_iff. exists before; auto.
Qed.

(** ** 2b. tag 真实对应一次松弛发生
    任意列表里的同名 tag 不够；这里调用程序已证明的 certified_history。
    这里是已终止执行的完整 trace；尚停在 before 的执行前缀不能这样推出 after。
    它保证所取状态属于一个完整语句片段，前后标签成对，内部有实际的
    min 赋值效果。此时仍未把该效果推导成距离上界。
    底层证明见 trace 版的 certified_history_append_relaxation 和 processing_inv_relax。 *)
Lemma Relaxation_Tag_Sound:
  run_evidence g src final tr ->
  forall u e v, RelaxationTag u e v ->
    exists before after, relaxation_occurrence g tr u e v before after.
Proof.
  intros Hrun u e v Htag.
  unfold RelaxationTag, last_satisfy, have, TraceLogic.lift, tAtom in Htag.
  destruct Htag as [j [[Hpositive Hlength] Htag]].
  destruct (nth_error tr (j-1)%nat) as [[tag before]|] eqn:Hnth;
    [|contradiction].
  subst tag.
  assert (Hin: In (RelaxBefore u e v, before) tr).
  { eapply nth_error_In; exact Hnth. }
  destruct (re_history g src final tr Hrun _ _ Hin) as [after Hocc].
  exists before, after; exact Hocc.
Qed.

(** ** 2c. 定位同一次松弛的两个中间时刻
    t_before、t_after 是完整 trace 中从 0 开始的位置，不是物理时间。
    同一次松弛的两个记录相邻，故 t_before < t_after。
    这与 N3 中比较两次不同松弛的事件顺序是不同的问题。 *)
Lemma Locate_Relaxation_Times:
  forall u e v before after,
    relaxation_occurrence g tr u e v before after ->
    exists t_before t_after,
      (t_before < t_after)%nat /\
      nth_error tr t_before = Some (RelaxBefore u e v, before) /\
      nth_error tr t_after = Some (RelaxAfter u e v, after).
Proof.
  intros u e v before after [_ _ _ [prefix [suffix Htrace]]].
  exists (length prefix), (S (length prefix)).
  split; [lia|]. split; rewrite Htrace; rewrite nth_error_app2 by lia.
  - replace (length prefix - length prefix)%nat with 0%nat by lia.
    reflexivity.
  - replace (S (length prefix) - length prefix)%nat with 1%nat by lia.
    reflexivity.
Qed.

(** ** 2d. 在这两个时刻读取状态，得到 Before / After 历史断言
    这里只把已定位的状态交给 have 接口；尚未使用局部数值规格。 *)
Lemma Read_Relaxation_States:
  forall u e v before after t_before t_after,
    nth_error tr t_before = Some (RelaxBefore u e v, before) ->
    nth_error tr t_after = Some (RelaxAfter u e v, after) ->
    Before u e v before /\ After u e v after.
Proof.
  intros u e v before after t_before t_after Hb Ha. split.
  - change (tr |= have (tsAtom (RelaxBefore u e v) (fun s => s = before))).
    apply have_tag_iff. exists before; split; [|reflexivity].
    eapply nth_error_In; exact Hb.
  - change (tr |= have (tsAtom (RelaxAfter u e v) (fun s => s = after))).
    apply have_tag_iff. exists after; split; [|reflexivity].
    eapply nth_error_In; exact Ha.
Qed.

(** 真实松弛发生前，其起点已选中；该性质来自程序的 visit 与出边遍历顺序。 *)
Lemma Occurrence_Source_Selected:
  forall u e v before after,
    relaxation_occurrence g tr u e v before after -> visited before u.
Proof. intros u e v before after [_ Hselected _ _]; exact Hselected. Qed.

(** ** 2e. 最后才应用局部松弛规格
    精确赋值是 d_after(v)=min(d_before(v), d_before(u)+w)。
    由 min 的第二个候选推出所需不等式，不涉及最短路径假设。 *)
Lemma Occurrence_Local_Guarantee:
  forall u e v before after,
    relaxation_occurrence g tr u e v before after ->
    Z_op_le (dist after v) (Z_op_plus (dist before u) (weight g e)).
Proof.
  intros u e v before after [_ _ Hupdate _].
  eapply transition_local_bound; exact Hupdate.
Qed.

Lemma Before_Source_Bound:
  run_evidence g src final tr ->
  forall u e v before, Before u e v before ->
    Z_op_le (dist before src) (Some 0).
Proof.
  intros Hrun u e v before Hbefore.
  change (tr |= have (tsAtom (RelaxBefore u e v) (fun s => s = before))) in Hbefore.
  apply have_tag_iff in Hbefore as [s [Hin Heq]]. subst s.
  exact (re_source_history g src final tr Hrun _ _ Hin).
Qed.

(** N3：前缀上界怎样到达“下一条边松弛前”？
    若前缀见证在前，用单调性向后传；若它在后，x 在 before 时已选中，
    用独立的稳定性与单调性夹出两时刻距离相等，再把上界传回来。
    此处显式证明两个分支，不能把反向单调性当成一条规则。 *)
Lemma Transfer_Prefix_Bound:
  run_evidence g src final tr ->
  forall u previous x edge y before bound,
    AfterBound u previous x bound -> Before x edge y before ->
    visited before x -> Z_op_le (dist before x) bound.
Proof.
  intros Hrun u previous x edge y before bound Hprefix Hbefore Hselected.
  change (tr |= have (tsAtom (RelaxAfter u previous x)
    (fun s => Z_op_le (dist s x) bound))) in Hprefix.
  change (tr |= have (tsAtom (RelaxBefore x edge y) (fun s => s = before))) in Hbefore.
  apply have_tag_iff in Hprefix as [snapshot [Hsnapshot Hbound]].
  apply have_tag_iff in Hbefore as [s [Hbefore Heq]]. subst s.
  destruct (recorded_events_order tr _ _ Hsnapshot Hbefore)
    as [Heq | [Hforward | Hreverse]].
  { discriminate Heq. }
  - (* 前缀事件先发生：dist_before(x) <= dist_snapshot(x) <= bound。 *)
    eapply Z_op_le_trans; [|exact Hbound].
    exact ((Dist_Monotonicity tr _ _ (proj1 (re_monotone g src final tr Hrun)) Hforward) x).
  - (* 下一条边反而先发生：before 中 x 已选中，故 x 的距离与 final 相同；
       对 x 有 dist_final <= dist_snapshot <= dist_before，夹出距离等式。 *)
    assert (Hsame: dist snapshot x = dist before x).
    {
      apply Z_op_le_antisym.
      - exact ((Dist_Monotonicity tr _ _ (proj1 (re_monotone g src final tr Hrun)) Hreverse) x).
      - rewrite <- (re_selected_stable g src final tr Hrun _ _ x Hbefore Hselected).
        exact ((proj2 (re_monotone g src final tr Hrun)) _ Hsnapshot x).
    }
    rewrite <- Hsame; exact Hbound.
Qed.

(** N4：把本次松弛的局部不等式变成 statement_trace_implies。
    前件固定“所取的 before 快照”，并要求其中起点距离 <= bound；
    后件就是松弛后曾有目标距离 <= bound+w 的快照。
    这是已有 statement 接口的一条特化规则；局部保证由 N0 的程序证明交付。
    这里没有另假设任意 before 都能匹配任意 after。 *)
Lemma Relaxation_Statement_Rule:
  forall u e v before after bound,
    After u e v after ->
    Z_op_le (dist after v) (Z_op_plus (dist before u) (weight g e)) ->
    statement_trace_implies (RelaxStmtOf u e v)
      (fun s => s = before /\ Z_op_le (dist s u) bound)
      (fun s => Z_op_le (dist s v) (Z_op_plus bound (weight g e))) tr.
Proof.
  intros u e v before after bound Hafter Hlocal Hbefore.
  change (tr |= have (tsAtom (RelaxBefore u e v)
    (fun s => s = before /\ Z_op_le (dist s u) bound))) in Hbefore.
  apply have_tag_iff in Hbefore as [s [Hin [Heq Hbound]]]. subst s.
  change (tr |= have (tsAtom (RelaxAfter u e v)
    (fun s => Z_op_le (dist s v) (Z_op_plus bound (weight g e))))).
  eapply have_tsatom_conseq with (P := fun s => s = after); [|exact Hafter].
  intros s Heq; subst s.
  eapply Z_op_le_trans; [exact Hlocal|].
  apply Z_op_plus_mono; [exact Hbound|apply Z_op_le_refl].
Qed.

(** N5：历史上界移到终态；语句后状态的查询规则与距离单调性组合。 *)
Lemma Historical_Bound_To_Final:
  run_evidence g src final tr ->
  forall u e v bound, AfterBound u e v bound -> Z_op_le (dist final v) bound.
Proof.
  intros Hrun u e v bound Hhave.
  change (tr |= have (tsAtom (RelaxAfter u e v)
    (fun s => Z_op_le (dist s v) bound))) in Hhave.
  apply have_tag_iff in Hhave as [s [Hin Hbound]].
  eapply Z_op_le_trans; [|exact Hbound].
  exact ((proj2 (re_monotone g src final tr Hrun)) _ Hin v).
Qed.

(** ** 3. 主证明：沿一条路径，一条边一条边地传递距离上界

    先明确我们在比较哪两个量：
      dist s v        程序在状态 s 中为顶点 v 存储的暂定距离；
      epath_weight g p 一条固定路径 p 的权重，下面简写为 L(p)。
    这里的“距离上界”始终指 dist s v <= L(p)，不是说这个暂定距离已经最短。

    最终想证明：任取一条 src 到 v 的有效路径 p，程序结束时存储的距离
    都不大于 L(p)。为做到这一点，我们先沿路径归纳，寻找一个更早的时刻，
    在那个时刻距离已经不大于 L(p)；最后再利用距离只减不增，传到终态。

    把归纳步中的路径画出来：

                    路径 prefix                 一条边 edge
             src --------------------> x --------------------> y

    假设已经处理了较短路径 prefix。接下来要证明加上 edge 后的路径。
    我们会找到程序实际松弛 x -> y 的前态 before 和后态 after，然后证明：

      dist after y <= dist before x + w(edge)       本次松弛的局部保证
                   <= L(prefix) + w(edge)          较短路径提供的上界
                    = L(prefix ++ [edge])。        路径权重的定义

    因此，整个归纳步真正要补上的一句话是：
      “在 x -> y 松弛之前，dist before x 已经不大于 L(prefix)。”
    较短路径的归纳假设只给出另一个历史时刻的上界，不能直接当作 before
    时刻的上界。下面会明确解释如何在这两个时刻之间传递它。

    NaturalPrefix 保存两种证据之一：
      (1) p 为空且 v=src；此时用源点的距离 <= 0 单独处理；
      (2) 存在一次进入 v 的松弛，在它结束后的某个记录状态中 dist(v)<=L(p)。
    对非空路径，下面的构造会选取它最后一条边的松弛作为见证。
    谓词本身只保存够用的历史上界，没有在类型中额外约束见证边必须是末边。
*)
Definition NaturalPrefix p v :=
  (p = nil /\ v = src) \/ exists u e, AfterBound u e v (epath_weight g p).

Theorem natural_path_induction:
  run_evidence g src final tr ->
  forall p v, valid_epath g src p v -> NaturalPrefix p v.
Proof.
  (* 固定一次执行的证据 Hrun，再固定要研究的路径 p: src -> v。
     Hpath 说明 p 确实是图中的有效路径。 *)
  intros Hrun p v Hpath.
  (* 库里的路径归纳规则以任意起点 start 表述，因此额外携带 start=src。
     这个等式只是让归纳规则适配我们的固定源点，不增加算法方面的假设。 *)
  assert (Hgeneral: forall start p v,
    valid_epath g start p v -> start = src -> NaturalPrefix p v).
  {
    apply (valid_epath_ind_n1 g
      (fun start p v => start = src -> NaturalPrefix p v)).
    - (* 空路径：终点就是 src。先保存“路径为空、终点是源点”这两个事实。
         空路径权重为 0；稍后需要数值上界时，使用源点距离一直 <= 0。 *)
      intros start Hstart. left; split; auto.
    - (* 现在研究 src --prefix--> x --edge--> y。
         Hprefix：较短路径 prefix 有效；Hstep：edge 确实从 x 指向 y；
         IH：归纳假设，已经有较短路径的 NaturalPrefix 证据。
         此时的目标是为较长路径 prefix ++ [edge] 找到一个历史上界。 *)
      intros start prefix x y edge Hprefix IH Hstep Hstart.
      (* 将起点固定为 src，使 IH 说的也是“从 src 到 x 的较短路径”。 *)
      subst start. specialize (IH eq_refl).
      (* prefix 本身就是一条 src 到 x 的路径，所以 x 可达。
         这保证在我们研究的完整终止执行中，x 的出边 edge 确实处理过。 *)
      assert (Hreachable: reachable g src x).
      { eapply valid_epath_reachable; exact Hprefix. }
      (* 第一步，定位当前边 x -> y 的那次松弛。
         先得到它的 before 标签存在；这一步还没有取出状态或不等式。 *)
      pose proof (Reachable_Relaxation_Tag Hrun x edge y Hreachable Hstep) as Htag.
      (* 从标签真实性还原一次完整调用。Hocc 将 before、after 绑定到同一次
         松弛，避免把两次不同调用的标签随意拼起来。 *)
      destruct (Relaxation_Tag_Sound Hrun x edge y Htag) as [before [after Hocc]].
      (* 在 trace 中找到它的两个位置。
         Horder：这一次调用的 before 确实早于 after；
         Hbefore_at / Hafter_at：这两个位置分别记录了 before / after 状态。 *)
      destruct (Locate_Relaxation_Times x edge y before after Hocc)
        as [t_before [t_after [Horder [Hbefore_at Hafter_at]]]].
      (* 把位置上的记录转成可供后续引用的历史断言：
         Hbefore 说“曾在 x -> y 松弛前处于 before 状态”；
         Hafter 说“曾在同一条语句松弛后处于 after 状态”。
         它们所指的状态已由 Hocc 配对，不是重新任取的两个状态。 *)
      destruct (Read_Relaxation_States x edge y before after t_before t_after
        Hbefore_at Hafter_at) as [Hbefore Hafter].
      (* 程序先选中 x，再处理它的出边。因此在 before 状态里 x 已选中。
         这会在下面“前缀见证反而较晚”的分支中用于距离稳定性。 *)
      pose proof (Occurrence_Source_Selected x edge y before after Hocc) as Hselected.
      (* 第二步，证明当前松弛所需的起点上界：dist before x <= L(prefix)。
         这是整段归纳步最关键的衔接，不能从 IH 不加说明地直接得到。 *)
      assert (Hbound: Z_op_le (dist before x) (epath_weight g prefix)).
      {
        (* IH 有两种可能：prefix 为空；或已有某次松弛后的历史上界。 *)
        destruct IH as [[Hnil Hsrc] | [u [previous Hhistory]]].
        - (* prefix 为空，则 x=src、L(prefix)=0。
             源点初始化为 0，此后距离只减不增，所以在 before 时刻仍 <= 0。 *)
          subst prefix x. rewrite epath_weight_nil.
          eapply Before_Source_Bound; eauto.
        - (* prefix 有历史上界：Hhistory 给出某次 u -> x 松弛后
             dist(x) <= L(prefix)。把那个见证时刻称为 r。

             注意，r 未必早于当前 x -> y 的 before 时刻。
             - 若 r 在前：距离只减不增，所以
                 dist before x <= dist r x <= L(prefix)。
             - 若 before 在前：x 在 before 已选中，之后它的距离不变；
               所以 dist before x = dist r x <= L(prefix)。

             Transfer_Prefix_Bound 正是上面两个分支的已证明引理。
             它用独立证明的选中后稳定性，不假设 x 的距离已经最短。 *)
          eapply Transfer_Prefix_Bound; eauto.
      }
      (* 第三步，使用当前 x -> y 松弛的局部保证：
           Hlocal: dist after y <= dist before x + w(edge)。
         它来自本次赋值取 min 的效果，不需要 x 的最短性。 *)
      pose proof (Occurrence_Local_Guarantee x edge y before after Hocc) as Hlocal.
      (* 选择 NaturalPrefix 的“存在历史上界”分支。
         指定这次进入 y 的松弛是 x --edge--> y；其后态 after 由规则使用。 *)
      right; exists x, edge.
      unfold AfterBound.
      (* 把较长路径的权重写成 L(prefix) + w(edge)。 *)
      rewrite epath_weight_app_assoc, epath_weight_single.
      (* 局部规则把 Hbound 与 Hlocal 合起来，得到：
           dist after y <= L(prefix)+w(edge)。
         规则还要求把起点上界明确放进 before 的历史断言中，见下面几行。 *)
      apply (Relaxation_Statement_Rule x edge y before after
        (epath_weight g prefix) Hafter Hlocal).
      (* Hbefore 已经记录了“这个状态等于 before”；Hbound 又说明
         before 中 x 的距离 <= L(prefix)。将两项放在同一个快照里。
         这里没有把两个可能来自不同时刻的历史事实直接合并。 *)
      change (tr |= have (tsAtom (RelaxBefore x edge y)
        (fun s => s = before /\ Z_op_le (dist s x) (epath_weight g prefix)))).
      eapply have_tsatom_conseq with (P := fun s => s = before); [|exact Hbefore].
      intros s Heq; subst s; split; [reflexivity|exact Hbound].
  }
  (* 将一般起点版本用于最初固定的路径 p: src -> v，完成路径归纳。 *)
  eapply Hgeneral; eauto.
Qed.

(** 路径归纳先找到了某个历史时刻的上界；现在才传到程序结束的时刻。 *)
Theorem natural_final_upper_bound:
  run_evidence g src final tr ->
  forall p v, valid_epath g src p v ->
    Z_op_le (dist final v) (epath_weight g p).
Proof.
  intros Hrun p v Hpath.
  destruct (natural_path_induction Hrun p v Hpath)
    as [[Hp Hv] | [u [e Hhistory]]].
  - (* 空路径：v=src，权重=0；终态源点距离也 <= 0。 *)
    subst p v. rewrite epath_weight_nil; exact (re_source_final g src final tr Hrun).
  - (* 某次进入 v 的松弛后，距离已经 <= L(p)。此后它只会变小或不变，
         因此终态仍有 dist final v <= L(p)。 *)
    eapply Historical_Bound_To_Final; eauto.
Qed.

Theorem natural_distance_correct:
  run_evidence g src final tr -> distance_correct g src final.
Proof.
  (* 最后解释为何上界足以得到“最短”。
     上一定理说：终态距离 <= 每条有效路径的权重。
     另一个独立的路径实现性质说：每个有限终态距离本身就是某条路径的权重。
     一个数既是候选路径权重，又不大于所有候选权重，它就是其中的最小值。 *)
  intros Hrun v Hreachable.
  destruct (dist final v) as [z|] eqn:Hdistance.
  (* 有限值 z：取一条权重恰为 z 的路径 p，再对任意其他路径 q 使用上界。 *)
  - destruct (re_paths g src final tr Hrun v z Hdistance) as [p [Hpath Hweight]].
    left; split.
    + exists p; split; [split|]; auto.
      intros q Hq. rewrite Hweight, <- Hdistance.
      apply natural_final_upper_bound; auto.
    + apply Z_op_le_none_r.
  - (* None 表示正无穷。我们没有假设所有边权有限，不能把它直接解释为不可达。
         此分支用上界定理说明每条路径的权重都 >= 正无穷，满足库的无穷最小值规格。 *)
    right; split; [|reflexivity].
    intros p Hp. rewrite <- Hdistance.
    apply natural_final_upper_bound; auto.
Qed.
End NaturalArgument.

(** ** 4. 回到同一个源程序
    N0 的执行证据来自第二个文件的独立循环证明；N1–N6 采用本文件的
    历史接口论证。N7 擦除记录后，三个版本使用相同程序与后置条件。 *)
Section NaturalProgram.
Context {G V E: Type} {pg: Graph G V E} {gv: GValid G}
        {step_valid: StepValid G V E} {step_aux_unique: StepUniqueDirected G V E}
        {simple_graph: SimpleGraph G V E} (g: G) {g_valid: gvalid g}
        {eq_dec: EqDec V eq}
        {P: Type} {path: Path G V E P}
        {emptypath: EmptyPath G V E P path}
        {singlepath: SinglePath G V E P path}
        {concatpath: ConcatPath G V E P path}
        {destruct1npath: Destruct1nPath G V E P path emptypath singlepath concatpath}
        {ew: EdgeWeight G E} (src: V) (valid_src: vvalid g src)
        {weight_nonneg: forall e, Z_op_le (Some 0) (weight g e)}.

Theorem Dijkstra_natural_instrumented_correct:
  Hoare (fun '(s,tr) => s = initSt src /\ tr = nil)
        (Dijkstra' g src) (fun _ '(s,tr) => distance_correct g src s).
Proof.
  hoare_cons_post (Dijkstra_run_evidence g src
    (g_valid := g_valid) (weight_nonneg := weight_nonneg)).
  intros _ [s tr] Hrun.
  eapply natural_distance_correct; exact Hrun.
Qed.

Theorem Dijkstra_natural_correct:
  Hoare (fun s => s = initSt src) (Dijkstra g src)
        (fun _ s => distance_correct g src s).
Proof.
  eapply Hoare_fromG.
  - apply Gequiv_Dijkstra.
  - apply Dijkstra_natural_instrumented_correct.
  - intros s Hs. exists nil; auto.
Qed.
End NaturalProgram.
