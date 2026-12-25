(** * Dijkstra 三个审核版本共享的程序基础
    本文件只保留源程序、插桩、距离单调性、ghost 等价、路径实现和退出覆盖性。
    主路径归纳在 Dijkstra_natural.v / Dijkstra_trace.v；传统 cut 对照在
    Dijkstra_traditional.v。迁入时遗留的 cut 正确性证明已从共享基础移除，
    其原文保留在 Git 历史中；三个审核版本的程序定义与最终规格不变。
*)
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

Section Dijkstra.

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

Record St: Type := mkSt {
  visited: V -> Prop;
  dist: V -> option Z;
}.

Instance: Settable St := settable! mkSt <visited; dist>.


Definition initSt: St := {|
  visited := ∅;
  dist := fun v =>
    if eq_dec v src then Some 0 else None
|}.


Definition visit (u: V): program St unit :=
  update' (fun s => s <| visited ::= fun vs => vs ∪ [u] |>).

Definition relax_edge (u: V) (e: E): program St unit :=
  assume (fun s => exists v, step_aux g e u v);;
  v <- get (fun s v => step_aux g e u v);;
  update' (fun s => s <| dist ::= fun dist0 =>
    v !-> (Z_op_min (dist0 v) (Z_op_plus (dist0 u) (weight g e))); dist0 |>).

Definition process_vertex (u: V): program St unit :=
  forset (fun e => exists v, step_aux g e u v)
    (relax_edge u).

Definition unvisited (s: St) (u: V): Prop :=
  ~ u ∈ s.(visited).

Definition select_min_vertex: program St V :=
  get (fun s u => min_object_of_subset Z_op_le (fun v => unvisited s v) (s.(dist)) u).

Definition unvisited_no_reachable (s : St): Prop :=
  forall v, unvisited s v -> ~ reachable src v.

Definition body: program St (CntOrBrk unit unit) :=
  choice
    (assume (fun s => ~ unvisited_no_reachable s);;
      u <- select_min_vertex;;
      visit u;;
      process_vertex u;;
      ret (by_continue tt))
    (assume (fun s => unvisited_no_reachable s);;
      ret (by_break tt)).

Definition Dijkstra: program St unit :=
  repeat_break (fun _ => body) tt.

Local Open Scope ghost.

Inductive Tag: Type :=
| RelaxBefore: V -> E -> V -> Tag
| RelaxAfter: V -> E -> V -> Tag.

Inductive RelaxStmt: Type :=
| RelaxStmtOf: V -> E -> V -> RelaxStmt.

#[local] Instance Dijkstra_relax_statement_trace: StatementTrace RelaxStmt Tag := {|
  statement_before stmt :=
    match stmt with
    | RelaxStmtOf u e v => RelaxBefore u e v
    end;
  statement_after stmt :=
    match stmt with
    | RelaxStmtOf u e v => RelaxAfter u e v
    end;
  statement_before_injective := ltac:(intros [] []; simpl; congruence);
  statement_after_injective := ltac:(intros [] []; simpl; congruence);
  statement_before_after_disjoint := ltac:(intros [] []; simpl; congruence)
|}.

Definition relax_edge' (u: V) (e: E): programT St Tag unit :=
  ↑(assume (fun s => exists v, step_aux g e u v));;
  v <- ↑(get (fun s v => step_aux g e u v));;
  trace_statement_unit (RelaxStmtOf u e v)
    (↑(update' (fun s => s <| dist ::= fun dist0 =>
      v !-> (Z_op_min (dist0 v) (Z_op_plus (dist0 u) (weight g e))); dist0 |>))).

Definition process_vertex' (u: V): programT St Tag unit :=
  forset (fun e => exists v, step_aux g e u v)
    (relax_edge' u).

Definition body': programT St Tag (CntOrBrk unit unit) :=
  choice
    (↑(assume (fun s => ~ unvisited_no_reachable s));;
      u <- ↑(select_min_vertex);;
      ↑(visit u);;
      process_vertex' u;;
      ret (by_continue tt))
    (↑(assume (fun s => unvisited_no_reachable s));;
      ret (by_break tt)).

Definition Dijkstra': programT St Tag unit :=
  repeat_break (fun _ => body') tt.

Definition dist_state_le (later earlier: St): Prop :=
  forall v, Z_op_le (later.(dist) v) (earlier.(dist) v).

Lemma dist_state_le_refl:
  forall s, dist_state_le s s.
Proof.
  intros s v; apply Z_op_le_refl.
Qed.

Lemma dist_state_le_trans:
  forall s3 s2 s1,
    dist_state_le s3 s2 ->
    dist_state_le s2 s1 ->
    dist_state_le s3 s1.
Proof.
  intros s3 s2 s1 H32 H21 v.
  eapply Z_op_le_trans; eauto.
Qed.

Inductive dist_trace_monotone: list (Tag * St) -> Prop :=
| dist_trace_monotone_nil:
    dist_trace_monotone nil
| dist_trace_monotone_cons:
    forall event tr,
      (forall later, In later tr ->
        dist_state_le (snd later) (snd event)) ->
      dist_trace_monotone tr ->
      dist_trace_monotone (event :: tr).

Definition dist_monotonicity_inv (st: St * (@TR Tag St)): Prop :=
  let '(s, tr) := st in
  dist_trace_monotone tr /\
  forall event, In event tr -> dist_state_le s (snd event).

Lemma dist_trace_monotone_snoc:
  forall tr event,
    dist_trace_monotone tr ->
    (forall previous, In previous tr ->
      dist_state_le (snd event) (snd previous)) ->
    dist_trace_monotone (tr ++ event :: nil).
Proof.
  intros tr event Hmono.
  induction Hmono; intros Hcurrent; simpl.
  - constructor; [intros ? []|constructor].
  - constructor.
    + intros later Hlater.
      apply in_app_iff in Hlater; destruct Hlater as [Hlater | Hlater].
      * apply H; auto.
      * simpl in Hlater; destruct Hlater as [Hlater | []]; subst.
        apply Hcurrent; simpl; auto.
    + apply IHHmono.
      intros previous Hprevious.
      apply Hcurrent; simpl; auto.
Qed.

Lemma dist_monotonicity_inv_track:
  forall tag,
    Hoare dist_monotonicity_inv
          (track tag)
          (fun _ => dist_monotonicity_inv).
Proof.
  intros tag.
  hoare_cons_post Hoare_track.
  intros _ [s tr] [tr0 [Htr [Hmono Hcurrent]]].
  subst tr.
  split.
  - apply dist_trace_monotone_snoc; auto.
  - intros event Hevent.
    apply in_app_iff in Hevent; destruct Hevent as [Hevent | Hevent].
    + apply Hcurrent; auto.
    + simpl in Hevent; destruct Hevent as [Hevent | []]; subst.
      apply dist_state_le_refl.
Qed.

Lemma dist_monotonicity_inv_decrease:
  forall s1 s2 tr,
    dist_monotonicity_inv (s1, tr) ->
    dist_state_le s2 s1 ->
    dist_monotonicity_inv (s2, tr).
Proof.
  intros s1 s2 tr [Hmono Hhistory] Hdecrease.
  split; auto.
  intros event Hevent.
  eapply dist_state_le_trans; [exact Hdecrease|].
  apply Hhistory; auto.
Qed.

Lemma relax_update_decreases:
  forall s u e v,
    dist_state_le
      (s <| dist ::= fun dist0 =>
        v !-> (Z_op_min (dist0 v) (Z_op_plus (dist0 u) (weight g e))); dist0 |>)
      s.
Proof.
  intros s u e v x.
  simpl; unfold t_set.
  destruct (equiv_dec v x) as [Heq | Hneq].
  - assert (v = x) by congruence; subst; apply Z_op_le_min_le_l.
  - apply Z_op_le_refl.
Qed.

Definition trace_event_before
  (earlier later: Tag * St) (tr: list (Tag * St)): Prop :=
  exists prefix suffix,
    tr = prefix ++ earlier :: suffix /\ In later suffix.

Theorem Dist_Monotonicity:
  forall tr earlier later,
    dist_trace_monotone tr ->
    trace_event_before earlier later tr ->
    dist_state_le (snd later) (snd earlier).
Proof.
  intros tr earlier later Hmono [prefix [suffix [Htr Hlater]]].
  subst tr; revert Hmono.
  induction prefix as [|event prefix IH]; simpl; intros Hmono.
  - inversion Hmono; subst; auto.
  - inversion Hmono; subst.
    apply IH; auto.
Qed.

Lemma relax_update_dist_monotonicity:
  forall u e v,
    Hoare dist_monotonicity_inv
          ((↑(update' (fun s => s <| dist ::= fun dist0 =>
            v !-> (Z_op_min (dist0 v) (Z_op_plus (dist0 u) (weight g e)));
            dist0 |>)))%ghost)
          (fun _ => dist_monotonicity_inv).
Proof.
  intros u e v.
  intro_state_pair.
  hoare_auto_G.
  intros _ [s0 tr] [s1 [Hstate Hupdate]].
  inversion Hstate; subst.
  eapply dist_monotonicity_inv_decrease; eauto.
  apply relax_update_decreases.
Qed.

Lemma relax_edge'_dist_monotonicity:
  forall u e,
    Hoare dist_monotonicity_inv
          (relax_edge' u e)
          (fun _ => dist_monotonicity_inv).
Proof.
  intros u e.
  unfold relax_edge', trace_statement_unit.
  intro_state_pair.
  hoare_auto_G.
  destruct H0; destruct H1; subst.
  eapply Hoare_bind.
  {
    hoare_cons_pre (dist_monotonicity_inv_track (RelaxBefore u e a)).
    intros; subst; auto.
  }
  intros before_result.
  eapply Hoare_bind.
  { apply relax_update_dist_monotonicity. }
  intros update_result.
  apply dist_monotonicity_inv_track.
Qed.

Lemma process_vertex'_dist_monotonicity:
  forall u,
    Hoare dist_monotonicity_inv
          (process_vertex' u)
          (fun _ => dist_monotonicity_inv).
Proof.
  intros u; unfold process_vertex'.
  hoare_cons_post (Hoare_forset (fun _ => dist_monotonicity_inv)).
  - intros done1 done2 Hdone [s1 tr1] [s2 tr2] Hstate.
    inversion Hstate; subst; tauto.
  - intros; apply relax_edge'_dist_monotonicity.
Qed.

Lemma body'_dist_monotonicity:
  Hoare dist_monotonicity_inv
        body'
        (fun _ => dist_monotonicity_inv).
Proof.
  unfold body', select_min_vertex, visit.
  intro_state_pair.
  hoare_auto_G.
  - destruct H0 as [Hx _]; destruct H1 as [Hx0 _]; subst x x0.
    eapply Hoare_bind.
    {
      hoare_cons_pre process_vertex'_dist_monotonicity.
      intros [s2 tr] Hstate; inversion Hstate; subst.
      destruct H as [Hmono Hhistory].
      split; auto.
    }
    intros process_result.
    apply Hoare_ret'; auto.
  - destruct H0 as [Hx _]; subst x; subst s0; exact H.
Qed.

Theorem Dijkstra_dist_monotonicity:
  Hoare (fun '(s, tr) => s = initSt /\ tr = nil)
        Dijkstra'
        (fun _ => dist_monotonicity_inv).
Proof.
  unfold Dijkstra'.
  eapply Hoare_conseq_pre.
  2: {
    eapply Hoare_repeat_break with
      (P := fun _ => dist_monotonicity_inv).
    intros.
    hoare_cons_post body'_dist_monotonicity.
  }
  intros [s tr] [Hs Htr]; subst.
  split.
  - constructor.
  - intros event Hevent; contradiction.
Qed.

Lemma init_unvisited_reachable:
  ~ unvisited_no_reachable initSt.
Proof.
  unfold not; intros.
  specialize (H src).
  unfold unvisited, initSt in H; simpl in H.
  pose proof H ltac:(try split; auto).
  apply H0; reflexivity.
Qed.

Lemma Gequiv_relax_edge:
  forall u e, Gequiv (relax_edge u e) (relax_edge' u e).
Proof.
  intros u e.
  unfold relax_edge, relax_edge', trace_statement_unit.
  Gequiv_autoT.
Qed.

Lemma Gequiv_process_vertex:
  forall u, Gequiv (process_vertex u) (process_vertex' u).
Proof.
  intros u.
  unfold process_vertex, process_vertex'.
  apply Gequiv_forset.
  apply Gequiv_relax_edge.
Qed.

Lemma Gequiv_Dijkstra:
    Gequiv (Dijkstra) (Dijkstra').
Proof.
  unfold Dijkstra, Dijkstra', body, body'.
  Gequiv_autoT.
  apply Gequiv_process_vertex.
Qed.

Local Open Scope trace_scope.

(* 证明的右半部分：所有有效的的dist都对应着一条路径 *)

Definition dist_has_path (s: St): Prop :=
  forall v z,
    s.(dist) v = Some z ->
    exists p, valid_epath g src p v /\ epath_weight g p = Some z.

#[export] Instance dist_has_path_proper:
  Proper (Sets.equiv ==> eq ==> iff) (fun (_: E -> Prop) s => dist_has_path s).
Proof.
  unfold Proper, respectful, dist_has_path.
  intros done1 done2 _ s1 s2 Hs.
  subst.
  split; auto.
Qed.

Lemma initSt_dist_has_path:
  dist_has_path initSt.
Proof.
  unfold dist_has_path, initSt.
  intros v z Hv. simpl in Hv.
  destruct (eq_dec v src) as [Heq | Hneq].
  * assert (Heq': v = src) by congruence; subst; clear Heq.
    exists nil; split; [apply valid_epath_empty|inversion Hv; subst].
    rewrite epath_weight_nil.
    reflexivity.
  * discriminate.
Qed.

Lemma Dijkstra_forset_dist_has_path:
  forall u,
    Hoare ((fun '(s, tr) => dist_has_path s)
          : (St * (list (Tag * St))) -> Prop)
          (process_vertex' u)
          (fun _ '(s, tr) => dist_has_path s).
Proof.
  intros u.
  eapply Hoare_toG.
  - apply Gequiv_process_vertex.
  - unfold process_vertex.
    hoare_cons_post (Hoare_forset (fun _ s => dist_has_path s)).
    { intros set1 set2 Hseteq s1 s2 Hseq; subst; tauto. }
    { intros done e _ _ _.
    unfold relax_edge; intro_state; hoare_auto_s; subst.
    rename H1 into Hstep; rename a into v;
    rename s0 into s; rename H into Hpath.
    simpl; intros x z Hx.
    simpl in Hx.
    unfold t_set in Hx.
    destruct (equiv_dec v x) as [<- | Hneq].
    2:{ eapply Hpath; auto. }

    destruct (dist s v) as [zv|] eqn:Hv;
    destruct (dist s u) as [zu|] eqn:Hu;
    destruct (weight g e) as [we|] eqn:Hew.
    * inversion Hx; subst z; clear Hx.
      destruct (Hpath v zv Hv) as [pv [Hpv Hwv]].
      destruct (Z_le_dec zv (zu + we)).
      + exists pv; split; auto.
        rewrite Z.min_l by lia; auto.
      + destruct (Hpath u zu Hu) as [p [Hp Hw]].
        exists (p ++ e :: nil); split;
        [eapply valid_epath_snoc; eauto|].
        rewrite epath_weight_app_assoc.
        rewrite epath_weight_single.
        rewrite Hw, Hew; simpl; f_equal; lia.
    * inversion Hx; subst z; clear Hx.
      destruct (Hpath v zv Hv) as [pv [Hpv Hwv]].
      exists pv. split; auto.
    * inversion Hx; subst z; clear Hx.
      destruct (Hpath v zv Hv) as [pv [Hpv Hwv]].
      exists pv. split; auto.
    * inversion Hx; subst z; clear Hx.
      destruct (Hpath v zv Hv) as [pv [Hpv Hwv]].
      exists pv. split; auto.
    * inversion Hx; subst z; clear Hx.
      destruct (Hpath u zu Hu) as [p [Hp Hw]].
      exists (p ++ e :: nil); split;
      [eapply valid_epath_snoc; eauto|].
      rewrite epath_weight_app_assoc.
      rewrite epath_weight_single.
      rewrite Hw, Hew; simpl; reflexivity.
    * discriminate.
    * discriminate.
    * discriminate. }
  - intros st tr H; exact H.
Qed.


Definition reachable_visited (s: St): Prop :=
  forall v, reachable src v -> v ∈ s.(visited).

Definition distance_correct (s: St): Prop :=
  forall u,
    reachable src u ->
    min_value_weight_epath g src u (s.(dist) u).

Lemma break_cond_implies_reachable_visited:
  forall s, unvisited_no_reachable s -> reachable_visited s.
Proof.
  unfold unvisited_no_reachable, reachable_visited, unvisited.
  intros s Hbreak v Hreach.
  apply NNPP.
  intro Hnot_vis.
  pose proof (Hbreak v Hnot_vis) as Hnot_reach.
  contradiction.
Qed.

Theorem Dijkstra_reachable_visited:
  Hoare (fun s => s = initSt)
        Dijkstra
        (fun _ s => reachable_visited s).
Proof.
  unfold Dijkstra.
  eapply Hoare_conseq_pre; [intros; exact I |].
  eapply Hoare_repeat_break with (P := fun _ _ => True).
  intros _.
  unfold body.
  apply Hoare_choice.
  - apply Hoare_assume_bind; intros.
    eapply Hoare_bind; [apply Hoare_post_true |].
    intros.
    eapply Hoare_bind; [apply Hoare_post_true |].
    intros.
    eapply Hoare_bind; [apply Hoare_post_true |].
    intros.
    apply Hoare_ret'; intros; exact I.
  - apply Hoare_assume_bind.
    apply Hoare_ret'.
    intros s [Hcond _].
    apply break_cond_implies_reachable_visited; auto.
Qed.

End Dijkstra.
