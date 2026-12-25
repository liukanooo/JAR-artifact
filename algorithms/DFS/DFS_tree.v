
Require Import Coq.Logic.Classical_Prop.
Require Import Coq.Lists.List.
Require Import Coq.Classes.Morphisms.
Require Import SetsClass.SetsClass.
From MonadLib.StateRelMonad Require Import StateRelBasic StateRelHoare FixpointLib safeexec_lib.
From TraceLib Require Import TraceBasic TraceLogic TraceRecur CommonTactics MapLib.
From GraphLib Require Import GraphLib tarjan.

Import SetsNotation.
Import MonadNotation.
Local Open Scope monad.
Local Open Scope sets.
Local Open Scope map_scope.

Section DFS_TREE.

Context {V E: Type}
        (root: V)
        `{eq_dec: EqDec V eq}
        (g: OriginalGraphType V E)
        {origin_gvalid: OriginalGraph_gvalid g}
        (g_vvalid_root: vvalid g root).

Record St: Type := mkSt {
  visited: V -> Prop;
  fa: V -> V;
  tedge: V -> option E;
}.

Definition state_to_rootedtree
  (g0: OriginalGraphType V E) (root0: V) (s: St):
  RootedTreeType V E :=
  {|
    tarjan.vset := s.(visited);
    tarjan.theroot := root0;
    tarjan.parent := s.(fa);
    tarjan.edge := s.(tedge);
    tarjan.listV := g0.(original_listV);
  |}.

Definition initSt (root0: V): St := {|
  visited := ∅ ∪ [root0];
  fa := t_empty root0;
  tedge := t_empty None;
|}.

Definition set_tree' (u v: V) (e: E) (s: St): St := {|
  visited := s.(visited) ∪ [v];
  fa := v !-> u; s.(fa);
  tedge := v !-> Some e; s.(tedge);
|}.

Definition set_tree (u v: V) (e: E): program St unit :=
  update' (set_tree' u v e).

Ltac unfold_op := unfold set_tree.

Lemma Hoare_conj2 {A Σ}:
  forall (P1 P2 Q1 Q2: Σ -> Prop) (c: program Σ A),
    Hoare P1 c (fun _ s => Q1 s) ->
    Hoare P2 c (fun _ s => Q2 s) ->
    Hoare (fun s => P1 s /\ P2 s) c (fun _ s => Q1 s /\ Q2 s).
Proof. firstorder. Qed.

Notation T := (state_to_rootedtree g root).
Notation StT := St.
Notation TagT := (@Tag V).

(** A local plain DFS used only as a specification device for [DFS_tree]. *)

Definition plain_DFS_St: Type := V -> Prop.

Definition plain_DFS_visit (v: V): program plain_DFS_St unit :=
  update' (fun s1 => s1 ∪ Sets.singleton v).

Definition plain_DFS_f
  (W: V -> program plain_DFS_St unit) (u: V):
  program plain_DFS_St unit :=
  plain_DFS_visit u;;
  while (fun s => exists v, step g u v /\ ~ v ∈ s)
    (v <- get (fun s v => step g u v /\ ~ v ∈ s);; W v).

Definition plain_DFS (u: V): program plain_DFS_St unit :=
  Lfix plain_DFS_f u.

Lemma plain_DFS_unfold (u: V):
  plain_DFS u == plain_DFS_f plain_DFS u.
Proof.
  unfold plain_DFS.
  revert u.
  change (plain_DFS == plain_DFS_f plain_DFS).
  apply Lfix_fixpoint'.
  unfold plain_DFS_f, while, while_f.
  mono_cont_auto.
Qed.

Local Open Scope ghost_scope.

Definition plain_DFS_f'
  (W: V -> programT plain_DFS_St TagT unit) (u: V):
  programT plain_DFS_St TagT unit :=
  ↑(plain_DFS_visit u);;
  while (fun '(s, _) => exists v, step g u v /\ ~ v ∈ s)
    (v <- ↑(get (fun s v => step g u v /\ ~ v ∈ s));; W v).

Definition plain_DFS' (u: V): programT plain_DFS_St TagT unit :=
  trace_call plain_DFS_f' u.

Lemma Gequiv_plain_DFS (u: V):
  Gequiv (plain_DFS u) (plain_DFS' u).
Proof.
  unfold plain_DFS, plain_DFS'. apply Gequiv_trace_call.
  intros W W' a HW. unfold plain_DFS_f, plain_DFS_f'.
  Gequiv_autoT.
Qed.

Lemma plain_DFS_keep_trace_inv:
  keep_trace_inv plain_DFS_f'.
Proof.
  unfold keep_trace_inv, plain_DFS_f', keepG.
  intros.
  hoare_bind Hoare_liftG_keepG.
  simpl; clear a0.
  hoare_cons_post (Hoare_while _ _ (fun '(_, tr) => P tr)).
  apply Hoare_conseq_pre with (P2:= fun '(_, tr) => P tr).
  intros (s, tr); tauto.
  hoare_bind Hoare_liftG_keepG.
  auto.
Qed.

#[local] Instance TraceCallPlainDFS: TraceCall plain_DFS_f' := {|
  trace_inv_f := plain_DFS_keep_trace_inv;
  origin_prog := plain_DFS;
  call_Gequiv := Gequiv_plain_DFS
|}.

Lemma plain_DFS_keep_visit (u v: V):
  Hoare (fun s => v ∈ s)
        (plain_DFS u)
        (fun _ s => v ∈ s).
Proof.
  unfold plain_DFS.
  apply Hoare_fix with
    (P:= fun _ s => v ∈ s)
    (Q:= fun _ _ s => v ∈ s).
  intros; unfold plain_DFS_f; clear u; rename a into u.
  intro_state.
  unfold plain_DFS_visit.
  hoare_auto_s.
  hoare_cons (Hoare_while _ _ (fun s => v ∈ s)).
  {
    intros; subst.
    left; auto.
  }
  hoare_auto; simpl.
  hoare_cons_pre H.
Qed.

Definition plain_DFS_neighbor_visit (u: V) (s: plain_DFS_St): Prop :=
  forall v, step g u v -> v ∈ s.

Lemma plain_DFS_visit_neighbor (u: V):
  Hoare ATrue
        (plain_DFS u)
        (fun _ s => u ∈ s /\ plain_DFS_neighbor_visit u s).
Proof.
  unfold plain_DFS.
  hoare_fix_lv_auto_conj V unit tt.
  apply plain_DFS_keep_visit.
  simpl; intros; clear c u; rename a into u.
  unfold plain_DFS_f.
  intro_state; clear H1.
  unfold plain_DFS_visit; hoare_auto_s.
  hoare_cons (Hoare_while _ _ (fun s => u ∈ s)).
  {
    intros; subst.
    right; easy.
  }
  {
    simpl; intros; split; try tauto.
    unfold plain_DFS_neighbor_visit; destruct H1.
    intros; apply NNPP; intros con.
    apply H2.
    exists v; tauto.
  }
  hoare_auto; simpl.
  hoare_cons_pre (H a u).
Qed.

Lemma plain_DFS_visit_self (u: V):
  Hoare ATrue
        (plain_DFS u)
        (fun _ s => u ∈ s).
Proof.
  unfold plain_DFS.
  hoare_fix_lv_auto_conj V unit tt.
  apply plain_DFS_keep_visit.
  simpl; clear u; intros W IH _ u _.
  unfold plain_DFS_f.
  intro_state; clear H.
  unfold plain_DFS_visit; hoare_auto_s.
  hoare_cons (Hoare_while _ _ (fun s => u ∈ s)).
  intros; subst; right; easy.
  hoare_auto; simpl.
  hoare_cons_pre IH.
Qed.

Definition plain_DFS_visited_reachable (u: V) (s: plain_DFS_St): Prop :=
  forall v, v ∈ s -> reachable g u v.

Lemma plain_DFS_visited_reachable_add (u v: V) (s1 s2: plain_DFS_St):
  plain_DFS_visited_reachable u s1 ->
  reachable g u v ->
  s2 = s1 ∪ Sets.singleton v ->
  plain_DFS_visited_reachable u s2.
Proof.
  unfold plain_DFS_visited_reachable; intros.
  rewrite H1 in H2; destruct H2.
  apply H; auto.
  inversion H2; subst; easy.
Qed.

Lemma plain_DFS_visit_reachable (u: V):
  Hoare (fun s => s == ∅)
        (plain_DFS u)
        (fun _ => plain_DFS_visited_reachable u).
Proof.
  unfold plain_DFS.
  hoare_cons (Hoare_fix
    (fun v s => reachable g u v /\ plain_DFS_visited_reachable u s)
    (fun _ _ => plain_DFS_visited_reachable u)).
  {
    split; try easy.
    unfold plain_DFS_visited_reachable.
    intros v; rewrite H.
    sets_unfold; tauto.
  }
  intros W IH v.
  unfold plain_DFS_f.
  intro_state; destruct H.
  unfold plain_DFS_visit; hoare_auto_s; simpl.
  hoare_cons (Hoare_while _ _ (plain_DFS_visited_reachable u)).
  intros; eapply plain_DFS_visited_reachable_add; eauto.
  intro_state.
  destruct H1 as [_ Hs1].
  hoare_auto_s.
  hoare_cons_pre IH.
  intros; subst.
  split; auto.
  eapply reachable_step_reachable; eauto; tauto.
Qed.

Local Open Scope trace_scope.

Definition plain_DFS_visited_in :
  plain_DFS_St * (@TR TagT plain_DFS_St) -> Prop :=
  fun '(s, tr) => forall v, v ∈ s -> tr |= have (t↑(In v)).

Lemma plain_DFS_visited_In (u v: V):
  Hoare (fun '(s, tr) => s == ∅ /\ tr = nil)
        (plain_DFS' u)
        (fun _ '(s, tr) => v ∈ s -> tr |= have (t↑(In v))).
Proof.
  unfold plain_DFS'.
  apply Hoare_conseq_post with
    (Q2:= fun _ => plain_DFS_visited_in).
  { intros _ (s, tr) H; apply H. }
  clear v.
  hoare_cons_pre (Hoare_fix
    (fun _ => plain_DFS_visited_in) (fun _ _ => plain_DFS_visited_in)).
  {
    intros (s, tr) [H _] v.
    unfold plain_DFS_visited_in; rewrite H.
    sets_unfold; tauto.
  }
  clear u; intros W IH u.
  rewrite trace_call_f_unit. unfold plain_DFS_f'.
  intro_state_pair.
  hoare_bind' Hoare_track_s.
  unfold plain_DFS_visit.
  hoare_auto_G.
  apply Hoare_conseq_pre with (P2 := plain_DFS_visited_in).
  {
    intros (s0, tr) Hs0; inversion Hs0; subst; clear Hs0.
    intros v Hv; subst.
    apply app_have_atom.
    destruct Hv.
    - left; apply H; auto.
    - right; sets_unfold in H0; subst.
      apply singleton_have_atom.
      simpl; auto.
  }
  try clear s; try clear H; try clear l.
  hoare_bind Hoare_while.
  {
    intro_state_pair.
    hoare_auto_G.
    my_destruct H0; subst.
    hoare_cons_pre IH.
    intros (?, ?) ?.
    inversion H0; subst; tauto.
  }
  simpl; clear a.
  hoare_cons_pre (Hoare_track_inv); intros.
  apply app_have_atom; left.
  apply H; auto.
Qed.

Lemma plain_DFS_in_then_visited (u v: V):
  Hoare (fun '(s, tr) => tr = nil)
        (plain_DFS' u)
        (fun _ '(_, tr) =>
          trace_in_implies (fun _ => ATrue) plain_DFS_neighbor_visit v tr).
Proof.
  eapply Hoare_trace_in_implies; simpl.
  clear u v; intros u.
  hoare_cons_post plain_DFS_visit_neighbor.
Qed.

Definition plain_DFS_visit_persist
  (v: V): plain_DFS_St * (@TR TagT plain_DFS_St) -> Prop :=
  fun '(s, tr) =>
  tr |= have (s↑(fun s => v ∈ s)) -> v ∈ s.

Lemma plain_DFS_visit_persist_track
  (v: V) (s: plain_DFS_St) (t: TagT) (tr: @TR TagT plain_DFS_St):
  plain_DFS_visit_persist v (s, tr) ->
  plain_DFS_visit_persist v (s, tr ++ (t , s) :: nil).
Proof.
  unfold plain_DFS_visit_persist; intros.
  rewrite app_have_atom in H0; destruct H0.
  - auto.
  - apply @singleton_have_atom with (T:= TagT) in H0.
    simpl in H0; auto.
Qed.

Lemma plain_DFS_visit_persist_inv (u v: V):
  Hoare (fun '(s, tr) => s == ∅ /\ tr = nil)
        (plain_DFS' u)
        (fun _ => plain_DFS_visit_persist v).
Proof.
  match goal with
  | |- Hoare _ _ ?Q => apply Hoare_conseq_pre with (P2 := Q tt)
  end.
  {
    intros (s, tr) [_ H].
    subst; unfold plain_DFS_visit_persist; intros.
    apply not_nil_have in H; tauto.
  }
  unfold plain_DFS', trace_call.
  hoare_fix_nolv_auto V; clear u.
  intros W IH u.
  rewrite trace_call_f_unit. unfold plain_DFS_f'.
  hoare_bind Hoare_track_inv.
  apply plain_DFS_visit_persist_track; auto.
  simpl; clear a.
  intro_state_pair.
  unfold plain_DFS_visit; hoare_auto_G.
  apply Hoare_conseq_pre with (P2 := plain_DFS_visit_persist v).
  {
    intros (?, ?) Hs.
    inversion Hs; subst.
    unfold plain_DFS_visit_persist; intros.
    left; apply H; auto.
  }
  hoare_bind Hoare_while.
  {
    intro_state_pair.
    hoare_auto_G.
    my_destruct H1; subst.
    hoare_cons_pre IH.
    intros ? ?; subst; tauto.
  }
  hoare_cons_pre Hoare_track_inv.
  intros ? ?; apply plain_DFS_visit_persist_track.
Qed.

Lemma plain_DFS_neighbor_visited' (u v: V):
  Hoare (fun '(s, tr) => s == ∅ /\ tr = nil)
        (plain_DFS' u)
        (fun _ '(s, tr) => v ∈ s -> plain_DFS_neighbor_visit v s).
Proof.
  unfold plain_DFS_neighbor_visit.
  apply Hoare_conseq_post with (Q2:= fun a x =>
    forall v0, (fun v0 (a:unit) '(s, _) =>
      v ∈ s -> step g v v0 -> v0 ∈ s) v0 a x).
  intros _ (s, tr); intros; auto.
  apply hoare_bind_forall; intros v0.
  eapply Hoare_conseq_post.
  2:{
    do 2 apply Hoare_conj.
    apply plain_DFS_visited_In with (v:=v).
    hoare_cons_pre (plain_DFS_in_then_visited _ v).
    intros (s, tr); tauto.
    apply plain_DFS_visit_persist_inv with (v:=v0).
    hoare_cons_pre trace_call_local_out.
    unfold ATrue; tauto.
  }
  simpl; unfold trace_in_implies, plain_DFS_visit_persist,
    plain_DFS_neighbor_visit.
  intros _ (s, tr); intros.
  my_destruct H.
  apply H2.
  unfold trace_in_implies in H3.
  apply have_tsatom_satom in H3.
  eapply have_atom_conseq. 2: apply H3.
  unfold sAtom; intros (?, ?); intros; auto.
  eapply have_atom_conseq. 2: apply H; auto.
  unfold tsAtom, ATrue; intros (?, ?); intros; auto.
Qed.

Theorem plain_DFS_neighbor_visited (u: V):
  Hoare (fun s => s == ∅)
        (plain_DFS u)
        (fun _ s => forall v, v ∈ s -> plain_DFS_neighbor_visit v s).
Proof.
  apply hoare_bind_forall; intros v.
  eapply Hoare_fromG.
  apply Gequiv_plain_DFS.
  apply plain_DFS_neighbor_visited'.
  intros; exists nil; auto.
Qed.

Lemma plain_DFS_path_exists_pair:
  forall v u (P: V -> Prop),
    reachable g v u -> P v -> ~ P u ->
    exists w z, reachable g v z /\ step g z w /\ P z /\ ~ P w.
Proof.
  intros.
  apply NNPP; intros Hnot.
  assert
  (Hs: forall w z, reachable g v z -> step g z w -> P z -> P w).
  {
    intros.
    apply NNPP; intros wnot.
    apply Hnot.
    exists w, z; tauto.
  }
  clear Hnot.
  assert
  (HP: forall w, reachable g v w -> P w).
  {
    intros w Hr.
    induction Hr.
    change (nsteps (step g) x v w) with ((v, w) ∈ nsteps (step g) x) in H2.
    rewrite nsteps_nsteps' in H2.
    sets_unfold in H2.
    revert H2; revert w.
    rename x into n; induction n; simpl; intros.
    - inversion H2.
      subst; auto.
    - sets_unfold in H2.
      destruct H2 as [z [? ?]].
      pose proof (IHn _ H2).
      change (nsteps' (step g) n v z) with
        ((v, z) ∈ nsteps' (step g) n) in H2.
      rewrite <- nsteps_nsteps' in H2.
      assert (reachable g v z).
      {
         sets_unfold in H2; unfold reachable, clos_refl_trans; sets_unfold.
         exists n; auto.
      }
      eapply Hs; eauto.
  }
  apply HP in H; tauto.
Qed.

Lemma plain_DFS_pair_contra: forall v u s,
  reachable g v u -> v ∈ s -> ~ u ∈ s ->
  (forall v, v ∈ s -> plain_DFS_neighbor_visit v s) -> False.
Proof.
  intros.
  pose proof (plain_DFS_path_exists_pair v u s H H0 H1).
  destruct H3 as (w & z & ?).
  unfold plain_DFS_neighbor_visit in H2.
  destruct H3 as (? & ? & ? & ?).
  apply H6.
  apply (H2 z); tauto.
Qed.

Theorem plain_DFS_visited_reachable_iff:
  forall (v u: V),
    Hoare (fun s => s == ∅)
          (plain_DFS v)
          (fun _ s => u ∈ s <-> reachable g v u).
Proof.
  intros.
  eapply Hoare_conseq_post.
  2:{
    eapply Hoare_conj.
    eapply Hoare_conj.
    hoare_cons_pre plain_DFS_visit_self.
    unfold ATrue; tauto.
    apply plain_DFS_visit_reachable.
    apply plain_DFS_neighbor_visited.
  }
  simpl; intros.
  split; intros.
  - destruct H.
    apply H; auto.
  - apply NNPP; intros Hu.
    sets_unfold in H; sets_unfold in Hu; sets_unfold.
    my_destruct H.
    eapply plain_DFS_pair_contra; sets_unfold; eauto; auto.
Qed.

(** DFS-tree program: it has the same search structure as [DFS], and the only
    state update at the recursive [u]-[v] step is adding [(u,v)] to the tree. *)

Definition dfs_tree_for_branch1 (e0: E) (u v: V)
           (W: V -> program StT unit): program StT unit :=
  set_tree u v e0;;
  W v.

Definition dfs_tree_forset_body (u: V) (W: V -> program StT unit):
  E -> program StT unit :=
  fun e0 =>
    v <- get (fun _ v => step_aux g e0 u v);;
    if_else (fun s => ~ v ∈ s.(visited))
      (dfs_tree_for_branch1 e0 u v W)
      (return tt).

Definition dfs_tree_loop_body (u: V) (W: V -> program StT unit) :=
  forset (fun e0 => exists v, step_aux g e0 u v)
    (dfs_tree_forset_body u W).

Definition dfs_tree_f (W: V -> program StT unit) (u: V): program StT unit :=
  dfs_tree_loop_body u W.

Definition dfs_tree := Lfix dfs_tree_f.

(** Paper-facing source program.  The implementation below fuses
    [set_parent; visit_vertex] into [set_tree], while this definition keeps the
    visit at recursive-frame entry as in Figure 5 of the paper. *)

Definition initSt_unvisited: St := {|
  visited := ∅;
  fa := t_empty root;
  tedge := t_empty None;
|}.

Definition visit_vertex' (u: V) (s: St): St :=
  {|
    visited := s.(visited) ∪ [u];
    fa := s.(fa);
    tedge := s.(tedge);
  |}.

Definition visit_vertex (u: V): program St unit :=
  update' (visit_vertex' u).

Definition set_parent' (u v: V) (e: E) (s: St): St := {|
  visited := s.(visited);
  fa := v !-> u; s.(fa);
  tedge := v !-> Some e; s.(tedge);
|}.

Definition set_parent (u v: V) (e: E): program St unit :=
  update' (set_parent' u v e).

Lemma set_parent_visit_state:
  forall u v e s,
    visit_vertex' v (set_parent' u v e s) = set_tree' u v e s.
Proof. reflexivity. Qed.

Lemma set_parent_visit_equiv_set_tree:
  forall u v e,
    set_parent u v e;; visit_vertex v == set_tree u v e.
Proof.
  intros; unfold set_parent, visit_vertex, set_tree, update', update.
  sets_unfold; intros s1 result s2; split; intros Hexec.
  - destruct Hexec as [mid [state [Hparent Hvisit]]].
    change (state = set_parent' u v e s1) in Hparent.
    change (s2 = visit_vertex' v state) in Hvisit.
    subst state; subst s2.
    rewrite set_parent_visit_state; reflexivity.
  - change (s2 = set_tree' u v e s1) in Hexec; subst s2.
    exists tt, (set_parent' u v e s1); split.
    + reflexivity.
    + change (set_tree' u v e s1 =
        visit_vertex' v (set_parent' u v e s1)).
      symmetry; apply set_parent_visit_state.
Qed.

Definition dfs_tree_spec_for_branch1 (e0: E) (u v: V)
  (W: V -> program StT unit): program StT unit :=
  set_parent u v e0;;
  W v.

Definition dfs_tree_spec_forset_body
  (u: V) (W: V -> program StT unit): E -> program StT unit :=
  fun e0 =>
    v <- get (fun _ v => step_aux g e0 u v);;
    if_else (fun s => ~ v ∈ s.(visited))
      (dfs_tree_spec_for_branch1 e0 u v W)
      (return tt).

Definition dfs_tree_spec_loop_body
  (u: V) (W: V -> program StT unit) :=
  forset (fun e0 => exists v, step_aux g e0 u v)
    (dfs_tree_spec_forset_body u W).

Definition dfs_tree_spec_f
  (W: V -> program StT unit) (u: V): program StT unit :=
  visit_vertex u;;
  dfs_tree_spec_loop_body u W.

Definition dfs_tree_spec := Lfix dfs_tree_spec_f.

Lemma dfs_tree_spec_forset_body_fusion:
  forall (W: V -> program StT unit) u e,
    dfs_tree_spec_forset_body u
      (fun v => visit_vertex v;; W v) e ==
    dfs_tree_forset_body u W e.
Proof.
  intros W u e.
  unfold dfs_tree_spec_forset_body, dfs_tree_forset_body,
    dfs_tree_spec_for_branch1, dfs_tree_for_branch1.
  apply bind_equiv; [reflexivity|].
  hnf; intros v.
  unfold if_else.
  apply choice_case_equiv.
  - apply bind_equiv; [reflexivity|].
    hnf; intros [].
    rewrite <- bind_assoc.
    setoid_rewrite set_parent_visit_equiv_set_tree.
    reflexivity.
  - reflexivity.
Qed.

Lemma dfs_tree_spec_loop_body_fusion:
  forall (W: V -> program StT unit) u,
    dfs_tree_spec_loop_body u (fun v => visit_vertex v;; W v) ==
    dfs_tree_loop_body u W.
Proof.
  intros W u.
  unfold dfs_tree_spec_loop_body, dfs_tree_loop_body, forset.
  assert (Hfix:
    Lfix (forset_f
      (dfs_tree_spec_forset_body u (fun v => visit_vertex v;; W v))) ==
    Lfix (forset_f (dfs_tree_forset_body u W))).
  {
    apply Lfix_congr_weak; intros X Y HXY.
    unfold forset_f.
    hnf; intros universe.
    apply choice_case_equiv.
    - apply bind_equiv; [reflexivity|].
      hnf; intros e.
      apply bind_equiv.
      + apply dfs_tree_spec_forset_body_fusion.
      + hnf; intros []; apply HXY.
    - reflexivity.
  }
  apply Hfix.
Qed.

Lemma forset_body_equiv {A: Type}:
  forall (universe: A -> Prop) (body1 body2: A -> program StT unit),
    (forall a, body1 a == body2 a) ->
    forset universe body1 == forset universe body2.
Proof.
  intros universe body1 body2 Hbody; unfold forset.
  assert (Hfix: Lfix (forset_f body1) == Lfix (forset_f body2)).
  {
    apply Lfix_congr_weak; intros X Y HXY.
    unfold forset_f; hnf; intros remaining.
    apply choice_case_equiv.
    - apply bind_equiv; [reflexivity|].
      hnf; intros a.
      apply bind_equiv.
      + apply Hbody.
      + hnf; intros []; apply HXY.
    - reflexivity.
  }
  apply Hfix.
Qed.

Lemma dfs_tree_spec_f_equiv:
  forall W1 W2,
    W1 == W2 -> dfs_tree_spec_f W1 == dfs_tree_spec_f W2.
Proof.
  intros W1 W2 HW; hnf; intros u.
  unfold dfs_tree_spec_f, dfs_tree_spec_loop_body.
  apply bind_equiv; [reflexivity|].
  hnf; intros [].
  apply forset_body_equiv; intros e.
  unfold dfs_tree_spec_forset_body.
  apply bind_equiv; [reflexivity|].
  hnf; intros v.
  unfold if_else.
  apply choice_case_equiv.
  - apply bind_equiv; [reflexivity|].
    hnf; intros [].
    unfold dfs_tree_spec_for_branch1.
    apply bind_equiv; [reflexivity|].
    hnf; intros []; apply HW.
  - reflexivity.
Qed.

Lemma dfs_tree_functional_fusion:
  forall W,
    dfs_tree_spec_f (fun v => visit_vertex v;; W v) ==
    (fun u => visit_vertex u;; dfs_tree_f W u).
Proof.
  intros W; hnf; intros u.
  unfold dfs_tree_spec_f, dfs_tree_f.
  apply bind_equiv; [reflexivity|].
  hnf; intros [].
  apply dfs_tree_spec_loop_body_fusion.
Qed.

Lemma dfs_tree_iter_fusion:
  forall n,
    Nat.iter n dfs_tree_spec_f
      (∅: V -> program StT unit) ==
    (fun u => visit_vertex u;;
      Nat.iter n dfs_tree_f (∅: V -> program StT unit) u).
Proof.
  induction n; simpl.
  - hnf; intros u; unfold bind; sets_unfold.
    intros s1 result s2; split; [tauto|].
    intros [entry_result [state [Hvisit Hempty]]]; contradiction.
  - etransitivity.
    + apply dfs_tree_spec_f_equiv; exact IHn.
    + apply dfs_tree_functional_fusion.
Qed.

Theorem dfs_tree_spec_fusion:
  forall u,
    dfs_tree_spec u == visit_vertex u;; dfs_tree u.
Proof.
  intros u.
  unfold dfs_tree_spec, dfs_tree, Lfix, Sets.indexed_union.
  sets_unfold; intros s1 result s2; split; intros Hexec.
  - destruct Hexec as [n Hexec].
    pose proof (dfs_tree_iter_fusion n) as Hfusion.
    specialize (Hfusion u); apply Hfusion in Hexec.
    destruct Hexec as [entry_result [visited_state [Hvisit Hworker]]].
    exists entry_result, visited_state; split; auto.
    exists n; exact Hworker.
  - destruct Hexec as [entry_result [visited_state [Hvisit [n Hworker]]]].
    exists n.
    pose proof (dfs_tree_iter_fusion n) as Hfusion.
    specialize (Hfusion u); apply Hfusion.
    exists entry_result, visited_state; auto.
Qed.

(** Ghost version used to recover DFS visitation order. *)

Local Open Scope ghost_scope.

Definition dfs_tree_for_branch1' (W: V -> programT StT TagT unit)
           (e0: E) (u v: V): programT StT TagT unit :=
  ↑(set_tree u v e0);;
  W v.

Definition dfs_tree_loop_body' (W: V -> programT StT TagT unit) (u: V) :=
  forset (fun e0 => exists v, step_aux g e0 u v)
    (fun e0 =>
      v <- ↑(get (fun _ v => step_aux g e0 u v));;
      if_else (fun '(s, _) => ~ v ∈ s.(visited))
        (dfs_tree_for_branch1' W e0 u v)
        (return tt)).

Definition dfs_tree_f' (W: V -> programT StT TagT unit) (u: V) :=
  dfs_tree_loop_body' W u.

Definition dfs_tree_postvisit' := trace_call dfs_tree_f'.

Lemma Gequiv_dfs_tree_postvisit (u: V):
  Gequiv (dfs_tree u) (dfs_tree_postvisit' u).
Proof.
  unfold dfs_tree, dfs_tree_postvisit'. apply Gequiv_trace_call.
  intros W W' a HW. unfold dfs_tree_f, dfs_tree_f',
    dfs_tree_loop_body, dfs_tree_loop_body',
    dfs_tree_forset_body.
  Gequiv_autoT.
  unfold dfs_tree_for_branch1, dfs_tree_for_branch1'.
  Gequiv_autoT.
Qed.

Definition dfs_tree_spec_for_branch1'
  (W: V -> programT StT TagT unit) (e0: E) (u v: V):
  programT StT TagT unit :=
  ↑(set_parent u v e0);;
  W v.

Definition dfs_tree_spec_loop_body'
  (W: V -> programT StT TagT unit) (u: V) :=
  forset (fun e0 => exists v, step_aux g e0 u v)
    (fun e0 =>
      v <- ↑(get (fun _ v => step_aux g e0 u v));;
      if_else (fun '(s, _) => ~ v ∈ s.(visited))
        (dfs_tree_spec_for_branch1' W e0 u v)
        (return tt)).

Definition dfs_tree_spec_f'
  (W: V -> programT StT TagT unit) (u: V):
  programT StT TagT unit :=
  ↑(visit_vertex u);;
  dfs_tree_spec_loop_body' W u.

Definition dfs_tree_spec' (u: V): programT StT TagT unit :=
  trace_call dfs_tree_spec_f' u.

Lemma Gequiv_dfs_tree_spec (u: V):
  Gequiv (dfs_tree_spec u) (dfs_tree_spec' u).
Proof.
  unfold dfs_tree_spec, dfs_tree_spec'. apply Gequiv_trace_call.
  intros W W' a HW. unfold dfs_tree_spec_f,
    dfs_tree_spec_f', dfs_tree_spec_loop_body,
    dfs_tree_spec_loop_body', dfs_tree_spec_forset_body.
  Gequiv_autoT.
  unfold dfs_tree_spec_for_branch1, dfs_tree_spec_for_branch1'.
  Gequiv_autoT.
Qed.

Definition dfs_tree' := dfs_tree_spec'.

Lemma Gequiv_dfs_tree (u: V):
  Gequiv (dfs_tree_spec u) (dfs_tree' u).
Proof. apply Gequiv_dfs_tree_spec. Qed.

Lemma dfs_tree_keep_trace_inv:
  keep_trace_inv dfs_tree_f'.
Proof.
  unfold keep_trace_inv, dfs_tree_f', keepG; intros.
  unfold dfs_tree_loop_body'.
  hoare_cons (Hoare_forset (fun _ '(_, g0) => P g0)); try easy.
  intros.
  hoare_bind Hoare_liftG_keepG; simpl.
  unfold if_else; hoare_auto.
  2:{
    tauto.
  }
  unfold dfs_tree_for_branch1'.
  eapply Hoare_conseq_pre.
  2: hoare_bind (Hoare_liftG_keepG P).
  intros (s, ?); tauto.
  apply H.
Qed.

#[export] Instance TraceCallDFSTree: TraceCall dfs_tree_f' := {|
  trace_inv_f := dfs_tree_keep_trace_inv;
  origin_prog := dfs_tree;
  call_Gequiv := Gequiv_dfs_tree_postvisit;
|}.

(** Local tree-update and DFS-loop facts for the standalone DFS-tree proof. *)

Lemma tree_keep_step (s: StT) (x y u v: V) (e: E):
  ~ visited s v ->
  step (T s) x y ->
  step (T (set_tree' u v e s)) x y.
Proof.
  intros Hv Hstep.
  destruct Hstep as [e0 []].
  exists e0; split; simpl in *.
  - left; auto.
  - left; auto.
  - equiv_dec_simpl v y.
  - equiv_dec_simpl v y.
Qed.

Lemma tree_keep_offspring (s: StT) (x y u v: V) (e: E):
  ~ visited s v ->
  offspring (T s) x y ->
  offspring (T (set_tree' u v e s)) x y.
Proof.
  intros.
  unfold offspring, reachable in *.
  induction_1n H0.
  reflexivity.
  transitivity_1n x0; auto.
  apply tree_keep_step; auto.
Qed.

Lemma step_easy (u v: V) (e: E) (s: StT):
  u ∈ s.(visited) ->
  step_aux (T (set_tree' u v e s)) e u v.
Proof.
  intros; split; simpl.
  - left; auto.
  - right; reflexivity.
  - equiv_dec_refl v.
  - equiv_dec_refl v.
Qed.

Lemma dfs_tree_set_tree_keep_visited (u v w: V) (e: E):
  Hoare (fun s => w ∈ s.(visited))
        (set_tree u v e)
        (fun _ s => w ∈ s.(visited)).
Proof.
  unfold set_tree, set_tree'; unfold_op.
  intro_state; hoare_auto_s; subst.
  left; auto.
Qed.

Lemma dfs_tree_set_tree_keep_offspring (u v x y: V) (e: E):
  Hoare (fun s => offspring (T s) x y /\ ~ v ∈ s.(visited))
        (set_tree u v e)
        (fun _ s => offspring (T s) x y).
Proof.
  unfold set_tree; unfold_op.
  intro_state.
  hoare_auto_s.
  my_destruct H.
  subst; apply tree_keep_offspring; auto.
Qed.

Definition DFS_loop (u: V) :=
  while (fun s : plain_DFS_St => exists v : V, step g u v /\ ~ v ∈ s)
        (v <- get (fun (s : plain_DFS_St) (v : V) => step g u v /\ ~ v ∈ s);;
         plain_DFS v).

Lemma safeExec_DFS_to_loop (u: V) (s: StT) X:
  safeExec (fun hs => hs ∪ [u] == visited s) (plain_DFS u) X ->
  safeExec (fun hs => hs == visited s) (DFS_loop u) X.
Proof.
  intros Hs.
  rewrite plain_DFS_unfold in Hs; unfold plain_DFS_f in Hs.
  eapply (safeExec_bind_high tt (fun _ hs => hs == visited s)) in Hs.
  2:{
    intros s2 Hs2; eexists.
    split.
    unfold plain_DFS_visit, update', update.
    reflexivity. tauto.
  }
  unfold DFS_loop; tauto.
Qed.

Lemma DFS_loop_unfold (u: V):
  DFS_loop u ==
  choice
    (assume (fun s : plain_DFS_St => exists v : V, step g u v /\ ~ v ∈ s) ;;
      (v <- get (fun (s : plain_DFS_St) (v : V) => step g u v /\ ~ v ∈ s);;
       plain_DFS v);;
      DFS_loop u)
    (assume (fun s : plain_DFS_St => ~ (exists v : V, step g u v /\ ~ v ∈ s)) ;;
     return tt).
Proof.
  unfold DFS_loop.
  rewrite while_unfold; reflexivity.
Qed.

Lemma dfs_tree_rel_loop_inv (e: E) (u a: V) s done
  (Hinv: forall (e : E) (v : V),
      e ∈ done -> step_aux g e u v -> v ∈ visited s)
  (Ha: step_aux g e u a):
  forall (e0 : E) (v : V),
    e0 ∈ done ∪ [e] -> original_step_aux g e0 u v -> v ∈ visited s ∪ [a].
Proof.
  intros e0 v He0a He0b.
  destruct He0a.
  {
    left.
    eapply Hinv; eauto; tauto.
  }
  sets_unfold in H; subst e.
  pose proof step_aux_unique_undirected
    g e0 _ _ _ _ origin_gvalid Ha He0b.
  assert (Hva: v = a).
  { do 2 destruct H; subst; easy. }
  subst v; sets_unfold; tauto.
Qed.

Lemma in_union_eq {A: Type} (s: A -> Prop) (x: A):
  x ∈ s ->
  s ∪ [x] == s.
Proof.
  intros Hx; split; intros.
  - destruct H. tauto.
    sets_unfold in H; subst x; tauto.
  - left; tauto.
Qed.

(** Trace properties used to prove the final tree has no cross edge. *)

Local Open Scope trace_scope.

Notation TRT := (@TR TagT StT).

Definition visited_in : StT * TRT -> Prop :=
  fun '(s, tr) => forall v, v ∈ s.(visited) -> tr |= have (t↑(In v)).

Definition visited_in_except_u (u: V): StT * TRT -> Prop :=
  fun '(s, tr) => forall v, v <> u -> v ∈ s.(visited) -> tr |= have (t↑(In v)).

Definition visited_persist: StT * TRT -> Prop :=
  fun '(s, tr) => forall v, tr |= have (t↑(In v)) -> v ∈ s.(visited).

Definition visited_persist_within (u: V): StT * TRT -> Prop :=
  fun '(s, tr) => (forall v, tr |= have (t↑(In v)) -> v ∈ s.(visited)) /\ u ∈ s.(visited).

Lemma dfs_tree_track_in_visited_in (u: V):
  Hoare (visited_in_except_u u)
        (track (In u))
        (fun _ => visited_in).
Proof.
  intro_state_pair.
  hoare_cons_post Hoare_track_s.
  intros; subst; intros v Hv.
  destruct (classic (v = u)); subst.
  * apply app_have_atom; right;
    apply singleton_have_atom; reflexivity.
  * apply app_have_atom; left; auto.
Qed.

Lemma dfs_tree_track_out_visited_in (u: V):
  Hoare (visited_in)
        (track (Out u))
        (fun _ => visited_in).
Proof.
  intro_state_pair.
  hoare_cons_post Hoare_track_s.
  intros; subst; intros v Hv.
  apply app_have_atom; left; auto.
Qed.

Lemma dfs_tree_set_tree_visited_in (u v: V) (e: E):
  Hoare (visited_in)
        ((↑ (set_tree u v e))%ghost)
        (fun _ => visited_in_except_u v).
Proof.
  unfold set_tree, set_tree'.
  intro_state_pair.
  hoare_auto_G.
  simpl; intros _ ? [?[]]; subst; simpl; intros.
  destruct H1; [|exfalso]; auto.
Qed.

Lemma dfs_tree_track_in_visited_persist (u: V):
  Hoare (visited_persist_within u)
        (track (In u))
        (fun _ => visited_persist).
Proof.
  intro_state_pair.
  hoare_cons_post Hoare_track_s.
  intros; subst; intros v Hv.
  destruct (classic (v = u)); subst.
  * apply H.
  * apply app_have_atom in Hv as [].
    ** apply H; auto.
    ** rewrite singleton_have_atom in H1.
       inversion H1; subst; apply H.
Qed.

Lemma dfs_tree_track_out_visited_persist (u: V):
  Hoare (visited_persist)
        (track (Out u))
        (fun _ => visited_persist).
Proof.
  intro_state_pair.
  hoare_cons_post Hoare_track_s.
  intros; subst; intros v Hv.
  apply app_have_atom in Hv as []; auto.
  rewrite singleton_have_atom in H0; inversion H0; auto.
Qed.

Lemma dfs_tree_set_tree_visited_persist (u v: V) (e: E):
  Hoare (visited_persist)
        ((↑ (set_tree u v e))%ghost)
        (fun _ => visited_persist_within v).
Proof.
  unfold set_tree, set_tree'.
  intro_state_pair.
  hoare_auto_G.
  simpl; intros _ ? [?[]]; subst; simpl; intros; split.
  * intros; left; apply H; auto.
  * right; reflexivity.
Qed.

Definition offspring_persist
  (root0: V) (g0: OriginalGraphType V E): StT * TRT -> Prop :=
  fun '(s, tr) => forall x y,
  tr |= have (s↑ (fun s => offspring (state_to_rootedtree g0 root0 s) x y)) ->
  offspring (state_to_rootedtree g0 root0 s) x y.

Lemma dfs_tree_track_in_offspring_persist (u: V):
  Hoare (offspring_persist root g)
        (track (In u))
        (fun _ => offspring_persist root g).
Proof.
  intro_state_pair.
  hoare_cons_post Hoare_track_s.
  intros; subst; intros x y Hxy.
  apply app_have_atom in Hxy; destruct Hxy; auto.
  rewrite singleton_have_atom in H0.
  simpl in H0; inversion H0; subst; auto.
Qed.

Lemma dfs_tree_track_out_offspring_persist (u: V):
  Hoare (offspring_persist root g)
        (track (Out u))
        (fun _ => offspring_persist root g).
Proof.
  intro_state_pair.
  hoare_cons_post Hoare_track_s.
  intros; subst; intros x y Hxy.
  apply app_have_atom in Hxy; destruct Hxy; auto.
  rewrite singleton_have_atom in H0.
  simpl in H0; inversion H0; subst; auto.
Qed.

Lemma dfs_tree_set_tree_offspring_persist (u v: V) (e: E):
  Hoare (fun '(s, tr) => offspring_persist root g (s, tr) /\ ~ v ∈ s.(visited))
        ((↑ (set_tree u v e))%ghost)
        (fun _ => offspring_persist root g).
Proof.
  unfold set_tree.
  intro_state_pair.
  hoare_auto_G; destruct H.
  simpl; intros _ ? [s1 []]; subst.
  intros x y Hxy.
  apply tree_keep_offspring; auto.
Qed.

Definition before_visited : StT * TRT -> Prop :=
  fun '(_, tr) =>
  forall x y, tr |= before_eq (t↑(In x)) (t↑(In y)) ->
  tr |= have (tsAtom (In x) (fun s => ~ y ∈ s.(visited) /\ x ∈ s.(visited))).

Lemma before_visited_stateless:
  forall s1 s2 tr,
    before_visited (s1, tr) -> before_visited (s2, tr).
Proof. auto. Qed.

Lemma dfs_tree_track_in_before_visited (u: V):
  Hoare (fun '(s, tr) => u ∈ s.(visited) /\ ~ (tr |= have (t↑(In u))) /\
        before_visited (s, tr) /\ visited_in_except_u u (s, tr) /\
        visited_persist_within u (s, tr))
        (track (In u))
        (fun _ '(s, tr) => before_visited (s, tr) /\
          visited_in (s, tr) /\ visited_persist (s, tr)).
Proof.
  eapply Hoare_conseq_post.
  2:
  {
    apply Hoare_conj.
    apply Hoare_conj.
    * hoare_cons_pre dfs_tree_track_in_visited_in.
      intros (s, tr); intros [_ [_ [_ [H _]]]].
      intros u0 Hu0; apply H; auto.
    * hoare_cons_pre dfs_tree_track_in_visited_persist.
      intros (s, tr); intros [_ [_ [_ [_ H]]]]; auto.
    * instantiate (1:= fun _ '(s, tr) => before_visited (s, tr)).
      intro_state_pair.
      hoare_cons_post Hoare_track_s.
      intros; subst; intros.
      my_destruct H.
      destruct (classic (u = x)); subst.
      {
        destruct (classic (l |= have (t↑ (In y)))).
        * exfalso.
          eapply latter_occur_not_before_eq; eauto.
        * destruct (classic (y = x)).
          ** subst; exfalso.
             eapply not_before_eq_refl; eauto.
          ** apply app_last_have_atom.
             repeat split; auto.
      }
      {
        apply app_have_atom; left; auto.
        eapply before_eq_elim in H0; eauto.
        unfold not; intros Hin.
        rewrite singleton_have_atom in Hin.
        inversion Hin; subst; auto.
      }
  }
  simpl; intros; auto.
  destruct s; split; apply H.
Qed.

Lemma dfs_tree_track_out_before_visited (u: V):
  Hoare (fun '(s, tr) => before_visited (s, tr) /\ visited_in (s, tr) /\ visited_persist (s, tr))
        (track (Out u))
        (fun _ '(s, tr) => before_visited (s, tr) /\ visited_in (s, tr) /\ visited_persist (s, tr)).
Proof.
  eapply Hoare_conseq_post.
  2:
  {
    apply Hoare_conj.
    apply Hoare_conj.
    * hoare_cons_pre dfs_tree_track_out_visited_in.
      intros (s, tr); intros [_ []]; auto.
    * hoare_cons_pre dfs_tree_track_out_visited_persist.
      intros (s, tr); intros [_ []]; auto.
    * instantiate (1:= fun _ '(s, tr) => before_visited (s, tr)).
      intro_state_pair.
      hoare_cons_post Hoare_track_s.
      intros; subst; intros.
      my_destruct H.
      apply app_have_atom; left.
      apply H.
      eapply before_eq_elim; eauto.
      unfold not; intros Hout.
      rewrite singleton_have_atom in Hout.
      inversion Hout.
  }
  simpl; intros; auto.
  destruct s; split; apply H.
Qed.

Lemma dfs_tree_set_tree_before_visited (u v: V) (e: E):
  Hoare (fun '(s, tr) => ~ v ∈ s.(visited) /\ before_visited (s, tr) /\
        visited_in (s, tr) /\ visited_persist (s, tr))
        ((↑ (set_tree u v e))%ghost)
        (fun _ '(s, tr) => v ∈ s.(visited) /\ ~ (tr |= have (t↑(In v))) /\
          before_visited (s, tr) /\ visited_in_except_u v (s, tr) /\
          visited_persist_within v (s, tr)).
Proof.
  eapply Hoare_conseq_post.
  2: {
    do 2 apply Hoare_conj.
    apply Hoare_conj.
    * hoare_cons_pre dfs_tree_set_tree_visited_in.
      intros (s, tr); intros [_ [_ [H _]]]; auto.
    * hoare_cons_pre dfs_tree_set_tree_visited_persist.
      intros (s, tr); intros [_ [_ [_ H]]]; auto.
    * instantiate (1:= fun _ '(s, tr) => before_visited (s, tr)).
      unfold set_tree, set_tree'.
      intro_state_pair.
      my_destruct H.
      hoare_auto_G.
      simpl; intros _ ? [? [? []]]; subst; auto.
    * instantiate (1:= fun _ '(s, tr) => ~ (tr |= have (t↑(In v)))).
      unfold set_tree, set_tree'.
      intro_state_pair.
      my_destruct H.
      hoare_auto_G.
      simpl; intros _ ? [? [? []]]; subst; auto.
    * instantiate (1:= fun _ '(s, tr) => v ∈ s.(visited)).
      unfold set_tree, set_tree'.
      intro_state_pair.
      my_destruct H.
      hoare_auto_G.
      simpl; intros _ ? [? []]; subst.
      right; reflexivity.
  }
  simpl; intros; auto.
  destruct s; repeat split; auto; apply H.
Qed.

(** Basic preservation lemmas for the stripped program. *)

Lemma dfs_tree_keep_visited_inv (u v: V):
  Hoare (fun s => v ∈ s.(visited))
        (dfs_tree u)
        (fun _ s => v ∈ s.(visited)).
Proof.
  unfold dfs_tree.
  hoare_fix_nolv_auto V; intros.
  unfold dfs_tree_f, dfs_tree_loop_body, forset.
  hoare_fix_nolv_auto (E -> Prop).
  intros W0 IH0 eset.
  unfold forset_f, dfs_tree_forset_body.
  hoare_auto_s.
  intro_state.
  hoare_auto_s.
  - unfold dfs_tree_for_branch1.
    hoare_bind'' IH0.
    hoare_bind'' H.
    hoare_cons_pre dfs_tree_set_tree_keep_visited.
    intros; subst; auto.
  - hoare_cons_pre IH0.
    intros; subst; auto.
Qed.

Lemma dfs_tree_set_tree_basic (u v: V) (e: E):
  Hoare (fun s => u ∈ s.(visited))
        (set_tree u v e)
        (fun _ s => step_aux (T s) e u v).
Proof.
  unfold set_tree; unfold_op.
  intro_state; hoare_auto_s; subst.
  apply step_easy; auto.
Qed.

Lemma dfs_tree_set_tree_unvisited (u v w: V) (e: E):
  Hoare (fun s => ~ w ∈ s.(visited) /\ w <> v)
        (set_tree u v e)
        (fun _ s => ~ w ∈ s.(visited)).
Proof.
  unfold set_tree; unfold_op.
  intro_state; hoare_auto_s; subst; simpl.
  unfold not; intros; destruct H.
  destruct H0; auto.
Qed.

Lemma dfs_tree_set_tree_visit_is_offspring (u v: V) (e: E):
  Hoare (fun s => u ∈ s.(visited))
        (set_tree u v e)
        (fun _ s => v ∈ s.(visited) /\ offspring (T s) u v).
Proof.
  hoare_cons_post dfs_tree_set_tree_basic.
  intros; split.
  * destruct H; auto.
  * apply step_rt; eexists; eauto.
Qed.

Lemma dfs_tree_keep_offspring_inv (u x y: V):
  Hoare (fun s => offspring (T s) x y)
        (dfs_tree u)
        (fun _ s => offspring (T s) x y).
Proof.
  unfold dfs_tree.
  hoare_fix_nolv_auto V.
  intros W IH a; simpl.
  unfold dfs_tree_f, dfs_tree_loop_body, forset.
  hoare_fix_nolv_auto (E -> Prop).
  intros W0 IH0 eset.
  unfold forset_f, dfs_tree_forset_body.
  intro_state.
  hoare_auto_s.
  - unfold dfs_tree_for_branch1.
    hoare_bind'' IH0.
    hoare_bind'' IH.
    hoare_cons_pre dfs_tree_set_tree_keep_offspring.
    intros; subst; auto.
  - hoare_cons_pre IH0.
    intros; subst; auto.
  - subst; tauto.
Qed.

Lemma dfs_tree_keep_offspring_inv_prod (u: V) (p: V * V):
  Hoare (fun s => offspring (T s) (fst p) (snd p))
        (dfs_tree u)
        (fun _ s => offspring (T s) (fst p) (snd p)).
Proof. destruct p; simpl. apply dfs_tree_keep_offspring_inv. Qed.

Lemma dfs_tree_loop_body_keep_visit
  (W: V -> program StT unit):
  (forall u v,
    Hoare (fun s => v ∈ s.(visited))
          (W u)
          (fun _ s => v ∈ s.(visited)))
  ->
  forall u eset0 v,
  Hoare (fun s => v ∈ s.(visited))
        (Lfix (forset_f (dfs_tree_forset_body u W)) eset0)
        (fun _ s => v ∈ s.(visited)).
Proof.
  intros IH1 u eset0 v.
  hoare_fix_nolv_auto (E -> Prop).
  simpl; intros W0 IH eset.
  unfold forset_f, dfs_tree_forset_body.
  intro_state.
  hoare_auto_s.
  - hoare_bind'' IH.
    unfold dfs_tree_for_branch1.
    eapply Hoare_bind; [|intros; apply IH1].
    unfold set_tree, set_tree'.
    hoare_auto_s.
    subst; simpl; left; apply H.
  - hoare_cons_pre IH.
    intros; subst; auto.
  - subst; auto.
Qed.

Lemma dfs_tree_loop_body_keep_offspring
  (W: V -> program StT unit):
  (forall x y u,
    Hoare (fun s => offspring (T s) x y)
          (W u)
          (fun _ s => offspring (T s) x y))
  ->
  forall x y u eset0,
  Hoare (fun s => offspring (T s) x y)
        (Lfix (forset_f (dfs_tree_forset_body u W)) eset0)
        (fun _ s => offspring (T s) x y).
Proof.
  intros IH1 x y u eset0.
  hoare_fix_nolv_auto (E -> Prop).
  simpl; intros W0 IH eset.
  unfold forset_f, dfs_tree_forset_body.
  intro_state.
  hoare_auto_s.
  - hoare_bind'' IH.
    unfold dfs_tree_for_branch1.
    eapply Hoare_bind; [|intros; apply IH1].
    unfold set_tree.
    hoare_auto_s.
    subst; apply tree_keep_offspring; auto.
  - hoare_cons_pre IH.
    intros; subst; auto.
  - subst; auto.
Qed.

Lemma dfs_tree_loop_body_keep_offspring_prod
  (W: V -> program StT unit):
  (forall x y u,
    Hoare (fun s => offspring (T s) x y)
          (W u)
          (fun _ s => offspring (T s) x y))
  ->
  forall u eset0 p,
  Hoare (fun s => offspring (T s) (fst p) (snd p))
        (Lfix (forset_f (dfs_tree_forset_body u W)) eset0)
        (fun _ s => offspring (T s) (fst p) (snd p)).
Proof.
  intros; destruct p; simpl.
  apply dfs_tree_loop_body_keep_offspring; auto.
Qed.

Definition dfs_tree_eset_in_visited (u: V) (eset: E -> Prop) (s: StT): Prop :=
  forall v, (exists e, step_aux g e u v /\ e ∈ eset) -> v ∈ s.(visited).

#[export] Instance dfs_tree_eset_in_visited_proper (u: V):
  Proper (Sets.equiv ==> eq ==> iff)
  (fun (eset : E -> Prop) (s : StT) => dfs_tree_eset_in_visited u eset s).
Proof.
  intros es1 es2 Heq1 s1 s2 Heq2; split;
  intros H x [e []]; subst;
  apply H; exists e; split; auto;
  [rewrite Heq1|rewrite <- Heq1]; auto.
Qed.

Lemma dfs_tree_keep_eset_in_visited_inv (u v: V) (done: E -> Prop):
  Hoare (dfs_tree_eset_in_visited v done)
        (dfs_tree u)
        (fun _ => dfs_tree_eset_in_visited v done).
Proof.
  unfold dfs_tree.
  hoare_fix_nolv_auto V; intros.
  unfold dfs_tree_f, dfs_tree_loop_body, forset.
  hoare_fix_nolv_auto (E -> Prop).
  intros W0 IH eset.
  unfold forset_f, dfs_tree_forset_body.
  hoare_auto_s.
  intro_state.
  hoare_auto_s.
  - unfold dfs_tree_for_branch1, set_tree, set_tree'.
    hoare_auto_s.
    intro_state.
    eapply Hoare_bind.
    {
      hoare_cons_pre H.
      intros; subst; unfold dfs_tree_eset_in_visited.
      intros x [e []]; simpl; left; apply H0; eexists; eauto.
    }
    simpl; intros _.
    intro_state.
    hoare_cons_pre IH.
    intros; subst; auto.
  - hoare_cons_pre IH.
    intros; subst; auto.
Qed.

Lemma dfs_tree_keep_eset_in_visited_inv' (u: V) (p: V * (E -> Prop)):
  Hoare (dfs_tree_eset_in_visited (fst p) (snd p))
        (dfs_tree u)
        (fun _ => dfs_tree_eset_in_visited (fst p) (snd p)).
Proof. destruct p; simpl. apply dfs_tree_keep_eset_in_visited_inv. Qed.

Definition dfs_tree_neighbor_visit (u: V) (s: StT): Prop :=
  forall v, step g u v -> v ∈ s.(visited).

Lemma dfs_tree_visit_neighbor (u: V):
  Hoare ATrue
        (dfs_tree u)
        (fun _ s => dfs_tree_neighbor_visit u s).
Proof.
  unfold dfs_tree.
  hoare_fix_nolv_fs_auto V.
  {
    apply Forall_cons; [|apply Forall_cons; [|apply Forall_nil]].
    * hoare_fix_nolv_ls_auto @dfs_tree_keep_visited_inv V @dfs_tree.
    * hoare_fix_nolv_ls_auto @dfs_tree_keep_eset_in_visited_inv' (V * (E -> Prop))%type @dfs_tree.
  }
  clear u; intros W IH0 IH u _.
  unfold_Forall IH0.
  unfold dfs_tree_f, dfs_tree_loop_body.
  eapply Hoare_conseq.
  3:
  {
    unfold forset.
    eapply Hoare_forset with
      (P := fun eset s => dfs_tree_eset_in_visited u eset s).
    apply dfs_tree_eset_in_visited_proper.
    intros; intro_state.
    unfold dfs_tree_forset_body; hoare_auto_s.
    - unfold dfs_tree_for_branch1.
      eapply Hoare_bind with
        (Q:=fun _ s => dfs_tree_eset_in_visited u done s /\ a0 ∈ s.(visited)).
      {
        unfold set_tree, set_tree'.
        hoare_auto_s; split.
        * unfold dfs_tree_eset_in_visited in *; subst; simpl.
          intros; left; apply H2; auto.
        * subst; simpl.
          right; reflexivity.
	      }
	      intros _.
	      eapply Hoare_conseq_post.
	      2:{
	        apply Hoare_conj.
	        * hoare_cons_pre (IHa0 a0 (u, done)).
	        * hoare_cons_pre (IHa a0 a0).
	      }
	      simpl; intros _ s [Hdone Ha0] x [e []].
	      destruct H6.
	      * apply Hdone; eexists; eauto.
	      * sets_unfold in H6; subst.
	        eapply step_aux_eunique_l in H3; eauto.
	        subst; auto.
    - destruct H5; subst.
      intros x [e [Hstep He]].
      destruct He as [He_done | He_new].
      * apply H2; eexists; eauto.
      * sets_unfold in He_new; subst.
        eapply step_aux_eunique_l in H3; eauto.
        subst; tauto.
  }
  {
    intros; subst.
    intros ? [e []].
    exfalso; auto.
  }
  {
    intros b s Hu v Hs.
    apply Hu.
    destruct Hs.
    exists x; split; auto.
    exists v; auto.
  }
  Unshelve. all: auto.
Qed.

Lemma dfs_tree_visit_is_offspring (u v: V):
  Hoare (fun s => u ∈ s.(visited) /\ ~ v ∈ s.(visited))
        (dfs_tree u)
        (fun _ s =>
          (u ∈ s.(visited) /\ ~ v ∈ s.(visited)) \/
          (v ∈ s.(visited) /\ offspring (T s) u v)).
Proof.
  unfold dfs_tree.
  hoare_fix_nolv_fs_auto V.
  {
    forall_n 2.
    * hoare_fix_nolv_ls_auto @dfs_tree_keep_visited_inv V @dfs_tree.
    * hoare_fix_nolv_ls_auto @dfs_tree_keep_offspring_inv_prod (V * V)%type @dfs_tree.
  }
  intros W IH0 IH1 v0 _; simpl.
  unfold_Forall IH0.
  clear u; rename v0 into u.
  unfold dfs_tree_f, dfs_tree_loop_body, forset.
  hoare_fix_nolv_fs_auto (E -> Prop).
  {
    forall_n 2.
    * hoare_fix_nolv_ls_auto @dfs_tree_loop_body_keep_visit V @dfs_tree; eauto.
    * hoare_fix_nolv_ls_auto @dfs_tree_loop_body_keep_offspring_prod
        (V * V)%type @dfs_tree; eauto.
      intros x y u0.
      specialize (IHa0 u0 (x, y)).
      simpl in IHa0; exact IHa0.
  }
  intros W0 IH' IH eset _.
  unfold_Forall IH'.
  intro_state.
  unfold forset_f, dfs_tree_forset_body.
  hoare_auto_s.
  - unfold dfs_tree_for_branch1.
    destruct (classic (v = a0)).
    * subst a0.
      rewrite bind_assoc.
      eapply Hoare_bind.
      { hoare_cons_pre dfs_tree_set_tree_visit_is_offspring; intros; subst; tauto. }
      simpl; intros _.
      eapply Hoare_bind.
      {
        apply Hoare_conj.
        * hoare_cons_pre (IHa v v).
        * hoare_cons_pre (IHa0 v (u, v)).
      }
      simpl; intros _.
      apply Hoare_disj_r.
      apply Hoare_conj.
      { hoare_cons_pre IHa1. }
      { hoare_cons_pre (IHa2 _ (u, v)). }
    * rewrite bind_assoc.
      eapply Hoare_bind.
      {
        apply Hoare_conj.
        * hoare_cons_pre dfs_tree_set_tree_basic; intros; subst; tauto.
        * hoare_cons_pre (dfs_tree_set_tree_unvisited _ _ v); intros; subst; tauto.
      }
      simpl; intros _.
      eapply Hoare_bind.
      {
        apply Hoare_conj; [apply Hoare_conj|].
        * hoare_cons_pre (IH1 a0 tt); intros s [Hstep Hunvis].
          split; [destruct Hstep|]; auto.
        * hoare_cons_pre (IHa a0 u); intros s [Hstep _].
          destruct Hstep; auto.
        * hoare_cons_pre (IHa0 a0 (u, a0)); intros s [Hstep _].
          apply step_rt; eexists; eauto.
      }
      simpl; intros _.
      eapply Hoare_conseq_pre.
      2:{
        apply Hoare_disj.
        {
          hoare_cons_pre (IH _ tt).
          intros s Hpre; exact Hpre.
        }
        {
          apply Hoare_disj_r.
          eapply Hoare_conseq_pre with
            (P2 := fun s => v ∈ s.(visited) /\ offspring (T s) u v).
          2:{
            apply Hoare_conj2.
            - apply (IHa1 _ v).
            - apply (IHa2 _ (u, v)).
          }
          intros s Hpre; exact Hpre.
        }
      }
      {
        intros s Hpre.
        destruct Hpre as [[[[Ha0 Hvnot] | [Hv Ha0v]] Hu] Hua].
        - left; split; auto.
        - 
          right; split; auto.
          etransitivity; eauto.
      }
  - hoare_cons_pre IH.
    intros; subst; auto.
  - subst. left; apply H.
Qed.

Theorem dfs_tree_DFS_rel X:
  safeExec (fun s => s == ∅) (plain_DFS root) X ->
  Hoare (fun s => s = initSt root)
        (dfs_tree root)
        (fun _ s => safeExec (fun dfs_s => dfs_s == s.(visited)) (ret tt) X).
Proof.
  intros HE; unfold dfs_tree.
  hoare_cons (Hoare_fix_logicv _
    (fun u '(X, vset) ls => vset == ls.(visited) /\ u ∈ ls.(visited) /\
      safeExec (fun hs => hs ∪ [u] == ls.(visited)) (plain_DFS u) X)
    (fun _ '(X, vset) _ ls => vset ⊆ ls.(visited) /\
      safeExec (fun hs => hs == ls.(visited)) (ret tt) X)
    root (X, [root])
  ).
  {
    intros; rewrite H; simpl; split; [sets_unfold; tauto |].
    split; [sets_unfold; tauto|].
    eapply safeExec_conseq; eauto.
    simpl; intros ? tmp; rewrite tmp; sets_unfold; tauto.
  }
  clear X HE.
  intros W IH u (X, vset).
  intro_state.
  destruct H as [Hvset [Hu H]].
  unfold dfs_tree_f, dfs_tree_loop_body.
  apply safeExec_DFS_to_loop in H.
  hoare_cons (Hoare_forset
    (fun Eset s => safeExec (fun hs => hs == s.(visited)) (DFS_loop u) X /\
      (forall e v, e ∈ Eset -> step_aux g e u v -> v ∈ s.(visited)) /\
      vset ⊆ s.(visited))).
  {
    intros; subst; simpl.
    repeat (split; try tauto).
    intros ? ?; sets_unfold; tauto.
    rewrite Hvset; reflexivity.
  }
  {
    clear IH.
    intros _ s [Hs [He Hvsub]].
    rewrite (DFS_loop_unfold u) in Hs.
    safe_choice_r Hs.
    tauto.
    intros; intros [v [Hv1 Hv2]].
    destruct Hv1 as [e Hv1].
    specialize (He e v).
    rewrite H0 in Hv2.
    apply Hv2; apply He; auto.
    sets_unfold; exists v; auto.
  }
  {
    unfold Proper, respectful.
    intros; rewrite H1.
    split; intros; split; try tauto;
    split; try tauto; destruct H2 as [_ [H2 _]];
    intros ? ? Hxy; apply H2.
    - rewrite H0; auto.
    - rewrite <- H0; auto.
  }
  intros done e Hd He1 He2.
  intro_state. destruct H as [Hse [Hev Hvsub]].
  unfold dfs_tree_forset_body; hoare_auto_s.
  - unfold dfs_tree_for_branch1, set_tree, set_tree'.
    hoare_auto_s.
    destruct H0 as [Hsafe [Hdone Hsub]].
    rewrite (DFS_loop_unfold u) in Hsafe.
    safe_choice_l Hsafe.
    2:{
      intros st Hst.
      exists a.
      rewrite Hst.
      split; auto.
      exists e; auto.
    }
    prog_nf in Hsafe.
    apply (safeExec_get_bind a) in Hsafe; auto.
    apply safeExec_bind in Hsafe.
    destruct Hsafe as [X' [Hsafe1 Hsafe2]].
    eapply Hoare_conseq_post.
    2:{
      eapply Hoare_conseq_pre.
      2:{ apply (IH a (X', visited s1 ∪ [a])). }
      simpl; intros s Hs.
      assert (visited s = visited s1 ∪ [a]) as Hvis.
      { subst s; simpl; easy. }
      rewrite Hvis; clear Hvis.
      split; [easy |split].
      right; easy.
      eapply safeExec_conseq; eauto.
      simpl; intros ? tmp; rewrite tmp; easy.
    }
    simpl; clear Hsafe1 IH.
    intros _ s2 [Hs2 Hsafe_ret].
    apply Hsafe2 in Hsafe_ret; clear dependent X'.
    assert (Hres1: forall (e0 : E) (v : V),
      e0 ∈ done ∪ [e] -> original_step_aux g e0 u v -> v ∈ visited s2).
    {
      intros; rewrite <- Hs2.
      eapply dfs_tree_rel_loop_inv; eauto.
    }
    assert (Hres2: vset ⊆ visited s2).
    {
      rewrite Hsub; rewrite <- Hs2.
      sets_unfold; tauto.
    }
    split; [tauto | split; auto].
    intros st Hst.
    rewrite Hst.
    split; auto.
    exists e; auto.
  - subst s.
    apply NNPP in H1.
    destruct H0 as [Hsafe [Hdone Hsub]].
    split; [auto |].
    split; [| auto].
    intros.
    rewrite <- (in_union_eq (visited s1) a) by tauto.
    eapply dfs_tree_rel_loop_inv; eauto.
Qed.

Theorem dfs_tree_visited_reachable:
  Hoare (fun s => s = initSt root)
        (dfs_tree root)
        (fun _ s => forall v, v ∈ s.(visited) <-> reachable g root v).
Proof.
  hoare_cons (dfs_tree_DFS_rel).
  2:{
    apply safeExec_result_state.
    exists ∅; easy.
  }
  intros _ s Hsf v.
  pose proof (plain_DFS_visited_reachable_iff root v).
  apply Hoare_result_state in H.
  rewrite H in Hsf.
  apply safeExec_ret_tt in Hsf.
  destruct Hsf as [? [H0 H1]].
  rewrite H0 in H1; auto.
Qed.

Theorem dfs_tree_visited_reachable':
  Hoare (fun '(s, tr) => s = initSt root /\ tr = nil)
        (dfs_tree_postvisit' root)
        (fun _ '(s, tr) => forall v, v ∈ s.(visited) <-> reachable g root v).
Proof.
  eapply Hoare_toG.
  2: { apply dfs_tree_visited_reachable. }
  apply Gequiv_dfs_tree_postvisit.
  intros ? ? []; subst; auto.
Qed.

Lemma dfs_tree_neighbor_is_offspring (u v: V) (Huv: step g u v):
  Hoare (fun s : StT => u ∈ s.(visited) /\ ~ v ∈ s.(visited))
        (dfs_tree u)
        (fun (_ : unit) (s : StT) => offspring (T s) u v).
Proof.
  eapply Hoare_conseq_post.
  2:{
    apply Hoare_conj.
    * hoare_cons_pre dfs_tree_visit_neighbor.
      intros; exact I.
    * apply dfs_tree_visit_is_offspring.
  }
  simpl; intros.
  destruct H as [H []].
  * destruct H0; exfalso; auto.
  * destruct H0; auto.
Qed.

Lemma dfs_tree_neighbor''_is_offspring (u v: V):
  Hoare (fun s : StT => u ∈ s.(visited) /\ ~ v ∈ s.(visited) /\ step g u v)
        (dfs_tree u)
        (fun (_ : unit) (s : StT) => offspring (T s) u v).
Proof.
  intro_state. hoare_cons_pre dfs_tree_neighbor_is_offspring.
  my_destruct H.
  intros; subst; split; auto.
Qed.

Local Open Scope trace_scope.

Lemma dfs_tree_neighbor_is_offspring' (x y: V):
  Hoare (fun '(s, tr) => tr = nil)
        (dfs_tree_postvisit' root)
        (fun _ '(s, tr) => trace_in_implies
        (fun u s => (~ y ∈ s.(visited) /\ u ∈ s.(visited)) /\ step g u y)
        (fun u s => offspring (T s) u y)
        x tr).
Proof.
  eapply Hoare_trace_in_implies.
  simpl. intros.
  hoare_cons_pre dfs_tree_neighbor''_is_offspring.
Qed.

Lemma dfs_tree_neighbor_is_offspring'_prod (p: V * V):
  Hoare (fun '(s, tr) => tr = nil)
        (dfs_tree_postvisit' root)
        (fun _ '(s, tr) => trace_in_implies
        (fun u s => (~ (snd p) ∈ s.(visited) /\ u ∈ s.(visited)) /\ step g u (snd p))
        (fun u s => offspring (T s) u (snd p))
        (fst p) tr).
Proof. intros; destruct p; simpl; apply dfs_tree_neighbor_is_offspring'. Qed.

Lemma dfs_tree_neighbor_is_offspring''_prod:
  Hoare (fun '(s, tr) => tr = nil)
        (dfs_tree_postvisit' root)
        (fun _ '(s, tr) =>
        forall p, trace_in_implies
        (fun u s => (~ (snd p) ∈ s.(visited) /\ u ∈ s.(visited)) /\ step g u (snd p))
        (fun u s => offspring (T s) u (snd p))
        (fst p) tr).
Proof.
  pose proof dfs_tree_neighbor_is_offspring'_prod.
  apply hoare_bind_forall in H.
  hoare_cons_post H; intros; destruct s; subst; auto.
Qed.

Theorem dfs_tree_offspring_persist_inv (u: V):
  Hoare (offspring_persist root g)
        (dfs_tree_postvisit' u)
        (fun _ => offspring_persist root g).
Proof.
  unfold dfs_tree_postvisit'. unfold trace_call.
  hoare_fix_nolv_auto V; intros W IH a.
  rewrite trace_call_f_unit. unfold dfs_tree_f'.
  hoare_bind (dfs_tree_track_in_offspring_persist a); simpl.
  hoare_bind'' (dfs_tree_track_out_offspring_persist a).
  unfold dfs_tree_loop_body', forset.
  hoare_fix_nolv_auto (E -> Prop).
  intros W0 IH0 eset; simpl.
  unfold forset_f.
  intro_state_pair.
  hoare_auto_G; hoare_auto_s; [|subst; auto].
  hoare_auto_G; destruct H1; subst.
  - hoare_auto_s.
    hoare_bind'' IH0.
    unfold dfs_tree_for_branch1'.
    hoare_bind'' IH.
    hoare_cons_pre dfs_tree_set_tree_offspring_persist.
    intros; subst; auto.
  - hoare_auto_s.
    hoare_cons_pre IH0.
    intros ? ->; auto.
Qed.

Theorem dfs_tree_offspring_persist':
  Hoare (fun '(s, tr) => s = initSt root /\ tr = nil)
        (dfs_tree_postvisit' root)
        (fun _ => offspring_persist root g).
Proof.
  hoare_cons_pre dfs_tree_offspring_persist_inv.
  intros (s, tr); intros []; subst; simpl.
  intros; exfalso; eapply not_nil_have; eauto.
Qed.

Theorem dfs_tree_before_visited_inv (u: V):
  Hoare (fun '(s, tr) => u ∈ s.(visited) /\ (~ (tr |= have (t↑(In u)))) /\
        before_visited (s, tr) /\ visited_in_except_u u (s, tr) /\
        visited_persist_within u (s, tr))
        (dfs_tree_postvisit' u)
        (fun _ '(s, tr) => before_visited (s, tr) /\
          visited_in (s, tr) /\ visited_persist (s, tr)).
Proof.
  unfold dfs_tree_postvisit'. unfold trace_call.
  hoare_fix_nolv_auto V; intros W IH a.
  rewrite trace_call_f_unit. unfold dfs_tree_f'.
  hoare_bind dfs_tree_track_in_before_visited.
  hoare_bind'' dfs_tree_track_out_before_visited.
  unfold dfs_tree_loop_body', forset.
  hoare_fix_nolv_auto (E -> Prop).
  intros W0 IH0 eset.
  unfold forset_f.
  intro_state_pair.
  hoare_auto_G; hoare_auto_s; [|subst; auto].
  hoare_auto_G; destruct H1; subst.
  - hoare_auto_s. hoare_bind'' IH0.
    my_destruct H.
    unfold dfs_tree_for_branch1'.
    eapply Hoare_bind; [|intros; apply IH].
    hoare_cons_pre dfs_tree_set_tree_before_visited.
    intros; subst; repeat split; auto.
  - hoare_auto_s.
    hoare_cons_pre IH0.
    intros ? ->; auto.
Qed.

Theorem dfs_tree_before_visited:
  Hoare (fun '(s, tr) => s = initSt root /\ tr = nil)
        (dfs_tree_postvisit' root)
        (fun _ '(s, tr) => before_visited (s, tr) /\
          visited_in (s, tr) /\ visited_persist (s, tr)).
Proof.
  hoare_cons_pre dfs_tree_before_visited_inv.
  intros; destruct s; destruct H; subst; repeat split.
  * unfold initSt; simpl; right; reflexivity.
  * unfold not; intros; exfalso; eapply not_nil_have; eauto.
  * intros; exfalso.
    eapply not_nil_before_eq; eauto.
  * intros.
    unfold initSt in H0; simpl in H0.
    destruct H0 as [Hempty | Hroot]; [contradiction|congruence].
  * intros; exfalso; eapply not_nil_have; eauto.
  * unfold initSt; simpl; right; reflexivity.
Qed.

Theorem dfs_tree_postvisit_no_cross_edge':
  Hoare (fun '(s, tr) => s = initSt root /\ tr = nil)
        (dfs_tree_postvisit' root)
        (fun _ '(s, tr) => no_cross_edge g (T s)).
Proof.
  eapply Hoare_conseq_post.
  2:{
    do 2 apply Hoare_conj.
    apply dfs_tree_before_visited.
    apply dfs_tree_visited_reachable'; auto.
    hoare_cons_pre dfs_tree_neighbor_is_offspring''_prod; intros (s, tr); tauto.
    apply dfs_tree_offspring_persist'; auto.
  }
  simpl; intros _ (s, tr); intros.
  my_destruct H.
  intros x y Hx Hy Hstep; simpl in Hx, Hy.
  apply H1 in Hx, Hy.
  apply H2 in Hx, Hy.
  eapply before_eq_exclude_middle in Hx as [|[]]; eauto.
  * eapply step_sym' in Hstep.
    apply H in H5.
    eapply have_global_prop_ts in H5; [|apply Hstep].
    specialize (H0 (y, x)); unfold trace_in_implies in H0; simpl in H0.
    apply H0 in H5.
    apply have_tsatom_satom in H5.
    apply H4 in H5.
    right; auto.
  * apply H in H5.
    eapply have_global_prop_ts in H5; [|apply Hstep].
    specialize (H0 (x, y)); unfold trace_in_implies in H0; simpl in H0.
    apply H0 in H5.
    apply have_tsatom_satom in H5.
    apply H4 in H5.
    left; auto.
  * apply trace_in_inversion in H5; subst.
    left; reflexivity.
Qed.

Theorem dfs_tree_no_cross_edge:
  Hoare (fun s => s = initSt root)
        (dfs_tree root)
        (fun _ s => no_cross_edge g (T s)).
Proof.
  eapply Hoare_fromG.
  apply Gequiv_dfs_tree_postvisit.
  apply dfs_tree_postvisit_no_cross_edge'.
  intros; exists nil; auto.
Qed.

Lemma visit_root_unvisited_init:
  visit_vertex' root initSt_unvisited = initSt root.
Proof. reflexivity. Qed.

(** 正文第 5 节：直接在先 In、后 visit 的 trace 上完成自然证明。
    旧 postvisit 版本保留为内部对照；以下最终证明不调用其无横边定理。 *)

Lemma dfs_tree_spec_keep_trace_inv: keep_trace_inv dfs_tree_spec_f'.
Proof.
  unfold keep_trace_inv, dfs_tree_spec_f', keepG; intros.
  hoare_bind Hoare_liftG_keepG; simpl.
  unfold dfs_tree_spec_loop_body'.
  hoare_cons (Hoare_forset (fun _ '(_, tr) => P tr)); try easy.
  intros. hoare_bind Hoare_liftG_keepG; simpl.
  unfold if_else; hoare_auto; [|tauto].
  unfold dfs_tree_spec_for_branch1'.
  eapply Hoare_conseq_pre.
  2: hoare_bind (Hoare_liftG_keepG P).
  intros (s, tr); tauto.
  apply H.
Qed.

#[local] Instance TraceCallDFSTreeSpec: TraceCall dfs_tree_spec_f' := {|
  trace_inv_f := dfs_tree_spec_keep_trace_inv;
  origin_prog := dfs_tree_spec;
  call_Gequiv := Gequiv_dfs_tree_spec;
|}.

(* Local-DFS-Subtree 不含邻接前提；邻接事实在之后单独使用。 *)
Lemma dfs_tree_spec_local_subtree (u v: V):
  Hoare (fun s => ~ visited s v) (dfs_tree_spec u)
    (fun _ s => visited s v -> offspring (T s) u v).
Proof.
  unfold Hoare; intros s a s' Hnot Hrun.
  apply (dfs_tree_spec_fusion u) in Hrun.
  destruct Hrun as [b [sm [Hm Hr]]].
  change (sm = visit_vertex' u s) in Hm; subst sm.
  destruct (classic (u = v)) as [->|Hne]; [intros; reflexivity|].
  pose proof (dfs_tree_visit_is_offspring u v) as Hlocal.
  unfold Hoare in Hlocal.
  specialize (Hlocal (visit_vertex' u s) a s').
  assert (Hp: u ∈ visited (visit_vertex' u s) /\ ~ v ∈ visited (visit_vertex' u s)).
  { simpl; split; [right; reflexivity|]. intros [Hv|Hv]; [contradiction|congruence]. }
  specialize (Hlocal Hp Hr). destruct Hlocal as [[_ Hnv]|[_ Hsub]]; tauto.
Qed.

Lemma dfs_tree_spec_neighbors (u: V):
  Hoare ATrue (dfs_tree_spec u) (fun _ => dfs_tree_neighbor_visit u).
Proof.
  unfold Hoare; intros s a s' _ Hrun.
  apply (dfs_tree_spec_fusion u) in Hrun.
  destruct Hrun as [b [sm [_ Hr]]].
  exact (dfs_tree_visit_neighbor u sm a s' I Hr).
Qed.

Lemma dfs_tree_spec_global_subtree (u x y: V):
  Hoare (fun '(_, tr) => tr = nil) (dfs_tree_spec' u)
    (fun _ '(_, tr) => trace_in_implies
      (fun _ s => ~ visited s y)
      (fun x s => visited s y -> offspring (T s) x y) x tr).
Proof.
  eapply Hoare_trace_in_implies. intros; apply dfs_tree_spec_local_subtree.
Qed.

(* 两个局部结论联合传输到同一返回快照，不合并两个无关的存在见证。 *)
Lemma dfs_tree_spec_global_neighbor_subtree (u x y: V):
  Hoare (fun '(_, tr) => tr = nil) (dfs_tree_spec' u)
    (fun _ '(_, tr) => trace_in_implies
      (fun x s => ~ visited s y /\ step g x y)
      (fun x s => offspring (T s) x y) x tr).
Proof.
  eapply Hoare_trace_in_implies. intros a.
  intro_state. destruct H as [Hnot Hedge].
  eapply Hoare_conseq_post.
  2: { apply Hoare_conj.
       hoare_cons_pre (dfs_tree_spec_local_subtree a y); intros; subst; auto.
       hoare_cons_pre (dfs_tree_spec_neighbors a); intros; exact I. }
  intros _ s [Hsub Hneighbors].
  apply Hsub. apply Hneighbors. exact Hedge.
Qed.

Definition paper_before: StT * TRT -> Prop :=
  fun '(_, tr) => forall x y,
    tr |= before_eq (t↑(In x)) (t↑(In y)) ->
    tr |= have (tsAtom (In x) (fun s => ~ visited s y)).

Definition paper_unique: StT * TRT -> Prop :=
  fun '(_, tr) => forall v, tr |= have (t↑(In v)) -> tr |= have_once (t↑(In v)).

Lemma paper_unique_in s tr u:
  paper_unique (s, tr) -> ~ (tr |= have (t↑(In u))) ->
  paper_unique (s, tr ++ (In u, s)::nil).
Proof.
  intros Hu Hfresh v Hin.
  destruct (classic (v = u)) as [->|Hne].
  - apply have_once_app_r; [apply singleton_have_once; reflexivity|exact Hfresh].
  - assert (Habs: ~ ((In u, s)::nil |= have (t↑(In v)))).
    { intro H; rewrite singleton_have_atom in H; inversion H; congruence. }
    apply have_once_app_l; [apply Hu|exact Habs].
    apply app_have_atom in Hin; tauto.
Qed.

Lemma paper_unique_out s tr u:
  paper_unique (s, tr) -> paper_unique (s, tr ++ (Out u, s)::nil).
Proof.
  intros Hu v Hin.
  assert (Habs: ~ ((Out u, s)::nil |= have (t↑(In v)))).
  { intro H; rewrite singleton_have_atom in H; inversion H. }
  apply have_once_app_l; [apply Hu|exact Habs].
  apply app_have_atom in Hin; tauto.
Qed.

Definition paper_history (st: StT * TRT): Prop :=
  paper_before st /\ visited_in st /\ visited_persist st /\
  offspring_persist root g st /\ paper_unique st.

Lemma paper_visit_offspring s u x y:
  offspring (T s) x y -> offspring (T (visit_vertex' u s)) x y.
Proof.
  unfold offspring, reachable; intro Hp.
  induction_1n Hp; [reflexivity|].
  transitivity_1n x0; auto.
  destruct H as [e [Hx Hy Hfa He]].
  exists e; split; simpl in *; auto; left; assumption.
Qed.

Lemma paper_parent_offspring s u v e x y:
  ~ visited s v -> offspring (T s) x y ->
  offspring (T (set_parent' u v e s)) x y.
Proof.
  intros Hnv Hp. unfold offspring, reachable in *.
  induction_1n Hp; [reflexivity|].
  transitivity_1n x0; auto.
  destruct H as [e0 [Hx Hy Hfa He]].
  exists e0; split; simpl in *; auto; equiv_dec_simpl v x0.
Qed.

Lemma paper_entry_state s tr u:
  ~ visited s u -> paper_history (s, tr) ->
  paper_history (visit_vertex' u s, tr ++ (In u, s)::nil).
Proof.
  intros Hnu [Hb [Hi [Hv [Htree Hunique]]]].
  assert (Hfresh: ~ (tr |= have (t↑(In u)))) by (intro H; apply Hnu; apply Hv; auto).
  split.
  - intros x y Horder.
    destruct (classic (u = x)) as [->|Hne].
    + destruct (classic (tr |= have (t↑(In y)))) as [Hy|Hy].
      * exfalso; eapply latter_occur_not_before_eq; eauto.
      * apply app_last_have_atom. split; [reflexivity|].
        intro Hvisited; apply Hy; apply Hi; auto.
    + apply app_have_atom; left; apply Hb.
      eapply before_eq_elim; eauto.
      intro Hin; rewrite singleton_have_atom in Hin; inversion Hin; congruence.
  - split.
    + intros v Hvisited. simpl in Hvisited. destruct Hvisited as [Hvisited|Heq].
      * apply app_have_atom; left; apply Hi; auto.
      * sets_unfold in Heq; subst v; apply app_last_have_atom; reflexivity.
    + split.
      * intros v Hin. apply app_have_atom in Hin as [Hin|Hin].
        -- left; apply Hv; auto.
        -- rewrite singleton_have_atom in Hin. inversion Hin; subst; right; reflexivity.
      * split.
        -- intros x y Hxy. apply paper_visit_offspring.
           apply app_have_atom in Hxy as [Hxy|Hxy]; [apply Htree; auto|].
           rewrite singleton_have_atom in Hxy; exact Hxy.
        -- apply (paper_unique_in s tr u); auto.
Qed.

Lemma paper_entry (u: V):
  Hoare (fun '(s, tr) => ~ visited s u /\ paper_history (s, tr))
    (track (In u);; (↑(visit_vertex u))%ghost) (fun _ => paper_history).
Proof.
  unfold Hoare; intros [s tr] a [s' tr'] [Hnu Hhist] Hrun.
  destruct Hrun as [b [[sm tm] [Ht [Hvisit Htr]]]].
  change (s = sm /\ tm = tr ++ (In u, s)::nil) in Ht.
  change (s' = visit_vertex' u sm) in Hvisit.
  destruct Ht; subst. apply paper_entry_state; auto.
Qed.

Lemma paper_parent (u v: V) (e: E):
  Hoare (fun '(s, tr) => ~ visited s v /\ paper_history (s, tr))
    ((↑(set_parent u v e))%ghost)
    (fun _ '(s, tr) => ~ visited s v /\ paper_history (s, tr)).
Proof.
  unfold Hoare; intros [s tr] a [s' tr'] [Hnv [Hb [Hi [Hv [Htree Hunique]]]]] [Hp Htr].
  change (s' = set_parent' u v e s) in Hp. subst.
  split; [exact Hnv|]. split; [exact Hb|]. split; [exact Hi|].
  split; [exact Hv|]. split; [|exact Hunique].
  intros x y Hxy; apply paper_parent_offspring; auto.
Qed.

Lemma paper_exit (u: V):
  Hoare paper_history (track (Out u)) (fun _ => paper_history).
Proof.
  apply Hoare_track_inv. intros s tr [Hb [Hi [Hv [Htree Hunique]]]].
  split.
  - intros x y Horder. apply app_have_atom; left; apply Hb.
    eapply before_eq_elim; eauto.
    intro Hout; rewrite singleton_have_atom in Hout; inversion Hout.
  - split.
    + intros v Hvisited; apply app_have_atom; left; apply Hi; auto.
    + split.
      * intros v Hin; apply app_have_atom in Hin as [Hin|Hin]; [apply Hv; auto|].
        rewrite singleton_have_atom in Hin; inversion Hin.
      * split.
        -- intros x y Hxy; apply app_have_atom in Hxy as [Hxy|Hxy]; [apply Htree; auto|].
           rewrite singleton_have_atom in Hxy; exact Hxy.
        -- apply paper_unique_out; exact Hunique.
Qed.

Lemma dfs_tree_spec_history_inv (u: V):
  Hoare (fun '(s, tr) => ~ visited s u /\ paper_history (s, tr))
    (dfs_tree_spec' u) (fun _ => paper_history).
Proof.
  unfold dfs_tree_spec', trace_call.
  hoare_fix_nolv_auto V; intros W IH a.
  rewrite trace_call_f_unit. unfold dfs_tree_spec_f'.
  rewrite <- bind_assoc.
  hoare_bind'' (paper_exit a).
  rewrite <- bind_assoc.
  hoare_bind (paper_entry a); simpl.
  unfold dfs_tree_spec_loop_body', forset.
  hoare_fix_nolv_auto (E -> Prop); intros W0 IH0 eset.
  unfold forset_f.
  intro_state_pair.
  hoare_auto_G; hoare_auto_s; [|subst; auto].
  hoare_auto_G; destruct H1; subst.
  - hoare_auto_s. hoare_bind'' IH0.
    unfold dfs_tree_spec_for_branch1'.
    hoare_bind'' IH.
    hoare_cons_pre paper_parent. intros; subst; auto.
  - hoare_auto_s. hoare_cons_pre IH0. intros ? ->; auto.
Qed.

Lemma dfs_tree_spec_history:
  Hoare (fun '(s, tr) => s = initSt_unvisited /\ tr = nil)
    (dfs_tree_spec' root) (fun _ => paper_history).
Proof.
  hoare_cons_pre dfs_tree_spec_history_inv.
  intros [s tr] [-> ->]; split; [simpl; tauto|].
  unfold paper_history; split.
  - intros x y Horder; exfalso; eapply not_nil_before_eq; eauto.
  - split.
    + intros v Hempty; contradiction.
    + split.
      * intros v Hhave; exfalso; eapply not_nil_have; eauto.
      * split.
        -- intros x y Hhave; exfalso; eapply not_nil_have; eauto.
        -- intros v Hhave; exfalso; eapply not_nil_have; eauto.
Qed.

Lemma dfs_tree_spec_reachable:
  Hoare (fun s => s = initSt_unvisited) (dfs_tree_spec root)
    (fun _ s => forall v, visited s v <-> reachable g root v).
Proof.
  unfold Hoare; intros s a s' -> Hrun.
  apply (dfs_tree_spec_fusion root) in Hrun.
  destruct Hrun as [b [sm [Hm Hr]]].
  change (sm = visit_vertex' root initSt_unvisited) in Hm.
  rewrite visit_root_unvisited_init in Hm; subst sm.
  exact (dfs_tree_visited_reachable _ _ _ eq_refl Hr).
Qed.

Theorem dfs_tree_paper_no_cross_edge:
  Hoare (fun '(s, tr) => s = initSt_unvisited /\ tr = nil)
    (dfs_tree_spec' root) (fun _ '(s, tr) => no_cross_edge g (T s)).
Proof.
  eapply Hoare_conseq_post.
  2: {
    apply Hoare_conj.
    apply dfs_tree_spec_history.
    apply Hoare_conj.
    - eapply Hoare_toG; [apply Gequiv_dfs_tree_spec|apply dfs_tree_spec_reachable|].
      intros s tr H; tauto.
    - instantiate (1 := fun _ '(_, tr) => forall x y,
        trace_in_implies (fun x s => ~ visited s y /\ step g x y)
          (fun x s => offspring (T s) x y) x tr).
      unfold Hoare; intros [s tr] a [s' tr'] Hinit Hrun x y.
      exact (dfs_tree_spec_global_neighbor_subtree root x y (s, tr) a (s', tr') (proj2 Hinit) Hrun).
  }
  intros _ [s tr] [[Hb [Hi [Hv [Hpersist Hunique]]]] [Hr Hlocal]].
  intros x y Hx Hy Hedge.
  apply Hr in Hx, Hy. apply Hi in Hx, Hy.
  eapply before_eq_exclude_middle in Hx as [Horder|[Horder|Heq]]; eauto.
  - right. apply Hpersist. apply have_tsatom_satom with (a := Out y).
    apply (Hlocal y x). eapply have_global_prop_ts.
    + apply step_sym'; exact Hedge.
    + apply Hb; exact Horder.
  - left. apply Hpersist. apply have_tsatom_satom with (a := Out x).
    apply (Hlocal x y). eapply have_global_prop_ts; [exact Hedge|apply Hb; exact Horder].
  - apply trace_in_inversion in Heq; subst. left; reflexivity.
Qed.

Theorem dfs_tree_spec_no_cross_edge:
  Hoare (fun s => s = initSt_unvisited)
        (dfs_tree_spec root)
        (fun _ s => no_cross_edge g (T s)).
Proof.
  eapply Hoare_fromG.
  - apply Gequiv_dfs_tree_spec.
  - apply dfs_tree_paper_no_cross_edge.
  - intros s Hs; exists nil; auto.
Qed.

Theorem dfs_tree_no_cross_edge':
  Hoare (fun '(s, tr) => s = initSt_unvisited /\ tr = nil)
        (dfs_tree' root)
        (fun _ '(s, _) => no_cross_edge g (T s)).
Proof.
  exact dfs_tree_paper_no_cross_edge.
Qed.

End DFS_TREE.
