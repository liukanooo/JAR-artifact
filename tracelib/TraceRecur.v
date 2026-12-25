Require Import TraceBasic TraceLogic.
Require Import SetsClass.SetsClass.
Require Import Coq.Lists.List.
From MonadLib.StateRelMonad Require Import StateRelBasic StateRelHoare.
Require Import Coq.Logic.Classical_Prop.
Import MonadNotation.
Local Open Scope list.
Local Open Scope monad.

(** Entry and exit tags for recursive calls. *)
Inductive Tag {X: Type}: Type :=
| In: X -> Tag
| Out: X -> Tag.

Section TraceRecur.
(** A: argument, Σ: state, B: return value *)
Context {A Σ B: Type}.

Notation programT := (programT Σ (@Tag A)) (only parsing).
Notation TR := (TR (@Tag A) Σ) (only parsing).

(** f: the lifted function body *)
Context (f: (A -> programT B) -> A -> programT B).

(** The lifted body preserves every trace invariant preserved by its calls. *)
Definition keep_trace_inv :=
  forall (W: A -> programT B) (P: TR -> Prop),
    (forall a, keepG P (W a)) -> forall a, keepG P (f W a).

Definition trace_call_f (W: A -> programT B) (a: A) :=
  track (In a);;
  r <- f W a;;
  track (Out a);;
  ret r.

Definition trace_call :=
  Lfix trace_call_f.

(** Lift body equivalence to the whole procedure, including its result. *)
Lemma Gequiv_trace_call (F: (A -> program Σ B) -> A -> program Σ B)
    (Hbody: forall W W' a, (forall b, Gequiv (W b) (W' b)) ->
                           Gequiv (F W a) (f W' a)) (a: A):
  Gequiv (Lfix F a) (trace_call a).
Proof.
  unfold trace_call. apply Gequiv_fix.
  intros W W' x HW. unfold trace_call_f, track.
  apply Gequiv_Gupdate_l; [|apply track_live].
  rewrite <- (bind_ret_right (F W x)).
  apply Gequiv_bind; [apply Hbody; exact HW|].
  intros r. apply Gequiv_Gupdate_l; [apply Gequiv_ret|apply track_live].
Qed.

Ltac unfold_call :=
  unfold trace_call, trace_call_f.

Class TraceCall := 
{
  trace_inv_f: keep_trace_inv;
  (** Original program *)
  origin_prog: A -> program Σ B;
  call_Gequiv: forall a, Gequiv (origin_prog a) (trace_call a);
}.

Context `{TraceCall}.

Local Open Scope trace.

Lemma trace_call_local_out (a: A):
  Hoare ATrue
        (trace_call a)
        (fun _ '(s, tr) => tr |= (tsAtom (Out a) (fun s' => s' = s))).
Proof.
  unfold_call.
  apply Hoare_fix with
    (P := fun _ => ATrue)
    (Q := fun a _ '(s, tr) => tr |= (tsAtom (Out a) (fun s' => s' = s))).
  intros.
  apply Hoare_skip; intros _.
  apply Hoare_skip; intros r.
  hoare_bind' Hoare_track.
  apply Hoare_ret'.
  intros (s, tr) [tr0 [Ht _]].
  subst; apply app_last_atom.
  unfold tsAtom; easy.
Qed.

Context
  (P Q: A -> Σ -> Prop)
  (** Prop of the original program *)
  (Hp: forall a, Hoare (P a) (origin_prog a) (fun _ => Q a)).

Lemma trace_call_Hp (a: A):
  Hoare (fun '(s, _) => P a s)
        (trace_call a)
        (fun _ '(s, _) => Q a s).
Proof.
  eapply Hoare_toG.
  apply call_Gequiv.
  apply Hp.
  simpl; tauto.
Qed.

Lemma trace_call_local_prop (a: A):
  Hoare (fun '(s, _) => P a s)
        (trace_call a)
        (fun _ '(s, tr) => tr |= have (ts↑ (Out a) (Q a))).
Proof.
  eapply Hoare_conseq_post.
  2:{
    eapply Hoare_conj.
    hoare_cons_pre trace_call_Hp.
    hoare_cons_pre trace_call_local_out.
    unfold ATrue; tauto.
  }
  simpl.
  intros _ (s, tr).
  intros [HQ Ht].
  apply last_have_atom.
  revert Ht; apply last_atom_implies.
  intros (t, s0).
  unfold tsAtom, sAtom.
  intros [? ?]; subst; auto.
Qed.

Definition trace_in_implies (a: A) (tr: TR): Prop :=
  tr |= have (tsAtom (In a) (P a)) -> (tr |= have (ts↑ (Out a) (Q a))).

Lemma trace_in_implies_track_neq (a b: A) (s: Σ) (tr: TR):
  b <> a ->
  trace_in_implies a tr ->
  trace_in_implies a (tr ++ (In b, s)::nil).
Proof.
  intros.
  intros con; rewrite app_have_atom in con; destruct con. 
  - rewrite app_have_atom; left; apply H1; auto.
  - rewrite singleton_have_atom in H2; destruct H2; inversion H2; congruence.
Qed.

Lemma trace_in_implies_track_notP (a: A) (s: Σ) (tr: TR):
  ~ P a s ->
  trace_in_implies a tr ->
  trace_in_implies a (tr ++ (In a, s)::nil).
Proof.
  intros; intros con. 
  rewrite app_have_atom in con; destruct con. 
  - rewrite app_have_atom; left; apply H1; auto.
  - rewrite singleton_have_atom in H2; destruct H2; inversion H2; congruence.
Qed.

Lemma trace_in_implies_track_out (a b: A) (s: Σ) (tr: TR):
  trace_in_implies a tr ->
  trace_in_implies a (tr ++ (Out b, s)::nil).
Proof.
  intros; intros con. 
  rewrite app_have_atom in con; destruct con. 
  - rewrite app_have_atom; left; apply H; auto.
  - rewrite singleton_have_atom in H1; destruct H1; inversion H1; congruence.
Qed.

(** 完整调用保持已有的历史蕴含；不是任意追加事件都保持它。 *)
Theorem Hoare_trace_in_implies_preserve (u v: A):
  keepG (trace_in_implies v) (trace_call u).
Proof.
  unfold keepG.
  unfold_call.
  (* The auxiliary logical variables have type unit. The call returns B. *)
  hoare_fix_lv_auto_conj' A unit tt.
  intros; eapply trace_call_local_prop.
  instantiate (1 := unit).
  clear u; simpl; intros W _ IH1 IH2 u _.
  assert (HW: (forall a, keepG (trace_in_implies v) (W a))).
  {
    intros; apply IH1. exact tt.
  }
  apply trace_inv_f in HW.
  destruct (classic (u = v)).
  subst.
  apply Hoare_conseq_pre with 
  (P2 := fun x => 
    (trace_in_implies v (snd x) /\ P v (fst x)) \/ 
    (trace_in_implies v (snd x) /\ ~ P v (fst x))).
  {
    intros (s, tr) H.
    destruct (classic (P v s)).
    left; tauto.
    right; tauto.   
  }
  apply Hoare_disj.
  { 
    hoare_cons IH2.
    intros (s, tr); simpl; tauto.
    intros _ (s, tr); unfold trace_in_implies; auto.
  }
  {
    hoare_bind Hoare_track.
    apply Hoare_conseq_pre with 
      (P2:= fun '(_ ,tr) => trace_in_implies v tr).
    {
      intros (s, tr) [tr' (Htr & Him & Hnp)].
      subst; simpl in Hnp.
      apply trace_in_implies_track_notP; auto.
    }
    hoare_bind HW; simpl.
    eapply Hoare_bind; [apply Hoare_track_inv | intros; apply Hoare_ret'; auto].
    apply trace_in_implies_track_out.
  }
  hoare_bind Hoare_track_inv.
  apply trace_in_implies_track_neq; auto.
  simpl; clear a.
  hoare_bind HW.
  eapply Hoare_bind; [apply Hoare_track_inv | intros; apply Hoare_ret'; auto].
  apply trace_in_implies_track_out.
Qed.

(** 论文中的空历史规则是保持定理的推论。 *)
Theorem Hoare_trace_in_implies (u v: A):
  Hoare (fun '(_, tr) => tr = nil)
        (trace_call u)
        (fun _ '(_, tr) => trace_in_implies v tr).
Proof.
  eapply Hoare_conseq_pre.
  2: apply Hoare_trace_in_implies_preserve.
  intros [s tr] Hnil; subst tr.
  intros Hbefore; exfalso; eapply not_nil_have; eauto.
Qed.

Lemma trace_in_inversion (a b: A) (tr: TR):
  tr |= have_both (t↑(In a)) (t↑(In b)) -> a = b.
Proof.
  intros.
  destruct H as [n [?[]]].
  unfold lift in H1, H2.
  destruct (nth_error tr (n - 1)).
  * destruct p. unfold tAtom in H1, H2; subst.
    inversion H2; auto.
  * exfalso; auto.
Qed.

Lemma trace_in_out_inversion (a b: A) (tr: TR):
  ~ (tr |= have_both (t↑(In a)) (t↑(Out b))).
Proof.
  unfold not; intros.
  destruct H as [n [?[]]].
  unfold lift in H1, H2.
  destruct (nth_error tr (n - 1)).
  * destruct p. unfold tAtom in H1, H2; subst.
    inversion H2.
  * exfalso; auto.
Qed.

End TraceRecur.

(** A unit-valued frame can end directly with the exit event. *)
Lemma trace_call_f_unit {A Σ: Type}
    (f: (A -> programT Σ (@Tag A) unit) -> A -> programT Σ (@Tag A) unit)
    (W: A -> programT Σ (@Tag A) unit) (a: A):
  Sets.equiv (trace_call_f f W a) (track (In a);; f W a;; track (Out a)).
Proof.
  unfold trace_call_f.
  apply bind_equiv; [reflexivity|]. intros _.
  apply bind_equiv; [reflexivity|]. intros [].
  symmetry. apply ret_tt_r.
Qed.

Local Open Scope trace.

(** 论文规则只需被查询参数 v 的局部规格，而非所有参数的规格。 *)
Theorem Hoare_trace_in_implies_at {A Σ B: Type}
  (f: (A -> programT Σ (@Tag A) B) -> A -> programT Σ (@Tag A) B)
  `{TraceCall A Σ B f} (u v: A) (P Q: Σ -> Prop):
  Hoare P (origin_prog f v) (fun _ => Q) ->
  Hoare (fun '(_, tr) => tr = nil) (trace_call f u)
    (fun _ '(_, tr) =>
      tr |= have (tsAtom (In v) P) -> tr |= have (tsAtom (Out v) Q)).
Proof.
  intros Hlocal.
  assert (Hfamily: forall a,
    Hoare (fun s => a = v /\ P s) (origin_prog f a)
          (fun _ s => a = v /\ Q s)).
  { intros a s r s' [Heq HP] Hrun; subst a.
    split; [reflexivity | eapply Hlocal; eauto]. }
  eapply Hoare_conseq_post.
  2: { eapply Hoare_trace_in_implies with
         (P := fun a s => a = v /\ P s)
         (Q := fun a s => a = v /\ Q s); exact Hfamily. }
  intros r [s tr] Himp Hbefore.
  unfold trace_in_implies in Himp.
  assert (Hbefore': tr |= have (tsAtom (In v) (fun s => v = v /\ P s))).
  { revert Hbefore; apply have_atom_conseq.
    intros [t x] [Ht HP]; split; [exact Ht | auto]. }
  specialize (Himp Hbefore').
  revert Himp; apply have_atom_conseq.
  intros [t x] [Ht [_ HQ]]; split; assumption.
Qed.

Ltac unfold_call :=
  unfold trace_call, trace_call_f.
