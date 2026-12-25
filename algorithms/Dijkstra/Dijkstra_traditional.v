(** * Dijkstra：传统当前状态不变量证明，供 JAR 投稿审核

    最终入口为本文件末尾的 [Dijkstra_traditional_correct]。这里把归档的原传统版本 的完整证明移到共用的源状态定义上，保留证明正文，
    再证明局部程序分组与共用源程序等价；没有调用旧版的最终正确性定理。

    算法反复选取未访问顶点中暂定距离最小的 [u]，把它加入 [visited]，
    然后松弛其所有出边。[dist] 的值属于 [option Z]，[None] 表示无穷大；
    [Z_op_le]、[Z_op_plus]、[Z_op_min] 都按这个约定比较或计算。
    结论与时序版相同：若抽象程序按“没有可达的未访问顶点”这一条件退出，
    则终态中所有可达顶点的距离正确。本文件不证明程序必然终止。

    阅读时沿 T1—T6 看“每轮开始时知道什么、处理本轮后恢复什么”：
      T1 三个当前状态不变量：已访问点的最短性、受限路径最优值、集合间距离次序。
      T2 单独执行源点这一轮，建立 T1。
      T3 用 [relax_step_invariant] 描述本轮已处理出边的精确效果。
      T4 最小选择条件与图论引理把 T3 的结果转换回 T1。
      T5 外层循环维护 T1；退出条件保证所有可达点已访问，从而得出结论。
      T6 将本地程序的分组改回共用源程序，给出共同规格。

    T 编号不是时序版 N 编号的一一对应。时序版 [Dijkstra_natural.v]
    围绕任意路径的前缀归纳，先取历史事件，再讨论两个事件的先后顺序；
    这里把跨多轮积累的路径信息压入“中间顶点都属于当前 visited”的最优值，
    在每一轮恢复它，不进行历史事件的顺序分类。图论工作仍然存在，尤其在
    [dijkstra_greedy_choice_correct] 中；区别是这些事实在证明中如何组织。
    这里只比较这两份具体证明，不声称所有传统 Hoare 证明都必须如此组织。

    本文件没有事件日志、历史断言、插桩或 ghost 擦除步骤。
    导入 [Dijkstra_program] 是为了共用源状态、命令与规格；不使用它的时序
    不变量或正确性定理。[TraceLib.MapLib] 只提供函数映射更新的记号。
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
From GraphLib Require Import graph_basic reachable_basic path path_basic epath Zweight.
From GraphLib Require Import floyd dijkstra.
From MaxMinLib Require Import MaxMin Interface.
From TraceLib Require Import MapLib.
From FP Require Import SetsFixedpoints.
From Algorithms.DijkstraSupport Require Import Dijkstra_program.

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

(** 两版使用同一组源状态字段与基本命令。此处的 [process_vertex] 把
    [visit u] 与随后的出边循环放在一起，以沿用传统证明的分组。
    末尾 [Dijkstra_review_source_equiv] 会证明该分组与共用源程序等价，
    因而最终定理直接针对 [Dijkstra_program.Dijkstra]，而非另一个算法。 *)
Local Notation St := (@Dijkstra_program.St V).
Local Notation initSt := (Dijkstra_program.initSt src).
Local Notation visit := (@Dijkstra_program.visit V).
Local Notation relax_edge := (Dijkstra_program.relax_edge g).
Local Notation unvisited := (@Dijkstra_program.unvisited V).
Local Notation select_min_vertex := (@Dijkstra_program.select_min_vertex V).
Local Notation unvisited_no_reachable := (Dijkstra_program.unvisited_no_reachable g src).
Local Notation distance_correct := (Dijkstra_program.distance_correct g src).

Definition process_vertex (u: V): program St unit :=
  visit u;;
  forset (fun e => exists v, step_aux g e u v) (relax_edge u).

Definition body: program St (CntOrBrk unit unit) :=
  choice
    (assume (fun s => ~ unvisited_no_reachable s);;
      u <- select_min_vertex;;
      process_vertex u;;
      ret (by_continue tt))
    (assume (fun s => unvisited_no_reachable s);;
      ret (by_break tt)).

Definition Dijkstra: program St unit :=
  repeat_break (fun _ => body) tt.

(** ** T1：把执行到当前状态所积累的信息写成三个不变量

    令 S = [visited s]，d(v) = [dist s v]。三个命题分别表示：

    1. [visited_dist_final]：对每个 v ∈ S，d(v) 已是 src 到 v 的全局
       最短距离；并且限制路径中间顶点属于 S 后，最优值仍为 d(v)。
       第二项提供下一轮使用的受限路径摘要，不能只读成第一项的重复。
    2. [unvisited_dist_optimal]：对每个 v ∉ S，d(v) 是所有“中间顶点
       属于 S”的 src 到 v 路径中的最优值。只限制中间顶点，端点 v
       无须属于 S；它还不是 v 的全局最短性。空候选／无穷权值的情形
       由 [min_value_weight_epath_in_vset] 的默认值 [None] 统一处理。
    3. [visited_le_unvisited]：任意已访问点 u 和未访问点 v 都满足
       d(u) ≤ d(v)。这是集合两侧的数值次序，不是历史事件先后关系。

    与时序版对照：前缀路径的信息在这里由第 2 项整体概括；第 1 项则在
    每轮都断言已访问点的全局最短性。时序版主路径归纳不预先维护这一
    最短性断言。三个不变量都要在下面实际证明，不能视为额外假设。
*)

Definition visited_dist_final (s: St): Prop :=
  forall v, v ∈ s.(visited) -> 
    min_value_weight_epath g src v (s.(dist) v) /\ 
    min_value_weight_epath_in_vset g src v (s.(visited)) (s.(dist) v).

Definition unvisited_dist_optimal (s: St): Prop :=
  forall v, ~ v ∈ s.(visited) ->
    min_value_weight_epath_in_vset g src v (s.(visited)) (s.(dist) v). 

Definition visited_le_unvisited (s: St): Prop :=
  forall u v, u ∈ s.(visited) -> ~ v ∈ s.(visited) ->
    Z_op_le (s.(dist) u) (s.(dist) v).

Definition reachable_visited (s: St): Prop :=  
  forall v, reachable src v -> v ∈ s.(visited).

(* 初态的 visited 为空，非源点距离全为无穷大，但单边路径没有中间顶点，
   所以“中间顶点属于空集”的路径可能已经存在。第 2 项一般尚不成立；
   因此先处理源点，再开始维护完整的三个外层不变量。 *)


Lemma init_unvisited_reachable: 
  ~ unvisited_no_reachable initSt. 
Proof. 
  unfold not; intros. 
  specialize (H src). 
  unfold unvisited, initSt in H; simpl in H. 
  pose proof H ltac:(try split; auto). 
  apply H0; reflexivity. 
Qed. 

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

(** ** T2：第一轮选中源点，并建立完整的状态摘要

    [first_step_invariant done s] 是源点出边循环的局部不变量：[done]
    表示本轮已经处理的边集。此时 visited 恰为 {src}，d(src)=0；对
    v ≠ src，若 src 到 v 的边已经处理，则 d(v) 等于该边权；若没有
    这样的已处理边，则 d(v) 仍为无穷大。这里使用简单图条件，排除
    同一对端点之间多条边以及自环，因而可以写成这一精确等式。

    这与时序版 N1 中源点／空路径的基例共享 d(src)=0 的数学事实，
    但此处还要处理源点的所有出边，建立之后每轮都维护的三个不变量。
*)

Definition first_step_invariant (done: E -> Prop) (s: St): Prop :=  
  s.(visited) == [src] /\ 
  s.(dist) src = Some 0 /\ 
  (forall v e, v <> src -> e ∈ done -> step_aux g e src v -> s.(dist) v = (weight g e)) /\ 
  (forall v, v <> src -> (forall e, e ∈ done -> ~ step_aux g e src v) -> s.(dist) v = None).

#[export]Instance step_invariant_proper: 
  Proper (Sets.equiv ==> eq ==> iff) (fun done s => first_step_invariant done s). 
Proof. 
  unfold Proper, respectful, first_step_invariant.
  intros done1 done2 Heq s1 s2 ?; subst s2.
  split; intros; auto.
  - destruct H as [Hvisited [Hdist [Hstep Hcut]]].
    split; [|split;[|split]]; auto.
    + intros v e Hneq Hein Hstep'.
      apply Hstep; auto. 
      rewrite Heq; auto.
    + intros v Hneq Hnotin.
      apply Hcut; auto. 
      intros; apply Hnotin.
      rewrite <- Heq; auto. 
  - destruct H as [Hvisited [Hdist [Hstep Hcut]]].
    split; [|split;[|split]]; auto.
    + intros v e Hneq Hein Hstep'.
      apply Hstep; auto. 
      rewrite <- Heq; auto.
    + intros v Hneq Hnotin.
      apply Hcut; auto. 
      intros; apply Hnotin.
      rewrite Heq; auto.
Qed.

Theorem Dijkstra_first_step: 
  Hoare (fun s => s = initSt) 
        body 
        (fun _ s => visited_dist_final s /\ unvisited_dist_optimal s /\ visited_le_unvisited s). 
Proof. 
  unfold body. 
  intro_state; hoare_auto_s. 
  2: { subst; exfalso; eapply init_unvisited_reachable; eauto. } subst.  
  unfold select_min_vertex. 
  hoare_auto_s; rename a into u.  
  unfold process_vertex, visit. 
  hoare_auto_s; intro_state. 
  eapply Hoare_bind with (Q := fun _ s => 
  visited_dist_final s /\ unvisited_dist_optimal s /\ visited_le_unvisited s). 
  2: { intros _; intro_state; hoare_auto_s; subst; auto. }
  (* 源点初值为 0，其他点为无穷大；选取未访问最小值迫使首轮 u=src。 *)
  assert (u = src). {
    destruct H as [_ H].  
    unfold unvisited, initSt in H; simpl in H.
    pose proof H src ltac:(sets_unfold; intros; auto) as Hcon. 
    destruct (eq_dec src src); 
    [|exfalso; apply c; reflexivity]. 
    destruct (eq_dec u src); auto. 
    contradiction. } subst u. 
  hoare_cons (Hoare_forset first_step_invariant _ _ _).  
  {
    (* 源点刚被标记，尚未松弛任何边：以 done=空集建立局部不变量。 *)
    intros; subst; split; [|split; [|split]]; simpl. 
    apply Sets_empty_union. 
    destruct (eq_dec src src); [auto|exfalso; apply c; reflexivity]. 
    intros; contradiction.
    intros; destruct (eq_dec v src); [contradiction|auto]. 
  }
  {
    (* 所有出边都已处理：把逐边效果转换为 T1 的三个数学摘要。
       第一个分支用空路径证明源点最短；第二个分支刻画中间点仅能为
       src 的路径；第三个分支用非负边权得到 0 ≤ 各未访问点距离。 *)
    intros; split; [|split]; 
    destruct H2 as [Heq [Hdist [Hinv Hex]]].
    
    - intros v Hv; rewrite Heq in Hv;
      sets_unfold in Hv; subst. 
      rewrite Hdist; split; 
      [eapply min_value_weight_epath_refl; eauto|
      eapply min_value_weight_epath_in_vset_refl]; eauto. 
    - intros v Hv; rewrite Heq in Hv;
      sets_unfold in Hv; subst. 
      destruct (classic (forall e, ~ step_aux g e src v)). 
      + pose proof Hex v ltac:(symmetry; auto)
        ltac:(intros e [x He]; unfold not; intros; 
           eapply step_aux_unique in He; eauto; 
           destruct He; subst; pose proof H1 e; auto). 
        right; split; auto. 
        intros a Ha; exfalso. 
        (* 没有 src→v 的边时，也不可能有中间顶点全在 {src} 的
           src→v 路径：拆出路径最后一条边即可推出矛盾。 *)
        destruct Ha as [Hpath Hvalid].  
        apply valid_epath_inv_n1 in Hpath as [[]|[p [u [e [Hcons [Hp Hstep]]]]]]; auto. 
        destruct p; [apply valid_epath_nil_inv in Hp; subst; eapply H1; eauto|].
        pose proof Hvalid (e0 :: p) (e :: nil) u
        ltac:(symmetry; apply nil_cons) ltac:(symmetry; apply nil_cons) Hcons Hp as Hu. 
        rewrite Heq in Hu; sets_unfold in Hu; subst. 
        eapply H1; eauto. 

      + apply not_all_ex_not in H1.   
        destruct H1 as [e He]. 
        apply NNPP in He. 
        pose proof Hinv v e ltac:(symmetry; auto) 
        ltac:(exists v; auto) He. 
        left; split; [|destruct (dist s v); simpl; auto]. 
        exists (e::nil); split; [|unfold epath_weight; simpl; rewrite Z_op_plus_O_r; auto].

        (* 存在 src→v 的边时，用该单边路径作候选；任何受限路径
           的最后一条边都是它，之前的路径权重非负，故不会更短。 *)
        split; [apply is_epath_through_vset_single; auto|intros q Hq].
        destruct Hq as [Hpath Hvalid].  
        apply valid_epath_inv_n1 in Hpath as [[]|[p [u [a [Hcons [Hp Hstep]]]]]]; subst; auto. 
        contradiction.
        destruct p; [apply valid_epath_nil_inv in Hp; subst|]. 
        eapply no_multiple_edge in He; eauto; subst; apply le_refl. 
        pose proof Hvalid (e0 :: p) (a :: nil) u
        ltac:(symmetry; apply nil_cons) ltac:(symmetry; apply nil_cons) ltac:(auto) Hp as Hu. 
        rewrite Heq in Hu; sets_unfold in Hu; subst. 
        eapply no_multiple_edge in He; eauto; subst; simpl. 
        rewrite app_comm_cons. 
        rewrite epath_weight_app_assoc. 
        rewrite <- Z_op_plus_O_l at 1. 
        eapply Z_op_plus_mono; [eapply valid_epath_non_neg; eauto|apply Z_op_le_refl]. 
    - intros u v Hu Hv. 
      rewrite Heq in Hu; sets_unfold in Hu; subst u. 
      rewrite Hdist. 
      destruct (classic (v = src)); [subst; rewrite Hdist; simpl; lia|]. 
      destruct (classic (exists e, step_aux g e src v)) as [[e He] | Hno_edge]. 
      + pose proof Hinv v e ltac:(symmetry; auto)
        ltac:(exists v; auto) He as Hs2v; rewrite Hs2v. 
        apply weight_nonneg. 
      + pose proof Hex v ltac:(symmetry; auto)
        ltac:(unfold not; intros; eapply Hno_edge; eauto) as Hs2v. 
        rewrite Hs2v; simpl; auto. 
  }
  {
    (* 加工一条新边 e 后恢复局部摘要：新端点得到边权，已处理端点
       保持原值，其他端点仍为无穷大。这里是具体赋值的 Hoare 推导。 *)
    intros done e Hdone Hstep Hnotin.
    intro_state; destruct H2 as [Heq [Hdist [Hinv Hex]]]. 
    unfold relax_edge. 
    hoare_auto_s. subst.
    split; [|split; [|split]]. 
    * simpl; auto. 
    * simpl; unfold t_set. 
      destruct (equiv_dec a src); auto.
      assert (a = src) by apply e0; subst.
      exfalso; eapply no_self_loop; eauto.
    * intros v e' Hneq He' Hstep'. 
      simpl. 
      destruct (classic (e = e')); [subst|]. 
      + assert (a = v) by (eapply step_aux_unique; eauto); subst. 
        unfold t_set; destruct (equiv_dec v v); [clear e|exfalso; apply c; reflexivity]. 
        rewrite Hdist. 
        rewrite Z_op_plus_O_l. 
        destruct (classic (forall e, e ∈ done -> ~ step_aux g e src v)). 
        - rewrite Hex; auto. 
          apply Z_op_min_le_l. 
        - apply not_all_ex_not in H1 as [e H1].
          apply imply_to_and in H1 as [Hein H1]; apply NNPP in H1.
          assert (e = e') by (eapply no_multiple_edge; eauto); subst.
          erewrite Hinv; eauto. 
          destruct (weight g e'); simpl in *; [contradiction|auto]. 

      + assert (a <> v) by (unfold not; intros; subst; exfalso; 
      apply H1; eapply no_multiple_edge; eauto). 
        unfold t_set; destruct (equiv_dec a v); 
        [exfalso; apply H4; apply e0|apply Hinv; auto]. 
        destruct He'; [auto|contradiction].
    * intros v Hneq Hcut. 
      simpl. unfold t_set. 
      destruct (equiv_dec a v); auto. 
      + rewrite Hdist. 
        rewrite Z_op_plus_O_l. 
        assert (a = v) by apply e0; subst. 
        pose proof Hcut e ltac:(right; reflexivity). 
        contradiction.
      + apply Hex; intros; auto. 
        apply (Hcut e0 ltac:(left; auto)).
  } 
Qed.

(** ** T3：一般一轮的出边循环，只描述当前状态与本轮起点的关系

    在 [relax_step_invariant u s0 done s] 中，[s0] 是固定的逻辑前状态，
    表示本轮进入出边循环时的状态；它不是存入 trace 的快照，也不会
    通过历史查询取得。标记 u 已访问已在这个循环之前完成。

    四个合取项依次说明：visited 不变；d(u) 不变；对于已经处理的
    u→v 边，d(v)=min(d0(v), d0(u)+w(u,v))；没有处理到的其他端点
    保持 d0(v)。[done] 是内层 forset 的已处理边集，不是执行时间。
    简单图条件保证同一端点没有另一条平行边覆盖上述精确等式。

    这里和时序版 N4 都使用松弛的同一个数值事实。区别在于此处把一整轮
    的效果写成从前状态到当前状态的摘要，再交给 T4 恢复外层不变量。
*)

Definition relax_step_invariant (u: V) (s0: St) (done: E -> Prop) (s: St): Prop := 
  s.(visited) == s0.(visited) /\ 
  s.(dist) u = s0.(dist) u /\ 
  (forall v e, v <> u -> e ∈ done -> step_aux g e u v -> 
    s.(dist) v = Z_op_min (s0.(dist) v) (Z_op_plus (s0.(dist) u) (weight g e))) /\ 
  (forall v, v <> u -> (forall e, e ∈ done -> ~ step_aux g e u v) -> 
    s.(dist) v = s0.(dist) v).  

#[export]Instance relax_step_invariant_proper (u: V) (s0: St): 
  Proper (Sets.equiv ==> eq ==> iff) (relax_step_invariant u s0). 
Proof. 
  unfold Proper, respectful, relax_step_invariant.
  intros done1 done2 Heq s1 s2 ?; subst s2.
  split; intros; auto.
  - destruct H as [Hvisited [Hdist [Hstep Hcut]]].
    split; [|split;[|split]]; auto.
    + intros v e Hneq Hein Hstep'.
      apply Hstep; auto. 
      rewrite Heq; auto.
    + intros v Hneq Hnotin.
      apply Hcut; auto. 
      intros; apply Hnotin.
      rewrite <- Heq; auto. 
  - destruct H as [Hvisited [Hdist [Hstep Hcut]]].
    split; [|split;[|split]]; auto.
    + intros v e Hneq Hein Hstep'.
      apply Hstep; auto. 
      rewrite <- Heq; auto.
    + intros v Hneq Hnotin.
      apply Hcut; auto. 
      intros; apply Hnotin.
      rewrite Heq; auto.
Qed.

(** ** T4：由“选中最小值 + 整轮松弛结果”恢复三个外层不变量

    [invariant_implies_final] 的名字中的 final 指本轮结束的状态，
    还不是整个算法的退出状态。这里 [s0] 是选中 u 之前的状态，
    [s1] 只比它多了 visited 中的 u，[s] 是松弛 u 所有出边后的状态。
    前三个前提给出 T1，第四个前提 [Hmin] 是此次真实最小选择的条件，
    最后一个前提是 T3 的完整边集摘要。结论是下一轮所需的 T1。

    这是传统版本放置图论核心的位置：先证明新加入的 u 已全局最短，
    再把受限路径集合从 S 扩为 S∪{u}，最后恢复两侧的距离次序。
    它并非时序版“前缀归纳 + 两个事件顺序”逐句翻译。
*)

(* 下面仅做状态与图的数学推导，具体程序的 Hoare 组合在 T5 中完成。 *)
Theorem invariant_implies_final: 
  forall u s0 s1,
    visited_dist_final s0 -> 
    unvisited_dist_optimal s0 -> 
    visited_le_unvisited s0 -> 
    min_object_of_subset Z_op_le (fun v : V => unvisited s0 v) (dist s0) u ->
    s1 = s0 <| visited ::= (fun vs : V -> Prop => vs ∪ [u]) |> ->
    forall s, 
      relax_step_invariant u s1 (fun e : E => exists v : V, step_aux g e u v) s ->
      visited_dist_final s /\ unvisited_dist_optimal s /\ visited_le_unvisited s.
Proof.  
  intros u s0 s1 Hfinal Hoptimal Hcross Hmin Hs1 s2 [Hvu [Hdu [Hinv Hex]]]. 
  (* T4.1：处理已访问点，证明全局最短性与受限路径最优值都成立。 *)
  assert (visited_dist_final s2) as Hfinal'.
  {
    intros v Hv. 
    assert (min_value_weight_epath g src v (dist s2 v)) as Hpre. {
    (* 先证全局最短性，按 v 原来就在 visited 中，或本轮刚加入分类。 *)
    rewrite Hvu, Hs1 in Hv.
    destruct Hv as [Hv_old | Hv_new].
    + destruct (classic (v = u)); [subst; rewrite Hdu; apply Hfinal; auto |].
      destruct (classic (exists e, step_aux g e u v)) as [[e He] | Hno_edge].
      * (* v 原已访问：经 u 的新候选不能小于已知的全局最短距离。
           [dijkstra_visited_keep] 给出这个界，所以本次 min 不改变 d(v)。 *)
        pose proof Hinv v e H ltac:(exists v; auto) He as Hs2v. 
        pose proof Hfinal v Hv_old as [Hs0v _]. 
        rewrite Hs1 in Hs2v; simpl in Hs2v. 
        assert (Z_op_le (dist s0 v) (Z_op_plus (dist s0 u) (weight g e))) as Hle. {
          pose proof Hoptimal u (ltac:(unfold not; intros; apply Hmin; auto)). 
          eapply dijkstra_visited_keep; eauto. 
        }  
        rewrite Hs2v.
        rewrite (Z_op_le_min_l _ _ Hle); apply Hfinal; auto.  

      * assert (H_no: forall e, e ∈ (fun e0 : E => exists v0 : V, step_aux g e0 u v0) -> ~ step_aux g e u v).
        { intros e_any _ H_step; apply Hno_edge; exists e_any; auto. }
        pose proof (Hex v H H_no) as H_eq.
        rewrite H_eq. 
        rewrite Hs1; simpl; apply Hfinal; auto. 
        
    + sets_unfold in Hv_new; subst. 
      rewrite Hdu; simpl.
      (* v 就是新选中的 u：用“未访问点的受限路径最优值”与“u 在未访问
         点中距离最小”，推出 u 的全局最短性。下面的图论引理内部会把
         任意竞争路径切在首次离开旧 S 的点，并用非负后缀排除更短路径。
         核心图论推理没有消失；这里调用已有引理来完成它，且不查询历史。
         时序版则在其主定理中沿任意路径做归纳、传递前缀上界。 *)
      eapply dijkstra_greedy_choice_correct; eauto. 
      (* 到此新点的全局最短性得到证明，供本轮与后续各轮使用。 *) }
    split; auto.
    (* 再证扩大的已访问集合上的受限最优值：旧点用已有受限路径见证
       与全局最短值的唯一性；新点 u 用 [floyd_warshall_update_end]
       说明允许 u 作为中间点不会改善到 u 自身的距离。 *)
    rewrite Hvu in Hv; rewrite Hs1 in Hv; simpl in Hv. 
    destruct Hv; [|sets_unfold in H; subst v].  
    * pose proof Hfinal v H as []. 
      eapply min_value_weight_epath_unique in Hpre; eauto. 
      rewrite <- Hpre. 
      pose proof @min_value_weight_epath_in_vset_exist _ _ _ pg gv g
      _ _ _ _ _ _ _ weight_nonneg src v (visited s2) as [z Hz]. 
      eapply min_value_weight_epath_in_vset_determin in Hz as Heq; eauto. 
      subst; auto. 
      rewrite Hvu; rewrite Hs1; simpl; left; auto. 
    * assert (~ visited s0 u) by (apply Hmin). 
      pose proof Hoptimal u H. 
      rewrite Hdu. 
      rewrite Hs1; simpl. 
      erewrite floyd_warshall_update_end in H0.
      rewrite Hvu, Hs1; simpl; auto. 
      Unshelve. auto. 
      intros; eapply valid_epath_non_neg; eauto. 
  } 
  (* T4.2：v 仍未访问。把中间顶点集合从 S 扩为 S∪{u} 的最优值，
     正好由本轮 min 更新得到。有 u→v 边与无此边两个分支分别调用
     [dijkstra_relax_edge_correct] 与其带撇版本。这一步恢复受限路径
     摘要，将新增的路径信息积累到当前状态，供下一轮继续使用。 *)
  assert (unvisited_dist_optimal s2) as Hoptimal'.
  { 
    unfold unvisited_dist_optimal. intros v Hv_unvis.       
    pose proof Hoptimal v 
    ltac:(unfold not; intros; apply Hv_unvis; rewrite Hvu, Hs1; left; auto).
    assert (Hneq: v <> u). 
    { unfold not; intro; subst. apply Hv_unvis. rewrite Hvu. right. reflexivity. }
    
    destruct (classic (exists e, step_aux g e u v)) as [[e He] | Hno_edge].
    + assert (He_in: e ∈ (fun e => exists v, step_aux g e u v)) by (exists v; auto).
      pose proof (Hinv v e Hneq He_in He) as H_update.
      rewrite H_update. 
      rewrite Hvu; rewrite Hs1; simpl.
      eapply dijkstra_relax_edge_correct; eauto. 
      destruct Hmin; auto. 
      rewrite Hvu in Hv_unvis; rewrite Hs1 in Hv_unvis; simpl in Hv_unvis. 
      unfold not; intros; apply Hv_unvis; left; auto. 
      
    + assert (H_no: forall e, e ∈ (fun e0 : E => exists v0 : V, step_aux g e0 u v0) -> ~ step_aux g e u v).
      { intros e_any _ H_step; apply Hno_edge; exists e_any; auto. }
      pose proof (Hex v Hneq H_no) as H_eq.
      rewrite H_eq.
      rewrite Hvu; rewrite Hs1; simpl; auto.
      eapply dijkstra_relax_edge_correct'; eauto. 
      destruct Hmin; auto. 
      rewrite Hvu in Hv_unvis; rewrite Hs1 in Hv_unvis; simpl in Hv_unvis. 
      unfold not; intros; apply Hv_unvis; left; auto. 
  } 
  split; [|split]; auto.
  (* T4.3：恢复已访问侧 ≤ 未访问侧。先用 Hmin 和非负边权说明
     本轮结束仍有 d(u) ≤ d(y)；再由旧 Hcross 与旧点最短值不变，
     推出旧已访问点 x 也满足 d(x) ≤ d(u) ≤ d(y)。这里不比较事件时间。 *)
  intros x y Hx Hy. 
  rewrite Hvu in Hx, Hy. 
  rewrite Hs1 in Hx, Hy; simpl in Hx, Hy. 
  destruct Hmin as [Huvalid Huismin]. 
  pose proof Huismin y
  ltac:(unfold unvisited; unfold not; sets_unfold; intros; apply Hy; left; auto). 
  assert (Z_op_le (dist s2 u) (dist s2 y)). 
  {
    rewrite Hdu; rewrite Hs1; simpl. 
    assert (Hneq: y <> u) by (unfold not; intros; subst; apply Hy; right; reflexivity). 
    destruct (classic (exists e, step_aux g e u y)) as [[e He] | Hno_edge]. 
    + pose proof Hinv y e Hneq ltac:(exists y; auto) He as H_update.
      rewrite H_update.
      rewrite Hs1; simpl; auto.
      apply Z_op_le_min_imply; auto. 
      rewrite <- Z_op_plus_O_r at 1. 
      apply Z_op_plus_mono; auto.
    + pose proof Hex y Hneq ltac:(unfold not; intros; eapply Hno_edge; eauto) as H_eq.
      rewrite H_eq.
      rewrite Hs1; simpl; auto. 
  } 
  destruct (classic (x = u)); [subst; auto|]. 
  eapply Z_op_le_trans; eauto. 
  rewrite Hdu; rewrite Hs1; simpl; auto. 
  assert (x ∈ visited s0) as Hxvis 
  by (destruct Hx; [auto|sets_unfold in H2; subst; contradiction]). 
  pose proof Hfinal x Hxvis as [Hxold _]. 
  pose proof Hfinal' x ltac:(rewrite Hvu; rewrite Hs1; simpl; left; auto) as [Hxnew _]. 
  eapply min_value_weight_epath_unique in Hxold; eauto. 
  rewrite Hxold. 
  pose proof Hcross x u Hxvis Huvalid. auto. 
Qed. 

(** ** T5：按程序外层循环迭代维护 T1

    先展开第一轮，由 T2 建立三个不变量；此后的 [repeat_break] 以它们
    的合取作为循环不变量。每轮中，最小选择给出 Hmin，标记访问给出
    s1，出边循环建立 T3，再用 T4 恢复 T1。这里的归纳对象是循环执行，
    不是时序版主定理中的任意路径，也没有检索过去某个松弛事件。
*)

Theorem Dijkstra_visited_dist_final: 
  Hoare (fun s => s = initSt) 
        Dijkstra 
        (fun _ s => visited_dist_final s /\ unvisited_dist_optimal s /\ visited_le_unvisited s). 
Proof. 
  unfold Dijkstra. 
  (* 空 visited 时 T1 一般不成立，所以先把第一轮从循环中展开。 *)
  eapply (proj2 (Hoare_equiv_iff _ _ _ _ (repeat_break_unfold _ tt))).
  eapply Hoare_bind with (Q := fun _ s => visited_dist_final s /\ unvisited_dist_optimal s /\ visited_le_unvisited s). 
  apply Dijkstra_first_step. 
  intros [[]| []].
  unfold body. 
  2: { apply Hoare_ret'; auto. }
  (* 常规 while/repeat 归纳：继续分支保持 P，退出分支推出后条件。
     此处 P 与后条件都是同一个“三不变量的合取”。该规则把继续／退出
     两个投影分开检查，因此下方有两份形似的 body 推导，并非两个算法。 *)
  eapply Hoare_repeat_break' with 
  (P := fun _ s => visited_dist_final s /\ unvisited_dist_optimal s /\ visited_le_unvisited s); intros _ . 
  - hoare_auto_s. 
    * intro_state. 
      hoare_auto_s. 
      unfold select_min_vertex. 
      hoare_auto_s; rename a into u. 
      unfold process_vertex, visit. 
      hoare_auto_s; intro_state. 
      rename H1 into Hmin; rename H2 into Hs1. 
      eapply Hoare_bind with (Q := fun _ s => visited_dist_final s /\ unvisited_dist_optimal s /\ visited_le_unvisited s). 
      2: { intros _; intro_state; hoare_auto_s; subst; auto.  } 
      destruct H as [Hfinal [Hoptimal Hcross]].
      hoare_cons (Hoare_forset (relax_step_invariant u s1) _ _ _).
      {
        (* 出边循环起点：已标记 u，done 为空，距离尚未更新，建立 T3。 *)
        intros; subst; split; [|split; [|split]]; simpl; auto.
        reflexivity.
        intros; contradiction.
      }
      { 
        (* 出边全部处理完后，T3 + 本轮起点的 T1 + Hmin 交给 T4，恢复 T1。 *)
        intros; eapply invariant_implies_final; eauto. 
      }
      {
        (* 实际执行单条松弛，恢复 T3 的四项。新增边更新自己的端点；
           简单图条件保证不会改写已处理的其他边的端点摘要。 *)
        intros done e Huniv Hein Hnotin.
        intro_state. 
        destruct H as [Hvu [Hdu [Hinv Hex]]].
        unfold relax_edge. hoare_auto_s. subst.
        split; [|split; [|split]].
        - simpl; auto.
        - simpl; unfold t_set; destruct (equiv_dec a u).
          + assert (a = u) by apply e0; subst. 
            exfalso; eapply no_self_loop; eauto.
          + auto.
        - intros v e' Hneq He'in Hstep'.
          simpl; unfold t_set.
          destruct (classic (e = e')); subst.
          + assert (a = v) by (eapply step_aux_unique_end; eauto); subst a. 
            destruct (equiv_dec v v); [|exfalso; apply c; reflexivity].
            assert (dist s2 v = dist s0 v) as Hveq. 
            { apply Hex; auto; unfold not; intros; 
              eapply no_multiple_edge in Hstep'; eauto; subst; auto. }
            rewrite Hveq; rewrite Hdu. 
            reflexivity.
          + assert (a <> v). 
            { unfold not; intros; subst. 
              eapply no_multiple_edge in Hstep'; eauto; subst; auto. }
            destruct (equiv_dec a v); [exfalso; auto|].
            apply Hinv; auto. 
            destruct He'in; auto; contradiction.
        - intros v Hneq Hnot.
          simpl; unfold t_set; destruct (equiv_dec a v).
          + assert (a = v) by apply e0; subst a.
            exfalso. apply (Hnot e); auto. right; reflexivity.
          + apply Hex; auto. intros e' He'in Hstep'.
            eapply Hnot; eauto. left; auto.
      }
    * intro_state. 
      hoare_auto_s. 
  - (* 规则的退出投影：同样检查 body；真正 break 分支保持状态。
       这里复用相同的 T3/T4 组织，代码保留历史证明的两分支写法。 *)
    hoare_auto_s. 
    * intro_state. 
      hoare_auto_s. 
      unfold select_min_vertex. 
      hoare_auto_s; rename a into u. 
      unfold process_vertex, visit. 
      hoare_auto_s; intro_state. 
      eapply Hoare_bind with (Q := fun _ s => visited_dist_final s /\ unvisited_dist_optimal s /\ visited_le_unvisited s). 
      2: { intros _; intro_state; hoare_auto_s; subst; auto.  } 
      destruct H as [Hfinal [Hoptimal Hcross]].
      hoare_cons (Hoare_forset (relax_step_invariant u s1) _ _ _).
      {
        (* 同上：以空 done 建立本轮出边循环的 T3。 *)
        intros; subst; split; [|split; [|split]]; simpl; auto.
        reflexivity.
        intros; contradiction.
      }
      { 
        (* 同上：整轮效果交给 T4，得到三个外层不变量。 *)
        intros; eapply invariant_implies_final; eauto. 
      }
      {
        (* 同上：单条松弛保持 T3；这是退出投影中的同一局部义务。 *)
        intros done e Huniv Hein Hnotin.
        intro_state. 
        destruct H as [Hvu [Hdu [Hinv Hex]]].
        unfold relax_edge. hoare_auto_s. subst.
        split; [|split; [|split]].
        - simpl; auto.
        - simpl; unfold t_set; destruct (equiv_dec a u).
          + assert (a = u) by apply e0; subst. 
            exfalso; eapply no_self_loop; eauto.
          + auto.
        - intros v e' Hneq He'in Hstep'.
          simpl; unfold t_set.
          destruct (classic (e = e')); subst.
          + assert (a = v) by (eapply step_aux_unique_end; eauto); subst a. 
            destruct (equiv_dec v v); [|exfalso; apply c; reflexivity].
            assert (dist s2 v = dist s0 v) as Hveq. 
            { apply Hex; auto; unfold not; intros; 
              eapply no_multiple_edge in Hstep'; eauto; subst; auto. }
            rewrite Hveq; rewrite Hdu. 
            reflexivity.
          + assert (a <> v). 
            { unfold not; intros; subst. 
              eapply no_multiple_edge in Hstep'; eauto; subst; auto. }
            destruct (equiv_dec a v); [exfalso; auto|].
            apply Hinv; auto. 
            destruct He'in; auto; contradiction.
        - intros v Hneq Hnot.
          simpl; unfold t_set; destruct (equiv_dec a v).
          + assert (a = v) by apply e0; subst a.
            exfalso. apply (Hnot e); auto. right; reflexivity.
          + apply Hex; auto. intros e' He'in Hstep'.
            eapply Hnot; eauto. left; auto.
      }
    * intro_state. 
      hoare_auto_s; subst; auto. 
  Unshelve. auto. auto.
Qed.

(** ** T5（续）：退出条件提供“所有可达点都已访问”

    [unvisited_no_reachable] 说未访问点不可从 src 到达，因而真正退出时，
    每个可达点必定已访问。本引理只需平凡循环不变量 [True]，因为所需
    信息直接来自 break 分支的 assume；继续分支不需要最短性信息。
    这是对已有终止执行的结论，不是在证明一定存在这样的终止执行。
    时序版也使用这一覆盖事实，在 N0 中将它交给 re_coverage，
    供路径归纳取得所需松弛事件；这里则把它与当前已访问点的最短性合并。
*)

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
    apply Hoare_ret'; intros; exact I.
  - apply Hoare_assume_bind.
    apply Hoare_ret'.
    intros s [Hcond _].
    apply break_cond_implies_reachable_visited; auto. 
Qed.

(** ** T5 的结论：退出覆盖性与已维护的最短性合并

    [Hoare_conj] 合并上面两个针对同一程序的 Hoare 结论。给定任意可达点
    u，先由 [Hreachable] 得到它已访问，再由 [Hfinal] 取出其全局最短性。
    时序版 N6 到此才把“任意路径上界”与路径见证合成最小值；本版本已经
    在 T4 中逐轮维护最短性，因此最后只需要读取不变量。两者最终规格相同，
    但最短性在证明中出现的位置不同；当前规格仅对可达点提出正确性要求。
*)

Theorem Dijkstra_traditional_local_correct: 
  Hoare (fun s => s = initSt) 
        Dijkstra 
        (fun _ s => distance_correct s). 
Proof.   
  eapply Hoare_conseq_post. 
  2: {
    apply Hoare_conj.
    apply Dijkstra_reachable_visited.
    apply Dijkstra_visited_dist_final.
  }
  simpl; intros _ s [Hreachable [Hfinal [Hoptimal Hcross]]]. 
  intros u Hu. 
  apply Hfinal; auto.
Qed.

(** ** T6：回到与时序版完全相同的源程序和最终规格

    本地 [process_vertex] 包含 visit 与出边循环，共用源版本把它们分开。
    [Dijkstra_review_body_equiv] 用 bind 的结合律证明这只是括号分组不同；
    [Dijkstra_review_source_equiv] 再把一轮等价提升到 repeat_break 循环。
    所有等价都是普通状态关系的等价，没有 ghost 或历史正确性定理参与。
    与时序版 N7 相比，这里只需重组普通命令，没有插桩程序需要擦除。 *)
Lemma Dijkstra_review_body_equiv:
  body == Dijkstra_program.body g src.
Proof.
  unfold body, Dijkstra_program.body, process_vertex,
    Dijkstra_program.process_vertex.
  apply choice_equiv_Proper; [|reflexivity].
  apply bind_equiv; [reflexivity|].
  intros [].
  apply bind_equiv; [reflexivity|].
  intros u.
  apply bind_assoc.
Qed.

Lemma Dijkstra_review_source_equiv:
  Dijkstra == Dijkstra_program.Dijkstra g src.
Proof.
  unfold Dijkstra, Dijkstra_program.Dijkstra.
  assert (repeat_break (fun _ : unit => body) ==
          repeat_break (fun _ : unit => Dijkstra_program.body g src)) as Hloop.
  { (* 两个循环体相等，最小不动点展开后的继续分支也相等；break 原样保留。 *)
    unfold repeat_break.
    apply Lfix_congr_weak.
    intros f h Hfh.
    unfold repeat_break_f.
    intros [] s r s'.
    split; intros [b [s1 [Hb Hnext]]]; exists b, s1; split.
    - exact (proj1 (Dijkstra_review_body_equiv s b s1) Hb).
    - destruct b as [[] | []]; simpl in *.
      + exact (proj1 (Hfh tt s1 r s') Hnext).
      + exact Hnext.
    - exact (proj2 (Dijkstra_review_body_equiv s b s1) Hb).
    - destruct b as [[] | []]; simpl in *.
      + exact (proj2 (Hfh tt s1 r s') Hnext).
      + exact Hnext.
  }
  exact (Hloop tt).
Qed.

Theorem Dijkstra_traditional_correct:
  Hoare (fun s => s = Dijkstra_program.initSt src)
        (Dijkstra_program.Dijkstra g src)
        (fun _ s => Dijkstra_program.distance_correct g src s).
Proof.
  (* 用源程序等价转移已证出的 Hoare 规格，最终入口与时序版共享
     [Dijkstra_program.initSt]、[Dijkstra_program.Dijkstra]、[distance_correct]。 *)
  apply (proj1 (Hoare_equiv_iff _ _ _ _ Dijkstra_review_source_equiv)).
  apply Dijkstra_traditional_local_correct.
Qed.

End Dijkstra.
