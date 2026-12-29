(* Formal check of the finite-support core of Theorem 1 (general form):
   f : n x A -> q x B is at most k-to-one and commutes with the group, and every
   finitely supported symmetric g : A -> B has a fibre with at least
   k + floor((q-1)k/n) elements.  All n >= 2, q >= 1, k >= 2.
   Compile with: coqc division_counterexample.v  (Coq 8.18, MathComp 1.x) *)
From mathcomp Require Import all_ssreflect all_fingroup all_algebra.
Set Implicit Arguments. Unset Strict Implicit. Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.

Section Core.
(* n = n'.+2 copies of A, q = q'.+1 copies of B, k = k'.+2 fibre bound *)
Variables n' q' k' : nat.
Notation n := n'.+2.
Notation k := k'.+2.
Notation q := q'.+1.
Definition m := ((q' * k) %/ n)%N.

Notation X := {ffun 'I_n -> 'I_k}.          (* X_i = P_{i,0} x ... x P_{i,n-1} *)

(* y in Y_{i,j}: a point of X with coordinate j forgotten (normalised to 0) *)
Definition erase (j : 'I_n) (x : X) : X := [ffun l => if l == j then 0 else x l].
Definition Yok (p : 'I_n * X) := p.2 p.1 == 0.
Definition Y := {p : 'I_n * X | Yok p}.

Lemma eraseP j x : Yok (j, erase j x).
Proof. by rewrite /Yok /= ffunE eqxx. Qed.
Definition mkY j x : Y := exist _ (j, erase j x) (eraseP j x).

Definition A := (nat * (X + 'I_m * Y))%type.
Definition B := (nat * Y)%type.

(* group elements: sigma permutes the component index, s i rotates component i *)
Definition actY (s : X) (y : Y) : Y := mkY (val y).1 ((val y).2 + s).
Definition actA (sg : nat -> nat) (s : nat -> X) (a : A) : A :=
  (sg a.1, match a.2 with inl x => inl (x + s a.1)
                        | inr p => inr (p.1, actY (s a.1) p.2) end).
Definition actB (sg : nat -> nat) (s : nat -> X) (b : B) : B :=
  (sg b.1, actY (s b.1) b.2).

(* ---------- the map f : n x A -> n x B ---------- *)
Lemma lab_ok (r : 'I_m) (j : 'I_n) : (((n * r + j) %/ k).+1 < q)%N.
Proof.
have mn : (m * n <= q' * k)%N by rewrite /m leq_trunc_div.
have h : (n * r + j < q' * k)%N.
  apply: leq_trans mn.
  apply: (@leq_trans (n * r + n)%N); first by rewrite ltn_add2l.
  by rewrite -mulnSr mulnC leq_mul2r ltn_ord orbT.
by rewrite -ltn_divLR // in h.
Qed.

Definition f (z : 'I_n * A) : 'I_q * B :=
  match z.2.2 with
  | inl x => (ord0, (z.2.1, mkY z.1 x))
  | inr p => (Ordinal (lab_ok p.1 z.1), (z.2.1, p.2))
  end.

Definition code (z : 'I_n * A) : 'I_k :=
  match z.2.2 with
  | inl x => x z.1
  | inr p => inord ((n * p.1 + z.1) %% k)
  end.

Lemma mkY_inj j j' x x' : mkY j x = mkY j' x' -> j = j' /\ erase j x = erase j' x'.
Proof. by move=> h; move: (congr1 (fun y : Y => val y) h) => /= [-> ->]. Qed.

Lemma f_code_inj z z' : f z = f z' -> code z = code z' -> z = z'.
Proof.
case: z => j [i [x|[r y]]]; case: z' => j' [i' [x'|[r' y']]]; rewrite /f /code /=.
- move=> h; have hi := congr1 (fun u : 'I_q * B => u.2.1) h.
  have /mkY_inj [ej ex] := congr1 (fun u : 'I_q * B => u.2.2) h.
  move: hi => /= -> {h} hc; subst j'; congr (_, (_, inl _)).
  apply/ffunP => l; case: (eqVneq l j) => [->//|ne].
  by move/ffunP/(_ l): ex; rewrite !ffunE (negbTE ne).
- by move=> h; have := congr1 (fun u : 'I_q * B => val u.1) h.
- by move=> h; have := congr1 (fun u : 'I_q * B => val u.1) h.
- move=> h hc.
  have hl := congr1 (fun u : 'I_q * B => val u.1) h; move: hl => /= [hq].
  have hi := congr1 (fun u : 'I_q * B => u.2.1) h; move: hi => /= ->.
  have hy := congr1 (fun u : 'I_q * B => u.2.2) h; move: hy => /= ->.
  have hm : ((n * r + j) %% k = (n * r' + j') %% k)%N.
    by move/(congr1 val): hc; rewrite /= !inordK // ltn_mod.
  have e : (n * r + j = n * r' + j')%N.
    by rewrite (divn_eq (n * r + j) k) (divn_eq (n * r' + j') k) hq hm.
  have er : r = r' :> nat.
    have := congr1 (fun t => t %/ n)%N e.
    by rewrite /= !(mulnC n) !divnMDl // !divn_small // !addn0.
  have ejj : j = j' :> nat by move: e; rewrite er => /addnI.
  by rewrite (val_inj er) (val_inj ejj).
Qed.

(* every point has at most k preimages under f *)
Theorem f_at_most_k (c : 'I_q * B) (l : seq ('I_n * A)) :
  uniq l -> all (fun z => f z == c) l -> (size l <= k)%N.
Proof.
move=> ul /allP al.
have uc : uniq (map code l).
  rewrite map_inj_in_uniq // => z z' zl z'l; apply: f_code_inj.
  by rewrite (eqP (al _ zl)) (eqP (al _ z'l)).
rewrite -(size_map code); have := max_card (mem (map code l)).
by rewrite (card_uniqP uc) card_ord.
Qed.

Lemma erase_add j (x s : X) : erase j (erase j x + s) = erase j (x + s).
Proof. by apply/ffunP => l; rewrite !ffunE; case: eqP. Qed.

(* f commutes with the whole group, so it lies in the permutation model *)
Theorem f_equivariant sg s j a :
  f (j, actA sg s a) = ((f (j, a)).1, actB sg s (f (j, a)).2).
Proof.
case: a => i [x|[r y]]; rewrite /f /actA /actB /=; congr (_, (_, _)).
apply: val_inj => /=; congr (_, _); by rewrite erase_add.
Qed.

(* ---------- no good g : A -> B with finite support ---------- *)
Definition swap (i i' : nat) (t : nat) := if t == i then i' else if t == i' then i else t.
Lemma swapK i i' : involutive (swap i i').
Proof.
move=> t; rewrite /swap; case: (eqVneq t i) => [->|ne].
  by case: (eqVneq i' i) => [->//|]; rewrite ?eqxx.
case: (eqVneq t i') => [->|ne']; first by rewrite eqxx.
by rewrite (negbTE ne) (negbTE ne').
Qed.

Definition single (j : 'I_n) (t : 'I_k) : X := [ffun l => if l == j then t else 0].

Lemma actY0 y : actY 0 y = y.
Proof.
apply: val_inj; case: y => [[j x] /= h]; congr (_, _); rewrite addr0.
apply/ffunP => l; rewrite ffunE; case: eqP => // ->.
by move: h; rewrite /Yok /= => /eqP ->.
Qed.

Lemma actA0 a : actA id (fun _ => 0) a = a.
Proof. by case: a => i [x|[r y]]; rewrite /actA /= ?addr0 ?actY0. Qed.

Lemma act_single y t : actY (single (val y).1 t) y = y.
Proof.
apply: val_inj; case: y => [[j x] /= h]; congr (_, _).
apply/ffunP => l; rewrite !ffunE; case: eqP => [->|_]; last by rewrite addr0.
by move: h; rewrite /Yok /= => /eqP ->.
Qed.

Lemma fixed_index y j : actY (single j 1) y = y -> (val y).1 = j.
Proof.
move=> h; apply/eqP; apply/negPn/negP => ne.
have := congr1 (fun u : Y => (val u).2 j) h.
rewrite /= !ffunE eq_sym (negbTE ne) eqxx => /eqP.
by rewrite -subr_eq0 addrAC subrr add0r oner_eq0.
Qed.

Section NoG.
Variables (g : A -> B) (N : nat).
(* g is fixed by every group element that fixes the components i < N pointwise *)
Hypothesis supp : forall sg s, bijective sg ->
  (forall i, (i < N)%N -> sg i = i) -> (forall i, (i < N)%N -> s i = 0) ->
  forall a, g (actA sg s a) = actB sg s (g a).

Theorem no_good_g :
  exists b : B, exists l : seq A,
    [/\ uniq l, size l = (k + m)%N & all (fun a => g a == b) l].
Proof.
have sw i i' a : (N <= i)%N -> (N <= i')%N ->
    g (swap i i' a.1, a.2) = (swap i i' (g a).1, (g a).2).
  move=> hi hi'.
  have := @supp (swap i i') (fun _ => 0) (inv_bij (swapK i i')).
  have fx t : (t < N)%N -> swap i i' t = t.
    move=> ht; rewrite /swap; case: eqP => [e|_]; first by move: ht; rewrite e ltnNge hi.
    by case: eqP => [e|_] //; move: ht; rewrite e ltnNge hi'.
  move=> /(_ fx (fun _ _ => erefl) a).
  rewrite /actB actY0 => <-; congr g; rewrite /actA; congr (_, _).
  by case: a.2 => [x|[r y]]; rewrite ?addr0 ?actY0.
case: (boolP [forall z : X + 'I_m * Y, (g (N, z)).1 == N]); last first.
  rewrite negb_forall => /existsP [z ne].
  have small : ((g (N, z)).1 < N)%N.
    rewrite ltnNge; apply/negP => big.
    pose i' := (g (N, z)).1; pose i'' := (i' + N).+1.
    have big'' : (N <= i'')%N by rewrite /i'' -addSn leq_addl.
    have := sw i' i'' (N, z) big big''; rewrite /=.
    have -> : swap i' i'' N = N.
      rewrite /swap eq_sym (negbTE ne) /i''; case: eqP => // e.
      have lt : (N < (i' + N).+1)%N by rewrite ltnS leq_addl.
      by rewrite -e ltnn in lt.
    move=> h; have e : i' = i''.
      by move: (congr1 fst h); rewrite /= -/i' /swap eqxx.
    have lt : (i' < i'')%N by rewrite /i'' ltnS leq_addr.
    by rewrite -e ltnn in lt.
  exists (g (N, z)); exists [seq ((N + t)%N, z) | t <- iota 0 (k + m)]; split.
  - by rewrite map_inj_uniq ?iota_uniq // => t t' [] /addnI.
  - by rewrite size_map size_iota.
  apply/allP => _ /mapP [t _ ->].
  have := sw N (N + t)%N (N, z) (leqnn _) (leq_addr _ _).
  have -> : swap N (N + t)%N (g (N, z)).1 = (g (N, z)).1.
    rewrite /swap; case: eqP => [e|_]; first by move: small; rewrite e ltnn.
    by case: eqP => [e|_] //; move: small; rewrite e ltnNge leq_addr.
  by rewrite /= {1}/swap eqxx => ->; rewrite -surjective_pairing.
move/forallP => stay.
pose g0 z := (g (N, z)).2.
pose act (s : X) (z : X + 'I_m * Y) : X + 'I_m * Y :=
  match z with inl x => inl (x + s) | inr p => inr (p.1, actY s p.2) end.
have eqv s z : g0 (act s z) = actY s (g0 z).
  have := @supp id (fun i => if (i < N)%N then 0 else s) (Bijective (fun _ => erefl) (fun _ => erefl)).
  move=> /(_ (fun _ _ => erefl)) h.
  have h' : forall i, (i < N)%N -> (if (i < N)%N then 0 else s) = 0 by move=> i ->.
  move: (h h' (N, z)); rewrite /actA /actB /= ltnn => e.
  have := congr1 snd e; rewrite /= (eqP (stay z)) ltnn => <-.
  by rewrite /g0; case: z {e}.
pose y0 := g0 (inl 0); pose j0 := (val y0).1.
pose y1 := mkY j0 0.
pose w r := g0 (inr (r, y1)).
have wj r : (val (w r)).1 = j0.
  apply: fixed_index; rewrite /w -eqv /=; congr (g0 (inr (_, _))).
  by rewrite -[j0]/((val y1).1) act_single.
pose sh r := (val y0).2 - (val (w r)).2.
have wy r : g0 (act (sh r) (inr (r, y1))) = y0.
  rewrite eqv -/(w r); apply: val_inj => /=; rewrite wj /sh addrC subrK.
  rewrite [RHS]surjective_pairing; congr (_, _).
  apply/ffunP => l; rewrite ffunE; case: eqP => // ->.
  by have := valP y0; rewrite /Yok => /eqP ->.
exists (N, y0).
exists ([seq (N, inl (single j0 t)) | t <- enum 'I_k] ++
        [seq (N, act (sh r) (inr (r, y1))) | r <- enum 'I_m]); split.
- rewrite cat_uniq; apply/and3P; split.
  + rewrite map_inj_uniq ?enum_uniq // => t t' [] /ffunP/(_ j0).
    by rewrite !ffunE eqxx.
  + by apply/hasPn => _ /mapP [r _ ->]; apply/negP => /mapP [t _].
  + by rewrite map_inj_uniq ?enum_uniq // => r r' [].
- by rewrite size_cat !size_map -!enumT !size_enum_ord.
rewrite all_cat; apply/andP; split; apply/allP => _ /mapP [t _ ->].
  rewrite [g _]surjective_pairing (eqP (stay _)); apply/eqP; congr (_, _).
  by rewrite -/(g0 _) -[single j0 t]add0r -[inl _]/(act _ (inl 0)) eqv -/y0 act_single.
by rewrite [g _]surjective_pairing (eqP (stay _)) -/(g0 _) wy.
Qed.
End NoG.

End Core.
Print Assumptions f_at_most_k. Print Assumptions f_equivariant.
Print Assumptions no_good_g.
