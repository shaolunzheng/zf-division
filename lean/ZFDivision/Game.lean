/-!
# Lemma 6.2: determinacy rules out a fair choice

A flag is a colouring of a tree, seen from one of its edges. We store it as the colour of
the root together with two parts. The part `g` lists the colours that are met when the first
step stays in the bin of the root, the part `d` those that are met when the first step stays
in its job. An address consists of a first step and a list of further steps, read from the
root outwards. Steps in a bin are counted modulo `m`, steps in a job modulo `n`, and the two
kinds alternate. Only nonzero steps matter.
-/

namespace ZFDivision.Game

/-- Colours along the addresses whose first step is of a fixed kind. -/
abbrev Part (C : Type) := Nat → List Nat → C

structure Flag (C : Type) where
  root : C
  g : Part C
  d : Part C

variable {C : Type}

/-- Suppose that the flags of a coset, at positions `0, …, q - 1`, have the roots `c` and
the outward parts `D`. This is what the flag at position `a` sees inside the coset. -/
def around (q : Nat) (c : Nat → C) (D : Nat → Part C) (a : Nat) : Part C
  | b, [] => c ((a + b) % q)
  | b, b' :: l => D ((a + b) % q) b' l

/-- Root and job part of the flag at position `a` in the bin of `x`. -/
def binRoot (x : Flag C) (a : Nat) : C := if a = 0 then x.root else x.g a []
def binPart (x : Flag C) (a : Nat) : Part C := if a = 0 then x.d else fun b l => x.g a (b :: l)
/-- Root and bin part of the flag at position `a` in the job of `x`. -/
def jobRoot (x : Flag C) (a : Nat) : C := if a = 0 then x.root else x.d a []
def jobPart (x : Flag C) (a : Nat) : Part C := if a = 0 then x.g else fun b l => x.d a (b :: l)

/-- The flag `γ ^ a · x`, for the generator `γ` of `Γ = ℤ/m`. -/
def moveBin (m : Nat) (a : Nat) (x : Flag C) : Flag C :=
  ⟨binRoot x a, around m (binRoot x) (binPart x) a, binPart x a⟩
/-- The flag `δ ^ a · x`, for the generator `δ` of `Δ = ℤ/n`. -/
def moveJob (n : Nat) (a : Nat) (x : Flag C) : Flag C :=
  ⟨jobRoot x a, jobPart x a, around n (jobRoot x) (jobPart x) a⟩

/-- In the part `p` below a root of colour `c`, the first `r` levels obey the colouring rule:
in every coset all colours are different. The first step is counted modulo `q`, the second
modulo `q'`, and so on. -/
def LegalTo : Nat → Nat → Nat → C → Part C → Prop
  | _, _, 0, _, _ => True
  | q, q', r + 1, c, p =>
    (∀ a, 0 < a → a < q → p a [] ≠ c) ∧
    (∀ a b, 0 < a → a < q → 0 < b → b < q → p a [] = p b [] → a = b) ∧
    ∀ a, 0 < a → a < q → LegalTo q' q r (p a []) fun b l => p a (b :: l)

/-- The flag obeys the colouring rule everywhere, so it is a point of the space `Y`. -/
def Legal (m n : Nat) (x : Flag C) : Prop :=
  (∀ r, LegalTo m n r x.root x.g) ∧ ∀ r, LegalTo n m r x.root x.d

/-- Agreement on the first `r` levels. -/
def Agree (r : Nat) (p p' : Part C) : Prop := ∀ b l, l.length < r → p b l = p' b l

/-- A strategy of player II: in turn `r` she knows the moves of player I up to turn `r`. -/
structure StratII (m n : Nat) (c : C) where
  play : Part C → Part C
  causal : ∀ r p p', Agree r p p' → Agree r (play p) (play p')
  legal : ∀ r p, LegalTo m n r c p → LegalTo n m r c (play p)

/-- A strategy of player I: in turn `r + 1` he knows the moves of player II up to turn `r`. -/
structure StratI (m n : Nat) (c : C) where
  play : Part C → Part C
  causal : ∀ r p p', Agree r p p' → Agree (r + 1) (play p) (play p')
  legal : ∀ r p, LegalTo n m r c p → LegalTo m n (r + 1) c (play p)

/-- For every root colour `c`, one of the players has a winning strategy in the game in which
player I builds the bin part, player II builds the job part, and player II wins if the
resulting flag satisfies `P`. This is the only use of the axiom of determinacy. -/
def Determined (m n : Nat) (P : Flag C → Prop) : Prop :=
  ∀ c : C,
    (∃ s : StratII m n c, ∀ p, (∀ r, LegalTo m n r c p) → P ⟨c, p, s.play p⟩) ∨
    (∃ s : StratI m n c, ∀ p, (∀ r, LegalTo n m r c p) → ¬ P ⟨c, s.play p, p⟩)

/-- `P` is a fair choice: every job has a picked flag, and no bin has all flags picked. -/
def Fair (m n : Nat) (P : Flag C → Prop) : Prop :=
  ∀ x, Legal m n x → (∃ a, a < n ∧ P (moveJob n a x)) ∧ ¬ ∀ a, a < m → P (moveBin m a x)

/-! ## Playing several games at the same time -/

theorem Agree.mono {r r' : Nat} (h : r ≤ r') {p p' : Part C} (H : Agree r' p p') :
    Agree r p p' := fun b l hl => H b l (Nat.lt_of_lt_of_le hl h)

theorem LegalTo.congr : ∀ {r q q' : Nat} {c : C} {p p' : Part C},
    Agree r p p' → LegalTo q q' r c p → LegalTo q q' r c p'
  | 0, _, _, _, _, _, _, _ => trivial
  | r + 1, q, q', c, p, p', h, ⟨h1, h2, h3⟩ => by
    have e : ∀ a, p a [] = p' a [] := fun a => h a [] (Nat.succ_pos r)
    refine ⟨fun a ha ha' => e a ▸ h1 a ha ha', fun a b ha ha' hb hb' => ?_, fun a ha ha' => ?_⟩
    · rw [← e a, ← e b]; exact h2 a b ha ha' hb hb'
    · rw [← e a]
      exact LegalTo.congr (fun b l hl => h a (b :: l) (Nat.succ_lt_succ hl)) (h3 a ha ha')

theorem LegalTo.pred : ∀ {r q q' : Nat} {c : C} {p : Part C},
    LegalTo q q' (r + 1) c p → LegalTo q q' r c p
  | 0, _, _, _, _, _ => trivial
  | _ + 1, _, _, _, _, ⟨h1, h2, h3⟩ => ⟨h1, h2, fun a ha ha' => LegalTo.pred (h3 a ha ha')⟩

theorem around_agree {q : Nat} (c : Nat → C) {D D' : Nat → Part C} {r : Nat}
    (h : ∀ a, Agree r (D a) (D' a)) (a : Nat) :
    Agree (r + 1) (around q c D a) (around q c D' a) := by
  intro b l hl
  cases l with
  | nil => rfl
  | cons b' l => exact h _ b' l (Nat.lt_of_succ_lt_succ hl)

/-- The common play: start anywhere and let all strategies answer again and again. -/
def iter (q : Nat) (c : Nat → C) (s : Nat → Part C → Part C) : Nat → Nat → Part C
  | 0, _ => fun _ _ => c 0
  | j + 1, a => s a (around q c (iter q c s j) a)

section
variable {q : Nat} (c : Nat → C) (s : Nat → Part C → Part C)
  (causal : ∀ a r p p', Agree r p p' → Agree r (s a p) (s a p'))
include causal

theorem iter_stable : ∀ r j, r ≤ j → ∀ a, Agree r (iter q c s j a) (iter q c s (j + 1) a)
  | 0, _, _, _ => fun _ _ hl => absurd hl (Nat.not_lt_zero _)
  | r + 1, 0, h, _ => absurd h (Nat.not_succ_le_zero r)
  | r + 1, j + 1, h, a =>
    causal a _ _ _ (around_agree c (iter_stable r j (Nat.le_of_succ_le_succ h)) a)

theorem iter_stable' (r j a : Nat) : Agree r (iter q c s r a) (iter q c s (r + j) a) := by
  induction j with
  | zero => exact fun _ _ _ => rfl
  | succ j ih =>
    intro b l hl
    rw [ih b l hl]
    exact iter_stable c s causal r (r + j) (Nat.le_add_right _ _) a b l hl

/-- All strategies can be followed at the same time: there are parts `D a` such that every
strategy `s a` answers with `D a` to what the flag at position `a` sees in its coset. -/
theorem exists_common_play : ∃ D : Nat → Part C, ∀ a, D a = s a (around q c D a) := by
  let D : Nat → Part C := fun a b l => iter q c s (l.length + 1) a b l
  have agree : ∀ r a, Agree r (D a) (iter q c s r a) := by
    intro r a b l hl
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hl)
    exact iter_stable' c s causal (l.length + 1) j a b l (Nat.lt_succ_self _)
  refine ⟨D, fun a => ?_⟩
  funext b l
  have h2 := causal a (l.length + 1) _ _
    ((around_agree (q := q) c (agree l.length) a)) b l (Nat.lt_succ_self _)
  rw [h2]
  rfl
end

/-- If the roots of a coset are different and all outward parts are legal on `r` levels, then
what a flag of the coset sees inside is legal on `r + 1` levels. -/
theorem around_legal {q q' r : Nat} {c : Nat → C} {D : Nat → Part C}
    (inj : ∀ a b, a < q → b < q → c a = c b → a = b)
    (h : ∀ a, a < q → LegalTo q' q r (c a) (D a)) (a : Nat) (ha : a < q) :
    LegalTo q q' (r + 1) (c a) (around q c D a) := by
  have hq : 0 < q := Nat.lt_of_le_of_lt (Nat.zero_le _) ha
  have lt : ∀ b, (a + b) % q < q := fun b => Nat.mod_lt _ hq
  have val : ∀ b, b < q → (a + b) % q = if a + b < q then a + b else a + b - q := by
    intro b hb
    split
    · next h => exact Nat.mod_eq_of_lt h
    · next h =>
      rw [Nat.mod_eq_sub_mod (Nat.le_of_not_lt h)]
      exact Nat.mod_eq_of_lt (by omega)
  refine ⟨fun b hb hb' e => ?_, fun b b' hb hb1 hb' hb1' e => ?_, fun b _ _ => ?_⟩
  · have := inj _ _ (lt b) ha e
    rw [val b hb'] at this
    split at this <;> omega
  · have := inj _ _ (lt b) (lt b') e
    rw [val b hb1, val b' hb1'] at this
    split at this <;> split at this <;> omega
  · exact h _ (lt b)

theorem moveBin_eq {m : Nat} {c : Nat → C} {D : Nat → Part C} {a : Nat} (ha : a < m) :
    moveBin m a ⟨c 0, around m c D 0, D 0⟩ = ⟨c a, around m c D a, D a⟩ := by
  have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) ha
  have root : ∀ b, b < m → binRoot ⟨c 0, around m c D 0, D 0⟩ b = c b := by
    intro b hb
    by_cases h : b = 0
    · simp [binRoot, h]
    · simp [binRoot, h, around, Nat.mod_eq_of_lt hb]
  have part : ∀ b, b < m → binPart ⟨c 0, around m c D 0, D 0⟩ b = D b := by
    intro b hb
    by_cases h : b = 0
    · simp [binPart, h]
    · funext b' l
      simp [binPart, h, around, Nat.mod_eq_of_lt hb]
  have mid : around m (binRoot ⟨c 0, around m c D 0, D 0⟩)
      (binPart ⟨c 0, around m c D 0, D 0⟩) a = around m c D a := by
    funext b l
    cases l with
    | nil => exact root _ (Nat.mod_lt _ hm)
    | cons b' l => exact congrFun (congrFun (part _ (Nat.mod_lt _ hm)) b') l
  simp only [moveBin, root a ha, part a ha, mid]

theorem moveJob_eq {n : Nat} {c : Nat → C} {D : Nat → Part C} {a : Nat} (ha : a < n) :
    moveJob n a ⟨c 0, D 0, around n c D 0⟩ = ⟨c a, D a, around n c D a⟩ := by
  have h := moveBin_eq (c := c) (D := D) ha
  have h1 := congrArg Flag.root h
  have h2 := congrArg Flag.g h
  have h3 := congrArg Flag.d h
  show (⟨_, _, _⟩ : Flag C) = _
  rw [Flag.mk.injEq]
  exact ⟨h1, h3, h2⟩

/-- Among `m + n - 1` colours, `m` have a property or `n` do not have it. -/
theorem pigeonhole {m n : Nat} (hm : 0 < m) (hn : 0 < n) (W : Fin (m + n - 1) → Prop) :
    (∃ c : Nat → Fin (m + n - 1), (∀ a b, a < m → b < m → c a = c b → a = b) ∧
      ∀ a, a < m → W (c a)) ∨
    ∃ c : Nat → Fin (m + n - 1), (∀ a b, a < n → b < n → c a = c b → a = b) ∧
      ∀ a, a < n → ¬ W (c a) := by
  classical
  have key : ∀ (q : Nat) (V : Fin (m + n - 1) → Prop) [DecidablePred V],
      q ≤ ((List.finRange (m + n - 1)).filter fun x => decide (V x)).length →
      ∃ c : Nat → Fin (m + n - 1), (∀ a b, a < q → b < q → c a = c b → a = b) ∧
        ∀ a, a < q → V (c a) := by
    intro q V _ hq
    let l := (List.finRange (m + n - 1)).filter fun x => decide (V x)
    have nd : l.Nodup := (List.nodup_finRange _).filter _
    have get : ∀ a (ha : a < q), l.getD a ⟨0, by omega⟩ = l[a]'(Nat.lt_of_lt_of_le ha hq) :=
      fun a ha => by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (Nat.lt_of_lt_of_le ha hq)]
        rfl
    refine ⟨fun a => l.getD a ⟨0, by omega⟩, fun a b ha hb e => ?_, fun a ha => ?_⟩
    · simp only [get a ha, get b hb] at e
      exact nd.getElem_inj.1 e
    · simp only [get a ha]
      simpa using (List.mem_filter.1 (List.getElem_mem (Nat.lt_of_lt_of_le ha hq))).2
  have total : ((List.finRange (m + n - 1)).filter fun x => decide (W x)).length +
      ((List.finRange (m + n - 1)).filter fun x => decide (¬ W x)).length = m + n - 1 := by
    have h := List.length_eq_countP_add_countP (fun x => decide (W x))
      (l := List.finRange (m + n - 1))
    simp only [List.length_finRange, List.countP_eq_length_filter, decide_eq_true_eq] at h
    exact h.symm
  by_cases h : m ≤ ((List.finRange (m + n - 1)).filter fun x => decide (W x)).length
  · exact .inl (key m W h)
  · refine .inr (@key n (fun x => ¬ W x) (fun _ => instDecidableNot) ?_)
    have e : ∀ k l N : Nat, k + l = N → ¬ m ≤ k → N = m + n - 1 → n ≤ l := by omega
    exact e _ _ _ total h rfl

/-- **Lemma 6.2.** If the games are determined, there is no fair choice on the space `Y` of
all legal flags with `m + n - 1` colours. -/
theorem no_fair_choice {m n : Nat} (hm : 0 < m) (hn : 0 < n)
    (P : Flag (Fin (m + n - 1)) → Prop) (det : Determined m n P) : ¬ Fair m n P := by
  classical
  intro fair
  rcases pigeonhole hm hn fun c =>
      ∃ s : StratII m n c, ∀ p, (∀ r, LegalTo m n r c p) → P ⟨c, p, s.play p⟩ with
    ⟨c, inj, win⟩ | ⟨c, inj, lose⟩
  · -- Player II wins for the `m` colours `c 0, …, c (m - 1)`. Put them into one bin.
    let s : Nat → Part (Fin (m + n - 1)) → Part (Fin (m + n - 1)) := fun a =>
      if h : a < m then (win a h).choose.play else id
    obtain ⟨D, hD⟩ := exists_common_play (q := m) c s (by
      intro a r p p' h
      by_cases ha : a < m
      · simpa [s, ha] using (win a ha).choose.causal r p p' h
      · simpa [s, ha] using h)
    have hD' : ∀ a (ha : a < m), D a = (win a ha).choose.play (around m c D a) := by
      intro a ha
      have := hD a
      simp only [s, ha, dite_true] at this
      exact this
    have legD : ∀ r a, a < m → LegalTo n m r (c a) (D a) := by
      intro r
      induction r with
      | zero => exact fun _ _ => trivial
      | succ r ih =>
        intro a ha
        rw [hD' a ha]
        exact (win a ha).choose.legal _ _ (around_legal inj ih a ha)
    have legG : ∀ r a, a < m → LegalTo m n r (c a) (around m c D a) := fun r a ha =>
      (around_legal inj (legD r) a ha).pred
    refine (fair ⟨c 0, around m c D 0, D 0⟩
      ⟨fun r => legG r 0 hm, fun r => legD r 0 hm⟩).2 fun a ha => ?_
    rw [moveBin_eq ha]
    have := (win a ha).choose_spec (around m c D a) fun r => legG r a ha
    rwa [← hD' a ha] at this
  · -- Player I wins for the `n` colours `c 0, …, c (n - 1)`. Put them into one job.
    have win : ∀ a, a < n → ∃ s : StratI m n (c a), ∀ p,
        (∀ r, LegalTo n m r (c a) p) → ¬ P ⟨c a, s.play p, p⟩ := fun a ha =>
      (det (c a)).resolve_left (lose a ha)
    let s : Nat → Part (Fin (m + n - 1)) → Part (Fin (m + n - 1)) := fun a =>
      if h : a < n then (win a h).choose.play else id
    obtain ⟨D, hD⟩ := exists_common_play (q := n) c s (by
      intro a r p p' h
      by_cases ha : a < n
      · simpa [s, ha] using ((win a ha).choose.causal r p p' h).mono (Nat.le_succ r)
      · simpa [s, ha] using h)
    have hD' : ∀ a (ha : a < n), D a = (win a ha).choose.play (around n c D a) := by
      intro a ha
      have := hD a
      simp only [s, ha, dite_true] at this
      exact this
    have legD : ∀ r a, a < n → LegalTo m n r (c a) (D a) := by
      intro r
      induction r with
      | zero => exact fun _ _ => trivial
      | succ r ih =>
        intro a ha
        rw [hD' a ha]
        exact (win a ha).choose.legal _ _ (around_legal inj ih a ha).pred
    have legG : ∀ r a, a < n → LegalTo n m r (c a) (around n c D a) := fun r a ha =>
      (around_legal inj (legD r) a ha).pred
    obtain ⟨a, ha, hP⟩ := (fair ⟨c 0, D 0, around n c D 0⟩
      ⟨fun r => legD r 0 hn, fun r => legG r 0 hn⟩).1
    rw [moveJob_eq ha] at hP
    have := (win a ha).choose_spec (around n c D a) fun r => legG r a ha
    rw [← hD' a ha] at this
    exact this hP

end ZFDivision.Game
