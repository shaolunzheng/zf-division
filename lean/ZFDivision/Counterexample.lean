import ZFDivision.Model

/-!
# Theorem 1: the finite-support core

For `k ≥ 2` and `m ≥ 1` put `s = (m - 1) * k / n` (rounded down). We define
`f : n × A → m × B` and prove

* `f_atMost`: every point has at most `k` preimages under `f`;
* `f_equivariant`: `f` commutes with the whole group, so it lies in the model;
* `no_good_map`: every `g : A → B` in the model has a point with at least `k + s` preimages.
-/

namespace ZFDivision

variable {n m k : Nat}

/-- The number of extra copies of `B` inside `A`. -/
abbrev extra (n m k : Nat) : Nat := (m - 1) * k / n

theorem label_lt (hm : 1 ≤ m) (hk : 0 < k) (r : Fin (extra n m k)) (j : Fin n) :
    1 + (n * r.val + j.val) / k < m := by
  have h1 : n * (r.val + 1) ≤ n * extra n m k := Nat.mul_le_mul_left n r.isLt
  have h2 : n * extra n m k ≤ (m - 1) * k := Nat.mul_div_le _ _
  have h3 : n * r.val + j.val < (m - 1) * k := by
    have := j.isLt
    rw [Nat.mul_add, Nat.mul_one] at h1
    omega
  have := (Nat.div_lt_iff_lt_mul hk).2 h3
  omega

/-- The map `f : n × A → m × B` of Theorem 1. -/
def f (hm : 1 ≤ m) (hk : 0 < k) : Fin n × Src n k (extra n m k) → Fin m × Pt n k
  | (j, .full i v) => (⟨0, hm⟩, ⟨i, j, fun l => v l⟩)
  | (j, .copy r b) => (⟨1 + (n * r.val + j.val) / k, label_lt hm hk r j⟩, b)

/-- `f` commutes with every symmetry. -/
theorem f_equivariant (hm : 1 ≤ m) (hk : 0 < k) (π : Symm n k) (j : Fin n)
    (a : Src n k (extra n m k)) :
    f hm hk (j, π.onSrc a) = ((f hm hk (j, a)).1, π.onPt (f hm hk (j, a)).2) := by
  cases a <;> rfl

/-- A code that separates the points of each fibre of `f`. -/
def code (hk : 0 < k) : Fin n × Src n k (extra n m k) → Fin k
  | (j, .full _ v) => v j
  | (j, .copy r _) => ⟨(n * r.val + j.val) % k, Nat.mod_lt _ hk⟩

/-- **Theorem 1, first half.** Every point has at most `k` preimages under `f`. -/
theorem f_atMost (hm : 1 ≤ m) (hk : 0 < k) : AtMost k (f (n := n) hm hk) := by
  refine atMost_of_code (code hk) ?_
  rintro ⟨j, a⟩ ⟨j', a'⟩ h c
  cases a with
  | full i v =>
    cases a' with
    | full i' v' =>
      simp only [f, Prod.mk.injEq, Pt.mk.injEq, true_and] at h
      obtain ⟨rfl, rfl, hv⟩ := h
      have hv := eq_of_heq hv
      have : v = v' := by
        funext l
        by_cases e : l = j
        · subst e; exact c
        · exact congrFun hv ⟨l, e⟩
      rw [this]
    | copy r' b' =>
      have : 0 = 1 + (n * r'.val + j'.val) / k := congrArg (fun p => p.1.val) h
      exact absurd this.symm (by rw [Nat.add_comm]; exact Nat.succ_ne_zero _)
  | copy r b =>
    cases a' with
    | full i' v' =>
      have : 1 + (n * r.val + j.val) / k = 0 := congrArg (fun p => p.1.val) h
      exact absurd this (by rw [Nat.add_comm]; exact Nat.succ_ne_zero _)
    | copy r' b' =>
      have hq := congrArg (fun p => p.1.val) h
      have hb : b = b' := congrArg (fun p => p.2) h
      have hr := congrArg Fin.val c
      simp only [f, code] at hq hr
      have hq : (n * r.val + j.val) / k = (n * r'.val + j'.val) / k := by omega
      have e : n * r.val + j.val = n * r'.val + j'.val := by
        rw [← Nat.div_add_mod (n * r.val + j.val) k, hq, hr, Nat.div_add_mod]
      have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
      have er : r.val = r'.val := by
        have := congrArg (· / n) e
        simpa [Nat.mul_add_div hn, Nat.div_eq_of_lt j.isLt, Nat.div_eq_of_lt j'.isLt] using this
      have ej : j = j' := Fin.ext (by rw [er] at e; omega)
      rw [hb, ej, Fin.ext er]

/-! ## Symmetries used in the proof -/

/-- Exchange two indices, without rotating. -/
def swap [NeZero k] (p q : Nat) : Symm n k where
  perm i := if i = p then q else if i = q then p else i
  inv i := if i = p then q else if i = q then p else i
  left_inv i := by grind
  right_inv i := by grind
  rot _ _ := 0

/-- Rotate the blocks of one index. -/
def rotate [NeZero k] (N : Nat) (u : Fin n → Fin k) : Symm n k where
  perm i := i
  inv i := i
  left_inv _ := rfl
  right_inv _ := rfl
  rot i := if i = N then u else fun _ => 0

theorem swap_fixes [NeZero k] {N p q : Nat} (hp : N ≤ p) (hq : N ≤ q) :
    (swap p q : Symm n k).FixesBelow N := by
  refine ⟨fun i hi => ?_, fun _ _ _ => rfl⟩
  simp only [swap]
  grind

theorem rotate_fixes [NeZero k] (N : Nat) (u : Fin n → Fin k) : (rotate N u).FixesBelow N := by
  refine ⟨fun _ _ => rfl, fun i hi l => ?_⟩
  simp [rotate, Nat.ne_of_lt hi]

theorem swap_onPt [NeZero k] (p q : Nat) (b : Pt n k) :
    (swap p q).onPt b = ⟨(swap (n := n) (k := k) p q).perm b.idx, b.gap, b.val⟩ := by
  simp [Symm.onPt, swap]

theorem rotate_onPt [NeZero k] (N : Nat) (u : Fin n → Fin k) (j : Fin n)
    (w : {l : Fin n // l ≠ j} → Fin k) :
    (rotate N u).onPt ⟨N, j, w⟩ = ⟨N, j, fun l => w l + u l⟩ := by
  simp [Symm.onPt, rotate]

/-- The index of an element of `A`. -/
def Src.idx {s : Nat} : Src n k s → Nat
  | .full i _ => i
  | .copy _ b => b.idx

theorem idx_onSrc {s : Nat} (π : Symm n k) (a : Src n k s) : (π.onSrc a).idx = π.perm a.idx := by
  cases a <;> rfl

theorem swap_onSrc_of_ne [NeZero k] {s p q : Nat} {a : Src n k s} (hp : a.idx ≠ p)
    (hq : a.idx ≠ q) : (swap p q).onSrc a = a := by
  cases a with
  | full i v => simp_all [Symm.onSrc, swap, Src.idx]
  | copy r b => simp_all [Symm.onSrc, Symm.onPt, swap, Src.idx]

/-! ## No good map in the model -/

/-- **Theorem 1, second half.** Every map `g : A → B` with finite support has a point with
at least `k + s` preimages. -/
theorem no_good_map [NeZero k] {s : Nat} (hk : 2 ≤ k) (g : Src n k s → Pt n k)
    (hg : Supported g) : HasFibre (k + s) g := by
  obtain ⟨N, hN⟩ := hg
  by_cases stay : ∀ a : Src n k s, a.idx = N → (g a).idx = N
  · -- Rotations of index `N` commute with `g`.
    have rot := fun u : Fin n → Fin k => hN (rotate N u) (rotate_fixes N u)
    -- Step 4: the full choices of index `N` all go to one gap `j₀`.
    let v₀ : Fin n → Fin k := fun _ => 0
    rcases hb₀ : g (.full N v₀) with ⟨i₀, j₀, w₀⟩
    have hi₀ : i₀ = N := by
      have := stay (.full N v₀) rfl
      rw [hb₀] at this
      exact this
    subst hi₀
    let single : Fin k → Fin n → Fin k := fun t l => if l = j₀ then t else 0
    have hfull : ∀ t, g (.full i₀ (single t)) = ⟨i₀, j₀, w₀⟩ := by
      intro t
      have h := rot (single t) (.full i₀ v₀)
      rw [hb₀, rotate_onPt] at h
      have e1 : (rotate i₀ (single t)).onSrc (.full i₀ v₀ : Src n k s)
          = .full i₀ (single t) := by
        simp [Symm.onSrc, rotate, v₀]
      have e2 : (fun l : {l : Fin n // l ≠ j₀} => w₀ l + single t l) = w₀ := by
        funext l
        simp [single, l.property]
      rw [e1, e2] at h
      exact h
    -- Step 3: each copy of `Y(N, j₀)` goes onto `Y(N, j₀)`.
    have hcopy : ∀ r : Fin s, ∃ w, g (.copy r ⟨i₀, j₀, w⟩) = ⟨i₀, j₀, w₀⟩ := by
      intro r
      let w₁ : {l : Fin n // l ≠ j₀} → Fin k := fun _ => 0
      rcases hb : g (.copy r ⟨i₀, j₀, w₁⟩) with ⟨i, j, w⟩
      have hi : i = i₀ := by
        have := stay (.copy r ⟨i₀, j₀, w₁⟩) rfl
        rw [hb] at this
        exact this
      subst hi
      have hj : j = j₀ := by
        -- Otherwise rotating block `j₀` fixes the source but moves the value.
        refine Classical.byContradiction fun ne => ?_
        have h := rot (single 1) (.copy r ⟨i, j₀, w₁⟩)
        have e1 : (rotate i (single 1)).onSrc (.copy r ⟨i, j₀, w₁⟩ : Src n k s)
            = .copy r ⟨i, j₀, w₁⟩ := by
          simp only [Symm.onSrc, rotate_onPt]
          congr 2
          funext l
          simp [single, l.property]
        rw [e1, hb, rotate_onPt] at h
        simp only [Pt.mk.injEq, heq_eq_eq, true_and] at h
        have h := congrFun h ⟨j₀, fun e => ne e.symm⟩
        have h1 : w ⟨j₀, fun e => ne e.symm⟩ + 1 = w ⟨j₀, fun e => ne e.symm⟩ := by
          simpa [single] using h.symm
        have h2 : (1 : Fin k) = 0 := by grind
        have h3 : 1 % k = 0 % k := congrArg Fin.val h2
        rw [Nat.mod_eq_of_lt hk, Nat.zero_mod] at h3
        exact absurd h3 (by decide)
      subst hj
      let u : Fin n → Fin k := fun l => if e : l ≠ j then w₀ ⟨l, e⟩ - w ⟨l, e⟩ else 0
      refine ⟨fun l => w₁ l + u l, ?_⟩
      have h := rot u (.copy r ⟨i, j, w₁⟩)
      rw [hb, rotate_onPt] at h
      have e2 : (fun l : {l : Fin n // l ≠ j} => w l + u l) = w₀ := by
        funext l
        have : u l = w₀ l - w l := by simp [u, l.property]
        rw [this]
        grind
      rw [e2] at h
      simpa only [Symm.onSrc, rotate_onPt] using h
    -- Together these are `k + s` preimages of one point.
    refine ⟨⟨i₀, j₀, w₀⟩, fun t =>
      if h : t.val < k then .full i₀ (single ⟨t, h⟩)
      else .copy ⟨t.val - k, by omega⟩ ⟨i₀, j₀, (hcopy ⟨t.val - k, by omega⟩).choose⟩, ?_, ?_⟩
    · intro a b h
      apply Fin.ext
      by_cases ha : a.val < k <;> by_cases hb : b.val < k <;> simp only [ha, hb, dite_true, dite_false] at h
      · injection h with _ h
        have := congrFun h j₀
        simpa [single] using this
      · cases h
      · cases h
      · injection h with h _
        have := congrArg Fin.val h
        simp at this
        omega
    · intro t
      by_cases ht : t.val < k
      · simp only [ht, dite_true]
        exact hfull _
      · simp only [ht, dite_false]
        exact (hcopy _).choose_spec
  · -- Step 1: some value leaves the index `N`.
    obtain ⟨a, ha⟩ := Classical.not_forall.1 stay
    obtain ⟨hidx, hne⟩ := Classical.not_imp.1 ha
    by_cases small : (g a).idx < N
    · -- The value has index below `N`, so moving `a` around does not change it.
      refine ⟨g a, fun t => (swap N (N + t.val)).onSrc a, ?_, ?_⟩
      · intro t t' h
        have := congrArg Src.idx h
        rw [idx_onSrc, idx_onSrc, hidx] at this
        simp [swap] at this
        exact Fin.ext this
      · intro t
        rw [hN _ (swap_fixes (Nat.le_refl N) (Nat.le_add_right N _)), swap_onPt]
        have : (swap (n := n) (k := k) N (N + t.val)).perm (g a).idx = (g a).idx :=
          (swap_fixes (Nat.le_refl N) (Nat.le_add_right N _)).1 _ small
        rw [this]
    · -- The value has another index outside the support, so it can be moved alone.
      exfalso
      have h := hN (swap (g a).idx ((g a).idx + 1)) (swap_fixes (by omega) (by omega)) a
      rw [swap_onSrc_of_ne (by omega) (by omega), swap_onPt] at h
      have := congrArg Pt.idx h
      simp [swap] at this

/-- **Theorem 1, summary.** For `k ≥ 2` and `m ≥ 1` the model contains an at-most-`k`-to-one
map `n × A → m × B`, but each of its maps `A → B` has a point with at least
`k + (m - 1) * k / n` preimages. -/
theorem counterexample [NeZero k] (hm : 1 ≤ m) (hk : 2 ≤ k) :
    ∃ F : Fin n × Src n k (extra n m k) → Fin m × Pt n k,
      AtMost k F ∧
      (∀ (π : Symm n k) j a, F (j, π.onSrc a) = ((F (j, a)).1, π.onPt (F (j, a)).2)) ∧
      ∀ g : Src n k (extra n m k) → Pt n k, Supported g → HasFibre (k + extra n m k) g :=
  ⟨f hm (by omega), f_atMost hm _, f_equivariant hm _, no_good_map hk⟩

/-- The statement is not vacuous: the model does contain maps `A → B`, for example the
trivial one that keeps a single copy of `A`. -/
theorem trivial_map_supported [NeZero k] (hm : 1 ≤ m) (hk : 0 < k) (j : Fin n) :
    Supported fun a : Src n k (extra n m k) => (f hm hk (j, a)).2 :=
  ⟨0, fun π _ a => congrArg Prod.snd (f_equivariant hm hk π j a)⟩

/-- For `m = n ≥ 2` there is at least one extra copy. -/
theorem extra_pos (hn : 2 ≤ n) (hk : 2 ≤ k) : 0 < extra n n k := by
  apply Nat.div_pos _ (by omega)
  calc n ≤ (n - 1) * 2 := by omega
    _ ≤ (n - 1) * k := Nat.mul_le_mul_left _ hk

/-- **Question 5.2 of Hu and Shen, inside the model.** For `n, k ≥ 2` the map `f` from
`n × A` to `n × B` is at most `k`-to-one, but no map `A → B` in the model is. -/
theorem question_5_2 [NeZero k] (hn : 2 ≤ n) (hk : 2 ≤ k) :
    AtMost k (f (n := n) (m := n) (k := k) (by omega) (by omega)) ∧
      ∀ g : Src n k (extra n n k) → Pt n k, Supported g → ¬ AtMost k g := by
  refine ⟨f_atMost _ _, fun g hg h => h ?_⟩
  obtain ⟨y, e, inj, hy⟩ := no_good_map hk g hg
  have := extra_pos hn hk
  refine ⟨y, fun t => e ⟨t.val, by omega⟩, fun a b hab => ?_, fun t => hy _⟩
  have := congrArg Fin.val (inj _ _ hab)
  exact Fin.ext this

end ZFDivision
