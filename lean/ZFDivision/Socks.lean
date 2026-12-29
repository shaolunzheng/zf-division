import ZFDivision.Fibres

/-!
# The socks of Theorem 4

Every job `e` has `n` flags. The flag at position `j` of `e` sits at some position of some
bin, and `flag e j` is this pair. Every bin holds a set of socks, indexed by `(ℤ/k) ^ (n - 1)`.
An element of `A` is a job `e` together with a point `r` of `(ℤ/k) ^ n`; it chooses at the
`j`-th bin of `e` the sock whose index is `r` without its `j`-th coordinate. We write
`n = d + 1`.

* `f_atMost`, `f_atLeast`: the map `f : n × A → m × B` is exactly `k`-to-one.
* `f_equivariant`: it commutes with the rotations of the socks.
* `fair_of_symmetric`: a map `A → B` that respects the rotations and has no point with
  `m * k` preimages gives a fair choice.
-/

namespace ZFDivision.Socks

variable {d m k : Nat} {Bin Job : Type}

/-- The `l`-th index different from `j`. -/
def skip (j : Fin (d + 1)) (l : Fin d) : Fin (d + 1) :=
  if l.val < j.val then l.castSucc else l.succ

/-- Delete the `j`-th coordinate. -/
def del {α : Type} (j : Fin (d + 1)) (r : Fin (d + 1) → α) : Fin d → α := fun l => r (skip j l)

/-- Insert `t` as `j`-th coordinate. -/
def ins {α : Type} (j : Fin (d + 1)) (t : α) (w : Fin d → α) : Fin (d + 1) → α := fun i =>
  if h : i.val < j.val then w ⟨i.val, by omega⟩
  else if h' : j.val < i.val then w ⟨i.val - 1, by omega⟩ else t

theorem del_ins {α : Type} (j : Fin (d + 1)) (t : α) (w : Fin d → α) :
    del j (ins j t w) = w := by
  funext l
  by_cases h : l.val < j.val
  · simp [del, skip, ins, h]
  · have h1 : ¬ l.val + 1 < j.val := by omega
    have h2 : j.val < l.val + 1 := by omega
    simp [del, skip, ins, h, h1, h2]

theorem ins_self {α : Type} (j : Fin (d + 1)) (t : α) (w : Fin d → α) : ins j t w j = t := by
  simp [ins]

theorem ext_del {α : Type} {j : Fin (d + 1)} {r r' : Fin (d + 1) → α} (h : del j r = del j r')
    (hj : r j = r' j) : r = r' := by
  funext i
  by_cases h1 : i.val < j.val
  · have := congrFun h ⟨i.val, by omega⟩
    simpa [del, skip, h1] using this
  · by_cases h2 : j.val < i.val
    · have := congrFun h ⟨i.val - 1, by omega⟩
      have h3 : ¬ i.val - 1 < j.val := by omega
      have h4 : (⟨i.val - 1, by omega⟩ : Fin d).succ = i := Fin.ext (by simp; omega)
      simpa [del, skip, h3, h4] using this
    · have : i = j := Fin.ext (by omega)
      rw [this, hj]

/-- The set `B` of all socks. -/
structure Sock (d k : Nat) (Bin : Type) where
  bin : Bin
  idx : Fin d → Fin k

/-- The set `A`. -/
abbrev Src (d k : Nat) (Job : Type) := Job × (Fin (d + 1) → Fin k)

/-- The map `f : n × A → m × B` of Theorem 4. -/
def f (flag : Job → Fin (d + 1) → Fin m × Bin) :
    Fin (d + 1) × Src d k Job → Fin m × Sock d k Bin
  | (j, e, r) => ((flag e j).1, ⟨(flag e j).2, del j r⟩)

/-- Every point has at most `k` preimages, because a flag determines its job and position. -/
theorem f_atMost (flag : Job → Fin (d + 1) → Fin m × Bin)
    (inj : ∀ e j e' j', flag e j = flag e' j' → e = e' ∧ j = j') :
    AtMost k (f (k := k) flag) := by
  refine atMost_of_code (fun a => a.2.2 a.1) ?_
  rintro ⟨j, e, r⟩ ⟨j', e', r'⟩ h c
  simp only [f, Prod.mk.injEq, Sock.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := inj _ _ _ _ (Prod.ext h.1 h.2.1)
  rw [ext_del h.2.2 c]

/-- Every point has at least `k` preimages, because every position of a bin has a flag. -/
theorem f_atLeast (flag : Job → Fin (d + 1) → Fin m × Bin)
    (surj : ∀ p, ∃ e j, flag e j = p) (y : Fin m × Sock d k Bin) :
    ∃ x : Fin k → Fin (d + 1) × Src d k Job,
      (∀ s t, x s = x t → s = t) ∧ ∀ t, f flag (x t) = y := by
  obtain ⟨c, β, w⟩ := y
  obtain ⟨e, j, h⟩ := surj (c, β)
  refine ⟨fun t => (j, e, ins j t w), fun s t hst => ?_, fun t => ?_⟩
  · have := congrFun (congrArg (fun a => a.2.2) hst) j
    simpa [ins_self] using this
  · simp [f, h, del_ins]

/-- `f` commutes with all rotations of the socks. The rotation adds `χ β` to the indices of
the socks in `β`; it acts on `A` if at each job `e` it is given by a point `ρ e`. -/
theorem f_equivariant (flag : Job → Fin (d + 1) → Fin m × Bin) (χ : Bin → Fin d → Fin k)
    (ρ : Job → Fin (d + 1) → Fin k) (compatible : ∀ e j, χ (flag e j).2 = del j (ρ e))
    (j : Fin (d + 1)) (e : Job) (r : Fin (d + 1) → Fin k) :
    f flag (j, e, fun i => r i + ρ e i) =
      ((f flag (j, e, r)).1, ⟨(f flag (j, e, r)).2.bin,
        fun l => (f flag (j, e, r)).2.idx l + χ (f flag (j, e, r)).2.bin l⟩) := by
  simp only [f, compatible]
  rfl

/-- Steps 1 to 3 in the proof of Theorem 4 show that a map in the model has this form at all
but finitely many jobs: all elements of `A` over the job `e` go to the bin at the position
`h e`, and `g` commutes with the rotations. -/
def Symmetric (flag : Job → Fin (d + 1) → Fin m × Bin) (g : Src d k Job → Sock d k Bin)
    (h : Job → Fin (d + 1)) : Prop :=
  ∀ e, ∃ v : Fin d → Fin k, ∀ r, g (e, r) = ⟨(flag e (h e)).2, fun l => v l + del (h e) r l⟩

/-- **Step 4 in the proof of Theorem 4.** If no point has `m * k` preimages under a
symmetric map `g`, then `h` is a fair choice: no bin has all its `m` flags picked. -/
theorem fair_of_symmetric [NeZero k] {flag : Job → Fin (d + 1) → Fin m × Bin}
    {g : Src d k Job → Sock d k Bin} {h : Job → Fin (d + 1)} (sym : Symmetric flag g h)
    (small : ¬ HasFibre (m * k) g) (β : Bin) : ¬ ∀ c : Fin m, ∃ e, flag e (h e) = (c, β) := by
  intro full
  refine small ⟨⟨β, fun _ => 0⟩, ?_⟩
  -- The job that picks position `c`, and the point over it whose picked coordinate is `t`.
  let e : Fin m → Job := fun c => (full c).choose
  have he : ∀ c, flag (e c) (h (e c)) = (c, β) := fun c => (full c).choose_spec
  let v : Fin m → Fin d → Fin k := fun c => (sym (e c)).choose
  have hv : ∀ c r, g (e c, r) = ⟨β, fun l => v c l + del (h (e c)) r l⟩ := by
    intro c r
    rw [(sym (e c)).choose_spec r]
    exact congrArg (fun p => Sock.mk p.2 _) (he c)
  let x : Fin m → Fin k → Src d k Job := fun c t => (e c, ins (h (e c)) t fun l => 0 - v c l)
  have hx : ∀ c t, g (x c t) = ⟨β, fun _ => 0⟩ := by
    intro c t
    simp only [x, hv, del_ins]
    congr 1
    funext l
    grind
  have injx : ∀ c t c' t', x c t = x c' t' → c = c' ∧ t = t' := by
    intro c t c' t' eq
    have h1 : e c = e c' := congrArg Prod.fst eq
    have h2 : c = c' := by
      have := he c
      rw [h1, he c'] at this
      exact (congrArg Prod.fst this).symm
    subst h2
    have := congrFun (congrArg Prod.snd eq) (h (e c))
    exact ⟨rfl, by simpa [x, ins_self] using this⟩
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  refine ⟨fun s => x ⟨s.val / k, (Nat.div_lt_iff_lt_mul hk).2 s.isLt⟩
    ⟨s.val % k, Nat.mod_lt _ hk⟩, fun s t eq => ?_, fun s => hx _ _⟩
  obtain ⟨h1, h2⟩ := injx _ _ _ _ eq
  have h1 : s.val / k = t.val / k := congrArg Fin.val h1
  have h2 : s.val % k = t.val % k := congrArg Fin.val h2
  apply Fin.ext
  rw [← Nat.div_add_mod s.val k, ← Nat.div_add_mod t.val k, h1, h2]

end ZFDivision.Socks
