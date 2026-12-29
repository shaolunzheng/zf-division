/-!
# Counting preimages

Elementary definitions, stated with explicit injections from `Fin c` so that nothing
beyond core Lean is needed.
-/

namespace ZFDivision

/-- Some point has at least `c` distinct preimages under `g`. -/
def HasFibre {α β : Type} (c : Nat) (g : α → β) : Prop :=
  ∃ y : β, ∃ e : Fin c → α, (∀ s t, e s = e t → s = t) ∧ ∀ t, g (e t) = y

/-- Every point has at most `k` preimages under `f`. -/
def AtMost {α β : Type} (k : Nat) (f : α → β) : Prop :=
  ¬ HasFibre (k + 1) f

/-- Pigeonhole principle: there is no injection from `Fin (k + 1)` to `Fin k`. -/
theorem no_injection : ∀ (k : Nat) (h : Fin (k + 1) → Fin k), ¬ ∀ s t, h s = h t → s = t
  | 0, h, _ => (h 0).elim0
  | k + 1, h, inj => by
    -- Send the value `h (last)` away and close the gap it leaves.
    let p := (h (Fin.last (k + 1))).val
    have hp : ∀ s : Fin (k + 1), (h s.castSucc).val ≠ p := by
      intro s e
      have := inj _ _ (Fin.ext e)
      have := congrArg Fin.val this
      simp at this
      omega
    let h' : Fin (k + 1) → Fin k := fun s =>
      if c : (h s.castSucc).val < p then ⟨(h s.castSucc).val, by
          have := (h (Fin.last (k + 1))).isLt; omega⟩
      else ⟨(h s.castSucc).val - 1, by
          have := (h s.castSucc).isLt; have := hp s; omega⟩
    refine no_injection k h' ?_
    intro s t e
    have hs := hp s
    have ht := hp t
    have e' := congrArg Fin.val e
    have key : (h s.castSucc).val = (h t.castSucc).val := by
      simp only [h'] at e'
      split at e' <;> split at e' <;> simp at e' <;> omega
    have := congrArg Fin.val (inj _ _ (Fin.ext key))
    exact Fin.ext (by simpa using this)

/-- If a code with `k` values separates the points of every fibre, then `f` is at most
`k`-to-one. -/
theorem atMost_of_code {α β : Type} {k : Nat} {f : α → β} (code : α → Fin k)
    (sep : ∀ a b, f a = f b → code a = code b → a = b) : AtMost k f := by
  rintro ⟨y, e, inj, hy⟩
  exact no_injection k (fun t => code (e t))
    fun s t h => inj s t (sep _ _ ((hy s).trans (hy t).symm) h)

end ZFDivision
