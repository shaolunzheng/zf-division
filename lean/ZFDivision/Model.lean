import ZFDivision.Fibres

/-!
# The permutation model behind Theorem 1

The atoms are `a(i, j, t)` with `i : Nat`, `j : Fin n` and `t : Fin k`, where `Fin k` is
read as the group `ℤ/k`. A symmetry permutes the indices `i` and rotates each block
`P(i, j) = {a(i, j, t) | t}` separately.

* `Pt n k` is the set `B` of the paper. The point `⟨i, j, w⟩` stands for the function that
  picks the atom `a(i, l, w l)` for every `l ≠ j`. It is an element of `Y(i, j)`.
* `Src n k s` is the set `A = X ∪ (s × Y)`. The element `full i v` stands for the function
  that picks `a(i, l, v l)` for every `l`, an element of `X(i)`.
-/

namespace ZFDivision

/-- The set `B`: partial choices with coordinate `j` missing. -/
structure Pt (n k : Nat) where
  idx : Nat
  gap : Fin n
  val : {l : Fin n // l ≠ gap} → Fin k

/-- The set `A`: all full choices, and `s` copies of `B`. -/
inductive Src (n k s : Nat) where
  | full (i : Nat) (v : Fin n → Fin k)
  | copy (r : Fin s) (b : Pt n k)

/-- An element of the group `G`: a permutation of the indices together with rotations. -/
structure Symm (n k : Nat) where
  perm : Nat → Nat
  inv : Nat → Nat
  left_inv : ∀ i, inv (perm i) = i
  right_inv : ∀ i, perm (inv i) = i
  rot : Nat → Fin n → Fin k

variable {n k s : Nat}

/-- The action of `G` on `B`. -/
def Symm.onPt (π : Symm n k) (b : Pt n k) : Pt n k :=
  ⟨π.perm b.idx, b.gap, fun l => b.val l + π.rot b.idx l⟩

/-- The action of `G` on `A`. -/
def Symm.onSrc (π : Symm n k) : Src n k s → Src n k s
  | .full i v => .full (π.perm i) fun l => v l + π.rot i l
  | .copy r b => .copy r (π.onPt b)

/-- `π` fixes every atom whose index is below `N`. -/
def Symm.FixesBelow [NeZero k] (π : Symm n k) (N : Nat) : Prop :=
  (∀ i, i < N → π.perm i = i) ∧ ∀ i, i < N → ∀ l, π.rot i l = 0

/-- `g` lies in the permutation model: it has a finite support, which we may take to be
the set of all atoms with index below some `N`. -/
def Supported [NeZero k] (g : Src n k s → Pt n k) : Prop :=
  ∃ N, ∀ π : Symm n k, π.FixesBelow N → ∀ a, g (π.onSrc a) = π.onPt (g a)

end ZFDivision
