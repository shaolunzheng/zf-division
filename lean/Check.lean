import ZFDivision

/-! Run `lake env lean Check.lean` to see the main statements and the axioms they use. -/

open ZFDivision

-- Theorem 1
#check @f_atMost
#check @f_equivariant
#check @no_good_map
#check @question_5_2
#print axioms counterexample
#print axioms question_5_2
#print axioms trivial_map_supported

-- Theorem 3, the counting step
#check @Slots.slot_bound
#print axioms Slots.slot_bound

-- Theorem 4: Lemma 6.2, the map f, and Step 4
#check @Game.no_fair_choice
#check @Socks.f_atMost
#check @Socks.f_atLeast
#check @Socks.fair_of_symmetric
#print axioms Game.no_fair_choice
#print axioms Socks.f_atMost
#print axioms Socks.f_atLeast
#print axioms Socks.f_equivariant
#print axioms Socks.fair_of_symmetric
