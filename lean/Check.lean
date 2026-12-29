import ZFDivision

/-! Run `lake env lean Check.lean` to see the main statements and the axioms they use. -/

open ZFDivision

#check @f_atMost
#check @f_equivariant
#check @no_good_map
#check @question_5_2

#print axioms counterexample
#print axioms question_5_2
#print axioms trivial_map_supported
