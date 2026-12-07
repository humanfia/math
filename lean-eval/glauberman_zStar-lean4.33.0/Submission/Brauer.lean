import Mathlib

namespace Submission

def IsTwoRegular {G : Type*} [Group G] (g : G) : Prop :=
  Odd (orderOf g)

@[simp]
theorem isTwoRegular_one {G : Type*} [Group G] : IsTwoRegular (1 : G) := by
  simp [IsTwoRegular, orderOf_one]

@[simp]
theorem isTwoRegular_inv_iff {G : Type*} [Group G] (g : G) :
    IsTwoRegular g⁻¹ ↔ IsTwoRegular g := by
  simp [IsTwoRegular, orderOf_inv]

@[simp]
theorem isTwoRegular_conj_iff {G : Type*} [Group G] (g x : G) :
    IsTwoRegular (g * x * g⁻¹) ↔ IsTwoRegular x := by
  rw [IsTwoRegular, IsTwoRegular, ← (SemiconjBy.conj_mk g x).orderOf_eq g]

abbrev TwoRegularElements (G : Type*) [Group G] :=
  {g : G // IsTwoRegular g}

end Submission
