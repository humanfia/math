import Mathlib

noncomputable section

open Function

namespace Submission.Helpers

def intToZMultiples (T : ℝ) : ℤ →+ AddSubgroup.zmultiples T where
  toFun n := ⟨n • T, AddSubgroup.zsmul_mem_zmultiples T n⟩
  map_zero' := by ext; simp
  map_add' n m := by ext; simp [add_mul]

noncomputable def zMultiplesEquivInt (T : ℝ) (hT : T ≠ 0) :
    AddSubgroup.zmultiples T ≃+ ℤ :=
  (AddEquiv.ofBijective (intToZMultiples T) <| by
    constructor
    · intro n m h
      have h' := congr_arg Subtype.val h
      simp only [intToZMultiples, zsmul_eq_mul] at h'
      exact_mod_cast mul_right_cancel₀ hT h'
    · intro x
      obtain ⟨n, hn⟩ := x.2
      exact ⟨n, Subtype.ext hn⟩).symm

end Submission.Helpers

end
