import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Obl.hs304_local_point_normalization.SupportedHom

open CategoryTheory CategoryTheory.Limits

noncomputable section

variable {R : Type*} [Ring R] {V : Type*} [AddCommGroup V] [Module R V]

/-- A surjective linear coordinate on cocycles whose kernel is precisely
the boundaries identifies actual module homology with its target. -/
def homologyLinearEquivOfCoordinate (L : CochainComplex (ModuleCat R) ℤ) (q : ℤ)
    (c : (L.d q (q + 1)).hom.ker →ₗ[R] V) (hc : Function.Surjective c)
    (hex : ∀ s, c s = 0 ↔ ∃ t : L.X (q - 1), L.d (q - 1) q t = s.val) :
    L.homology q ≃ₗ[R] V := by
  let S := L.sc' (q - 1) q (q + 1)
  have hker : LinearMap.ker c = LinearMap.range S.moduleCatToCycles := by
    ext s
    change c s = 0 ↔ ∃ t, S.moduleCatToCycles t = s
    rw [hex s]
    constructor
    · rintro ⟨t, ht⟩
      exact ⟨t, Subtype.ext ht⟩
    · rintro ⟨t, ht⟩
      exact ⟨t, congrArg Subtype.val ht⟩
  let e : S.moduleCatLeftHomologyData.H ≃ₗ[R] V :=
    (Submodule.quotEquivOfEq _ _ hker.symm).trans (c.quotKerEquivOfSurjective hc)
  exact (L.homologyIsoSc' (q - 1) q (q + 1) (by simp) (by simp)).toLinearEquiv.trans
    (S.moduleCatHomologyIso.toLinearEquiv.trans e)

end

end Submission.Obl.hs304_local_point_normalization.SupportedHom
