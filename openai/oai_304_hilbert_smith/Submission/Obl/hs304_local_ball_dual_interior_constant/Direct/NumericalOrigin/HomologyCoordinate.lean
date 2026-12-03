-- Adapted from this LOT tree, obligation o181, session x0840, commit 71d1ec6dda1fe4ad4add4fc5f94e1ed4c35d99a3,
-- Submission/Obl/hs304_local_point_ball_models/NumericalOrigin/HomologyCoordinate.lean. Original source credits are retained below.
-- Adapted from this LOT tree, obligation o225, session x0880, commit f239a3257911, Submission/Obl/hs304_euclidean_origin_costalk/HomologyCoordinate.lean.
import Mathlib

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_ball_dual_interior_constant.Direct.NumericalOrigin

open CategoryTheory CategoryTheory.Limits

noncomputable section

/-- A surjective coordinate on cocycles whose kernel is exactly the boundaries
identifies the actual module-category cohomology with its coordinate module. -/
def homologyEquivOfCoordinate
    (K : CochainComplex (ModuleCat.{0} ℝ) ℤ) (r : ℤ)
    (coord : LinearMap.ker (K.d r (r + 1)).hom →ₗ[ℝ] ℝ)
    (hsurj : Function.Surjective coord)
    (hker : ∀ s : LinearMap.ker (K.d r (r + 1)).hom,
      coord s = 0 ↔ ∃ t : K.X (r - 1), K.d (r - 1) r t = s.val) :
    K.homology r ≃ₗ[ℝ] ℝ := by
  let S := K.sc' (r - 1) r (r + 1)
  have h : S.moduleCatToCycles.range = coord.ker := by
    ext s
    change (∃ t, S.moduleCatToCycles t = s) ↔ coord s = 0
    rw [hker]
    constructor
    · rintro ⟨t, ht⟩
      exact ⟨t, congrArg Subtype.val ht⟩
    · rintro ⟨t, ht⟩
      exact ⟨t, Subtype.ext ht⟩
  exact ((K.homologyIsoSc' (r - 1) r (r + 1) (by simp) (by simp)) ≪≫
      S.moduleCatHomologyIso).toLinearEquiv ≪≫ₗ
    Submodule.quotEquivOfEq _ _ h ≪≫ₗ coord.quotKerEquivOfSurjective hsurj

/-- The raw existence of supported primitives suffices to kill actual cohomology. -/
theorem homology_isZero_of_primitives
    (K : CochainComplex (ModuleCat.{0} ℝ) ℤ) (r : ℤ)
    (h : ∀ s : K.X r, K.d r (r + 1) s = 0 →
      ∃ t : K.X (r - 1), K.d (r - 1) r t = s) :
    IsZero (K.homology r) := by
  rw [← HomologicalComplex.exactAt_iff_isZero_homology]
  rw [K.exactAt_iff' (r - 1) r (r + 1) (by simp) (by simp)]
  exact (K.sc' (r - 1) r (r + 1)).moduleCat_exact_iff.mpr h

end
end Submission.Obl.hs304_local_ball_dual_interior_constant.Direct.NumericalOrigin
