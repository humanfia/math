import Submission.Obl.dsol_m_cw_extension_from_finite.DegreeZeroContinuity
import Submission.Obl.dsol_m_cw_extension_from_finite.DimensionShift
import Submission.Obl.dsol_m_cw_extension_from_finite.FreeCoproductAcyclic
import Submission.Obl.dsol_m_cw_extension_from_finite.FinitaryCover

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

noncomputable section

namespace Submission.Obl.dsol_m_cw_extension_from_finite

open CategoryTheory Limits LightCondensed.Solid

/-- Homology of derived solidification on heart inputs commutes with small filtered colimits. -/
theorem solidifiedSingleHomology_preservesFilteredColimits
    (D : DLightCondAb ⥤ DSolid) (adj : D ⊣ derivedInclusion) (k : ℤ) :
    PreservesFilteredColimitsOfSize.{0,0}
      ((DerivedCategory.singleFunctor LightCondAb 0) ⋙ D ⋙ derivedInclusion ⋙
        DerivedCategory.homologyFunctor LightCondAb k) := by
  by_cases hk : 0 < k
  · have := solidifiedSingleHomology_preservesColimits_positive D adj k hk
    infer_instance
  · let _ : D.CommShift ℤ := adj.leftAdjointCommShift ℤ
    have : adj.CommShift ℤ := adj.commShift_of_rightAdjoint ℤ
    have : D.IsTriangulated := adj.isTriangulated_leftAdjoint
    have (M : LightCondAb) : Epi (smallFreeCoverπ.app M) := smallFreeCoverπ_epi M
    have := smallFreeCover_preservesFilteredColimits
    have := smallFreeRelations_preservesFilteredColimits
    have h0 : PreservesFilteredColimitsOfSize.{0,0}
        (transformedHomology (D ⋙ derivedInclusion) 0) := by
      have := solidifiedSingleHomology_preservesColimits_zero D adj
      exact inferInstanceAs (PreservesFilteredColimitsOfSize.{0,0}
        ((DerivedCategory.singleFunctor LightCondAb 0) ⋙ D ⋙ derivedInclusion ⋙
          DerivedCategory.homologyFunctor LightCondAb 0))
    have hR (n : ℕ) (M : LightCondAb) :
        IsZero ((transformedHomology (D ⋙ derivedInclusion)
          (-((n + 1 : ℕ) : ℤ))).obj (smallFreeCover.obj M)) :=
      isZero_solidifiedFreeCoproduct_homology D adj
        (smallFreeCover_freeCoproduct M) _ (by omega)
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -k by omega)
    have he : k = -(n : ℤ) := by omega
    rw [he]
    exact transformedHomology_preservesFilteredColimits_nonpositive
      (D ⋙ derivedInclusion) smallFreeCoverπ h0 hR n

end Submission.Obl.dsol_m_cw_extension_from_finite
