import Submission.P2M.Context_49d4719f3c8743fd829577db99f795bc
import Submission.Definitions.Def_Geometry_Equichordal_AffineAnalyticCoordinates
import Submission.Theorems.Thm_Geometry_Equichordal_cartesian_affine_iff_unique_parameters
import Mathlib.Tactic
                                                                     
                                                                               
                     

open Geometry.Equichordal

private lemma direction_circle (t : ℂ) (ht : t ≠ 0) :
    (complexCircleDirection t).1 ^ 2 + (complexCircleDirection t).2 ^ 2 = 1 := by
  dsimp [complexCircleDirection]
  field_simp [ht, Complex.I_ne_zero]
  ring_nf
  rw [Complex.I_sq]
  ring

private lemma direction_recover (t : ℂ) :
    (complexCircleDirection t).1 + Complex.I * (complexCircleDirection t).2 = t := by
  dsimp [complexCircleDirection]
  simp only [div_eq_mul_inv, mul_inv_rev, Complex.inv_I]
  ring_nf
  rw [Complex.I_sq]
  ring

private lemma inverse_left (b : ℂ) (z : ℂ × ℂ) (hz : z.2 ≠ 0) :
    affineParameterInverse b (affineParameterMap b z) = z := by
  have hc := direction_circle z.2 hz
  have ht := direction_recover z.2
  apply Prod.ext
  · dsimp [affineParameterInverse, affineParameterMap, affineParameterSource,
      affineParameterTarget, signedAffineSource, signedAffineTarget]
    linear_combination z.1 * hc
  · dsimp [affineParameterInverse, affineParameterMap, affineParameterSource,
      affineParameterTarget, signedAffineSource, signedAffineTarget]
    linear_combination ht

theorem _root_.P2M_Sol_260dd94f7d7649cfbf741e31a710ef4e.solution (b : ℂ) :
    (∀ z ∈ affineParameterDomain,
      affineParameterMap b z ∈ affineCartesianSet b ∧
      affineParameterInverse b (affineParameterMap b z) = z) ∧
    (∀ w ∈ affineCartesianSet b,
      affineParameterInverse b w ∈ affineParameterDomain ∧
      affineParameterMap b (affineParameterInverse b w) = w) := by
  constructor
  · intro z hz
    refine ⟨?_, inverse_left b z hz⟩
    exact (cartesian_affine_iff_unique_parameters b
      (affineParameterSource b z) (affineParameterTarget b z)).mpr
      ⟨(z.1, Units.mk0 z.2 hz), rfl, fun u hu => by
        apply Prod.ext
        · have h := congrArg (fun w => (affineParameterInverse b w).1) hu
          change (affineParameterInverse b (affineParameterMap b (u.1, u.2))).1 =
            (affineParameterInverse b (affineParameterMap b z)).1 at h
          rw [inverse_left b _ u.2.ne_zero, inverse_left b z hz] at h
          exact h
        · apply Units.ext
          have h := congrArg (fun w => (affineParameterInverse b w).2) hu
          change (affineParameterInverse b (affineParameterMap b (u.1, u.2))).2 =
            (affineParameterInverse b (affineParameterMap b z)).2 at h
          rw [inverse_left b _ u.2.ne_zero, inverse_left b z hz] at h
          exact h⟩
  · intro w hw
    obtain ⟨z, hz, _⟩ := (cartesian_affine_iff_unique_parameters b w.1 w.2).mp hw
    have heq : affineParameterMap b (z.1, z.2) = w := hz
    have hinv : affineParameterInverse b w = (z.1, (z.2 : ℂ)) := by
      rw [← heq, inverse_left b _ z.2.ne_zero]
    rw [hinv]
    exact ⟨z.2.ne_zero, heq⟩

