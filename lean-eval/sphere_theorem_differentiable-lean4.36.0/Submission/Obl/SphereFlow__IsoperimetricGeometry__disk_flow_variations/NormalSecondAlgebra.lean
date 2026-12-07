import Submission.Obl.SphereFlow__PoissonSurface__green_identity.LinAlg

namespace Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations

open Submission.Obl.SphereFlow__PoissonSurface__green_identity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- In a plane, vectors orthogonal to the same unit vector are collinear. -/
theorem metric_tangential_square
    (G : E →L[ℝ] E →L[ℝ] ℝ) (hdim : Module.finrank ℝ E = 2)
    (hsymm : ∀ a b, G a b = G b a) (T V W : E)
    (hT : 0 < G T T) (hV : G V V = 1) (hTV : G T V = 0) (hWV : G W V = 0) :
    G W W * G T T = (G W T) ^ 2 := by
  let l := Real.sqrt (G T T)
  have hl : l ≠ 0 := (Real.sqrt_pos.mpr hT).ne'
  have hl2 : l ^ 2 = G T T := Real.sq_sqrt hT.le
  have hon : IsON G V (l⁻¹ • T) := by
    refine ⟨hV, ?_, ?_⟩
    · simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
      rw [← hl2]
      field_simp
    · simp only [map_smul, smul_eq_mul, hsymm V T, hTV, mul_zero]
  have he := congrArg (G W) (hon.expand hdim hsymm W)
  simp only [map_add, map_smul, smul_eq_mul, hWV, zero_mul, zero_add] at he
  calc
    G W W * G T T = ((l⁻¹ * G W T) * (l⁻¹ * G W T)) * l ^ 2 := by rw [he, hl2]
    _ = (G W T) ^ 2 := by field_simp

end Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations
