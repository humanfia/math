import Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations.NormalSecondAlgebra
import Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations.PlaneDeterminant

namespace Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations

open Submission.Obl.SphereFlow__PoissonSurface__green_identity

lemma metric_normal_determinant_pairing
    (G : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ)
    (hsymm : ∀ a b, G a b = G b a) (X T Z : ℝ × ℝ) (ρ : ℝ)
    (hT : 0 < G T T) (hX : G X X = 1) (hXT : G X T = 0)
    (hρ : ρ * planeDet X T = Real.sqrt (G T T)) :
    ρ * planeDet X Z = G Z T / Real.sqrt (G T T) := by
  let l := Real.sqrt (G T T)
  have hl : l ≠ 0 := (Real.sqrt_pos.mpr hT).ne'
  have hon : IsON G X (l⁻¹ • T) := by
    refine ⟨hX, ?_, ?_⟩
    · simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
      rw [← Real.sq_sqrt hT.le]
      change l⁻¹ * (l⁻¹ * l ^ 2) = 1
      field_simp
    · simp only [map_smul, smul_eq_mul, hXT, mul_zero]
  have he := congrArg (fun Z => planeDet X Z) (hon.expand (by simp) hsymm Z)
  simp only [planeDet, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul, map_smul] at he
  have hdet : planeDet X Z = l⁻¹ ^ 2 * G Z T * planeDet X T := by
    dsimp only [planeDet]
    linear_combination he
  change ρ * planeDet X T = l at hρ
  rw [hdet]
  calc
    ρ * (l⁻¹ ^ 2 * G Z T * planeDet X T) = l⁻¹ ^ 2 * G Z T * l := by
      rw [← hρ]
      ring
    _ = G Z T / l := by field_simp

lemma normal_area_boundary_algebra
    (G : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ)
    (hsymm : ∀ a b, G a b = G b a)
    (C : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))
    (X T W : ℝ × ℝ) (ρ : ℝ)
    (hT : 0 < G T T) (hX : G X X = 1) (hXT : G X T = 0)
    (hρ : ρ * planeDet X T = Real.sqrt (G T T)) :
    (ρ * planeTrace (C X)) * planeDet X T + ρ * planeDet (-C X X) T +
        ρ * planeDet X W =
      (G (C X T) T + G T (C X T) + 2 * G W T) / (2 * Real.sqrt (G T T)) := by
  have ht := planeDet_trace (C X) X T
  have hn : planeDet (-C X X) T = -planeDet (C X X) T := by
    simp only [planeDet, Prod.fst_neg, Prod.snd_neg]
    ring
  rw [hn, hsymm T (C X T)]
  calc
    _ = ρ * planeDet X (W + C X T) := by
      simp only [planeDet, Prod.fst_add, Prod.snd_add] at ht ⊢
      linear_combination -ρ * ht
    _ = G (W + C X T) T / Real.sqrt (G T T) :=
      metric_normal_determinant_pairing G hsymm X T _ ρ hT hX hXT hρ
    _ = _ := by
      simp only [map_add, ContinuousLinearMap.add_apply]
      ring

end Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations
