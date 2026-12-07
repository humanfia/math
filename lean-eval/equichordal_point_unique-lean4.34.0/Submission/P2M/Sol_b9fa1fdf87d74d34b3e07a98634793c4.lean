import Submission.P2M.Context_3050732fc2c144cda8ca547a9b788b68
import Submission.Definitions.Def_Geometry_Equichordal_ProjectiveDivisors
import Submission.Definitions.Def_Geometry_Equichordal_ProjectiveCartesian
import Submission.Theorems.Thm_Geometry_Equichordal_complexProjective_homogeneous_coordinates
import Mathlib.Tactic.FieldSimp
                                                              
                                                               
                                                                                  
                               

open Geometry.Equichordal Set

theorem _root_.P2M_Sol_b9fa1fdf87d74d34b3e07a98634793c4.solution (b : ℂ) (p : CP2) :
    p ∉ cartesianProjectiveExceptionalLocus b ↔
      ∃ z : ℂ × ℂ, p = affineToCP2 z ∧
        (z.1 - b) ^ 2 + z.2 ^ 2 ≠ 0 ∧ (z.1 + b) ^ 2 + z.2 ^ 2 ≠ 0 := by
  let Δ : (Fin 3 → ℂ) → ℂ := fun v =>
    v 2 * ((v 0 - b * v 2) ^ 2 + v 1 ^ 2) * ((v 0 + b * v 2) ^ 2 + v 1 ^ 2)
  have hhom : ∀ (c : ℂ) (v : Fin 3 → ℂ), Δ (c • v) = c ^ 5 * Δ v := by
    intro c v
    simp only [Δ, Pi.smul_apply, smul_eq_mul]
    ring
  have hrep : ∀ (v : Fin 3 → ℂ) (hv : v ≠ 0),
      projectivizeVector 2 v hv ∈ cartesianProjectiveExceptionalLocus b ↔ Δ v = 0 := by
    intro v hv
    constructor
    · rintro ⟨w, hw, heq, hzero⟩
      obtain ⟨c, _, hvc⟩ := (complexProjective_homogeneous_coordinates 2).2.2 w v hw hv |>.mp heq
      change Δ w = 0 at hzero
      rw [hvc, hhom, hzero, mul_zero]
    · intro hz
      exact ⟨v, hv, rfl, hz⟩
  constructor
  · intro hp
    obtain ⟨⟨v, hv⟩, hvp⟩ := (complexProjective_homogeneous_coordinates 2).2.1 p
    have hΔv : Δ v ≠ 0 := by
      intro hzero
      apply hp
      rw [← hvp]
      exact (hrep v hv).mpr hzero
    have hparts : v 2 ≠ 0 ∧ (v 0 - b * v 2) ^ 2 + v 1 ^ 2 ≠ 0 ∧
        (v 0 + b * v 2) ^ 2 + v 1 ^ 2 ≠ 0 := by
      change _ * _ * _ ≠ 0 at hΔv
      exact ⟨(mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hΔv).1).1,
        (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hΔv).1).2, (mul_ne_zero_iff.mp hΔv).2⟩
    let z : ℂ × ℂ := (v 0 / v 2, v 1 / v 2)
    have hw : (![z.1, z.2, 1] : Fin 3 → ℂ) ≠ 0 := by
      intro h
      have ht := congrFun h 2
      simp at ht
    have hscaled : v = v 2 • ![z.1, z.2, 1] := by
      funext j
      fin_cases j <;> simp [z, mul_div_cancel₀ _ hparts.1]
    have hproj : affineToCP2 z = projectivizeVector 2 v hv :=
      ((complexProjective_homogeneous_coordinates 2).2.2 _ _ hw hv).mpr
        ⟨v 2, hparts.1, hscaled⟩
    have hm : (z.1 - b) ^ 2 + z.2 ^ 2 =
        ((v 0 - b * v 2) ^ 2 + v 1 ^ 2) / v 2 ^ 2 := by
      dsimp [z]
      field_simp [hparts.1]
    have hp' : (z.1 + b) ^ 2 + z.2 ^ 2 =
        ((v 0 + b * v 2) ^ 2 + v 1 ^ 2) / v 2 ^ 2 := by
      dsimp [z]
      field_simp [hparts.1]
    refine ⟨z, hvp.symm.trans hproj.symm, ?_, ?_⟩
    · rw [hm]
      exact div_ne_zero hparts.2.1 (pow_ne_zero _ hparts.1)
    · rw [hp']
      exact div_ne_zero hparts.2.2 (pow_ne_zero _ hparts.1)
  · rintro ⟨z, rfl, hm, hp⟩ hbad
    have hw : (![z.1, z.2, 1] : Fin 3 → ℂ) ≠ 0 := by
      intro h
      have ht := congrFun h 2
      simp at ht
    have hz := (hrep ![z.1, z.2, 1] hw).mp hbad
    have hn : Δ ![z.1, z.2, 1] ≠ 0 := by
      simpa [Δ] using mul_ne_zero hm hp
    exact hn hz

