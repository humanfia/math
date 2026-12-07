import Submission.P2M.Context_a0176b950bd04b48a4f69c7147108539
import Submission.Theorems.Thm_Geometry_Equichordal_cartesian_homogeneous_affine_source_unique_root
import Submission.Theorems.Thm_Geometry_Equichordal_cartesian_homogeneous_scaling_iff
import Submission.Theorems.Thm_Geometry_Equichordal_signed_cone_output_relation
import Submission.Theorems.Thm_Geometry_Equichordal_cartesian_projective_iff_homogeneous
import Submission.Theorems.Thm_Geometry_Equichordal_complexProjective_homogeneous_coordinates
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
                                                                                        
                                                                          
                                                                    
                                                                             
                                                                                  
                              
                               
                          

open Geometry.Equichordal

theorem _root_.P2M_Sol_2d3e4e03ff6d42b99f63482e8d5da604.solution (b : ℂ) (P : Fin 3 → ℂ) (hP : P ≠ 0) (hZ : P 2 ≠ 0)
    (hD : (P 0 - b * P 2) ^ 2 + P 1 ^ 2 ≠ 0) :
    let D := (P 0 - b * P 2) ^ 2 + P 1 ^ 2
    let V : ℂ → Fin 3 → ℂ := fun r =>
      ![-P 0 * r + P 2 * (P 0 - b * P 2), P 1 * (P 2 - r), r * P 2]
    (∀ r, r ^ 2 = D → ∃ hv : V r ≠ 0,
      CartesianProjectiveRelation b (projectivizeVector 2 P hP)
        (projectivizeVector 2 (V r) hv)) ∧
    (∀ q : CP2, CartesianProjectiveRelation b (projectivizeVector 2 P hP) q ↔
      ∃ r : ℂ, r ^ 2 = D ∧ ∃ hv : V r ≠ 0,
        q = projectivizeVector 2 (V r) hv) := by
  classical
  dsimp only
  let D := (P 0 - b * P 2) ^ 2 + P 1 ^ 2
  let V : ℂ → Fin 3 → ℂ := fun r =>
    ![-P 0 * r + P 2 * (P 0 - b * P 2), P 1 * (P 2 - r), r * P 2]
  have hfirst (r : ℂ) (hr : r ^ 2 = D) : ∃ hv : V r ≠ 0,
      CartesianProjectiveRelation b (projectivizeVector 2 P hP)
        (projectivizeVector 2 (V r) hv) := by
    have hr0 : r ≠ 0 := by intro hz; apply hD; simpa [hz] using hr.symm
    have hv : V r ≠ 0 := by
      intro hh
      have h2 := congrFun hh 2
      exact mul_ne_zero hr0 hZ (by simpa [V] using h2)
    refine ⟨hv, (cartesian_projective_iff_homogeneous b P (V r) hP hv).mpr ?_⟩
    let s : SignedHomogeneousTuple := {x := P 0, y := P 1, z := P 2, radial := r}
    have hs : s.toHomogeneousTriple.toVector = P := by
      funext i
      fin_cases i <;> rfl
    have hV : (signedConeOutput b s).toVector = V r := by
      funext i
      fin_cases i <;> dsimp [signedConeOutput, HomogeneousTriple.toVector, s, V] <;> ring
    simpa only [hs, hV] using signed_cone_output_relation b s hr
  refine ⟨hfirst, ?_⟩
  intro q
  constructor
  · intro hq
    obtain ⟨Q, hQ⟩ := (complexProjective_homogeneous_coordinates 2).2.1 q
    let p : ℂ × ℂ := (P 0 / P 2, P 1 / P 2)
    have hp : p ≠ (b, 0) := by
      intro hh
      have h0 : P 0 = b * P 2 := (div_eq_iff hZ).mp (congrArg Prod.fst hh)
      have h1 : P 1 = 0 := by
        simpa using (div_eq_iff hZ).mp (congrArg Prod.snd hh)
      apply hD
      simp [h0, h1]
    have hscale : P = P 2 • ![p.1, p.2, 1] := by
      funext i
      fin_cases i <;> simp [p, Pi.smul_apply, smul_eq_mul, hZ, mul_div_cancel₀]
    have hrel : CartesianHomogeneousEquationsOn b ![p.1, p.2, 1] Q.val := by
      have hh := (cartesian_projective_iff_homogeneous b P Q.val hP Q.property).mp
        (by simpa only [hQ] using hq)
      apply (cartesian_homogeneous_scaling_iff b ![p.1, p.2, 1] Q.val
        (P 2) 1 hZ one_ne_zero).mp
      simpa only [← hscale, one_smul] using hh
    obtain ⟨z, hz, _⟩ :=
      (cartesian_homogeneous_affine_source_unique_root b p hp Q.val Q.property).2.mp hrel
    have hdisc : affineDiscriminant b p = D / (P 2) ^ 2 := by
      dsimp [affineDiscriminant, p, D]
      field_simp
      <;> ring
    have hr : (P 2 * z.1) ^ 2 = D := by
      rw [mul_pow, hz.1, hdisc]
      field_simp
    have hV : V (P 2 * z.1) = (P 2) ^ 2 • affineProjectiveRootVector b p z.1 := by
      funext i
      fin_cases i <;> dsimp [V, affineProjectiveRootVector, p]
      all_goals field_simp
      all_goals ring
    obtain ⟨hv, _⟩ := hfirst (P 2 * z.1) hr
    have hA : affineProjectiveRootVector b p z.1 ≠ 0 :=
      ((cartesian_homogeneous_affine_source_unique_root b p hp Q.val Q.property).1 z.1).1
    have hAQ := ((complexProjective_homogeneous_coordinates 2).2.2
      (affineProjectiveRootVector b p z.1) Q.val hA Q.property).mpr ⟨z.2, hz.2.1, hz.2.2⟩
    have hAV := ((complexProjective_homogeneous_coordinates 2).2.2
      (affineProjectiveRootVector b p z.1) (V (P 2 * z.1)) hA hv).mpr
        ⟨(P 2) ^ 2, pow_ne_zero _ hZ, hV⟩
    exact ⟨P 2 * z.1, hr, hv, hQ.symm.trans (hAQ.symm.trans hAV)⟩
  · rintro ⟨r, hr, hv, rfl⟩
    exact (hfirst r hr).choose_spec

