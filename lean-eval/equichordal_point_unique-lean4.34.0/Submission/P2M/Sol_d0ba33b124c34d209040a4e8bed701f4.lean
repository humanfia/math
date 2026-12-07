import Submission.P2M.Context_96ec63f2d0be4e6fb8a39cc9185fc9c0
import Submission.Theorems.Thm_Geometry_Equichordal_fanPredecessor_projective_reflected_complete_fiber
import Submission.Theorems.Thm_Geometry_Equichordal_fanPredecessor_projective_complete_fiber
import Submission.Theorems.Thm_Geometry_Equichordal_boundaryFanData_reflected_separation
import Submission.Theorems.Thm_Geometry_Equichordal_cartesian_projective_affine_chart
import Mathlib.Tactic
                                                                                           
                                                                                 
                                                                             
                                                                          
                     

open Geometry.Equichordal Metric Set

theorem _root_.P2M_Sol_d0ba33b124c34d209040a4e8bed701f4.solution (cfg : GeneralizedConfig) (D : BoundaryFanData cfg) (R : ℝ) (hR : 0 < R) :
    let Ψ := fanWordCurve (cfg.b : ℂ) D.B.μ (boundaryFanSeed D.B)
    let Φ := fun (w : List Bool) (z : ℂ) =>
      semiProjectivePoint (cfg.b : ℂ) (Ψ w z).1 (Ψ w z).2
    ∃ r : ℝ, 0 < r ∧ r < R ∧ r < D.r ∧
      ∀ (N : ℕ) (u v : List Bool) (z t : ℂ)
        (H : CartesianProjectiveHistory (cfg.b : ℂ) N),
        ‖z‖ < r → ‖t‖ < r →
        H.val 0 = affineToCP2 (-Φ u z) →
        H.val (Fin.last N) = affineToCP2 (Φ v t) →
        D.B.μ * r ^ 2 ≤ ‖z * t / (D.B.μ : ℂ) ^ N‖ := by
  dsimp only
  let Ψ := fanWordCurve (cfg.b : ℂ) D.B.μ (boundaryFanSeed D.B)
  let Φ := fun (w : List Bool) (z : ℂ) =>
    semiProjectivePoint (cfg.b : ℂ) (Ψ w z).1 (Ψ w z).2
  let μ := D.B.μ
  have hμ : 0 < μ := D.B.μ_mem.1
  have hμ1 : μ < 1 := D.B.μ_mem.2
  have hμc : (μ : ℂ) ≠ 0 := by exact_mod_cast hμ.ne'
  have hnormμ : ‖(μ : ℂ)‖ = μ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hμ]
  obtain ⟨δ, hδ, hδD, hsep⟩ := boundaryFanData_reflected_separation cfg D
  let r := min δ R / 2
  have hr : 0 < r := by dsimp [r]; positivity
  have hrδ : r < δ := (half_lt_self (lt_min hδ hR)).trans_le (min_le_left _ _)
  have hrR : r < R := (half_lt_self (lt_min hδ hR)).trans_le (min_le_right _ _)
  have hrD : r < D.r := hrδ.trans hδD
  have hseparate (u v : List Bool) (z t : ℂ) (hz : ‖z‖ < r) (ht : ‖t‖ < r) :
      affineToCP2 (-Φ u z) ≠ affineToCP2 (Φ v t) := by
    intro heq
    have hh := hsep v u t z
      ((cartesian_projective_affine_chart (cfg.b : ℂ)).1.injective heq).symm
    exact (not_le_of_gt (max_lt (ht.trans hrδ) (hz.trans hrδ))) hh
  have hbound : ∀ (N : ℕ) (u v : List Bool) (z t : ℂ)
      (H : CartesianProjectiveHistory (cfg.b : ℂ) N),
      ‖z‖ < r → ‖t‖ < r →
      H.val 0 = affineToCP2 (-Φ u z) →
      H.val (Fin.last N) = affineToCP2 (Φ v t) →
      μ ^ (N + 1) * r ^ 2 ≤ ‖z‖ * ‖t‖ := by
    intro N
    induction N with
    | zero =>
        intro u v z t H hz ht hstart hend
        exact False.elim (hseparate u v z t hz ht (hstart.symm.trans hend))
    | succ N ih =>
        intro u v z t H hz ht hstart hend
        by_contra hbad
        have hbad' : ‖z‖ * ‖t‖ < μ ^ (N + 2) * r ^ 2 := lt_of_not_ge hbad
        have hpow : μ ^ (N + 2) * r ^ 2 ≤ (μ * r) ^ 2 := by
          calc
            _ = μ ^ N * (μ * r) ^ 2 := by rw [pow_add]; ring
            _ ≤ 1 * (μ * r) ^ 2 := mul_le_mul_of_nonneg_right
              (pow_le_one₀ hμ.le hμ1.le) (sq_nonneg _)
            _ = _ := one_mul _
        have hsmall : ‖z‖ < μ * r ∨ ‖t‖ < μ * r := by
          by_contra h
          push_neg at h
          have hh := mul_le_mul h.1 h.2 (by positivity : 0 ≤ μ * r) (norm_nonneg z)
          nlinarith
        rcases hsmall with hzsmall | htsmall
        · let Z := z / (μ : ℂ)
          have hZ : ‖Z‖ < r := by
            rw [show ‖Z‖ = ‖z‖ / μ by simp only [Z, norm_div, hnormμ]]
            exact (div_lt_iff₀ hμ).mpr (by simpa only [mul_comm] using hzsmall)
          have hZeq : (μ : ℂ) * Z = z := mul_div_cancel₀ z hμc
          have hznorm : ‖z‖ = μ * ‖Z‖ := by rw [← hZeq, norm_mul, hnormμ]
          have hdomain := ((D.all_words u).2.2.2 false Z (hZ.trans hrD)).1
          have hrel : CartesianProjectiveRelation (cfg.b : ℂ)
              (affineToCP2 (-Φ u ((μ : ℂ) * Z))) (H.val (0 : Fin (N + 1)).succ) := by
            simpa only [hZeq, hstart, Fin.castSucc_zero] using H.property (0 : Fin (N + 1))
          obtain ⟨s, hs, _⟩ :=
            (fanPredecessor_projective_reflected_complete_fiber (cfg.b : ℂ)
              (Ψ u ((μ : ℂ) * Z)) hdomain _).mp hrel
          let G : CartesianProjectiveHistory (cfg.b : ℂ) N :=
            ⟨fun i => H.val i.succ, by
              intro i
              simpa only [Fin.succ_castSucc] using H.property i.succ⟩
          have hGs : G.val 0 = affineToCP2 (-Φ (s :: u) Z) := hs
          have hGe : G.val (Fin.last N) = affineToCP2 (Φ v t) := by
            simpa only [G, Fin.succ_last] using hend
          have hi := ih (s :: u) v Z t G hZ ht hGs hGe
          have hcontr : μ ^ (N + 2) * r ^ 2 ≤ ‖z‖ * ‖t‖ := by
            calc
              _ = μ * (μ ^ (N + 1) * r ^ 2) := by rw [pow_succ]; ring
              _ ≤ μ * (‖Z‖ * ‖t‖) := mul_le_mul_of_nonneg_left hi hμ.le
              _ = _ := by rw [hznorm]; ring
          exact (not_le_of_gt hbad') hcontr
        · let T := t / (μ : ℂ)
          have hT : ‖T‖ < r := by
            rw [show ‖T‖ = ‖t‖ / μ by simp only [T, norm_div, hnormμ]]
            exact (div_lt_iff₀ hμ).mpr (by simpa only [mul_comm] using htsmall)
          have hTeq : (μ : ℂ) * T = t := mul_div_cancel₀ t hμc
          have htnorm : ‖t‖ = μ * ‖T‖ := by rw [← hTeq, norm_mul, hnormμ]
          have hdomain := ((D.all_words v).2.2.2 false T (hT.trans hrD)).1
          have hrel : CartesianProjectiveRelation (cfg.b : ℂ)
              (H.val (Fin.last N).castSucc) (affineToCP2 (Φ v ((μ : ℂ) * T))) := by
            simpa only [hTeq, hend, Fin.succ_last] using H.property (Fin.last N)
          obtain ⟨s, hs, _⟩ :=
            ((fanPredecessor_projective_complete_fiber (cfg.b : ℂ)
              (Ψ v ((μ : ℂ) * T)) hdomain).2.2 _).mp hrel
          let G : CartesianProjectiveHistory (cfg.b : ℂ) N :=
            ⟨fun i => H.val i.castSucc, by
              intro i
              simpa only [Fin.castSucc_succ] using H.property i.castSucc⟩
          have hGs : G.val 0 = affineToCP2 (-Φ u z) := hstart
          have hGe : G.val (Fin.last N) = affineToCP2 (Φ (s :: v) T) := hs
          have hi := ih u (s :: v) z T G hz hT hGs hGe
          have hcontr : μ ^ (N + 2) * r ^ 2 ≤ ‖z‖ * ‖t‖ := by
            calc
              _ = μ * (μ ^ (N + 1) * r ^ 2) := by rw [pow_succ]; ring
              _ ≤ μ * (‖z‖ * ‖T‖) := mul_le_mul_of_nonneg_left hi hμ.le
              _ = _ := by rw [htnorm]; ring
          exact (not_le_of_gt hbad') hcontr
  refine ⟨r, hr, hrR, hrD, ?_⟩
  intro N u v z t H hz ht hstart hend
  have hb := hbound N u v z t H hz ht hstart hend
  change μ * r ^ 2 ≤ ‖z * t / (μ : ℂ) ^ N‖
  rw [norm_div, norm_mul, norm_pow, hnormμ]
  apply (le_div_iff₀ (pow_pos hμ N)).mpr
  calc
    μ * r ^ 2 * μ ^ N = μ ^ (N + 1) * r ^ 2 := by rw [pow_succ]; ring
    _ ≤ ‖z‖ * ‖t‖ := hb

