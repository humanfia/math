import Submission.P2M.Context_593ff9fc6d744759b2394ec73c69195b
import Submission.Definitions.Def_Geometry_Equichordal_FanEndpointProducts
import Submission.Theorems.Thm_Geometry_Equichordal_boundaryFanSeed_principal_invariance
import Submission.Theorems.Thm_Geometry_Equichordal_fanPredecessor_projective_complete_fiber
import Submission.Theorems.Thm_Geometry_Equichordal_fanPredecessor_projective_reflected_complete_fiber
import Submission.Theorems.Thm_Geometry_Equichordal_cartesian_projective_affine_chart
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic
                                                               
                                                                             
                                                                                 
                                                                                           
                                                                          
                                            
                                   
                     

open Geometry.Equichordal Metric Set Filter Topology

private theorem extend_history (b : ℂ) (N : ℕ)
    (H : CartesianProjectiveHistory b N) (p q : CP2)
    (hp : CartesianProjectiveRelation b p (H.val 0))
    (hq : CartesianProjectiveRelation b (H.val (Fin.last N)) q) :
    ∃ G : CartesianProjectiveHistory b (N + 1 + 1),
      G.val 0 = p ∧ G.val (Fin.last (N + 1 + 1)) = q := by
  let F : CartesianProjectiveHistory b (N + 1) :=
    ⟨Fin.cons p H.val, by
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using hp
      · simpa only [Fin.castSucc_succ, Fin.cons_succ] using H.property j⟩
  refine ⟨⟨Fin.snoc F.val q, ?_⟩, ?_, ?_⟩
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa [F] using hq
    · simpa only [Fin.succ_castSucc, Fin.snoc_castSucc] using F.property j
  · simp [F]
  · simp

theorem _root_.P2M_Sol_220fcee9f787458c95bd936b0fbdf2db.solution (cfg : GeneralizedConfig) (D : BoundaryFanData cfg) :
    ∃ r : ℝ, 0 < r ∧ r < D.r ∧
      ∀ (N : ℕ) (A B : List Bool) (z t : ℂ)
        (H : CartesianProjectiveHistory (cfg.b : ℂ) N),
        ‖z‖ < r → ‖t‖ < r →
        H.val 0 = affineToCP2 (-boundaryFanPhase D A z) →
        H.val (Fin.last N) = affineToCP2 (boundaryFanPhase D B t) →
        ∀ k : ℕ, ∃ G : CartesianProjectiveHistory (cfg.b : ℂ) (N + 2 * k),
          G.val 0 = affineToCP2
            (-boundaryFanPhase D (A.drop k) ((D.B.μ : ℂ) ^ k * z)) ∧
          G.val (Fin.last (N + 2 * k)) = affineToCP2
            (boundaryFanPhase D (B.drop k) ((D.B.μ : ℂ) ^ k * t)) ∧
          ((D.B.μ : ℂ) ^ k * z) * ((D.B.μ : ℂ) ^ k * t) /
              (D.B.μ : ℂ) ^ (N + 2 * k) = z * t / (D.B.μ : ℂ) ^ N := by
  obtain ⟨δ, hδ, _, hprincipal⟩ := boundaryFanSeed_principal_invariance
    (frontier cfg.K) cfg.b cfg.b_pos cfg.b_lt_half D.B
  let r := min δ D.r / 2
  have hr : 0 < r := half_pos (lt_min hδ D.r_pos)
  have hrδ : r < δ := (half_lt_self (lt_min hδ D.r_pos)).trans_le (min_le_left _ _)
  have hrD : r < D.r := (half_lt_self (lt_min hδ D.r_pos)).trans_le (min_le_right _ _)
  let μ := D.B.μ
  have hμ : 0 < μ := D.B.μ_mem.1
  have hμ1 : μ < 1 := D.B.μ_mem.2
  have hμc : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ.ne'
  have hnormμ : ‖(μ : ℂ)‖ = μ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hμ]
  have hstep (w : List Bool) (z : ℂ) (hz : ‖z‖ < r) :
      CartesianProjectiveRelation (cfg.b : ℂ)
        (affineToCP2 (boundaryFanPhase D w z))
        (affineToCP2 (boundaryFanPhase D w.tail ((μ : ℂ) * z))) ∧
      CartesianProjectiveRelation (cfg.b : ℂ)
        (affineToCP2 (-boundaryFanPhase D w.tail ((μ : ℂ) * z)))
        (affineToCP2 (-boundaryFanPhase D w z)) := by
    let Ψ := fanWordCurve (cfg.b : ℂ) μ (boundaryFanSeed D.B)
    have hdom := ((D.all_words w.tail).2.2.2 false z (hz.trans hrD)).1
    let a := w.headD false
    have heq : fanPredecessor (cfg.b : ℂ) a (Ψ w.tail ((μ : ℂ) * z)) = Ψ w z := by
      cases w with
      | nil => exact hprincipal z (by simpa using hz.trans hrδ)
      | cons a w => rfl
    have hf := (fanPredecessor_projective_complete_fiber (cfg.b : ℂ) _ hdom).1 a
    have hb : CartesianProjectiveRelation (cfg.b : ℂ)
        (affineToCP2 (-semiProjectivePoint (cfg.b : ℂ)
          (Ψ w.tail ((μ : ℂ) * z)).1 (Ψ w.tail ((μ : ℂ) * z)).2))
        (affineToCP2 (-semiProjectivePoint (cfg.b : ℂ)
          (fanPredecessor (cfg.b : ℂ) a (Ψ w.tail ((μ : ℂ) * z))).1
          (fanPredecessor (cfg.b : ℂ) a (Ψ w.tail ((μ : ℂ) * z))).2)) := by
      apply (fanPredecessor_projective_reflected_complete_fiber (cfg.b : ℂ) _ hdom _).mpr
      refine ⟨a, rfl, ?_⟩
      intro a' ha'
      apply (fanPredecessor_projective_complete_fiber (cfg.b : ℂ) _ hdom).2.1
      exact (congrArg affineToCP2 (neg_inj.mp
        ((cartesian_projective_affine_chart (cfg.b : ℂ)).1.injective ha'))).symm
    refine ⟨?_, ?_⟩
    · change CartesianProjectiveRelation (cfg.b : ℂ)
        (affineToCP2 (semiProjectivePoint (cfg.b : ℂ) (Ψ w z).1 (Ψ w z).2)) _
      rw [← heq]
      exact hf
    · rw [heq] at hb
      exact hb
  refine ⟨r, hr, hrD, ?_⟩
  intro N A B z t H hz ht hstart hend k
  have hnorm (k : ℕ) (w : ℂ) : ‖(μ : ℂ) ^ k * w‖ = μ ^ k * ‖w‖ := by
    rw [norm_mul, norm_pow, hnormμ]
  have hsmall (k : ℕ) (w : ℂ) (hw : ‖w‖ < r) : ‖(μ : ℂ) ^ k * w‖ < r := by
    rw [hnorm]
    exact (mul_le_of_le_one_left (norm_nonneg w) (pow_le_one₀ hμ.le hμ1.le)).trans_lt hw
  have hprod (k : ℕ) :
      ((μ : ℂ) ^ k * z) * ((μ : ℂ) ^ k * t) /
        (μ : ℂ) ^ (N + 2 * k) = z * t / (μ : ℂ) ^ N := by
    rw [pow_add, mul_comm 2 k, pow_mul]
    field_simp
    <;> ring
  induction k with
  | zero =>
      refine ⟨H, ?_, ?_, hprod 0⟩
      · simpa using hstart
      · simpa using hend
  | succ k ih =>
      obtain ⟨G, hGs, hGe, _⟩ := ih
      obtain ⟨F, hFs, hFe⟩ := extend_history (cfg.b : ℂ) (N + 2 * k) G
        (affineToCP2 (-boundaryFanPhase D (A.drop k).tail
          ((μ : ℂ) * ((μ : ℂ) ^ k * z))))
        (affineToCP2 (boundaryFanPhase D (B.drop k).tail
          ((μ : ℂ) * ((μ : ℂ) ^ k * t))))
        (by rw [hGs]; exact (hstep (A.drop k) _ (hsmall k z hz)).2)
        (by rw [hGe]; exact (hstep (B.drop k) _ (hsmall k t ht)).1)
      have hlen : N + 2 * (k + 1) = N + 2 * k + 1 + 1 := by omega
      have hpc := hprod (k + 1)
      rw [hlen] at hpc ⊢
      refine ⟨F, ?_, ?_, hpc⟩
      · simpa [μ, pow_succ, mul_assoc, mul_left_comm] using hFs
      · simpa [μ, pow_succ, mul_assoc, mul_left_comm] using hFe

