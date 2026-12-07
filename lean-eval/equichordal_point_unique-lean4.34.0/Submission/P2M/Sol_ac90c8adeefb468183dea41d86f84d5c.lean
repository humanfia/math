import Submission.P2M.Context_fd5ee0e6e5b34f9bb601686b0ca5df46
import Submission.Theorems.Thm_Geometry_Equichordal_boundaryFanData_uncountable_principal_reciprocal_incidence
import Submission.Theorems.Thm_Geometry_Equichordal_boundaryFanData_uncountable_principal_horizontal_incidence
import Submission.Definitions.Def_Geometry_Equichordal_HorizontalConstantProductSpectrum
import Mathlib.Tactic.FieldSimp
                                                                                                   
                                                                                                   
                                                                             
                               

open Geometry.Equichordal Set Metric Filter Topology Function

theorem _root_.P2M_Sol_ac90c8adeefb468183dea41d86f84d5c.solution (cfg : GeneralizedConfig)
    (D : BoundaryFanData cfg) :
    ∃ r : ℝ, 0 < r ∧ r < D.r ∧
      ∀ (N : ℕ) (u v : List Bool) (κ : ℂ), κ ≠ 0 →
        (¬ {z : ℂ | ‖z‖ < r ∧ ‖κ / z‖ < r ∧
          ∃ H : CartesianProjectiveHistory (cfg.b : ℂ) N,
            H.val 0 = affineToCP2 (-boundaryFanPhase D u z) ∧
            H.val (Fin.last N) = affineToCP2 (boundaryFanPhase D v (κ / z))}.Countable) →
        κ / (D.B.μ : ℂ)^N ∈ boundaryHorizontalConstantProductSpectrum D := by
  classical
  obtain ⟨r, hr, hrD, _, hpad⟩ :=
    boundaryFanData_uncountable_principal_reciprocal_incidence cfg D D.r D.r_pos
  refine ⟨r, hr, hrD, ?_⟩
  intro N u v κ hκ hunc
  obtain ⟨k, hk⟩ := hpad N u v κ hunc
  have hμ : (D.B.μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr D.B.μ_mem.1.ne'
  have hhor := boundaryFanData_uncountable_principal_horizontal_incidence cfg D
    (N + 2*k) ((D.B.μ : ℂ)^(2*k) * κ)
    (mul_ne_zero (pow_ne_zero _ hμ) hκ) (hk k le_rfl)
  simp only [boundaryHorizontalConstantProductSpectrum, mem_iUnion, mem_ofPred_eq]
  refine ⟨N + 2*k, ?_⟩
  intro hcnt
  apply hhor
  refine ((countable_singleton (0 : ℂ)).union
    (hcnt.image (fun w => w.1.val))).mono ?_
  intro z hz
  by_cases hz0 : z = 0
  · exact Or.inl hz0
  · obtain ⟨hz, ht, hH⟩ := hz
    refine Or.inr ⟨(⟨z, hz⟩, ⟨(D.B.μ : ℂ)^(2*k) * κ / z, ht⟩), ⟨hH, ?_⟩, rfl⟩
    dsimp
    rw [pow_add]
    field_simp [hμ, hz0]


