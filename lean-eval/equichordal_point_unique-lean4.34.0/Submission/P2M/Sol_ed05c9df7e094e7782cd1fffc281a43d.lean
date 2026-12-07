import Submission.P2M.Context_4ff4f481ba484bc0acbe43efdf635c44
import Submission.Theorems.Thm_Geometry_Equichordal_boundaryHorizontalConstantProductSpectrum_countable
import Submission.Theorems.Thm_Geometry_Equichordal_boundaryFanData_uncountable_principal_reciprocal_incidence
import Submission.Theorems.Thm_Geometry_Equichordal_boundaryFanData_uncountable_principal_horizontal_incidence
import Mathlib.Tactic.FieldSimp
                                                                                            
                                                                                                   
                                                                                                   
                               

open Geometry.Equichordal Set Metric Filter Topology Function
open scoped Manifold ContDiff

theorem _root_.P2M_Sol_ed05c9df7e094e7782cd1fffc281a43d.solution (cfg : GeneralizedConfig) (D : BoundaryFanData cfg) :
    ∃ (r : ℝ) (E : Set ℂ), 0 < r ∧ r < D.r ∧ E.Countable ∧ 0 ∈ E ∧
      ∀ (N : ℕ) (a : ℝ) (U V : List Bool) (c : ℂ),
        a ∈ fanCharacteristicSet cfg.b → a ≠ 0 → c ≠ 0 →
        (¬ {z : ℂ | ‖z‖ < r ∧ ‖(D.B.μ : ℂ)^N * (a : ℂ) * c / z‖ < r ∧
          ∃ H : CartesianProjectiveHistory (cfg.b : ℂ) N,
            H.val 0 = affineToCP2 (-boundaryFanPhase D U z) ∧
            H.val (Fin.last N) = affineToCP2
              (boundaryFanPhase D V ((D.B.μ : ℂ)^N * (a : ℂ) * c / z))}.Countable) → c ∈ E := by
  obtain ⟨_, E, hEcount, hE0, hE⟩ := boundaryHorizontalConstantProductSpectrum_countable cfg D
  obtain ⟨r, hr, _, hrD, hprincipal⟩ :=
    boundaryFanData_uncountable_principal_reciprocal_incidence cfg D D.r D.r_pos
  refine ⟨r, E, hr, hrD, hEcount, hE0, ?_⟩
  intro N a U V c ha ha0 hc0 hunc
  let κ : ℂ := (D.B.μ : ℂ)^N * (a : ℂ) * c
  obtain ⟨k, hk⟩ := hprincipal N U V κ hunc
  have hμ : (D.B.μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr D.B.μ_mem.1.ne'
  have hκ : (D.B.μ : ℂ)^(2*k) * κ ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hμ)
      (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hμ) (Complex.ofReal_ne_zero.mpr ha0)) hc0)
  have hhor := boundaryFanData_uncountable_principal_horizontal_incidence cfg D (N + 2*k)
    ((D.B.μ : ℂ)^(2*k) * κ) hκ (hk k le_rfl)
  let K : Set ℂ := {z : ℂ | ∃ (hz : z ∈ ball (0 : ℂ) D.r)
      (ht : ((D.B.μ : ℂ)^(2*k) * κ) / z ∈ ball (0 : ℂ) D.r),
    (⟨z, hz⟩, ⟨((D.B.μ : ℂ)^(2*k) * κ) / z, ht⟩) ∈
      boundaryHorizontalEndpointMatches D (N + 2*k)}
  have hK : ¬ (K \ {0}).Countable := by
    intro hcount
    apply hhor
    apply (hcount.union (countable_singleton 0)).mono
    intro z hz
    by_cases hz0 : z = 0
    · exact Or.inr hz0
    · exact Or.inl ⟨hz, hz0⟩
  apply hE (N + 2*k) c a (K \ {0}) ha ha0 hK
  intro z hz
  obtain ⟨hzD, htD, hmatch⟩ := hz.1
  refine ⟨(⟨z, hzD⟩, ⟨((D.B.μ : ℂ)^(2*k) * κ) / z, htD⟩), hmatch, rfl, ?_⟩
  have hz0 : z ≠ 0 := hz.2
  change z * (((D.B.μ : ℂ)^(2*k) * κ) / z) / (D.B.μ : ℂ)^(N + 2*k) = _
  dsimp only [κ]
  rw [pow_add]
  field_simp [hμ, hz0]
  <;> ring

