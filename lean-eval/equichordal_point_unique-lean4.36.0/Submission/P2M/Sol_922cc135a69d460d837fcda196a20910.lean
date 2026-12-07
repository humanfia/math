import Submission.P2M.Context_905bd9754873452ab45900e07fcda3e5
import Submission.Theorems.Thm_Geometry_Equichordal_boundaryFanData_core_principal_history_extension
import Mathlib.Data.Set.Countable
                                                                                         
                                 

open Geometry.Equichordal Metric Set Filter Topology

theorem _root_.P2M_Sol_922cc135a69d460d837fcda196a20910.solution (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (R : ℝ) (hR : 0 < R) :
    ∃ r : ℝ, 0 < r ∧ r < R ∧ r < D.r ∧
      ∀ (N : ℕ) (u v : List Bool) (κ : ℂ),
        (¬ {z : ℂ | ‖z‖ < r ∧ ‖κ / z‖ < r ∧
          ∃ H : CartesianProjectiveHistory (cfg.b : ℂ) N,
            H.val 0 = affineToCP2 (-boundaryFanPhase D u z) ∧
            H.val (Fin.last N) = affineToCP2 (boundaryFanPhase D v (κ / z))}.Countable) →
        ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
          ¬ {z : ℂ | ‖z‖ < R ∧ ‖(D.B.μ : ℂ)^(2*k) * κ / z‖ < R ∧
            ∃ H : CartesianProjectiveHistory (cfg.b : ℂ) (N + 2*k),
              H.val 0 = affineToCP2 (-boundaryFanPhase D [] z) ∧
              H.val (Fin.last (N + 2*k)) =
                affineToCP2 (boundaryFanPhase D [] ((D.B.μ : ℂ)^(2*k) * κ / z))}.Countable := by
  classical
  obtain ⟨r, hr, hrR, hrD, _, hprincipal⟩ :=
    boundaryFanData_core_principal_history_extension cfg D R hR
  refine ⟨r, hr, hrR, hrD, ?_⟩
  intro N u v κ hunc
  refine ⟨max (fanWordCore u).length (fanWordCore v).length, ?_⟩
  intro k hk hcount
  let C : Set ℂ := {z | ‖z‖ < r ∧ ‖κ / z‖ < r ∧
    ∃ H : CartesianProjectiveHistory (cfg.b : ℂ) N,
      H.val 0 = affineToCP2 (-boundaryFanPhase D u z) ∧
      H.val (Fin.last N) = affineToCP2 (boundaryFanPhase D v (κ / z))}
  have hμ : (D.B.μ : ℂ) ≠ 0 := by exact_mod_cast D.B.μ_mem.1.ne'
  have hm : (D.B.μ : ℂ)^k ≠ 0 := pow_ne_zero k hμ
  have hnorm (z : ℂ) : ‖(D.B.μ : ℂ)^k * z‖ ≤ ‖z‖ := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos D.B.μ_mem.1]
    exact mul_le_of_le_one_left (norm_nonneg z)
      (pow_le_one₀ D.B.μ_mem.1.le D.B.μ_mem.2.le)
  have heq (z : ℂ) : (D.B.μ : ℂ)^(2*k) * κ / ((D.B.μ : ℂ)^k * z) =
      (D.B.μ : ℂ)^k * (κ / z) := by
    rw [show 2*k = k+k by omega, pow_add]
    by_cases hz : z = 0
    · simp [hz]
    · field_simp
  apply hunc
  apply countable_of_injective_of_countable_image
    (show InjOn (fun z : ℂ => (D.B.μ : ℂ)^k * z) C from
      fun _ _ _ _ h => mul_left_cancel₀ hm h)
  apply hcount.mono
  rintro z ⟨w, hw, rfl⟩
  obtain ⟨hw0, hwt, H, hH0, hHt⟩ := hw
  obtain ⟨G, hG0, hGt, _⟩ := hprincipal N u v w (κ / w) H hw0 hwt hH0 hHt k
    ((le_max_left _ _).trans hk) ((le_max_right _ _).trans hk)
  refine ⟨((hnorm w).trans_lt hw0).trans hrR, ?_, G, hG0, ?_⟩
  · rw [heq]
    exact ((hnorm (κ / w)).trans_lt hwt).trans hrR
  · simpa only [heq] using hGt

