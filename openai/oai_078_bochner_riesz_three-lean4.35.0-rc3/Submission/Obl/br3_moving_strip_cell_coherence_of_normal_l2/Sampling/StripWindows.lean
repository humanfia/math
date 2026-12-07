-- Adapted from this LOT tree, o016, session x0179, commit f1f3ffc00ce9,
-- Submission/Obl/br3_measurable_oscillatory_of_ren_wang/GeneralJets/StripWindows.lean. Namespace and imports adapted.
import Submission.Obl.br3_moving_strip_cell_coherence_of_normal_l2.Sampling.PairPhaseJets
import Submission.Obl.br3_measurable_endpoint_sampling.WindowBounds

open Set Finset
open scoped ContDiff BigOperators

namespace Submission.Obl.br3_moving_strip_cell_coherence_of_normal_l2.Sampling

open Submission.Obl.br3_restricted_root_packet_bounds.GramDecay.GramPhase (E2 pDeriv)
open Submission.Obl.br3_restricted_root_packet_bounds.GramDecay.Pair
open Submission.Obl.br3_measurable_endpoint_sampling (phaseEnvelope)

/-- Moving an output site by at most K/(lambda*rho) preserves a uniform
amplitude class in rho-rescaled velocity coordinates. This uses the
general pair-phase jet bound from the original partial-Jacobian sequence. -/
theorem exists_uniform_strip_site_window_bounds (A : ℕ → ℝ) (K R D : ℝ)
    (hK : 0 ≤ K) (M : ℕ → ℝ) :
    ∃ B : ℕ → ℝ, ∀ (ζ : E2 → E2 → E2) (Φ : ℝ → E2 → E2 → ℝ)
      (lam c ρ : ℝ) (V X X' u : E2) (ψ : E2 → ℂ),
      ContDiff ℝ ∞ (fun q : E2 × E2 => ζ q.1 q.2) →
      (∀ j q, ‖iteratedFDeriv ℝ j (pDeriv ζ) q‖ ≤ A j) →
      (∀ c ∈ Icc (0 : ℝ) 1, ∀ x v, HasGradientAt (Φ c x) (ζ v (x - c • v)) v) →
      0 ≤ lam → c ∈ Icc (0 : ℝ) 1 → 0 ≤ ρ → ρ ≤ 1 → lam * ρ * ‖X - X'‖ ≤ K →
      ‖u‖ ≤ D → ContDiff ℝ ∞ ψ → (∀ z, ψ z ≠ 0 → ‖z‖ ≤ R) →
      (∀ j z, ‖iteratedFDeriv ℝ j ψ z‖ ≤ M j) →
      ContDiff ℝ ∞ (fun z => Complex.exp (Complex.I *
        (pairPhase Φ lam c ρ V X X' z : ℂ)) * ψ (z + u)) ∧
      tsupport (fun z => Complex.exp (Complex.I *
        (pairPhase Φ lam c ρ V X X' z : ℂ)) * ψ (z + u)) ⊆ Metric.closedBall 0 (R + D) ∧
      ∀ n z, ‖iteratedFDeriv ℝ n (fun z => Complex.exp (Complex.I *
        (pairPhase Φ lam c ρ V X X' z : ℂ)) * ψ (z + u)) z‖ ≤ B n := by
  let H : ℕ → ℝ := fun k => K * |A (k - 1)|
  refine ⟨fun n => ∑ j ∈ range (n + 1), (n.choose j : ℝ) *
    ((j.factorial : ℝ) * phaseEnvelope H j ^ j) * |M (n - j)|, ?_⟩
  intro ζ Φ lam c ρ V X X' u ψ hζ hζD hgrad hlam hc hρ hρ1 hclose hu hψ hψS hψD
  let θ := pairPhase Φ lam c ρ V X X'
  have hθ : ContDiff ℝ ∞ θ := contDiff_pairPhase hζ hc hgrad lam ρ V X X'
  have hθD (j : ℕ) (z : E2) (hj : 1 ≤ j) : ‖iteratedFDeriv ℝ j θ z‖ ≤ H j := by
    cases j with
    | zero => omega
    | succ j =>
      have hb := norm_iteratedFDeriv_pairPhase_le_sequence hζ A hζD hc ⟨hρ, hρ1⟩ hlam hgrad V X X' j z
      change ‖iteratedFDeriv ℝ (j + 1) θ z‖ ≤ _
      calc
        _ ≤ (lam * ρ * ‖X - X'‖) * A j := hb
        _ ≤ (lam * ρ * ‖X - X'‖) * |A j| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
        _ ≤ K * |A j| := mul_le_mul_of_nonneg_right hclose (abs_nonneg _)
        _ = H (j + 1) := by simp only [H, Nat.add_sub_cancel]
  let ψu : E2 → ℂ := fun z => ψ (z + u)
  have hψu : ContDiff ℝ ∞ ψu := hψ.comp (contDiff_id.add contDiff_const)
  have hψuD (j : ℕ) (z : E2) : ‖iteratedFDeriv ℝ j ψu z‖ ≤ M j := by
    dsimp only [ψu]
    rw [iteratedFDeriv_comp_add_right]
    exact hψD j (z + u)
  have hexp : ContDiff ℝ ∞ (fun z => Complex.exp (Complex.I * (θ z : ℂ))) :=
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hθ)).cexp
  refine ⟨hexp.mul hψu, ?_, ?_⟩
  · change closure (Function.support (fun z => Complex.exp (Complex.I * (θ z : ℂ)) * ψ (z + u))) ⊆ _
    apply closure_minimal _ Metric.isClosed_closedBall
    intro z hz
    have hψnz : ψ (z + u) ≠ 0 := (mul_ne_zero_iff.mp hz).2
    rw [Metric.mem_closedBall, dist_zero_right]
    calc
      _ = ‖(z + u) - u‖ := by simp
      _ ≤ ‖z + u‖ + ‖u‖ := norm_sub_le _ _
      _ ≤ R + D := add_le_add (hψS _ hψnz) hu
  · intro n z
    exact Submission.Obl.br3_measurable_endpoint_sampling.norm_iteratedFDeriv_window_le
      hθ hψu H M (fun j z hz hj => hθD j z hj) hψuD n z

end Submission.Obl.br3_moving_strip_cell_coherence_of_normal_l2.Sampling
