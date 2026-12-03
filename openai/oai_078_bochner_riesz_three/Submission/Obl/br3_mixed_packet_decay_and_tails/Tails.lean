/- Adapted from this LOT tree, o083 session x0307, commit 82e536d,
   Submission/Obl/br3_intermediate_packet_decomposition/Tails.lean. Original attributions are retained below. -/
import Submission.Obl.br3_mixed_packet_decay_and_tails.DecayInterface
import Submission.Obl.br3_mixed_packet_decay_and_tails.ScalarTails
import Submission.Obl.br3_mixed_packet_decay_and_tails.PairingLinearity

open MeasureTheory Set Metric Finset
open scoped ContDiff BigOperators

namespace Submission.Obl.br3_mixed_packet_decay_and_tails.Tails

open DecayInterface RescaledPairing

/-- The finite transport-tail estimate is a consequence of the mixed
entry estimate, colored packing and coefficient energy. -/
theorem tail_bound_of_mixed_decay (hMD : MixedDecay) : TailBound := by
  intro a₀ A R D M B J ha₀ hA hR k
  obtain ⟨C, hC0, hC⟩ := hMD a₀ A R D 4 M B (k + 2) ha₀ hA hR
  let C₁ := C * (1 + a₀⁻¹) ^ (k + 2)
  have hC₁ : 0 ≤ C₁ := by dsimp [C₁]; positivity
  let H := 1 + 3200 * J * C₁ ^ 2 * (16 * (R + 4) + 2) ^ 2
  refine ⟨H, by dsimp [H]; positivity, ?_⟩
  intro lam hlam a₁ σ ζ Φ hσ hPhase s hs n V X η co col hsep hfamily c rho W Y ψ
    hc hsrho hrho1 hW hY hψ F T hT
  obtain ⟨hs0, hs1, hscale⟩ := natural_scale_facts hlam hs
  have hrho0 : 0 < rho := hs0.trans_le hsrho
  have hζ := hPhase.2.1
  have hgrad := hPhase.2.2.2.2.2
  have hdef : ∀ v p u, a₀ * ‖u‖ ^ 2 ≤ σ * inner ℝ (fderiv ℝ (ζ v) p u) u :=
    fun v p u => (hPhase.2.2.2.1 v p u).1
  let a : Fin n → ℂ := fun i => test Φ lam c rho W Y ψ (atom Φ lam s (V i) (X i) (η i))
  have hentry (i : Fin n) : ‖a i‖ ≤ C₁ * (s / rho) *
      ((1 + ‖Y - X i - (c - 1 / 2) • V i‖ / s)⁻¹) ^ (k + 2) := by
    have hm := hC lam hlam a₁ σ ζ Φ hσ hPhase s hs c rho hc hsrho hrho1
      W Y (V i) (X i) 0 ψ (η i) hW hY (hfamily i).2.1 hψ (hfamily i).2.2
    have hm' : ‖a i‖ ≤ C * (s / rho) *
        ((1 + s⁻¹ * ‖ζ (V i) (Y - c • V i) - ζ (V i) (X i - (1 / 2 : ℝ) • V i)‖)⁻¹) ^ (k + 2) := by
      simpa only [a, modAtom_zero, sub_zero] using hm
    have hlow := MixedDecay.gradient_mismatch_ge hζ hσ hdef (1 / 2) c (V i) (X i) Y
    have hlow' : a₀ * (‖Y - X i - (c - 1 / 2) • V i‖ / s) ≤
        s⁻¹ * ‖ζ (V i) (Y - c • V i) - ζ (V i) (X i - (1 / 2 : ℝ) • V i)‖ := by
      calc
        _ = s⁻¹ * (a₀ * ‖MixedPhase.displacement (1 / 2) c (V i) (X i) Y‖) := by
          unfold MixedPhase.displacement
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hlow (inv_nonneg.mpr hs0.le)
    have hkernel := MixedDecay.inverse_kernel_comparison ha₀ (by positivity) (by positivity) hlow' (k + 2)
    calc
      _ ≤ C * (s / rho) *
          ((1 + s⁻¹ * ‖ζ (V i) (Y - c • V i) - ζ (V i) (X i - (1 / 2 : ℝ) • V i)‖)⁻¹) ^ (k + 2) := hm'
      _ ≤ C * (s / rho) * ((1 + a₀⁻¹) ^ (k + 2) *
          ((1 + ‖Y - X i - (c - 1 / 2) • V i‖ / s)⁻¹) ^ (k + 2)) :=
        mul_le_mul_of_nonneg_left hkernel (by positivity)
      _ = _ := by dsimp [C₁]; ring
  have hvel (i : Fin n) (hi : i ∈ F) (hai : a i ≠ 0) : ‖V i - W‖ ≤ (R + 4) * rho := by
    by_contra hbad
    have hfar : 4 * s + R * rho < ‖V i - W‖ := by linarith [lt_of_not_ge hbad]
    apply hai
    dsimp [a]
    rw [test_atom_eq_entry]
    exact entry_zero_of_velocity_far Φ lam (1 / 2) c hs0 hrho0 (V i) (X i) W Y 0 (η i) ψ
      (hfamily i).2.2.2.1 hψ.2.1 hfar
  let E₀ := Real.sqrt (∑ i, ‖co i‖ ^ 2)
  have hE : 0 ≤ E₀ := Real.sqrt_nonneg _
  have hE2 : E₀ ^ 2 = ∑ i, ‖co i‖ ^ 2 := Real.sq_sqrt (sum_nonneg (fun i hi => sq_nonneg _))
  have hco : (∑ i ∈ F, ‖co i‖ ^ 2) ≤ E₀ ^ 2 := by
    rw [hE2]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ F) (fun i hi hnot => sq_nonneg _)
  have hscalar := ScalarTails.sum_tail_le F V X col a co hs0 hsrho
    (by linarith : 0 ≤ R + 4) hC₁
    (abs_le.mpr ⟨by linarith [hc.1], by linarith [hc.2]⟩)
    (by linarith : 1 ≤ T) hE
    (fun i hi j hj hij hcol => hsep i j hij hcol) W Y hvel hco k (fun i hi => hentry i)
  have hfilt : F.filter (fun i => T * s ≤ ‖Y - X i - (c - 1 / 2) • V i‖) =
      F.filter (fun i => T ≤ ‖Y - X i - (c - 1 / 2) • V i‖ / s) := by
    apply filter_congr
    intro i hi
    exact (le_div_iff₀ hs0).symm
  rw [PairingLinearity.test_sum _ (fun i => atom Φ lam s (V i) (X i) (η i)) co Φ lam c rho W Y ψ
    (PairingLinearity.continuous_test_kernel hgrad hc lam rho W Y hψ.1.continuous)
    (fun i hi => PairingLinearity.continuous_atom hgrad lam s (V i) (X i) (hfamily i).2.2.1.continuous)
    (fun i hi => PairingLinearity.hasCompactSupport_atom lam hs0 (V i) (X i) (hfamily i).2.2.2.1), hfilt]
  have hp : T ^ (-((k : ℝ) + 1)) = (T⁻¹) ^ (k + 1) := by
    rw [show (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) by simp,
      Real.rpow_neg (by linarith : 0 ≤ T), Real.rpow_natCast, inv_pow]
  simpa only [hp, H, E₀, a] using hscalar

theorem tail_bound : TailBound := tail_bound_of_mixed_decay DecayInterface.mixed_decay

end Submission.Obl.br3_mixed_packet_decay_and_tails.Tails
