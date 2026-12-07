import Submission.Obl.br3_reference_modulation_exterior_square_tail.Basic
import Submission.Obl.br3_reference_modulation_exterior_square_tail.LinearPerturbation
import Submission.Obl.br3_restricted_root_packet_bounds.GramDecay.Packet

/-!
Physical-scale pairing decay from local jets of the relative phase.
This handles the amplitude rescaling, the affine integral substitution
and the exact frequency normalization in the exterior reference tail.
-/

namespace Submission.Obl.br3_reference_modulation_exterior_square_tail

open MeasureTheory
open scoped ContDiff RealInnerProductSpace

private theorem rescaled_jet_le {ψ : Plane → ℂ} (hψ : ContDiff ℝ ∞ ψ)
    {M : ℕ → ℝ} (hM : ∀ k v, ‖iteratedFDeriv ℝ k ψ v‖ ≤ M k)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (V : Plane) (k : ℕ) (z : Plane) :
    ‖iteratedFDeriv ℝ k (fun y => ψ (V + ρ • y)) z‖ ≤ |M k| := by
  have hshift : ContDiff ℝ ∞ (fun y => ψ (V + y)) :=
    hψ.comp (contDiff_const.add contDiff_id)
  have heq : (fun y => ψ (V + ρ • y)) = (fun y => ψ (V + y)) ∘ (fun y => ρ • y) := rfl
  rw [heq]
  change ‖iteratedFDeriv ℝ k (fun y => (fun y => ψ (V + y)) (ρ • y)) z‖ ≤ _
  rw [iteratedFDeriv_comp_const_smul ρ (hshift.of_le (by exact_mod_cast le_top)),
    norm_smul, Real.norm_of_nonneg (pow_nonneg hρ k), iteratedFDeriv_comp_add_left]
  exact (mul_le_mul_of_nonneg_left ((hM k _).trans (le_abs_self _)) (pow_nonneg hρ k)).trans
    (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hρ hρ1))

/-- Bounds for the rescaled product amplitude, uniform over centers and
all scales at most one. -/
theorem rescaled_product_jets {χ : Plane → ℝ} {ψ : Plane → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hψ : ContDiff ℝ ∞ ψ)
    {A M : ℕ → ℝ} (hA : ∀ k z, ‖iteratedFDeriv ℝ k χ z‖ ≤ A k)
    (hM : ∀ k v, ‖iteratedFDeriv ℝ k ψ v‖ ≤ M k)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (V : Plane) (n : ℕ) (z : Plane) :
    ‖iteratedFDeriv ℝ n (fun y => (χ y : ℂ) * ψ (V + ρ • y)) z‖ ≤
      ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * |A i| * |M (n - i)| := by
  have hχC : ContDiff ℝ ∞ (fun y => (χ y : ℂ)) := Complex.ofRealCLM.contDiff.comp hχ
  have hψr : ContDiff ℝ ∞ (fun y => ψ (V + ρ • y)) :=
    hψ.comp (contDiff_const.add (contDiff_id.const_smul ρ))
  have hbχ (i : ℕ) : ‖iteratedFDeriv ℝ i (fun y => (χ y : ℂ)) z‖ ≤ |A i| := by
    have he := Complex.ofRealLI.norm_iteratedFDeriv_comp_left (f := χ) (x := z)
      (i := i) hχ.contDiffAt (by exact_mod_cast le_top)
    calc
      _ = ‖iteratedFDeriv ℝ i χ z‖ := he
      _ ≤ |A i| := (hA i z).trans (le_abs_self _)
  exact (norm_iteratedFDeriv_mul_le hχC hψr z (by exact_mod_cast le_top)).trans
    (Finset.sum_le_sum (fun i _ => mul_le_mul
      (mul_le_mul_of_nonneg_left (hbχ i) (by positivity))
      (rescaled_jet_le hψ hM hρ hρ1 V (n - i) z) (norm_nonneg _) (by positivity)))

/-- A local bound for the relative phase, plus a large modulation,
gives the physical atom decay used by the exterior square-sum estimate.
The constants precede scale, relative phase, center and modulation. -/
theorem exists_reference_pairing_decay (K A M : ℕ → ℝ) (hK : ∀ k, 0 ≤ K k) (m : ℕ) :
    ∃ D C : ℝ, 1 ≤ D ∧ 0 ≤ C ∧
      ∀ (χ : Plane → ℝ) (ψ : Plane → ℂ), ContDiff ℝ ∞ χ → ContDiff ℝ ∞ ψ →
        (∀ z, χ z ≠ 0 → ‖z‖ ≤ 2) →
        (∀ k z, ‖iteratedFDeriv ℝ k χ z‖ ≤ A k) →
        (∀ k z, ‖iteratedFDeriv ℝ k ψ z‖ ≤ M k) →
        ∀ (ρ lam : ℝ), 0 < ρ → ρ ≤ 1 → lam * ρ ^ 2 = 1 →
          ∀ (F : Plane → ℝ) (V ξ : Plane), ContDiff ℝ ∞ F → D ≤ ‖ξ‖ →
            (∀ k z, 1 ≤ k → ‖z‖ ≤ 3 →
              ‖iteratedFDeriv ℝ k (fun y => ρ * F (V + ρ • y)) z‖ ≤ K k) →
            ‖∫ v, (ρ⁻¹ : ℂ) * (χ (ρ⁻¹ • (v - V)) : ℂ) * ψ v *
              Complex.exp (Complex.I * ((F v - lam * inner ℝ ξ (v - V) : ℝ) : ℂ))‖ ≤
              C * ρ ^ (m + 1) / ‖ξ‖ ^ m := by
  let B : ℕ → ℝ := fun n => ∑ i ∈ Finset.range (n + 1),
    (n.choose i : ℝ) * |A i| * |M (n - i)|
  obtain ⟨D, C, hD, hC, hdecay⟩ :=
    exists_local_linear_perturbation_decay (E := Plane) volume K B hK m
  refine ⟨D, C, hD, hC, ?_⟩
  intro χ ψ hχ hψ hsχ hA hM ρ lam hρ hρ1 hscale F V ξ hF hξ hjets
  let a : Plane → ℂ := fun z => (χ z : ℂ) * ψ (V + ρ • z)
  let H : Plane → ℝ := fun z => ρ * F (V + ρ • z)
  have ha : ContDiff ℝ ∞ a := (Complex.ofRealCLM.contDiff.comp hχ).mul
    (hψ.comp (contDiff_const.add (contDiff_id.const_smul ρ)))
  have hH : ContDiff ℝ ∞ H := contDiff_const.mul
    (hF.comp (contDiff_const.add (contDiff_id.const_smul ρ)))
  have has : ∀ z, a z ≠ 0 → ‖z‖ ≤ 2 := by
    intro z hz
    apply hsχ z
    intro hzero
    exact hz (by simp [a, hzero])
  have hW : D ≤ ‖-ξ‖ := by simpa only [norm_neg] using hξ
  have hdec := hdecay H (-ξ) a hH hjets hW ha has
    (rescaled_product_jets hχ hψ hA hM hρ.le hρ1 V) ρ⁻¹ (inv_ne_zero hρ.ne')
  have hfreq : lam * ρ = ρ⁻¹ := by
    apply mul_right_cancel₀ hρ.ne'
    rw [inv_mul_cancel₀ hρ.ne']
    nlinarith only [hscale]
  have hphase (z : Plane) : ρ⁻¹ * (inner ℝ (-ξ) z + H z) =
      F (V + ρ • z) - lam * inner ℝ ξ (V + ρ • z - V) := by
    simp only [H, add_sub_cancel_left, inner_neg_left, inner_smul_right]
    rw [show lam * (ρ * inner ℝ ξ z) = (lam * ρ) * inner ℝ ξ z by ring, hfreq]
    field_simp
    ring
  simp only [hphase, a, norm_neg, abs_inv, abs_of_pos hρ, inv_inv] at hdec
  let f : Plane → ℂ := fun v => (ρ⁻¹ : ℂ) * (χ (ρ⁻¹ • (v - V)) : ℂ) * ψ v *
    Complex.exp (Complex.I * ((F v - lam * inner ℝ ξ (v - V) : ℝ) : ℂ))
  have hi : (∫ v, f v) = (ρ : ℂ) *
      ∫ z, Complex.exp (Complex.I * ((F (V + ρ • z) -
        lam * inner ℝ ξ (V + ρ • z - V) : ℝ) : ℂ)) *
          ((χ z : ℂ) * ψ (V + ρ • z)) := by
    have hc : (∫ z : Plane, f (V + ρ • z)) =
        ((ρ ^ 2)⁻¹ : ℝ) • ∫ v : Plane, f v :=
      br3_restricted_root_packet_bounds.GramDecay.Packet.integral_comp_affine f V hρ
    have hs : (∫ z, f (V + ρ • z)) = (ρ⁻¹ : ℂ) *
        ∫ z, Complex.exp (Complex.I * ((F (V + ρ • z) -
          lam * inner ℝ ξ (V + ρ • z - V) : ℝ) : ℂ)) *
            ((χ z : ℂ) * ψ (V + ρ • z)) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with z
      simp only [f, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hρ.ne', one_smul]
      ring
    rw [hs] at hc
    have hρC : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
    rw [RCLike.real_smul_eq_coe_mul, RCLike.ofReal_eq_complex_ofReal,
      Complex.ofReal_inv, Complex.ofReal_pow] at hc
    apply (mul_left_cancel₀ (show ((ρ ^ 2)⁻¹ : ℂ) ≠ 0 by exact_mod_cast inv_ne_zero (pow_ne_zero 2 hρ.ne')))
    rw [← hc]
    push_cast
    field_simp
  change ‖∫ v, f v‖ ≤ _
  rw [hi, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le]
  calc
    _ ≤ ρ * (C * (ρ * ‖ξ‖⁻¹) ^ m) := mul_le_mul_of_nonneg_left hdec hρ.le
    _ = C * ρ ^ (m + 1) / ‖ξ‖ ^ m := by rw [mul_pow, inv_pow]; ring

end Submission.Obl.br3_reference_modulation_exterior_square_tail
