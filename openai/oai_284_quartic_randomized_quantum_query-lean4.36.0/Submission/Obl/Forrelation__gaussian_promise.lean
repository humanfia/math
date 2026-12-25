import Mathlib
import ChallengeDeps
import Submission.Obl.Forrelation__gaussian_promise.Concentration
import Submission.Obl.Forrelation__gaussian_promise.Mixture
import Submission.Obl.Forrelation__gaussian_chain_signal
import Submission.Obl.Forrelation__gaussian_poincare
import Submission.Obl.Forrelation__gaussian_chain_energy
import Submission.Obl.Forrelation__gaussian_rounding_noise
set_option linter.unusedVariables false

/-!
# `Submission.Forrelation.gaussian_promise`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.Forrelation__gaussian_promise`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/Forrelation__gaussian_promise/`
belong to this obligation.
-/

namespace Submission.Obl.Forrelation__gaussian_promise

open MeasureTheory Filter
open scoped Topology

theorem threshold_lt_signal32 (k : ℕ) :
    1 / (2 : ℝ) ^ (5 * (k + 2)) < 1 / (32 : ℝ) ^ (k + 1) := by
  rw [show (32 : ℝ) = 2 ^ 5 by norm_num, ← pow_mul]
  apply one_div_lt_one_div_of_lt (pow_pos (by norm_num) _)
  exact pow_lt_pow_right₀ (by norm_num) (by omega)

/-- The four analytic inputs give the square error around the latent mean. -/
theorem gaussian_second_moment_bound (k t : ℕ) :
    (∑ a, gaussianLaw k t a *
      (phi k t a - ∫ G, latent k t G ∂gaussianMeasure k t) ^ 2) ≤
        (34 * (k + 2 : ℝ)) / (4 : ℝ) ^ t := by
  classical
  have he : ContDiff ℝ 1 (latent k t) ∧ (∀ G, |latent k t G| ≤ 1) ∧
      Integrable (gradientEnergy (latent k t)) (gaussianMeasure k t) ∧
      (∫ G, gradientEnergy (latent k t) G ∂gaussianMeasure k t) ≤
        (4 * (k + 2 : ℝ)) / (4 : ℝ) ^ t :=
    Submission.Forrelation.gaussian_chain_energy k t
  have hv : (∫ G, (latent k t G - ∫ Y, latent k t Y ∂gaussianMeasure k t) ^ 2
      ∂gaussianMeasure k t) ≤
        4 * ∫ G, gradientEnergy (latent k t) G ∂gaussianMeasure k t :=
    Submission.Forrelation.gaussian_poincare
      (Fin (k + 1) × Fin (4 ^ t)) (latent k t) he.1 he.2.1 he.2.2.1
  have hr : (∫ G, (∑ a, gaussianKernel k t G a *
      (phi k t a - latent k t G) ^ 2) ∂gaussianMeasure k t) ≤
        (k + 2 : ℝ) / (4 : ℝ) ^ t :=
    Submission.Forrelation.gaussian_rounding_noise k t
  have hm := mixture_second_moment_le (gaussianMeasure k t) (gaussianKernel k t)
    (phi k t) (latent k t) (∫ G, latent k t G ∂gaussianMeasure k t)
    (fun G a => (gaussianKernel_mem_Icc k t G a).1) (gaussianKernel_sum k t)
    (gaussianKernel_integrable k t)
    (rounding_error_integrable k t he.1.continuous he.2.1)
    (latent_center_integrable k t he.1.continuous he.2.1 _)
  change (∑ a, gaussianLaw k t a *
    (phi k t a - ∫ G, latent k t G ∂gaussianMeasure k t) ^ 2) ≤ _ at hm
  have hv' := hv.trans (mul_le_mul_of_nonneg_left he.2.2.2 (by norm_num : (0 : ℝ) ≤ 4))
  calc
    _ ≤ 2 * ((k + 2 : ℝ) / (4 : ℝ) ^ t) +
        2 * (4 * (4 * (k + 2 : ℝ) / (4 : ℝ) ^ t)) :=
      hm.trans (add_le_add (mul_le_mul_of_nonneg_left hr (by norm_num))
        (mul_le_mul_of_nonneg_left hv' (by norm_num)))
    _ = _ := by ring

end Submission.Obl.Forrelation__gaussian_promise

open MeasureTheory Filter
open scoped Topology

theorem Submission.Forrelation.gaussian_promise : ∀ k : ℕ, ∃ t0 : ℕ, ∀ t : ℕ, t0 ≤ t → ((fun (P : (Fin ((k + 2) * (4 ^ t)) → Bool) → Option Bool) => (fun (nu : (Fin ((k + 2) * (4 ^ t)) → Bool) → ℝ) => (99 / 100 : ℝ) ≤ (∑ a, if P a = some true then nu a else 0)) ((fun (H : (Fin (4 ^ t) → Fin (4 ^ t) → ℝ)) => (fun (g : ℝ → ℝ) => fun a : (Fin ((k + 2) * (4 ^ t)) → Bool) => ∫ G : (Fin (k + 1) × Fin (4 ^ t) → ℝ), (∏ hj : Fin (k + 2) × Fin (4 ^ t), (1 + (if a (finProdFinEquiv hj) then (-1 : ℝ) else 1) * ((if hj.1.val = k + 1 then 1 else g (G (Fin.ofNat (k + 1) hj.1.val, hj.2))) * (if hj.1.val = 0 then 1 else g (∑ i : Fin (4 ^ t), H i hj.2 * G (Fin.ofNat (k + 1) (hj.1.val - 1), i))))) / 2) ∂MeasureTheory.Measure.pi (fun _ : Fin (k + 1) × Fin (4 ^ t) => ProbabilityTheory.gaussianReal 0 1)) (fun x : ℝ => ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x - 1 / 2)) (fun (i j : Fin (4 ^ t)) => (∏ b : Fin (2 * t), if i.val.testBit b.val && j.val.testBit b.val then (-1 : ℝ) else 1) / (2 : ℝ) ^ t))) ((fun (phi : (Fin ((k + 2) * (4 ^ t)) → Bool) → ℝ) => fun a : (Fin ((k + 2) * (4 ^ t)) → Bool) => if 1 / (2 : ℝ) ^ (5 * (k + 2)) ≤ phi a then some true else if |phi a| ≤ 1 / (2 : ℝ) ^ (5 * (k + 2) + 1) then some false else none) (fun a : (Fin ((k + 2) * (4 ^ t)) → Bool) => (∑ p : Fin (k + 2) → Fin (4 ^ t), (∏ h : Fin (k + 2), if a (finProdFinEquiv (h, p h)) then (-1 : ℝ) else 1) * (∏ h : Fin (k + 1), ∏ b : Fin (2 * t), if (p h.castSucc).val.testBit b.val && (p h.succ).val.testBit b.val then (-1 : ℝ) else 1)) / ((4 : ℝ) ^ t * (2 : ℝ) ^ (t * (k + 1)))))) := by
  classical
  intro k
  let gap : ℝ := 1 / (32 : ℝ) ^ (k + 1) - 1 / (2 : ℝ) ^ (5 * (k + 2))
  have hgap : 0 < gap := sub_pos.mpr
    (Submission.Obl.Forrelation__gaussian_promise.threshold_lt_signal32 k)
  have hlim : Filter.Tendsto (fun t : ℕ => (34 * (k + 2 : ℝ)) / (4 : ℝ) ^ t)
      Filter.atTop (nhds 0) := by
    simpa only [div_eq_mul_inv, ← inv_pow, mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 4⁻¹)
        (by norm_num : (4 : ℝ)⁻¹ < 1)).const_mul (34 * (k + 2 : ℝ))
  have hε : 0 < (1 / 100 : ℝ) * gap ^ 2 :=
    mul_pos (by norm_num) (sq_pos_of_pos hgap)
  have hsmall := hlim.eventually (gt_mem_nhds hε)
  change ∃ t0 : ℕ, ∀ t : ℕ, t0 ≤ t → (99 / 100 : ℝ) ≤
    ∑ a, if Submission.Obl.Forrelation__gaussian_promise.promise k t a = some true
      then Submission.Obl.Forrelation__gaussian_promise.gaussianLaw k t a else 0
  apply Filter.eventually_atTop.1
  filter_upwards [hsmall] with t ht
  let M := ∫ G, Submission.Obl.Forrelation__gaussian_promise.latent k t G
    ∂Submission.Obl.Forrelation__gaussian_promise.gaussianMeasure k t
  have hs : 1 / (32 : ℝ) ^ (k + 1) ≤ M :=
    Submission.Forrelation.gaussian_chain_signal k t
  have hmean : 1 / (2 : ℝ) ^ (5 * (k + 2)) + gap ≤ M := by
    dsimp [gap]
    linarith
  have hsq : (∑ a, Submission.Obl.Forrelation__gaussian_promise.gaussianLaw k t a *
      (Submission.Obl.Forrelation__gaussian_promise.phi k t a - M) ^ 2) ≤
        (1 / 100 : ℝ) * gap ^ 2 :=
    (Submission.Obl.Forrelation__gaussian_promise.gaussian_second_moment_bound k t).trans ht.le
  have hc := Submission.Obl.Forrelation__gaussian_promise.threshold_mass_lower_bound
    (Submission.Obl.Forrelation__gaussian_promise.gaussianLaw k t)
    (Submission.Obl.Forrelation__gaussian_promise.phi k t)
    (1 / (2 : ℝ) ^ (5 * (k + 2))) M gap (1 / 100)
    (Submission.Obl.Forrelation__gaussian_promise.gaussianLaw_nonneg k t)
    (Submission.Obl.Forrelation__gaussian_promise.gaussianLaw_sum k t) hgap hmean hsq
  simpa only [Submission.Obl.Forrelation__gaussian_promise.promise,
    Submission.Obl.Forrelation__gaussian_promise.promise_true_iff,
    show (1 : ℝ) - 1 / 100 = 99 / 100 by norm_num] using hc
