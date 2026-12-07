import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_basin_antiquadratic_cover.Uniformization
import ChallengeDeps

open Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis
open scoped ComplexConjugate

namespace Submission.Obl.characteristic_basin_antiquadratic_cover

/-- The divided difference of a univalent holomorphic function never vanishes. -/
theorem dslope_ne_zero_on {U : Set ℂ} {f : ℂ → ℂ} {c : ℂ}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (hi : InjOn f U) (hc : c ∈ U) :
    ∀ w ∈ U, dslope f c w ≠ 0 := by
  intro w hw
  by_cases he : w = c
  · subst w
    rw [dslope_same]
    exact deriv_ne_zero_of_inj hU hf hi hc
  · rw [dslope_of_ne f he]
    change (w - c)⁻¹ * (f w - f c) ≠ 0
    exact mul_ne_zero (inv_ne_zero (sub_ne_zero.mpr he))
      (sub_ne_zero.mpr fun h => he (hi hw hc h))

/-- Squaring lifts a normalized conformal chart through the quadratic critical point.
This construction needs simple connectivity only in the critical-value domain. -/
theorem quadratic_preimage_chart {U : Set ℂ} {c : ℂ}
    (hU : IsOpen U) (hsc : IsSimplyConnected U) (hne : U ≠ univ) (hc : c ∈ U) :
    ∃ a b : OpenPartialHomeomorph ℂ ℂ,
      a.source = (Tantibar c) ⁻¹' U ∧ a.target = ball (0 : ℂ) 1 ∧
      AnalyticOnNhd ℂ (fun w => a w) a.source ∧
      AnalyticOnNhd ℂ (fun w => a.symm w) a.target ∧
      b.source = U ∧ b.target = ball (0 : ℂ) 1 ∧
      AnalyticOnNhd ℂ (fun w => b w) b.source ∧
      AnalyticOnNhd ℂ (fun w => b.symm w) b.target ∧ b c = 0 ∧
      (∀ w : ℂ, b (Tantibar c w) = (conj (a w)) ^ 2) := by
  obtain ⟨b, hbs, hbt, hba, hbi, hb0⟩ := normalized_analytic_disc_chart hU hsc hne hc
  have hbd : DifferentiableOn ℂ (fun w => b w) U := hbs ▸ hba.differentiableOn
  have hbI : InjOn (fun w => b w) U := hbs ▸ b.injOn
  have hdn := dslope_ne_zero_on hU hbd hbI hc
  have hdd : DifferentiableOn ℂ (dslope (fun w => b w) c) U :=
    (Complex.differentiableOn_dslope (hU.mem_nhds hc)).mpr hbd
  obtain ⟨d, hd, he⟩ := holomorphic_square_root hU hsc hdd hdn
  let V : Set ℂ := (Tantibar c) ⁻¹' U
  let A : ℂ → ℂ := fun w => w * conj (d (Tantibar c w))
  have hVo : IsOpen V := hU.preimage ((Complex.continuous_conj.pow 2).add continuous_const)
  have hAd : DifferentiableOn ℂ A V := by
    intro w hw
    have hdw := (hd.differentiableAt (hU.mem_nhds hw)).conj_conj
    have hwc : conj (Tantibar c w) = w ^ 2 + conj c := by simp [Tantibar]
    rw [hwc] at hdw
    have hp : DifferentiableAt ℂ (fun t : ℂ => t ^ 2 + conj c) w := by fun_prop
    have hh := differentiableAt_id.mul (hdw.comp w hp)
    convert hh.differentiableWithinAt (s := V) using 1 <;>
      simp only [A, Function.comp_def, Tantibar, map_add, map_pow, Complex.conj_conj, Pi.mul_def, id_eq]
  have hsq : ∀ w : ℂ, A w ^ 2 = conj (b (Tantibar c w)) := by
    intro w
    calc
      A w ^ 2 = w ^ 2 * conj (d (Tantibar c w) ^ 2) := by simp only [A, mul_pow, map_pow]
      _ = w ^ 2 * conj (dslope (fun t => b t) c (Tantibar c w)) := by rw [he]
      _ = conj ((Tantibar c w - c) * dslope (fun t => b t) c (Tantibar c w)) := by
        simp only [Tantibar, add_sub_cancel_right, map_mul, map_pow, Complex.conj_conj]
      _ = conj (b (Tantibar c w)) := by
        rw [← smul_eq_mul, sub_smul_dslope, hb0, sub_zero]
  have hnegF : ∀ w : ℂ, Tantibar c (-w) = Tantibar c w := by
    intro w
    simp [Tantibar]
  have hnegA : ∀ w : ℂ, A (-w) = -A w := by
    intro w
    simp only [A, hnegF, neg_mul]
  have hAm : MapsTo A V (ball (0 : ℂ) 1) := by
    intro w hw
    have hbw : b (Tantibar c w) ∈ ball (0 : ℂ) 1 := hbt ▸ b.map_source (hbs.symm ▸ hw)
    have hnw : ‖A w‖ ^ 2 = ‖b (Tantibar c w)‖ := by
      rw [← norm_pow, hsq, Complex.norm_conj]
    rw [mem_ball_zero_iff] at hbw ⊢
    nlinarith [norm_nonneg (A w)]
  have hAi : InjOn A V := by
    intro w hw v hv huv
    have hbe : b (Tantibar c w) = b (Tantibar c v) := by
      apply (starRingEnd ℂ).injective
      rw [← hsq, ← hsq, huv]
    have hfe := hbI hw hv hbe
    have hpow : w ^ 2 = v ^ 2 := by
      have hh := congrArg (starRingEnd ℂ) (add_right_cancel hfe)
      simpa only [map_pow, Complex.conj_conj] using hh
    rcases (sq_eq_sq_iff_eq_or_eq_neg).mp hpow with heq | heq
    · exact heq
    have ha0 : A v = 0 := by
      rw [heq, hnegA] at huv
      linear_combination -huv / 2
    have hdne : d (Tantibar c v) ≠ 0 := by
      intro hzero
      apply hdn _ hv
      rw [← he, hzero, zero_pow (by norm_num : 2 ≠ 0)]
    have hdc : conj (d (Tantibar c v)) ≠ 0 := by simpa using hdne
    have hv0 : v = 0 := (mul_eq_zero.mp ha0).resolve_right hdc
    simpa [hv0] using heq
  have hAs : SurjOn A V (ball (0 : ℂ) 1) := by
    intro y hy
    have hy2 : conj (y ^ 2) ∈ b.target := by
      rw [hbt, mem_ball_zero_iff, Complex.norm_conj, norm_pow]
      have hny := mem_ball_zero_iff.mp hy
      nlinarith [norm_nonneg y]
    let u := b.symm (conj (y ^ 2))
    have hu : u ∈ U := hbs ▸ b.map_target hy2
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (u - c) (by norm_num : 0 < 2)
    let w := conj r
    have hfw : Tantibar c w = u := by
      simp only [w, Tantibar, Complex.conj_conj, hr, sub_add_cancel]
    have hw : w ∈ V := by change Tantibar c w ∈ U; rwa [hfw]
    have hAw : A w ^ 2 = y ^ 2 := by
      rw [hsq, hfw, show b u = conj (y ^ 2) from b.right_inv hy2, Complex.conj_conj]
    rcases (sq_eq_sq_iff_eq_or_eq_neg).mp hAw with h | h
    · exact ⟨w, hw, h⟩
    · refine ⟨-w, ?_, ?_⟩
      · change Tantibar c (-w) ∈ U
        rw [hnegF]
        exact hw
      · rw [hnegA, h, neg_neg]
  obtain ⟨a, has, hat, haeq, haa, hai⟩ := analytic_chart_of_injOn hVo hAd hAi
  refine ⟨a, b, has, hat.trans (hAs.image_eq_of_mapsTo hAm), haa, hai,
    hbs, hbt, hba, hbi, hb0, ?_⟩
  intro w
  rw [haeq, ← map_pow, hsq, Complex.conj_conj]

end Submission.Obl.characteristic_basin_antiquadratic_cover
