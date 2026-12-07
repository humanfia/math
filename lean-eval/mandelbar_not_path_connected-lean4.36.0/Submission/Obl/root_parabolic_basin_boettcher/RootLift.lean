import Submission.Port.RealIrreducible
import Submission.Obl.root_parabolic_basin_boettcher.Uniqueness

open Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis
open scoped ComplexConjugate

namespace Submission.Obl.root_parabolic_basin_boettcher

open characteristic_basin_antiquadratic_cover

lemma reciprocalMap_neg (c u : ℂ) : reciprocalMap c (-u) = reciprocalMap c u := by
  simp [reciprocalMap]

lemma reciprocalBasin_neg {c u : ℂ} (hc : c ∈ Mandelbar) (hu : u ∈ reciprocalBasin c) :
    -u ∈ reciprocalBasin c := by
  rw [← reciprocalPullback_basin hc, mem_reciprocalPullback (reciprocalBasin_omits_pole hc)]
  simpa only [map_neg, neg_sq, reciprocalMap_neg] using reciprocalMap_mem hc hu

lemma reciprocalMap_factor {c u : ℂ} (hd : 1 + c * (conj u) ^ 2 ≠ 0) :
    (conj u) ^ 2 * (1 - c * reciprocalMap c u) = reciprocalMap c u := by
  have h := mobius_denominator (c := -c) (u := (conj u) ^ 2) (by simpa using hd)
  have he : 1 - c * reciprocalMap c u = (1 + c * (conj u) ^ 2)⁻¹ := by
    simpa [mobius, reciprocalMap, sub_eq_add_neg] using h
  rw [he]
  rfl

lemma reciprocalMap_fibers {c u v : ℂ}
    (hu : 1 + c * (conj u) ^ 2 ≠ 0) (hv : 1 + c * (conj v) ^ 2 ≠ 0)
    (he : reciprocalMap c u = reciprocalMap c v) : u ^ 2 = v ^ 2 := by
  rw [reciprocalMap_eq_mobius, reciprocalMap_eq_mobius] at he
  have hq : (conj u) ^ 2 = (conj v) ^ 2 :=
    mobius_injOn (U := {w | 1 - -c * w ≠ 0}) (fun _ hw => hw)
      (by simpa using hu) (by simpa using hv) he
  simpa only [map_pow, Complex.conj_conj] using congrArg (starRingEnd ℂ) hq

lemma reciprocalMap_conj_comp_differentiableOn {c : ℂ} (hc : c ∈ Mandelbar)
    (hDo : IsOpen (reciprocalBasin c)) {d : ℂ → ℂ}
    (hd : DifferentiableOn ℂ d (reciprocalBasin c)) :
    DifferentiableOn ℂ (fun u => conj (d (reciprocalMap c u))) (reciprocalBasin c) := by
  intro u hu
  obtain ⟨hden, hmap⟩ := reciprocalMap_mem hc hu
  have hdw := (hd.differentiableAt (hDo.mem_nhds hmap)).conj_conj
  have he : conj (reciprocalMap c u) = u ^ 2 / (1 + conj c * u ^ 2) := by
    simp [reciprocalMap]
  rw [he] at hdw
  have hden' : 1 + conj c * u ^ 2 ≠ 0 := by
    simpa only [map_add, map_one, map_mul, map_pow, Complex.conj_conj, ne_eq, map_eq_zero]
      using ((map_ne_zero (starRingEnd ℂ)).mpr hden)
  have hp : DifferentiableAt ℂ (fun t : ℂ => t ^ 2 / (1 + conj c * t ^ 2)) u :=
    (differentiableAt_id.pow 2).div
      (differentiableAt_const _ |>.add (differentiableAt_const _ |>.mul
        (differentiableAt_id.pow 2))) hden'
  have hh := hdw.comp u hp
  convert hh.differentiableWithinAt (s := reciprocalBasin c) using 1
  ext t
  simp only [Function.comp_def, reciprocalMap, map_div₀, map_add, map_one,
    map_mul, map_pow, Complex.conj_conj]

/-- Lifting the disc chart through one antiholomorphic quadratic step gives another chart. -/
lemma reciprocal_chart_lift {c : ℂ} (hc : c ∈ Mandelbar)
    (hDo : IsOpen (reciprocalBasin c)) (hDsc : IsSimplyConnected (reciprocalBasin c))
    (b : OpenPartialHomeomorph ℂ ℂ)
    (hbS : b.source = reciprocalBasin c) (hbT : b.target = ball 0 1)
    (hb : AnalyticOnNhd ℂ (fun u => b u) b.source) (hb0 : b 0 = 0) :
    ∃ a : OpenPartialHomeomorph ℂ ℂ,
      a.source = reciprocalBasin c ∧ a.target = ball 0 1 ∧
      AnalyticOnNhd ℂ (fun u => a u) a.source ∧
      AnalyticOnNhd ℂ (fun u => a.symm u) a.target ∧ a 0 = 0 ∧
      (deriv (fun u => a u) 0) ^ 2 = conj (deriv (fun u => b u) 0) ∧
      ∀ u ∈ reciprocalBasin c, (a u) ^ 2 = conj (b (reciprocalMap c u)) := by
  have h0 := zero_mem_reciprocalBasin c
  have hbd : DifferentiableOn ℂ (fun u => b u) (reciprocalBasin c) := hbS ▸ hb.differentiableOn
  have hbi : InjOn (fun u => b u) (reciprocalBasin c) := hbS ▸ b.injOn
  have hdn := dslope_ne_zero_on hDo hbd hbi h0
  have hds : DifferentiableOn ℂ (dslope (fun u => b u) 0) (reciprocalBasin c) :=
    (Complex.differentiableOn_dslope (hDo.mem_nhds h0)).mpr hbd
  let F : ℂ → ℂ := fun u => dslope (fun t => b t) 0 u * (1 - c * u)
  have hF : DifferentiableOn ℂ F (reciprocalBasin c) :=
    hds.mul (differentiableOn_const _ |>.sub (differentiableOn_const _ |>.mul differentiableOn_id))
  have hFn : ∀ u ∈ reciprocalBasin c, F u ≠ 0 := fun u hu =>
    mul_ne_zero (hdn u hu) (reciprocalBasin_omits_pole hc u hu)
  obtain ⟨d, hd, hd2⟩ := holomorphic_square_root hDo hDsc hF hFn
  have hdnz : ∀ u ∈ reciprocalBasin c, d u ≠ 0 := by
    intro u hu hzero
    apply hFn u hu
    rw [← hd2, hzero, zero_pow (by norm_num : 2 ≠ 0)]
  let A : ℂ → ℂ := fun u => u * conj (d (reciprocalMap c u))
  have hdc := reciprocalMap_conj_comp_differentiableOn hc hDo hd
  have hAd : DifferentiableOn ℂ A (reciprocalBasin c) := differentiableOn_id.mul hdc
  have hA0 : A 0 = 0 := by simp [A]
  have hAneg : ∀ u, A (-u) = -A u := by intro u; simp [A, reciprocalMap_neg]
  have hA2 : ∀ u ∈ reciprocalBasin c, A u ^ 2 = conj (b (reciprocalMap c u)) := by
    intro u hu
    have hden := (reciprocalMap_mem hc hu).1
    calc
      A u ^ 2 = conj ((conj u) ^ 2 * d (reciprocalMap c u) ^ 2) := by
        simp [A, mul_pow]
      _ = conj ((conj u) ^ 2 * F (reciprocalMap c u)) := by rw [hd2]
      _ = conj (reciprocalMap c u * dslope (fun t => b t) 0 (reciprocalMap c u)) := by
        congr 1
        dsimp only [F]
        rw [show (conj u) ^ 2 * (dslope (fun t => b t) 0 (reciprocalMap c u) *
            (1 - c * reciprocalMap c u)) =
            ((conj u) ^ 2 * (1 - c * reciprocalMap c u)) *
              dslope (fun t => b t) 0 (reciprocalMap c u) by ring,
          reciprocalMap_factor hden]
      _ = conj (b (reciprocalMap c u)) := by
        have h := sub_smul_dslope (fun t => b t) (0 : ℂ) (reciprocalMap c u)
        simpa only [hb0, sub_zero, smul_eq_mul] using congrArg (starRingEnd ℂ) h
  have hAm : MapsTo A (reciprocalBasin c) (ball 0 1) := by
    intro u hu
    have hbu : b (reciprocalMap c u) ∈ ball (0 : ℂ) 1 :=
      hbT ▸ b.map_source (hbS.symm ▸ (reciprocalMap_mem hc hu).2)
    have hn : ‖A u‖ ^ 2 = ‖b (reciprocalMap c u)‖ := by
      rw [← norm_pow, hA2 u hu, Complex.norm_conj]
    rw [mem_ball_zero_iff] at hbu ⊢
    nlinarith [norm_nonneg (A u)]
  have hAi : InjOn A (reciprocalBasin c) := by
    intro u hu v hv he
    have hbe : b (reciprocalMap c u) = b (reciprocalMap c v) := by
      apply (starRingEnd ℂ).injective
      rw [← hA2 u hu, ← hA2 v hv, he]
    have hH := hbi (reciprocalMap_mem hc hu).2 (reciprocalMap_mem hc hv).2 hbe
    have hsq := reciprocalMap_fibers (reciprocalMap_mem hc hu).1
      (reciprocalMap_mem hc hv).1 hH
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with huv | huv
    · exact huv
    have hAv : A v = 0 := by
      rw [huv, hAneg] at he
      linear_combination -he / 2
    have hdvn : conj (d (reciprocalMap c v)) ≠ 0 := by
      simpa only [ne_eq, map_eq_zero] using hdnz _ (reciprocalMap_mem hc hv).2
    have hv0 : v = 0 := (mul_eq_zero.mp hAv).resolve_right hdvn
    simpa only [hv0, neg_zero] using huv
  have hAs : SurjOn A (reciprocalBasin c) (ball 0 1) := by
    intro y hy
    have hy2 : conj (y ^ 2) ∈ b.target := by
      rw [hbT, mem_ball_zero_iff, Complex.norm_conj, norm_pow]
      have hny := mem_ball_zero_iff.mp hy
      nlinarith [norm_nonneg y]
    let v := b.symm (conj (y ^ 2))
    have hv : v ∈ reciprocalBasin c := hbS ▸ b.map_target hy2
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (mobius c v) (by norm_num : 0 < 2)
    let u := conj r
    have hu : u ∈ reciprocalBasin c := by
      rw [← reciprocalPullback_basin hc]
      exact ⟨v, hv, by simp only [u, Tantibar, Complex.conj_conj, hr, add_zero]⟩
    have hHu : reciprocalMap c u = v := by
      rw [reciprocalMap_eq_mobius]
      simp only [u, Complex.conj_conj, hr]
      exact mobius_inverse (reciprocalBasin_omits_pole hc v hv)
    have hAu : A u ^ 2 = y ^ 2 := by
      rw [hA2 u hu, hHu, show b v = conj (y ^ 2) from b.right_inv hy2, Complex.conj_conj]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hAu with h | h
    · exact ⟨u, hu, h⟩
    · exact ⟨-u, reciprocalBasin_neg hc hu, by rw [hAneg, h, neg_neg]⟩
  obtain ⟨a, haS, haT, haeq, ha, hai⟩ := analytic_chart_of_injOn hDo hAd hAi
  have hder : deriv A 0 = conj (d 0) := by
    have h := (hasDerivAt_id (0 : ℂ)).mul
      (hdc.differentiableAt (hDo.mem_nhds h0)).hasDerivAt
    simpa only [Pi.mul_def, id_eq, A, one_mul, zero_mul, add_zero, reciprocalMap_zero] using h.deriv
  refine ⟨a, haS, haT.trans (hAs.image_eq_of_mapsTo hAm), ha, hai,
    (haeq 0).trans hA0, ?_, ?_⟩
  · have heq : (fun u => a u) = A := funext haeq
    rw [heq, hder, ← map_pow, hd2]
    simp [F, dslope_same]
  · intro u hu
    rw [haeq]
    exact hA2 u hu

end Submission.Obl.root_parabolic_basin_boettcher
