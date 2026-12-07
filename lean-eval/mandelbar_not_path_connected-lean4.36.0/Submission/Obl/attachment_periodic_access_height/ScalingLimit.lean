import Submission.Port.RealIrreducible
import Submission.Obl.attachment_periodic_access_height.LogNormal
import Submission.LeanPool.RiemannMappingTheorem.Hurwitz

/-! Rigidity of a locally univalent scaling limit at a neutral fixed point. -/

open Complex Set Filter Topology Function Metric

namespace Submission.Obl.attachment_periodic_access_height

lemma hurwitz_inj_on_convex_exhaustion {ι : Type*} {l : Filter ι} [l.NeBot]
    {U : Set ℂ} (hU : IsOpen U) (hUc : Convex ℝ U) {F : ι → ℂ → ℂ} {f : ℂ → ℂ}
    (hF : ∀ᶠ i in l, DifferentiableOn ℂ (F i) U)
    (hlim : TendstoLocallyUniformlyOn F f l U)
    (hinj : ∀ R : ℝ, ∀ᶠ i in l, InjOn (F i) (U ∩ ball 0 R)) :
    (∃ a : ℂ, ∀ w ∈ U, f w = a) ∨ InjOn f U := by
  classical
  by_cases hi : InjOn f U
  · exact Or.inr hi
  simp only [InjOn, not_forall] at hi
  obtain ⟨x, hx, y, hy, heq, hxy⟩ := hi
  refine Or.inl ⟨f x, fun z hz => ?_⟩
  let R : ℝ := ‖x‖ + ‖y‖ + ‖z‖ + 1
  have hxR : x ∈ U ∩ ball 0 R := ⟨hx, by
    rw [mem_ball_zero_iff]; dsimp only [R]; linarith [norm_nonneg y, norm_nonneg z]⟩
  have hyR : y ∈ U ∩ ball 0 R := ⟨hy, by
    rw [mem_ball_zero_iff]; dsimp only [R]; linarith [norm_nonneg x, norm_nonneg z]⟩
  have hzR : z ∈ U ∩ ball 0 R := ⟨hz, by
    rw [mem_ball_zero_iff]; dsimp only [R]; linarith [norm_nonneg x, norm_nonneg y]⟩
  have hh := hurwitz_inj (hU.inter isOpen_ball) (hUc.inter (convex_ball 0 R)).isPreconnected
    (hF.mono fun i hi => hi.mono inter_subset_left) (hlim.mono inter_subset_left)
    (hinj R).frequently
  rcases hh with ⟨a, ha⟩ | hi
  · exact (ha z hzR).trans (ha x hxR).symm
  · exact False.elim (hxy (hi hxR hyR heq))

lemma unit_multiplier_eq_one_of_scaling_limit {f : ℂ → ℂ} {d : ℝ} {μ : ℂ}
    (hd : 1 < d) (hμ : ‖μ‖ = 1)
    (hf : DifferentiableOn ℂ f {w : ℂ | 0 < w.re}) (hf1 : f 1 = 1)
    (hscale : ∀ w : ℂ, 0 < w.re → f ((d : ℂ) * w) = μ * f w)
    (halternative : (∃ a : ℂ, ∀ w : ℂ, 0 < w.re → f w = a) ∨
      InjOn f {w : ℂ | 0 < w.re}) : μ = 1 := by
  have hU : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const continuous_re
  rcases halternative with ⟨a, ha⟩ | hinj
  · have ha1 : a = 1 := (ha 1 (by norm_num)).symm.trans hf1
    have hh := hscale 1 (by norm_num)
    rw [mul_one, hf1, mul_one, ha _ (by simpa using zero_lt_one.trans hd), ha1] at hh
    exact hh.symm
  · exfalso
    have hopen : ∀ s ⊆ {w : ℂ | 0 < w.re}, IsOpen s → IsOpen (f '' s) := by
      rcases (hf.analyticOnNhd hU).is_constant_or_isOpen (convex_halfSpace_re_gt 0).isPreconnected
        with ⟨a, ha⟩ | ho
      · have h12 : (1 : ℂ) = 2 := hinj (by norm_num) (by norm_num)
          ((ha 1 (by norm_num)).trans (ha 2 (by norm_num)).symm)
        norm_num at h12
      · exact ho
    have hb : ball (1 : ℂ) (1 / 2) ⊆ {w : ℂ | 0 < w.re} := by
      intro w hw
      have hh := Complex.re_le_norm (1 - w)
      rw [Complex.sub_re, Complex.one_re, ← dist_eq_norm, dist_comm] at hh
      rw [mem_ball] at hw
      change 0 < w.re
      linarith
    have hnb : f '' ball (1 : ℂ) (1 / 2) ∈ 𝓝 (1 : ℂ) := by
      simpa only [hf1] using (hopen _ hb isOpen_ball).mem_nhds
        (mem_image_of_mem f (mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2)))
    let u : Circle := ⟨μ, mem_sphere_zero_iff_norm.mpr hμ⟩
    have hcluster : MapClusterPt (1 : ℂ) atTop (fun n : ℕ => μ ^ n) := by
      have hh := (mapClusterPt_one_atTop_pow u).tendsto_comp
        ((show Continuous ((↑) : Circle → ℂ) from continuous_subtype_val).continuousAt.tendsto)
      exact hh
    have hfreq : ∃ᶠ n : ℕ in atTop, μ ^ n ∈ f '' ball (1 : ℂ) (1 / 2) :=
      mapClusterPt_iff_frequently.mp hcluster _ hnb
    have hlarge : ∀ᶠ n : ℕ in atTop, 2 < d ^ n :=
      (tendsto_pow_atTop_atTop_of_one_lt hd).eventually_gt_atTop 2
    obtain ⟨n, hn, hdn⟩ := (hfreq.and_eventually hlarge).exists
    have hiter : ∀ n : ℕ, f ((d ^ n : ℝ) : ℂ) = μ ^ n := by
      intro n
      induction n with
      | zero => simpa using hf1
      | succ n ih =>
        rw [pow_succ', Complex.ofReal_mul, hscale _ (by
          change 0 < d ^ n
          exact pow_pos (zero_lt_one.trans hd) n), ih, pow_succ']
    obtain ⟨w, hw, hfw⟩ := hn
    have he : w = ((d ^ n : ℝ) : ℂ) := hinj (hb hw)
      (by change 0 < d ^ n; exact pow_pos (zero_lt_one.trans hd) n) (hfw.trans (hiter n).symm)
    rw [he, mem_ball, dist_eq_norm, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)] at hw
    linarith

lemma unit_multiplier_eq_one_of_normalized_rescaling {F : ℂ → ℂ} {μ : ℂ} {d : ℝ}
    (hF : HasDerivAt F μ 0) (hF0 : F 0 = 0) (hμ : ‖μ‖ = 1) (hd : 1 < d)
    {v : ℕ → ℂ} (hv : Tendsto v atTop (𝓝 0)) (hvn : ∀ n, v n ≠ 0)
    {G : ℕ → ℂ → ℂ}
    (hG : ∀ n, DifferentiableOn ℂ (G n) {w : ℂ | 0 < w.re})
    (hG1 : ∀ n, G n 1 = 1)
    (hnz : ∀ n, ∀ w : ℂ, 0 < w.re → G n w ≠ 0)
    (hinj : ∀ n, ∀ a : ℂ, InjOn (G n) (ball a 1 ∩ {w : ℂ | 0 < w.re}))
    (hinjlarge : ∀ R : ℝ, ∀ᶠ n : ℕ in atTop,
      InjOn (G n) ({w : ℂ | 0 < w.re} ∩ ball 0 R))
    (hscale : ∀ n, ∀ w : ℂ, 0 < w.re → F (v n * G n w) = v n * G n ((d : ℂ) * w)) :
    μ = 1 := by
  have hU : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const continuous_re
  obtain ⟨L, g, hL, hgd, hlim⟩ := exists_locallyUniform_limit_of_uniformlyBoundedOn
    (l := atTop) hU hG (uniformlyBoundedOn_of_locally_injective G hG hG1 hnz hinj)
  have hg1 : g 1 = 1 := by
    have hh := hlim.tendsto_at (show (1 : ℂ) ∈ {w : ℂ | 0 < w.re} by norm_num)
    simp only [hG1] at hh
    exact tendsto_nhds_unique hh tendsto_const_nhds
  have hgs : ∀ w : ℂ, 0 < w.re → g ((d : ℂ) * w) = μ * g w := by
    intro w hw
    have hgw := hlim.tendsto_at hw
    have hdw : 0 < ((d : ℂ) * w).re := by
      simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        using mul_pos (zero_lt_one.trans hd) hw
    have hzero : Tendsto (fun n => v n * G n w) (L : Filter ℕ) (𝓝 0) := by
      simpa only [zero_mul] using (hv.mono_left hL).mul hgw
    have hnzero : ∀ n, v n * G n w ≠ 0 := fun n => mul_ne_zero (hvn n) (hnz n w hw)
    have hne : Tendsto (fun n => v n * G n w) (L : Filter ℕ) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨hzero, Eventually.of_forall hnzero⟩
    have hslope : Tendsto (fun n => F (v n * G n w) / (v n * G n w))
        (L : Filter ℕ) (𝓝 μ) := by
      simpa only [comp_def, slope_def_field, hF0, sub_zero] using hF.tendsto_slope.comp hne
    have heq : (fun n => F (v n * G n w) / (v n * G n w) * G n w) =
        (fun n => G n ((d : ℂ) * w)) := by
      funext n
      rw [hscale n w hw]
      field_simp [hvn n, hnz n w hw]
    have ht := hslope.mul hgw
    rw [heq] at ht
    exact tendsto_nhds_unique (hlim.tendsto_at hdw) ht
  exact unit_multiplier_eq_one_of_scaling_limit hd hμ hgd hg1 hgs
    (hurwitz_inj_on_convex_exhaustion hU (convex_halfSpace_re_gt 0)
      (Eventually.of_forall hG) hlim (fun R => (hinjlarge R).filter_mono hL))

end Submission.Obl.attachment_periodic_access_height
