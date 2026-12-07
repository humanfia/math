import Submission.Port.RealIrreducible
import Submission.Obl.attachment_periodic_access_height.EndRepelling
import Submission.Obl.normalized_fatou_coordinates_five

/-!
# Symmetry and right end of the middle strip

For a continuation `χ` of `Φ⁻¹` along the strip `{|Im ζ| < h}` (the data of `IsStripEnd`):

* `strip_half_return`: `f_c^5 (χ ζ) = χ (conj ζ + 1/2)` on the whole strip. Both
  `ζ ↦ conj (f_c^5 (χ ζ)) = Q (χ ζ)` and `ζ ↦ conj (χ (conj ζ + 1/2))` are holomorphic and agree
  on the right part, where `χ = Φ⁻¹` and `Φ ∘ f^5 = conj Φ + 1/2`.
* `strip_right_end`: `χ t → z` as `t → +∞` along the real line (Vitali on the petal `U`).
-/

open Complex Filter Topology Set Function Metric Polynomial
open scoped ComplexConjugate
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar
open Submission.Obl.parabolic_basin_jordan_boundary (norm_le_of_mem_filledJulia
  iterate_mem_filledJulia)

namespace Submission.Obl.attachment_periodic_access_height

theorem strip_half_return {c z : ℂ} {Φ : ℂ → ℂ} {U : Set ℂ} (hA : Att c z Φ U)
    {χ : ℂ → ℂ} {S : Set ℂ} {h : ℝ} (hh : 0 < h) (hχd : DifferentiableOn ℂ χ S)
    (hS : ∀ ζ : ℂ, |ζ.im| < h → ζ ∈ S) (hSo : IsOpen S) {R₁ : ℝ}
    (hR₁ : ∀ ζ : ℂ, R₁ < ζ.re → |ζ.im| < h → χ ζ ∈ U ∧ Φ (χ ζ) = ζ) :
    ∀ ζ : ℂ, |ζ.im| < h → (Tantibar c)^[5] (χ ζ) = χ (conj ζ + 1 / 2) := by
  obtain ⟨-, -, hU5, -, -, hΦi, hΦ5, -, -⟩ := hA
  obtain ⟨Q, hQ⟩ := Submission.Obl.normalized_fatou_coordinates_five.exists_Q c
  set T : Set ℂ := {ζ : ℂ | |ζ.im| < h} with hT
  have hTo : IsOpen T := isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  have hTc : IsPreconnected T := by
    have e : T = Complex.imLm ⁻¹' Ioo (-h) h := by
      ext ζ
      simp only [hT, mem_ofPred_eq, mem_preimage, Complex.imLm_coe, mem_Ioo, abs_lt]
    rw [e]
    exact ((convex_Ioo _ _).linear_preimage _).isPreconnected
  have hTsym : ∀ ζ ∈ T, conj ζ + 1 / 2 ∈ T := by
    intro ζ hζ
    show |(conj ζ + 1 / 2).im| < h
    simp only [Complex.add_im, Complex.conj_im]
    norm_num
    exact hζ
  set A' : ℂ → ℂ := fun ζ => Q.eval (χ ζ) with hA'
  set B' : ℂ → ℂ := fun ζ => conj (χ (conj ζ + 1 / 2)) with hB'
  have hχdT : ∀ ζ ∈ T, DifferentiableAt ℂ χ ζ := fun ζ hζ =>
    (hχd ζ (hS ζ hζ)).differentiableAt (hSo.mem_nhds (hS ζ hζ))
  have hAd : AnalyticOnNhd ℂ A' T := by
    apply DifferentiableOn.analyticOnNhd _ hTo
    intro ζ hζ
    exact ((Q.differentiable _).comp ζ (hχdT ζ hζ)).differentiableWithinAt
  have hBd : AnalyticOnNhd ℂ B' T := by
    apply DifferentiableOn.analyticOnNhd _ hTo
    intro ζ hζ
    have h1 : DifferentiableAt ℂ (fun w => χ (w + 1 / 2)) (conj ζ) := by
      have hc : DifferentiableAt ℂ (fun w : ℂ => w + 1 / 2) (conj ζ) :=
        differentiableAt_id.add_const _
      exact DifferentiableAt.comp (g := χ) (f := fun w : ℂ => w + 1 / 2) (conj ζ)
        (hχdT _ (hTsym ζ hζ)) hc
    have h2 := differentiableAt_conj_conj_iff.mpr (show DifferentiableAt ℂ
      (fun w => χ (w + 1 / 2)) (conj ζ) from h1)
    exact h2.differentiableWithinAt
  -- agreement on the right part
  set ζ₀ : ℂ := ((R₁ + 2 : ℝ) : ℂ) with hζ₀
  have hζ₀T : ζ₀ ∈ T := by show |ζ₀.im| < h; simpa [hζ₀] using hh
  have hright : ∀ ζ : ℂ, R₁ + 1 < ζ.re → |ζ.im| < h → A' ζ = B' ζ := by
    intro ζ h1 h2
    obtain ⟨hU, hΦ⟩ := hR₁ ζ (by linarith) h2
    have hζ' : R₁ < (conj ζ + 1 / 2).re := by
      simp only [Complex.add_re, Complex.conj_re]; norm_num; linarith
    obtain ⟨hU', hΦ'⟩ := hR₁ _ hζ' (hTsym ζ h2)
    have he : (Tantibar c)^[5] (χ ζ) = χ (conj ζ + 1 / 2) := by
      apply hΦi (hU5 hU) hU'
      rw [hΦ5 _ hU, hΦ, hΦ']
    have hq := hQ (χ ζ)
    simp only [hA', hB']
    rw [← he, hq, Complex.conj_conj]
  have hev : A' =ᶠ[𝓝 ζ₀] B' := by
    have hopen : IsOpen {ζ : ℂ | R₁ + 1 < ζ.re ∧ |ζ.im| < h} :=
      (isOpen_lt continuous_const Complex.continuous_re).inter hTo
    have hmem : ζ₀ ∈ {ζ : ℂ | R₁ + 1 < ζ.re ∧ |ζ.im| < h} :=
      ⟨by simp [hζ₀], hζ₀T⟩
    filter_upwards [hopen.mem_nhds hmem] with ζ hζ
    exact hright ζ hζ.1 hζ.2
  have heq := hAd.eqOn_of_preconnected_of_eventuallyEq hBd hTc hζ₀T hev
  intro ζ hζ
  have h1 := heq hζ
  simp only [hA', hB'] at h1
  rw [hQ, h1, Complex.conj_conj]

theorem strip_right_end {c z : ℂ} {Φ : ℂ → ℂ} {U : Set ℂ} (hA : Att c z Φ U)
    {χ : ℂ → ℂ} {S : Set ℂ} {h : ℝ} (hh : 0 < h) (hχd : DifferentiableOn ℂ χ S)
    (hSo : IsOpen S) (hχF : ∀ ζ ∈ S, ζ + 1 ∈ S → (Tantibar c)^[10] (χ ζ) = χ (ζ + 1))
    (hS : ∀ ζ : ℂ, |ζ.im| < h → ζ ∈ S) {R₁ : ℝ}
    (hR₁ : ∀ ζ : ℂ, R₁ < ζ.re → |ζ.im| < h → χ ζ ∈ U ∧ Φ (χ ζ) = ζ) :
    Tendsto (fun t : ℝ => χ t) atTop (𝓝 z) := by
  obtain ⟨hUo, hUc, -, hUz, -, -, -, -, -⟩ := hA
  -- the base segment
  set K₀ : Set ℂ := (fun t : ℝ => χ t) '' Icc (R₁ + 1) (R₁ + 2) with hK₀
  have hreal : ∀ t : ℝ, |((t : ℂ)).im| < h := fun t => by simpa using hh
  have hcont : ContinuousOn (fun t : ℝ => χ t) (Icc (R₁ + 1) (R₁ + 2)) :=
    (hχd.continuousOn.comp_continuous Complex.continuous_ofReal fun t => hS _ (hreal t)).continuousOn
  have hK₀c : IsCompact K₀ := isCompact_Icc.image_of_continuousOn hcont
  have hK₀U : K₀ ⊆ U := by
    rintro _ ⟨t, ht, rfl⟩
    exact (hR₁ _ (by simp; linarith [ht.1]) (hreal t)).1
  -- uniform convergence on `K₀` (Vitali on `U`)
  have hK₀ne : (K₀).Nonempty := ⟨_, R₁ + 1, ⟨le_rfl, by linarith⟩, rfl⟩
  obtain ⟨x₀, hx₀⟩ := hK₀ne
  set B₀ : ℝ := ‖c‖ + 3 with hB₀
  have hB₀pos : 0 < B₀ := by positivity
  have hUK : ∀ w ∈ U, ∀ n : ℕ, ‖(Tantibar c)^[10 * n] w‖ ≤ ‖c‖ + 2 := fun w hw n =>
    norm_le_of_mem_filledJulia (iterate_mem_filledJulia (mem_filledJulia_of_tendsto (hUz w hw)) _)
  set Gn : ℕ → ℂ → ℂ := fun n w => (Tantibar c)^[10 * n] w / B₀ with hGn
  have hGd : ∀ n : ℕ, DifferentiableOn ℂ (Gn n) U := by
    intro n
    have : Differentiable ℂ ((Tantibar c)^[10 * n]) := by
      rw [show 10 * n = 2 * (5 * n) by ring]
      exact differentiable_iterate_two_mul c (5 * n)
    exact (this.div_const _).differentiableOn
  have hGmaps : ∀ n : ℕ, MapsTo (Gn n) U (closedBall 0 1) := by
    intro n w hw
    rw [mem_closedBall, dist_zero_right, hGn, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hB₀pos, div_le_one hB₀pos]
    have := hUK w hw n
    linarith
  have hvit := tendstoLocallyUniformlyOn_of_bounded hUo hUc (hK₀U hx₀)
    (f := fun _ => z / B₀) (differentiableOn_const _)
    (Eventually.of_forall fun n => ⟨hGd n, hGmaps n⟩)
    (Filter.eventually_of_mem (hUo.mem_nhds (hK₀U hx₀)) fun u hu => (hUz u hu).div_const _)
  have hunif := ((tendstoLocallyUniformlyOn_iff_forall_isCompact hUo).mp hvit) K₀ hK₀U hK₀c
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hunif (ε / B₀)
    (div_pos hε hB₀pos))
  filter_upwards [eventually_ge_atTop (R₁ + 1 + N)] with t ht
  -- `t = s + n` with `s` in the base segment
  set n : ℕ := ⌊t - (R₁ + 1)⌋₊ with hn
  have hn1 : (n : ℝ) ≤ t - (R₁ + 1) := Nat.floor_le (by linarith)
  have hn2 : t - (R₁ + 1) < n + 1 := Nat.lt_floor_add_one _
  have hnN : N ≤ n := by
    have : (N : ℝ) ≤ n := by
      have := Nat.floor_le (show 0 ≤ t - (R₁ + 1) by linarith)
      have h3 : (N : ℝ) ≤ t - (R₁ + 1) := by linarith
      exact_mod_cast Nat.le_floor h3
    exact_mod_cast this
  set s : ℝ := t - n with hs
  have hsI : s ∈ Icc (R₁ + 1) (R₁ + 2) := ⟨by rw [hs]; linarith, by rw [hs]; linarith⟩
  have hiter : ∀ m : ℕ, (Tantibar c)^[10 * m] (χ s) = χ ((s : ℂ) + m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show 10 * (m + 1) = 10 + 10 * m by ring, Function.iterate_add_apply, ih,
        hχF _ (hS _ (by simpa using hh)) (hS _ (by simpa using hh))]
      push_cast
      ring_nf
  have h1 := hN n hnN (χ s) ⟨s, hsI, rfl⟩
  rw [hGn] at h1
  simp only at h1
  rw [hiter, dist_eq_norm, ← sub_div, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hB₀pos, div_lt_div_iff_of_pos_right hB₀pos] at h1
  rw [dist_eq_norm]
  have he : (s : ℂ) + n = (t : ℂ) := by rw [hs]; push_cast; ring
  rw [he] at h1
  rw [← norm_neg]
  convert h1 using 2
  ring

/-- **The analytic data of a strip end**, in the form used by the Jordan-loop argument. -/
theorem stripEnd_data {c z : ℂ} {Φ : ℂ → ℂ} {U : Set ℂ} (hA : Att c z Φ U) {h : ℝ}
    (hh : 0 < h) {P : ℂ} (hend : IsStripEnd c Φ U h P) :
    ∃ χ : ℂ → ℂ, DifferentiableOn ℂ χ {ζ : ℂ | |ζ.im| < h} ∧ InjOn χ {ζ : ℂ | |ζ.im| < h} ∧
      (∀ ζ : ℂ, |ζ.im| < h → (Tantibar c)^[10] (χ ζ) = χ (ζ + 1)) ∧
      (∀ ζ : ℂ, |ζ.im| < h → (Tantibar c)^[5] (χ ζ) = χ (conj ζ + 1 / 2)) ∧
      (∀ ζ : ℂ, |ζ.im| < h → Tendsto (fun n : ℕ => (Tantibar c)^[10 * n] (χ ζ)) atTop (𝓝 z)) ∧
      Tendsto (fun t : ℝ => χ t) atTop (𝓝 z) ∧ Tendsto (fun t : ℝ => χ t) atBot (𝓝 P) := by
  obtain ⟨χ, S, hSo, hχd, hχi, hχF, hS, hlim, R₁, hR₁⟩ := hend
  have hA₀ := hA
  obtain ⟨-, -, -, hUz, -, -, -, -, -⟩ := hA
  have hTS : {ζ : ℂ | |ζ.im| < h} ⊆ S := fun ζ hζ => hS ζ hζ
  have hF : ∀ ζ : ℂ, |ζ.im| < h → (Tantibar c)^[10] (χ ζ) = χ (ζ + 1) := fun ζ hζ =>
    hχF ζ (hS ζ hζ) (hS _ (by simpa using hζ))
  have hbasin : ∀ ζ : ℂ, |ζ.im| < h →
      Tendsto (fun n : ℕ => (Tantibar c)^[10 * n] (χ ζ)) atTop (𝓝 z) := by
    intro ζ hζ
    obtain ⟨n₀, hn₀⟩ := exists_nat_gt (R₁ - ζ.re)
    have hre : R₁ < (ζ + n₀).re := by rw [Complex.add_re, Complex.natCast_re]; linarith
    have hiter : ∀ n : ℕ, (Tantibar c)^[10 * n] (χ ζ) = χ (ζ + n) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [show 10 * (n + 1) = 10 + 10 * n by ring, Function.iterate_add_apply, ih,
          hF _ (by simpa using hζ)]
        push_cast
        ring_nf
    have hU : χ (ζ + n₀) ∈ U := (hR₁ _ hre (by simpa using hζ)).1
    have h1 := hUz _ hU
    have hshift : Tendsto (fun n : ℕ => (Tantibar c)^[10 * (n + n₀)] (χ ζ)) atTop (𝓝 z) := by
      refine h1.congr (fun n => ?_)
      rw [← hiter n₀, ← Function.iterate_add_apply,
        show 10 * n + 10 * n₀ = 10 * (n + n₀) by ring]
    exact (tendsto_add_atTop_iff_nat n₀).mp hshift
  refine ⟨χ, hχd.mono hTS, hχi.mono hTS, hF,
    strip_half_return hA₀ hh hχd hS hSo hR₁, hbasin,
    strip_right_end hA₀ hh hχd hSo hχF hS hR₁, ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨x₀, hx₀⟩ := hlim (h / 2) (by linarith) ε hε
  filter_upwards [eventually_le_atBot x₀] with t ht
  rw [dist_eq_norm]
  exact hx₀ _ (by simpa using ht) (by simp; linarith)

end Submission.Obl.attachment_periodic_access_height
