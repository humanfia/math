import Submission.Port.RealIrreducible
import Mathlib
import Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation.GreenPole

/-!
# A simply connected surface with a bounded nonconstant holomorphic function embeds in the disk

Let `X` be a connected, simply connected Riemann surface carrying a bounded nonconstant
holomorphic function `f`. For every pole `p`, the Green function `green p` exists
(`GreenPerron.lean`, with the majorant `-log ‖M ∘ f‖` for a disk automorphism `M` sending `f p`
to `0`), and it is `-log ‖φ_p‖` for a holomorphic `φ_p` vanishing at `p` (multiplicative
conjugate, `GreenConjugate.lean`).

* **Reciprocity** `green a b = green b a`: minimality of `green a` against
  `M ∘ φ_b`, where `M` sends `φ_b a` to `0`, gives `green a b ≤ green b a`.
* **Injectivity** of `φ_p`: if `φ_p a = φ_p b = w` with `a ≠ b`, then `ψ = M_w ∘ φ_p` vanishes at
  `a` and `b`; `k = -log ‖ψ‖ - green a` is nonnegative harmonic off `a` and the zeros of `ψ`,
  vanishes at `p` by reciprocity, hence vanishes identically on `X \ {a}` (strong minimum
  principle), which is impossible near the zero `b` of `ψ`, where `k → +∞`.
-/

open Set Filter Topology Metric Rado
open ComplexConjugate

namespace Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation

section Mobius

/-- The disk automorphism `w ↦ (w - a) / (1 - conj a * w)`, sending `a` to `0`. -/
noncomputable def mobius (a w : ℂ) : ℂ := (w - a) / (1 - conj a * w)

theorem mobius_denom_ne_zero {a w : ℂ} (ha : ‖a‖ < 1) (hw : ‖w‖ ≤ 1) : 1 - conj a * w ≠ 0 := by
  intro h
  have h1 : conj a * w = 1 := (sub_eq_zero.mp h).symm
  have h2 : ‖conj a * w‖ < 1 := by
    rw [norm_mul, Complex.norm_conj]
    calc ‖a‖ * ‖w‖ ≤ ‖a‖ * 1 := mul_le_mul_of_nonneg_left hw (norm_nonneg a)
      _ < 1 := by rw [mul_one]; exact ha
  rw [h1, norm_one] at h2
  exact lt_irrefl _ h2

theorem norm_sub_le_norm_one_sub {a w : ℂ} (ha : ‖a‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    ‖w - a‖ ≤ ‖1 - conj a * w‖ := by
  have key : ‖1 - conj a * w‖ ^ 2 - ‖w - a‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖w‖ ^ 2) := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.one_re,
      Complex.one_im]
    ring
  have h1 : 0 ≤ (1 - ‖a‖ ^ 2) * (1 - ‖w‖ ^ 2) :=
    mul_nonneg (by nlinarith [norm_nonneg a]) (by nlinarith [norm_nonneg w])
  have h2 : ‖w - a‖ ^ 2 ≤ ‖1 - conj a * w‖ ^ 2 := by linarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h2

theorem norm_mobius_le_one {a w : ℂ} (ha : ‖a‖ < 1) (hw : ‖w‖ ≤ 1) : ‖mobius a w‖ ≤ 1 := by
  rw [mobius, norm_div]
  exact div_le_one_of_le₀ (norm_sub_le_norm_one_sub ha.le hw) (norm_nonneg _)

theorem mobius_self (a : ℂ) : mobius a a = 0 := by simp [mobius]

theorem mobius_zero (a : ℂ) : mobius a 0 = -a := by simp [mobius]

theorem mobius_eq_zero_iff {a w : ℂ} (ha : ‖a‖ < 1) (hw : ‖w‖ ≤ 1) :
    mobius a w = 0 ↔ w = a := by
  rw [mobius, div_eq_zero_iff, sub_eq_zero]
  exact ⟨fun h ↦ h.resolve_right (mobius_denom_ne_zero ha hw), Or.inl⟩

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

theorem holomorphicOn_mobius_comp {ψ : X → ℂ} {s : Set X} (hψ : HolomorphicOn ψ s) {a : ℂ}
    (ha : ‖a‖ < 1) (hψ1 : ∀ x ∈ s, ‖ψ x‖ ≤ 1) : HolomorphicOn (fun x ↦ mobius a (ψ x)) s := by
  intro x hx
  have h1 := hψ x hx
  have hden : (fun z ↦ 1 - conj a * (ψ ∘ (chartAt ℂ x).symm) z) (chartAt ℂ x x) ≠ 0 := by
    simp only [Function.comp_apply, (chartAt ℂ x).left_inv (mem_chart_source ℂ x)]
    exact mobius_denom_ne_zero ha (hψ1 x hx)
  exact (h1.sub analyticAt_const).div (analyticAt_const.sub (analyticAt_const.mul h1)) hden

end Mobius

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- The data of the construction: a holomorphic `f` with values in the open unit disk which is
not constant. -/
structure DiskData (f : X → ℂ) : Prop where
  holo : HolomorphicOn f univ
  norm_lt : ∀ x, ‖f x‖ < 1
  nonconst : ∃ x y, f x ≠ f y

section DiskData

variable {f : X → ℂ}

theorem DiskData.holo_mobius (hf : DiskData f) (q : X) :
    HolomorphicOn (fun x ↦ mobius (f q) (f x)) univ :=
  holomorphicOn_mobius_comp hf.holo (hf.norm_lt q) fun x _ ↦ (hf.norm_lt x).le

theorem DiskData.norm_mobius_le (hf : DiskData f) (q x : X) : ‖mobius (f q) (f x)‖ ≤ 1 :=
  norm_mobius_le_one (hf.norm_lt q) (hf.norm_lt x).le

theorem DiskData.exists_mobius_ne (hf : DiskData f) (q : X) : ∃ x, mobius (f q) (f x) ≠ 0 := by
  obtain ⟨x, y, hxy⟩ := hf.nonconst
  by_contra h
  push Not at h
  have hx := (mobius_eq_zero_iff (hf.norm_lt q) (hf.norm_lt x).le).mp (h x)
  have hy := (mobius_eq_zero_iff (hf.norm_lt q) (hf.norm_lt y).le).mp (h y)
  exact hxy (hx.trans hy.symm)

end DiskData

variable [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] [T2Space X] [ConnectedSpace X]

section Conjugate

variable {p : X} {F : X → ℂ}

/-- The multiplicative conjugate of the Green function. -/
theorem exists_green_conjugate [SimplyConnectedSpace X] (hF : HolomorphicOn F univ)
    (hF1 : ∀ x, ‖F x‖ ≤ 1) (hFp : F p = 0) (hFne : ∃ x, F x ≠ 0) :
    ∃ φ : X → ℂ, HolomorphicOn φ univ ∧ φ p = 0 ∧
      ∀ x, x ≠ p → ‖φ x‖ = Real.exp (-green p x) := by
  have : SimplyConnectedSpace (univ : Set X) :=
    (Homeomorph.Set.univ X).toHomotopyEquiv.simplyConnectedSpace
  obtain ⟨V₀, hV₀, hpV₀, hV₀s, h, hh, hsing⟩ := exists_harmonic_green_add_log hF hF1 hFp hFne
  have hg : SurfaceHarmonicOn (green p) (univ \ {p}) := by
    rw [← compl_eq_univ_sdiff]; exact surfaceHarmonicOn_green hF hF1 hFp hFne
  obtain ⟨φ, hφ, hφp, hφn⟩ := exists_holomorphic_norm_eq_exp_neg isOpen_univ (mem_univ p) hV₀ hpV₀
    (subset_univ _) hV₀s hg hh hsing
  exact ⟨φ, hφ, hφp, fun x hx ↦ hφn x (mem_univ x) hx⟩

end Conjugate

section Embedding

variable {f : X → ℂ}

theorem DiskData.surfaceHarmonicOn_green (hf : DiskData f) (q : X) :
    SurfaceHarmonicOn (green q) {q}ᶜ :=
  Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation.surfaceHarmonicOn_green (hf.holo_mobius q)
    (hf.norm_mobius_le q) (mobius_self _) (hf.exists_mobius_ne q)

theorem DiskData.green_pos (hf : DiskData f) {q x : X} (hx : x ≠ q) : 0 < green q x :=
  Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation.green_pos (hf.holo_mobius q)
    (hf.norm_mobius_le q) (mobius_self _) (hf.exists_mobius_ne q) hx

theorem DiskData.exists_conjugate [SimplyConnectedSpace X] (hf : DiskData f) (q : X) :
    ∃ φ : X → ℂ, HolomorphicOn φ univ ∧ φ q = 0 ∧
      ∀ x, x ≠ q → ‖φ x‖ = Real.exp (-green q x) :=
  exists_green_conjugate (hf.holo_mobius q) (hf.norm_mobius_le q) (mobius_self _)
    (hf.exists_mobius_ne q)

/-- Properties of a multiplicative conjugate of the Green function. -/
structure IsGreenConjugate (q : X) (φ : X → ℂ) : Prop where
  holo : HolomorphicOn φ univ
  zero : φ q = 0
  norm_eq : ∀ x, x ≠ q → ‖φ x‖ = Real.exp (-green q x)

theorem IsGreenConjugate.norm_le_one (hf : DiskData f) {q : X} {φ : X → ℂ}
    (hφ : IsGreenConjugate q φ) (x : X) : ‖φ x‖ ≤ 1 := by
  by_cases hx : x = q
  · rw [hx, hφ.zero, norm_zero]; exact zero_le_one
  · rw [hφ.norm_eq x hx, Real.exp_le_one_iff, neg_nonpos]
    exact (hf.green_pos hx).le

theorem IsGreenConjugate.norm_lt_one (hf : DiskData f) {q : X} {φ : X → ℂ}
    (hφ : IsGreenConjugate q φ) (x : X) : ‖φ x‖ < 1 := by
  by_cases hx : x = q
  · rw [hx, hφ.zero, norm_zero]; exact zero_lt_one
  · rw [hφ.norm_eq x hx, Real.exp_lt_one_iff, neg_lt_zero]
    exact hf.green_pos hx

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] [T2Space X] [ConnectedSpace X] in
theorem IsGreenConjugate.ne_zero {q : X} {φ : X → ℂ} (hφ : IsGreenConjugate q φ) {x : X}
    (hx : x ≠ q) : φ x ≠ 0 := by
  intro h
  have := hφ.norm_eq x hx
  rw [h, norm_zero] at this
  exact (Real.exp_pos _).ne this

/-- Half of the **reciprocity** of the Green function. -/
theorem green_le_green_swap (hf : DiskData f) {a b : X} (hab : a ≠ b) {φ : X → ℂ}
    (hφ : IsGreenConjugate b φ) : green a b ≤ green b a := by
  set w := φ a with hw
  have hw1 : ‖w‖ < 1 := hφ.norm_lt_one hf a
  have hw0 : w ≠ 0 := hφ.ne_zero hab
  set ψ : X → ℂ := fun x ↦ mobius w (φ x) with hψ
  have hψh : HolomorphicOn ψ univ :=
    holomorphicOn_mobius_comp hφ.holo hw1 fun x _ ↦ hφ.norm_le_one hf x
  have hψ1 : ∀ x, ‖ψ x‖ ≤ 1 := fun x ↦ norm_mobius_le_one hw1 (hφ.norm_le_one hf x)
  have hψa : ψ a = 0 := mobius_self w
  have hψb : ψ b = -w := by simp only [hψ, hφ.zero, mobius_zero]
  have hψb0 : ψ b ≠ 0 := by rw [hψb]; exact neg_ne_zero.mpr hw0
  have := green_le_neg_log_norm hψh hψ1 hψa hab.symm hψb0
  rw [hψb, norm_neg, hw, hφ.norm_eq a hab, Real.log_exp, neg_neg] at this
  exact this

/-- **Reciprocity** of the Green function. -/
theorem green_symm [SimplyConnectedSpace X] (hf : DiskData f) {a b : X} (hab : a ≠ b) :
    green a b = green b a := by
  obtain ⟨φa, h1, h2, h3⟩ := hf.exists_conjugate a
  obtain ⟨φb, h1', h2', h3'⟩ := hf.exists_conjugate b
  exact le_antisymm (green_le_green_swap hf hab ⟨h1', h2', h3'⟩)
    (green_le_green_swap hf hab.symm ⟨h1, h2, h3⟩)

/-- **Injectivity** of the multiplicative conjugate of the Green function. -/
theorem IsGreenConjugate.injective [SimplyConnectedSpace X] (hf : DiskData f) {p : X}
    {φ : X → ℂ} (hφ : IsGreenConjugate p φ) : Function.Injective φ := by
  -- it suffices to treat two distinct points `a ≠ p`, `b`
  suffices key : ∀ a b, a ≠ p → a ≠ b → φ a ≠ φ b by
    intro a b hab
    by_contra hne
    by_cases hap : a = p
    · have hbp : b ≠ p := fun h ↦ hne (hap.trans h.symm)
      exact key b a hbp (Ne.symm hne) hab.symm
    · exact key a b hap hne hab
  intro a b hap hab heq
  set w := φ a with hw
  have hw1 : ‖w‖ < 1 := hφ.norm_lt_one hf a
  have hw0 : w ≠ 0 := hφ.ne_zero hap
  set ψ : X → ℂ := fun x ↦ mobius w (φ x) with hψ
  have hψh : HolomorphicOn ψ univ :=
    holomorphicOn_mobius_comp hφ.holo hw1 fun x _ ↦ hφ.norm_le_one hf x
  have hψ1 : ∀ x, ‖ψ x‖ ≤ 1 := fun x ↦ norm_mobius_le_one hw1 (hφ.norm_le_one hf x)
  have hψa : ψ a = 0 := mobius_self w
  have hψb : ψ b = 0 := by simp only [hψ, ← heq, mobius_self]
  have hψp : ψ p = -w := by simp only [hψ, hφ.zero, mobius_zero]
  have hψp0 : ψ p ≠ 0 := by rw [hψp]; exact neg_ne_zero.mpr hw0
  have hψc : Continuous ψ := continuousOn_univ.mp hψh.continuousOn
  -- the nonnegative harmonic function `k = -log ‖ψ‖ - green a`
  set W : Set X := {x | x ≠ a ∧ ψ x ≠ 0} with hWdef
  have hWo : IsOpen W := isOpen_ne.inter (isOpen_ne_fun hψc continuous_const)
  set k : X → ℝ := fun x ↦ -Real.log ‖ψ x‖ - green a x with hkdef
  have hk : SurfaceHarmonicOn k W := by
    have h1 : SurfaceHarmonicOn (fun x ↦ Real.log ‖ψ x‖) W :=
      surfaceHarmonicOn_log_norm (hψh.mono (subset_univ _)) fun x hx ↦ hx.2
    have h2 := surfaceHarmonicOn_sub (surfaceHarmonicOn_const_mul (-1) h1)
      ((hf.surfaceHarmonicOn_green a).mono fun x hx ↦ hx.1)
    refine surfaceHarmonicOn_congr hWo h2 fun x _ ↦ ?_
    simp only [hkdef]; ring
  have hk0 : ∀ x ∈ W, 0 ≤ k x := fun x hx ↦ by
    have := green_le_neg_log_norm hψh hψ1 hψa hx.1 hx.2
    simp only [hkdef]; linarith
  have hpW : p ∈ W := ⟨Ne.symm hap, hψp0⟩
  have hkp : k p = 0 := by
    have hrec := green_symm hf (Ne.symm hap)
    simp only [hkdef, hψp, norm_neg, hw, hφ.norm_eq a hap, Real.log_exp, neg_neg]
    rw [hrec, sub_self]
  have hholes : ∀ y ∈ ({a}ᶜ : Set X) \ W, ∀ᶠ z in 𝓝 y, z ∈ W → 1 ≤ k z := by
    rintro y ⟨hya, hyW⟩
    have hya' : y ≠ a := hya
    have hy0 : ψ y = 0 := by
      by_contra h
      exact hyW ⟨hya', h⟩
    have hgc : ContinuousAt (green a) y := (hf.surfaceHarmonicOn_green a).continuousOn.continuousAt
      (isOpen_compl_singleton.mem_nhds hya')
    have h1 : ∀ᶠ z in 𝓝 y, green a z < green a y + 1 :=
      hgc.eventually (eventually_lt_nhds (lt_add_one _))
    have h2 : ∀ᶠ z in 𝓝 y, ‖ψ z‖ < Real.exp (-(green a y + 2)) := by
      have := (hψc.tendsto y).norm
      rw [hy0, norm_zero] at this
      exact this.eventually (eventually_lt_nhds (Real.exp_pos _))
    filter_upwards [h1, h2] with z hz1 hz2 hzW
    have hpos : 0 < ‖ψ z‖ := norm_pos_iff.mpr hzW.2
    have h3 : Real.log ‖ψ z‖ ≤ -(green a y + 2) := by
      have := Real.log_le_log hpos hz2.le
      rwa [Real.log_exp] at this
    simp only [hkdef]
    linarith
  obtain ⟨hsub, -⟩ := eq_zero_of_harmonic_nonneg
    (isConnected_compl_singleton_of_surface a).isPreconnected hWo (fun x hx ↦ hx.1) hk hk0
    hholes hpW hkp
  exact (hsub (Ne.symm hab : b ≠ a)).2 hψb

/-- The conjugate has a simple zero at the pole. -/
theorem IsGreenConjugate.deriv_ne_zero (hf : DiskData f) {p : X} {φ : X → ℂ}
    (hφ : IsGreenConjugate p φ) : deriv (φ ∘ (chartAt ℂ p).symm) (chartAt ℂ p p) ≠ 0 := by
  obtain ⟨V₀, hV₀, hpV₀, hV₀s, h, hh, hsing⟩ := exists_harmonic_green_add_log
    (hf.holo_mobius p) (hf.norm_mobius_le p) (mobius_self _) (hf.exists_mobius_ne p)
  have hpζ : p ∈ (chartAt ℂ p).source := mem_chart_source ℂ p
  have hhc : ContinuousAt h p := hh.continuousOn.continuousAt (hV₀.mem_nhds hpV₀)
  set m := Real.exp (-(h p + 1)) with hmdef
  have hm : 0 < m := Real.exp_pos _
  have hlow : ∀ᶠ z in 𝓝[≠] (chartAt ℂ p p),
      m * ‖z - chartAt ℂ p p‖ ≤ ‖(φ ∘ (chartAt ℂ p).symm) z‖ := by
    have hev : ∀ᶠ x in 𝓝 p, x ∈ V₀ ∧ h x < h p + 1 := by
      filter_upwards [hV₀.mem_nhds hpV₀, hhc.eventually (eventually_lt_nhds (lt_add_one _))]
        with x h1 h2
      exact ⟨h1, h2⟩
    filter_upwards [(tendsto_chart_symm_nhdsNE p).eventually (nhdsWithin_le_nhds hev),
      self_mem_nhdsWithin, nhdsWithin_le_nhds ((chartAt ℂ p).open_target.mem_nhds
        ((chartAt ℂ p).map_source hpζ))] with z hz hzc hzt
    have hxp : (chartAt ℂ p).symm z ≠ p := chart_symm_ne_of_ne hzt hzc
    have hnorm := hφ.norm_eq _ hxp
    rw [hsing _ hz.1 hxp, (chartAt ℂ p).right_inv hzt] at hnorm
    have hpos : 0 < ‖z - chartAt ℂ p p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzc)
    rw [Function.comp_apply, hnorm, neg_sub, Real.exp_sub, Real.exp_log hpos,
      le_div_iff₀ (Real.exp_pos _)]
    have : m * Real.exp (h ((chartAt ℂ p).symm z)) ≤ 1 := by
      rw [hmdef, ← Real.exp_add]
      exact Real.exp_le_one_iff.mpr (by linarith [hz.2])
    nlinarith
  intro hder
  have hdiff : DifferentiableAt ℂ (φ ∘ (chartAt ℂ p).symm) (chartAt ℂ p p) :=
    (hφ.holo p (mem_univ p)).differentiableAt
  have hD : HasDerivAt (φ ∘ (chartAt ℂ p).symm) 0 (chartAt ℂ p p) := hder ▸ hdiff.hasDerivAt
  have hsmall := (hasDerivAt_iff_isLittleO.mp hD).def (by positivity : (0 : ℝ) < m / 2)
  have hval : (φ ∘ (chartAt ℂ p).symm) (chartAt ℂ p p) = 0 := by
    simp [(chartAt ℂ p).left_inv hpζ, hφ.zero]
  have hsmall' : ∀ᶠ z in 𝓝[≠] (chartAt ℂ p p), ‖(φ ∘ (chartAt ℂ p).symm) z -
      (φ ∘ (chartAt ℂ p).symm) (chartAt ℂ p p) - (z - chartAt ℂ p p) • (0 : ℂ)‖ ≤
        m / 2 * ‖z - chartAt ℂ p p‖ := nhdsWithin_le_nhds hsmall
  obtain ⟨z, hz1, hz2, hz3⟩ := (hsmall'.and (hlow.and self_mem_nhdsWithin)).exists
  rw [hval, smul_zero, sub_zero, sub_zero] at hz1
  have hpos : 0 < ‖z - chartAt ℂ p p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz3)
  nlinarith

/-- **Embedding into the disk.** A connected, simply connected Riemann surface carrying a
bounded nonconstant holomorphic function has an injective holomorphic map into the unit disk,
sending a given point `p` to `0`, with nonzero derivative at `p`. -/
theorem exists_injective_holomorphic_to_disk [SimplyConnectedSpace X] {f : X → ℂ}
    (hf : HolomorphicOn f univ) (hfb : ∃ B, ∀ x, ‖f x‖ ≤ B) (hfc : ∃ x y, f x ≠ f y) (p : X) :
    ∃ φ : X → ℂ, HolomorphicOn φ univ ∧ Function.Injective φ ∧ (∀ x, ‖φ x‖ < 1) ∧ φ p = 0 ∧
      deriv (φ ∘ (chartAt ℂ p).symm) (chartAt ℂ p p) ≠ 0 := by
  obtain ⟨B, hB⟩ := hfb
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB p)
  have hB1 : (0 : ℝ) < B + 1 := by linarith
  have hd : DiskData (fun x ↦ ((B + 1 : ℝ) : ℂ)⁻¹ * f x) := by
    refine ⟨holomorphicOn_const_mul _ hf, fun x ↦ ?_, ?_⟩
    · rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hB1,
        inv_mul_lt_iff₀ hB1]
      linarith [hB x]
    · obtain ⟨x, y, hxy⟩ := hfc
      refine ⟨x, y, fun h ↦ hxy ?_⟩
      have hne : ((B + 1 : ℝ) : ℂ)⁻¹ ≠ 0 :=
        inv_ne_zero (Complex.ofReal_ne_zero.mpr hB1.ne')
      exact mul_left_cancel₀ hne h
  obtain ⟨φ, h1, h2, h3⟩ := hd.exists_conjugate p
  have hφ : IsGreenConjugate p φ := ⟨h1, h2, h3⟩
  exact ⟨φ, h1, hφ.injective hd, hφ.norm_lt_one hd, h2, hφ.deriv_ne_zero hd⟩

end Embedding

end Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation
