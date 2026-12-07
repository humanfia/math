import Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound.ArcLength
import Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound.Stokes

open Set MeasureTheory

namespace Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound

lemma signedBoundaryArea_eq_integral_re_im {f f' : ℝ → ℂ}
    (hf : Continuous f) (hf' : Continuous f')
    (hd : ∀ x, HasDerivAt f (f' x) x) (hperiod : f (2 * Real.pi) = f 0) :
    signedBoundaryArea f f' =
      ∫ x in (0 : ℝ)..(2 * Real.pi), (f x).re * (f' x).im := by
  have hdre (x : ℝ) := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hd x)
  have hdim (x : ℝ) := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (hd x)
  have hiA : IntervalIntegrable (fun x => (f x).re * (f' x).im) volume 0 (2 * Real.pi) :=
    ((Complex.continuous_re.comp hf).mul (Complex.continuous_im.comp hf')).intervalIntegrable _ _
  have hiB : IntervalIntegrable (fun x => (f' x).re * (f x).im) volume 0 (2 * Real.pi) :=
    ((Complex.continuous_re.comp hf').mul (Complex.continuous_im.comp hf)).intervalIntegrable _ _
  have hsum := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0 : ℝ)) (b := 2 * Real.pi) (fun x _ => (hdre x).mul (hdim x)) (hiB.add hiA)
  simp only [Pi.mul_apply, Function.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply, hperiod,
    sub_self] at hsum
  erw [intervalIntegral.integral_add hiB hiA] at hsum
  have hcross (x : ℝ) : (star (f x) * f' x).im =
      (f x).re * (f' x).im - (f' x).re * (f x).im := by
    simp
    ring
  unfold signedBoundaryArea
  simp_rw [hcross]
  rw [intervalIntegral.integral_sub hiA hiB]
  linarith

/-- The planar inequality for the signed Jacobian area of a smooth disk map.
The regularity assumption is only on its boundary. -/
theorem planar_disk_isoperimetric {a b : ℝ × ℝ → ℝ}
    (ha : ContDiff ℝ 2 a) (hb : ContDiff ℝ 2 b)
    (hregular : ∀ θ : ℝ,
      (fderiv ℝ a (Real.cos θ, Real.sin θ) (-Real.sin θ, Real.cos θ) : ℂ) +
        (fderiv ℝ b (Real.cos θ, Real.sin θ) (-Real.sin θ, Real.cos θ) : ℂ) * Complex.I ≠ 0) :
    4 * Real.pi * |∫ p in {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1}, planarJacobian a b p| ≤
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖(fderiv ℝ a (Real.cos θ, Real.sin θ) (-Real.sin θ, Real.cos θ) : ℂ) +
          (fderiv ℝ b (Real.cos θ, Real.sin θ) (-Real.sin θ, Real.cos θ) : ℂ) * Complex.I‖) ^ 2 := by
  let c : ℝ → ℝ × ℝ := fun θ => (Real.cos θ, Real.sin θ)
  let v : ℝ → ℝ × ℝ := fun θ => (-Real.sin θ, Real.cos θ)
  let f : ℝ → ℂ := fun θ => (a (c θ) : ℂ) + (b (c θ) : ℂ) * Complex.I
  let f' : ℝ → ℂ := fun θ => (fderiv ℝ a (c θ) (v θ) : ℂ) +
    (fderiv ℝ b (c θ) (v θ) : ℂ) * Complex.I
  have hc : Continuous c := Real.continuous_cos.prodMk Real.continuous_sin
  have hv : Continuous v := Real.continuous_sin.neg.prodMk Real.continuous_cos
  have hcd (θ : ℝ) : HasDerivAt c (v θ) θ :=
    (Real.hasDerivAt_cos θ).prodMk (Real.hasDerivAt_sin θ)
  have hd (θ : ℝ) : HasDerivAt f (f' θ) θ := by
    have hda := (ha.differentiable (by norm_num) (c θ)).hasFDerivAt.comp_hasDerivAt θ (hcd θ)
    have hdb := (hb.differentiable (by norm_num) (c θ)).hasFDerivAt.comp_hasDerivAt θ (hcd θ)
    exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt θ hda).add
      ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt θ hdb).mul_const Complex.I)
  have hfc : Continuous f := continuous_iff_continuousAt.mpr (fun θ => (hd θ).continuousAt)
  have hf'c : Continuous f' :=
    (Complex.continuous_ofReal.comp
      (((ha.continuous_fderiv (by norm_num)).comp hc).clm_apply hv)).add
    ((Complex.continuous_ofReal.comp
      (((hb.continuous_fderiv (by norm_num)).comp hc).clm_apply hv)).mul continuous_const)
  have hp : Function.Periodic f (2 * Real.pi) := by
    intro θ
    simp [f, c, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hI : Function.Periodic (fun θ => a (c θ) * fderiv ℝ b (c θ) (v θ)) (2 * Real.pi) := by
    intro θ
    simp [c, v, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hshift := hI.intervalIntegral_add_eq (-Real.pi) 0
  have he : -Real.pi + 2 * Real.pi = Real.pi := by ring
  rw [he, zero_add] at hshift
  have harea : (∫ p in {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1}, planarJacobian a b p) =
      signedBoundaryArea f f' := by
    rw [integral_unitDisk_planarJacobian ha hb]
    change (∫ θ in -Real.pi..Real.pi, a (c θ) * fderiv ℝ b (c θ) (v θ)) = _
    rw [hshift, signedBoundaryArea_eq_integral_re_im hfc hf'c hd (by simpa using hp 0)]
    simp [f, f']
  rw [harea]
  exact signedBoundaryArea_isoperimetric hf'c hd hp hregular

lemma convex_euclidean_unitDisk :
    Convex ℝ {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1} := by
  intro x hx y hy u v hu hv huv
  change (u * x.1 + v * y.1) ^ 2 + (u * x.2 + v * y.2) ^ 2 ≤ 1
  have hid : (u * x.1 + v * y.1) ^ 2 + (u * x.2 + v * y.2) ^ 2 =
      u * (x.1 ^ 2 + x.2 ^ 2) + v * (y.1 ^ 2 + y.2 ^ 2) -
        u * v * ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2) := by
    have h : v = 1 - u := by linarith
    rw [h]
    ring
  rw [hid]
  have hx' := mul_le_mul_of_nonneg_left hx hu
  have hy' := mul_le_mul_of_nonneg_left hy hv
  have herror : 0 ≤ u * v * ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2) := by positivity
  nlinarith

lemma integral_abs_eq_abs_integral_of_nonvanishing
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] {μ : Measure X}
    {S : Set X} (hS : MeasurableSet S) (hconn : IsPreconnected S)
    {f : X → ℝ} (hf : ContinuousOn f S) (hne : ∀ x ∈ S, f x ≠ 0) :
    (∫ x in S, |f x| ∂μ) = |∫ x in S, f x ∂μ| := by
  by_cases hpos : ∀ x ∈ S, 0 ≤ f x
  · rw [setIntegral_congr_fun hS (fun x hx => abs_of_nonneg (hpos x hx))]
    exact (abs_of_nonneg (setIntegral_nonneg hS hpos)).symm
  · push Not at hpos
    obtain ⟨x, hx, hneg⟩ := hpos
    have hnonpos : ∀ y ∈ S, f y ≤ 0 := by
      intro y hy
      by_contra h
      have hypos : 0 < f y := lt_of_not_ge h
      obtain ⟨z, hz, hz0⟩ := hconn.intermediate_value hx hy hf ⟨hneg.le, hypos.le⟩
      exact hne z hz hz0
    rw [setIntegral_congr_fun hS (fun y hy => abs_of_nonpos (hnonpos y hy)), integral_neg]
    exact (abs_of_nonpos (setIntegral_nonpos hS hnonpos)).symm

lemma planar_direction_ne_zero (A B : ℝ × ℝ →L[ℝ] ℝ)
    (hdet : A (1, 0) * B (0, 1) - A (0, 1) * B (1, 0) ≠ 0)
    {v : ℝ × ℝ} (hv : v ≠ 0) : (A v : ℂ) + (B v : ℂ) * Complex.I ≠ 0 := by
  intro h
  have hA : A v = 0 := by have hh := congrArg Complex.re h; simpa using hh
  have hB : B v = 0 := by have hh := congrArg Complex.im h; simpa using hh
  have hdecomp : v = v.1 • ((1, 0) : ℝ × ℝ) + v.2 • ((0, 1) : ℝ × ℝ) := by
    ext <;> simp
  have he (C : ℝ × ℝ →L[ℝ] ℝ) : C v = v.1 * C (1, 0) + v.2 * C (0, 1) := by
    calc
      C v = C (v.1 • ((1, 0) : ℝ × ℝ) + v.2 • ((0, 1) : ℝ × ℝ)) := congrArg C hdecomp
      _ = _ := by rw [map_add, map_smul, map_smul]; rfl
  have h1 : (A (1, 0) * B (0, 1) - A (0, 1) * B (1, 0)) * v.1 = 0 := by
    calc
      _ = A v * B (0, 1) - B v * A (0, 1) := by rw [he A, he B]; ring
      _ = 0 := by rw [hA, hB]; ring
  have h2 : (A (1, 0) * B (0, 1) - A (0, 1) * B (1, 0)) * v.2 = 0 := by
    calc
      _ = B v * A (1, 0) - A v * B (1, 0) := by rw [he A, he B]; ring
      _ = 0 := by rw [hA, hB]; ring
  exact hv (Prod.ext ((mul_eq_zero.mp h1).resolve_left hdet)
    ((mul_eq_zero.mp h2).resolve_left hdet))

/-- For an immersion of the disk, its Jacobian has one sign, so the signed
area estimate is also an estimate for its ordinary area with multiplicity. -/
theorem planar_disk_isoperimetric_abs {a b : ℝ × ℝ → ℝ}
    (ha : ContDiff ℝ 2 a) (hb : ContDiff ℝ 2 b)
    (hjac : ∀ p : ℝ × ℝ, p.1 ^ 2 + p.2 ^ 2 ≤ 1 → planarJacobian a b p ≠ 0) :
    4 * Real.pi * (∫ p in {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1}, |planarJacobian a b p|) ≤
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖(fderiv ℝ a (Real.cos θ, Real.sin θ) (-Real.sin θ, Real.cos θ) : ℂ) +
          (fderiv ℝ b (Real.cos θ, Real.sin θ) (-Real.sin θ, Real.cos θ) : ℂ) * Complex.I‖) ^ 2 := by
  have hda := ha.continuous_fderiv (by norm_num)
  have hdb := hb.continuous_fderiv (by norm_num)
  have hc : Continuous (planarJacobian a b) :=
    ((hda.clm_apply continuous_const).mul (hdb.clm_apply continuous_const)).sub
      ((hda.clm_apply continuous_const).mul (hdb.clm_apply continuous_const))
  have hS : MeasurableSet {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1} :=
    measurableSet_le (by fun_prop) measurable_const
  rw [integral_abs_eq_abs_integral_of_nonvanishing hS
    convex_euclidean_unitDisk.isPreconnected hc.continuousOn hjac]
  apply planar_disk_isoperimetric ha hb
  intro θ
  apply planar_direction_ne_zero _ _
    (hjac (Real.cos θ, Real.sin θ) (by simp [Real.cos_sq_add_sin_sq]))
  intro h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [Prod.fst_zero, Prod.snd_zero] at h1 h2
  nlinarith [Real.sin_sq_add_cos_sq θ]

lemma sqrt_planar_gram_det (a₁ a₂ b₁ b₂ : ℝ) :
    Real.sqrt ((a₁ ^ 2 + b₁ ^ 2) * (a₂ ^ 2 + b₂ ^ 2) - (a₁ * a₂ + b₁ * b₂) ^ 2) =
      |a₁ * b₂ - a₂ * b₁| := by
  rw [show (a₁ ^ 2 + b₁ ^ 2) * (a₂ ^ 2 + b₂ ^ 2) - (a₁ * a₂ + b₁ * b₂) ^ 2 =
    (a₁ * b₂ - a₂ * b₁) ^ 2 by ring, Real.sqrt_sq_eq_abs]

lemma norm_real_add_real_I (x y : ℝ) :
    ‖(x : ℂ) + (y : ℂ) * Complex.I‖ = Real.sqrt (x ^ 2 + y ^ 2) := by
  rw [Complex.norm_def, Complex.normSq_add_mul_I]

/-- The sharp planar disk inequality expressed by the coordinate metric
area density and the boundary speed. -/
theorem planar_disk_isoperimetric_gram {a b : ℝ × ℝ → ℝ}
    (ha : ContDiff ℝ 2 a) (hb : ContDiff ℝ 2 b)
    (hjac : ∀ p : ℝ × ℝ, p.1 ^ 2 + p.2 ^ 2 ≤ 1 → planarJacobian a b p ≠ 0) :
    4 * Real.pi * (∫ p in {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1},
      Real.sqrt (((fderiv ℝ a p (1, 0)) ^ 2 + (fderiv ℝ b p (1, 0)) ^ 2) *
        ((fderiv ℝ a p (0, 1)) ^ 2 + (fderiv ℝ b p (0, 1)) ^ 2) -
        (fderiv ℝ a p (1, 0) * fderiv ℝ a p (0, 1) +
          fderiv ℝ b p (1, 0) * fderiv ℝ b p (0, 1)) ^ 2)) ≤
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        Real.sqrt ((fderiv ℝ a (Real.cos θ, Real.sin θ) (-Real.sin θ, Real.cos θ)) ^ 2 +
          (fderiv ℝ b (Real.cos θ, Real.sin θ) (-Real.sin θ, Real.cos θ)) ^ 2)) ^ 2 := by
  simp_rw [sqrt_planar_gram_det]
  have h := planar_disk_isoperimetric_abs ha hb hjac
  simp_rw [norm_real_add_real_I] at h
  exact h

end Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound
