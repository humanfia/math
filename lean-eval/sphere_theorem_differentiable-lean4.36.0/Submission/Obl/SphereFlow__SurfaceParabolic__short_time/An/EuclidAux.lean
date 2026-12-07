import Mathlib
import Submission.Obl.SphereFlow__SurfaceParabolic__short_time.An.Basic

/-!
# Auxiliary Euclidean lemmas for `An/Euclid.lean`

Generic facts used to prove the statements of `Assumed/Euclid.lean`: a weighted Cauchy–Schwarz
inequality, convolution with a kernel (`kc`), the one-dimensional fundamental theorem of calculus
estimate behind the 2D Sobolev inequality, the rescaled normalized bump `mollA`, the `L²` modulus
of continuity of a `C¹` compactly supported function, and bounds on iterated derivatives of
convolutions.
-/

open Set Filter Topology MeasureTheory Metric
open scoped ContDiff Convolution

namespace Submission.Obl.SphereFlow__SurfaceParabolic__short_time.EuclidAux

/-- Weighted Cauchy–Schwarz inequality. -/
theorem wcs {α : Type*} [MeasurableSpace α] {μ : Measure α} (k f : α → ℝ) (hk : ∀ x, 0 ≤ k x)
    (h1 : Integrable k μ) (h2 : Integrable (fun x => k x * f x) μ)
    (h3 : Integrable (fun x => k x * f x ^ 2) μ) :
    (∫ x, k x * f x ∂μ) ^ 2 ≤ (∫ x, k x ∂μ) * ∫ x, k x * f x ^ 2 ∂μ := by
  set a := ∫ x, k x ∂μ
  set b := ∫ x, k x * f x ∂μ
  set c := ∫ x, k x * f x ^ 2 ∂μ
  have key : ∀ t : ℝ, 0 ≤ a * (t * t) + (-2 * b) * t + c := by
    intro t
    have hnn : 0 ≤ ∫ x, k x * (f x - t) ^ 2 ∂μ :=
      integral_nonneg (fun x => mul_nonneg (hk x) (sq_nonneg _))
    have hexp : ∫ x, k x * (f x - t) ^ 2 ∂μ = c - 2 * t * b + t ^ 2 * a := by
      have : (fun x => k x * (f x - t) ^ 2) =
          fun x => (k x * f x ^ 2 - (2 * t) * (k x * f x)) + t ^ 2 * k x := by
        ext x; ring
      have i1 : Integrable (fun x => k x * f x ^ 2 - (2 * t) * (k x * f x)) μ :=
        h3.sub (h2.const_mul _)
      have i2 : Integrable (fun x => t ^ 2 * k x) μ := h1.const_mul _
      rw [this, integral_add i1 i2, integral_sub h3 (h2.const_mul _), integral_const_mul,
        integral_const_mul]
    rw [hexp] at hnn
    nlinarith [hnn]
  have := discrim_le_zero key
  unfold discrim at this
  nlinarith [this]

/-- Convolution with a kernel. -/
noncomputable def kc (k f : R2 → ℝ) (z : R2) : ℝ := ∫ y, k (z - y) * f y

theorem kc_eq (k f : R2 → ℝ) : kc k f = (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ] f) := by
  ext z
  rw [convolution_lsmul_swap]
  simp [kc, smul_eq_mul]

theorem hcs_comp_sub {k : R2 → ℝ} (hk : HasCompactSupport k) (z : R2) :
    HasCompactSupport (fun y => k (z - y)) :=
  hk.comp_homeomorph (Homeomorph.subLeft z)

theorem integrable_kmul {k f : R2 → ℝ} (hk : Continuous k) (hkc : HasCompactSupport k)
    (hf : Continuous f) (z : R2) : Integrable (fun y => k (z - y) * f y) := by
  apply Continuous.integrable_of_hasCompactSupport
  · fun_prop
  · exact (hcs_comp_sub hkc z).mul_right

theorem kc_sq_le {k f : R2 → ℝ} (hk0 : ∀ x, 0 ≤ k x) (hk : Continuous k)
    (hkc : HasCompactSupport k) (hf : Continuous f) (z : R2) :
    (kc k f z) ^ 2 ≤ (∫ y, k y) * kc k (fun y => f y ^ 2) z := by
  have h := wcs (μ := volume) (fun y => k (z - y)) f (fun y => hk0 _)
    ((hk.comp (continuous_const.sub continuous_id)).integrable_of_hasCompactSupport
      (hcs_comp_sub hkc z))
    (integrable_kmul hk hkc hf z) (integrable_kmul hk hkc (hf.pow 2) z)
  have e : ∫ y, k (z - y) = ∫ y, k y := integral_sub_left_eq_self k volume z
  rw [e] at h
  exact h

theorem kc_continuous {k f : R2 → ℝ} (hk : Continuous k) (hkc : HasCompactSupport k)
    (hf : Continuous f) : Continuous (kc k f) := by
  rw [kc_eq]
  exact hkc.continuous_convolution_left _ hk hf.locallyIntegrable

theorem kc_hasCompactSupport {k f : R2 → ℝ} (hkc : HasCompactSupport k)
    (hfc : HasCompactSupport f) : HasCompactSupport (kc k f) := by
  rw [kc_eq]
  exact hkc.convolution _ hfc

theorem integral_kc {k f : R2 → ℝ} (hk : Integrable k) (hf : Integrable f) :
    ∫ z, kc k f z = (∫ z, k z) * ∫ z, f z := by
  rw [kc_eq, integral_convolution _ hk hf]
  simp

theorem hcs_sq {f : R2 → ℝ} (hfc : HasCompactSupport f) : HasCompactSupport (fun y => f y ^ 2) :=
  hfc.comp_left (g := fun x : ℝ => x ^ 2) (by simp)

theorem integral_kc_sq_le {k f : R2 → ℝ} (hk0 : ∀ x, 0 ≤ k x) (hk : Continuous k)
    (hkc : HasCompactSupport k) (hf : Continuous f) (hfc : HasCompactSupport f) :
    ∫ z, (kc k f z) ^ 2 ≤ (∫ z, k z) ^ 2 * ∫ z, f z ^ 2 := by
  have hI : Integrable (fun z => (∫ y, k y) * kc k (fun y => f y ^ 2) z) := by
    apply Integrable.const_mul
    exact (kc_continuous hk hkc (hf.pow 2)).integrable_of_hasCompactSupport
      (kc_hasCompactSupport hkc (hcs_sq hfc))
  calc ∫ z, (kc k f z) ^ 2 ≤ ∫ z, (∫ y, k y) * kc k (fun y => f y ^ 2) z :=
        integral_mono_of_nonneg (Eventually.of_forall fun z => sq_nonneg _) hI
          (Eventually.of_forall fun z => kc_sq_le hk0 hk hkc hf z)
    _ = (∫ y, k y) * ((∫ y, k y) * ∫ y, f y ^ 2) := by
        have hf2 : Integrable (fun y => f y ^ 2) :=
          (hf.pow 2).integrable_of_hasCompactSupport (hcs_sq hfc)
        rw [integral_const_mul, integral_kc (hk.integrable_of_hasCompactSupport hkc) hf2]
    _ = (∫ z, k z) ^ 2 * ∫ z, f z ^ 2 := by ring

/-- One-dimensional estimate. -/
theorem abs_le_integral_abs_deriv {f f' : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (f' t) t)
    (hi : Integrable f') {a x : ℝ} (hax : a ≤ x) (ha : f a = 0) : |f x| ≤ ∫ t, |f' t| := by
  have h1 : ∫ t in a..x, f' t = f x - f a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hf t) hi.intervalIntegrable
  rw [ha, sub_zero] at h1
  rw [← h1]
  calc |∫ t in a..x, f' t| ≤ ∫ t in a..x, |f' t| :=
        intervalIntegral.abs_integral_le_integral_abs hax
    _ = ∫ t in Ioc a x, |f' t| := intervalIntegral.integral_of_le hax
    _ ≤ ∫ t, |f' t| := setIntegral_le_integral hi.abs (Eventually.of_forall fun t => abs_nonneg _)

/-- The point with coordinates `(s, t)`. -/
noncomputable def pt (s t : ℝ) : R2 := s • eb 0 + t • eb 1

theorem pt_apply0 (s t : ℝ) : pt s t 0 = s := by simp [pt]
theorem pt_apply1 (s t : ℝ) : pt s t 1 = t := by simp [pt]

theorem abs_le_norm_pt0 (s t : ℝ) : |s| ≤ ‖pt s t‖ := by
  have := PiLp.norm_apply_le (pt s t) 0
  simpa [pt] using this

theorem abs_le_norm_pt1 (s t : ℝ) : |t| ≤ ‖pt s t‖ := by
  have := PiLp.norm_apply_le (pt s t) 1
  simpa [pt] using this

theorem pt_self (z : R2) : pt (z 0) (z 1) = z := by
  ext i; fin_cases i <;> simp [pt]

/-- The parametrization by coordinates, as a measurable equivalence. -/
noncomputable def ptEquiv : ℝ × ℝ ≃ᵐ R2 :=
  MeasurableEquiv.finTwoArrow.symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))

theorem ptEquiv_apply (p : ℝ × ℝ) : ptEquiv p = pt p.1 p.2 := by
  ext i; fin_cases i <;> simp [ptEquiv, pt]

theorem ptEquiv_mp : MeasurePreserving ptEquiv volume volume :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm.comp
    (volume_preserving_finTwoArrow ℝ).symm

theorem hasDerivAt_pt1 (c t : ℝ) : HasDerivAt (fun t => pt c t) (eb 1) t := by
  have h := ((hasDerivAt_id' t).smul_const (eb 1 : R2)).const_add (c • eb 0 : R2)
  rw [one_smul] at h
  exact h

theorem hasDerivAt_pt0 (s t : ℝ) : HasDerivAt (fun s => pt s t) (eb 0) s := by
  have h := ((hasDerivAt_id' s).smul_const (eb 0 : R2)).add_const (t • eb 1 : R2)
  rw [one_smul] at h
  exact h

theorem continuous_pt0 (t : ℝ) : Continuous (fun s => pt s t) := by
  unfold pt; fun_prop

theorem continuous_pt1 (c : ℝ) : Continuous (fun t => pt c t) := by
  unfold pt; fun_prop

theorem hcs_line1 {F : R2 → ℝ} {R : ℝ} (hF : ∀ y, R < ‖y‖ → F y = 0) (c : ℝ) :
    HasCompactSupport (fun t => F (pt c t)) := by
  apply HasCompactSupport.intro (K := Icc (-R) R) isCompact_Icc
  intro t ht
  apply hF
  have : R < |t| := by
    simp only [mem_Icc, not_and_or, not_le] at ht
    rcases ht with h | h
    · exact lt_abs.2 (Or.inr (by linarith))
    · exact lt_abs.2 (Or.inl h)
  exact lt_of_lt_of_le this (abs_le_norm_pt1 c t)

theorem hcs_line0 {F : R2 → ℝ} {R : ℝ} (hF : ∀ y, R < ‖y‖ → F y = 0) (t : ℝ) :
    HasCompactSupport (fun s => F (pt s t)) := by
  apply HasCompactSupport.intro (K := Icc (-R) R) isCompact_Icc
  intro s hs
  apply hF
  have : R < |s| := by
    simp only [mem_Icc, not_and_or, not_le] at hs
    rcases hs with h | h
    · exact lt_abs.2 (Or.inr (by linarith))
    · exact lt_abs.2 (Or.inl h)
  exact lt_of_lt_of_le this (abs_le_norm_pt0 s t)

theorem sobolev2d_aux (h : R2 → ℝ) (hh : ContDiff ℝ 2 h) (hc : HasCompactSupport h) (z : R2) :
    |h z| ≤ ∫ y, |iteratedFDeriv ℝ 2 h y (fun m => eb m)| := by
  set H : R2 → ℝ := fun y => |iteratedFDeriv ℝ 2 h y (fun m => eb m)| with hH
  set h1 : R2 → ℝ := fun y => fderiv ℝ h y (eb 1) with hh1
  have hd : Differentiable ℝ h := hh.differentiable (by norm_num)
  have hd1c : ContDiff ℝ 1 (fderiv ℝ h) := hh.fderiv_right (by norm_num)
  have hh1c : ContDiff ℝ 1 h1 := hd1c.clm_apply contDiff_const
  have hh1d : Differentiable ℝ h1 := hh1c.differentiable (by norm_num)
  have hfd1 : ∀ y, fderiv ℝ h1 y (eb 0) = iteratedFDeriv ℝ 2 h y (fun m => eb m) := by
    intro y
    rw [iteratedFDeriv_two_apply]
    have hdc : DifferentiableAt ℝ (fderiv ℝ h) y := (hd1c.differentiable (by norm_num)) y
    rw [hh1, fderiv_clm_apply hdc (differentiableAt_const _)]
    simp
  obtain ⟨R0, hR0⟩ := hc.isCompact.isBounded.subset_closedBall 0
  set R := max R0 0 with hRdef
  have hR : tsupport h ⊆ Metric.closedBall 0 R :=
    hR0.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  have hRnn : 0 ≤ R := le_max_right _ _
  have hvan : ∀ y, R < ‖y‖ → y ∉ tsupport h := by
    intro y hy hy'
    have := hR hy'
    rw [Metric.mem_closedBall, dist_zero_right] at this
    linarith
  have hv0 : ∀ y, R < ‖y‖ → h y = 0 := fun y hy => image_eq_zero_of_notMem_tsupport (hvan y hy)
  have hv1 : ∀ y, R < ‖y‖ → h1 y = 0 := by
    intro y hy
    have : fderiv ℝ h y = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h' => hvan y hy (tsupport_fderiv_subset ℝ h'))
    simp [hh1, this]
  have hv2 : ∀ y, R < ‖y‖ → fderiv ℝ h1 y (eb 0) = 0 := by
    intro y hy
    rw [hfd1]
    have : iteratedFDeriv ℝ 2 h y = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h' => hvan y hy (tsupport_iteratedFDeriv_subset 2 h'))
    simp [this]
  have hcont2 : Continuous (fun y => fderiv ℝ h1 y (eb 0)) :=
    (hh1c.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hHeq : ∀ y, H y = |fderiv ℝ h1 y (eb 0)| := fun y => by rw [hfd1]
  have hHc : Continuous H := by
    have : H = fun y => |fderiv ℝ h1 y (eb 0)| := funext hHeq
    rw [this]; exact hcont2.abs
  have hHcs : HasCompactSupport H := by
    apply HasCompactSupport.intro (K := Metric.closedBall 0 R) (isCompact_closedBall 0 R)
    intro y hy
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hy
    rw [hHeq, hv2 y hy, abs_zero]
  have hHi : Integrable H := hHc.integrable_of_hasCompactSupport hHcs
  -- Fubini
  have hHi2 : Integrable (fun p : ℝ × ℝ => H (ptEquiv p)) (volume.prod volume) := by
    have := (ptEquiv_mp.integrable_comp_emb ptEquiv.measurableEmbedding).2 hHi
    exact this
  have hD : ∫ y, H y = ∫ t, ∫ s, H (pt s t) := by
    rw [← ptEquiv_mp.integral_comp' H]
    rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl]
    rw [integral_prod_symm _ hHi2]
    simp only [ptEquiv_apply]
  have hInt : Integrable (fun t => ∫ s, H (pt s t)) := by
    have := hHi2.integral_prod_right
    simpa only [ptEquiv_apply] using this
  -- step B
  have hB : ∀ t, |h1 (pt (z 0) t)| ≤ ∫ s, H (pt s t) := by
    intro t
    have hderiv : ∀ s, HasDerivAt (fun s => h1 (pt s t)) (fderiv ℝ h1 (pt s t) (eb 0)) s := by
      intro s
      have := (hh1d (pt s t)).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_pt0 s t)
      exact this
    have hint : Integrable (fun s => fderiv ℝ h1 (pt s t) (eb 0)) :=
      (hcont2.comp (continuous_pt0 t)).integrable_of_hasCompactSupport (hcs_line0 hv2 t)
    have hle := abs_le_integral_abs_deriv hderiv hint
      (a := -(R + 1 + |z 0|)) (x := z 0) (by linarith [neg_abs_le (z 0), abs_nonneg (z 0)])
      (by
        apply hv1
        have := abs_le_norm_pt0 (-(R + 1 + |z 0|)) t
        rw [abs_neg, abs_of_nonneg (by positivity)] at this
        linarith [abs_nonneg (z 0)])
    simpa only [hHeq] using hle
  have hA : |h z| ≤ ∫ t, |h1 (pt (z 0) t)| := by
    have hderiv : ∀ t, HasDerivAt (fun t => h (pt (z 0) t)) (h1 (pt (z 0) t)) t := by
      intro t
      have := (hd (pt (z 0) t)).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pt1 (z 0) t)
      exact this
    have hint : Integrable (fun t => h1 (pt (z 0) t)) :=
      (hh1c.continuous.comp (continuous_pt1 (z 0))).integrable_of_hasCompactSupport
        (hcs_line1 hv1 (z 0))
    have hle := abs_le_integral_abs_deriv hderiv hint
      (a := -(R + 1 + |z 1|)) (x := z 1) (by linarith [neg_abs_le (z 1), abs_nonneg (z 1)])
      (by
        apply hv0
        have := abs_le_norm_pt1 (z 0) (-(R + 1 + |z 1|))
        rw [abs_neg, abs_of_nonneg (by positivity)] at this
        linarith [abs_nonneg (z 1)])
    rw [pt_self] at hle
    exact hle
  calc |h z| ≤ ∫ t, |h1 (pt (z 0) t)| := hA
    _ ≤ ∫ t, ∫ s, H (pt s t) :=
        integral_mono_of_nonneg (Eventually.of_forall fun t => abs_nonneg _) hInt
          (Eventually.of_forall hB)
    _ = ∫ y, H y := hD.symm

/-- The base bump function (radii `1/2` and `1`). -/
noncomputable def bump0 : ContDiffBump (0 : R2) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

/-- The normalized base bump. -/
noncomputable def phi0 : R2 → ℝ := bump0.normed volume

theorem phi0_nonneg (z : R2) : 0 ≤ phi0 z := bump0.nonneg_normed z
theorem phi0_neg (z : R2) : phi0 (-z) = phi0 z := bump0.normed_neg z
theorem phi0_smooth : ContDiff ℝ ∞ phi0 := bump0.contDiff_normed
theorem phi0_tsupport : tsupport phi0 = closedBall 0 1 := bump0.tsupport_normed_eq
theorem phi0_integral : ∫ z, phi0 z = 1 := bump0.integral_normed
theorem phi0_hcs : HasCompactSupport phi0 := bump0.hasCompactSupport_normed

/-- The rescaled bump. -/
noncomputable def mollA (ε : ℝ) (z : R2) : ℝ := ε⁻¹ ^ 2 * phi0 (ε⁻¹ • z)

theorem mollA_nonneg (ε : ℝ) (z : R2) : 0 ≤ mollA ε z :=
  mul_nonneg (sq_nonneg _) (phi0_nonneg _)

theorem mollA_even (ε : ℝ) (z : R2) : mollA ε (-z) = mollA ε z := by
  simp [mollA, smul_neg, phi0_neg]

theorem mollA_smooth (ε : ℝ) : ContDiff ℝ ∞ (mollA ε) :=
  contDiff_const.mul (phi0_smooth.comp (contDiff_id.const_smul ε⁻¹))

theorem mollA_tsupport {ε : ℝ} (hε : 0 < ε) : tsupport (mollA ε) ⊆ closedBall 0 ε := by
  apply closure_minimal _ isClosed_closedBall
  intro z hz
  rw [Function.mem_support] at hz
  have h1 : phi0 (ε⁻¹ • z) ≠ 0 := fun h => hz (by simp [mollA, h])
  have h2 : ε⁻¹ • z ∈ closedBall (0 : R2) 1 := phi0_tsupport ▸ subset_tsupport _ h1
  rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_pos hε] at h2
  rw [mem_closedBall, dist_zero_right]
  have := (inv_mul_le_iff₀ hε).1 h2
  linarith

theorem mollA_hcs {ε : ℝ} (hε : 0 < ε) : HasCompactSupport (mollA ε) :=
  IsCompact.of_isClosed_subset (isCompact_closedBall 0 ε) (isClosed_tsupport _) (mollA_tsupport hε)

theorem mollA_integral {ε : ℝ} (hε : 0 < ε) : ∫ z, mollA ε z = 1 := by
  simp only [mollA]
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume phi0 hε.le,
    phi0_integral, finrank_euclideanSpace_fin]
  field_simp
  simp

theorem mollA_hasFDerivAt (ε : ℝ) (u : R2) :
    HasFDerivAt (mollA ε) ((ε⁻¹ ^ 2 * ε⁻¹) • fderiv ℝ phi0 (ε⁻¹ • u)) u := by
  have h1 : HasFDerivAt (fun z : R2 => ε⁻¹ • z) (ε⁻¹ • ContinuousLinearMap.id ℝ R2) u :=
    (hasFDerivAt_id u).const_smul ε⁻¹
  have h2 := (phi0_smooth.differentiable (by simp) (ε⁻¹ • u)).hasFDerivAt.comp u h1
  have h3 := h2.const_mul (ε⁻¹ ^ 2)
  have e : (ε⁻¹ ^ 2 * ε⁻¹) • fderiv ℝ phi0 (ε⁻¹ • u) =
      ε⁻¹ ^ 2 • (fderiv ℝ phi0 (ε⁻¹ • u)).comp (ε⁻¹ • ContinuousLinearMap.id ℝ R2) := by
    ext v
    simp
    ring
  rw [e]
  exact h3

theorem fderiv_mollA (ε : ℝ) (u : R2) :
    fderiv ℝ (mollA ε) u = (ε⁻¹ ^ 2 * ε⁻¹) • fderiv ℝ phi0 (ε⁻¹ • u) :=
  (mollA_hasFDerivAt ε u).fderiv

/-- The constant of the Friedrichs lemma. -/
noncomputable def Acst : ℝ := ∫ w, ‖fderiv ℝ phi0 w‖ * ‖w‖

theorem integral_norm_fderiv_mollA {ε : ℝ} (hε : 0 < ε) :
    ∫ u, ‖fderiv ℝ (mollA ε) u‖ * ‖u‖ = Acst := by
  have h : ∀ u : R2, ‖fderiv ℝ (mollA ε) u‖ * ‖u‖ =
      ε⁻¹ ^ 2 * (‖fderiv ℝ phi0 (ε⁻¹ • u)‖ * ‖ε⁻¹ • u‖) := by
    intro u
    rw [fderiv_mollA, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (by positivity), abs_of_pos (by positivity)]
    ring
  simp_rw [h]
  rw [integral_const_mul,
    Measure.integral_comp_inv_smul_of_nonneg volume (fun w => ‖fderiv ℝ phi0 w‖ * ‖w‖) hε.le,
    finrank_euclideanSpace_fin, Acst, smul_eq_mul]
  field_simp

/-- The kernel of the Friedrichs lemma. -/
noncomputable def fK (ε : ℝ) (u : R2) : ℝ := ‖fderiv ℝ (mollA ε) u‖ * ‖u‖ + mollA ε u

theorem fK_nonneg (ε : ℝ) (u : R2) : 0 ≤ fK ε u :=
  add_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (mollA_nonneg _ _)

theorem fK_continuous (ε : ℝ) : Continuous (fK ε) := by
  have h1 : Continuous (fderiv ℝ (mollA ε)) := (mollA_smooth ε).continuous_fderiv (by simp)
  exact (h1.norm.mul continuous_norm).add (mollA_smooth ε).continuous

theorem fK_hcs {ε : ℝ} (hε : 0 < ε) : HasCompactSupport (fK ε) := by
  have h1 : HasCompactSupport (fun u => ‖fderiv ℝ (mollA ε) u‖ * ‖u‖) :=
    ((mollA_hcs hε).fderiv ℝ).norm.mul_right
  exact h1.add (mollA_hcs hε)

theorem integral_fK {ε : ℝ} (hε : 0 < ε) : ∫ u, fK ε u = Acst + 1 := by
  have h1 : Continuous (fderiv ℝ (mollA ε)) := (mollA_smooth ε).continuous_fderiv (by simp)
  have i1 : Integrable (fun u => ‖fderiv ℝ (mollA ε) u‖ * ‖u‖) :=
    (h1.norm.mul continuous_norm).integrable_of_hasCompactSupport
      ((mollA_hcs hε).fderiv ℝ).norm.mul_right
  have i2 : Integrable (mollA ε) :=
    (mollA_smooth ε).continuous.integrable_of_hasCompactSupport (mollA_hcs hε)
  simp only [fK]
  rw [integral_add i1 i2, integral_norm_fderiv_mollA hε, mollA_integral hε]

theorem exists_ball_vanish {E : Type*} [NormedAddCommGroup E] {F : R2 → E}
    (hF : HasCompactSupport F) : ∃ R, 0 ≤ R ∧ ∀ y, R < ‖y‖ → F y = 0 := by
  obtain ⟨R0, hR0⟩ := hF.isCompact.isBounded.subset_closedBall 0
  refine ⟨max R0 0, le_max_right _ _, fun y hy => image_eq_zero_of_notMem_tsupport ?_⟩
  intro hy'
  have := hR0 hy'
  rw [mem_closedBall, dist_zero_right] at this
  have := le_max_left R0 0
  linarith

theorem sq_apply_le (A : R2 →L[ℝ] ℝ) (v : R2) : (A v) ^ 2 ≤ ‖v‖ ^ 2 * ‖A‖ ^ 2 := by
  have h := A.le_opNorm v
  have h0 : 0 ≤ ‖A‖ * ‖v‖ := by positivity
  have : |A v| ≤ ‖A‖ * ‖v‖ := by rw [← Real.norm_eq_abs]; exact h
  calc (A v) ^ 2 = |A v| ^ 2 := (sq_abs _).symm
    _ ≤ (‖A‖ * ‖v‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) this 2
    _ = ‖v‖ ^ 2 * ‖A‖ ^ 2 := by ring

/-- `L²` modulus of continuity of a `C¹` compactly supported function. -/
theorem l2_translate (g : R2 → ℝ) (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) (u : R2) :
    ∫ z, (g (z - u) - g z) ^ 2 ≤ ‖u‖ ^ 2 * ∫ z, ‖fderiv ℝ g z‖ ^ 2 := by
  set G := fderiv ℝ g with hGdef
  have hGc : Continuous G := hg.continuous_fderiv (by simp)
  have hGcs : HasCompactSupport G := hc.fderiv ℝ
  have hgd : Differentiable ℝ g := hg.differentiable (by simp)
  obtain ⟨R, hR0, hvan⟩ := exists_ball_vanish hGcs
  set F : ℝ → R2 → ℝ := fun s z => ‖G (z - s • u)‖ ^ 2 with hFdef
  have hFc : Continuous (Function.uncurry F) :=
    ((hGc.comp (continuous_snd.sub (continuous_fst.smul continuous_const))).norm).pow 2
  have hFint : Integrable (Function.uncurry F) ((volume.restrict (Set.uIoc 0 1)).prod volume) := by
    rw [Set.uIoc_of_le zero_le_one, ← Measure.restrict_univ (μ := (volume : Measure R2)),
      Measure.prod_restrict]
    have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ closedBall (0 : R2) (R + ‖u‖)) :=
      isCompact_Icc.prod (isCompact_closedBall _ _)
    have h1 : IntegrableOn (Function.uncurry F) (Icc (0 : ℝ) 1 ×ˢ closedBall (0 : R2) (R + ‖u‖))
        (volume.prod volume) :=
      hFc.continuousOn.integrableOn_compact hK
    refine h1.of_forall_sdiff_eq_zero (measurableSet_Ioc.prod MeasurableSet.univ) ?_
    rintro ⟨s, z⟩ ⟨⟨hs, -⟩, hnot⟩
    have hz : R + ‖u‖ < ‖z‖ := by
      by_contra hcon
      exact hnot ⟨Ioc_subset_Icc_self hs, by simpa using not_lt.1 hcon⟩
    have hsu : ‖s • u‖ ≤ ‖u‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hs.2
    have : R < ‖z - s • u‖ := by
      have := norm_sub_norm_le z (s • u)
      linarith
    simp only [Function.uncurry_apply_pair, hFdef, hvan _ this, norm_zero]
    norm_num
  have hpt : ∀ z, (g (z - u) - g z) ^ 2 ≤ ‖u‖ ^ 2 * ∫ s in (0 : ℝ)..1, F s z := by
    intro z
    have hderiv : ∀ s ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ => g (z - s • u)) (G (z - s • u) (-u)) s := by
      intro s _
      have h1 : HasDerivAt (fun s : ℝ => z - s • u) (-u) s := by
        have := ((hasDerivAt_id' s).smul_const u).const_sub z
        rw [one_smul] at this
        exact this
      exact (hgd (z - s • u)).hasFDerivAt.comp_hasDerivAt s h1
    have hcontd : Continuous (fun s : ℝ => G (z - s • u) (-u)) :=
      (hGc.comp (continuous_const.sub (continuous_id.smul continuous_const))).clm_apply
        continuous_const
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcontd.intervalIntegrable 0 1)
    simp only [one_smul, zero_smul, sub_zero] at hftc
    rw [← hftc, intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_of_le zero_le_one]
    have hfin : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) 1)) := by
      rw [isFiniteMeasure_restrict]; simp
    have hi1 : IntegrableOn (fun s : ℝ => G (z - s • u) (-u)) (Ioc 0 1) :=
      (hcontd.integrableOn_Icc (a := 0) (b := 1)).mono_set Ioc_subset_Icc_self
    have hi2 : IntegrableOn (fun s : ℝ => (G (z - s • u) (-u)) ^ 2) (Ioc 0 1) :=
      ((hcontd.pow 2).integrableOn_Icc (a := 0) (b := 1)).mono_set Ioc_subset_Icc_self
    have hj := wcs (μ := volume.restrict (Ioc (0 : ℝ) 1)) (fun _ => (1 : ℝ))
      (fun s => G (z - s • u) (-u)) (fun _ => zero_le_one) (integrable_const _)
      (by simp only [one_mul]; exact hi1) (by simp only [one_mul]; exact hi2)
    simp only [one_mul] at hj
    have hvol : ∫ _ in Ioc (0 : ℝ) 1, (1 : ℝ) = 1 := by simp
    rw [hvol, one_mul] at hj
    refine hj.trans ?_
    rw [← integral_const_mul]
    apply integral_mono_of_nonneg (Eventually.of_forall fun s => sq_nonneg _)
    · exact (((hFc.comp (continuous_id.prodMk continuous_const)).integrableOn_Icc
        (a := 0) (b := 1)).mono_set Ioc_subset_Icc_self).const_mul _
    · exact Eventually.of_forall fun s => sq_apply_le _ _ |>.trans (by simp [hFdef])
  have hInt : Integrable (fun z => ‖u‖ ^ 2 * ∫ s in (0 : ℝ)..1, F s z) := by
    have := hFint.integral_prod_right
    rw [Set.uIoc_of_le zero_le_one] at this
    refine (this.const_mul (‖u‖ ^ 2)).congr ?_
    exact Eventually.of_forall fun z => by
      simp only [Function.uncurry_apply_pair, intervalIntegral.integral_of_le zero_le_one]
  calc ∫ z, (g (z - u) - g z) ^ 2 ≤ ∫ z, ‖u‖ ^ 2 * ∫ s in (0 : ℝ)..1, F s z :=
        integral_mono_of_nonneg (Eventually.of_forall fun z => sq_nonneg _) hInt
          (Eventually.of_forall hpt)
    _ = ‖u‖ ^ 2 * ∫ z, ∫ s in (0 : ℝ)..1, F s z := integral_const_mul _ _
    _ = ‖u‖ ^ 2 * ∫ s in (0 : ℝ)..1, ∫ z, F s z := by
        rw [intervalIntegral_integral_swap hFint]
    _ = ‖u‖ ^ 2 * ∫ s in (0 : ℝ)..1, ∫ z, ‖G z‖ ^ 2 := by
        congr 1
        apply intervalIntegral.integral_congr
        intro s _
        exact integral_sub_right_eq_self (fun z => ‖G z‖ ^ 2) (s • u)
    _ = ‖u‖ ^ 2 * ∫ z, ‖fderiv ℝ g z‖ ^ 2 := by simp [hGdef]

theorem norm_iteratedFDeriv_conv_le (m : ℕ) :
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Type} [NormedAddCommGroup F]
      [NormedSpace ℝ F] [CompleteSpace F]
      (L : E →L[ℝ] ℝ →L[ℝ] F) (ψ : R2 → E), ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∀ (M : ℝ), (∀ w, ‖iteratedFDeriv ℝ m ψ w‖ ≤ M) →
      ∀ (g : R2 → ℝ), Continuous g → HasCompactSupport g → ∀ z,
      ‖iteratedFDeriv ℝ m (ψ ⋆[L] g) z‖ ≤ ‖L‖ * M * ∫ y, |g y| := by
  induction m with
  | zero =>
    intro E _ _ F _ _ _ L ψ hψ hψc M hM g hg hgc z
    rw [norm_iteratedFDeriv_zero]
    have hM' : ∀ w, ‖ψ w‖ ≤ M := fun w => by simpa [norm_iteratedFDeriv_zero] using hM w
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM' 0)
    rw [convolution_def]
    have hb : Integrable (fun t => ‖L‖ * M * |g (z - t)|) := by
      apply Integrable.const_mul
      exact (hg.comp (continuous_const.sub continuous_id)).abs.integrable_of_hasCompactSupport
        ((hcs_comp_sub hgc z).comp_left (g := abs) abs_zero)
    calc ‖∫ t, L (ψ t) (g (z - t))‖ ≤ ∫ t, ‖L‖ * M * |g (z - t)| := by
          refine norm_integral_le_of_norm_le hb (Eventually.of_forall fun t => ?_)
          calc ‖L (ψ t) (g (z - t))‖ ≤ ‖L‖ * ‖ψ t‖ * ‖g (z - t)‖ := L.le_opNorm₂ _ _
            _ ≤ ‖L‖ * M * |g (z - t)| := by
              rw [Real.norm_eq_abs]
              gcongr
              exact hM' t
      _ = ‖L‖ * M * ∫ y, |g y| := by
          rw [integral_const_mul, integral_sub_left_eq_self (fun y => |g y|)]
  | succ m ih =>
    intro E _ _ F _ _ _ L ψ hψ hψc M hM g hg hgc z
    rw [← norm_iteratedFDeriv_fderiv]
    have hfd : fderiv ℝ (ψ ⋆[L] g) = (fderiv ℝ ψ ⋆[L.precompL R2] g) := by
      funext x
      exact (hψc.hasFDerivAt_convolution_left L (hψ.of_le (by simp)) hg.locallyIntegrable x).fderiv
    rw [hfd]
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
    have hI0 : 0 ≤ ∫ y, |g y| := integral_nonneg fun y => abs_nonneg _
    have := ih (L.precompL R2) (fderiv ℝ ψ) (hψ.fderiv_right (by simp)) (hψc.fderiv ℝ) M
      (fun w => by rw [norm_iteratedFDeriv_fderiv]; exact hM w) g hg hgc z
    refine this.trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (ContinuousLinearMap.norm_precompL_le _ L) hM0) hI0

end Submission.Obl.SphereFlow__SurfaceParabolic__short_time.EuclidAux
