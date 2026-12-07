import Submission.Obl.Piccirillo__sphereIsotopyOfHomotopy.Isotopy

/-! Anisotropic dilation of a plane map. The real displacement is bounded
uniformly. The imaginary displacement need only be bounded on vertical strips. -/

open Filter Set Topology Function
open scoped OnePoint

noncomputable section
namespace Submission.Obl.Piccirillo__sphereIsotopyOfHomotopy

private theorem displacement_majorant (d : ℂ → ℝ)
    (hd : ∀ r : ℝ, ∃ c, ∀ z : ℂ, |z.re| ≤ r → d z ≤ c) :
    ∃ m : C(ℝ,ℝ), (∀ r, 1 ≤ m r) ∧ ∀ r z, |z.re| ≤ r → d z ≤ m r := by
  let S (r : ℝ) : Set ℝ := {c | 1 ≤ c ∧ ∀ z, |Complex.re z| ≤ r → d z ≤ c}
  have upper (r : ℝ) : IsUpperSet (S r) := fun x y h hx =>
    ⟨hx.1.trans h, fun z hz => (hx.2 z hz).trans h⟩
  obtain ⟨m,hm⟩ := exists_continuous_forall_mem_convex_of_local_const
    (fun r => (upper r).ordConnected.convex (𝕜 := ℝ)) (fun r => by
      obtain ⟨c,hc⟩ := hd (r+1)
      refine ⟨max 1 c, ?_⟩
      filter_upwards [gt_mem_nhds (show r < r+1 by linarith)] with s hs
      exact ⟨le_max_left _ _, fun z hz => (hc z (hz.trans hs.le)).trans (le_max_right _ _)⟩)
  exact ⟨m, fun r => (hm r).1, fun r => (hm r).2⟩

private def axes (a b : ℝ) (z : ℂ) : ℂ :=
  Complex.equivRealProdCLM.symm (a*z.re, b*z.im)

private theorem axes_re (a b : ℝ) (z : ℂ) : (axes a b z).re = a*z.re := rfl
private theorem axes_im (a b : ℝ) (z : ℂ) : (axes a b z).im = b*z.im := rfl

private def axesHomeo (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) : ℂ ≃ₜ ℂ where
  toFun := axes a b
  invFun := axes a⁻¹ b⁻¹
  left_inv z := by
    apply Complex.ext <;> simp only [axes_re, axes_im, ← mul_assoc, inv_mul_cancel₀ ha,
      inv_mul_cancel₀ hb, one_mul]
  right_inv z := by
    apply Complex.ext <;> simp only [axes_re, axes_im, ← mul_assoc, mul_inv_cancel₀ ha,
      mul_inv_cancel₀ hb, one_mul]
  continuous_toFun := by unfold axes; fun_prop
  continuous_invFun := by unfold axes; fun_prop

private def weight (m : C(ℝ,ℝ)) (t : ℝ) := t * m 1 / m (t*t)⁻¹

private def zoom (m : C(ℝ,ℝ)) (f : ℂ → ℂ) (t : ℝ) (z : ℂ) : ℂ :=
  if t = 0 then z else axes t (weight m t) (f (axes t⁻¹ (weight m t)⁻¹ z))

private theorem zoom_estimate (m : C(ℝ,ℝ)) (hm : ∀ r, 1 ≤ m r)
    (f : ℂ → ℂ) (hr : ∀ z, |(f z).re-z.re| ≤ 2)
    (hi : ∀ r z, |z.re| ≤ r → |(f z).im-z.im| ≤ m r)
    (t : ℝ) (ht : 0 ≤ t) (z : ℂ) (hz : t * |z.re| ≤ 1) :
    ‖zoom m f t z - z‖ ≤ t * (2 + m 1) := by
  rcases ht.eq_or_lt with rfl | h
  · simp [zoom]
  have mpos (x) : 0 < m x := zero_lt_one.trans_le (hm x)
  have hw : 0 < weight m t := div_pos (mul_pos h (mpos 1)) (mpos _)
  let v := axes t⁻¹ (weight m t)⁻¹ z
  have hv : |v.re| ≤ (t*t)⁻¹ := by
    change |t⁻¹ * z.re| ≤ _
    rw [abs_mul, abs_of_pos (inv_pos.mpr h)]
    field_simp
    simpa [mul_comm] using hz
  have re : (zoom m f t z - z).re = t * ((f v).re-v.re) := by
    change (zoom m f t z).re - z.re = _
    simp only [zoom, ite_eq_right h.ne', v, axes_re, mul_sub, ← mul_assoc, mul_inv_cancel₀ h.ne', one_mul]
  have im : (zoom m f t z - z).im = weight m t * ((f v).im-v.im) := by
    change (zoom m f t z).im - z.im = _
    simp only [zoom, ite_eq_right h.ne', v, axes_im, mul_sub, ← mul_assoc, mul_inv_cancel₀ hw.ne', one_mul]
  calc
    _ ≤ |(zoom m f t z - z).re| + |(zoom m f t z - z).im| := Complex.norm_le_abs_re_add_abs_im _
    _ = t * |(f v).re-v.re| + weight m t * |(f v).im-v.im| := by rw [re, im, abs_mul, abs_mul, abs_of_pos h, abs_of_pos hw]
    _ ≤ t*2 + weight m t * m (t*t)⁻¹ :=
      add_le_add (mul_le_mul_of_nonneg_left (hr v) h.le)
        (mul_le_mul_of_nonneg_left (hi _ _ hv) hw.le)
    _ = _ := by unfold weight; rw [div_mul_cancel₀ _ (mpos _).ne']; ring

private theorem zoom_continuous (m : C(ℝ,ℝ)) (hm : ∀ r, 1 ≤ m r)
    (f : ℂ ≃ₜ ℂ) (hr : ∀ z, |(f z).re-z.re| ≤ 2)
    (hi : ∀ r z, |z.re| ≤ r → |(f z).im-z.im| ≤ m r) :
    Continuous (fun p : unitInterval × ℂ => zoom m f p.1 p.2) := by
  have mpos (x) : 0 < m x := zero_lt_one.trans_le (hm x)
  rw [continuous_iff_continuousAt]
  rintro ⟨t,z⟩
  by_cases ht : (t : ℝ) = 0
  · have htend : Tendsto (fun p : unitInterval × ℂ => (p.1 : ℝ)) (𝓝 (t,z)) (𝓝 0) := by
      rw [← ht]
      exact (continuous_subtype_val.comp (continuous_fst (X := unitInterval) (Y := ℂ))).tendsto (t,z)
    have hsmall : ∀ᶠ p : unitInterval × ℂ in 𝓝 (t,z), (p.1 : ℝ) * |p.2.re| < 1 := by
      have hzero := htend.mul (Complex.continuous_re.comp continuous_snd).abs.continuousAt
      exact hzero.eventually_lt_const (by simp)
    have hdiff : Tendsto (fun p : unitInterval × ℂ => zoom m f p.1 p.2 - p.2)
        (𝓝 (t,z)) (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _))
        (hsmall.mono (fun p hp => zoom_estimate m hm f hr hi p.1 p.1.property.1 p.2 hp.le))
      simpa using htend.mul_const (2 + m 1)
    simpa [ContinuousAt,ht,zoom, sub_add_cancel] using hdiff.add
      (continuous_snd.continuousAt (x := (t,z)))
  · have hw : weight m t ≠ 0 := div_ne_zero (mul_ne_zero ht (mpos 1).ne') (mpos _).ne'
    have hweight : ContinuousAt (fun p : unitInterval × ℂ => weight m p.1) (t,z) := by
      unfold weight
      fun_prop (disch := first | exact (mpos _).ne' | exact mul_ne_zero ht ht)
    apply ContinuousAt.congr_of_eventuallyEq (f := fun p : unitInterval × ℂ =>
      axes p.1 (weight m p.1) (f (axes (p.1 : ℝ)⁻¹ (weight m p.1)⁻¹ p.2))) ?_ ?_
    · dsimp only [axes]
      fun_prop (disch := first | exact ht | exact hw)
    · filter_upwards [(continuous_subtype_val.comp continuous_fst).continuousAt.eventually_ne ht]
        with p hp using ite_eq_right hp

/-- A real displacement bounded by two and locally bounded imaginary
displacement on strips suffice for an isotopy of the compactification. -/
theorem isotopy_of_strip_bounds (f : ℂ ≃ₜ ℂ) (hr : ∀ z, |(f z).re-z.re| ≤ 2)
    (hi : ∀ r : ℝ, ∃ c, ∀ z : ℂ, |z.re| ≤ r →
      max |(f z).im-z.im| |(f.symm z).im-z.im| ≤ c) :
    ContinuousMap.HomotopicWith (.id (OnePoint ℂ)) (f.onePointCongr : C(_, _))
      (fun k => Bijective k) := by
  obtain ⟨m,hm,hB⟩ := displacement_majorant _ hi
  have mpos (x) : 0 < m x := zero_lt_one.trans_le (hm x)
  let H (t : unitInterval) : ℂ ≃ₜ ℂ :=
    if ht : (t : ℝ) = 0 then Homeomorph.refl ℂ
    else
      let e := axesHomeo t (weight m t) ht (div_ne_zero (mul_ne_zero ht (mpos 1).ne') (mpos _).ne')
      e.symm.trans (f.trans e)
  have hH (t : unitInterval) (z : ℂ) : H t z = zoom m f t z := by
    by_cases ht : (t : ℝ) = 0 <;> simp only [H, zoom, ht, ↓reduceDIte, ↓reduceIte] <;> rfl
  have hHi (t : unitInterval) (z : ℂ) : (H t).symm z = zoom m f.symm t z := by
    by_cases ht : (t : ℝ) = 0 <;> simp only [H, zoom, ht, ↓reduceDIte, ↓reduceIte] <;> rfl
  have hc : Continuous (fun p : unitInterval × ℂ => H p.1 p.2) := by
    simp only [hH]
    exact zoom_continuous m hm f hr (fun r z hz => (le_max_left _ _).trans (hB r z hz))
  have hic : Continuous (fun p : unitInterval × ℂ => (H p.1).symm p.2) := by
    simp only [hHi]
    apply zoom_continuous m hm
    · intro z
      simpa [abs_sub_comm] using hr (f.symm z)
    · exact fun r z hz => (le_max_right _ _).trans (hB r z hz)
  refine ⟨{ toFun := fun p => (H p.1).onePointCongr p.2
            continuous_toFun := continuous_compactified_family H hc hic
            map_zero_left := ?_
            map_one_left := ?_
            prop' := fun t => (H t).onePointCongr.bijective }⟩
  · intro z
    induction z using OnePoint.rec with
    | infty => rfl
    | coe z => exact congrArg OnePoint.some (by rw [hH]; simp [zoom])
  · intro z
    induction z using OnePoint.rec with
    | infty => rfl
    | coe z =>
      apply congrArg OnePoint.some
      change H 1 z = f z
      rw [hH]
      simp [zoom, weight, (mpos 1).ne', axes, Complex.equivRealProdCLM_symm_apply]

end Submission.Obl.Piccirillo__sphereIsotopyOfHomotopy
