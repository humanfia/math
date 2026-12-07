import Mathlib

open Set MeasureTheory

namespace Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound

noncomputable def planarJacobian (a b : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  fderiv ℝ a p (1, 0) * fderiv ℝ b p (0, 1) -
    fderiv ℝ a p (0, 1) * fderiv ℝ b p (1, 0)

/-- The curl of the pullback of `x dy` is the Jacobian. -/
lemma pullback_curl {a b : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (ha : DifferentiableAt ℝ a p) (hb : ContDiffAt ℝ 2 b p) :
    fderiv ℝ (fun q => a q * fderiv ℝ b q (0, 1)) p (1, 0) +
      fderiv ℝ (fun q => -(a q * fderiv ℝ b q (1, 0))) p (0, 1) =
      planarJacobian a b p := by
  have hdd : DifferentiableAt ℝ (fderiv ℝ b) p :=
    (hb.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hd (v : ℝ × ℝ) := hdd.hasFDerivAt.clm_apply (hasFDerivAt_const v p)
  have h1 := (ha.hasFDerivAt.mul (hd (0, 1))).fderiv
  have h2 := (ha.hasFDerivAt.mul (hd (1, 0))).neg.fderiv
  erw [h1, h2]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, zero_apply,
    neg_apply, ContinuousLinearMap.flip_apply, map_zero, zero_add, smul_eq_mul]
  have hsym := hb.isSymmSndFDerivAt (by norm_num) (1, 0) (0, 1)
  unfold planarJacobian
  rw [hsym]
  ring

/-- Green's formula for a smooth map on a rectangle. This is the
parameter-domain form of Stokes needed for polar disk coordinates. -/
theorem integral_planarJacobian_rectangle {a b : ℝ × ℝ → ℝ}
    (ha : ContDiff ℝ 2 a) (hb : ContDiff ℝ 2 b) (x₀ x₁ y₀ y₁ : ℝ) :
    (∫ x in x₀..x₁, ∫ y in y₀..y₁, planarJacobian a b (x, y)) =
      (((∫ x in x₀..x₁, -(a (x, y₁) * fderiv ℝ b (x, y₁) (1, 0))) -
        ∫ x in x₀..x₁, -(a (x, y₀) * fderiv ℝ b (x, y₀) (1, 0))) +
        ∫ y in y₀..y₁, a (x₁, y) * fderiv ℝ b (x₁, y) (0, 1)) -
        ∫ y in y₀..y₁, a (x₀, y) * fderiv ℝ b (x₀, y) (0, 1) := by
  let A : ℝ × ℝ → ℝ := fun p => a p * fderiv ℝ b p (0, 1)
  let B : ℝ × ℝ → ℝ := fun p => -(a p * fderiv ℝ b p (1, 0))
  have hdb : ContDiff ℝ 1 (fderiv ℝ b) := hb.fderiv_right (by norm_num)
  have hA : ContDiff ℝ 1 A :=
    (ha.of_le (by norm_num)).mul (hdb.clm_apply contDiff_const)
  have hB : ContDiff ℝ 1 B :=
    ((ha.of_le (by norm_num)).mul (hdb.clm_apply contDiff_const)).neg
  have hcurl (p : ℝ × ℝ) : fderiv ℝ A p (1, 0) + fderiv ℝ B p (0, 1) =
      planarJacobian a b p := pullback_curl (ha.differentiable (by norm_num) p) hb.contDiffAt
  have hcontinuous : Continuous (fun p => fderiv ℝ A p (1, 0) + fderiv ℝ B p (0, 1)) :=
    ((hA.continuous_fderiv one_ne_zero).clm_apply continuous_const).add
      ((hB.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have h := integral2_divergence_prod_of_hasFDerivAt A B (fderiv ℝ A) (fderiv ℝ B)
    x₀ y₀ x₁ y₁ hA.continuous.continuousOn hB.continuous.continuousOn
    (fun p _ => (hA.differentiable one_ne_zero p).hasFDerivAt)
    (fun p _ => (hB.differentiable one_ne_zero p).hasFDerivAt)
    (hcontinuous.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc))
  simp_rw [hcurl] at h
  exact h

lemma polar_fderiv_fst (p : ℝ × ℝ) :
    fderiv ℝ polarCoord.symm p (1, 0) = (Real.cos p.2, Real.sin p.2) := by
  rw [(hasFDerivAt_polarCoord_symm p).fderiv]
  simp [fderivPolarCoordSymm, Matrix.toLin_finTwoProd_toContinuousLinearMap]

lemma polar_fderiv_snd (p : ℝ × ℝ) :
    fderiv ℝ polarCoord.symm p (0, 1) = (-p.1 * Real.sin p.2, p.1 * Real.cos p.2) := by
  rw [(hasFDerivAt_polarCoord_symm p).fderiv]
  simp [fderivPolarCoordSymm, Matrix.toLin_finTwoProd_toContinuousLinearMap]

lemma fderiv_comp_polar_fst {a : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (ha : DifferentiableAt ℝ a (polarCoord.symm p)) :
    fderiv ℝ (a ∘ polarCoord.symm) p (1, 0) =
      fderiv ℝ a (polarCoord.symm p) (Real.cos p.2, Real.sin p.2) := by
  rw [fderiv_comp p ha (hasFDerivAt_polarCoord_symm p).differentiableAt]
  simp only [ContinuousLinearMap.comp_apply, polar_fderiv_fst]

lemma fderiv_comp_polar_snd {a : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (ha : DifferentiableAt ℝ a (polarCoord.symm p)) :
    fderiv ℝ (a ∘ polarCoord.symm) p (0, 1) =
      fderiv ℝ a (polarCoord.symm p) (-p.1 * Real.sin p.2, p.1 * Real.cos p.2) := by
  rw [fderiv_comp p ha (hasFDerivAt_polarCoord_symm p).differentiableAt]
  simp only [ContinuousLinearMap.comp_apply, polar_fderiv_snd]

lemma planarJacobian_comp_polar {a b : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (ha : DifferentiableAt ℝ a (polarCoord.symm p))
    (hb : DifferentiableAt ℝ b (polarCoord.symm p)) :
    planarJacobian (a ∘ polarCoord.symm) (b ∘ polarCoord.symm) p =
      p.1 * planarJacobian a b (polarCoord.symm p) := by
  have hv : (Real.cos p.2, Real.sin p.2) =
      Real.cos p.2 • ((1, 0) : ℝ × ℝ) + Real.sin p.2 • ((0, 1) : ℝ × ℝ) := by
    ext <;> simp
  have hw : (-p.1 * Real.sin p.2, p.1 * Real.cos p.2) =
      (-p.1 * Real.sin p.2) • ((1, 0) : ℝ × ℝ) +
        (p.1 * Real.cos p.2) • ((0, 1) : ℝ × ℝ) := by
    ext <;> simp
  unfold planarJacobian
  rw [fderiv_comp_polar_fst ha, fderiv_comp_polar_snd hb,
    fderiv_comp_polar_snd ha, fderiv_comp_polar_fst hb, hv, hw]
  simp only [map_add, map_smul, smul_eq_mul]
  calc
    _ = p.1 * (Real.cos p.2 ^ 2 + Real.sin p.2 ^ 2) *
        (fderiv ℝ a (polarCoord.symm p) (1, 0) * fderiv ℝ b (polarCoord.symm p) (0, 1) -
          fderiv ℝ a (polarCoord.symm p) (0, 1) * fderiv ℝ b (polarCoord.symm p) (1, 0)) := by ring
    _ = _ := by rw [Real.cos_sq_add_sin_sq]; ring

/-- Polar-coordinate Green formula, before the area change of variables. -/
theorem integral_polarJacobian_eq_circle {a b : ℝ × ℝ → ℝ}
    (ha : ContDiff ℝ 2 a) (hb : ContDiff ℝ 2 b) :
    (∫ r in (0 : ℝ)..1, ∫ θ in -Real.pi..Real.pi,
      r * planarJacobian a b (r * Real.cos θ, r * Real.sin θ)) =
      ∫ θ in -Real.pi..Real.pi, a (Real.cos θ, Real.sin θ) *
        fderiv ℝ b (Real.cos θ, Real.sin θ) (-Real.sin θ, Real.cos θ) := by
  have hpolar : ContDiff ℝ 2 polarCoord.symm := by
    change ContDiff ℝ 2 (fun p : ℝ × ℝ => (p.1 * Real.cos p.2, p.1 * Real.sin p.2))
    fun_prop
  have hdA := ha.differentiable (by norm_num)
  have hdB := hb.differentiable (by norm_num)
  have h := integral_planarJacobian_rectangle (ha.comp hpolar) (hb.comp hpolar)
    0 1 (-Real.pi) Real.pi
  have hj (p : ℝ × ℝ) := planarJacobian_comp_polar (hdA (polarCoord.symm p))
    (hdB (polarCoord.symm p))
  simp_rw [hj] at h
  have hcap (r : ℝ) :
      -((a ∘ polarCoord.symm) (r, Real.pi) *
        fderiv ℝ (b ∘ polarCoord.symm) (r, Real.pi) (1, 0)) =
      -((a ∘ polarCoord.symm) (r, -Real.pi) *
        fderiv ℝ (b ∘ polarCoord.symm) (r, -Real.pi) (1, 0)) := by
    rw [fderiv_comp_polar_fst (hdB _), fderiv_comp_polar_fst (hdB _)]
    simp [polarCoord]
  have hzero (θ : ℝ) : (a ∘ polarCoord.symm) (0, θ) *
      fderiv ℝ (b ∘ polarCoord.symm) (0, θ) (0, 1) = 0 := by
    rw [fderiv_comp_polar_snd (hdB _)]
    simp only [neg_zero, zero_mul]
    change _ * fderiv ℝ b (polarCoord.symm (0, θ)) (0 : ℝ × ℝ) = 0
    rw [map_zero, mul_zero]
  simp_rw [hcap, hzero] at h
  simp only [sub_self, zero_add, intervalIntegral.integral_zero, sub_zero] at h
  simp_rw [fderiv_comp_polar_snd (hdB _)] at h
  simpa [Function.comp_def, polarCoord] using h

lemma norm_sq_polar (p : ℝ × ℝ) :
    (polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2 = p.1 ^ 2 := by
  change (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 = p.1 ^ 2
  calc
    _ = p.1 ^ 2 * (Real.cos p.2 ^ 2 + Real.sin p.2 ^ 2) := by ring
    _ = _ := by rw [Real.cos_sq_add_sin_sq, mul_one]

lemma polar_unitDisk_image :
    polarCoord.symm '' (Ioc (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi) =
      polarCoord.source ∩ {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1} := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    refine ⟨polarCoord.map_target ⟨hq.1.1, hq.2⟩, ?_⟩
    change (polarCoord.symm q).1 ^ 2 + (polarCoord.symm q).2 ^ 2 ≤ 1
    rw [norm_sq_polar]
    nlinarith [hq.1.1, hq.1.2]
  · rintro ⟨hp, hD⟩
    refine ⟨polarCoord p, ?_, polarCoord.left_inv hp⟩
    have ht := polarCoord.map_source hp
    refine ⟨⟨ht.1, ?_⟩, ht.2⟩
    have hn := norm_sq_polar (polarCoord p)
    rw [polarCoord.left_inv hp] at hn
    change p.1 ^ 2 + p.2 ^ 2 ≤ 1 at hD
    nlinarith [ht.1]

/-- The disk-area integral in Cartesian coordinates equals its polar integral. -/
theorem integral_unitDisk_eq_polar {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    (∫ p in {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1}, f p) =
      ∫ r in (0 : ℝ)..1, ∫ θ in -Real.pi..Real.pi,
        r * f (r * Real.cos θ, r * Real.sin θ) := by
  let S : Set (ℝ × ℝ) := Ioc (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi
  have hS : MeasurableSet S := measurableSet_Ioc.prod measurableSet_Ioo
  have hsub : S ⊆ polarCoord.target := fun _ hp => ⟨hp.1.1, hp.2⟩
  have hsource : polarCoord.source ∩ {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1}
      =ᵐ[volume] {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1} := by
    filter_upwards [polarCoord_source_ae_eq_univ] with p hp
    simp only [mem_univ] at hp
    simp only [mem_inter_iff, hp.mpr trivial, true_and]
    rfl
  rw [← setIntegral_congr_set hsource, ← polar_unitDisk_image]
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hS
    (fun p _ => (hasFDerivAt_polarCoord_symm p).hasFDerivWithinAt)
    (polarCoord.symm.injOn.mono hsub) f]
  simp_rw [det_fderivPolarCoordSymm]
  have heq : (∫ p in S, |p.1| • f (polarCoord.symm p)) =
      ∫ p in S, p.1 * f (polarCoord.symm p) := by
    apply setIntegral_congr_fun hS
    intro p hp
    change |p.1| • f (polarCoord.symm p) = p.1 * f (polarCoord.symm p)
    rw [abs_of_pos hp.1.1, smul_eq_mul]
  rw [heq]
  have hc : Continuous (fun p : ℝ × ℝ => p.1 * f (polarCoord.symm p)) :=
    continuous_fst.mul (hf.comp continuous_polarCoord_symm)
  have hi : IntegrableOn (fun p : ℝ × ℝ => p.1 * f (polarCoord.symm p)) S :=
    (hc.continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioo_subset_Icc_self)
  erw [setIntegral_prod _ hi]
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro r _
  change (∫ θ in Ioo (-Real.pi) Real.pi, r * f (r * Real.cos θ, r * Real.sin θ)) =
    ∫ θ in -Real.pi..Real.pi, r * f (r * Real.cos θ, r * Real.sin θ)
  rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
  exact setIntegral_congr_set Ioo_ae_eq_Ioc

/-- Green's formula on the unit disk. -/
theorem integral_unitDisk_planarJacobian {a b : ℝ × ℝ → ℝ}
    (ha : ContDiff ℝ 2 a) (hb : ContDiff ℝ 2 b) :
    (∫ p in {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1}, planarJacobian a b p) =
      ∫ θ in -Real.pi..Real.pi, a (Real.cos θ, Real.sin θ) *
        fderiv ℝ b (Real.cos θ, Real.sin θ) (-Real.sin θ, Real.cos θ) := by
  have hda := ha.continuous_fderiv (by norm_num)
  have hdb := hb.continuous_fderiv (by norm_num)
  have hc : Continuous (planarJacobian a b) :=
    ((hda.clm_apply continuous_const).mul (hdb.clm_apply continuous_const)).sub
      ((hda.clm_apply continuous_const).mul (hdb.clm_apply continuous_const))
  rw [integral_unitDisk_eq_polar hc]
  exact integral_polarJacobian_eq_circle ha hb

end Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound
