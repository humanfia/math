import Mathlib
import Submission.Obl.SphereFlow__ThreeD__type_one_roundness.DuBoisReymond

-- as in Mathlib's own build configuration; needed for instances on `F →L F →L F →L ℝ`
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

namespace Submission.Obl.SphereFlow__ThreeD__type_one_roundness
namespace CoordRegularity

open MeasureTheory Set intervalIntegral Filter Topology
open scoped ContDiff Interval

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- The energy of a curve for a field `G` of bilinear forms. -/
noncomputable def energy (G : F → F →L[ℝ] F →L[ℝ] ℝ) (z : ℝ → F) (a b : ℝ) : ℝ :=
  ∫ s in a..b, G (z s) (deriv z s) (deriv z s)

/-! ### Riesz maps as real continuous linear maps -/

/-- `q ↦ ⟪q, ·⟫` as a real continuous linear map. -/
noncomputable def dualL : F →L[ℝ] F →L[ℝ] ℝ := innerSL ℝ

theorem dualL_apply (q w : F) : dualL q w = inner ℝ q w := rfl

/-- The inverse Riesz isomorphism `F^* ≃ F` as a real linear isometric equivalence. -/
noncomputable def dualSymm : (F →L[ℝ] ℝ) ≃ₗᵢ[ℝ] F := (InnerProductSpace.toDual ℝ F).symm

theorem inner_dualSymm (φ : F →L[ℝ] ℝ) (w : F) : inner ℝ (dualSymm φ) w = φ w :=
  InnerProductSpace.toDual_symm_apply

theorem dualL_dualSymm (φ : F →L[ℝ] ℝ) : dualL (dualSymm φ) = φ := by
  ext w
  rw [dualL_apply, inner_dualSymm]

/-! ### Lipschitz curves -/

section Lipschitz

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The derivative of a `K`-Lipschitz curve on `[a, b]` has norm at most `K` at every point of
`[a, b]`, the endpoints included. -/
theorem norm_deriv_le_of_lipschitzOn_Icc {a b : ℝ} (hab : a < b) {z : ℝ → E} {K : NNReal}
    (hz : LipschitzOnWith K z (Icc a b)) {s : ℝ} (hs : s ∈ Icc a b) : ‖deriv z s‖ ≤ K := by
  by_cases hd : DifferentiableAt ℝ z s
  swap
  · rw [deriv_zero_of_not_differentiableAt hd, norm_zero]
    exact K.2
  have hslope : ∀ t ∈ Icc a b, t ≠ s → ‖slope z s t‖ ≤ K := by
    intro t ht hts
    have h1 := hz.dist_le_mul t ht s hs
    have h2 : 0 < |t - s| := abs_pos.2 (sub_ne_zero.2 hts)
    rw [slope_def_module, norm_smul, norm_inv, Real.norm_eq_abs, ← dist_eq_norm,
      inv_mul_le_iff₀ h2]
    rw [Real.dist_eq] at h1
    linarith [mul_comm (K : ℝ) |t - s|]
  rcases lt_or_eq_of_le hs.2 with hsb | hsb
  · have h1 : Tendsto (slope z s) (𝓝[Ioi s] s) (𝓝 (deriv z s)) :=
      (hasDerivWithinAt_iff_tendsto_slope' (s := Ioi s) (lt_irrefl s)).1
        hd.hasDerivAt.hasDerivWithinAt
    refine le_of_tendsto h1.norm ?_
    filter_upwards [Ioo_mem_nhdsGT hsb] with t ht
    exact hslope t ⟨hs.1.trans ht.1.le, ht.2.le⟩ ht.1.ne'
  · have has : a < s := hsb ▸ hab
    have h1 : Tendsto (slope z s) (𝓝[Iio s] s) (𝓝 (deriv z s)) :=
      (hasDerivWithinAt_iff_tendsto_slope' (s := Iio s) (lt_irrefl s)).1
        hd.hasDerivAt.hasDerivWithinAt
    refine le_of_tendsto h1.norm ?_
    filter_upwards [Ioo_mem_nhdsLT has] with t ht
    exact hslope t ⟨ht.1.le, ht.2.le.trans hs.2⟩ ht.2.ne

/-- Almost every point of `[a, b]` is an interior point. -/
theorem ae_mem_Ioo_of_mem_Icc (a b : ℝ) : ∀ᵐ s, s ∈ Icc a b → s ∈ Ioo a b := by
  have ha : ∀ᵐ s : ℝ, s ≠ a := by simp [ae_iff, measure_singleton]
  have hb : ∀ᵐ s : ℝ, s ≠ b := by simp [ae_iff, measure_singleton]
  filter_upwards [ha, hb] with s hsa hsb hs
  exact ⟨lt_of_le_of_ne hs.1 hsa.symm, lt_of_le_of_ne hs.2 hsb⟩

/-- Almost every point of `Ι a b` is an interior point of `[a, b]`. -/
theorem ae_mem_Ioo_of_mem_uIoc {a b : ℝ} (hab : a ≤ b) : ∀ᵐ s, s ∈ Ι a b → s ∈ Ioo a b := by
  filter_upwards [ae_mem_Ioo_of_mem_Icc a b] with s hs hsI
  rw [uIoc_of_le hab] at hsI
  exact hs (Ioc_subset_Icc_self hsI)

/-- Rademacher: a curve which is Lipschitz on `[a, b]` is differentiable at almost every point
of `(a, b)`. -/
theorem ae_differentiableAt_of_lipschitzOn [FiniteDimensional ℝ E] {a b : ℝ} {z : ℝ → E}
    {K : NNReal} (hz : LipschitzOnWith K z (Icc a b)) :
    ∀ᵐ s, s ∈ Ioo a b → DifferentiableAt ℝ z s := by
  filter_upwards [hz.ae_differentiableWithinAt_of_mem (μ := volume)] with s hs hsI
  exact (hs (Ioo_subset_Icc_self hsI)).differentiableAt (Icc_mem_nhds hsI.1 hsI.2)

/-- The primitive of a function bounded by `M` on `[a, b]` is `M`-Lipschitz there. -/
theorem lipschitzOnWith_primitive [CompleteSpace E] {a b : ℝ} (hab : a ≤ b) {ψ : ℝ → E}
    (hψi : IntervalIntegrable ψ volume a b) {M : NNReal} (hM : ∀ s ∈ Icc a b, ‖ψ s‖ ≤ M) :
    LipschitzOnWith M (fun s => ∫ t in a..s, ψ t) (Icc a b) := by
  refine LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_
  have hsub : ∀ x ∈ Icc a b, IntervalIntegrable ψ volume a x := fun x hx =>
    hψi.mono_set (by rw [uIcc_of_le hab, uIcc_of_le hx.1]; exact Icc_subset_Icc_right hx.2)
  rw [dist_eq_norm, integral_interval_sub_left (hsub s hs) (hsub t ht), Real.dist_eq]
  exact norm_integral_le_of_norm_le_const fun x hx =>
    hM x (uIcc_subset_Icc ht hs (uIoc_subset_uIcc hx))

end Lipschitz

/-! ### Bounds near the curve -/

/-- A closed neighbourhood of the image of the curve inside `U`, on which `G` and its derivative
are bounded. -/
theorem exists_nbhd_bounds {a b : ℝ} {U : Set F} (hU : IsOpen U)
    {G : F → F →L[ℝ] F →L[ℝ] ℝ} (hG : ContDiffOn ℝ ∞ G U) {y : ℝ → F}
    (hyc : ContinuousOn y (Icc a b)) (hyU : ∀ s ∈ Icc a b, y s ∈ U) :
    ∃ δ > 0, ∃ M0 M1 : ℝ, ∀ p : F, ∀ s ∈ Icc a b, dist p (y s) ≤ δ →
      p ∈ U ∧ ‖G p‖ ≤ M0 ∧ ‖fderiv ℝ G p‖ ≤ M1 := by
  have hK : IsCompact (y '' Icc a b) := isCompact_Icc.image_of_continuousOn hyc
  obtain ⟨δ, hδ, hsub⟩ := hK.exists_cthickening_subset_open hU (image_subset_iff.2 hyU)
  have hKδ : IsCompact (Metric.cthickening δ (y '' Icc a b)) := hK.cthickening
  obtain ⟨M0, hM0⟩ := IsCompact.exists_bound_of_continuousOn (E := F →L[ℝ] F →L[ℝ] ℝ) hKδ
    (hG.continuousOn.mono hsub)
  obtain ⟨M1, hM1⟩ := IsCompact.exists_bound_of_continuousOn
    (E := F →L[ℝ] F →L[ℝ] F →L[ℝ] ℝ) hKδ
    ((hG.continuousOn_fderiv_of_isOpen hU (by simp)).mono hsub)
  refine ⟨δ, hδ, M0, M1, fun p s hs hp => ?_⟩
  have hmem : p ∈ Metric.cthickening δ (y '' Icc a b) :=
    Metric.mem_cthickening_of_dist_le p (y s) δ _ (mem_image_of_mem y hs) hp
  exact ⟨hsub hmem, hM0 p hmem, hM1 p hmem⟩

theorem norm_apply₃_le (T : F →L[ℝ] F →L[ℝ] F →L[ℝ] ℝ) (x v w : F) :
    ‖T x v w‖ ≤ ‖T‖ * ‖x‖ * ‖v‖ * ‖w‖ := by
  calc ‖T x v w‖ ≤ ‖T x v‖ * ‖w‖ := (T x v).le_opNorm w
    _ ≤ ‖T‖ * ‖x‖ * ‖v‖ * ‖w‖ := by
      gcongr
      exact T.le_opNorm₂ x v

/-! ### Measurability helpers -/

theorem aesm_clm_apply {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {μ : Measure ℝ} {T : ℝ → E₁ →L[ℝ] E₂}
    {v : ℝ → E₁} (hT : AEStronglyMeasurable T μ) (hv : AEStronglyMeasurable v μ) :
    AEStronglyMeasurable (fun s => T s (v s)) μ :=
  Continuous.comp_aestronglyMeasurable₂ (g := fun (T : E₁ →L[ℝ] E₂) (v : E₁) => T v)
    (continuous_fst.clm_apply continuous_snd) hT hv

theorem continuous_flipflip :
    Continuous (fun q : (F →L[ℝ] F →L[ℝ] F →L[ℝ] ℝ) × F => (q.1.flip q.2).flip q.2) := by
  have h1 : Continuous (fun q : (F →L[ℝ] F →L[ℝ] F →L[ℝ] ℝ) × F => q.1.flip) :=
    (ContinuousLinearMap.flipₗᵢ ℝ F F (F →L[ℝ] ℝ)).continuous.comp continuous_fst
  have h2 : Continuous (fun q : (F →L[ℝ] F →L[ℝ] F →L[ℝ] ℝ) × F => q.1.flip q.2) :=
    h1.clm_apply continuous_snd
  have h3 : Continuous (fun q : (F →L[ℝ] F →L[ℝ] F →L[ℝ] ℝ) × F => (q.1.flip q.2).flip) :=
    (ContinuousLinearMap.flipₗᵢ ℝ F F ℝ).continuous.comp h2
  exact h3.clm_apply continuous_snd

theorem contDiff_flipflip :
    ContDiff ℝ ∞ (fun q : (F →L[ℝ] F →L[ℝ] F →L[ℝ] ℝ) × F => (q.1.flip q.2).flip q.2) := by
  have h1 : ContDiff ℝ ∞ (fun q : (F →L[ℝ] F →L[ℝ] F →L[ℝ] ℝ) × F => q.1.flip) :=
    (ContinuousLinearMap.flipₗᵢ ℝ F F (F →L[ℝ] ℝ)).contDiff.comp contDiff_fst
  have h2 : ContDiff ℝ ∞ (fun q : (F →L[ℝ] F →L[ℝ] F →L[ℝ] ℝ) × F => q.1.flip q.2) :=
    h1.clm_apply contDiff_snd
  have h3 : ContDiff ℝ ∞ (fun q : (F →L[ℝ] F →L[ℝ] F →L[ℝ] ℝ) × F => (q.1.flip q.2).flip) :=
    (ContinuousLinearMap.flipₗᵢ ℝ F F ℝ).contDiff.comp h2
  exact h3.clm_apply contDiff_snd

/-! ### The first variation -/

/-- The integrand of the energy along the variation `y + u • Ψ`. -/
noncomputable def varIntegrand (G : F → F →L[ℝ] F →L[ℝ] ℝ) (y Ψ : ℝ → F) (u s : ℝ) : ℝ :=
  G (y s + u • Ψ s) (deriv y s + u • deriv Ψ s) (deriv y s + u • deriv Ψ s)

/-- Its derivative with respect to `u`. -/
noncomputable def varDeriv (G : F → F →L[ℝ] F →L[ℝ] ℝ) (y Ψ : ℝ → F) (u s : ℝ) : ℝ :=
  fderiv ℝ G (y s + u • Ψ s) (Ψ s) (deriv y s + u • deriv Ψ s) (deriv y s + u • deriv Ψ s) +
    G (y s + u • Ψ s) (deriv Ψ s) (deriv y s + u • deriv Ψ s) +
    G (y s + u • Ψ s) (deriv y s + u • deriv Ψ s) (deriv Ψ s)

theorem hasDerivAt_varIntegrand {U : Set F} (hU : IsOpen U) {G : F → F →L[ℝ] F →L[ℝ] ℝ}
    (hG : ContDiffOn ℝ ∞ G U) (y Ψ : ℝ → F) (u s : ℝ) (hp : y s + u • Ψ s ∈ U) :
    HasDerivAt (fun u => varIntegrand G y Ψ u s) (varDeriv G y Ψ u s) u := by
  have hGd : HasFDerivAt G (fderiv ℝ G (y s + u • Ψ s)) (y s + u • Ψ s) :=
    ((hG.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hp)).hasFDerivAt
  have hp' : HasDerivAt (fun u : ℝ => y s + u • Ψ s) (Ψ s) u := by
    simpa using ((hasDerivAt_id u).smul_const (Ψ s)).const_add (y s)
  have hv' : HasDerivAt (fun u : ℝ => deriv y s + u • deriv Ψ s) (deriv Ψ s) u := by
    simpa using ((hasDerivAt_id u).smul_const (deriv Ψ s)).const_add (deriv y s)
  have h1 : HasDerivAt (fun u : ℝ => G (y s + u • Ψ s)) (fderiv ℝ G (y s + u • Ψ s) (Ψ s)) u :=
    hGd.comp_hasDerivAt u hp'
  have h2 := (h1.clm_apply hv').clm_apply hv'
  unfold varIntegrand varDeriv
  convert h2 using 1

theorem norm_varDeriv_le (G : F → F →L[ℝ] F →L[ℝ] ℝ) (y Ψ : ℝ → F) (u s : ℝ)
    {M0 M1 P L V : ℝ} (hM0 : ‖G (y s + u • Ψ s)‖ ≤ M0)
    (hM1 : ‖fderiv ℝ G (y s + u • Ψ s)‖ ≤ M1) (hP : ‖Ψ s‖ ≤ P) (hL : ‖deriv Ψ s‖ ≤ L)
    (hV : ‖deriv y s + u • deriv Ψ s‖ ≤ V) :
    ‖varDeriv G y Ψ u s‖ ≤ M1 * P * V * V + M0 * L * V + M0 * V * L := by
  have hM0' : 0 ≤ M0 := (norm_nonneg _).trans hM0
  have hM1' : 0 ≤ M1 := (norm_nonneg _).trans hM1
  have hP' : 0 ≤ P := (norm_nonneg _).trans hP
  have hL' : 0 ≤ L := (norm_nonneg _).trans hL
  have hV' : 0 ≤ V := (norm_nonneg _).trans hV
  unfold varDeriv
  refine (norm_add₃_le).trans (add_le_add_three ?_ ?_ ?_)
  · refine (norm_apply₃_le _ _ _ _).trans ?_
    gcongr
  · refine ((G (y s + u • Ψ s)).le_opNorm₂ _ _).trans ?_
    gcongr
  · refine ((G (y s + u • Ψ s)).le_opNorm₂ _ _).trans ?_
    gcongr

/-- **First variation.** If `y` minimizes the energy among Lipschitz curves in `U` with the same
endpoints, then for every Lipschitz `Ψ` vanishing at `a` and `b`,
`∫ₐᵇ DG(y)(Ψ)(y', y') + 2 G(y)(y', Ψ') = 0`. -/
theorem first_variation {a b : ℝ} (hab : a < b) {U : Set F} (hU : IsOpen U)
    (G : F → F →L[ℝ] F →L[ℝ] ℝ) (hG : ContDiffOn ℝ ∞ G U)
    (hsymm : ∀ y ∈ U, ∀ v w, G y v w = G y w v)
    (y : ℝ → F) (K : NNReal) (hlip : LipschitzOnWith K y (Icc a b))
    (hyU : ∀ s ∈ Icc a b, y s ∈ U)
    (hmin : ∀ z : ℝ → F, ∀ Kz : NNReal, LipschitzOnWith Kz z (Icc a b) → z a = y a →
      z b = y b → (∀ s ∈ Icc a b, z s ∈ U) → energy G y a b ≤ energy G z a b)
    (Ψ : ℝ → F) (L : NNReal) (hΨ : LipschitzOnWith L Ψ (Icc a b)) (hΨa : Ψ a = 0)
    (hΨb : Ψ b = 0) :
    ∫ s in a..b, (fderiv ℝ G (y s) (Ψ s) (deriv y s) (deriv y s) +
      2 * G (y s) (deriv y s) (deriv Ψ s)) = 0 := by
  obtain ⟨δ, hδ, M0, M1, hbd⟩ := exists_nbhd_bounds hU hG hlip.continuousOn hyU
  -- a bound for `Ψ`
  set P : ℝ := L * (b - a) + 1 with hP
  have hLba : 0 ≤ (L : ℝ) * (b - a) := mul_nonneg L.2 (sub_nonneg.2 hab.le)
  have hPpos : 0 < P := by linarith
  have hΨbd : ∀ s ∈ Icc a b, ‖Ψ s‖ ≤ P := by
    intro s hs
    have h1 := hΨ.dist_le_mul s hs a (left_mem_Icc.2 hab.le)
    rw [hΨa, dist_zero_right, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hs.1)] at h1
    have h2 : (L : ℝ) * (s - a) ≤ L * (b - a) :=
      mul_le_mul_of_nonneg_left (by linarith [hs.2]) L.2
    linarith
  set ε : ℝ := min 1 (δ / P) with hε
  have hεpos : 0 < ε := lt_min one_pos (div_pos hδ hPpos)
  have hu1 : ∀ u ∈ Metric.ball (0 : ℝ) ε, |u| ≤ 1 := by
    intro u hu
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hu
    exact hu.le.trans (min_le_left _ _)
  -- points of the variation stay close to the curve
  have hnear : ∀ u ∈ Metric.ball (0 : ℝ) ε, ∀ s ∈ Icc a b,
      dist (y s + u • Ψ s) (y s) ≤ δ := by
    intro u hu s hs
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hu
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    calc |u| * ‖Ψ s‖ ≤ (δ / P) * P :=
          mul_le_mul (hu.le.trans (min_le_right _ _)) (hΨbd s hs) (norm_nonneg _)
            (div_pos hδ hPpos).le
      _ = δ := div_mul_cancel₀ δ hPpos.ne'
  have hbdu : ∀ u ∈ Metric.ball (0 : ℝ) ε, ∀ s ∈ Icc a b,
      y s + u • Ψ s ∈ U ∧ ‖G (y s + u • Ψ s)‖ ≤ M0 ∧ ‖fderiv ℝ G (y s + u • Ψ s)‖ ≤ M1 :=
    fun u hu s hs => hbd _ s hs (hnear u hu s hs)
  -- derivative bounds
  have hy'bd : ∀ s ∈ Icc a b, ‖deriv y s‖ ≤ K := fun s hs =>
    norm_deriv_le_of_lipschitzOn_Icc hab hlip hs
  have hΨ'bd : ∀ s ∈ Icc a b, ‖deriv Ψ s‖ ≤ L := fun s hs =>
    norm_deriv_le_of_lipschitzOn_Icc hab hΨ hs
  have hvbd : ∀ u ∈ Metric.ball (0 : ℝ) ε, ∀ s ∈ Icc a b,
      ‖deriv y s + u • deriv Ψ s‖ ≤ K + L := by
    intro u hu s hs
    refine (norm_add_le _ _).trans (add_le_add (hy'bd s hs) ?_)
    rw [norm_smul, Real.norm_eq_abs]
    calc |u| * ‖deriv Ψ s‖ ≤ 1 * L :=
          mul_le_mul (hu1 u hu) (hΨ'bd s hs) (norm_nonneg _) zero_le_one
      _ = L := one_mul _
  -- (1) the energy of the variations
  have henergy : ∀ u : ℝ, energy G (fun s => y s + u • Ψ s) a b =
      ∫ s in a..b, varIntegrand G y Ψ u s := by
    intro u
    unfold energy
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [ae_mem_Ioo_of_mem_uIoc hab.le, ae_differentiableAt_of_lipschitzOn hlip,
      ae_differentiableAt_of_lipschitzOn hΨ] with s hs hys hΨs hsI
    have hs' := hs hsI
    have hd : deriv (fun s => y s + u • Ψ s) s = deriv y s + u • deriv Ψ s :=
      ((hys hs').hasDerivAt.add ((hΨs hs').hasDerivAt.const_smul u)).deriv
    rw [hd]
    rfl
  -- (2) minimality
  have hloc : IsLocalMin (fun u => ∫ s in a..b, varIntegrand G y Ψ u s) 0 := by
    have h0 : ∫ s in a..b, varIntegrand G y Ψ 0 s = energy G y a b := by
      unfold varIntegrand energy
      simp only [zero_smul, add_zero]
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hεpos] with u hu
    rw [h0, ← henergy u]
    refine hmin _ (K + ‖u‖₊ * L) ?_ ?_ ?_ ?_
    · exact hlip.add ((lipschitzWith_smul u).comp_lipschitzOnWith hΨ)
    · simp [hΨa]
    · simp [hΨb]
    · intro s hs
      exact (hbdu u hu s hs).1
  -- (3) differentiation under the integral sign
  have hball := Metric.ball_mem_nhds (0 : ℝ) hεpos
  have hy'm : AEStronglyMeasurable (deriv y) (volume.restrict (Ι a b)) :=
    aestronglyMeasurable_deriv y _
  have hΨ'm : AEStronglyMeasurable (deriv Ψ) (volume.restrict (Ι a b)) :=
    aestronglyMeasurable_deriv Ψ _
  have hpc : ∀ u : ℝ, ContinuousOn (fun s => y s + u • Ψ s) (Icc a b) := fun u =>
    hlip.continuousOn.add (hΨ.continuousOn.const_smul u)
  have hGp : ∀ u ∈ Metric.ball (0 : ℝ) ε,
      AEStronglyMeasurable (fun s => G (y s + u • Ψ s)) (volume.restrict (Ι a b)) := by
    intro u hu
    rw [uIoc_of_le hab.le]
    exact ((hG.continuousOn.comp (hpc u) (fun s hs => (hbdu u hu s hs).1)).mono
      Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hDGp : AEStronglyMeasurable (fun s => fderiv ℝ G (y s)) (volume.restrict (Ι a b)) := by
    rw [uIoc_of_le hab.le]
    exact (((hG.continuousOn_fderiv_of_isOpen hU (by simp)).comp hlip.continuousOn hyU).mono
      Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hΨm : AEStronglyMeasurable Ψ (volume.restrict (Ι a b)) := by
    rw [uIoc_of_le hab.le]
    exact (hΨ.continuousOn.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hv : ∀ u : ℝ, AEStronglyMeasurable (fun s => deriv y s + u • deriv Ψ s)
      (volume.restrict (Ι a b)) := fun u => hy'm.add (hΨ'm.const_smul u)
  have hF_meas : ∀ᶠ u in 𝓝 (0 : ℝ),
      AEStronglyMeasurable (varIntegrand G y Ψ u) (volume.restrict (Ι a b)) := by
    filter_upwards [hball] with u hu
    exact aesm_clm_apply (aesm_clm_apply (hGp u hu) (hv u)) (hv u)
  have hF_int : IntervalIntegrable (varIntegrand G y Ψ 0) volume a b := by
    have hm := hF_meas.self_of_nhds
    rw [uIoc_of_le hab.le] at hm
    refine DuBoisReymond.intervalIntegrable_of_bdd hab.le hm ⟨M0 * (K + L) * (K + L), ?_⟩
    intro s hs
    have h0 : (0 : ℝ) ∈ Metric.ball (0 : ℝ) ε := Metric.mem_ball_self hεpos
    have hM0 := (hbdu 0 h0 s hs).2.1
    have hV := hvbd 0 h0 s hs
    have hM0' : 0 ≤ M0 := (norm_nonneg _).trans hM0
    unfold varIntegrand
    refine ((G (y s + (0 : ℝ) • Ψ s)).le_opNorm₂ _ _).trans ?_
    gcongr
  have hf'0 : varDeriv G y Ψ 0 = fun s => fderiv ℝ G (y s) (Ψ s) (deriv y s) (deriv y s) +
      G (y s) (deriv Ψ s) (deriv y s) + G (y s) (deriv y s) (deriv Ψ s) := by
    funext s
    simp only [varDeriv, zero_smul, add_zero]
  have hF'_meas : AEStronglyMeasurable (varDeriv G y Ψ 0) (volume.restrict (Ι a b)) := by
    have hGy : AEStronglyMeasurable (fun s => G (y s)) (volume.restrict (Ι a b)) := by
      simpa using hGp 0 (Metric.mem_ball_self hεpos)
    rw [hf'0]
    refine ((aesm_clm_apply (aesm_clm_apply (aesm_clm_apply hDGp hΨm) hy'm) hy'm).add
      (aesm_clm_apply (aesm_clm_apply hGy hΨ'm) hy'm)).add
      (aesm_clm_apply (aesm_clm_apply hGy hy'm) hΨ'm)
  have h_bound : ∀ᵐ s, s ∈ Ι a b → ∀ u ∈ Metric.ball (0 : ℝ) ε,
      ‖varDeriv G y Ψ u s‖ ≤ M1 * P * (K + L) * (K + L) + M0 * L * (K + L) + M0 * (K + L) * L := by
    refine Eventually.of_forall fun s hsI u hu => ?_
    have hs : s ∈ Icc a b := by
      rw [uIoc_of_le hab.le] at hsI
      exact Ioc_subset_Icc_self hsI
    exact norm_varDeriv_le G y Ψ u s (hbdu u hu s hs).2.1 (hbdu u hu s hs).2.2 (hΨbd s hs)
      (hΨ'bd s hs) (hvbd u hu s hs)
  have h_diff : ∀ᵐ s, s ∈ Ι a b → ∀ u ∈ Metric.ball (0 : ℝ) ε,
      HasDerivAt (fun u => varIntegrand G y Ψ u s) (varDeriv G y Ψ u s) u := by
    refine Eventually.of_forall fun s hsI u hu => ?_
    have hs : s ∈ Icc a b := by
      rw [uIoc_of_le hab.le] at hsI
      exact Ioc_subset_Icc_self hsI
    exact hasDerivAt_varIntegrand hU hG y Ψ u s (hbdu u hu s hs).1
  have hderiv := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le hball hF_meas
    hF_int hF'_meas h_bound intervalIntegrable_const h_diff).2
  have h0 := hloc.hasDerivAt_eq_zero hderiv
  rw [← h0, hf'0]
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le hab.le] at hs
  rw [hsymm (y s) (hyU s hs) (deriv Ψ s) (deriv y s)]
  ring

/-! ### The integrated Euler-Lagrange equation -/

/-- The functional `w ↦ DG(p)(w)(v, v)`. -/
noncomputable def dG (G : F → F →L[ℝ] F →L[ℝ] ℝ) (p v : F) : F →L[ℝ] ℝ :=
  ((fderiv ℝ G p).flip v).flip v

theorem dG_apply (G : F → F →L[ℝ] F →L[ℝ] ℝ) (p v w : F) :
    dG G p v w = fderiv ℝ G p w v v := rfl

theorem norm_dG_le (G : F → F →L[ℝ] F →L[ℝ] ℝ) (p v : F) :
    ‖dG G p v‖ ≤ ‖fderiv ℝ G p‖ * ‖v‖ * ‖v‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  rw [dG_apply]
  calc ‖fderiv ℝ G p w v v‖ ≤ ‖fderiv ℝ G p‖ * ‖w‖ * ‖v‖ * ‖v‖ := norm_apply₃_le _ _ _ _
    _ = ‖fderiv ℝ G p‖ * ‖v‖ * ‖v‖ * ‖w‖ := by ring

theorem continuousOn_dG {X : Type*} [TopologicalSpace X] {S : Set X} {P V : X → F}
    (G : F → F →L[ℝ] F →L[ℝ] ℝ) (hP : ContinuousOn (fun s => fderiv ℝ G (P s)) S)
    (hV : ContinuousOn V S) : ContinuousOn (fun s => dG G (P s) (V s)) S := by
  have h := continuous_flipflip.comp_continuousOn (hP.prodMk hV)
  exact h

theorem contDiffOn_dG {S : Set (F × F)} {P V : F × F → F} (G : F → F →L[ℝ] F →L[ℝ] ℝ)
    (hP : ContDiffOn ℝ ∞ (fun z => fderiv ℝ G (P z)) S) (hV : ContDiffOn ℝ ∞ V S) :
    ContDiffOn ℝ ∞ (fun z => dG G (P z) (V z)) S := by
  have h := contDiff_flipflip.comp_contDiffOn (hP.prodMk hV)
  exact h

theorem intervalIntegrable_dG {a b : ℝ} (hab : a < b) {U : Set F} (hU : IsOpen U)
    {G : F → F →L[ℝ] F →L[ℝ] ℝ} (hG : ContDiffOn ℝ ∞ G U)
    {y : ℝ → F} {K : NNReal} (hlip : LipschitzOnWith K y (Icc a b))
    (hyU : ∀ s ∈ Icc a b, y s ∈ U) :
    IntervalIntegrable (fun s => dualSymm (dG G (y s) (deriv y s))) volume a b := by
  obtain ⟨δ, hδ, M0, M1, hbd⟩ := exists_nbhd_bounds hU hG hlip.continuousOn hyU
  have hDGp : AEStronglyMeasurable (fun s => fderiv ℝ G (y s)) (volume.restrict (Ioc a b)) :=
    (((hG.continuousOn_fderiv_of_isOpen hU (by simp)).comp hlip.continuousOn hyU).mono
      Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hm : AEStronglyMeasurable (fun s => dualSymm (dG G (y s) (deriv y s)))
      (volume.restrict (Ioc a b)) :=
    dualSymm.continuous.comp_aestronglyMeasurable
      (Continuous.comp_aestronglyMeasurable₂
        (g := fun (T : F →L[ℝ] F →L[ℝ] F →L[ℝ] ℝ) (v : F) => (T.flip v).flip v)
        continuous_flipflip hDGp (aestronglyMeasurable_deriv y _))
  refine DuBoisReymond.intervalIntegrable_of_bdd hab.le hm ⟨M1 * K * K, fun s hs => ?_⟩
  have hM1 := (hbd (y s) s hs (by simp [hδ.le])).2.2
  have hK := norm_deriv_le_of_lipschitzOn_Icc hab hlip hs
  have hM1' : 0 ≤ M1 := (norm_nonneg _).trans hM1
  rw [LinearIsometryEquiv.norm_map]
  refine (norm_dG_le G (y s) (deriv y s)).trans ?_
  gcongr

theorem integrated_euler_lagrange {a b : ℝ} (hab : a < b) {U : Set F} (hU : IsOpen U)
    (G : F → F →L[ℝ] F →L[ℝ] ℝ) (hG : ContDiffOn ℝ ∞ G U)
    (hsymm : ∀ y ∈ U, ∀ v w, G y v w = G y w v)
    (y : ℝ → F) (K : NNReal) (hlip : LipschitzOnWith K y (Icc a b))
    (hyU : ∀ s ∈ Icc a b, y s ∈ U)
    (hmin : ∀ z : ℝ → F, ∀ Kz : NNReal, LipschitzOnWith Kz z (Icc a b) → z a = y a →
      z b = y b → (∀ s ∈ Icc a b, z s ∈ U) → energy G y a b ≤ energy G z a b) :
    ∃ C : F, ∀ᵐ s ∂(volume.restrict (Ioc a b)),
      dualSymm ((2 : ℝ) • G (y s) (deriv y s)) =
        (∫ t in a..s, dualSymm (dG G (y t) (deriv y t))) + C := by
  obtain ⟨δ, hδ, M0, M1, hbd⟩ := exists_nbhd_bounds hU hG hlip.continuousOn hyU
  have hA := intervalIntegrable_dG hab hU hG hlip hyU
  have hGy : AEStronglyMeasurable (fun s => G (y s)) (volume.restrict (Ioc a b)) :=
    ((hG.continuousOn.comp hlip.continuousOn hyU).mono Ioc_subset_Icc_self).aestronglyMeasurable
      measurableSet_Ioc
  have hBm : AEStronglyMeasurable (fun s => dualSymm ((2 : ℝ) • G (y s) (deriv y s)))
      (volume.restrict (Ioc a b)) :=
    dualSymm.continuous.comp_aestronglyMeasurable
      ((aesm_clm_apply hGy (aestronglyMeasurable_deriv y _)).const_smul (2 : ℝ))
  have hBb : ∀ s ∈ Icc a b, ‖dualSymm ((2 : ℝ) • G (y s) (deriv y s))‖ ≤ 2 * (M0 * K) := by
    intro s hs
    have hM0 := (hbd (y s) s hs (by simp [hδ.le])).2.1
    have hK := norm_deriv_le_of_lipschitzOn_Icc hab hlip hs
    have hM0' : 0 ≤ M0 := (norm_nonneg _).trans hM0
    rw [LinearIsometryEquiv.norm_map, norm_smul, Real.norm_two]
    gcongr
    exact ((G (y s)).le_opNorm _).trans (by gcongr)
  refine DuBoisReymond.du_bois_reymond hab _ _ hA hBm ⟨_, hBb⟩ ?_
  rintro ψ hψm ⟨Kψ, hKψ⟩ hψ0
  have hψi : IntervalIntegrable ψ volume a b :=
    DuBoisReymond.intervalIntegrable_of_bdd hab.le hψm ⟨Kψ, hKψ⟩
  have hΨ : LipschitzOnWith Kψ.toNNReal (fun s => ∫ t in a..s, ψ t) (Icc a b) :=
    lipschitzOnWith_primitive hab.le hψi fun s hs => (hKψ s hs).trans (Real.le_coe_toNNReal Kψ)
  have hFV := first_variation hab hU G hG hsymm y K hlip hyU hmin (fun s => ∫ t in a..s, ψ t) _
    hΨ (by simp) hψ0
  refine Eq.trans ?_ hFV
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hψi.ae_hasDerivAt_integral] with s hs hsI
  have hs' : s ∈ uIcc a b := uIoc_subset_uIcc hsI
  have hderiv : deriv (fun s => ∫ t in a..s, ψ t) s = ψ s := (hs hs' a left_mem_uIcc).deriv
  rw [hderiv, inner_dualSymm, inner_dualSymm, dG_apply, smul_apply, smul_eq_mul]

/-! ### Inverting `G` -/

theorem exists_equiv_of_pos {T : F →L[ℝ] F →L[ℝ] ℝ} (hpos : ∀ v, v ≠ 0 → 0 < T v v) :
    ∃ e : F ≃L[ℝ] (F →L[ℝ] ℝ), (e : F →L[ℝ] (F →L[ℝ] ℝ)) = T := by
  have hinj : Function.Injective (T : F →ₗ[ℝ] (F →L[ℝ] ℝ)) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    by_contra hne
    have h1 := hpos v hne
    have h2 : T v v = 0 := by
      have : T v = 0 := hv
      rw [this, zero_apply]
    linarith
  have hdim : Module.finrank ℝ F = Module.finrank ℝ (F →L[ℝ] ℝ) := by
    rw [← (LinearMap.toContinuousLinearMap : (F →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (F →L[ℝ] ℝ)).finrank_eq]
    exact Subspace.dual_finrank_eq.symm
  refine ⟨(LinearMap.linearEquivOfInjective _ hinj hdim).toContinuousLinearEquiv, ?_⟩
  exact ContinuousLinearMap.ext fun v => rfl

theorem inverse_apply_self {T : F →L[ℝ] F →L[ℝ] ℝ} (hpos : ∀ v, v ≠ 0 → 0 < T v v) (v : F) :
    T.inverse (T v) = v := by
  obtain ⟨e, rfl⟩ := exists_equiv_of_pos hpos
  rw [ContinuousLinearMap.inverse_equiv]
  simp

theorem apply_inverse {T : F →L[ℝ] F →L[ℝ] ℝ} (hpos : ∀ v, v ≠ 0 → 0 < T v v)
    (φ : F →L[ℝ] ℝ) : T (T.inverse φ) = φ := by
  obtain ⟨e, rfl⟩ := exists_equiv_of_pos hpos
  rw [ContinuousLinearMap.inverse_equiv]
  simp

theorem contDiffOn_inverse {U : Set F} (hU : IsOpen U) {G : F → F →L[ℝ] F →L[ℝ] ℝ}
    (hG : ContDiffOn ℝ ∞ G U) (hpos : ∀ y ∈ U, ∀ v, v ≠ 0 → 0 < G y v v) :
    ContDiffOn ℝ ∞ (fun p => (G p).inverse) U := by
  intro p hp
  obtain ⟨e, he⟩ := exists_equiv_of_pos (hpos p hp)
  have h1 : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (G p) := he ▸ contDiffAt_map_inverse e
  exact (h1.comp p (hG.contDiffAt (hU.mem_nhds hp))).contDiffWithinAt

/-! ### Bootstrap for first order systems -/

theorem contDiffOn_of_hasDerivAt_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set ℝ} (hS : IsOpen S) {V : Set E} {H : E → E} (hH : ContDiffOn ℝ ∞ H V)
    {Z : ℝ → E} (hZ : ∀ s ∈ S, HasDerivAt Z (H (Z s)) s) (hZV : MapsTo Z S V) :
    ContDiffOn ℝ ∞ Z S := by
  rw [contDiffOn_infty]
  intro n
  induction n with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun s hs => (hZ s hs).continuousAt.continuousWithinAt
  | succ n ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen hS]
    refine ⟨fun s hs => (hZ s hs).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    have h1 : ContDiffOn ℝ n (H ∘ Z) S :=
      (hH.of_le (by exact_mod_cast le_top)).comp ih hZV
    exact h1.congr fun s hs => (hZ s hs).deriv

/-! ### Regularity of energy minimizers -/

/-- **Regularity of energy minimizers in a chart.** A curve `y`, Lipschitz on `[a, b]` with values
in `U`, minimizing the energy `∫ G(z)(z', z')` among Lipschitz curves in `U` with the same
endpoints, is smooth on `(a, b)` and satisfies the Euler-Lagrange equation
`d/ds G(y)(y', w) = ½ DG(y)(w)(y', y')`. -/
theorem regularity_of_energy_min {a b : ℝ} (hab : a < b) {U : Set F} (hU : IsOpen U)
    (G : F → F →L[ℝ] F →L[ℝ] ℝ) (hG : ContDiffOn ℝ (⊤ : ℕ∞) G U)
    (hsymm : ∀ y ∈ U, ∀ v w, G y v w = G y w v)
    (hpos : ∀ y ∈ U, ∀ v, v ≠ 0 → 0 < G y v v)
    (y : ℝ → F) (K : NNReal) (hlip : LipschitzOnWith K y (Icc a b))
    (hyU : ∀ s ∈ Icc a b, y s ∈ U)
    (hmin : ∀ z : ℝ → F, ∀ Kz : NNReal, LipschitzOnWith Kz z (Icc a b) → z a = y a →
      z b = y b → (∀ s ∈ Icc a b, z s ∈ U) → energy G y a b ≤ energy G z a b) :
    ContDiffOn ℝ (⊤ : ℕ∞) y (Ioo a b) ∧
      ∀ s ∈ Ioo a b, ∀ w : F,
        HasDerivAt (fun r => G (y r) (deriv y r) w)
          ((1 / 2 : ℝ) * fderiv ℝ G (y s) w (deriv y s) (deriv y s)) s := by
  obtain ⟨C, hC⟩ := integrated_euler_lagrange hab hU G hG hsymm y K hlip hyU hmin
  have hA := intervalIntegrable_dG hab hU hG hlip hyU
  -- the Riesz vector `A` of `DG(y)(·)(y', y')` and its primitive `𝒜`
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ → F, A = fun s => dualSymm (dG G (y s) (deriv y s)) := ⟨_, rfl⟩
  rw [← hAdef] at hC hA
  obtain ⟨𝒜, h𝒜def⟩ : ∃ 𝒜 : ℝ → F, 𝒜 = fun s => ∫ t in a..s, A t := ⟨_, rfl⟩
  have hC' : ∀ᵐ s ∂(volume.restrict (Ioc a b)),
      dualSymm ((2 : ℝ) • G (y s) (deriv y s)) = 𝒜 s + C := by
    filter_upwards [hC] with s hs
    rw [hs, h𝒜def]
  have h𝒜c : ContinuousOn 𝒜 (Icc a b) := by
    have := intervalIntegral.continuousOn_primitive_interval' hA left_mem_uIcc
    rw [uIcc_of_le hab.le] at this
    rw [h𝒜def]
    exact this
  -- the candidate `W` for the derivative of `y`
  have hGinv : ContDiffOn ℝ ∞ (fun p => (G p).inverse) U := contDiffOn_inverse hU hG hpos
  obtain ⟨W, hWdef⟩ : ∃ W : ℝ → F,
      W = fun s => (G (y s)).inverse ((1 / 2 : ℝ) • dualL (𝒜 s + C)) := ⟨_, rfl⟩
  have hWc : ContinuousOn W (Icc a b) := by
    have h1 : ContinuousOn (fun s => dualL (𝒜 s + C)) (Icc a b) :=
      dualL.continuous.comp_continuousOn (h𝒜c.add continuousOn_const)
    have h2 : ContinuousOn (fun s => (1 / 2 : ℝ) • dualL (𝒜 s + C)) (Icc a b) :=
      h1.const_smul (1 / 2 : ℝ)
    have h3 : ContinuousOn (fun s => (G (y s)).inverse) (Icc a b) :=
      hGinv.continuousOn.comp hlip.continuousOn hyU
    rw [hWdef]
    exact h3.clm_apply h2
  -- `y' = W` almost everywhere
  have hyW : ∀ᵐ s, s ∈ Ioc a b → deriv y s = W s := by
    rw [← ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hC', ae_restrict_mem measurableSet_Ioc] with s hs hsI
    have h1 : (2 : ℝ) • G (y s) (deriv y s) = dualL (𝒜 s + C) := by
      rw [← hs, dualL_dualSymm]
    have h2 : G (y s) (deriv y s) = (1 / 2 : ℝ) • dualL (𝒜 s + C) := by
      rw [← h1, smul_smul]
      norm_num
    rw [hWdef]
    show deriv y s = (G (y s)).inverse ((1 / 2 : ℝ) • dualL (𝒜 s + C))
    rw [← h2, inverse_apply_self (hpos (y s) (hyU s (Ioc_subset_Icc_self hsI)))]
  -- the primitive of `W`
  have hWi : IntervalIntegrable W volume a b :=
    ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hab.le]; exact hWc)
  have hWderiv : ∀ x ∈ Ioo a b, HasDerivAt (fun s => ∫ t in a..s, W t) (W x) x := by
    intro x hx
    refine intervalIntegral.integral_hasDerivAt_right (hWi.mono_set ?_)
      ((hWc.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx)
      (hWc.continuousAt (Icc_mem_nhds hx.1 hx.2))
    exact uIcc_subset_uIcc left_mem_uIcc (by rw [uIcc_of_le hab.le]; exact Ioo_subset_Icc_self hx)
  -- `y` is the primitive of `W` (fundamental theorem of calculus for Lipschitz functions)
  obtain ⟨MW, hMW⟩ := isCompact_Icc.exists_bound_of_continuousOn hWc
  have hWbd : ∀ s ∈ Icc a b, ‖W s‖ ≤ MW.toNNReal := fun s hs =>
    (hMW s hs).trans (Real.le_coe_toNNReal MW)
  have hprim : ∀ s ∈ Icc a b, y s = y a + ∫ t in a..s, W t := by
    have hg : LipschitzOnWith (K + MW.toNNReal) (fun s => y s - ∫ t in a..s, W t) (Icc a b) :=
      hlip.sub (lipschitzOnWith_primitive hab.le hWi hWbd)
    have hgac : AbsolutelyContinuousOnInterval (fun s => y s - ∫ t in a..s, W t) a b :=
      LipschitzOnWith.absolutelyContinuousOnInterval (by rw [uIcc_of_le hab.le]; exact hg)
    have hg0 : ∀ᵐ x, x ∈ uIcc a b → HasDerivAt (fun s => y s - ∫ t in a..s, W t) 0 x := by
      filter_upwards [ae_mem_Ioo_of_mem_Icc a b, ae_differentiableAt_of_lipschitzOn hlip, hyW]
        with x hx hdx hyWx hxI
      rw [uIcc_of_le hab.le] at hxI
      have hxo := hx hxI
      have h1 : HasDerivAt y (W x) x := by
        rw [← hyWx (Ioo_subset_Ioc_self hxo)]
        exact (hdx hxo).hasDerivAt
      have h2 := h1.sub (hWderiv x hxo)
      rwa [sub_self] at h2
    obtain ⟨c, hc⟩ := hgac.const_of_ae_hasDerivAt_zero hg0
    intro s hs
    have h1 : y s - ∫ t in a..s, W t = c := hc s (by rw [uIcc_of_le hab.le]; exact hs)
    have h2 : y a - ∫ t in a..a, W t = c := hc a left_mem_uIcc
    rw [integral_same, sub_zero] at h2
    calc y s = (y s - ∫ t in a..s, W t) + ∫ t in a..s, W t := (sub_add_cancel _ _).symm
      _ = y a + ∫ t in a..s, W t := by rw [h1, h2]
  -- hence `y` is differentiable on `(a, b)` with derivative `W`
  have hyderiv : ∀ s ∈ Ioo a b, HasDerivAt y (W s) s := by
    intro s hs
    refine ((hWderiv s hs).const_add (y a)).congr_of_eventuallyEq ?_
    filter_upwards [Icc_mem_nhds hs.1 hs.2] with r hr
    exact hprim r hr
  have hderiv_eq : ∀ s ∈ Ioo a b, deriv y s = W s := fun s hs => (hyderiv s hs).deriv
  -- the Euler-Lagrange equation in integrated form, now on all of `(a, b)`
  have hkey : ∀ s ∈ Ioo a b, G (y s) (deriv y s) = (1 / 2 : ℝ) • dualL (𝒜 s + C) := by
    intro s hs
    rw [hderiv_eq s hs, hWdef]
    exact apply_inverse (hpos (y s) (hyU s (Ioo_subset_Icc_self hs))) _
  -- `A` is continuous on `(a, b)`, so `𝒜' = A` there
  have hDGc : ContinuousOn (fun p => fderiv ℝ G p) U :=
    hG.continuousOn_fderiv_of_isOpen hU (by simp)
  have hAc : ContinuousOn A (Ioo a b) := by
    have hc1 : ContinuousOn (fun s => fderiv ℝ G (y s)) (Ioo a b) :=
      (hDGc.comp hlip.continuousOn hyU).mono Ioo_subset_Icc_self
    have hc2 : ContinuousOn W (Ioo a b) := hWc.mono Ioo_subset_Icc_self
    have h1 : ContinuousOn (fun s => dualSymm (dG G (y s) (W s))) (Ioo a b) :=
      dualSymm.continuous.comp_continuousOn (continuousOn_dG G hc1 hc2)
    refine h1.congr fun s hs => ?_
    simp only [hAdef]
    rw [hderiv_eq s hs]
  have h𝒜deriv : ∀ s ∈ Ioo a b, HasDerivAt 𝒜 (A s) s := by
    intro s hs
    rw [h𝒜def]
    exact intervalIntegral.integral_hasDerivAt_right
      (hA.mono_set (uIcc_subset_uIcc left_mem_uIcc
        (by rw [uIcc_of_le hab.le]; exact Ioo_subset_Icc_self hs)))
      (hAc.stronglyMeasurableAtFilter isOpen_Ioo s hs)
      (hAc.continuousAt (Ioo_mem_nhds hs.1 hs.2))
  -- smoothness: `(y, 𝒜)` solves a first order system with smooth right-hand side
  obtain ⟨Φ, hΦdef⟩ : ∃ Φ : F × F → F,
      Φ = fun z => (G z.1).inverse ((1 / 2 : ℝ) • dualL (z.2 + C)) := ⟨_, rfl⟩
  have hΦ : ContDiffOn ℝ ∞ Φ (U ×ˢ univ) := by
    have h1 : ContDiffOn ℝ ∞ (fun z : F × F => (G z.1).inverse) (U ×ˢ univ) :=
      hGinv.comp contDiff_fst.contDiffOn (fun z hz => hz.1)
    have h2 : ContDiff ℝ ∞ (fun z : F × F => (1 / 2 : ℝ) • dualL (z.2 + C)) :=
      (dualL.contDiff.comp (contDiff_snd.add contDiff_const)).const_smul _
    rw [hΦdef]
    exact h1.clm_apply h2.contDiffOn
  have hH : ContDiffOn ℝ ∞ (fun z : F × F => (Φ z, dualSymm (dG G z.1 (Φ z)))) (U ×ˢ univ) := by
    refine hΦ.prodMk ?_
    have h1 : ContDiffOn ℝ ∞ (fun z : F × F => fderiv ℝ G z.1) (U ×ˢ univ) :=
      (hG.fderiv_of_isOpen hU (le_of_eq rfl)).comp contDiff_fst.contDiffOn (fun z hz => hz.1)
    exact dualSymm.contDiff.comp_contDiffOn (contDiffOn_dG G h1 hΦ)
  have hZ : ∀ s ∈ Ioo a b, HasDerivAt (fun r => (y r, 𝒜 r))
      ((fun z : F × F => (Φ z, dualSymm (dG G z.1 (Φ z)))) (y s, 𝒜 s)) s := by
    intro s hs
    have h1 : W s = Φ (y s, 𝒜 s) := by rw [hWdef, hΦdef]
    have h2 : A s = dualSymm (dG G (y s) (Φ (y s, 𝒜 s))) := by
      rw [← h1, ← hderiv_eq s hs, hAdef]
    have h3 := (hyderiv s hs).prodMk (h𝒜deriv s hs)
    rw [h1, h2] at h3
    exact h3
  have hZsmooth := contDiffOn_of_hasDerivAt_comp isOpen_Ioo hH hZ
    (fun s hs => ⟨hyU s (Ioo_subset_Icc_self hs), mem_univ _⟩)
  have hysmooth : ContDiffOn ℝ ∞ y (Ioo a b) := contDiff_fst.comp_contDiffOn hZsmooth
  refine ⟨hysmooth, fun s hs w => ?_⟩
  -- the Euler-Lagrange equation
  have h1 : HasDerivAt (fun r => (1 / 2 : ℝ) * inner ℝ (𝒜 r + C) w)
      ((1 / 2 : ℝ) * inner ℝ (A s) w) s := by
    have h := ((h𝒜deriv s hs).add_const C).inner ℝ (hasDerivAt_const s w)
    rw [inner_zero_right, zero_add] at h
    exact h.const_mul (1 / 2 : ℝ)
  have h2 : (1 / 2 : ℝ) * inner ℝ (A s) w =
      (1 / 2 : ℝ) * fderiv ℝ G (y s) w (deriv y s) (deriv y s) := by
    rw [hAdef, inner_dualSymm, dG_apply]
  rw [← h2]
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
  rw [hkey r hr, smul_apply, dualL_apply, smul_eq_mul]

end CoordRegularity
end Submission.Obl.SphereFlow__ThreeD__type_one_roundness
