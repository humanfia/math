import Submission.CaratheodoryInsideHomeomorph

open Set Metric Function Filter Complex
open scoped ENNReal NNReal Topology Real OnePoint

namespace Submission

noncomputable section

noncomputable def complexOnePointInv (point : OnePoint ℂ) : OnePoint ℂ := by
  classical
  exact point.elim (0 : ℂ) fun value ↦
    if value = 0 then OnePoint.infty else ((value⁻¹ : ℂ) : OnePoint ℂ)

@[simp]
theorem complexOnePointInv_infty :
    complexOnePointInv (OnePoint.infty : OnePoint ℂ) = (0 : ℂ) :=
  rfl

@[simp]
theorem complexOnePointInv_zero :
    complexOnePointInv ((0 : ℂ) : OnePoint ℂ) = OnePoint.infty := by
  simp [complexOnePointInv]

theorem complexOnePointInv_coe_of_ne_zero {value : ℂ} (value_ne_zero : value ≠ 0) :
    complexOnePointInv (value : OnePoint ℂ) = ((value⁻¹ : ℂ) : OnePoint ℂ) := by
  simp [complexOnePointInv, value_ne_zero]

theorem complexOnePointInv_involutive : Function.Involutive complexOnePointInv := by
  intro point
  induction point using OnePoint.rec with
  | infty => simp
  | coe value =>
      by_cases value_zero : value = 0
      · subst value
        simp
      · rw [complexOnePointInv_coe_of_ne_zero value_zero,
          complexOnePointInv_coe_of_ne_zero (inv_ne_zero value_zero), inv_inv]

theorem complexOnePointInv_coe_continuous :
    Continuous (fun value : ℂ ↦ complexOnePointInv (value : OnePoint ℂ)) := by
  rw [continuous_iff_continuousAt]
  intro value
  by_cases value_zero : value = 0
  · subst value
    have inverse_tendsto_infty :
        Tendsto (fun nearby : ℂ ↦ ((nearby⁻¹ : ℂ) : OnePoint ℂ))
          (𝓝[≠] (0 : ℂ)) (𝓝 OnePoint.infty) := by
      have inverse_tendsto := Filter.tendsto_inv₀_nhdsNE_zero (α := ℂ)
      rw [Metric.cobounded_eq_cocompact, ← Filter.coclosedCompact_eq_cocompact] at inverse_tendsto
      exact OnePoint.tendsto_coe_infty.comp inverse_tendsto
    have branch_tendsto_infty :
        Tendsto (fun nearby : ℂ ↦ complexOnePointInv (nearby : OnePoint ℂ))
          (𝓝[≠] (0 : ℂ)) (𝓝 OnePoint.infty) := by
      apply inverse_tendsto_infty.congr'
      filter_upwards [self_mem_nhdsWithin] with nearby nearby_ne
      exact (complexOnePointInv_coe_of_ne_zero nearby_ne).symm
    change Tendsto (fun nearby : ℂ ↦ complexOnePointInv (nearby : OnePoint ℂ))
      (𝓝 (0 : ℂ)) (𝓝 (complexOnePointInv ((0 : ℂ) : OnePoint ℂ)))
    rw [complexOnePointInv_zero, ← nhdsNE_sup_pure]
    exact branch_tendsto_infty.sup (by
      simpa using tendsto_pure_nhds
        (fun nearby : ℂ ↦ complexOnePointInv (nearby : OnePoint ℂ)) 0)
  · have inverse_continuous : ContinuousAt
        (fun nearby : ℂ ↦ ((nearby⁻¹ : ℂ) : OnePoint ℂ)) value :=
      OnePoint.continuous_coe.continuousAt.comp (continuousAt_inv₀ value_zero)
    apply inverse_continuous.congr_of_eventuallyEq
    filter_upwards [(isOpen_compl_singleton.mem_nhds value_zero)] with nearby nearby_ne
    exact complexOnePointInv_coe_of_ne_zero nearby_ne

theorem complexOnePointInv_tendsto_infty :
    Tendsto (fun value : ℂ ↦ complexOnePointInv (value : OnePoint ℂ))
      (Filter.coclosedCompact ℂ) (𝓝 ((0 : ℂ) : OnePoint ℂ)) := by
  have inverse_tendsto_zero := Filter.tendsto_inv₀_cobounded (α := ℂ)
  rw [Metric.cobounded_eq_cocompact, ← Filter.coclosedCompact_eq_cocompact] at inverse_tendsto_zero
  have coe_inverse_tendsto_zero :
      Tendsto (fun value : ℂ ↦ ((value⁻¹ : ℂ) : OnePoint ℂ))
        (Filter.coclosedCompact ℂ) (𝓝 ((0 : ℂ) : OnePoint ℂ)) :=
    (show Tendsto ((↑) : ℂ → OnePoint ℂ) (𝓝 (0 : ℂ))
        (𝓝 ((0 : ℂ) : OnePoint ℂ)) from OnePoint.continuous_coe.continuousAt).comp
      inverse_tendsto_zero
  apply coe_inverse_tendsto_zero.congr'
  have eventually_ne_zero : ∀ᶠ value : ℂ in Filter.coclosedCompact ℂ, value ≠ 0 := by
    have complement_mem : ({0}ᶜ : Set ℂ) ∈ Filter.coclosedCompact ℂ :=
      isCompact_singleton.compl_mem_coclosedCompact_of_isClosed isClosed_singleton
    filter_upwards [complement_mem] with value value_mem
    simpa only [mem_compl_iff, mem_singleton_iff] using value_mem
  filter_upwards [eventually_ne_zero] with value value_ne_zero
  exact (complexOnePointInv_coe_of_ne_zero value_ne_zero).symm

theorem complexOnePointInv_continuous : Continuous complexOnePointInv := by
  rw [OnePoint.continuous_iff]
  exact ⟨complexOnePointInv_tendsto_infty, complexOnePointInv_coe_continuous⟩

noncomputable def complexOnePointInvHomeomorph : OnePoint ℂ ≃ₜ OnePoint ℂ where
  __ := complexOnePointInv_involutive.toPerm complexOnePointInv
  continuous_toFun := complexOnePointInv_continuous
  continuous_invFun := complexOnePointInv_continuous

@[simp]
theorem complexOnePointInvHomeomorph_apply (point : OnePoint ℂ) :
    complexOnePointInvHomeomorph point = complexOnePointInv point :=
  rfl

noncomputable def complexOnePointInversionAround (center : ℂ) :
    OnePoint ℂ ≃ₜ OnePoint ℂ :=
  (Homeomorph.onePointCongr (affineHomeomorph (1 : ℂ) (-center) one_ne_zero)).trans
    complexOnePointInvHomeomorph

@[simp]
theorem complexOnePointInversionAround_infty (center : ℂ) :
    complexOnePointInversionAround center OnePoint.infty = ((0 : ℂ) : OnePoint ℂ) := by
  simp only [complexOnePointInversionAround, Homeomorph.trans_apply,
    Homeomorph.onePointCongr_apply, OnePoint.map_infty,
    complexOnePointInvHomeomorph_apply, complexOnePointInv_infty]

@[simp]
theorem complexOnePointInversionAround_center (center : ℂ) :
    complexOnePointInversionAround center (center : OnePoint ℂ) = OnePoint.infty := by
  simp only [complexOnePointInversionAround, Homeomorph.trans_apply,
    Homeomorph.onePointCongr_apply, OnePoint.map_some, affineHomeomorph_apply,
    one_mul, add_neg_cancel, complexOnePointInvHomeomorph_apply,
    complexOnePointInv_zero]

theorem complexOnePointInversionAround_coe_of_ne
    {center point : ℂ} (point_ne_center : point ≠ center) :
    complexOnePointInversionAround center (point : OnePoint ℂ) =
      (((point - center)⁻¹ : ℂ) : OnePoint ℂ) := by
  have difference_ne : point - center ≠ 0 := sub_ne_zero.mpr point_ne_center
  rw [complexOnePointInversionAround, Homeomorph.trans_apply,
    Homeomorph.onePointCongr_apply, OnePoint.map_some, affineHomeomorph_apply,
    one_mul, ← sub_eq_add_neg, complexOnePointInvHomeomorph_apply,
    complexOnePointInv_coe_of_ne_zero difference_ne]

noncomputable def planeOnePointComplexHomeomorph : OnePoint Plane ≃ₜ OnePoint ℂ :=
  Homeomorph.onePointCongr planeComplexHomeomorph

noncomputable def planeInversionAround (center point : Plane) : Plane :=
  planeComplexHomeomorph.symm
    ((planeComplexHomeomorph point - planeComplexHomeomorph center)⁻¹)

noncomputable def planeOnePointInversionAround (center : Plane) :
    OnePoint Plane ≃ₜ OnePoint Plane :=
  planeOnePointComplexHomeomorph.trans
    (complexOnePointInversionAround (planeComplexHomeomorph center) |>.trans
      planeOnePointComplexHomeomorph.symm)

@[simp]
theorem planeOnePointInversionAround_infty (center : Plane) :
    planeOnePointInversionAround center OnePoint.infty = ((0 : Plane) : OnePoint Plane) := by
  simp [planeOnePointInversionAround, planeOnePointComplexHomeomorph]

@[simp]
theorem planeOnePointInversionAround_center (center : Plane) :
    planeOnePointInversionAround center (center : OnePoint Plane) = OnePoint.infty := by
  simp [planeOnePointInversionAround, planeOnePointComplexHomeomorph]

theorem planeOnePointInversionAround_coe_of_ne
    {center point : Plane} (point_ne_center : point ≠ center) :
    planeOnePointInversionAround center (point : OnePoint Plane) =
      (planeInversionAround center point : OnePoint Plane) := by
  have complex_ne : planeComplexHomeomorph point ≠ planeComplexHomeomorph center :=
    fun values_eq ↦ point_ne_center (planeComplexHomeomorph.injective values_eq)
  rw [planeOnePointInversionAround, Homeomorph.trans_apply, Homeomorph.trans_apply,
    planeOnePointComplexHomeomorph, Homeomorph.onePointCongr_apply, OnePoint.map_some,
    complexOnePointInversionAround_coe_of_ne complex_ne,
    Homeomorph.onePointCongr_symm_apply, OnePoint.map_some]
  rfl

theorem planeInversionAround_continuousOn (center : Plane) :
    ContinuousOn (planeInversionAround center) ({center}ᶜ : Set Plane) := by
  intro point point_ne_center
  have complex_difference_ne :
      planeComplexHomeomorph point - planeComplexHomeomorph center ≠ 0 := by
    rw [sub_ne_zero]
    exact fun values_eq ↦ point_ne_center (planeComplexHomeomorph.injective values_eq)
  have difference_continuous : ContinuousAt
      (fun nearby : Plane ↦ planeComplexHomeomorph nearby - planeComplexHomeomorph center) point :=
    planeComplexHomeomorph.continuous.continuousAt.sub continuousAt_const
  have complex_inverse_continuous : ContinuousAt (fun value : ℂ ↦ value⁻¹)
      (planeComplexHomeomorph point - planeComplexHomeomorph center) :=
    continuousAt_inv₀ complex_difference_ne
  have inverse_continuous : ContinuousAt
      (fun nearby : Plane ↦
        (planeComplexHomeomorph nearby - planeComplexHomeomorph center)⁻¹) point := by
    simpa only [Function.comp_def] using
      complex_inverse_continuous.comp (x := point) difference_continuous
  have plane_continuous : ContinuousAt (planeInversionAround center) point := by
    change ContinuousAt (fun nearby : Plane ↦ planeComplexHomeomorph.symm
      ((planeComplexHomeomorph nearby - planeComplexHomeomorph center)⁻¹)) point
    simpa only [Function.comp_def] using
      planeComplexHomeomorph.symm.continuous.continuousAt.comp (x := point) inverse_continuous
  exact plane_continuous.continuousWithinAt

theorem planeInversionAround_injOn (center : Plane) :
    Set.InjOn (planeInversionAround center) ({center}ᶜ : Set Plane) := by
  intro left left_ne_center right right_ne_center values_eq
  have compactified_values_eq :
      planeOnePointInversionAround center (left : OnePoint Plane) =
        planeOnePointInversionAround center (right : OnePoint Plane) := by
    rw [planeOnePointInversionAround_coe_of_ne left_ne_center,
      planeOnePointInversionAround_coe_of_ne right_ne_center, values_eq]
  exact OnePoint.coe_injective
    (planeOnePointInversionAround center |>.injective compactified_values_eq)

theorem norm_planeInversionAround (center point : Plane) :
    ‖planeInversionAround center point‖ = ‖point - center‖⁻¹ := by
  simp only [planeInversionAround]
  change ‖planeComplexLinearIsometry.symm
    ((planeComplexLinearIsometry point - planeComplexLinearIsometry center)⁻¹)‖ =
      ‖point - center‖⁻¹
  rw [planeComplexLinearIsometry.symm.norm_map, norm_inv, ← map_sub,
    planeComplexLinearIsometry.norm_map]

end

end Submission
