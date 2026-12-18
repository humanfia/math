import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.MeasureTheory.Function.Jacobian

/-! # Area of an injectively parametrized regular set

The source and target dimensions need not agree. All Hausdorff measures
here use the metric convention of the question. Use the same dimension
on source and target, so the normalization constants cancel.
-/
open MeasureTheory MeasureTheory.Measure Module Filter Set
open scoped ContDiff Topology ENNReal NNReal

set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__areaFormulas

variable {U V : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [FiniteDimensional ℝ U] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace U] [BorelSpace U] [MeasurableSpace V] [BorelSpace V]

omit [InnerProductSpace ℝ U] [FiniteDimensional ℝ U] [InnerProductSpace ℝ V]
  [MeasurableSpace U] [BorelSpace U] in
theorem relative_volume {s : Set U} {f g : U → V} {K : ℝ≥0} (n : ℕ) (hi : InjOn g s)
    (hd : ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) ≤ K * dist (g x) (g y)) :
    μH[n] (f '' s) ≤ (K : ℝ≥0∞)^n * μH[n] (g '' s) := by
  let h := f ∘ Function.invFunOn g s
  have he (x) (hx : x ∈ s) : h (g x) = f x :=
    congrArg f (hi.leftInvOn_invFunOn hx)
  have hem : h '' (g '' s) = f '' s := by
    rw [image_image]
    exact image_congr he
  have hl : LipschitzOnWith K h (g '' s) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    rw [he x hx, he y hy]
    exact hd _ hx _ hy
  rw [← hem, ← ENNReal.rpow_natCast]
  exact hl.hausdorffMeasure_image_le (by positivity)

omit [MeasurableSpace U] [BorelSpace U] [MeasurableSpace V] [BorelSpace V] in
theorem relative_dist {f : U → V} {D : U →L[ℝ] V} {p : U}
    (hf : HasStrictFDerivAt f D p) (hi : Function.Injective D)
    {K : ℝ≥0} (hk : 1 < K) :
    ∃ s ∈ 𝓝 p, ∀ x ∈ s, ∀ y ∈ s,
      dist (f x) (f y) ≤ K * dist (D x) (D y) ∧
      dist (D x) (D y) ≤ K * dist (f x) (f y) := by
  obtain ⟨B,hB,hD⟩ := D.toLinearMap.injective_iff_antilipschitz.mp hi
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  have hk' : (1 : ℝ) < K := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < K := zero_lt_one.trans hk'
  let e := ((K : ℝ) - 1) / (K * (B : ℝ))
  have he : 0 < e := div_pos (sub_pos.mpr hk') (mul_pos hk0 hB')
  obtain ⟨s,hs,hs'⟩ := hf.approximates_deriv_on_nhds (c := ⟨e,he.le⟩) (Or.inr he)
  refine ⟨s,hs,?_⟩
  intro x hx y hy
  have h₁ := hs' x hx y hy
  rw [map_sub] at h₁
  have h₂ : dist x y ≤ B * dist (D x) (D y) := hD.le_mul_dist _ _
  have h₃ : |dist (f x) (f y) - dist (D x) (D y)| ≤ e * (B * dist (D x) (D y)) := by
    simp only [dist_eq_norm] at h₂ ⊢
    exact (abs_norm_sub_norm_le _ _).trans
      (h₁.trans (mul_le_mul_of_nonneg_left h₂ he.le))
  have hp : 0 ≤ dist (D x) (D y) := dist_nonneg
  have h₄ := (abs_le.mp h₃)
  have eq : e * (B * dist (D x) (D y)) = (K - (1 : ℝ)) * dist (D x) (D y) / K := by
    dsimp only [e]
    field_simp
  rw [eq] at h₄
  constructor
  · have hh := h₄.2.trans (div_le_self (mul_nonneg (sub_nonneg.mpr hk'.le) hp) hk'.le)
    linarith
  · have hh := (le_div_iff₀ hk0).mp (neg_le.mp h₄.1)
    linarith


variable [CompleteSpace V]

omit [MeasurableSpace U] [BorelSpace U] [MeasurableSpace V] [BorelSpace V] in
theorem continuous_normDet : Continuous (fun A : U →L[ℝ] V => A.toLinearMap.normDet) := by
  have : CompleteSpace U := FiniteDimensional.completeSpace ℝ U
  have h : Continuous (fun A : U →L[ℝ] V => (A.adjoint ∘L A).det) :=
    ContinuousLinearMap.continuous_det.comp
      (ContinuousLinearMap.adjoint.continuous.clm_comp continuous_id)
  refine h.sqrt.congr ?_
  intro A
  have hs : A.toLinearMap.normDet ^ 2 = (A.adjoint ∘L A).det := A.normDet_sq
  rw [← hs, Real.sqrt_sq A.toLinearMap.normDet_nonneg]

def volumeFactor (f : U → V) (x : U) : ℝ≥0∞ :=
  ENNReal.ofReal (fderiv ℝ f x).toLinearMap.normDet

omit [MeasurableSpace U] [BorelSpace U] [MeasurableSpace V] [BorelSpace V] in
theorem volumeFactor_near {f : U → V} {p : U}
    (hf : ContDiffAt ℝ 1 f p) (hi : Function.Injective (fderiv ℝ f p))
    {K : ℝ≥0} (hk : 1 < K) :
    ∀ᶠ x in 𝓝 p, volumeFactor f x ≤ K * volumeFactor f p ∧
      volumeFactor f p ≤ K * volumeFactor f x := by
  let g := fun x => (fderiv ℝ f x).toLinearMap.normDet
  have hc : ContinuousAt g p := continuous_normDet.continuousAt.comp
    (hf.fderiv_right (m := 0) (by simp)).continuousAt
  have hg : 0 < g p := lt_of_le_of_ne (LinearMap.normDet_nonneg _) <| fun e =>
    (LinearMap.normDet_eq_zero_iff_ker_ne_bot.mp e.symm) (LinearMap.ker_eq_bot.mpr hi)
  have hK : (1 : ℝ) < K := by exact_mod_cast hk
  have hp : g p < K * g p := lt_mul_of_one_lt_left hg hK
  have hn : ∀ᶠ x in 𝓝 p, g p < K * g x :=
    continuousAt_const.eventually_lt (continuousAt_const.mul hc) hp
  filter_upwards [hn, hc.eventually (gt_mem_nhds hp)] with x h₁ h₂
  constructor
  · simpa only [ENNReal.ofReal_mul K.coe_nonneg, ENNReal.ofReal_coe_nnreal] using!
      ENNReal.ofReal_le_ofReal h₂.le
  · simpa only [ENNReal.ofReal_mul K.coe_nonneg, ENNReal.ofReal_coe_nnreal] using!
      ENNReal.ofReal_le_ofReal h₁.le

theorem volume_compare {f : U → V} {p : U}
    (hf : ContDiffAt ℝ 1 f p) (hi : Function.Injective (fderiv ℝ f p))
    {K : ℝ≥0} (hk : 1 < K) :
    ∃ u ∈ 𝓝 p, ∀ s ⊆ u, MeasurableSet s → InjOn f s →
      μH[finrank ℝ U] (f '' s) ≤
        (K : ℝ≥0∞)^(finrank ℝ U + 1) * ∫⁻ x in s, volumeFactor f x ∂μH[finrank ℝ U] ∧
      (∫⁻ x in s, volumeFactor f x ∂μH[finrank ℝ U]) ≤
        (K : ℝ≥0∞)^(finrank ℝ U + 1) * μH[finrank ℝ U] (f '' s) := by
  obtain ⟨t,ht,hcmp⟩ := relative_dist (hf.hasStrictFDerivAt (hf.differentiableAt (by simp)).hasFDerivAt (by simp)) hi hk
  obtain ⟨u,hu,hvg⟩ := eventually_iff_exists_mem.mp (volumeFactor_near hf hi hk)
  refine ⟨t ∩ u, inter_mem ht hu, ?_⟩
  intro s hs hms hinj
  let D := fderiv ℝ f p
  let n := finrank ℝ U
  have he : μH[n] (D '' s) = volumeFactor f p * μH[n] s :=
    LinearMap.hausdorffMeasure_image _ s
  have hl := relative_volume (f := f) n (hi.injOn (s := s)) (fun x hx y hy =>
    (hcmp x (hs hx).1 y (hs hy).1).1)
  have hr := relative_volume (f := D) n hinj (fun x hx y hy =>
    (hcmp x (hs hx).1 y (hs hy).1).2)
  rw [pow_succ]
  constructor
  · have hm : (∫⁻ _ in s, volumeFactor f p ∂μH[n]) ≤
        ∫⁻ x in s, (K : ℝ≥0∞) * volumeFactor f x ∂μH[n] :=
      setLIntegral_mono' hms fun x hx => (hvg x (hs hx).2).2
    rw [setLIntegral_const, lintegral_const_mul' _ _ (ENNReal.coe_ne_top)] at hm
    rw [mul_assoc]
    exact hl.trans (mul_le_mul_right (he.le.trans hm) _)
  · have hm : (∫⁻ x in s, volumeFactor f x ∂μH[n]) ≤
        ∫⁻ _ in s, (K : ℝ≥0∞) * volumeFactor f p ∂μH[n] :=
      setLIntegral_mono' hms fun x hx => (hvg x (hs hx).2).1
    rw [setLIntegral_const, mul_assoc, ← he] at hm
    rw [mul_comm ((K : ℝ≥0∞) ^ _), mul_assoc]
    exact hm.trans (mul_le_mul_right hr _)


theorem volume_compare_global {f : U → V} {s : Set U}
    (hs : MeasurableSet s) (hf : ∀ p ∈ s, ContDiffAt ℝ 1 f p)
    (hi : ∀ p ∈ s, Function.Injective (fderiv ℝ f p)) (hj : InjOn f s)
    {K : ℝ≥0} (hk : 1 < K) :
    μH[finrank ℝ U] (f '' s) ≤
        (K : ℝ≥0∞)^(finrank ℝ U + 1) * ∫⁻ x in s, volumeFactor f x ∂μH[finrank ℝ U] ∧
      (∫⁻ x in s, volumeFactor f x ∂μH[finrank ℝ U]) ≤
        (K : ℝ≥0∞)^(finrank ℝ U + 1) * μH[finrank ℝ U] (f '' s) := by
  rcases s.eq_empty_or_nonempty with rfl|hs'
  · simp
  have : Nonempty s := hs'.to_subtype
  have : CompleteSpace U := FiniteDimensional.completeSpace ℝ U
  choose u hu hlocal using fun p : s => volume_compare (hf p p.2) (hi p p.2) hk
  have hl : IsLindelof s := .of_coe
  obtain ⟨a,ha⟩ := hl.indexed_countable_subcover (fun p => interior (u p))
    (fun _ => isOpen_interior) (fun x hx =>
      mem_iUnion.mpr ⟨⟨x,hx⟩, mem_interior_iff_mem_nhds.mpr (hu ⟨x,hx⟩)⟩)
  let T : ℕ → Set U := fun i => s ∩ interior (u (a i))
  let W := disjointed T
  have hm (i : ℕ) : MeasurableSet (W i) :=
    MeasurableSet.disjointed (f := T) (fun _ => hs.inter isOpen_interior.measurableSet) i
  have hsub (i : ℕ) : W i ⊆ s := (disjointed_le T i).trans inter_subset_left
  have hdis : Pairwise (Function.onFun Disjoint W) := disjoint_disjointed T
  have hdis' : Pairwise (Function.onFun Disjoint (fun i => f '' W i)) := by
    intro i j hij
    refine disjoint_left.mpr ?_
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,hxy⟩
    have e := hj (hsub j hy) (hsub i hx) hxy
    exact disjoint_left.mp (hdis hij) hx (e ▸ hy)
  have hm' (i : ℕ) : MeasurableSet (f '' W i) :=
    (hm i).image_of_continuousOn_injOn
      (fun x hx => (hf x (hsub i hx)).continuousAt.continuousWithinAt) (hj.mono (hsub i))
  have hall : ⋃ i, W i = s := by
    change ⋃ i, disjointed T i = _
    rw [iUnion_disjointed]
    apply Subset.antisymm (iUnion_subset fun _ => inter_subset_left)
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (ha hx)
    exact mem_iUnion.mpr ⟨i,hx,hi⟩
  have h (i : ℕ) := hlocal (a i) (W i)
    (fun x hx => interior_subset (disjointed_le T i hx).2) (hm i) (hj.mono (hsub i))
  rw [← hall, image_iUnion, measure_iUnion hdis' hm', lintegral_iUnion hm hdis,
    ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  exact ⟨tsum_le_tsum fun i => (h i).1, tsum_le_tsum fun i => (h i).2⟩

theorem volume_le_of_factor {x y : ℝ≥0∞} {n : ℕ}
    (h : ∀ c : ℝ≥0, 1 < c → x ≤ (c : ℝ≥0∞)^n * y) : x ≤ y := by
  have ht : Tendsto (fun c : ℝ≥0 => (c : ℝ≥0∞)) (𝓝[>] 1) (𝓝 1) := by
    rw [← ENNReal.coe_one]
    exact ENNReal.tendsto_coe.mpr nhdsWithin_le_nhds
  have hp := ENNReal.Tendsto.mul_const (b := y) (ENNReal.Tendsto.pow (n := n) ht) (Or.inl (by simp))
  rw [one_pow, one_mul] at hp
  exact ge_of_tendsto hp (eventually_mem_nhdsWithin.mono fun c hc => h c hc)

/-- The area formula for an injective immersion on any measurable set, in the
normalization given by the Hausdorff measures on both sides. -/
theorem volume_image {f : U → V} {s : Set U}
    (hs : MeasurableSet s) (hf : ∀ p ∈ s, ContDiffAt ℝ 1 f p)
    (hi : ∀ p ∈ s, Function.Injective (fderiv ℝ f p)) (hj : InjOn f s) :
    μH[finrank ℝ U] (f '' s) = ∫⁻ x in s, volumeFactor f x ∂μH[finrank ℝ U] :=
  le_antisymm (volume_le_of_factor fun _ hc => (volume_compare_global hs hf hi hj hc).1)
    (volume_le_of_factor fun _ hc => (volume_compare_global hs hf hi hj hc).2)


theorem volume_map {f : U → V} {s : Set U}
    (hs : MeasurableSet s) (hf : ∀ p ∈ s, ContDiffAt ℝ 1 f p)
    (hi : ∀ p ∈ s, Function.Injective (fderiv ℝ f p)) (hj : InjOn f s)
    (hm : Measurable f) :
    (μH[finrank ℝ U] : Measure V).restrict (f '' s) =
      Measure.map f (((μH[finrank ℝ U] : Measure U).restrict s).withDensity (volumeFactor f)) := by
  ext t ht
  rw [Measure.restrict_apply ht, Measure.map_apply hm ht, withDensity_apply _ (hm ht),
    Measure.restrict_restrict (hm ht)]
  rw [← volume_image ((hm ht).inter hs) (fun x hx => hf x hx.2)
      (fun x hx => hi x hx.2) (hj.mono inter_subset_right)]
  rw [image_preimage_inter]

theorem volume_image_integral [FiniteDimensional ℝ V] {f : U → V} {s : Set U}
    (hs : MeasurableSet s) (hf : ∀ p ∈ s, ContDiffAt ℝ 1 f p)
    (hi : ∀ p ∈ s, Function.Injective (fderiv ℝ f p)) (hj : InjOn f s)
    (hm : Measurable f) {g : V → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ y in f '' s, g y ∂μH[finrank ℝ U]) =
      ∫⁻ x in s, volumeFactor f x * g (f x) ∂μH[finrank ℝ U] := by
  have hd : Measurable (volumeFactor f) :=
    (continuous_normDet.measurable.comp (measurable_fderiv ℝ f)).ennreal_ofReal
  rw [volume_map hs hf hi hj hm, lintegral_map hg hm]
  exact lintegral_withDensity_eq_lintegral_mul _ hd (hg.comp hm)

end Submission.Obl.Clifford__areaFormulas

