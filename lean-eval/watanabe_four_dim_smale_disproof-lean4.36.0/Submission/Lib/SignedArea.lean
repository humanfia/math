import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Compactness.Lindelof

/-!
# Integrating a Jacobian by counting regular preimages

On the regular locus, the inverse function theorem gives a countable cover by
injective patches. Disjointifying the source patches preserves their images
with multiplicity. The sum of the image indicators counts each inverse image
once.

Adapted from: here:o012
-/

namespace Submission.Lib.SignedArea

open Set Function MeasureTheory MeasureTheory.Measure
open scoped Topology ENNReal

noncomputable section

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X]

private theorem regular_patches {f : X → X} {s : Set X} (hs : MeasurableSet s)
    (hf : ∀ x ∈ s, ContDiffAt ℝ 1 f x)
    (hreg : ∀ x ∈ s, (fderiv ℝ f x).det ≠ 0) :
    ∃ a : ℕ → Set X, (∀ n, MeasurableSet (a n)) ∧ Pairwise (onFun Disjoint a) ∧
      (⋃ n, a n) = s ∧ ∀ n, InjOn f (a n) := by
  classical
  let : CompleteSpace X := FiniteDimensional.completeSpace ℝ X
  rcases s.eq_empty_or_nonempty with rfl | ⟨x₀,h₀⟩
  · exact ⟨fun _ ↦ ∅, fun _ ↦ MeasurableSet.empty, fun _ _ _ ↦ by simp,
      by simp, fun _ ↦ injOn_empty _⟩
  have : Nonempty s := ⟨⟨x₀,h₀⟩⟩
  have hlocal (x : s) : ∃ U : Set X, IsOpen U ∧ x.val ∈ U ∧ InjOn f U := by
    let L := fderiv ℝ f x.val
    have hk : L.toLinearMap.ker = ⊥ := not_ne_iff.mp (hreg x x.2 ∘ LinearMap.det_eq_zero_iff_ker_ne_bot.mpr)
    let e := ContinuousLinearEquiv.ofBijective L hk (LinearMap.ker_eq_bot_iff_range_eq_top.mp hk)
    have he : HasStrictFDerivAt f e.toContinuousLinearMap x.val :=
      (hf x x.2).hasStrictFDerivAt ((hf x x.2).differentiableAt (by simp)).hasFDerivAt one_ne_zero
    let p := he.toOpenPartialHomeomorph f
    exact ⟨p.source, p.open_source, he.mem_toOpenPartialHomeomorph_source, p.injOn⟩
  choose U hUo hUm hUi using hlocal
  obtain ⟨v,hv⟩ := (HereditarilyLindelofSpace.isLindelof s).indexed_countable_subcover U hUo
    (fun x hx ↦ mem_iUnion.mpr ⟨⟨x,hx⟩, hUm _⟩)
  let b (n : ℕ) := s ∩ U (v n)
  refine ⟨disjointed b, MeasurableSet.disjointed (fun n ↦ hs.inter (hUo (v n)).measurableSet),
    disjoint_disjointed _, ?_, fun n ↦ (hUi (v n)).mono (fun _ hx ↦ (disjointed_le b n hx).2)⟩
  rw [iUnion_disjointed]
  exact (iUnion_subset fun _ ↦ inter_subset_left).antisymm fun x hx ↦
    let ⟨n,hn⟩ := mem_iUnion.mp (hv hx)
    mem_iUnion.mpr ⟨n,hx,hn⟩

private def fiber {X Y : Type*} (f : X → Y) (s : Set X) (y : Y) : Set X := s ∩ f ⁻¹' {y}

private theorem sum_indicators_images {X Y : Type*} {f : X → Y} {s : Set X} (a : ℕ → Set X)
    (ha : Pairwise (onFun Disjoint a)) (hs : (⋃ i, a i) = s) (hi : ∀ i, InjOn f (a i))
    (y : Y) (hy : (fiber f s y).Finite) :
    ∑' i, (f '' a i).indicator (fun _ ↦ (1 : ℝ≥0∞)) y = ((fiber f s y).ncard : ℝ≥0∞) := by
  classical
  let u := hy.toFinset
  have hu (x : X) : x ∈ u ↔ x ∈ s ∧ f x = y := hy.mem_toFinset
  have hchoice (x : X) (hx : x ∈ u) : ∃ i, x ∈ a i := mem_iUnion.mp (hs ▸ ((hu x).mp hx).1)
  let I (x : X) := if hx : x ∈ u then (hchoice x hx).choose else 0
  have hI (x : X) (hx : x ∈ u) : x ∈ a (I x) := by
    simpa only [I, dite_eq_left hx] using (hchoice x hx).choose_spec
  have hImage (i : ℕ) : y ∈ f '' a i ↔ i ∈ u.image I := by
    constructor
    · rintro ⟨x,hx,hxy⟩
      have hxu := (hu x).mpr ⟨hs ▸ mem_iUnion_of_mem i hx, hxy⟩
      have he : I x = i := by
        by_contra hn
        exact disjoint_left.mp (ha hn) (hI x hxu) hx
      exact Finset.mem_image.mpr ⟨x,hxu,he⟩
    · intro h
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
      exact ⟨x,hI x hx, ((hu x).mp hx).2⟩
  have hInj : Set.InjOn I u := by
    intro x hx z hz he
    exact hi (I x) (hI x hx) (he ▸ hI z hz) (((hu x).mp hx).2.trans ((hu z).mp hz).2.symm)
  rw [tsum_eq_sum (s := u.image I) (fun i hi ↦ indicator_of_notMem (mt (hImage i).mp hi) _)]
  rw [Finset.sum_congr rfl (g := fun _ ↦ (1 : ℝ≥0∞)) (fun i hi ↦ indicator_of_mem ((hImage i).mpr hi) _)]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_image_of_injOn hInj]
  exact_mod_cast (Set.ncard_eq_toFinset_card _ hy).symm

/-- On a measurable regular locus, the integral of the absolute determinant is
the integral of the number of inverse images. Only almost-everywhere finite fibers
are needed. The count need not be bounded. -/
theorem regular_area_formula (μ : Measure X) [IsAddHaarMeasure μ] {f : X → X} {s : Set X}
    (hs : MeasurableSet s) (hf : ∀ x ∈ s, ContDiffAt ℝ 1 f x)
    (hreg : ∀ x ∈ s, (fderiv ℝ f x).det ≠ 0)
    (hint : IntegrableOn (fun x ↦ |(fderiv ℝ f x).det|) s μ)
    (hfin : ∀ᵐ y ∂μ, (s ∩ f ⁻¹' {y}).Finite) :
    Integrable (fun y ↦ ((s ∩ f ⁻¹' {y}).ncard : ℝ)) μ ∧
    (∫ x in s, |(fderiv ℝ f x).det| ∂μ) = ∫ y, ((s ∩ f ⁻¹' {y}).ncard : ℝ) ∂μ := by
  classical
  obtain ⟨a,hm,hd,hu,hi⟩ := regular_patches hs hf hreg
  have hsub (i : ℕ) : a i ⊆ s := hu ▸ subset_iUnion a i
  have hder (i : ℕ) (x : X) (hx : x ∈ a i) :
      HasFDerivWithinAt f (fderiv ℝ f x) (a i) x :=
    ((hf x (hsub i hx)).differentiableAt one_ne_zero).hasFDerivAt.hasFDerivWithinAt
  have him (i : ℕ) : MeasurableSet (f '' a i) :=
    measurable_image_of_fderivWithin (hm i) (hder i) (hi i)
  let F (i : ℕ) := (f '' a i).indicator (fun _ ↦ (1 : ℝ≥0∞))
  let m (y : X) := ∑' i, F i y
  have hF (i : ℕ) : Measurable (F i) := measurable_const.indicator (him i)
  have hmeas : Measurable m := by dsimp only [m]; fun_prop
  have heq : ∀ᵐ y ∂μ, m y = ((s ∩ f ⁻¹' {y}).ncard : ℝ≥0∞) :=
    hfin.mono (fun y hy ↦ sum_indicators_images a hd hu hi y hy)
  have hsum : (∫⁻ y, m y ∂μ) = ∫⁻ x in s, ENNReal.ofReal |(fderiv ℝ f x).det| ∂μ := by
    rw [← hu, lintegral_iUnion hm hd, show (∫⁻ y, m y ∂μ) = _ from lintegral_tsum (fun i ↦ (hF i).aemeasurable)]
    apply tsum_congr
    intro i
    rw [lintegral_abs_det_fderiv_eq_addHaar_image μ (hm i) (hder i) (hi i)]
    simp [F, lintegral_indicator (him i)]
  have hnon : 0 ≤ᵐ[μ.restrict s] fun x ↦ |(fderiv ℝ f x).det| := .of_forall fun _ ↦ abs_nonneg _
  have htotal := (ofReal_integral_eq_lintegral_ofReal hint hnon).trans hsum.symm
  have hmfinite : (∫⁻ y, m y ∂μ) ≠ ∞ := htotal ▸ ENNReal.ofReal_ne_top
  have hreal : (fun y ↦ (m y).toReal) =ᵐ[μ] fun y ↦ ((s ∩ f ⁻¹' {y}).ncard : ℝ) :=
    heq.mono fun y hy ↦ by simp [hy]
  refine ⟨(integrable_toReal_of_lintegral_ne_top hmeas.aemeasurable hmfinite).congr hreal, ?_⟩
  rw [← integral_congr_ae hreal, integral_toReal hmeas.aemeasurable
    (heq.mono fun y hy ↦ by simp [hy]), ← htotal, ENNReal.toReal_ofReal (integral_nonneg_of_ae hnon)]

/-- Signed change of variables for a smooth map between Euclidean spaces of
the same dimension. The finite inverse image and its signed count are required
only almost everywhere. Critical points contribute zero on the source. -/
theorem signed_area_formula (μ : Measure X) [IsAddHaarMeasure μ] {f : X → X} {s : Set X}
    (hs : IsOpen s) (hf : ContDiffOn ℝ 1 f s)
    (hint : IntegrableOn (fun x ↦ (fderiv ℝ f x).det) s μ) (k : X → ℤ)
    (hcount : ∀ᵐ y ∂μ, ∃ u : Finset X,
      (∀ x, x ∈ u ↔ x ∈ s ∧ f x = y) ∧ (∀ x ∈ u, (fderiv ℝ f x).det ≠ 0) ∧
      (∑ x ∈ u, if 0 < (fderiv ℝ f x).det then (1 : ℤ) else -1) = k y) :
    (∫ x in s, (fderiv ℝ f x).det ∂μ) = ∫ y, (k y : ℝ) ∂μ := by
  classical
  let J := fun x ↦ (fderiv ℝ f x).det
  let P := s ∩ J ⁻¹' Ioi 0
  let N := s ∩ J ⁻¹' Iio 0
  have hcont : ContinuousOn J s :=
    ContinuousLinearMap.continuous_det.comp_continuousOn (hf.continuousOn_fderiv_of_isOpen hs le_rfl)
  have hp : MeasurableSet P := (hcont.isOpen_inter_preimage hs isOpen_Ioi).measurableSet
  have hn : MeasurableSet N := (hcont.isOpen_inter_preimage hs isOpen_Iio).measurableSet
  have hfin (b : Set X) (hb : b ⊆ s) : ∀ᵐ y ∂μ, (b ∩ f ⁻¹' {y}).Finite := by
    filter_upwards [hcount] with y ⟨u,hu,_⟩
    exact u.finite_toSet.subset (fun x hx ↦ (hu x).mpr ⟨hb hx.1,hx.2⟩)
  have habs : IntegrableOn (fun x ↦ |J x|) s μ := hint.abs
  have hpa := regular_area_formula μ hp (fun x hx ↦ (hf x hx.1).contDiffAt (hs.mem_nhds hx.1))
    (fun x hx ↦ ne_of_gt hx.2) (habs.mono_set (show P ⊆ s from inter_subset_left))
    (hfin P inter_subset_left)
  have hna := regular_area_formula μ hn (fun x hx ↦ (hf x hx.1).contDiffAt (hs.mem_nhds hx.1))
    (fun x hx ↦ ne_of_lt hx.2) (habs.mono_set (show N ⊆ s from inter_subset_left))
    (hfin N inter_subset_left)
  have hsplit : s.indicator J = fun x ↦ P.indicator (fun x ↦ |J x|) x - N.indicator (fun x ↦ |J x|) x := by
    funext x
    by_cases hx : x ∈ s
    · rcases lt_trichotomy (J x) 0 with h|h|h <;>
        simp [P, N, hx, h, lt_asymm, Set.indicator, abs_of_pos, abs_of_neg]
    · simp [P, N, hx, Set.indicator]
  change (∫ x in s, J x ∂μ) = _
  rw [← integral_indicator hs.measurableSet, hsplit,
    integral_sub ((habs.mono_set (show P ⊆ s from inter_subset_left)).integrable_indicator hp)
      ((habs.mono_set (show N ⊆ s from inter_subset_left)).integrable_indicator hn),
    integral_indicator hp, integral_indicator hn, hpa.2, hna.2, ← integral_sub hpa.1 hna.1]
  apply integral_congr_ae
  filter_upwards [hcount] with y ⟨u,hu,hr,hk⟩
  have hpU : P ∩ f ⁻¹' {y} = ((u.filter (fun x ↦ 0 < J x)) : Set X) := by
    ext x
    simpa only [P, mem_inter_iff, mem_preimage, mem_Ioi, Finset.mem_coe, Finset.mem_filter,
      hu, mem_singleton_iff] using and_right_comm
  have hnU : N ∩ f ⁻¹' {y} = ((u.filter (fun x ↦ ¬ 0 < J x)) : Set X) := by
    ext x
    simp only [N, mem_inter_iff, mem_preimage, mem_Iio, Finset.mem_coe, Finset.mem_filter,
      mem_singleton_iff]
    constructor
    · rintro ⟨⟨hx,h⟩,hy⟩
      exact ⟨(hu x).mpr ⟨hx,hy⟩, not_lt_of_gt h⟩
    · rintro ⟨hx,h⟩
      exact ⟨⟨((hu x).mp hx).1, lt_of_le_of_ne (not_lt.mp h) (hr x hx)⟩, ((hu x).mp hx).2⟩
  rw [hpU, hnU, Set.ncard_coe_finset, Set.ncard_coe_finset, ← hk]
  rw [Finset.sum_ite]
  simp [J, sub_eq_add_neg]

end

end Submission.Lib.SignedArea
