-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Integration/Measure/LocallyInjective.lean, DifferentialGeometry/Analysis/Integration/Measure/Parametric/Integration.lean, DifferentialGeometry/Analysis/Integration/Measure/Parametric/AreaInequality.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Topology.SeparatedMap
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Submission.DG.Analysis.Integration.Measure.Parametric.AreaFormula
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Integration/Measure/LocallyInjective.lean ======
section


open Set Function
open scoped Topology

theorem MeasurableSet.exists_partition_injOn
    {X Y : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    {U : Set X} [LindelofSpace U] (hU : MeasurableSet U) {f : X → Y}
    (hf : IsLocallyInjective (U.domRestrict f)) :
    ∃ P : ℕ → Set X,
      (∀ n, MeasurableSet (P n)) ∧
      Pairwise (Disjoint on P) ∧
      (⋃ n, P n) = U ∧
      ∀ n, Set.InjOn f (P n) := by
  classical
  by_cases hzero : U = ∅
  · subst U
    exact ⟨fun _ => ∅, by simp, by simp [Pairwise], by simp, by simp⟩
  obtain ⟨x₀, hx₀⟩ := Set.nonempty_iff_ne_empty.mpr hzero
  choose W hWopen hxW hWinj using hf
  have hsubOpen : ∀ x : U, ∃ V : Set X, IsOpen V ∧ Subtype.val ⁻¹' V = W x :=
    fun x => isOpen_induced_iff.mp (hWopen x)
  choose V hVopen hVW using hsubOpen
  have hVinj : ∀ x : U, Set.InjOn f (U ∩ V x) := by
    intro x y hy z hz hyz
    have heq : (⟨y, hy.1⟩ : U) = ⟨z, hz.1⟩ := by
      apply hWinj x
      · rw [← hVW x]
        exact hy.2
      · rw [← hVW x]
        exact hz.2
      · exact hyz
    exact congrArg Subtype.val heq
  obtain ⟨t, htc, hcover⟩ :=
    countable_cover_nhds (fun x : U => (hWopen x).mem_nhds (hxW x))
  let enum : ℕ → U := Set.enumerateCountable htc ⟨x₀, hx₀⟩
  have ht_range : t ⊆ Set.range enum := by
    intro x hx
    exact Set.subset_range_enumerate htc ⟨x₀, hx₀⟩ hx
  have hcoverV : U ⊆ ⋃ n, V (enum n) := by
    intro x hx
    have hmem : (⟨x, hx⟩ : U) ∈ ⋃ z ∈ t, W z := by
      rw [hcover]
      exact Set.mem_univ _
    rcases Set.mem_iUnion.mp hmem with ⟨z, hz⟩
    rcases Set.mem_iUnion.mp hz with ⟨hzt, hxVz⟩
    rcases ht_range hzt with ⟨n, hn⟩
    have hV : x ∈ V z := by
      rw [← hVW z] at hxVz
      exact hxVz
    exact Set.mem_iUnion.mpr ⟨n, hn ▸ hV⟩
  let A : ℕ → Set X := fun n => V (enum n)
  let P : ℕ → Set X := fun n => U ∩ disjointed A n
  refine ⟨P, ?_, ?_, ?_, ?_⟩
  · intro n
    exact hU.inter (MeasurableSet.disjointed
      (fun k => (hVopen (enum k)).measurableSet) n)
  · exact (disjoint_disjointed A).mono fun _ _ hij =>
      hij.mono inter_subset_right inter_subset_right
  · change (⋃ n, U ∩ disjointed A n) = U
    rw [← Set.inter_iUnion, iUnion_disjointed, Set.inter_eq_left]
    exact hcoverV
  · intro n
    apply (hVinj (enum n)).mono
    intro x hx
    exact ⟨hx.1, disjointed_subset A n hx.2⟩
end
-- ====== end DifferentialGeometry/Analysis/Integration/Measure/LocallyInjective.lean ======

-- ====== begin DifferentialGeometry/Analysis/Integration/Measure/Parametric/Integration.lean ======
section


noncomputable section

open Set Filter MeasureTheory
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Module.Finite ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem map_withDensity_paramDensity
    (g : SmoothRiemannianMetric I M) {f : E → M} {U K : Set E}
    (hU : IsOpen U) (hK : MeasurableSet K) (hKU : K ⊆ U)
    (hf : ContMDiffOn 𝓘(ℝ, E) I 1 f U) (hinj : InjOn f K) :
    Measure.map f ((modelHaar (E := E)).restrict K |>.withDensity
      (fun x => ENNReal.ofReal (paramDensity (I := I) g f x))) =
      (riemannianVolumeMeasure (I := I) (M := M) g).restrict (f '' K) := by
  have hfm := (hf.continuousOn.mono hKU).aemeasurable (μ := modelHaar (E := E)) hK
  have hfw := hfm.mono_ac (withDensity_absolutelyContinuous
    ((modelHaar (E := E)).restrict K)
    (fun x => ENNReal.ofReal (paramDensity (I := I) g f x)))
  refine Measure.ext fun A hA => ?_
  have hpre : MeasurableSet (f ⁻¹' A ∩ K) := by
    have hm : Measurable (fun x : K => f x) :=
      (hf.continuousOn.mono hKU).domRestrict.measurable
    convert (MeasurableEmbedding.subtype_coe hK).measurableSet_image'
      (hA.preimage hm) using 1
    ext x
    simp only [mem_image, mem_preimage, mem_inter_iff, Subtype.exists, exists_and_right,
      exists_eq_right]
    constructor
    · rintro ⟨ha, hk⟩
      exact ⟨hk, ha⟩
    · rintro ⟨hk, ha⟩
      exact ⟨ha, hk⟩
  rw [Measure.map_apply_of_aemeasurable hfw hA, Measure.restrict_apply hA,
    withDensity_apply', Measure.restrict_restrict' hK]
  rw [show A ∩ f '' K = f '' (f ⁻¹' A ∩ K) from
    (Set.image_preimage_inter f K A).symm]
  exact (riemannianVolumeMeasure_image_eq (I := I) g hU hpre
    (inter_subset_right.trans hKU) hf (hinj.mono inter_subset_right)).symm

theorem lintegral_image_eq_lintegral_paramDensity_mul
    (g : SmoothRiemannianMetric I M) {f : E → M} {U K : Set E}
    (hU : IsOpen U) (hK : MeasurableSet K) (hKU : K ⊆ U)
    (hf : ContMDiffOn 𝓘(ℝ, E) I 1 f U) (hinj : InjOn f K)
    (φ : M → ℝ≥0∞)
    (hφ : AEMeasurable φ ((riemannianVolumeMeasure (I := I) (M := M) g).restrict (f '' K))) :
    (∫⁻ y in f '' K, φ y ∂riemannianVolumeMeasure (I := I) (M := M) g) =
      ∫⁻ x in K, ENNReal.ofReal (paramDensity (I := I) g f x) * φ (f x)
        ∂(modelHaar (E := E)) := by
  have hfm := (hf.continuousOn.mono hKU).aemeasurable (μ := modelHaar (E := E)) hK
  have hfw := hfm.mono_ac (withDensity_absolutelyContinuous
    ((modelHaar (E := E)).restrict K)
    (fun x => ENNReal.ofReal (paramDensity (I := I) g f x)))
  have hJ := ((continuousOn_paramDensity g hU hf).mono hKU).aemeasurable
    (μ := modelHaar (E := E)) hK |>.ennreal_ofReal
  rw [← map_withDensity_paramDensity g hU hK hKU hf hinj] at hφ ⊢
  rw [lintegral_map' hφ hfw]
  exact lintegral_withDensity_eq_lintegral_mul₀' hJ (hφ.comp_aemeasurable hfw)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem integrableOn_image_iff_paramDensity_smul
    (g : SmoothRiemannianMetric I M) {f : E → M} {U K : Set E}
    (hU : IsOpen U) (hK : MeasurableSet K) (hKU : K ⊆ U)
    (hf : ContMDiffOn 𝓘(ℝ, E) I 1 f U) (hinj : InjOn f K)
    (φ : M → F)
    (hφ : AEStronglyMeasurable φ
      ((riemannianVolumeMeasure (I := I) (M := M) g).restrict (f '' K))) :
    IntegrableOn φ (f '' K) (riemannianVolumeMeasure (I := I) (M := M) g) ↔
      IntegrableOn (fun x => paramDensity (I := I) g f x • φ (f x))
        K (modelHaar (E := E)) := by
  have hfm := (hf.continuousOn.mono hKU).aemeasurable (μ := modelHaar (E := E)) hK
  have hfw := hfm.mono_ac (withDensity_absolutelyContinuous
    ((modelHaar (E := E)).restrict K)
    (fun x => ENNReal.ofReal (paramDensity (I := I) g f x)))
  have hJ := ((continuousOn_paramDensity g hU hf).mono hKU).aemeasurable
    (μ := modelHaar (E := E)) hK |>.ennreal_ofReal
  simp only [IntegrableOn]
  rw [← map_withDensity_paramDensity g hU hK hKU hf hinj] at hφ ⊢
  rw [integrable_map_measure hφ hfw,
    integrable_withDensity_iff_integrable_smul₀' hJ
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [Function.comp_apply, paramDensity,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]

theorem integral_image_eq_integral_paramDensity_smul
    (g : SmoothRiemannianMetric I M) {f : E → M} {U K : Set E}
    (hU : IsOpen U) (hK : MeasurableSet K) (hKU : K ⊆ U)
    (hf : ContMDiffOn 𝓘(ℝ, E) I 1 f U) (hinj : InjOn f K)
    (φ : M → F)
    (hφ : AEStronglyMeasurable φ
      ((riemannianVolumeMeasure (I := I) (M := M) g).restrict (f '' K))) :
    (∫ y in f '' K, φ y ∂riemannianVolumeMeasure (I := I) (M := M) g) =
      ∫ x in K, paramDensity (I := I) g f x • φ (f x)
        ∂(modelHaar (E := E)) := by
  have hfm := (hf.continuousOn.mono hKU).aemeasurable (μ := modelHaar (E := E)) hK
  have hfw := hfm.mono_ac (withDensity_absolutelyContinuous
    ((modelHaar (E := E)).restrict K)
    (fun x => ENNReal.ofReal (paramDensity (I := I) g f x)))
  have hJ := ((continuousOn_paramDensity g hU hf).mono hKU).aemeasurable
    (μ := modelHaar (E := E)) hK |>.ennreal_ofReal
  rw [← map_withDensity_paramDensity g hU hK hKU hf hinj] at hφ ⊢
  rw [integral_map hfw hφ, integral_withDensity_eq_integral_toReal_smul₀ hJ
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    dsimp only
    rw [ENNReal.toReal_ofReal (show 0 ≤ paramDensity (I := I) g f x from
      Real.sqrt_nonneg _)]

end DifferentialGeometry.Integral.Measure
end
end
-- ====== end DifferentialGeometry/Analysis/Integration/Measure/Parametric/Integration.lean ======

-- ====== begin DifferentialGeometry/Analysis/Integration/Measure/Parametric/AreaInequality.lean ======
section


noncomputable section

open Set Function Filter MeasureTheory
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Module.Finite ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [T2Space M] [SigmaCompactSpace M] in
private theorem exists_isOpen_injOn_of_paramDensity_ne_zero
    (g : SmoothRiemannianMetric I M) {f : E → M} {U : Set E} (hU : IsOpen U)
    (hf : ContMDiffOn 𝓘(ℝ, E) I 1 f U) {x : E} (hx : x ∈ U)
    (hJ : paramDensity (I := I) g f x ≠ 0) :
    ∃ W : Set E, IsOpen W ∧ x ∈ W ∧ InjOn f W := by
  let y₀ : M := f x
  let S : Set E := U ∩ f ⁻¹' (chartAt H y₀).source
  have hSopen : IsOpen S :=
    hf.continuousOn.isOpen_inter_preimage hU (chartAt H y₀).open_source
  have hxS : x ∈ S := ⟨hx, mem_chart_source H (f x)⟩
  let φ : E → E := fun z => extChartAt I y₀ (f z)
  have hφ : ContDiffOn ℝ 1 φ S := by
    have hchart : ContMDiffOn I 𝓘(ℝ, E) 1 (extChartAt I y₀) (chartAt H y₀).source :=
      contMDiffOn_extChartAt
    exact contMDiffOn_iff_contDiffOn.mp
      (hchart.comp (hf.mono inter_subset_left) fun z hz => hz.2)
  have hφx : ContDiffAt ℝ 1 φ x := hφ.contDiffAt (hSopen.mem_nhds hxS)
  have hmd : MDifferentiableAt 𝓘(ℝ, E) I f x :=
    ((hf x hx).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt one_ne_zero
  have hdet : (fderiv ℝ φ x).det ≠ 0 := by
    intro h0
    apply hJ
    have hy : f x ∈ (trivializationAt E (TangentSpace I) y₀).baseSet := by
      rw [trivializationAt_baseSet_eq_chartAt_source (I := I)]
      exact mem_chart_source H (f x)
    rw [paramDensity_eq_abs_det_mul_chartDensity_of_mdifferentiableAt (I := I) g f hmd y₀ hy]
    change |(fderiv ℝ φ x).det| * _ = 0
    rw [h0, abs_zero, zero_mul]
  let L : E ≃L[ℝ] E := (fderiv ℝ φ x).toContinuousLinearEquivOfDetNeZero hdet
  have hL : HasFDerivAt φ (L : E →L[ℝ] E) x := by
    rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
    exact (hφx.differentiableAt one_ne_zero).hasFDerivAt
  let e := ContDiffAt.toOpenPartialHomeomorph φ hφx hL one_ne_zero
  refine ⟨e.source ∩ S, e.open_source.inter hSopen,
    ⟨ContDiffAt.mem_toOpenPartialHomeomorph_source hφx hL one_ne_zero, hxS⟩, ?_⟩
  intro a ha b hb hab
  apply e.injOn ha.1 hb.1
  change φ a = φ b
  simp only [φ, hab]

private theorem riemannianVolumeMeasure_image_paramDensity_zero
    (g : SmoothRiemannianMetric I M) {f : E → M} {U : Set E} (hU : IsOpen U)
    (hf : ContMDiffOn 𝓘(ℝ, E) I 1 f U) :
    riemannianVolumeMeasure (I := I) (M := M) g
      (f '' {x | x ∈ U ∧ paramDensity (I := I) g f x = 0}) = 0 := by
  let V : Set E := U ∩ paramDensity (I := I) g f ⁻¹' {0}ᶜ
  have hVopen : IsOpen V :=
    (continuousOn_paramDensity (I := I) g hU hf).isOpen_inter_preimage hU isOpen_compl_singleton
  have _ : LocallyCompactSpace U := hU.locallyCompactSpace
  let L : ℕ → Set E := fun n => Subtype.val '' compactCovering U n
  have hLc : ∀ n, IsCompact (L n) := fun n =>
    (isCompact_compactCovering U n).image continuous_subtype_val
  have hLU : ∀ n, L n ⊆ U := by
    rintro n _ ⟨z, -, rfl⟩
    exact z.2
  have hcover : {x | x ∈ U ∧ paramDensity (I := I) g f x = 0} ⊆ ⋃ n, (L n \ V) := by
    intro x hx
    have hxU : (⟨x, hx.1⟩ : U) ∈ ⋃ n, compactCovering U n := by
      rw [iUnion_compactCovering]
      exact mem_univ _
    obtain ⟨n, hn⟩ := mem_iUnion.mp hxU
    exact mem_iUnion.mpr ⟨n, ⟨_, hn, rfl⟩, fun hxV => hxV.2 hx.2⟩
  refine measure_mono_null ((image_mono hcover).trans image_iUnion.subset)
    (measure_iUnion_null fun n => ?_)
  have hCn : IsCompact (L n \ V) := (hLc n).diff hVopen
  refine le_antisymm ?_ zero_le
  refine (riemannianVolumeMeasure_image_le_of_isCompact (I := I) g hU hCn
    (sdiff_subset.trans (hLU n)) hf).trans (le_of_eq ?_)
  refine (setLIntegral_congr_fun hCn.measurableSet (g := fun _ => 0) fun x hx => ?_).trans
    lintegral_zero
  have h0 : paramDensity (I := I) g f x = 0 := by
    by_contra hne
    exact hx.2 ⟨hLU n hx.1, hne⟩
  simp only [h0, ENNReal.ofReal_zero]

private theorem lintegral_image_le_of_injOn
    (g : SmoothRiemannianMetric I M) {f : E → M} {U P : Set E}
    (hU : IsOpen U) (hP : MeasurableSet P) (hPU : P ⊆ U)
    (hf : ContMDiffOn 𝓘(ℝ, E) I 1 f U) (hinj : InjOn f P) (φ : M → ℝ≥0∞) :
    ∫⁻ y in f '' P, φ y ∂riemannianVolumeMeasure (I := I) (M := M) g ≤
      ∫⁻ x in P, ENNReal.ofReal (paramDensity (I := I) g f x) * φ (f x)
        ∂(modelHaar (E := E)) := by
  have hJ : AEMeasurable (fun x => ENNReal.ofReal (paramDensity (I := I) g f x))
      ((modelHaar (E := E)).restrict P) :=
    (((continuousOn_paramDensity (I := I) g hU hf).mono hPU).aemeasurable hP).ennreal_ofReal
  rw [← map_withDensity_paramDensity (I := I) g hU hP hPU hf hinj,
    withDensity_congr_ae hJ.ae_eq_mk]
  have hfm := (hf.continuousOn.mono hPU).aemeasurable (μ := modelHaar (E := E)) hP
  refine (lintegral_map_le _
    (hfm.mono_ac (withDensity_absolutelyContinuous _ _))).trans ?_
  refine (lintegral_withDensity_le_lintegral_mul _ hJ.measurable_mk _).trans (le_of_eq ?_)
  refine lintegral_congr_ae ?_
  filter_upwards [hJ.ae_eq_mk] with x hx
  rw [Pi.mul_apply, ← hx]

theorem lintegral_image_le_lintegral_paramDensity_mul
    (g : SmoothRiemannianMetric I M) {f : E → M} {U K : Set E}
    (hU : IsOpen U) (hK : MeasurableSet K) (hKU : K ⊆ U)
    (hf : ContMDiffOn 𝓘(ℝ, E) I 1 f U) (φ : M → ℝ≥0∞) :
    ∫⁻ y in f '' K, φ y ∂riemannianVolumeMeasure (I := I) (M := M) g ≤
      ∫⁻ x in K, ENNReal.ofReal (paramDensity (I := I) g f x) * φ (f x)
        ∂(modelHaar (E := E)) := by
  let V : Set E := U ∩ paramDensity (I := I) g f ⁻¹' {0}ᶜ
  have hVopen : IsOpen V :=
    (continuousOn_paramDensity (I := I) g hU hf).isOpen_inter_preimage hU isOpen_compl_singleton
  have hR : MeasurableSet (K ∩ V) := hK.inter hVopen.measurableSet
  have hloc : IsLocallyInjective ((K ∩ V).domRestrict f) := by
    intro x
    obtain ⟨W, hW, hxW, hinj⟩ :=
      exists_isOpen_injOn_of_paramDensity_ne_zero (I := I) g hU hf x.2.2.1 x.2.2.2
    exact ⟨Subtype.val ⁻¹' W, hW.preimage continuous_subtype_val, hxW,
      fun a ha b hb hab => Subtype.ext (hinj ha hb hab)⟩
  obtain ⟨P, hPmeas, hPdisj, hPcover, hPinj⟩ := hR.exists_partition_injOn hloc
  have hPK : ∀ n, P n ⊆ K := fun n =>
    (subset_iUnion P n).trans (hPcover.symm ▸ inter_subset_left)
  have hnull : riemannianVolumeMeasure (I := I) (M := M) g (f '' (K \ V)) = 0 := by
    have hsub : K \ V ⊆ {x | x ∈ U ∧ paramDensity (I := I) g f x = 0} := by
      intro x hx
      refine ⟨hKU hx.1, ?_⟩
      by_contra hne
      exact hx.2 ⟨hKU hx.1, hne⟩
    exact measure_mono_null (image_mono hsub)
      (riemannianVolumeMeasure_image_paramDensity_zero (I := I) g hU hf)
  calc
    ∫⁻ y in f '' K, φ y ∂riemannianVolumeMeasure (I := I) (M := M) g =
        ∫⁻ y in f '' (K \ V) ∪ ⋃ n, f '' P n, φ y
          ∂riemannianVolumeMeasure (I := I) (M := M) g := by
      rw [← image_iUnion, hPcover, ← image_union, sdiff_union_inter]
    _ ≤ ∫⁻ y in f '' (K \ V), φ y ∂riemannianVolumeMeasure (I := I) (M := M) g +
        ∫⁻ y in ⋃ n, f '' P n, φ y ∂riemannianVolumeMeasure (I := I) (M := M) g :=
      lintegral_union_le _ _ _
    _ = ∫⁻ y in ⋃ n, f '' P n, φ y ∂riemannianVolumeMeasure (I := I) (M := M) g := by
      rw [setLIntegral_measure_zero _ _ hnull, zero_add]
    _ ≤ ∑' n, ∫⁻ y in f '' P n, φ y ∂riemannianVolumeMeasure (I := I) (M := M) g :=
      lintegral_iUnion_le _ _
    _ ≤ ∑' n, ∫⁻ x in P n, ENNReal.ofReal (paramDensity (I := I) g f x) * φ (f x)
        ∂(modelHaar (E := E)) :=
      ENNReal.tsum_le_tsum fun n =>
        lintegral_image_le_of_injOn (I := I) g hU (hPmeas n) ((hPK n).trans hKU) hf
          (hPinj n) φ
    _ = ∫⁻ x in ⋃ n, P n, ENNReal.ofReal (paramDensity (I := I) g f x) * φ (f x)
        ∂(modelHaar (E := E)) :=
      (lintegral_iUnion hPmeas hPdisj _).symm
    _ ≤ ∫⁻ x in K, ENNReal.ofReal (paramDensity (I := I) g f x) * φ (f x)
        ∂(modelHaar (E := E)) :=
      lintegral_mono_set (iUnion_subset hPK)

theorem lintegral_image_le_lintegral_paramDensity_mul_of_le
    (g : SmoothRiemannianMetric I M) {f : E → M} {U K : Set E}
    (hU : IsOpen U) (hK : MeasurableSet K) (hKU : K ⊆ U)
    (hf : ContMDiffOn 𝓘(ℝ, E) I 1 f U) (h : E → ℝ≥0∞) (φ : M → ℝ≥0∞)
    (hφ : ∀ x ∈ K, φ (f x) ≤ h x) :
    ∫⁻ y in f '' K, φ y ∂riemannianVolumeMeasure (I := I) (M := M) g ≤
      ∫⁻ x in K, ENNReal.ofReal (paramDensity (I := I) g f x) * h x
        ∂(modelHaar (E := E)) :=
  (lintegral_image_le_lintegral_paramDensity_mul (I := I) g hU hK hKU hf φ).trans
    (setLIntegral_mono' hK fun x hx => by gcongr; exact hφ x hx)

end DifferentialGeometry.Integral.Measure
end
end
-- ====== end DifferentialGeometry/Analysis/Integration/Measure/Parametric/AreaInequality.lean ======
