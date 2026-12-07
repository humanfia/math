import Mathlib
import Submission.Obl.SphereFlow__StationaryLimit__energy_dissipation.Chart

/-!
# The Riemannian measure for `energy_dissipation`

* `exists_chart_partition`: a finite smooth partition of unity subordinate to chart sources.
* `exists_riemannian_measure`: a finite measure on `M`, positive on nonempty open sets, which in
  every chart `extChartAt I x₀` is `dens b (Gc I x₀) • μE` (for functions supported in the chart
  source). Construction: `μ = ∑ᵢ map φᵢ.symm ((μE.restrict Tᵢ).withDensity (ρᵢ ∘ φᵢ.symm · densᵢ))`;
  consistency from the change of variables formula and
  `dens b (Gc I x_k) z = |det Dτ z| * dens b (Gc I x_i) (τ z)`, `τ = φᵢ ∘ φₖ.symm`.
-/

open Set Filter Topology Bundle MeasureTheory
open scoped Manifold ContDiff

namespace Submission.Obl.SphereFlow__StationaryLimit__energy_dissipation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [I.Boundaryless]
  [T2Space M] [CompactSpace M]

/-- A finite smooth partition of unity subordinate to chart sources. -/
theorem exists_chart_partition :
    ∃ (n : ℕ) (x : Fin n → M) (ρ : Fin n → M → ℝ),
      (∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (ρ i)) ∧
      (∀ i, tsupport (ρ i) ⊆ (extChartAt I (x i)).source) ∧
      (∀ y, ∑ i, ρ i y = 1) ∧ (∀ i y, 0 ≤ ρ i y) := by
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x : M => (chartAt H x).source)
    (fun x => (chartAt H x).open_source) (fun x _ => mem_iUnion.2 ⟨x, mem_chart_source H x⟩)
  let x : Fin t.card → M := fun i => (t.equivFin.symm i : M)
  have hcov : (univ : Set M) ⊆ ⋃ i, (chartAt H (x i)).source := by
    intro y hy
    obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.1 (ht hy)
    refine mem_iUnion.2 ⟨t.equivFin ⟨z, hz⟩, ?_⟩
    simpa [x] using hyz
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate I isClosed_univ
    (fun i => (chartAt H (x i)).source) (fun i => (chartAt H (x i)).open_source) hcov
  refine ⟨t.card, x, fun i => f i, fun i => (f i).contMDiff, fun i => ?_, fun y => ?_,
    fun i y => f.nonneg i y⟩
  · rw [extChartAt_source]; exact hf i
  · rw [← finsum_eq_sum_of_fintype]; exact f.sum_eq_one (mem_univ y)

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
/-- The Gram determinant of a pulled-back form. -/
lemma gdet_comp (b : Module.Basis (Fin 2) ℝ E) (B B' : E →L[ℝ] E →L[ℝ] ℝ) (T : E →L[ℝ] E)
    (h : ∀ p q, B' p q = B (T p) (T q)) :
    gdet b B' = T.det ^ 2 * gdet b B := by
  have hT : ∀ j, T (b j) = ∑ i, LinearMap.toMatrix b b (T : E →ₗ[ℝ] E) i j • b i := by
    intro j
    simp only [LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe]
    exact (b.sum_repr (T (b j))).symm
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b, Matrix.det_fin_two]
  simp only [gdet, gr, h, hT, Fin.sum_univ_two, map_add, map_smul,
    add_apply, smul_apply, smul_eq_mul]
  ring

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
lemma dens_continuousOn (b : Module.Basis (Fin 2) ℝ E) {G : E → E →L[ℝ] E →L[ℝ] ℝ} {s : Set E}
    (hG : ContinuousOn G s) : ContinuousOn (dens b G) s := by
  have h : ∀ i j, ContinuousOn (fun z => G z (b i) (b j)) s := fun i j =>
    (hG.clm_apply continuousOn_const).clm_apply continuousOn_const
  exact Real.continuous_sqrt.comp_continuousOn (((h 0 0).mul (h 1 1)).sub ((h 0 1).mul (h 1 0)))

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
lemma dens_nonneg (b : Module.Basis (Fin 2) ℝ E) (G : E → E →L[ℝ] E →L[ℝ] ℝ) (z : E) :
    0 ≤ dens b G z := Real.sqrt_nonneg _

omit [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M] [CompactSpace M] in
/-- The derivative of a chart transition, through the tangent bundle trivializations. -/
lemma trans_clm_cfield {x₀ x₁ : M} {z : E} (hz : z ∈ (extChartAt I x₀).target)
    (hz1 : (extChartAt I x₀).symm z ∈ (extChartAt I x₁).source) (p : E) :
    (trivializationAt E (TangentSpace I : M → Type _) x₁).continuousLinearMapAt ℝ
      ((extChartAt I x₀).symm z) (cfield I x₀ p ((extChartAt I x₀).symm z)) =
      fderiv ℝ (extChartAt I x₁ ∘ (extChartAt I x₀).symm) z p := by
  set y := (extChartAt I x₀).symm z with hy
  have hy0 : y ∈ (chartAt H x₀).source := by
    rw [← extChartAt_source I]; exact (extChartAt I x₀).map_target hz
  have hy1 : y ∈ (chartAt H x₁).source := by rw [← extChartAt_source I]; exact hz1
  have hzy : extChartAt I x₀ y = z := (extChartAt I x₀).right_inv hz
  unfold cfield
  rw [TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hy1,
    TangentBundle.symmL_trivializationAt_eq_core hy0]
  refine ((tangentBundleCore I M).coordChange_comp (achart H x₀) (achart H y) (achart H x₁) y
    ⟨⟨hy0, mem_chart_source H y⟩, hy1⟩ p).trans ?_
  rw [tangentBundleCore_coordChange_achart, hzy, I.range_eq_univ, fderivWithin_univ]

variable [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

omit [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M] [CompactSpace M]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)] in
/-- The metric coefficients transform under a chart change by the derivative of the transition. -/
lemma Gc_trans {x₀ x₁ : M} {z : E} (hz : z ∈ (extChartAt I x₀).target)
    (hz1 : (extChartAt I x₀).symm z ∈ (extChartAt I x₁).source) (p q : E) :
    Gc I x₀ z p q = Gc I x₁ (extChartAt I x₁ ((extChartAt I x₀).symm z))
      (fderiv ℝ (extChartAt I x₁ ∘ (extChartAt I x₀).symm) z p)
      (fderiv ℝ (extChartAt I x₁ ∘ (extChartAt I x₀).symm) z q) := by
  rw [Gc_apply, Gc_chart_apply hz1, ← trans_clm_cfield hz hz1 p,
    ← trans_clm_cfield hz hz1 q, cfield_clm hz1, cfield_clm hz1]

omit [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M] [CompactSpace M]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)] in
/-- The Riemannian density transforms by the absolute Jacobian of the chart transition. -/
lemma dens_trans (b : Module.Basis (Fin 2) ℝ E) {x₀ x₁ : M} {z : E}
    (hz : z ∈ (extChartAt I x₀).target)
    (hz1 : (extChartAt I x₀).symm z ∈ (extChartAt I x₁).source) :
    dens b (Gc I x₀) z = |(fderiv ℝ (extChartAt I x₁ ∘ (extChartAt I x₀).symm) z).det| *
      dens b (Gc I x₁) (extChartAt I x₁ ((extChartAt I x₀).symm z)) := by
  unfold dens
  rw [gdet_comp b _ _ _ (Gc_trans hz hz1), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

omit [FiniteDimensional ℝ E] [CompleteSpace E] [I.Boundaryless] [T2Space M] [CompactSpace M]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)] in
lemma dens_Gc_pos (b : Module.Basis (Fin 2) ℝ E) {x₀ : M} {z : E}
    (hz : z ∈ (extChartAt I x₀).target) : 0 < dens b (Gc I x₀) z :=
  Real.sqrt_pos.2 (gdet_pos b _ (Gc_posSymm hz))

omit [CompleteSpace E] [I.Boundaryless] [T2Space M] [CompactSpace M] in
lemma dens_Gc_continuousOn (b : Module.Basis (Fin 2) ℝ E) (x₀ : M) :
    ContinuousOn (dens b (Gc I x₀)) (extChartAt I x₀).target :=
  dens_continuousOn b (Gc_contDiffOn x₀).continuousOn

section Meas

variable [MeasurableSpace E] [BorelSpace E] (μE : Measure E) [μE.IsAddHaarMeasure]

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)] in
/-- A function supported in a compact subset of a chart source, read in the chart and multiplied
by a function continuous on the chart target, is integrable on the target. -/
lemma integrableOn_chart {x₀ : M} {F : M → ℝ} (hF : Continuous F)
    (hFs : tsupport F ⊆ (extChartAt I x₀).source) {g : E → ℝ}
    (hg : ContinuousOn g (extChartAt I x₀).target) :
    IntegrableOn (fun z => F ((extChartAt I x₀).symm z) * g z) (extChartAt I x₀).target μE := by
  set φ := extChartAt I x₀ with hφ
  have hK : IsCompact (φ '' tsupport F) :=
    (isClosed_tsupport F).isCompact.image_of_continuousOn ((continuousOn_extChartAt x₀).mono hFs)
  have hKT : φ '' tsupport F ⊆ φ.target := by
    rintro _ ⟨y, hy, rfl⟩; exact φ.map_source (hFs hy)
  have hc : ContinuousOn (fun z => F (φ.symm z) * g z) φ.target :=
    (hF.comp_continuousOn (continuousOn_extChartAt_symm x₀)).mul hg
  refine ((hc.mono hKT).integrableOn_compact hK).of_forall_sdiff_eq_zero
    (isOpen_extChartAt_target x₀).measurableSet ?_
  rintro z ⟨hzT, hzK⟩
  have : φ.symm z ∉ tsupport F := fun h => hzK ⟨φ.symm z, h, φ.right_inv hzT⟩
  simp [image_eq_zero_of_notMem_tsupport this]

omit [CompleteSpace E] [T2Space M] [CompactSpace M]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)] in
/-- Change of charts: for `F` supported in the intersection of two chart sources, the integrals of
`F` against the Riemannian densities of the two charts agree. -/
lemma setIntegral_chart_eq (b : Module.Basis (Fin 2) ℝ E) {x₀ x₁ : M} {F : M → ℝ}
    (hF : ∀ y, F y ≠ 0 → y ∈ (extChartAt I x₀).source ∧ y ∈ (extChartAt I x₁).source) :
    ∫ z in (extChartAt I x₀).target, F ((extChartAt I x₀).symm z) * dens b (Gc I x₀) z ∂μE =
      ∫ z in (extChartAt I x₁).target, F ((extChartAt I x₁).symm z) * dens b (Gc I x₁) z ∂μE := by
  set φ₀ := extChartAt I x₀ with hφ₀
  set φ₁ := extChartAt I x₁ with hφ₁
  set ψ := φ₀.symm.trans φ₁ with hψ
  have hψs : ψ.source = φ₀.target ∩ φ₀.symm ⁻¹' φ₁.source := by
    rw [hψ, PartialEquiv.trans_source, PartialEquiv.symm_source]
  have hψt : ψ.target = φ₁.target ∩ φ₁.symm ⁻¹' φ₀.source := by
    rw [hψ, PartialEquiv.trans_target, PartialEquiv.symm_target]
  have hSo : IsOpen ψ.source := by
    rw [hψs]
    exact (continuousOn_extChartAt_symm x₀).isOpen_inter_preimage (isOpen_extChartAt_target x₀)
      (isOpen_extChartAt_source x₁)
  have h1 : ∫ z in φ₀.target, F (φ₀.symm z) * dens b (Gc I x₀) z ∂μE =
      ∫ z in ψ.source, F (φ₀.symm z) * dens b (Gc I x₀) z ∂μE := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      (isOpen_extChartAt_target x₀).measurableSet (by rw [hψs]; exact inter_subset_left) ?_
    rintro z ⟨hzT, hzS⟩
    have : F (φ₀.symm z) = 0 := by
      by_contra hne
      exact hzS (by rw [hψs]; exact ⟨hzT, (hF _ hne).2⟩)
    rw [this, zero_mul]
  have h2 : ∫ z in φ₁.target, F (φ₁.symm z) * dens b (Gc I x₁) z ∂μE =
      ∫ z in ψ.target, F (φ₁.symm z) * dens b (Gc I x₁) z ∂μE := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      (isOpen_extChartAt_target x₁).measurableSet (by rw [hψt]; exact inter_subset_left) ?_
    rintro z ⟨hzT, hzS⟩
    have : F (φ₁.symm z) = 0 := by
      by_contra hne
      exact hzS (by rw [hψt]; exact ⟨hzT, (hF _ hne).1⟩)
    rw [this, zero_mul]
  have hd : ∀ z ∈ ψ.source, HasFDerivWithinAt ψ (fderiv ℝ (φ₁ ∘ φ₀.symm) z) ψ.source z := by
    intro z hz
    have hcd : ContDiffAt ℝ ∞ (φ₁ ∘ φ₀.symm) z :=
      (contDiffOn_ext_coord_change (n := ∞) x₁ x₀).contDiffAt (hSo.mem_nhds hz)
    exact (hcd.differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
  rw [h1, h2, ← ψ.image_source_eq_target,
    integral_image_eq_integral_abs_det_fderiv_smul μE hSo.measurableSet hd ψ.injOn]
  refine setIntegral_congr_fun hSo.measurableSet (fun z hz => ?_)
  rw [hψs] at hz
  have e1 : ψ z = φ₁ (φ₀.symm z) := rfl
  rw [e1, φ₁.left_inv hz.2, dens_trans b hz.1 hz.2, smul_eq_mul]
  ring

variable [MeasurableSpace M] [BorelSpace M]

variable (I) in
/-- The measure on `M` given on the target of the chart at `x₀` by the density
`(ρ ∘ φ.symm) · dens`, pushed forward by `φ.symm`. -/
noncomputable def chartMeasure (b : Module.Basis (Fin 2) ℝ E) (x₀ : M) (ρ : M → ℝ) :
    Measure M :=
  Measure.map (extChartAt I x₀).symm ((μE.restrict (extChartAt I x₀).target).withDensity
    fun z => ENNReal.ofReal (ρ ((extChartAt I x₀).symm z) * dens b (Gc I x₀) z))

omit [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M] [CompactSpace M]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)] [μE.IsAddHaarMeasure] in
lemma aemeasurable_chart_symm (b : Module.Basis (Fin 2) ℝ E) (x₀ : M) (ρ : M → ℝ) :
    AEMeasurable (extChartAt I x₀).symm ((μE.restrict (extChartAt I x₀).target).withDensity
      fun z => ENNReal.ofReal (ρ ((extChartAt I x₀).symm z) * dens b (Gc I x₀) z)) :=
  ((continuousOn_extChartAt_symm x₀).aemeasurable
    (isOpen_extChartAt_target x₀).measurableSet).mono_ac (withDensity_absolutelyContinuous _ _)

omit [CompleteSpace E] [T2Space M] [BorelSpace M] in
lemma chartMeasure_isFinite (b : Module.Basis (Fin 2) ℝ E) {x₀ : M} {ρ : M → ℝ}
    (hρ : Continuous ρ) (hρs : tsupport ρ ⊆ (extChartAt I x₀).source) :
    IsFiniteMeasure (chartMeasure I μE b x₀ ρ) := by
  have := isFiniteMeasure_withDensity_ofReal
    (integrableOn_chart μE hρ hρs (dens_Gc_continuousOn b x₀)).hasFiniteIntegral
  unfold chartMeasure
  infer_instance

omit [CompleteSpace E] [T2Space M] [CompactSpace M] [μE.IsAddHaarMeasure] in
lemma integral_chartMeasure (b : Module.Basis (Fin 2) ℝ E) {x₀ : M} {ρ : M → ℝ}
    (hρ : Continuous ρ) (hρ0 : ∀ y, 0 ≤ ρ y) {f : M → ℝ} (hf : Continuous f) :
    ∫ y, f y ∂(chartMeasure I μE b x₀ ρ) = ∫ z in (extChartAt I x₀).target,
      (ρ ((extChartAt I x₀).symm z) * f ((extChartAt I x₀).symm z)) * dens b (Gc I x₀) z ∂μE := by
  have hd : AEMeasurable
      (fun z => ENNReal.ofReal (ρ ((extChartAt I x₀).symm z) * dens b (Gc I x₀) z))
      (μE.restrict (extChartAt I x₀).target) :=
    (ENNReal.continuous_ofReal.comp_continuousOn ((hρ.comp_continuousOn
      (continuousOn_extChartAt_symm x₀)).mul (dens_Gc_continuousOn b x₀))).aemeasurable
      (isOpen_extChartAt_target x₀).measurableSet
  unfold chartMeasure
  rw [integral_map (aemeasurable_chart_symm μE b x₀ ρ) hf.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul₀ hd (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (mul_nonneg (hρ0 _) (dens_nonneg _ _ _))]
  ring

omit [CompleteSpace E] [T2Space M] [CompactSpace M] in
lemma chartMeasure_pos (b : Module.Basis (Fin 2) ℝ E) {x₀ : M} {ρ : M → ℝ} (hρ : Continuous ρ)
    {U : Set M} (hU : IsOpen U) {y : M} (hyU : y ∈ U) (hy : y ∈ (extChartAt I x₀).source)
    (hρy : 0 < ρ y) : 0 < chartMeasure I μE b x₀ ρ U := by
  set φ := extChartAt I x₀ with hφ
  set W := φ.target ∩ φ.symm ⁻¹' (U ∩ {y | 0 < ρ y}) with hW
  have hWo : IsOpen W := (continuousOn_extChartAt_symm x₀).isOpen_inter_preimage
    (isOpen_extChartAt_target x₀) (hU.inter (isOpen_lt continuous_const hρ))
  have hzW : φ y ∈ W := ⟨φ.map_source hy, by rw [mem_preimage, φ.left_inv hy]; exact ⟨hyU, hρy⟩⟩
  have hc : ContinuousOn (fun z => ENNReal.ofReal (ρ (φ.symm z) * dens b (Gc I x₀) z)) W :=
    (ENNReal.continuous_ofReal.comp_continuousOn ((hρ.comp_continuousOn
      (continuousOn_extChartAt_symm x₀)).mul (dens_Gc_continuousOn b x₀))).mono inter_subset_left
  have hpos : ∀ z ∈ W, 0 < ENNReal.ofReal (ρ (φ.symm z) * dens b (Gc I x₀) z) := fun z hz =>
    ENNReal.ofReal_pos.2 (mul_pos hz.2.2 (dens_Gc_pos b hz.1))
  unfold chartMeasure
  rw [Measure.map_apply_of_aemeasurable (aemeasurable_chart_symm μE b x₀ ρ) hU.measurableSet]
  refine lt_of_lt_of_le ?_ (measure_mono (show W ⊆ φ.symm ⁻¹' U from fun z hz => hz.2.1))
  rw [withDensity_apply _ hWo.measurableSet, Measure.restrict_restrict hWo.measurableSet,
    inter_eq_left.2 inter_subset_left]
  refine pos_iff_ne_zero.2 fun h0 => ?_
  rw [setLIntegral_eq_zero_iff' hWo.measurableSet (hc.aemeasurable hWo.measurableSet)] at h0
  have hW0 : μE W = 0 := measure_eq_zero_iff_ae_notMem.2
    (h0.mono fun z hz hzW => (hpos z hzW).ne' (hz hzW))
  exact (hWo.measure_pos μE ⟨_, hzW⟩).ne' hW0

end Meas

/-- The Riemannian measure: finite, positive on nonempty open sets, and given in every chart by
the density `dens b (Gc I x₀)` against the Haar measure `μE`. -/
theorem exists_riemannian_measure [MeasurableSpace M] [BorelSpace M]
    [MeasurableSpace E] [BorelSpace E] (μE : Measure E) [μE.IsAddHaarMeasure]
    (b : Module.Basis (Fin 2) ℝ E) :
    ∃ μ : Measure M, IsFiniteMeasure μ ∧ (∀ U : Set M, IsOpen U → U.Nonempty → 0 < μ U) ∧
      ∀ (x₀ : M) (f : M → ℝ), Continuous f → tsupport f ⊆ (extChartAt I x₀).source →
        ∫ y, f y ∂μ = ∫ z in (extChartAt I x₀).target,
          f ((extChartAt I x₀).symm z) * dens b (Gc I x₀) z ∂μE := by
  obtain ⟨n, x, ρ, hρs, hρsupp, hρsum, hρ0⟩ := exists_chart_partition (I := I) (M := M)
  have hρc : ∀ i, Continuous (ρ i) := fun i => (hρs i).continuous
  have hfin : ∀ i, IsFiniteMeasure (chartMeasure I μE b (x i) (ρ i)) := fun i =>
    chartMeasure_isFinite μE b (hρc i) (hρsupp i)
  refine ⟨∑ i, chartMeasure I μE b (x i) (ρ i), inferInstance, ?_, ?_⟩
  · rintro U hU ⟨y, hy⟩
    obtain ⟨i, hi⟩ : ∃ i, 0 < ρ i y := by
      by_contra! h
      have : ∑ i, ρ i y ≤ 0 := Finset.sum_nonpos (fun i _ => h i)
      linarith [hρsum y]
    have hyi : y ∈ (extChartAt I (x i)).source := hρsupp i (subset_tsupport _ hi.ne')
    calc 0 < chartMeasure I μE b (x i) (ρ i) U := chartMeasure_pos μE b (hρc i) hU hy hyi hi
      _ ≤ (∑ j, chartMeasure I μE b (x j) (ρ j)) U := by
        rw [Measure.finsetSum_apply]
        exact Finset.single_le_sum (f := fun j => chartMeasure I μE b (x j) (ρ j) U)
          (fun j _ => zero_le) (Finset.mem_univ i)
  · intro x₀ f hf hfs
    have hint : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        Integrable f (chartMeasure I μE b (x i) (ρ i)) := by
      intro i _
      obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
      exact Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ fun y => hC y (mem_univ y))
    rw [integral_finsetSum_measure hint]
    have hch : ∀ i, ∫ y, f y ∂(chartMeasure I μE b (x i) (ρ i)) =
        ∫ z in (extChartAt I x₀).target, (ρ i ((extChartAt I x₀).symm z) *
          f ((extChartAt I x₀).symm z)) * dens b (Gc I x₀) z ∂μE := by
      intro i
      rw [integral_chartMeasure μE b (hρc i) (hρ0 i) hf]
      exact setIntegral_chart_eq μE b (F := fun y => ρ i y * f y) (fun y hy =>
        ⟨hρsupp i (subset_tsupport _ (left_ne_zero_of_mul hy)),
          hfs (subset_tsupport _ (right_ne_zero_of_mul hy))⟩)
    rw [Finset.sum_congr rfl (fun i _ => hch i), ← integral_finsetSum]
    · refine integral_congr_ae (ae_of_all _ fun z => ?_)
      dsimp only
      rw [← Finset.sum_mul, ← Finset.sum_mul, hρsum, one_mul]
    · intro i _
      exact integrableOn_chart μE ((hρc i).mul hf) (tsupport_mul_subset_right.trans hfs)
        (dens_Gc_continuousOn b x₀)

end Submission.Obl.SphereFlow__StationaryLimit__energy_dissipation
