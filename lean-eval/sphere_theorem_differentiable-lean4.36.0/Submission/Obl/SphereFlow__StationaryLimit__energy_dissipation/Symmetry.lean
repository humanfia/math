import Mathlib
import Submission.Obl.SphereFlow__StationaryLimit__energy_dissipation.Planar
import Submission.Obl.SphereFlow__StationaryLimit__energy_dissipation.Chart
import Submission.Obl.SphereFlow__StationaryLimit__energy_dissipation.Grad

/-!
# Symmetry of the Laplacian for the Riemannian measure

If `μ` is given in every chart by the density `dens b (Gc I x₀)` (against a Haar measure `μE`),
`ρ` is a smooth partition of unity subordinate to the charts at `x i`, and the smooth functions
`a, c` have Laplacians `Ra, Rc` (read in the charts at `x i` through `lapC`), then
`∫ a Rc dμ = ∫ c Ra dμ`. Both sides equal `-∫ g(∇a, ∇c) dμ`: split with `ρ`, read each piece in
its chart, use the divergence form `dens_mul_lapC` and integrate by parts (`integral_mul_divC`).
-/

open Set Filter Topology Bundle MeasureTheory
open scoped Manifold ContDiff

namespace Submission.Obl.SphereFlow__StationaryLimit__energy_dissipation

open Submission.Obl.SphereFlow__SurfaceParabolic__unique_on_overlap (contDiffOn_comp_extChartAt_symm)

/-! ### Extension by zero of a function read in a chart -/

section ChartExt

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The chart image of the support of a function supported in the chart source is compact. -/
lemma isCompact_chart_image_tsupport [CompactSpace M] {x₀ : M} {h : M → ℝ}
    (hhs : tsupport h ⊆ (extChartAt I x₀).source) :
    IsCompact (extChartAt I x₀ '' tsupport h) :=
  (isClosed_tsupport h).isCompact.image_of_continuousOn ((continuousOn_extChartAt x₀).mono hhs)

lemma chart_image_tsupport_subset {x₀ : M} {h : M → ℝ}
    (hhs : tsupport h ⊆ (extChartAt I x₀).source) :
    extChartAt I x₀ '' tsupport h ⊆ (extChartAt I x₀).target := by
  rintro _ ⟨y, hy, rfl⟩
  exact (extChartAt I x₀).map_source (hhs hy)

/-- The function `h` read in the chart and extended by zero is supported in the chart image of
the support of `h`. -/
lemma tsupport_chartExt_subset [CompactSpace M] {x₀ : M} {h : M → ℝ}
    (hhs : tsupport h ⊆ (extChartAt I x₀).source) :
    tsupport ((extChartAt I x₀).target.indicator (h ∘ (extChartAt I x₀).symm)) ⊆
      extChartAt I x₀ '' tsupport h := by
  refine closure_minimal (fun z hz => ?_) (isCompact_chart_image_tsupport hhs).isClosed
  rw [Function.mem_support] at hz
  have hzT : z ∈ (extChartAt I x₀).target := by
    by_contra hT
    exact hz (indicator_of_notMem hT _)
  rw [indicator_of_mem hzT] at hz
  exact ⟨(extChartAt I x₀).symm z, subset_tsupport _ hz, (extChartAt I x₀).right_inv hzT⟩

lemma notMem_tsupport_chartExt [CompactSpace M] {x₀ : M} {h : M → ℝ}
    (hhs : tsupport h ⊆ (extChartAt I x₀).source) {z : E} (hz : z ∉ (extChartAt I x₀).target) :
    z ∉ tsupport ((extChartAt I x₀).target.indicator (h ∘ (extChartAt I x₀).symm)) :=
  fun h' => hz (chart_image_tsupport_subset hhs (tsupport_chartExt_subset hhs h'))

/-- The function `h` read in the chart and extended by zero is smooth. -/
lemma contDiff_chartExt [IsManifold I ∞ M] [I.Boundaryless] [CompactSpace M] {x₀ : M}
    {h : M → ℝ} (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h)
    (hhs : tsupport h ⊆ (extChartAt I x₀).source) :
    ContDiff ℝ ∞ ((extChartAt I x₀).target.indicator (h ∘ (extChartAt I x₀).symm)) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ (extChartAt I x₀).target
  · have hev : (extChartAt I x₀).target.indicator (h ∘ (extChartAt I x₀).symm) =ᶠ[𝓝 z]
        h ∘ (extChartAt I x₀).symm := by
      filter_upwards [(isOpen_extChartAt_target x₀).mem_nhds hz] with z' hz'
      exact indicator_of_mem hz' _
    exact ((contDiffOn_comp_extChartAt_symm x₀ hh).contDiffAt
      ((isOpen_extChartAt_target x₀).mem_nhds hz)).congr_of_eventuallyEq hev
  · exact contDiffAt_const.congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp (notMem_tsupport_chartExt hhs hz))

lemma fderiv_chartExt_of_mem [I.Boundaryless] {x₀ : M} {h : M → ℝ} {z : E}
    (hz : z ∈ (extChartAt I x₀).target) :
    fderiv ℝ ((extChartAt I x₀).target.indicator (h ∘ (extChartAt I x₀).symm)) z =
      fderiv ℝ (h ∘ (extChartAt I x₀).symm) z := by
  apply Filter.EventuallyEq.fderiv_eq
  filter_upwards [(isOpen_extChartAt_target x₀).mem_nhds hz] with z' hz'
  exact indicator_of_mem hz' _

lemma fderiv_chartExt_of_notMem [CompactSpace M] {x₀ : M} {h : M → ℝ}
    (hhs : tsupport h ⊆ (extChartAt I x₀).source) {z : E} (hz : z ∉ (extChartAt I x₀).target) :
    fderiv ℝ ((extChartAt I x₀).target.indicator (h ∘ (extChartAt I x₀).symm)) z = 0 :=
  fderiv_of_notMem_tsupport ℝ (notMem_tsupport_chartExt hhs hz)

end ChartExt

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [I.Boundaryless]
  [T2Space M] [CompactSpace M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

/-! ### The vector field `dens • sharp (DC)` -/

omit [CompleteSpace E] [T2Space M] [CompactSpace M] in
/-- The vector field `dens • sharp (DC)` is `C¹` on the chart target. -/
lemma contDiffOn_dens_smul_sharp (b : Module.Basis (Fin 2) ℝ E) (x₀ : M) {C : E → ℝ}
    (hC : ContDiffOn ℝ ∞ C (extChartAt I x₀).target) :
    ContDiffOn ℝ 1 (fun z => dens b (Gc I x₀) z • sharp b (Gc I x₀ z) (fderiv ℝ C z))
      (extChartAt I x₀).target := by
  have hT : IsOpen (extChartAt I x₀).target := isOpen_extChartAt_target x₀
  have hG : ContDiffOn ℝ ∞ (Gc I x₀) (extChartAt I x₀).target := Gc_contDiffOn x₀
  have hg : ∀ i j, ContDiffOn ℝ ∞ (fun z => gr b (Gc I x₀ z) i j) (extChartAt I x₀).target :=
    fun i j => (hG.clm_apply contDiffOn_const).clm_apply contDiffOn_const
  have hα : ∀ i, ContDiffOn ℝ ∞ (fun z => fderiv ℝ C z (b i)) (extChartAt I x₀).target :=
    fun i => (hC.fderiv_of_isOpen hT (m := ∞) (by simp)).clm_apply contDiffOn_const
  have hdet : ContDiffOn ℝ ∞ (fun z => gdet b (Gc I x₀ z)) (extChartAt I x₀).target :=
    ((hg 0 0).mul (hg 1 1)).sub ((hg 0 1).mul (hg 1 0))
  have hdet0 : ∀ z ∈ (extChartAt I x₀).target, gdet b (Gc I x₀ z) ≠ 0 :=
    fun z hz => (gdet_pos b _ (Gc_posSymm hz)).ne'
  have hdens : ContDiffOn ℝ ∞ (dens b (Gc I x₀)) (extChartAt I x₀).target :=
    hdet.sqrt hdet0
  have hc0 : ContDiffOn ℝ ∞ (fun z => (gr b (Gc I x₀ z) 1 1 * fderiv ℝ C z (b 0) -
      gr b (Gc I x₀ z) 0 1 * fderiv ℝ C z (b 1)) / gdet b (Gc I x₀ z))
      (extChartAt I x₀).target :=
    (((hg 1 1).mul (hα 0)).sub ((hg 0 1).mul (hα 1))).fun_div hdet hdet0
  have hc1 : ContDiffOn ℝ ∞ (fun z => (gr b (Gc I x₀ z) 0 0 * fderiv ℝ C z (b 1) -
      gr b (Gc I x₀ z) 1 0 * fderiv ℝ C z (b 0)) / gdet b (Gc I x₀ z))
      (extChartAt I x₀).target :=
    (((hg 0 0).mul (hα 1)).sub ((hg 1 0).mul (hα 0))).fun_div hdet hdet0
  have hV : ContDiffOn ℝ ∞ (fun z => dens b (Gc I x₀) z • sharp b (Gc I x₀ z) (fderiv ℝ C z))
      (extChartAt I x₀).target :=
    hdens.fun_smul ((hc0.fun_smul contDiffOn_const).add (hc1.fun_smul contDiffOn_const))
  exact hV.of_le (by simp)

/-! ### One chart -/

omit [T2Space M] in
/-- Integration by parts in one chart: for `h` smooth and supported in the chart source,
`∫ h Rc dμ = -∫ g(∇c, ∇h) dμ`. -/
theorem integral_chart_mul_lap [MeasurableSpace M] [BorelSpace M] [MeasurableSpace E]
    [BorelSpace E] (μE : Measure E) [μE.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)
    (μ : Measure M) (x₀ : M)
    (hμ : ∀ f : M → ℝ, Continuous f → tsupport f ⊆ (extChartAt I x₀).source →
      ∫ y, f y ∂μ = ∫ z in (extChartAt I x₀).target,
        f ((extChartAt I x₀).symm z) * dens b (Gc I x₀) z ∂μE)
    {h c Rc : M → ℝ} (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h)
    (hhs : tsupport h ⊆ (extChartAt I x₀).source) (hc : ContMDiff I 𝓘(ℝ, ℝ) ∞ c)
    (hRc : Continuous Rc)
    (hLc : ∀ z ∈ (extChartAt I x₀).target,
      lapC b (Gc I x₀) (c ∘ (extChartAt I x₀).symm) z = Rc ((extChartAt I x₀).symm z)) :
    ∫ y, h y * Rc y ∂μ = -∫ y, gpair I c h y ∂μ := by
  have hT : IsOpen (extChartAt I x₀).target := isOpen_extChartAt_target x₀
  have hCs : ContDiffOn ℝ ∞ (c ∘ (extChartAt I x₀).symm) (extChartAt I x₀).target :=
    contDiffOn_comp_extChartAt_symm x₀ hc
  have hHs : ContDiffOn ℝ ∞ (h ∘ (extChartAt I x₀).symm) (extChartAt I x₀).target :=
    contDiffOn_comp_extChartAt_symm x₀ hh
  -- `h` read in the chart and extended by zero, and the vector field `dens • sharp (DC)`
  obtain ⟨P, hP⟩ : ∃ P : E → ℝ,
      P = (extChartAt I x₀).target.indicator (h ∘ (extChartAt I x₀).symm) := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : E → E, V = fun z => dens b (Gc I x₀) z •
      sharp b (Gc I x₀ z) (fderiv ℝ (c ∘ (extChartAt I x₀).symm) z) := ⟨_, rfl⟩
  have hPc : ContDiff ℝ ∞ P := by rw [hP]; exact contDiff_chartExt hh hhs
  have hPK : tsupport P ⊆ extChartAt I x₀ '' tsupport h := by
    rw [hP]; exact tsupport_chartExt_subset hhs
  have hPT : tsupport P ⊆ (extChartAt I x₀).target := hPK.trans (chart_image_tsupport_subset hhs)
  have hPcs : HasCompactSupport P :=
    (isCompact_chart_image_tsupport hhs).of_isClosed_subset (isClosed_tsupport P) hPK
  have hVc : ContDiffOn ℝ 1 V (extChartAt I x₀).target := by
    rw [hV]; exact contDiffOn_dens_smul_sharp b x₀ hCs
  -- read `∫ h Rc` in the chart
  have h1 : ∫ y, h y * Rc y ∂μ = ∫ z in (extChartAt I x₀).target,
      (h ((extChartAt I x₀).symm z) * Rc ((extChartAt I x₀).symm z)) * dens b (Gc I x₀) z ∂μE :=
    hμ (fun y => h y * Rc y) (hh.continuous.mul hRc) (tsupport_mul_subset_left.trans hhs)
  -- the divergence form
  have hext : ∫ z in (extChartAt I x₀).target, P z * divC b V z ∂μE =
      ∫ z, P z * divC b V z ∂μE :=
    setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun z hz => by rw [hP, indicator_of_notMem hz, zero_mul])
  have h2 : ∫ z in (extChartAt I x₀).target,
      (h ((extChartAt I x₀).symm z) * Rc ((extChartAt I x₀).symm z)) * dens b (Gc I x₀) z ∂μE =
      ∫ z, P z * divC b V z ∂μE := by
    rw [← hext]
    refine setIntegral_congr_fun hT.measurableSet (fun z hz => ?_)
    have hG2 : ContDiffOn ℝ 2 (Gc I x₀) (extChartAt I x₀).target :=
      (Gc_contDiffOn x₀).of_le (by simp)
    have hC2 : ContDiffOn ℝ 2 (c ∘ (extChartAt I x₀).symm) (extChartAt I x₀).target :=
      hCs.of_le (by simp)
    rw [hV, ← dens_mul_lapC b hT hG2 (fun z' hz' => Gc_posSymm hz') hC2 hz, hLc z hz, hP,
      indicator_of_mem hz, Function.comp_apply]
    ring
  -- integrate by parts
  have h3 := integral_mul_divC μE b hT (hPc.of_le (by simp)) hPcs hPT hVc
  -- the integrand of the right side, through the gradient pairing
  have h4 : ∀ z, fderiv ℝ P z (V z) = (extChartAt I x₀).target.indicator
      (fun z => gpair I c h ((extChartAt I x₀).symm z) * dens b (Gc I x₀) z) z := by
    intro z
    by_cases hz : z ∈ (extChartAt I x₀).target
    · have hy : (extChartAt I x₀).symm z ∈ (extChartAt I x₀).source :=
        (extChartAt I x₀).map_target hz
      have hzz : extChartAt I x₀ ((extChartAt I x₀).symm z) = z := (extChartAt I x₀).right_inv hz
      have hCd : DifferentiableAt ℝ (c ∘ (extChartAt I x₀).symm) z :=
        (hCs.contDiffAt (hT.mem_nhds hz)).differentiableAt (by simp)
      have hHd : DifferentiableAt ℝ (h ∘ (extChartAt I x₀).symm) z :=
        (hHs.contDiffAt (hT.mem_nhds hz)).differentiableAt (by simp)
      have hgp := gpair_chart (I := I) b hy (f := c) (h := h) (by rw [hzz]; exact hCd)
        (by rw [hzz]; exact hHd)
      rw [hzz] at hgp
      simp only [indicator_of_mem hz]
      rw [hgp, hP, fderiv_chartExt_of_mem hz, hV]
      simp only [map_smul, smul_eq_mul]
      ring
    · rw [indicator_of_notMem hz, hP, fderiv_chartExt_of_notMem hhs hz]
      simp
  -- back to `M`
  have h5 : ∫ y, gpair I c h y ∂μ = ∫ z in (extChartAt I x₀).target,
      gpair I c h ((extChartAt I x₀).symm z) * dens b (Gc I x₀) z ∂μE :=
    hμ _ (gpair_continuous b hc hh) ((tsupport_gpair_subset_right c h).trans hhs)
  rw [h1, h2, h3, h5, ← integral_indicator hT.measurableSet]
  congr 1
  exact integral_congr_ae (ae_of_all _ h4)

/-! ### Summing over the partition of unity -/

omit [T2Space M] in
/-- `∫ a Rc dμ = -∫ g(∇c, ∇a) dμ`. -/
theorem integral_mul_lap_eq [MeasurableSpace M] [BorelSpace M] [MeasurableSpace E] [BorelSpace E]
    (μE : Measure E) [μE.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)
    (μ : Measure M) [IsFiniteMeasure μ]
    (hμ : ∀ (x₀ : M) (f : M → ℝ), Continuous f → tsupport f ⊆ (extChartAt I x₀).source →
      ∫ y, f y ∂μ = ∫ z in (extChartAt I x₀).target,
        f ((extChartAt I x₀).symm z) * dens b (Gc I x₀) z ∂μE)
    {n : ℕ} (x : Fin n → M) (ρ : Fin n → M → ℝ) (hρ : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (ρ i))
    (hρs : ∀ i, tsupport (ρ i) ⊆ (extChartAt I (x i)).source) (hρ1 : ∀ y, ∑ i, ρ i y = 1)
    {a c Rc : M → ℝ} (ha : ContMDiff I 𝓘(ℝ, ℝ) ∞ a) (hc : ContMDiff I 𝓘(ℝ, ℝ) ∞ c)
    (hRc : Continuous Rc)
    (hLc : ∀ i, ∀ z ∈ (extChartAt I (x i)).target,
      lapC b (Gc I (x i)) (c ∘ (extChartAt I (x i)).symm) z = Rc ((extChartAt I (x i)).symm z)) :
    ∫ y, a y * Rc y ∂μ = -∫ y, gpair I c a y ∂μ := by
  have hint : ∀ f : M → ℝ, Continuous f → Integrable f μ := by
    intro f hf
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
    exact Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ fun y => hC y (mem_univ y))
  have hρa : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y => ρ i y * a y) := fun i => (hρ i).mul ha
  have hρas : ∀ i, tsupport (fun y => ρ i y * a y) ⊆ (extChartAt I (x i)).source :=
    fun i => tsupport_mul_subset_left.trans (hρs i)
  have hchart : ∀ i, ∫ y, (ρ i y * a y) * Rc y ∂μ =
      -∫ y, gpair I c (fun y => ρ i y * a y) y ∂μ :=
    fun i => integral_chart_mul_lap μE b μ (x i) (hμ (x i)) (hρa i) (hρas i) hc hRc (hLc i)
  calc ∫ y, a y * Rc y ∂μ = ∫ y, ∑ i, (ρ i y * a y) * Rc y ∂μ := by
        congr 1
        funext y
        rw [← Finset.sum_mul, ← Finset.sum_mul, hρ1, one_mul]
    _ = ∑ i, ∫ y, (ρ i y * a y) * Rc y ∂μ :=
        integral_finsetSum _ (fun i _ => hint _ ((hρa i).continuous.mul hRc))
    _ = ∑ i, -∫ y, gpair I c (fun y => ρ i y * a y) y ∂μ :=
        Finset.sum_congr rfl (fun i _ => hchart i)
    _ = -∫ y, ∑ i, gpair I c (fun y => ρ i y * a y) y ∂μ := by
        rw [integral_finsetSum _ (fun i _ => hint _ (gpair_continuous b hc (hρa i))),
          Finset.sum_neg_distrib]
    _ = -∫ y, gpair I c a y ∂μ := by
        congr 2
        funext y
        rw [← gpair_sum_right Finset.univ c (fun i y => ρ i y * a y) y
          (fun i _ => (hρa i).mdifferentiableAt (by simp))]
        congr 1
        funext y'
        rw [← Finset.sum_mul, hρ1, one_mul]

-- `[T2Space M]` belongs to the statement but is not needed by the proof.
set_option linter.unusedSectionVars false in
/-- Symmetry of the Laplacian. -/
theorem laplacian_symm [MeasurableSpace M] [BorelSpace M] [MeasurableSpace E] [BorelSpace E]
    (μE : Measure E) [μE.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)
    (μ : Measure M) [IsFiniteMeasure μ]
    (hμ : ∀ (x₀ : M) (f : M → ℝ), Continuous f → tsupport f ⊆ (extChartAt I x₀).source →
      ∫ y, f y ∂μ = ∫ z in (extChartAt I x₀).target,
        f ((extChartAt I x₀).symm z) * dens b (Gc I x₀) z ∂μE)
    {n : ℕ} (x : Fin n → M) (ρ : Fin n → M → ℝ) (hρ : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (ρ i))
    (hρs : ∀ i, tsupport (ρ i) ⊆ (extChartAt I (x i)).source) (hρ1 : ∀ y, ∑ i, ρ i y = 1)
    {a c Ra Rc : M → ℝ} (ha : ContMDiff I 𝓘(ℝ, ℝ) ∞ a) (hc : ContMDiff I 𝓘(ℝ, ℝ) ∞ c)
    (hRa : Continuous Ra) (hRc : Continuous Rc)
    (hLa : ∀ i, ∀ z ∈ (extChartAt I (x i)).target,
      lapC b (Gc I (x i)) (a ∘ (extChartAt I (x i)).symm) z = Ra ((extChartAt I (x i)).symm z))
    (hLc : ∀ i, ∀ z ∈ (extChartAt I (x i)).target,
      lapC b (Gc I (x i)) (c ∘ (extChartAt I (x i)).symm) z = Rc ((extChartAt I (x i)).symm z)) :
    ∫ y, a y * Rc y ∂μ = ∫ y, c y * Ra y ∂μ := by
  rw [integral_mul_lap_eq μE b μ hμ x ρ hρ hρs hρ1 ha hc hRc hLc,
    integral_mul_lap_eq μE b μ hμ x ρ hρ hρs hρ1 hc ha hRa hLa]
  congr 2
  funext y
  exact gpair_comm c a y

end Submission.Obl.SphereFlow__StationaryLimit__energy_dissipation
