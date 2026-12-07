import Submission.Obl.Weinstein__hessianSpectralWindows.FramedVolume

/-! # Integral and almost-everywhere comparisons for framed charts -/

noncomputable section
namespace Submission.Obl.Weinstein__hessianSpectralWindows

open Set Function MeasureTheory Filter Metric
open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.MonopoleVortices Submission.Lib.FramedMonopole
open Submission.Obl.Weinstein__smallCurvaturePrimitive (box_open box_in_double pullOne_smoothAt)
open scoped Manifold ContDiff Topology ENNReal NNReal

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]

theorem chartDensity_contDiffOn (f : Frame I M) {e : OpenPartialHomeomorph BoxSpace M}
    (he : SmoothChart I e) : ContDiffOn ℝ ∞ (f.boxDensity e) box := by
  intro p hp
  let a (y : BoxSpace) : Matrix (Fin 3) (Fin 3) ℝ :=
    fun i j ↦ f.covec i (e y) (mfderiv 𝓘(ℝ,BoxSpace) I e y (Frame.boxAxis j))
  have ha (i j : Fin 3) : ContDiffAt ℝ ∞ (fun y ↦ a y i j) p :=
    (pullOne_smoothAt (f.covec i) (he p (box_in_double hp)).2.1).clm_apply contDiffAt_const
  have hdet : ContDiffAt ℝ ∞ (fun y ↦ (a y).det) p := by
    simp_rw [Matrix.det_apply', Fin.prod_univ_three]
    exact .sum fun s _ ↦ contDiffAt_const.mul (((ha (s 0) 0).mul (ha (s 1) 1)).mul (ha (s 2) 2))
  exact (hdet.abs (abs_pos.mp (Submission.Obl.Weinstein__framedPrimitivePairing.frame_boxDensity_pos
    f he (box_in_double hp)))).contDiffWithinAt

variable [MeasurableSpace M] [BorelSpace M] {a : OneForm I (M := M)} {c : BoxCover I M}
  (g : Background a c) (i : Fin c.size)
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

private theorem chart_aeMeasurable : AEMeasurable (c.chart i) (volume.restrict box) :=
  ((c.chart i).continuousOn.mono fun p hp ↦ (c.smooth i p (box_in_double hp)).1).aemeasurable
    box_open.measurableSet

theorem integrableOn_box_comp_chart {v : M → V} (hv : Integrable v g.vol) :
    IntegrableOn (v ∘ c.chart i) box := by
  obtain ⟨L,_,hl,_⟩ := framed_volume_in_chart g i
  have hv' : Integrable v (chartVolume (c.chart i)) := (hv.restrict.smul_measure ENNReal.coe_ne_top).mono_measure hl
  exact hv'.comp_aemeasurable (chart_aeMeasurable i)

theorem chart_weighted_integral {v : M → V} (hv : Integrable v g.vol)
    (hz : ∀ x, x ∉ c.chart i '' box → v x = 0) :
    IntegrableOn (fun y ↦ g.frame.boxDensity (c.chart i) y • v (c.chart i y)) box ∧
    (∫ y in box, g.frame.boxDensity (c.chart i) y • v (c.chart i y)) = ∫ x, v x ∂g.vol := by
  let ν : Measure BoxSpace := volume.restrict box
  let ρ (y : BoxSpace) := ENNReal.ofReal (g.frame.boxDensity (c.chart i) y)
  have hρ : AEMeasurable ρ ν := ENNReal.continuous_ofReal.aemeasurable.comp_aemeasurable
    ((chartDensity_contDiffOn g.frame (c.smooth i)).continuousOn.aemeasurable box_open.measurableSet)
  have hfin : ∀ᵐ y ∂ν, ρ y < ⊤ := Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  have hem : AEMeasurable (c.chart i) (ν.withDensity ρ) :=
    (chart_aeMeasurable i).mono_ac (withDensity_absolutelyContinuous _ _)
  have hv' : Integrable v ((ν.withDensity ρ).map (c.chart i)) := g.volumeInChart i ▸ hv.restrict
  have hto (y) : (ρ y).toReal = g.frame.boxDensity (c.chart i) y :=
    ENNReal.toReal_ofReal (abs_nonneg _)
  refine ⟨?_,?_⟩
  · simpa only [hto, Function.comp_apply] using!
      (integrable_withDensity_iff_integrable_smul₀' hρ hfin).mp (hv'.comp_aemeasurable hem)
  · rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz, g.volumeInChart, integral_map hem hv'.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul₀ hρ hfin]
    simp only [hto, ν]

theorem ae_chart_rep {V : Type*} [NormedAddCommGroup V] [MeasurableSpace V] [BorelSpace V]
    [SecondCountableTopology V] {v : M → V} (hv : Measurable v) {f : BoxSpace → V} (hf : Continuous f)
    {U : Set BoxSpace} (hU : IsOpen U) (hs : U ⊆ box)
    (ha : (v ∘ c.chart i) =ᵐ[volume.restrict U] f) :
    v =ᵐ[g.vol.restrict (c.chart i '' U)] f ∘ (c.chart i).symm := by
  classical
  let e := c.chart i
  let Z := e '' U
  have hb : box ⊆ e.source := fun p hp ↦ (c.smooth i p (box_in_double hp)).1
  have hZ : IsOpen Z := e.isOpen_image_of_subset_source hU (hs.trans hb)
  have hZt : Z ⊆ e.target := fun _ ⟨y,hy,hxy⟩ ↦ hxy ▸ e.map_source (hb (hs hy))
  let F := Z.piecewise (f ∘ e.symm) 0
  have hmF : Measurable F := (hf.comp_continuousOn (e.symm.continuousOn.mono hZt)).measurable_piecewise
    continuousOn_const hZ.measurableSet
  have hP : MeasurableSet {x | x ∈ Z → v x = F x} := by
    rw [show {x | x ∈ Z → v x = F x} = Zᶜ ∪ {x | v x = F x} by ext x; simp [imp_iff_not_or]]
    exact hZ.measurableSet.compl.union (measurableSet_eq_fun hv hmF)
  have hh : ∀ᵐ x ∂g.vol.restrict (e '' box), x ∈ Z → v x = F x := by
    rw [show g.vol.restrict (e '' box) = _ from g.volumeInChart i]
    apply (ae_map_iff ((chart_aeMeasurable i).mono_ac (withDensity_absolutelyContinuous _ _)) hP).mpr
    apply (withDensity_absolutelyContinuous _ _).ae_le
    filter_upwards [ae_restrict_mem box_open.measurableSet, ae_restrict_of_ae (ae_imp_of_ae_restrict ha)]
      with y hy hrep
    intro hyZ
    obtain ⟨y',hy',he'⟩ := hyZ
    have heq : y' = y := e.injOn (hb (hs hy')) (hb hy) he'
    subst y'
    have hz : e y ∈ Z := mem_image_of_mem e hy'
    simpa [F, hz, e.left_inv (hb hy), e] using! hrep hy'
  have ht := ae_restrict_of_ae_restrict_of_subset (image_mono hs) hh
  filter_upwards [ht, ae_restrict_mem hZ.measurableSet] with x hx hxZ
  have hy : x ∈ Z := hxZ
  simpa [F, hy] using hx hy

end Submission.Obl.Weinstein__hessianSpectralWindows
