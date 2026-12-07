-- Adapted from this LOT tree, o027/x0053 at e231066, GraphHalfArcs.lean.
import Submission.Obl.Weinstein__irreducibleActionHalfArcs.GraphCurve
import Submission.Obl.Weinstein__irreducibleActionHalfArcs.GraphAction
import Submission.Obl.Weinstein__irreducibleActionHalfArcs.GraphSmooth
import Submission.Obl.Weinstein__irreducibleActionHalfArcs.LocalChart
import Submission.Obl.Weinstein__irreducibleActionHalfArcs.TubeGauge
import Submission.Obl.Weinstein__gradedMonopoleTubeCompactness.Gauge

/-! # Action half-arcs from smooth representatives of the physical graph zeros -/

noncomputable section

namespace Submission.Obl.Weinstein__irreducibleActionHalfArcs

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole
open Submission.Lib.MonopoleCurve Submission.Lib.MonopoleCoulomb
open Submission.Obl.Weinstein__hessianSpectralWindows VariationHilbert
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
  (displacement displacement_smooth monopoleResidual graphValue)
open Submission.Obl.Weinstein__gradedMonopoleTubeCompactness (grading_gauge_invariant)
open MeasureTheory Filter Set UniformSpace ContinuousLinearMap
open scoped Manifold ContDiff Topology VariationHilbert GraphHilbert

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M] [Fact (Module.finrank ℝ E = 3)] [I.Boundaryless]
  [MeasurableSpace M] [BorelSpace M]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)
  {h : OneForm I (M := M)} {u v w : Configuration I M} {s r : ℝ}

omit [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [Fact (Module.finrank ℝ E = 3)] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M] in
private theorem configuration_eq {v w : Configuration I M}
    (hB : v.potential = w.potential) (hF : v.curvature = w.curvature)
    (hS : v.spinor = w.spinor) : v = w := by
  cases v; cases w; cases hB; cases hF; cases hS; rfl

omit [T2Space M] [ConnectedSpace M] [Fact (Module.finrank ℝ E = 3)] [I.Boundaryless] in
/-- The graph displacement of a smooth monopole determines its potential, spinor
and curvature at positive coupling. -/
theorem eq_of_testDisplacement (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor)
    (hs : 0 < s) (hv : Solves g h s v) (hw : Solves g h s w)
    (he : testDisplacement g hu r s hv.1 = testDisplacement g hu r s hw.1) : v = w := by
  let V := ofSmooth g (displacement_smooth (r := r) (s := s) g hu hv.1)
  let W := ofSmooth g (displacement_smooth (r := r) (s := s) g hu hw.1)
  have hcore : (V : L2 g) = (W : L2 g) := by
    simpa only [testDisplacement, GraphHilbert.inclusion_testGraph] using
      congrArg (GraphHilbert.inclusion (operator g hu r 1)) he
  have hdisp : displacement g r u s v = displacement g r u s w :=
    congrArg (field g) (Completion.coe_injective _ hcore)
  have hb (x : M) : g.frame.components v.potential x = g.frame.components w.potential x :=
    sub_left_inj.mp (congrArg Prod.fst (congrFun hdisp x))
  have hB : v.potential = w.potential := by
    ext x V
    rw [← g.frame.expand x V, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul, map_smul]
    exact congrArg (g.frame.covec j x V • ·) (congrFun (hb x) j)
  have hframe (x : M) (i j : Fin 3) :
      v.curvature x (g.frame.vec i x) (g.frame.vec j x) = w.curvature x (g.frame.vec i x) (g.frame.vec j x) := by
    rw [hv.2.1 (g.frame.vec i) (g.frame.vec j) x, hw.2.1 (g.frame.vec i) (g.frame.vec j) x, hB]
  apply configuration_eq hB
  · ext x V W
    rw [← g.frame.expand x V, ← g.frame.expand x W]
    simp only [map_sum, map_smul, sum_apply, smul_apply, hframe]
  · funext x
    have hs' : Real.sqrt (2*s) ≠ 0 := by positivity
    have hspin : Real.sqrt (2*s) • v.spinor x = Real.sqrt (2*s) • w.spinor x :=
      sub_left_inj.mp (congrArg (fun p : Variation => p.2.1) (congrFun hdisp x))
    simpa only [inv_smul_smul₀ hs'] using congrArg ((Real.sqrt (2*s))⁻¹ • ·) hspin

omit [ConnectedSpace M] [Fact (Module.finrank ℝ E = 3)] in
/-- A smooth phase sends an irreducible to a representative with identical
critical value and the same certified degrees. -/
theorem solution_of_phaseRelated (hw : IrreducibleAt g h s w) (hv : PhaseRelated w v) :
    IrreducibleAt g h s v ∧ criticalValue g h s v = criticalValue g h s w ∧
      ∀ e, HasGrading g s v e ↔ HasGrading g s w e := by
  obtain ⟨q,hq,hunit,hF,hS,hP⟩ := hv
  have hb : v.potential = (gaugeChange hq w).potential := by ext x V; exact hP x V
  have he : v = gaugeChange hq w := configuration_eq hb hF (funext hS)
  subst v
  let : IsFiniteMeasure g.vol := framed_volume_finite g
  refine ⟨⟨solves_gaugeChange g hq hunit hw.1, ?_⟩, ?_, grading_gauge_invariant g hq hunit s w hw.1.1⟩
  · intro hz
    apply hw.2
    funext x
    have hn : q x ≠ 0 := by intro e; simpa [e] using hunit x
    exact (smul_eq_zero.mp (congrFun hz x)).resolve_left hn
  · unfold criticalValue
    rw [charge_gaugeChange g hq hunit h w hw.1.2.1]
    rfl

/-- Smooth representatives of small graph zeros yield the finite half-arcs.
The centered Coulomb representative supplies the uniform tube coverage. -/
theorem halfArcs_of_smooth_graph_zeros (hr : 0 < r) (hu : IrreducibleAt g h r u)
    (hparam : ParameterRegular g r u) (d : ℤ) {σ : ℝ} (hσ : σ ≠ 0)
    (smooth : ∀ᶠ z in 𝓝 (0 : GraphHilbert.Space (operator g hu.1.1 r 1) × ℝ),
      monopoleResidual g hu.1.1 r z = 0 →
      ∃ d : Domain g, graphValue g hu.1.1 r 1 z.1 = smoothAsLp g d) :
    ∃ δ > 0, ∃ A : Finset C(ℝ,ℝ), (∀ v ∈ A, RootGerm r σ v) ∧
      ∀ᶠ s in side r σ, (∀ v ∈ A, Realized g h d s v) ∧
        ∀ w, IrreducibleAt g h s w → HasGrading g s w d → InTube g.frame u w δ →
          ∃ v ∈ A, v s = criticalValue g h s w := by
  classical
  have reps := (smooth.and (smooth_solution_near_graph g hr hu)).mono fun z hz hzero => hz.2 hzero (hz.1 hzero)
  obtain ⟨γ,h₀,hγ,hzero,hgap,hcapture⟩ := GraphCurve.regular_graph_chart g r hr hu.1 hparam
  let ρ := fun t : ℝ => r + (γ t).2
  let ξ := fun t : ℝ => (γ t).1
  have hρ : AnalyticAt ℝ ρ 0 := analyticAt_const.add (analyticAt_snd.comp hγ)
  have hξ : AnalyticAt ℝ ξ 0 := analyticAt_fst.comp hγ
  have hρ₀ : ρ 0 = r := by simp [ρ,h₀]
  have hpos : ∀ᶠ t in 𝓝 0, 0 < ρ t := hρ.continuousAt.eventually (lt_mem_nhds (hρ₀.symm ▸ hr))
  let P (t : ℝ) (v : Configuration I M) :=
    ∃ hv : IrreducibleAt g h (ρ t) v, ξ t = testDisplacement g hu.1.1 r (ρ t) hv.1.1
  have hex : ∀ᶠ t in 𝓝 0, ∃ v, P t v := by
    filter_upwards [hγ.continuousAt.tendsto.eventually (h₀.symm ▸ reps),hzero] with t ht hz
    exact ht hz
  let U (t : ℝ) := if ht : ∃ v, P t v then ht.choose else u
  have hU (t : ℝ) (ht : ∃ v, P t v) : P t (U t) := by
    simpa only [U,dite_eq_left ht] using ht.choose_spec
  have hw (t : ℝ) : ContMDiff I 𝓘(ℝ,Spinor) ∞ (U t).spinor := by
    by_cases ht : ∃ v, P t v
    · exact (hU t ht).choose.1.1
    · simpa only [U,dite_eq_right ht] using hu.1.1
  have hu' : ∀ᶠ t in 𝓝 0, IrreducibleAt g h (ρ t) (U t) := hex.mono fun t ht => (hU t ht).choose
  have hrep : ∀ᶠ t in 𝓝 0, ξ t = testDisplacement g hu.1.1 r (ρ t) (hw t) :=
    hex.mono fun t ht => (hU t ht).choose_spec
  have hreps : ∀ᶠ t in 𝓝 0, ∃ ht : Solves g h (ρ t) (U t), ξ t = testDisplacement g hu.1.1 r (ρ t) ht.1 :=
    (hu'.and hrep).mono fun t ht => ⟨ht.1.1,ht.2⟩
  have obs := observations_on_graph_curve g hu.1.1 hξ hρ hpos.self_of_nhds hreps
  apply halfArcs_of_chart hσ ρ U hρ hρ₀ obs.2.1 (hu'.mono fun _ ht => ht.1)
  · filter_upwards [hξ.eventually_analyticAt,hρ.eventually_analyticAt,hpos,hreps.eventually_nhds] with t ht hρt hp hs
    convert (observations_on_graph_curve g hu.1.1 ht hρt hp hs).2.2 using 1
    ring
  · filter_upwards [hξ.eventually_analyticAt,hpos.eventually_nhds,hrep.eventually_nhds,
        hu',hrep,hgap] with t hξt hpt he' ht he hg hd
    exact (grading_on_graph_curve g hu.1.1 ξ hξt.continuousAt ρ hpt U hw he' (hg _ ht he hd)).mono
      fun z hz => (hz d).symm
  · intro N hN
    obtain ⟨ε,hε,hc⟩ := hcapture (N ∩ {t | IrreducibleAt g h (ρ t) (U t) ∧
      ξ t = testDisplacement g hu.1.1 r (ρ t) (hw t)}) (inter_mem hN (hu'.and hrep))
    obtain ⟨δ,hδ,hslice⟩ := tube_coulomb_slice g hr hu.1 hε
    refine ⟨δ,hδ,?_⟩
    filter_upwards [hslice,Metric.ball_mem_nhds r hε,lt_mem_nhds hr] with s hsl hs hsr w hw' htube
    obtain ⟨v,hrv,hv⟩ := hsl w hw' htube
    obtain ⟨hir,hval,hgr⟩ := solution_of_phaseRelated g hw' hrv
    obtain ⟨t,⟨htN,hsol,hrepr⟩,ht⟩ := hc s hsr.le ((Real.dist_eq s r) ▸ hs) v hir.1 hv
    have he : ρ t = s := by simp [ρ,ht]
    subst s
    have hdv : testDisplacement g hu.1.1 r (ρ t) (hw t) = testDisplacement g hu.1.1 r (ρ t) hir.1.1 :=
      hrepr.symm.trans (congrArg Prod.fst ht)
    have eqv := eq_of_testDisplacement g hu.1.1 hsr hsol.1 hir.1 hdv
    exact ⟨t,htN,rfl,hval.symm.trans (congrArg _ eqv.symm),fun e hg => eqv.symm ▸ (hgr e).mpr hg⟩

end Submission.Obl.Weinstein__irreducibleActionHalfArcs
