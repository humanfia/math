-- Adapted from this LOT tree, o027/x0053 at e231066, GraphSmooth.lean.
import Submission.Obl.Weinstein__irreducibleActionHalfArcs.GaugeResidual
import Submission.Obl.Weinstein__irreducibleActionHalfArcs.GraphDegree
import Submission.Obl.Weinstein__irreducibleSliceProjectionChart.InfinitesimalGauge

/-! # Irreducible smooth representatives of nearby graph zeros -/

noncomputable section

namespace Submission.Obl.Weinstein__irreducibleActionHalfArcs

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.MonopoleCurve
open Submission.Obl.Weinstein__hessianSpectralWindows VariationHilbert HessianGradient
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
  (displacement displacement_smooth graphValue graphValue_test graphL4 graphL4_test smoothAsL4
   smoothAsL4_ae monopoleResidual)
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.InfinitesimalGauge
  (locallyConstant_of_frame_deriv_zero)
open GaugeResidual Filter Set MeasureTheory
open scoped Manifold ContDiff Topology VariationHilbert GraphHilbert Submission.Lib.MonopoleLpAction

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M] [I.Boundaryless]
  [MeasurableSpace M] [BorelSpace M]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)
  {h : OneForm I (M := M)} {u : Configuration I M} {r : ℝ}

local instance : IsFiniteMeasure g.vol := framed_volume_finite g
local instance : g.vol.IsOpenPosMeasure := framed_volume_open_pos g

omit [ConnectedSpace M] in
/-- Nonvanishing of the physical spinor persists for every smooth field
representing a sufficiently small displacement in the central graph. -/
theorem smooth_spinor_nonzero_near_graph (hr : 0 < r) (hu : IrreducibleAt g h r u) :
    ∀ᶠ z in 𝓝 (0 : GraphHilbert.Space (operator g hu.1.1 r 1)),
      ∀ d : Domain g, z = GraphHilbert.testGraph _ d →
        ∃ x, Real.sqrt (2*r) • u.spinor x + (field g d x).2.1 ≠ 0 := by
  let Φ : C(M,Spinor) := ⟨fun x => Real.sqrt (2*r) • u.spinor x, (continuous_const (y := Real.sqrt (2*r))).smul hu.1.1.continuous⟩
  let S := ContinuousMap.toLp 4 g.vol ℝ Φ
  have hα : Real.sqrt (2*r) ≠ 0 := by positivity
  have hS : S ≠ 0 := by
    intro heq
    have hΦ : Φ = 0 := ContinuousMap.toLp_injective g.vol (heq.trans (map_zero _).symm)
    apply hu.2
    funext x
    exact (smul_eq_zero.mp (DFunLike.congr_fun hΦ x)).resolve_left hα
  let L := (spinPart.compLpL 4 g.vol).comp (graphL4 g hu.1.1 r 1)
  have hc : Continuous (fun z => S + L z) := continuous_const.add L.continuous
  have hn := hc.continuousAt (x := 0) (isOpen_ne.mem_nhds (by simpa only [Set.mem_ofPred_eq, map_zero, add_zero] using hS))
  filter_upwards [hn] with z hz d he
  subst z
  by_contra! hall
  apply hz
  apply Lp.ext
  have hval : L (GraphHilbert.testGraph _ d) = spinPart.compLpL 4 g.vol (smoothAsL4 g d) := by
    change spinPart.compLpL 4 g.vol (graphL4 g hu.1.1 r 1 (GraphHilbert.testGraph _ d)) = _
    rw [graphL4_test]
  filter_upwards [Lp.coeFn_add S (L (GraphHilbert.testGraph _ d)), ContinuousMap.coeFn_toLp (p := 4) (𝕜 := ℝ) g.vol Φ,
    spinPart.coeFn_compLpL (smoothAsL4 g d), smoothAsL4_ae g d,Lp.coeFn_zero (p := 4) (E := Spinor) (μ := g.vol)]
    with x hadd hφ hs hd hzero
  change S x = Φ x at hφ
  rw [hadd,Pi.add_apply,hval,hφ,hs,hd,hzero]
  exact hall x

/-- A smooth core representative of a small graph zero is exactly the
physical displacement of an irreducible. The centered gauge scalar vanishes
by connectedness and nonvanishing of the physical spinor. -/
theorem smooth_solution_near_graph (hr : 0 < r) (hu : IrreducibleAt g h r u) :
    ∀ᶠ z in 𝓝 (0 : GraphHilbert.Space (operator g hu.1.1 r 1) × ℝ),
      monopoleResidual g hu.1.1 r z = 0 →
      (∃ d : Domain g, graphValue g hu.1.1 r 1 z.1 = smoothAsLp g d) →
      ∃ (v : Configuration I M) (hv : IrreducibleAt g h (r + z.2) v),
        z.1 = testDisplacement g hu.1.1 r (r + z.2) hv.1.1 := by
  have hpos : ∀ᶠ z : GraphHilbert.Space (operator g hu.1.1 r 1) × ℝ in 𝓝 0, 0 < r + z.2 :=
    (continuous_const.add continuous_snd).continuousAt.eventually (lt_mem_nhds (show 0 < r + (0:ℝ) by simpa))
  have hspin := continuous_fst.continuousAt (x := (0 : GraphHilbert.Space (operator g hu.1.1 r 1) × ℝ))
    (smooth_spinor_nonzero_near_graph g hr hu)
  filter_upwards [hpos,hspin] with z hs hn he ⟨d,hd⟩
  let s := r + z.2
  let Y := field g d
  let w := sliceConfiguration g r u s (field_smooth g d)
  have hy : z.1 = GraphHilbert.testGraph _ d :=
    ((physicalEquiv g).injective.comp (GraphHilbert.inclusion_injective _ (operator_symmetric g hu.1.1 r 1)))
      (hd.trans ((graphValue_test g hu.1.1 r 1 d).trans (physicalEquiv_coe g d)).symm)
  obtain ⟨x₀,hx₀⟩ := hn d hy
  have hzs : s-r = z.2 := by dsimp [s]; ring
  have he' : monopoleResidual g hu.1.1 r (z.1,s-r) = 0 := by simpa only [hzs] using he
  have hw : Solves g h s w := solves_of_smooth_graph_zero g hr.le hs hu.1 _ d hd he'
  have hα : Real.sqrt (2*s) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos (by norm_num) hs)).ne'
  have hir : w.spinor ≠ 0 := by
    intro hnil
    exact hx₀ ((smul_eq_zero.mp (congrFun hnil x₀)).resolve_left (inv_ne_zero hα))
  obtain ⟨dg,hg⟩ := slice_gauge_vanishes g hu.1 (field_smooth g d)
    (sliceResidual_of_graph_zero g hu.1.1 z.1 d hd he')
  have hxg : (Y x₀).2.2 = 0 := by
    have he0 := (smul_eq_zero.mp (hg x₀)).resolve_right hx₀
    exact_mod_cast (mul_eq_zero.mp he0).resolve_left Complex.I_ne_zero
  have hz (x : M) : (Y x).2.2 = 0 :=
    ((locallyConstant_of_frame_deriv_zero c g.frame (gaugePart.contDiff.contMDiff.comp (field_smooth g d)) dg).apply_eq_of_preconnectedSpace x x₀).trans hxg
  refine ⟨w, ⟨hw,hir⟩,hy.trans (congrArg (GraphHilbert.testGraph _) (field_injective g ?_))⟩
  funext x
  have hdisp := displacement_sliceConfiguration g (r := r) (u := u) hs (field_smooth g d) x
  change Y x = displacement g r u s w x
  exact (show Y x = ((Y x).1,(Y x).2.1,0) from Prod.ext rfl (Prod.ext rfl (hz x))).trans hdisp.symm

end Submission.Obl.Weinstein__irreducibleActionHalfArcs
