import Submission.Obl.Weinstein__irreducibleSliceProjectionChart.ChartTangent
import Submission.Obl.Weinstein__irreducibleSliceProjectionChart.StabilizedChart
import Submission.Obl.Weinstein__irreducibleSliceProjectionChart.Forcing
import Submission.Obl.Weinstein__irreducibleSliceProjectionChart.SliceDerivative
import Submission.Lib.MonopoleSliceCover

/-! # A universal parameter and coupling chart in the centered Coulomb slice -/

noncomputable section
namespace Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert

open Function Set Filter MeasureTheory UniformSpace
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.GraphHilbert
open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Lib.MonopoleCurve Submission.Lib.MonopoleProjection Submission.Lib.MonopoleSliceCover
open scoped Manifold ContDiff Topology RealInnerProductSpace

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] [CompactSpace M] [BorelSpace M] [T2Space M]
  [I.Boundaryless] {a : OneForm I (M := M)} {c : BoxCover I M} {g : Background a c} {F : CurlFamily g}

private abbrev SpaceAt (o : Point F) :=
  GraphHilbert.Space (operator g o.irreducible.1.1 o.coupling 1)

private def coordinates (o z : Point F) : Parameters × (SpaceAt o × ℝ) :=
  let v := ofSmooth g (displacement_smooth g o.irreducible.1.1 z.irreducible.1.1
    (r := o.coupling) (s := z.coupling))
  (z.parameter - o.parameter,GraphHilbert.testGraph _ v,z.coupling - o.coupling)

private theorem equation_of_slice (o z : Point F) {ε : ℝ} (hz : o.InSlice z ε) :
    monopoleResidual g o.irreducible.1.1 o.coupling (coordinates o z).2 =
      measuredForce g F (coordinates o z).1 := by
  let v := ofSmooth g (displacement_smooth g o.irreducible.1.1 z.irreducible.1.1
    (r := o.coupling) (s := z.coupling))
  apply Lp.ext
  filter_upwards [monopoleResidual_test g o.irreducible.1.1 o.coupling v (z.coupling-o.coupling),
    measuredForce_ae g F (z.parameter-o.parameter)] with x hx hy
  apply hx.trans
  apply Eq.trans _ hy.symm
  change fiberEquiv (sliceResidual g (u := o.config) o.coupling (displacement g o.coupling o.config z.coupling z.config)
      (z.coupling-o.coupling) x) = _
  have hg : (hessian g o.coupling o.config 1 (displacement g o.coupling o.config z.coupling z.config) x).2.2 = 0 :=
    hz.2.2.1 x
  rw [sliceResidual_displacement g (zero_lt_one.trans o.above_one).le
    (zero_lt_one.trans z.above_one).le o.irreducible.1 z.irreducible.1, hg, map_sub]
  simp only [ContinuousMap.sub_apply,F.force_eq]

omit [I.Boundaryless] [T2Space M] in
private theorem coordinates_lt (o z : Point F) {ε : ℝ} (hε : 0 < ε) (hz : o.InSlice z ε) :
    dist (coordinates o z) 0 < ε := by
  rw [dist_zero_right,Prod.norm_def,max_lt_iff,Prod.norm_def,max_lt_iff]
  refine ⟨hz.1,?_,hz.2.1⟩
  let v := ofSmooth g (displacement_smooth g o.irreducible.1.1 z.irreducible.1.1
    (r := o.coupling) (s := z.coupling))
  apply (sq_lt_sq₀ (norm_nonneg _) hε.le).mp
  exact (testGraph_norm_sq g (r := o.coupling) o.irreducible.1.1 v).trans_lt hz.2.2.2

variable [ConnectedSpace M]

private theorem chart_tests (o z : Point F) {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {φ : Z → Parameters × (SpaceAt o × ℝ)} {x : Z} (hx : ContDiffAt ℝ ω φ x)
    (he : ∀ᶠ y in 𝓝 x, monopoleResidual g o.irreducible.1.1 o.coupling (φ y).2 = measuredForce g F (φ y).1)
    (hc : φ x = coordinates o z)
    (detect : ∀ v : M → Variation, Eigen g z.coupling z.config 1 0 v →
      (∀ t : Parameters, (∫ x, ∑ j, (v x).1 j * F.force t x j ∂g.vol) = 0) → v = 0) :
    let π := fun y => o.parameter + (φ y).1
    let ρ := fun y => o.coupling + (φ y).2.2
    (Surjective (fderiv ℝ π x) → ParameterRegular g z.coupling z.config) ∧
    (Surjective (fderiv ℝ (fun y => (π y,ρ y)) x) → inGap g z.coupling z.config 1 0) := by
  let π := fun y => o.parameter + (φ y).1
  let ρ := fun y => o.coupling + (φ y).2.2
  have test (v : M → Variation) (hv : Eigen g z.coupling z.config 1 0 v) :
      (Surjective (fderiv ℝ π x) →
        (∫ x, ∑ j, g.frame.components a x j * (v x).1 j ∂g.vol) = 0 → v = 0) ∧
      (Surjective (fderiv ℝ (fun y => (π y,ρ y)) x) → v = 0) := by
    let m := ofSmooth g hv.1
    let n := physicalEquiv g (m : L2 g)
    let η := inner ℝ (couplingColumn g 1) n
    have him : ∃ y, z.config.spinor y ≠ 0 := by
      by_contra! h
      exact z.irreducible.2 (funext h)
    have hD := residual_hasFDerivAt g o.irreducible.1.1 (r := o.coupling) (φ x).2
    have ht (y : SpaceAt o × ℝ) :
        inner ℝ (((stateDerivative g o.irreducible.1.1 (r := o.coupling) (φ x).2.1).coprod (couplingColumn g)) y) n =
          y.2 * η := by
      rw [ContinuousLinearMap.coprod_apply,inner_add_left,hc]
      have h₀ := stateDerivative_orthogonal g o.irreducible.1.1 z.irreducible.1 him
        (zero_lt_one.trans z.above_one) hv (r := o.coupling) y.1
      change inner ℝ _ n = 0 at h₀
      rw [show inner ℝ (stateDerivative g o.irreducible.1.1 (r := o.coupling)
        (coordinates o z).2.1 y.1) n = 0 from h₀,zero_add]
      have hcol : couplingColumn g y.2 = y.2 • couplingColumn g 1 := by
        rw [← map_smul, smul_eq_mul,mul_one]
      rw [hcol,real_inner_smul_left]
    have hcpl : η = (∫ x, ∑ j, g.frame.components a x j * (v x).1 j ∂g.vol) := couplingColumn_pair g m
    obtain ⟨hπ,hρ⟩ := projection_tangent_tests (hx.differentiableAt (by simp)) (measuredForce g F) hD he
      (fun y => inner ℝ y n) η ht o.parameter o.coupling
    have kill (h : ∀ t, inner ℝ (measuredForce g F t) n = 0) : v = 0 :=
      detect v hv fun t => (measuredForce_pair g F t m).symm.trans (h t)
    exact ⟨fun h hη => kill (hπ h (hcpl.trans hη)),fun h => kill (hρ h)⟩
  exact ⟨fun hπ v hv => (test v hv).1 hπ, fun hρ v hv => (test v hv).2 hρ⟩

set_option maxHeartbeats 1000000 in
/-- A single parameter and coupling projection chart covers every smooth
irreducible solution in a sufficiently small affine graph slice. -/
theorem irreducible_slice_projection_chart (F : CurlFamily g)
    (detect : ∀ (z : Point F) (v : M → Variation), Eigen g z.coupling z.config 1 0 v →
      (∀ t : Parameters, (∫ x, ∑ j, (v x).1 j * F.force t x j ∂g.vol) = 0) → v = 0)
    (o : Point F) :
    ∃ ε > 0, ∃ B : Chart, ∀ z : Point F, o.InSlice z ε →
      ∃ x ∈ B.source, B.parameter x = z.parameter ∧ B.coupling x = z.coupling ∧
        (Surjective (fderiv ℝ B.parameter x) → ParameterRegular g z.coupling z.config) ∧
        (Surjective (fderiv ℝ (fun y => (B.parameter y,B.coupling y)) x) → inGap g z.coupling z.config 1 0) := by
  let T := graphAction g o.irreducible.1.1 o.coupling 1
  let Q := measuredForce g F
  let R := monopoleResidual g o.irreducible.1.1 o.coupling
  have hF := (hessian_fredholm g o.irreducible.1.1 o.coupling 1).1
  let : CompleteSpace T.range := hF.isClosed_range.completeSpace_coe
  let : FiniteDimensional ℝ (SectionL2 g ⧸ T.range) := hF.finite_coker
  let : FiniteDimensional ℝ T.rangeᗮ := Module.Finite.equiv T.range.quotientEquivOrthogonal.toLinearEquiv
  obtain ⟨A,hA⟩ := force_stabilizes g F o.irreducible.1 (detect o)
  obtain ⟨d,O,φ,hO,_,hφ,hcov⟩ := affine_forcing_chart
    (monopoleResidual_analytic g o.irreducible.1.1 o.coupling 0).contDiffAt
    (monopoleResidual_zero g o.irreducible.1.1 o.coupling)
    (monopoleResidual_derivative g o.irreducible.1.1 o.coupling).hasFDerivAt
    (fredholm_finite_extension hF (couplingColumn g)) Q A hA
  let π (x : Parameters × (Fin d → ℝ)) := o.parameter + (φ x).1
  let ρ (x : Parameters × (Fin d → ℝ)) := o.coupling + (φ x).2.2
  let B : Chart :=
    { dim := d
      source := O
      isOpen_source := hO
      parameter := π
      coupling := ρ
      analytic_parameter := fun x hx => contDiffAt_const.add (hφ x hx).1.fst
      analytic_coupling := fun x hx => contDiffAt_const.add (hφ x hx).1.snd.snd
      fredholm := fun x hx => by
        have hp := (hφ x hx).1.fst.differentiableAt (by simp)
        have eq : fderiv ℝ π x = fderiv ℝ (fun y => (φ y).1) x :=
          (hp.hasFDerivAt.const_add o.parameter).fderiv
        exact eq ▸ (hφ x hx).2.2 }
  obtain ⟨ε,hε,hball⟩ := Metric.eventually_nhds_iff.mp hcov
  refine ⟨ε,hε,B,?_⟩
  intro z hz
  obtain ⟨x,hx,hxz⟩ := hball (coordinates_lt o z hε hz) (equation_of_slice o z hz)
  refine ⟨x,hx,?_,?_,?_⟩
  · change o.parameter + (φ x).1 = z.parameter
    rw [hxz]; exact add_sub_cancel _ _
  · change o.coupling + (φ x).2.2 = z.coupling
    rw [hxz]; exact add_sub_cancel _ _
  · exact chart_tests o z (hφ x hx).1 (Filter.mem_of_superset (hO.mem_nhds hx) (fun y hy => (hφ y hy).2.1)) hxz (detect z)

end Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
