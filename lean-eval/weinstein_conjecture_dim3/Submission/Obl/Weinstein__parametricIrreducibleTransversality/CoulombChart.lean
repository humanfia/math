import Submission.Obl.Weinstein__parametricIrreducibleTransversality.LinearSlice
import Submission.Obl.Weinstein__parametricIrreducibleTransversality.CompactRow

/-! # Projection charts for divergence-free representatives

The tangent calculation adapts the proof in o053, ProjectionChart.lean.
Pairing against a zero mode removes the scalar term throughout the chart.
-/

noncomputable section
namespace Submission.Obl.Weinstein__parametricIrreducibleTransversality.LinearSlice

open Submission.Obl.Weinstein__irreducibleSliceProjectionChart
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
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

variable [ConnectedSpace M]

private theorem chart_tests (o z : Point F) {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {φ : Z → Parameters × (SpaceAt o × ℝ)} {x : Z} (hx : ContDiffAt ℝ ω φ x)
    (he : ∀ᶠ y in 𝓝 x, ∃ b : SpaceAt o × ℝ,
      monopoleResidual g o.irreducible.1.1 o.coupling (φ y).2 =
        measuredForce g F (φ y).1 + scalarRow o b)
    (hc : φ x = coords o z)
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
        (coords o z).2.1 y.1) n = 0 from h₀,zero_add]
      have hcol : couplingColumn g y.2 = y.2 • couplingColumn g 1 := by
        rw [← map_smul, smul_eq_mul,mul_one]
      rw [hcol,real_inner_smul_left]
    have hcpl : η = (∫ x, ∑ j, g.frame.components a x j * (v x).1 j ∂g.vol) := couplingColumn_pair g m
    let ℓ : SectionL2 g →L[ℝ] ℝ := innerSL ℝ n
    have pair (u : SectionL2 g) : ℓ u = inner ℝ u n := real_inner_comm u n
    have hz (b : SpaceAt o × ℝ) : ℓ (scalarRow o b) = 0 := by
      rw [pair]
      exact scalarRow_orthogonal o b m (InfinitesimalGauge.kernel_scalar_zero g
        (zero_lt_one.trans z.above_one) z.irreducible.1 him hv)
    have he' : ∀ᶠ y in 𝓝 x, (ℓ ∘ monopoleResidual g o.irreducible.1.1 o.coupling) (φ y).2 =
        (ℓ.comp (measuredForce g F)) (φ y).1 := by
      filter_upwards [he] with y hy
      obtain ⟨b, hb⟩ := hy
      simp only [Function.comp_apply, hb, map_add, hz, add_zero, ContinuousLinearMap.comp_apply]
    obtain ⟨hπ,hρ⟩ := projection_tangent_tests (hx.differentiableAt (by simp))
      (ℓ.comp (measuredForce g F)) (ℓ.hasFDerivAt.comp _ hD) he' id η
      (fun y => (pair _).trans (ht y)) o.parameter o.coupling
    have kill (h : ∀ t, ℓ (measuredForce g F t) = 0) : v = 0 :=
      detect v hv fun t => (measuredForce_pair g F t m).symm.trans ((pair _).symm.trans (h t))
    exact ⟨fun h hη => kill (hπ h (hcpl.trans hη)),fun h => kill (hρ h)⟩
  exact ⟨fun hπ v hv => (test v hv).1 hπ, fun hρ v hv => (test v hv).2 hρ⟩

set_option maxHeartbeats 1000000 in
/-- A single parameter and coupling projection chart covers every smooth
divergence-free solution sufficiently close in graph norm. -/
theorem projection_chart (F : CurlFamily g)
    (detect : ∀ (z : Point F) (v : M → Variation), Eigen g z.coupling z.config 1 0 v →
      (∀ t : Parameters, (∫ x, ∑ j, (v x).1 j * F.force t x j ∂g.vol) = 0) → v = 0)
    (o : Point F) (ho : CoClosed o) :
    ∃ ε > 0, ∃ B : Chart, ∀ z : Point F, CoClosed z → dist (coords o z) 0 < ε →
      ∃ x ∈ B.source, B.parameter x = z.parameter ∧ B.coupling x = z.coupling ∧
        (Surjective (fderiv ℝ B.parameter x) → ParameterRegular g z.coupling z.config) ∧
        (Surjective (fderiv ℝ (fun y => (B.parameter y,B.coupling y)) x) → inGap g z.coupling z.config 1 0) := by
  let Q := measuredForce g F
  have hF := (hessian_fredholm g o.irreducible.1.1 o.coupling 1).1
  obtain ⟨A,hA⟩ := force_stabilizes g F o.irreducible.1 (detect o)
  have honto : Surjective ((parameterOperator g o.irreducible.1.1 o.coupling).coprod Q) := by
    intro y
    obtain ⟨⟨v, w⟩, hw⟩ := hA y
    exact ⟨(v,A w),hw⟩
  obtain ⟨d,O,φ,hO,hφ,hcov⟩ := chart_mod_compact
    (monopoleResidual_analytic g o.irreducible.1.1 o.coupling 0).contDiffAt
    (monopoleResidual_zero g o.irreducible.1.1 o.coupling)
    (monopoleResidual_derivative g o.irreducible.1.1 o.coupling).hasFDerivAt
    (fredholm_finite_extension hF (couplingColumn g)) Q honto (scalarRow o) (scalarRow_compact o)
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
  intro z hz hdist
  obtain ⟨x,hx,hxz⟩ := hball hdist (equation o z ho hz)
  refine ⟨x,hx,?_,?_,?_⟩
  · change o.parameter + (φ x).1 = z.parameter
    rw [hxz]; exact add_sub_cancel _ _
  · change o.coupling + (φ x).2.2 = z.coupling
    rw [hxz]; exact add_sub_cancel _ _
  · exact chart_tests o z (hφ x hx).1 (Filter.mem_of_superset (hO.mem_nhds hx) (fun y hy => (hφ y hy).2.1)) hxz (detect z)

end Submission.Obl.Weinstein__parametricIrreducibleTransversality.LinearSlice
