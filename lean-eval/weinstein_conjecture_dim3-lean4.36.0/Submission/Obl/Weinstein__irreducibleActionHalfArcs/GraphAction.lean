-- Adapted from this LOT tree, o027/x0053 at e231066, GraphAction.lean.
import Submission.Obl.Weinstein__irreducibleActionHalfArcs.GraphDegree

/-! # Critical values and their derivatives on the completed physical graph -/

noncomputable section

namespace Submission.Obl.Weinstein__irreducibleActionHalfArcs

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.MonopoleCurve
open Submission.Lib.MonopoleActionArcs (oneRow)
open Submission.Lib.MonopoleLpAction (potential)
open Submission.Lib.FramedExterior (isExteriorDerivative_frame)
open Submission.Obl.Weinstein__hessianSpectralWindows VariationHilbert
open MeasureTheory Filter Set
open scoped ContDiff Manifold Topology ENNReal NNReal VariationHilbert GraphHilbert Submission.Lib.MonopoleLpAction

local instance : ENNReal.HolderTriple 4 4 2 := by
  constructor
  have h : (4 : ℝ≥0)⁻¹ + 4⁻¹ = 2⁻¹ := by norm_num
  simpa only [ENNReal.coe_add, ENNReal.coe_inv (show (4:ℝ≥0) ≠ 0 by norm_num),
    ENNReal.coe_inv (show (2:ℝ≥0) ≠ 0 by norm_num), ENNReal.coe_ofNat]
    using congrArg (fun n : ℝ≥0 => (n : ℝ≥0∞)) h

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

local instance : IsFiniteMeasure g.vol := framed_volume_finite g

private def rowL2 (j : Fin 3) : Lp HessianCoefficient 4 g.vol →L[ℝ] Lp ℝ 2 g.vol :=
  let row := (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) Spinor)
  let one := ContinuousMap.toLp 4 g.vol ℝ (1 : C(M,ℝ))
  (((ContinuousLinearMap.mul ℝ ℝ).holderL g.vol 4 4 2) one).comp (row.compLpL 4 g.vol)

private def spinL4 : Lp HessianCoefficient 4 g.vol →L[ℝ] Lp Spinor 4 g.vol :=
  (Real.sqrt 2)⁻¹ • (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) Spinor).compLpL 4 g.vol

omit [FiniteDimensional ℝ E] [T2Space M] [I.Boundaryless] in
private theorem rowL2_endpoint (s : ℝ) {w : Configuration I M}
    (hw : ContMDiff I 𝓘(ℝ,Spinor) ∞ w.spinor) (j : Fin 3) :
    rowL2 g j (endpointL4 g s hw) = potential g w.potential j := by
  let row := (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) Spinor)
  let one := ContinuousMap.toLp 4 g.vol ℝ (1 : C(M,ℝ))
  let z := endpointL4 g s hw
  apply Lp.ext
  filter_upwards [(ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 2) one (row.compLpL 4 g.vol z),
    row.coeFn_compLpL z, ContinuousMap.coeFn_toLp (p := 4) (𝕜 := ℝ) g.vol (1 : C(M,ℝ)),
    endpointL4_ae g s hw, ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) g.vol (oneRow g w.potential j)]
    with x hm hr ho hz hb
  change rowL2 g j z x = one x * (row.compLpL 4 g.vol z x) at hm
  change one x = 1 at ho
  change z x = _ at hz
  change potential g w.potential j x = g.frame.components w.potential x j at hb
  change rowL2 g j z x = _
  rw [hm, hr, ho, hz, one_mul, hb]
  change (1 : ℝ) • g.frame.components w.potential x j = _
  rw [one_smul]

omit [FiniteDimensional ℝ E] [T2Space M] [I.Boundaryless] in
private theorem spinL4_endpoint (s : ℝ) {w : Configuration I M} (hw : ContMDiff I 𝓘(ℝ,Spinor) ∞ w.spinor) :
    (fun x => spinL4 g (endpointL4 g s hw) x) =ᵐ[g.vol] fun x => Real.sqrt s • w.spinor x := by
  let z := endpointL4 g s hw
  let S := (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) Spinor)
  filter_upwards [Lp.coeFn_smul (Real.sqrt 2)⁻¹ (S.compLpL 4 g.vol z),
    S.coeFn_compLpL z, endpointL4_ae g s hw] with x h₁ h₂ h₃
  change spinL4 g z x = (Real.sqrt 2)⁻¹ • (S.compLpL 4 g.vol z x) at h₁
  change z x = _ at h₃
  change spinL4 g z x = _
  rw [h₁, h₂, h₃]
  change (Real.sqrt 2)⁻¹ • ((1*Real.sqrt (2*s)) • w.spinor x) = _
  rw [one_mul, Real.sqrt_mul (by norm_num), smul_smul, inv_mul_cancel_left₀ (by positivity)]

omit [I.Boundaryless] in
/-- Analytic dependence of the physical endpoint coefficients in L⁴ suffices
for analytic energy and critical value and the first-variation formula. -/
theorem observations_of_analytic_coefficients {h : OneForm I (M := M)} {ρ : ℝ → ℝ}
    {w : ℝ → Configuration I M} {y : ℝ} (hρ : AnalyticAt ℝ ρ y) (hy : 0 < ρ y)
    {Z : ℝ → Lp HessianCoefficient 4 g.vol} (hZ : AnalyticAt ℝ Z y)
    (hfields : ∀ᶠ t in 𝓝 y, ∃ ht : Solves g h (ρ t) (w t), Z t = endpointL4 g (ρ t) ht.1) :
    AnalyticAt ℝ (fun t => energy g 0 (w t)) y ∧ AnalyticAt ℝ (fun t => criticalValue g h (ρ t) (w t)) y ∧
    HasDerivAt (fun t => criticalValue g h (ρ t) (w t)) (-(energy g 0 (w y)) * deriv ρ y / 2) y := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let S (t : ℝ) := spinL4 g (Z t)
  have hS : AnalyticAt ℝ S y := ((spinL4 g).analyticAt _).comp hZ
  have hB (j : Fin 3) : AnalyticAt ℝ (fun t => potential g (w t).potential j) y := by
    apply (((rowL2 g j).analyticAt _).comp hZ).congr
    filter_upwards [hfields] with t ⟨ht, he⟩
    exact (congrArg (rowL2 g j) he).trans (rowL2_endpoint g (ρ t) ht.1 j)
  have hrep : ∀ᶠ t in 𝓝 y, Solves g h (ρ t) (w t) ∧
      (fun x => S t x) =ᵐ[g.vol] fun x => Real.sqrt (ρ t) • (w t).spinor x := by
    filter_upwards [hfields] with t ⟨ht, he⟩
    exact ⟨ht, by simpa only [S, he] using spinL4_endpoint g (ρ t) ht.1⟩
  obtain ⟨hE,hV⟩ := Submission.Lib.MonopoleLpAction.analytic_energy_action g hρ hy hB S hS hrep
  exact ⟨hE,hV, Submission.Lib.MonopoleLpAction.hasDerivAt_criticalValue g
    (fun hP hQ => Submission.Obl.Weinstein__framedPrimitivePairing.framed_stokes g hP hQ)
    (framed_integral_divergence g) (isExteriorDerivative_frame g.frame a) hρ hy hB S hS hrep⟩

/-- The smooth solutions representing an analytic graph curve have analytic
observations and satisfy stationarity along the coupling projection. -/
theorem observations_on_graph_curve {h : OneForm I (M := M)} {r : ℝ} {u : Configuration I M}
    (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor) {γ : ℝ → GraphHilbert.Space (operator g hu r 1)}
    {ρ : ℝ → ℝ} {w : ℝ → Configuration I M} {y : ℝ} (hγ : AnalyticAt ℝ γ y)
    (hρ : AnalyticAt ℝ ρ y) (hy : 0 < ρ y)
    (hrep : ∀ᶠ t in 𝓝 y, ∃ ht : Solves g h (ρ t) (w t), γ t = testDisplacement g hu r (ρ t) ht.1) :
    AnalyticAt ℝ (fun t => energy g 0 (w t)) y ∧ AnalyticAt ℝ (fun t => criticalValue g h (ρ t) (w t)) y ∧
    HasDerivAt (fun t => criticalValue g h (ρ t) (w t)) (-(energy g 0 (w y)) * deriv ρ y / 2) y := by
  let Z (t : ℝ) := endpointL4 g r hu + graphCoefficients g hu r (γ t)
  have hZ : AnalyticAt ℝ Z y := analyticAt_const.add (((graphCoefficients g hu r).analyticAt _).comp hγ)
  apply observations_of_analytic_coefficients g hρ hy hZ
  filter_upwards [hrep] with t ⟨ht, he⟩
  exact ⟨ht, by change endpointL4 g r hu + graphCoefficients g hu r (γ t) = _
                rw [he, graphCoefficients_test]⟩

end Submission.Obl.Weinstein__irreducibleActionHalfArcs
