import Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.GraphBound
import Submission.Obl.Weinstein__spatialDefectActionApproximation.Limit

/-! A vanishing integrated defect gives a strongly convergent, normalized subsequence. -/

noncomputable section
set_option linter.unusedSectionVars false
namespace Submission.Obl.Weinstein__stationaryCoulombCutoffComparison

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Lib.CoulombTrialData Submission.Lib.SpinorFrame Submission.Lib.MonopoleCurve
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
open Submission.Obl.Weinstein__irreducibleActionHalfArcs.GaugeResidual
open Submission.Obl.Weinstein__stationaryWindowActionConcentration
open Submission.Obl.Weinstein__spatialDefectActionApproximation
open Submission.Obl.Weinstein__parametricIrreducibleTransversality (form_ext)
open CoulombAction EndpointGrade MeasureTheory Filter Set Function
open scoped ContDiff Manifold Topology ENNReal RealInnerProductSpace
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert GraphHilbert

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c) (h : OneForm I (M := M))

local instance : IsFiniteMeasure g.vol :=
  Submission.Obl.Weinstein__framedPrimitivePairing.framed_volume_finite g
local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

local notation "U" => referenceConfig g h
local notation "h₀" => And.left (reference_solves g h)
local notation "G" => GraphHilbert.testGraph (operator g h₀ 0 1)
local notation "L" => graphL4 g h₀ 0 1

/-- The graph state uses affine physical coordinates for the L⁴ coefficient distance. -/
theorem distance_states (r : ℝ) {u w : Configuration I M}
    (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor) (hw : ContMDiff I 𝓘(ℝ,Spinor) ∞ w.spinor) :
    coefficientDistance g hu r hw r = dist (L (G (state g h r hw))) (L (G (state g h r hu))) := by
  have d : ofSmooth g (displacement_smooth g hu hw (r := r) (s := r)) = state g h r hw - state g h r hu := by
    apply field_injective g
    funext x
    change displacement g r u r w x = field g (state g h r hw) x - field g (state g h r hu) x
    rw [state_field,state_field]
    exact Prod.ext (sub_sub_sub_cancel_right ..).symm (Prod.ext rfl (sub_zero _).symm)
  rw [dist_eq_norm,graphL4_test,graphL4_test,← map_sub,coefficientDistance,d]

theorem state_action (r : ℝ) {u : Configuration I M} (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor)
    (curv : IsExteriorDerivative I u.potential u.curvature) :
    graphCriticalValue g h r (G (state g h r hu)) = criticalValue g h r u := by
  apply graphCriticalValue_eq g h _ (fun _ => rfl) r u _ curv
  apply form_ext g.frame
  intro x j
  change g.frame.components u.potential x j = g.frame.components h x j +
    g.frame.components (connectionForm g (state g h r hu)) x j
  rw [connection_components]
  change g.frame.components u.potential x j = g.frame.components h x j + (field g (state g h r hu) x).1 j
  rw [state_field]
  exact (add_sub_cancel _ _).symm

/-- A nonzero limiting spinor excludes any subsequence of fixed configurations. -/
theorem eventual_isotropy {r : ℝ} (hr : 0 < r) {u : Configuration I M}
    (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor) (w : ℕ → Configuration I M)
    (hw : ∀ n, ContMDiff I 𝓘(ℝ,Spinor) ∞ (w n).spinor)
    (lim : Tendsto (fun n => coefficientDistance g hu r (hw n) r) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, (w n).spinor = 0 → u.spinor = 0 := by
  by_contra fail
  obtain ⟨φ,hm,bad⟩ := extraction_of_frequently_atTop (not_eventually.mp fail)
  have fixed (n) : (w (φ n)).spinor = 0 := by by_contra hn; exact bad n fun h => (hn h).elim
  have p := spinor_cap_of_limit g hr hu (w ∘ φ) (fun n => hw (φ n)) (K := 0)
    (fun n x => by simp [comp_apply,fixed,realPair]) (lim.comp hm.tendsto_atTop)
  apply bad 0
  intro _
  funext x
  have b := p x
  rw [realPair_self_eq_sq_norms] at b
  exact Prod.ext (norm_eq_zero.mp (by nlinarith only [b,sq_nonneg ‖(u.spinor x).2‖]))
    (norm_eq_zero.mp (by nlinarith only [b,sq_nonneg ‖(u.spinor x).1‖]))

variable [ConnectedSpace M] [Fact (Module.finrank ℝ E = 3)]

/-- One smooth solution simultaneously captures the normalized coefficients, action, and
isotropy of a subsequence. The raw graph radii and cutoffs can vary without any bound. -/
theorem trial_subsequence {r S : ℝ} (hr : 0 < r)
    {R δ : ℕ → ℝ} {k : ℕ → ℕ} {u : ℕ → Configuration I M} {z : ℕ → ℤ}
    (tr : ∀ n, StationaryTrial g h r S (R n) (δ n) (k n) (u n) (z n))
    (small : ∀ n, δ n ≤ 1) (shrinks : Tendsto δ atTop (𝓝 0)) :
    ∃ (w : Configuration I M) (sol : Solves g h r w) (φ : ℕ → ℕ), StrictMono φ ∧
      ∃ (q : ℕ → M → ℂ) (hq : ∀ n, ContMDiff I 𝓘(ℝ,ℂ) ∞ (q n)),
      (∀ n x, q n x * star (q n x) = 1) ∧
      ∃ sm : ∀ n, ContMDiff I 𝓘(ℝ,Spinor) ∞ (gaugeChange (hq n) (u (φ n))).spinor,
        Tendsto (fun n => coefficientDistance g sol.1 r (sm n) r) atTop (𝓝 0) ∧
        Tendsto (fun n => criticalValue g h r (u (φ n))) atTop (𝓝 (criticalValue g h r w)) ∧
        (∀ᶠ n in atTop, (u (φ n)).spinor = 0 → w.spinor = 0) := by
  obtain ⟨A,hA,normalize⟩ := normalize_trial g h r S
  choose q hq unit meas spin val div bound using fun n => normalize (tr n) (small n)
  choose K hm using meas
  let v (n : ℕ) := gaugeChange (hq n) (u n)
  let d (n : ℕ) := state g h r (hm n).smooth
  obtain ⟨B,graph⟩ := graph_bound_fourth g h hr.le S A
  have zero : Tendsto (fun n => monopoleResidual g h₀ 0 (G (d n),r-0)) atTop (𝓝 0) := by
    rw [sub_zero,tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero (fun _ => norm_nonneg _) (fun n => Real.le_sqrt_of_sq_le (residual_sq_le g h hr.le (hm n) (div n)))
    simpa only [mul_zero,Real.sqrt_zero] using (shrinks.const_mul (1+4*r)).sqrt
  obtain ⟨p,φ,m,lim,sol⟩ := bounded_residual_subsequence g (reference_solves g h) le_rfl hr
    (fun n => G (d n)) (R := B) (fun n => graph (hm n) (spin n) (small n) (div n) (bound n)) zero
  let w := sliceConfiguration g 0 U r (field_smooth g p)
  have spatial := spatial_of_graph_limit g h (d ∘ φ) (fun _ _ => rfl) lim
  have center : state g h r sol.1 = p := by
    apply field_injective g
    funext x
    change displacement g 0 U r w x = _
    rw [show w = sliceConfiguration g 0 U r (field_smooth g p) from rfl,displacement_sliceConfiguration g hr]
    exact Prod.ext rfl (Prod.ext rfl (spatial x).symm)
  have close : Tendsto (fun n => coefficientDistance g sol.1 r (hm (φ n)).smooth r) atTop (𝓝 0) := by
    simp_rw [distance_states g h,center]
    exact tendsto_iff_dist_tendsto_zero.mp (((L).continuous.tendsto _).comp lim)
  have action := ((continuous_graphCriticalValue g h).tendsto (r,G p)).comp
    ((tendsto_const_nhds (x := r)).prodMk_nhds lim)
  refine ⟨w,sol,φ,m,q ∘ φ,fun n => hq (φ n),fun n => unit (φ n),fun n => (hm (φ n)).smooth,close,?_,?_⟩
  · rw [← state_action g h r sol.1 sol.2.1,center]
    exact action.congr fun n => (state_action g h r (hm (φ n)).smooth (hm (φ n)).exterior).trans (val (φ n))
  · filter_upwards [eventual_isotropy g hr sol.1 (v ∘ φ) (fun n => (hm (φ n)).smooth) close] with n hn
    intro fixed
    apply hn
    funext x
    change q (φ n) x • (u (φ n)).spinor x = _
    simp [fixed]

end Submission.Obl.Weinstein__stationaryCoulombCutoffComparison
