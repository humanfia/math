import Submission.Obl.Weinstein__stationaryWindowActionConcentration.RawEstimates
import Submission.Obl.Weinstein__stationaryWindowActionConcentration.WindowGradeLimits

/-! # Limits of approximate actions at fixed degree -/

noncomputable section
namespace Submission.Obl.Weinstein__stationaryWindowActionConcentration

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.MonopoleCurve
open Submission.Lib.FloerStationaryApproximation Submission.Lib.FramedFloerTransport
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
open Submission.Obl.Weinstein__irreducibleActionHalfArcs.GaugeResidual
open MeasureTheory Filter Set CoulombAction EndpointGrade
open scoped ContDiff Manifold Topology NNReal ENNReal
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert GraphHilbert

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c) (h : OneForm I (M := M))

local notation "U" => referenceConfig g h
local notation "h₀" => And.left (reference_solves g h)
local notation "A" => operator g h₀ 0 1
local notation "G" => GraphHilbert.testGraph A

private theorem state_potential (r : ℝ) {u : Configuration I M} (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor) :
    u.potential = h + connectionForm g (state g h r hu) := by
  have row (x : M) (j : Fin 3) :
      g.frame.components (connectionForm g (state g h r hu)) x j =
      g.frame.components u.potential x j - g.frame.components h x j := by
    rw [connection_components]
    rfl
  ext x v
  rw [← g.frame.expand x v,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul,map_smul]
  apply congrArg (g.frame.covec j x v • ·)
  change g.frame.components u.potential x j =
    g.frame.components h x j + g.frame.components (connectionForm g (state g h r hu)) x j
  rw [row]
  abel

local instance : Fact (1 ≤ (4:ℝ≥0∞)) := ⟨by norm_num⟩
local instance : IsFiniteMeasure g.vol := Submission.Obl.Weinstein__framedPrimitivePairing.framed_volume_finite g

/-- Strong convergence of the reference graph implies the L⁴ convergence used by
the endpoint index comparison, even when the limit has a nontrivial kernel. -/
private theorem coefficient_limit {r : ℝ} (hr : 0 < r) (w : ℕ → Configuration I M)
    (hw : ∀ n, ContMDiff I 𝓘(ℝ,Spinor) ∞ (w n).spinor) (v : Domain g)
    (hv : ∀ x, (field g v x).2.2 = 0)
    (lim : Tendsto (fun n => G (state g h r (hw n))) atTop (𝓝 (G v)))
    (hs : ContMDiff I 𝓘(ℝ, Spinor) ∞ (sliceConfiguration g 0 U r (field_smooth g v)).spinor) :
    Tendsto (fun n => coefficientDistance g hs r (hw n) r) atTop (𝓝 0) := by
  let u := sliceConfiguration g 0 U r (field_smooth g v)
  let d := fun n => state g h r (hw n)
  let L := graphL4 g h₀ 0 1
  have hc := (L.continuous.tendsto _).comp lim
  have diff (n) : ofSmooth g (displacement_smooth g hs (hw n) (r := r) (s := r)) = d n-v := by
    apply field_injective g
    funext x
    have H : displacement g 0 U r u x = field g v x := by
      rw [displacement_sliceConfiguration g hr]
      exact Prod.ext rfl (Prod.ext rfl (hv x).symm)
    change displacement g r u r (w n) x = displacement g 0 U r (w n) x - field g v x
    rw [← H]
    exact Prod.ext (sub_sub_sub_cancel_right ..).symm (Prod.ext (sub_sub_sub_cancel_right ..).symm (sub_zero _).symm)
  apply (tendsto_iff_norm_sub_tendsto_zero.mp hc).congr'
  filter_upwards with n
  change ‖L (G (d n)) - L (G v)‖ = ‖smoothAsL4 g _‖
  rw [diff,map_sub,show L (G (d n)) = _ from graphL4_test g h₀ 0 1 (d n),
    show L (G v) = _ from graphL4_test g h₀ 0 1 v]

variable [ConnectedSpace M] [Fact (Module.finrank ℝ E = 3)]

/-- Every sequence at a vanishing defect has a subsequence of actions tending
to an exact critical value in the prescribed grading. -/
theorem critical_value_subsequence {r K : ℝ} (hr : 0 < r) {d e : ℤ} (he : e = 1 ∨ e = -1)
    (hm : ReducibleMargin g h r e (e*d))
    (hreg : ∀ u, Solves g h r u → u.spinor ≠ 0 → inGap g r u 1 0)
    (δ v : ℕ → ℝ) (hδ : ∀ n, δ n ∈ Icc (0:ℝ) 1) (ht : Tendsto δ atTop (𝓝 0))
    (hv : ∀ n, v n ∈ approximateValues g h r d K (δ n)) :
    ∃ (b : ℝ) (φ : ℕ → ℕ), b ∈ criticalValues g h r d ∧ StrictMono φ ∧ Tendsto (v ∘ φ) atTop (𝓝 b) := by
  obtain ⟨L,reps⟩ := coulomb_representatives g h r K
  choose w sol grade action div bounds using fun n => reps (δ n) (v n) d (hδ n).2 (hv n)
  let y := fun n => state g h r (sol n).smooth
  obtain ⟨C,hC,res⟩ := residual_bound g h hr.le
  have hres : Tendsto (fun n => monopoleResidual g h₀ 0 (G (y n),r-0)) atTop (𝓝 0) := by
    rw [sub_zero,tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => res (sol n) (hδ n).1 (div n))
      (by simpa only [mul_zero] using ht.const_mul C)
  obtain ⟨R,bound⟩ := state_graph_bound g h (K := K) hr.le L
  obtain ⟨z,φ,hφ,lim,hsol⟩ := bounded_residual_subsequence g (reference_solves g h) le_rfl hr
    (fun n => G (y n)) (R := R) (fun n => bound (sol n) (hδ n).1 (hδ n).2 (div n) (bounds n)) hres
  let u := sliceConfiguration g 0 U r (field_smooth g z)
  have sp (n x) : (field g (y (φ n)) x).2.2 = 0 := rfl
  have spatial := spatial_of_graph_limit g h (y ∘ φ) sp lim
  have hc := coefficient_limit g h hr (w ∘ φ) (fun n => (sol (φ n)).smooth) z spatial lim hsol.1
  have hin := critical_of_L4_limit g h r he hm hreg hsol (w ∘ φ) (fun n => (sol (φ n)).smooth)
    hc (ht.comp hφ.tendsto_atTop) (.of_forall fun n => (grade (φ n)).cert)
  refine ⟨criticalValue g h r u,φ,hin,hφ,?_⟩
  have val (n) := graphCriticalValue_eq g h (y (φ n)) (sp n) r (w (φ n))
    (state_potential g h r (sol (φ n)).smooth) (sol (φ n)).exterior
  have vu := graphCriticalValue_eq g h z spatial r u rfl (frameExterior_derivative _ _)
  have ht' := ((continuous_graphCriticalValue g h).tendsto (r,G z)).comp
    ((tendsto_const_nhds (x := r)).prodMk_nhds lim)
  rw [← vu]
  exact ht'.congr (fun n => (val n).trans (action (φ n)).symm)

theorem concentration {r K η : ℝ} {d e : ℤ} (hr : 0 < r) (he : e = 1 ∨ e = -1)
    (hm : ReducibleMargin g h r e (e*d))
    (hreg : ∀ u, Solves g h r u → u.spinor ≠ 0 → inGap g r u 1 0) (hη : 0 < η) :
    ∃ δ > 0, approximateValues g h r d K δ ⊆ Metric.thickening η (criticalValues g h r d) := by
  classical
  by_contra fail
  let δ (n : ℕ) : ℝ := 1/(n+1:ℝ)
  have pos (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  have bad (n : ℕ) : ∃ x ∈ approximateValues g h r d K (δ n), x ∉ Metric.thickening η (criticalValues g h r d) := by
    apply Set.not_subset.mp
    exact fun hs => fail ⟨δ n,pos n,hs⟩
  choose v hv outside using bad
  have leone (n : ℕ) : δ n ≤ 1 := (div_le_one (by positivity)).mpr (le_add_of_nonneg_left (Nat.cast_nonneg n))
  obtain ⟨b,φ,hb,_,lim⟩ := critical_value_subsequence g h hr he hm hreg δ v
    (fun n => ⟨(pos n).le,leone n⟩) tendsto_one_div_add_atTop_nhds_zero_nat hv
  obtain ⟨n,hn⟩ := (lim.eventually (Metric.ball_mem_nhds b hη)).exists
  exact outside (φ n) (Metric.mem_thickening_iff.mpr ⟨b,hb,hn⟩)

end Submission.Obl.Weinstein__stationaryWindowActionConcentration
