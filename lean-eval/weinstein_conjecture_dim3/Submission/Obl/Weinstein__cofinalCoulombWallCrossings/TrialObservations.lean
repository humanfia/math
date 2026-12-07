-- Adapted from this LOT tree, o070/x0183 at fb27250, TrialObservations.lean.
-- Adapted from this LOT tree, o060/9d078db at 9d078db, TrialObservations.lean.
-- Adapted from this LOT tree, o060/x0156 at 97ddc20, TrialObservations.lean.
import Submission.Obl.Weinstein__cofinalCoulombWallCrossings.TrialTemporal
import Submission.Obl.Weinstein__expandingSlabGainApproximation.SlabRows

/-! # The actual two-row defect of a finite temporal representative -/

noncomputable section
open Submission.Obl.Weinstein__markedCoulombGalerkinWindows
open Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric
open Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral
namespace Submission.Obl.Weinstein__cofinalCoulombWallCrossings.CoulombMetric

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.CoulombAction
  (referenceConfig reference_solves onSmooth scalarBlock formTest connectionForm connection_components)
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Lib.MonopoleActionArcs Submission.Lib.SpinorFrame
open Submission.Lib.ReebFlow (contMDiff_oneForm_apply)
open Set MeasureTheory MorseIndex SpectralBands HessianGradient Module
open Submission.Obl.Weinstein__perturbedRampUpperLimit
open Submission.Obl.Weinstein__expandingSlabGainApproximation
open scoped Manifold ContDiff RealInnerProductSpace
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.MorseIndex

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] [CompactSpace M] [BorelSpace M] [T2Space M] [I.Boundaryless]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c) (h : OneForm I (M := M))

local notation "D" => CoulombGrading.reference g
local notation "S" => onSmooth g scalarBlock
local notation "C" => spatialSpace D S
local notation "h₀" => And.left (reference_solves g h)
local notation "G" => GraphHilbert.testGraph (operator g h₀ 0 1)


local notation "X" => exactSpace D S


private theorem trajectory_curvature (n : ℕ) (d : ℝ → C n) (z : ℝ → X n) (t : ℝ) (p : M) (k : Fin 3) :
    g.frame.curl (fun y => (trajectoryField g h n d z (t,y)).1) p k =
      g.frame.curl (g.frame.components h) p k + g.frame.curl (fun y => (field g (d t).val y).1) p k := by
  have eqn : (fun y => (trajectoryField g h n d z (t,y)).1) =
      g.frame.components (h + (1:ℝ) • connectionForm g (d t).val) := by
    funext y i
    change g.frame.components h y i + (field g (d t).val y).1 i =
      g.frame.components h y i + 1*g.frame.components (connectionForm g (d t).val) y i
    rw [one_mul,connection_components]
  rw [eqn,curl_add_smul,one_mul,connection_components]

/-- The first two rows of the extended residual are exactly the spatial
residual minus the smooth temporal velocity, before undoing the unitary gauge. -/
theorem trajectory_defect_rows (n : ℕ) (ρ : ℝ → ℝ) (d : ℝ → C n) (z : ℝ → X n) (v : C n) (t : ℝ)
    (hz : z t = scalar (trialPhaseOperator g n (d t)) v)
    (dx : HasDerivAt d (-tangent (trialPhaseOperator g n (d t)) v) t) (p : M) :
    let F := trajectoryField g h n d z
    let V := field g (velocityDomain g n (d t) v) p
    let Y := sliceResidual g (u := referenceConfig g h) 0 (field g (d t).val) (ρ t) p
    (Extended.residual g h ρ F (t,p)).1 = (Y-V).1 ∧
      (Extended.residual g h ρ F (t,p)).2.1 = (Y-V).2.1 := by
  intro F V Y
  have sp := no_scalar g ((mem_spatialSpace D S n (d t).val).mp (d t).property).2.1
  have row := CoulombAction.spatial_residual_rows g h (d t).val sp (ρ t) p
  change Y = _ at row
  have vel := trajectory_velocity g h n d z v t hz dx p
  constructor
  · funext k
    have e := congrArg (fun w : Variation => w.1 k) vel
    change Extended.electric g.frame F (t,p) k = -V.1 k at e
    rw [row]
    change Extended.electric g.frame F (t,p) k + g.frame.curl (fun y => (F (t,y)).1) p k -
      moment k (field g (d t).val p).2.1/2 + ρ t*g.frame.components a p k - g.frame.curl (g.frame.components h) p k =
      (g.frame.curl _ p k - moment k (field g (d t).val p).2.1/2 + ρ t*g.frame.components a p k) - V.1 k
    rw [e,trajectory_curvature g h]
    ring
  · have e := congrArg (fun w : Variation => w.2.1) vel
    change TimePath.dt (fun z => (F z).2.1) (t,p) + (Complex.I*((F (t,p)).2.2:ℂ)) • (F (t,p)).2.1 = -V.2.1 at e
    rw [row]
    let B := fun y k => g.frame.components h y k+(field g (d t).val y).1 k
    let ψ := fun y => (field g (d t).val y).2.1
    change TimePath.dt (fun z => (F z).2.1) (t,p) + g.frame.dirac B ψ p +
      (Complex.I*((F (t,p)).2.2:ℂ)) • (F (t,p)).2.1 = g.frame.dirac B ψ p-V.2.1
    rw [add_right_comm,e]
    abel

private theorem spin_norm_sq (w : Spinor) : ‖w‖^2 ≤ ‖w.1‖^2+‖w.2‖^2 := by
  rw [Prod.norm_def]
  rcases le_total ‖w.1‖ ‖w.2‖ with le|le
  · rw [max_eq_right le]
    linarith only [sq_nonneg ‖w.1‖]
  · rw [max_eq_left le]
    linarith only [sq_nonneg ‖w.2‖]

/-- The frozen two-row defect on each time slice is bounded with constant one
by the physical Hilbert residual of the corrected Galerkin velocity. -/
theorem temporal_defect_bound (n : ℕ) (ρ : ℝ → ℝ) (d : ℝ → C n) (z : ℝ → X n) (v : C n) (t : ℝ)
    (hz : z t = scalar (trialPhaseOperator g n (d t)) v)
    (dx : HasDerivAt d (-tangent (trialPhaseOperator g n (d t)) v) t)
    (Q : Lorenz.Angle I M) (u : Cylinder I M) (eqn : Extended.gauged g Q u = trajectoryField g h n d z) :
    (∫ p, SlabApproximation.defect g h ρ u (t,p) ∂g.vol) ≤
      ‖monopoleResidual g h₀ 0 (G (d t).val,ρ t) - smoothAsLp g (velocityDomain g n (d t) v)‖^2 := by
  let W := velocityDomain g n (d t) v
  let y := monopoleResidual g h₀ 0 (G (d t).val,ρ t) - smoothAsLp g W
  have mass : ‖y‖^2 = ∫ p, ‖y p‖^2 ∂g.vol := by
    rw [← real_inner_self_eq_norm_sq,MeasureTheory.L2.inner_def]
    exact integral_congr_ae (.of_forall fun _ => real_inner_self_eq_norm_sq _)
  change _ ≤ ‖y‖^2
  rw [mass]
  apply integral_mono_of_nonneg (.of_forall fun p => SlabApproximation.defect_nonneg g h ρ u (t,p))
    ((memLp_two_iff_integrable_sq_norm (Lp.memLp y).aestronglyMeasurable).mp (Lp.memLp y))
  filter_upwards [Lp.coeFn_sub (monopoleResidual g h₀ 0 (G (d t).val,ρ t)) (smoothAsLp g W),
    monopoleResidual_test g h₀ 0 (d t).val (ρ t),smoothAsLp_ae g W] with p sub rs vs
  let Y := sliceResidual g (u := referenceConfig g h) 0 (field g (d t).val) (ρ t) p-field g W p
  have phy : y p = fiberEquiv Y := by
    change _ = fiberEquiv (_-_)
    rw [map_sub,← rs,← vs]
    exact sub
  obtain ⟨cm,cs,_⟩ := Extended.residual_gauged g Q u h ρ t p
  rw [eqn] at cm cs
  obtain ⟨em,es⟩ := trajectory_defect_rows g h n ρ d z v t hz dx p
  change _ = Y.1 at em
  change _ = Y.2.1 at es
  rw [es] at cs
  have mag (k : Fin 3) : SlabApproximation.magnetic g h ρ u (t,p) k = Y.1 k :=
    (cm k).symm.trans (congrFun em k)
  change (∑ k, (SlabApproximation.magnetic g h ρ u (t,p) k)^2) + ‖SlabApproximation.spinError g u (t,p)‖^2 ≤ ‖y p‖^2
  rw [phy,physical_norm_sq,fiberPair_self]
  simp_rw [mag]
  change _ + ‖u.spinVelocity (t,p) + g.frame.dirac _ _ p‖^2 ≤ _
  rw [← cs]
  linarith only [spin_norm_sq Y.2.1,sq_nonneg Y.2.2]

end Submission.Obl.Weinstein__cofinalCoulombWallCrossings.CoulombMetric
