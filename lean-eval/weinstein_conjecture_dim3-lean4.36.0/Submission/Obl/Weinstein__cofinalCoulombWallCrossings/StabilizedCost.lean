-- Adapted from this LOT tree, o074/x0186 at 7b8c284, StabilizedCost.lean.
-- Adapted from this LOT tree, o070 at 343d6cf, StabilizedCost.lean.
-- Adapted from this LOT tree, o063/x0159 at 622f532, WallNativeCost.lean.
import Submission.Obl.Weinstein__cofinalCoulombWallCrossings.StabilizedIsolation
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.WallDrivenAffine
import Submission.Obl.Weinstein__cofinalCoulombWallCrossings.AffineRampWork
import Submission.Obl.Weinstein__cofinalCoulombWallCrossings.WallLegBounds

/-! Physical work and isolation for the driven Coulomb wall. -/

open Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral

noncomputable section
open Submission.Obl.Weinstein__markedCoulombGalerkinWindows
open Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric
namespace Submission.Obl.Weinstein__cofinalCoulombWallCrossings.CoulombMetric

open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.CoulombAction (onSmooth scalarBlock)
open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Lib.FiniteMorseApproximation Submission.Lib.IsolatedRampIndex.FiniteIsolation
open CappedProfile Set MeasureTheory MorseIndex HarmonicWall
open scoped Manifold ContDiff Topology RealInnerProductSpace Gradient NNReal
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.MorseIndex

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] [CompactSpace M] [BorelSpace M] [T2Space M] [I.Boundaryless]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c) (h : OneForm I (M := M))
  {Q : Type*} [Fintype Q] (r : Q → ℝ) (hr : ∀ q, 1 ≤ r q) (L η : ℝ) (n : ℕ)
  {A R κ : ℝ} (p : Transition A R κ)
  (m : spatialSpace (CoulombGrading.reference g) (onSmooth g scalarBlock) n → ℝ)
  (hm : ContDiff ℝ ∞ m) {B : ℝ} (hB : 0 ≤ B)

local notation "C" => spatialSpace (CoulombGrading.reference g) (onSmooth g scalarBlock)
local notation "e" => wallCoordinates g n
local notation "U" => wallFamily g h r L η n p m hm hB
local notation "a₀" => coefficients r L η


local notation "offset" => sampleOffset g h r
local notation "A₀" => FlowCoordinates.action (wallBase g h r n p m) (wallHeight g η n) L

/-- Along the actual finite ramp the work rate is bounded by the difference
of its two endpoint actions evaluated at the same moving field. -/
theorem wall_rate (i j : Parameter) (s : ℝ) (x : Lifted (C n)) (t : ℝ) :
    let path := fun z => ((U).ramps.ramp i j).evolve () s z x
    ‖path t‖ ≤ B → ∃ d, HasDerivAt (fun z => blend (A₀ i (path z)) (A₀ j (path z)) z) d t ∧
      d ≤ deriv step t * (A₀ j (path t)-A₀ i (path t)) := by
  intro path bound
  simp_rw [wall_action_raw]
  let drive := blend (a₀ i) (a₀ j)
  let f := fun (q : Driver) (v : C n) => familyAction g h n q v + m v
  let b := (path t).snd
  let L₀ := trialPhaseOperator g n b
  let v := correctedGradient g h n m (drive t,b)
  let u := harmonicGradient g n b
  have ode : HasDerivAt path (-tangent (includePhysical.comp L₀)
      (liftedGradient p (trialHeight g n) (path t) v u)) t := by
    apply ((U).derivative i j s x t).congr_deriv
    change RegularizedFlow.cutoff B hB (path t) • _ = _
    rw [RegularizedFlow.cutoff_one hB bound,one_smul]
    rfl
  have sf : ContDiff ℝ ∞ (Function.uncurry f) := (smooth_familyAction g h n).add (hm.comp contDiff_snd)
  have hf : HasGradientAt (f (drive t)) v b :=
    correction_gradient (family_gradient g h n (drive t) b) (hm.differentiable (by simp) b)
  exact affine_rate p f (trialHeight g n) sf (smooth_trialHeight g n) drive (a₀ i) (a₀ j)
    (offset i.2) (offset j.2) (fun z v => by
      change familyAction g h n (blend (a₀ i) (a₀ j) z) v + m v = _
      rw [familyAction_blend]
      simp only [f,blend,smul_eq_mul]
      ring)
    ((blend_smooth (a₀ i) (a₀ j)).differentiable (by simp) t).hasDerivAt L₀ hf (gradient_trialHeight g n b) ode

/-- The correction and both harmonic terms cancel out of the equal-penalty
action spread, even for fields in the transition region. -/
theorem wall_spread (i j : Parameter) (same : i.1 = j.1) (x : Lifted (C n)) :
    A₀ j x - A₀ i x =
      (familyAction g h n (interpolation j.2,coupling r j.2,0) x.snd+offset j.2) -
      (familyAction g h n (interpolation i.2,coupling r i.2,0) x.snd+offset i.2) := by
  simp_rw [wall_action_raw]
  unfold liftedAction familyAction CappedProfile.coefficients
  rw [same]
  ring

theorem wall_down (hL : 0 ≤ L) (hη : 0 ≤ η) (i j : Parameter) (same : i.2 = j.2)
    (down : j.1 ≤ i.1) (x : Lifted (C n)) : A₀ j x ≤ A₀ i x := by
  unfold FlowCoordinates.action
  rw [same]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_right
  · apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right (show (j.1:ℝ) ≤ (i.1:ℝ) from down) 1) hL
  · exact mul_nonneg hη (HarmonicPenalty.height_pos _).le

variable (N : Set (Lifted (spatialSpace (CoulombGrading.reference g) (onSmooth g scalarBlock) n)))
  (good : Set unitInterval)
local notation "F" => stabilizedFamily g h r hr L η n p m hm hB N good

theorem wall_isolated_of_spread (hL : 0 ≤ L) (hη : 0 ≤ η)
    (rot : ∀ z : ℂ, ‖z‖ = 1 → ∀ x, m (trialRotation g n z x) = m x)
    (hc : IsCompact N) (inBall : ∀ x ∈ N, ‖x‖ ≤ B)
    (rotateN : ∀ z (hz : ‖z‖ = 1) x, x ∈ N → liftCircle (trialCircle g n z (unit_star hz)) x ∈ N)
    {w cost : ℝ} (win : (U).ramps.Window N w)
    (spread : ∀ i j : Parameter, i.1 = j.1 → ∀ (t : unitInterval) x,
      (∀ s, ((U).ramps.ramp i j).evolve () t s x ∈ N) →
        (familyAction g h n (interpolation j.2,coupling r j.2,0) x.snd + offset j.2) -
        (familyAction g h n (interpolation i.2,coupling r i.2,0) x.snd + offset i.2) < cost) :
    (F).Isolated L cost := by
  have cont : Continuous (Function.uncurry A₀) := by
    let base₀ := wallBase g h r n p m
    let H₀ := wallHeight g η n
    have cb := wall_base_continuous g h r n p m hm
    have ch : Continuous H₀ := continuous_const.mul ((smooth_trialHeight g n).continuous.comp
      (WithLp.sndL 2 ℝ ℝ (C n)).continuous)
    change Continuous (fun z : Parameter × Lifted (C n) => base₀ z.1.2 z.2 +
      Real.exp (L*((z.1.1:ℝ)-1))*H₀ z.2)
    apply (cb.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)).add
    fun_prop
  obtain ⟨T,hT,δ,hδ,budget⟩ := RampCoreBounds.leg_bounds (U).ramps A₀ hc cont
    (fun i j same t x inside => by
      rw [wall_spread g h r L η n p m i j same x]
      exact spread i j same t x inside)
    (wall_down g h r L η n p m hL hη)
    (fun i j s x t inc => wall_rate g h r L η n p m hm hB i j s x t (inBall _ inc))
  let T' := max w T
  have mono {i j : Parameter} {c : ℝ} (h : FlowCoordinates.work N (U).flow (U).ramps A₀ T i j c) :
      FlowCoordinates.work N (U).flow (U).ramps A₀ T' i j c :=
    fun s t hs ht => h s t (hs.trans (neg_le_neg (le_max_right ..)))
      ((add_le_add (le_refl 1) (le_max_right w T)).trans ht)
  apply stabilized_isolated g h r hr L η n p m hm hB N good hη hc inBall rot rotateN
    (hT.trans (le_max_right w T)) (fun i j => (win i j).mono (le_max_left w T)) hδ
  intro i j near
  obtain ⟨positive,zero⟩ := budget i j near
  exact ⟨mono positive,fun same down => mono (zero same down)⟩

end Submission.Obl.Weinstein__cofinalCoulombWallCrossings.CoulombMetric
