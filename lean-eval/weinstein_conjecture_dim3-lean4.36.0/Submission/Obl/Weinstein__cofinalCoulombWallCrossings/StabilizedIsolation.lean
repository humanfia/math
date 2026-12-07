-- Adapted from this LOT tree, o074/x0186 at 7b8c284, StabilizedIsolation.lean.
-- Adapted from this LOT tree, o070 at 343d6cf, StabilizedIsolation.lean.
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.WallFamilyRotation
import Submission.Obl.Weinstein__cofinalCoulombWallCrossings.WallLegBounds

/-! Isolation of the augmented family from the physical collar and work bounds. -/

open Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral

noncomputable section
open Submission.Obl.Weinstein__markedCoulombGalerkinWindows
open Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric
namespace Submission.Obl.Weinstein__cofinalCoulombWallCrossings.CoulombMetric

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Lib.FiniteMorseApproximation Submission.Lib.IsolatedRampIndex.FiniteIsolation
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.CoulombAction (onSmooth scalarBlock)
open MorseIndex CappedProfile HarmonicWall StabilizedIndex Set
open scoped Manifold ContDiff Gradient
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.MorseIndex

set_option maxHeartbeats 1400000

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [I.Boundaryless] {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c) (h : OneForm I (M := M))
  {Q : Type*} [Fintype Q] (r : Q → ℝ) (hr : ∀ q, 1 ≤ r q) (L η : ℝ) (n : ℕ)

local notation "C" => spatialSpace (CoulombGrading.reference g) (onSmooth g scalarBlock)
local notation "e" => coordinates g n
local notation "w" => wallCoordinates g n
local notation "Ht" => trialHeight g n

variable {A R κ : ℝ} (p : Transition A R κ) (m : spatialSpace (CoulombGrading.reference g) (onSmooth g scalarBlock) n → ℝ) (hm : ContDiff ℝ ∞ m)
  {B : ℝ} (hB : 0 ≤ B) (N : Set (Lifted (spatialSpace (CoulombGrading.reference g) (onSmooth g scalarBlock) n))) (good : Set unitInterval)

local notation "U" => wallFamily g h r L η n p m hm hB
local notation "a₀" => CappedProfile.coefficients r L η
local notation "A₀" => FlowCoordinates.action (wallBase g h r n p m) (wallHeight g η n) L
local notation "P" => stabilizedFamily g h r hr L η n p m hm hB N good

theorem wall_action_raw (i : Parameter) :
    A₀ i = fun x => liftedAction p (fun d => familyAction g h n (a₀ i) d + m d) Ht x +
      sampleOffset g h r i.2 := by
  funext x
  unfold FlowCoordinates.action wallBase wallHeight liftedAction familyAction CappedProfile.coefficients
  ring

include hm in
theorem wall_base_continuous : Continuous (Function.uncurry (wallBase g h r n p m)) := by
  let T := WithLp.sndL 2 ℝ ℝ (C n)
  let S := WithLp.fstL 2 ℝ ℝ (C n)
  let q (j : unitInterval) : Driver := (interpolation j,coupling r j,0)
  have cq : Continuous q := by unfold q interpolation coupling; fun_prop
  have c₁ := (smooth_familyAction g h n).continuous.comp
    ((cq.comp continuous_fst).prodMk (T.continuous.comp continuous_snd))
  have c₂ : Continuous (fun z : unitInterval × Lifted (C n) => m (T z.2)) := hm.continuous.comp (T.continuous.comp continuous_snd)
  have c₃ : Continuous (fun z : unitInterval × Lifted (C n) => sampleOffset g h r z.1) := (continuous_sampleOffset g h r).comp continuous_fst
  have ck := p.smooth.continuous
  have ch := (smooth_trialHeight g n).continuous
  have cs : Continuous (fun z : unitInterval × Lifted (C n) => S z.2) := S.continuous.comp continuous_snd
  apply ((c₁.add c₂).add c₃).add
  change Continuous (fun z : unitInterval × Lifted (C n) => potential A (p.k (Ht (T z.2))) (S z.2))
  unfold potential
  fun_prop

include hm in
theorem wall_base_smooth (j : unitInterval) : ContDiff ℝ ∞ (wallBase g h r n p m j) := by
  let T := WithLp.sndL 2 ℝ ℝ (C n)
  let S := WithLp.fstL 2 ℝ ℝ (C n)
  have hv := (smooth_familyAction g h n).comp
    (contDiff_const (c := (interpolation j,coupling r j,(0:ℝ))) |>.prodMk T.contDiff)
  apply ((hv.add (hm.comp T.contDiff)).add contDiff_const).add
  have ch := smooth_trialHeight g n
  have ck := p.smooth
  change ContDiff ℝ ∞ (fun x => potential A (p.k (Ht (T x))) (S x))
  unfold potential
  fun_prop

theorem stabilized_isolated {cost T ξ : ℝ} (hη : 0 ≤ η) (compact : IsCompact N)
    (bounded : ∀ x ∈ N, ‖x‖ ≤ B)
    (mi : ∀ z : ℂ, ‖z‖ = 1 → ∀ d, m (trialRotation g n z d) = m d)
    (invariant : ∀ z (hz : ‖z‖ = 1) x, x ∈ N → liftCircle (trialCircle g n z (unit_star hz)) x ∈ N)
    (hT : 0 ≤ T) (window : (U).ramps.Window N T) (hξ : 0 < ξ)
    (work : ∀ i j : Parameter, |(i.1:ℝ)-(j.1:ℝ)| < ξ →
      FlowCoordinates.work N (U).flow (U).ramps A₀ T i j cost ∧
      (i.2 = j.2 → j.1 ≤ i.1 → FlowCoordinates.work N (U).flow (U).ramps A₀ T i j 0)) :
    (P).Isolated L cost := by
  refine FlowCoordinates.isolated w (referenceIndex g n) (sampleTime r hr) _ _ N (U).flow (U).ramps good L cost
    (fun z hz => liftCircle (trialCircle g n z (unit_star hz))) (wallCoordinates_rotate g n)
    compact invariant (wall_base_continuous g h r n p m hm) (wall_base_smooth g h r n p m hm)
    ?_ ?_ ?_ ?_ (fun i j s t z hz x => wall_ramp_rotation g h r L η n p m hm hB mi i j s t z hz x)
    ?_ hT window hξ work
  · intro j z hz x
    let J := trialCircle g n z (unit_star hz)
    change familyAction g h n _ (J x.snd) + m (J x.snd) + _ + potential A (p.k (Ht (J x.snd))) x.fst =
      familyAction g h n _ x.snd + m x.snd + _ + potential A (p.k (Ht x.snd)) x.fst
    rw [familyAction_rotate g h n z (unit_star hz),show m (J x.snd) = _ from mi z hz x.snd,
      trialHeight_rotate g n z (unit_star hz)]
  · exact fun x => mul_nonneg hη (Real.sqrt_nonneg _)
  · exact contDiff_const.mul ((smooth_trialHeight g n).comp (WithLp.sndL 2 ℝ ℝ (C n)).contDiff)
  · intro z hz x
    exact congrArg (η * ·) (trialHeight_rotate g n z (unit_star hz) x.snd)
  · intro i x
    rw [wall_action_raw]
    obtain ⟨rest,descent⟩ := wall_autonomous g h r L η n p m hm hB i x
    simp only [fderiv_add_const,add_le_add_iff_right,add_left_inj]
    exact ⟨rest,fun t ht inc => descent t ht (fun s hs => bounded _ (inc s hs))⟩

end Submission.Obl.Weinstein__cofinalCoulombWallCrossings.CoulombMetric
