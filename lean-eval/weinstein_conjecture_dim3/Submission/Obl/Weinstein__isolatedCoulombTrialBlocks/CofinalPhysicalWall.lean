import Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.CofinalWallInterior
import Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.WallPhysical
import Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.MeasuredAction

/-! # Physical native wall isolation with the calibrated equal-penalty action cost -/

noncomputable section
namespace Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.CoulombMetric

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.CoulombAction
  (reference_solves onSmooth scalarBlock onMeasured)
open Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow
open Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.Picard
open Submission.Obl.Weinstein__perturbedRampUpperLimit
open Submission.Obl.Weinstein__irreducibleActionHalfArcs.GraphRegularity
open CorrectedInterior SpatialFiberMaps Set Filter UniformSpace MorseIndex MeasureTheory
open scoped Gradient Manifold ContDiff Topology GraphHilbert VariationHilbert NNReal ENNReal RealInnerProductSpace
open scoped Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.MorseIndex

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [I.Boundaryless] [MeasurableSpace M]
  [BorelSpace M] {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c) (h : OneForm I (M := M))

local notation "D" => CoulombGrading.reference g
local notation "S" => onSmooth g scalarBlock
local notation "C" => spatialSpace D S
local notation "g₀" => And.left (reference_solves g (0 : OneForm I (M := M)))
local notation "K" => GraphHilbert.testGraph (operator g g₀ 0 1)
local notation "J" => graphValue g g₀ 0 1

variable {amp U κ : ℝ} (p : HarmonicWall.Transition amp U κ)

open CappedProfile HarmonicWall
local notation "Params" => unitInterval × unitInterval

/-- The field in the model coordinate pullback is exactly the field in a NativeWallTrace.
The spatial Morse error is compressed after the physical Coulomb metric. -/
def NativeWallTrace.ofField (r₀ : ℝ≥0) (Bnd ε : ℝ) (n : ℕ) (a b : Driver)
    (ha : a ∈ clockBox r₀) (hb : b ∈ clockBox r₀) (m : C n → ℝ) (small : SmallNativeVelocity g n Bnd ε (∇ m))
    (γ : ℝ → Lifted (C n)) (s : ℝ) (bound : ∀ t, ‖K (γ t).snd.val‖ ≤ Bnd)
    (strip : ∀ t, (γ t).fst ∈ Icc (-2:ℝ) 2)
    (ode : ∀ t, HasDerivAt γ (HarmonicWall.field p (trialPhaseOperator g n) (correctedGradient g h n m)
      (trialHeight g n) (harmonicGradient g n) (movedClock a b s t,γ t)) t) :
    NativeWallTrace g h p r₀ Bnd ε n where
  left := a
  right := b
  left_mem := ha
  right_mem := hb
  shift := s
  spatial t := (γ t).snd
  scalar t := (γ t).fst
  grad := ∇ m
  small := small
  graph_bound := bound
  strip := strip
  spatial_ode t := by
    let q := movedClock a b s t
    let x := (γ t).snd
    let extra := ((γ t).fst+2)*deriv p.k (trialHeight g n x)
    have comp := (downward_components p (trialPhaseOperator g n x) (trialHeight g n) (γ t)
      (correctedGradient g h n m (q,x)) (harmonicGradient g n x)).2
    apply ((WithLp.sndL 2 ℝ ℝ (C n)).hasFDerivAt.comp_hasDerivAt t (ode t)).congr_deriv
    apply comp.trans
    apply congrArg (fun y => -tangent (trialPhaseOperator g n x) y)
    change (_+_+q.2.2 • harmonicGradient g n x+∇ m x)+extra • harmonicGradient g n x =
      _+_+(q.2.2+extra) • harmonicGradient g n x+∇ m x
    rw [add_smul]
    abel
  scalar_ode t := ((WithLp.fstL 2 ℝ ℝ (C n)).hasFDerivAt.comp_hasDerivAt t (ode t)).congr_deriv
    (downward_components p (trialPhaseOperator g n (γ t).snd) (trialHeight g n) (γ t)
      (correctedGradient g h n m (movedClock a b s t,(γ t).snd)) (harmonicGradient g n (γ t).snd)).1

theorem mixedGraphAction_test (n : ℕ) (d : C n) (θ r : ℝ) :
    mixedGraphAction g h θ r (K d.val) = (1-θ)*physicalAction g 0 n (r,d)+θ*physicalAction g h n (r,d) := by
  unfold mixedGraphAction
  rw [referenceGraphChange_test]
  rfl

variable {Q₀ : Type*} [Fintype Q₀] (r : Q₀ → ℝ)

def squareCouplingBound : ℝ≥0 := ⟨1+width r,by linarith only [width_pos r]⟩

theorem square_clock_mem {L η : ℝ} (hL : 0 ≤ L) (hη : 0 ≤ η) (hη' : η ≤ 1) (i : Params) :
    CappedProfile.coefficients r L η i ∈ clockBox (squareCouplingBound r) := by
  have eqn := blend_coefficients r hL hη i i 0
  dsimp only at eqn
  rw [blend_diagonal] at eqn
  refine ⟨eqn.1,⟨?_,eqn.2.1.2⟩,eqn.2.2.1,eqn.2.2.2.trans hη'⟩
  exact (neg_nonpos.mpr (squareCouplingBound r).coe_nonneg).trans (zero_le_one.trans eqn.2.1.1)

/-- The physical action including the scalar potential, the Morse function and the
endpoint calibration, written in the native spectral coordinates. -/
def calibratedWallValue (n : ℕ) (L η : ℝ) (m : C n → ℝ) (i : Params) (x : Lifted (C n)) : ℝ :=
  liftedAction p (fun d => familyAction g h n (CappedProfile.coefficients r L η i) d+m d) (trialHeight g n) x +
    sampleOffset g h r i.2

theorem equal_penalty_difference (n : ℕ) (L η : ℝ) (m : C n → ℝ) (i j : Params) (eqn : i.1 = j.1) (x : Lifted (C n)) :
    calibratedWallValue g h p r n L η m j x - calibratedWallValue g h p r n L η m i x =
    (mixedGraphAction g h (interpolation j.2) (coupling r j.2) (K x.snd.val)+sampleOffset g h r j.2) -
    (mixedGraphAction g h (interpolation i.2) (coupling r i.2) (K x.snd.val)+sampleOffset g h r i.2) := by
  simp only [calibratedWallValue,liftedAction,familyAction,CappedProfile.coefficients,mixedGraphAction_test,eqn]
  abel

variable [ConnectedSpace M] [Fact (Module.finrank ℝ E = 3)]

set_option maxHeartbeats 900000 in
/-- On the actual native field the graph and the two wall faces are strict. The work
spread on all equal-penalty ramps is controlled by a common constant chosen first. -/
theorem cofinal_physical_wall_bounds :
    ∃ C₀ ≥ (1:ℝ), ∃ Δ : ℝ≥0, ∀ (L η amp U : ℝ), 0 ≤ L → 0 ≤ η → η ≤ 1 → 5 ≤ amp →
      ∃ κ₀ > (0:ℝ), ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∀ p : Transition amp U κ, ∃ B₀ ≥ (0:ℝ),
      ∀ Bnd : ℝ, B₀ ≤ Bnd → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∃ δ > (0:ℝ),
      ∀ (m : C n → ℝ), ContDiff ℝ ∞ m →
      (∀ v ∈ nativeGraphBall g n Bnd, ‖∇ m v‖ ≤ δ ∧ ‖fderiv ℝ (∇ m) v‖ ≤ δ) →
      ∀ (i j : Params) (γ : ℝ → Lifted (C n)),
      (∀ t, ‖windowGraph g n (γ t).snd‖ ≤ Bnd) → (∀ t, (γ t).fst ∈ Icc (-2:ℝ) 2) →
      (∀ t, HasDerivAt γ (HarmonicWall.field p (trialPhaseOperator g n) (correctedGradient g h n m)
        (trialHeight g n) (harmonicGradient g n) (blend (CappedProfile.coefficients r L η i) (CappedProfile.coefficients r L η j) t,γ t)) t) →
      ∀ t, ‖windowGraph g n (γ t).snd‖ < Bnd ∧ trialHeight g n (γ t).snd < p.outer+Δ ∧
        (γ t).fst ∈ Ioo (-2:ℝ) 2 ∧ (i.1 = j.1 → calibratedWallValue g h p r n L η m j (γ t) -
          calibratedWallValue g h p r n L η m i (γ t) < C₀) := by
  let r₀ := squareCouplingBound r
  obtain ⟨cap,hc,Δ,all⟩ := cofinal_native_wall_interior g h r₀
  obtain ⟨off,hoff⟩ := isCompact_univ.exists_bound_of_continuousOn (f := sampleOffset g h r)
    (continuous_sampleOffset g h r).continuousOn
  let cost := 2*(cap+|off|)+1
  refine ⟨cost,by dsimp [cost]; linarith [abs_nonneg off],Δ,?_⟩
  intro L η amp inner hL hη ηle hA
  obtain ⟨κ₀,hκ₀,wall⟩ := all amp inner hA
  refine ⟨κ₀,hκ₀,?_⟩
  intro κ pos kbound p
  obtain ⟨B₀,hB₀,trial⟩ := wall κ pos kbound p
  refine ⟨B₀,hB₀,?_⟩
  intro Bnd hB
  obtain ⟨n₀,steady⟩ := trial Bnd hB
  refine ⟨n₀,?_⟩
  intro n hn
  let ε := 1/((n:ℝ)+1)
  obtain ⟨δ,hδ,control⟩ := native_morse_tolerance g n Bnd ε (by dsimp [ε]; positivity)
    ((div_le_one (by positivity)).mpr (le_add_of_nonneg_left (Nat.cast_nonneg _)))
  refine ⟨δ,hδ,?_⟩
  intro m hm sm i j γ bd strip ode t
  have box (k : Params) := square_clock_mem r hL hη ηle k
  let w := NativeWallTrace.ofField g h p r₀ Bnd ε n _ _ (box i) (box j) m
    (control _ ((HarmonicWall.smooth_gradient hm).differentiable (by simp)) sm) γ 0 bd strip
    (fun t => by simpa only [movedClock,translatedStep,affineClock,ContinuousMap.coe_mk,add_zero,blend] using ode t)
  have est (k : Params) := steady n hn w t (interpolation k.2,coupling r k.2) ⟨(box k).1,(box k).2.1⟩
  have fieldBound (k : Params) : |mixedGraphAction g h (interpolation k.2) (coupling r k.2) (K (γ t).snd.val)| < cap := (est k).2.2.2
  refine ⟨(est i).1,?_,(est i).2.2.1,fun eqn => ?_⟩
  · have core : J (K (γ t).snd.val) = spatialInclusion D S (physicalEquiv g) n (γ t).snd := graphValue_test g g₀ 0 1 _
    rw [native_height_read,←core]
    exact (est i).2.1
  · rw [equal_penalty_difference g h p r n L η m i j eqn]
    have lo := (abs_lt.mp (fieldBound i)).1
    have hi := (abs_lt.mp (fieldBound j)).2
    have a₀ : |sampleOffset g h r i.2| ≤ |off| := (hoff _ (mem_univ _)).trans (le_abs_self _)
    have a₁ : |sampleOffset g h r j.2| ≤ |off| := (hoff _ (mem_univ _)).trans (le_abs_self _)
    dsimp only [cost]
    linarith only [lo,hi,(abs_le.mp a₀).1,(abs_le.mp a₁).2]

end Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.CoulombMetric
