-- Adapted from this LOT tree, o070/x0171 at deb4397, MarkedWall.lean.
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.MarkedFixed
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.WallCritical

/-! Critical points of the normalized marked actions on the scalar stabilization. -/

noncomputable section
namespace Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric

open Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Lib.FiniteMorseApproximation
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.CoulombAction (onSmooth scalarBlock)
open MorseIndex InvariantMorse HarmonicWall StabilizedIndex
open scoped Manifold ContDiff
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.MorseIndex

theorem marked_tests_add_const {b c : ℕ} (f : State b c → ℝ) (k : ℝ) (x : State b c) :
    let F := fun y => f y + k
    (critical F x ↔ critical f x) ∧ index F x = index f x ∧ (regularOrbit F x ↔ regularOrbit f x) := by
  have d : fderiv ℝ (fun y => f y+k) = fderiv ℝ f := by funext y; simp only [fderiv_add_const]
  dsimp only
  simp [critical,index,regularOrbit,d]

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [I.Boundaryless] {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c) (h : OneForm I (M := M))

local notation "C" => spatialSpace (CoulombGrading.reference g) (onSmooth g scalarBlock)
local notation "X" => fun n : ℕ => State (realModes g n) (complexModes g n)
local notation "Y" => fun n : ℕ => State (realModes g n + 1) (complexModes g n)
local notation "T" => fun n : ℕ => ℝ × Coeff (realModes g n) (complexModes g n)

set_option maxHeartbeats 1200000

def markBase (n : ℕ) (r : ℝ) (b : T n) (k : ℝ) (y : X n) :=
  physicalAction g h n (r,(coordinates g n).symm y) + SimultaneousMorse.correction b y + k

def markHeight (n : ℕ) (y : X n) := trialHeight g n ((coordinates g n).symm y)

theorem markHeight_smooth (n : ℕ) : ContDiff ℝ ∞ (markHeight g n) := by
  have hh : ContDiff ℝ ∞ (trialHeight g n) :=
    HarmonicPenalty.smooth_height.comp (trialHarmonic g n).orthogonalProjectionOnto.contDiff
  exact hh.comp (coordinates g n).symm.contDiff

theorem markBase_smooth (n : ℕ) (r : ℝ) (b : T n) (k : ℝ) : ContDiff ℝ ∞ (markBase g h n r b k) := by
  have hm : ContDiff ℝ ∞ (SimultaneousMorse.correction b) :=
    SimultaneousMorse.smooth_correction.comp (contDiff_const.prodMk contDiff_id)
  exact (((smooth_physicalAction g h n).comp (contDiff_const.prodMk (coordinates g n).symm.contDiff)).add hm).add contDiff_const

theorem markBase_value (n : ℕ) (r μ : ℝ) (b : T n) (k : ℝ) :
    (fun y => markBase g h n r b k y + μ*markHeight g n y) =
      fun y => correctedMark g h n r μ b y + k := by
  funext y
  unfold markBase markHeight correctedMark markedAction
  ring

/-- Every low critical point in the slab projects to a physical corrected
critical point. Its index, phase regularity and the calibrated action survive
the change to the augmented finite circle representation. -/
theorem classify_mark {A R η μ₀ μ D V : ℝ} (p : Transition A R η) (hA : 0 < A)
    (hμ₀ : 0 < μ₀) (hμ : μ₀ ≤ μ) (n : ℕ) (r : ℝ) (b : T n) (k : ℝ) (x : Y n) :
    let y := (split (realModes g n) (complexModes g n) x).2
    let f := correctedMark g h n r μ b
    let F := stabilized p (fun v => markBase g h n r b k v + μ*markHeight g n v) (markHeight g n)
    (-2:ℝ) ≤ (split (realModes g n) (complexModes g n) x).1 →
    -D ≤ markBase g h n r b k y → V+D < μ₀*R → V+D < 4*A/3 → critical F x → F x ≤ V →
    markHeight g n y < R ∧ (split (realModes g n) (complexModes g n) x).1 = 1 ∧
      F x = f y + k ∧ critical f y ∧ index F x = index f y ∧ (regularOrbit f y → regularOrbit F x) := by
  intro y f F hs floor inner high hc low
  have hh : 0 ≤ markHeight g n y := Real.sqrt_nonneg _
  obtain ⟨hhR,h₁,value,crit,idx,reg⟩ := classify p hA hμ₀ hμ (markBase_smooth g h n r b k)
    (markHeight_smooth g n) x hh hs floor inner high hc low
  have eqn := markBase_value g h n r μ b k
  have v := congrFun eqn y
  obtain ⟨hcrit,hindex,hreg⟩ := marked_tests_add_const f k y
  change F x = markBase g h n r b k y + μ * markHeight g n y at value
  change critical (fun z => markBase g h n r b k z + μ*markHeight g n z) y at crit
  change index F x = index (fun z => markBase g h n r b k z + μ*markHeight g n z) y at idx
  change regularOrbit (fun z => markBase g h n r b k z + μ*markHeight g n z) y → regularOrbit F x at reg
  rw [eqn] at crit idx reg
  exact ⟨hhR,h₁,value.trans v,hcrit.mp crit,idx.trans hindex,fun h => reg (hreg.mpr h)⟩

end Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric
