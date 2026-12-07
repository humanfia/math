-- Adapted from this LOT tree, o070/x0171 at deb4397, MarkedOrigin.lean.
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.MarkedFamily

/-! The reference circle-fixed critical point in the scalar stabilization. -/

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

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [I.Boundaryless] {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c) (h : OneForm I (M := M))

local notation "C" => spatialSpace (CoulombGrading.reference g) (onSmooth g scalarBlock)
local notation "X" => fun n : ℕ => State (realModes g n) (complexModes g n)
local notation "Y" => fun n : ℕ => State (realModes g n + 1) (complexModes g n)
local notation "T" => fun n : ℕ => ℝ × Coeff (realModes g n) (complexModes g n)

set_option maxHeartbeats 1200000

def markedOrigin {n : ℕ} (hn : 2 ≤ n) (r : ℝ) : Y n :=
  (split (realModes g n) (complexModes g n)).symm (1,coordinates g n (fixedCenter g hn r))

theorem origin_split {n : ℕ} (hn : 2 ≤ n) (r : ℝ) :
    split (realModes g n) (complexModes g n) (markedOrigin g hn r) =
      (1,coordinates g n (fixedCenter g hn r)) := (split _ _).apply_symm_apply _

theorem origin_fixed {n : ℕ} (hn : 2 ≤ n) (r : ℝ) : (markedOrigin g hn r).2 = 0 := by
  have spin := (coordinates_fixed g n (fixedCenter g hn r)).mpr (fixedCenter_spinor g hn r)
  exact spin

theorem origin_data {n : ℕ} (hn : 2 ≤ n) {A R η : ℝ} (p : Transition A R η) (hA : 0 < A) (hR : 1 < R)
    (r μ : ℝ) (hμ : 0 < μ) (b : T n) (k : ℝ) :
    let x := markedOrigin g hn r
    let F := stabilized p (fun y => markBase g h n r b k y + μ*markHeight g n y) (markHeight g n)
    critical F x ∧ F x = physicalAction g h n (r,fixedCenter g hn r) + μ + k ∧
      ((referenceIndex g n : ℤ) - index F x) % 2 = 0 := by
  intro x F
  let d := fixedCenter g hn r
  let e := coordinates g n
  let y := e d
  let f := correctedMark g h n r μ b
  let f₀ := fun v => markBase g h n r b k v + μ*markHeight g n v
  let l := split (realModes g n) (complexModes g n)
  have hsplit : l x = (1,y) := origin_split g hn r
  have hy : markHeight g n y = 1 := by
    change trialHeight g n (e.symm (e d)) = 1
    rw [e.symm_apply_apply,fixedCenter_height]
  have hspin : y.2 = 0 := (coordinates_fixed g n d).mpr (fixedCenter_spinor g hn r)
  have fy : (y.1,0) = y := Prod.ext rfl hspin.symm
  have real : realColumn g n y.1 = d := realColumn_inverse g n d (fixedCenter_spinor g hn r)
  have mzero : SimultaneousMorse.correction b y = 0 := fy ▸ (SimultaneousMorse.fixed_data b y.1).1
  have hcrit : critical f y := fy ▸ (fixed_marked_iff g h hn r μ hμ b y.1).mpr real
  have par : ((referenceIndex g n : ℤ) - index f y) % 2 = 0 := fy ▸
    correctedMark_fixed_parity g h hn r μ hμ.le b y.1 real
  have val : f y = physicalAction g h n (r,d) + μ := by
    change physicalAction g h n (r,e.symm (e d)) + μ*markHeight g n y + SimultaneousMorse.correction b y = _
    rw [e.symm_apply_apply,mzero,hy,mul_one,add_zero]
  have herr : f₀ = fun v => f v+k := markBase_value g h n r μ b k
  have smooth : ContDiff ℝ ∞ f₀ := (markBase_smooth g h n r b k).add (contDiff_const.mul (markHeight_smooth g n))
  have hin : markHeight g n (l x).2 < R := by rwa [hsplit,hy]
  have hs : (l x).1 = 1 := congrArg Prod.fst hsplit
  have tests := marked_tests_add_const f k y
  have cin : critical F x ↔ critical f₀ (l x).2 := critical_inner p smooth (markHeight_smooth g n).continuous x hin hs
  have idx : index F x = index f₀ (l x).2 := (inner_index_regular p hA f₀ _ smooth (markHeight_smooth g n).continuous x hin hs).1
  rw [hsplit,herr] at cin idx
  refine ⟨cin.mpr (tests.1.mpr hcrit),?_,?_⟩
  · change f₀ (l x).2 + potential A (p.k (markHeight g n (l x).2)) (l x).1 = _
    rw [hsplit,herr,hy,p.inner_eq 1 hR.le,physical_value,add_zero]
    exact congrArg (· + k) val
  · rw [idx,tests.2.1]
    exact par

theorem markedOrigin_unique {n : ℕ} (hn : 2 ≤ n) (r μ : ℝ) (hμ : 0 < μ) (b : T n) (x : Y n)
    (hs : (split (realModes g n) (complexModes g n) x).1 = 1) (hz : x.2 = 0)
    (hc : critical (correctedMark g h n r μ b) (split (realModes g n) (complexModes g n) x).2) :
    x = markedOrigin g hn r := by
  let e := coordinates g n
  let l := split (realModes g n) (complexModes g n)
  let y := (l x).2
  have spin : y.2 = 0 := hz
  have eqn : y = (y.1,0) := Prod.ext rfl spin
  have cy : critical (correctedMark g h n r μ b) (y.1,0) := eqn ▸ hc
  have real := (fixed_marked_iff g h hn r μ hμ b y.1).mp cy
  have ident : y = e (fixedCenter g hn r) := by
    rw [← real]
    exact eqn.trans (realColumn_coordinates g n y.1).symm
  apply l.injective
  rw [show l (markedOrigin g hn r) = _ from origin_split g hn r]
  exact Prod.ext hs ident

end Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric
