-- Adapted from this LOT tree, o070/x0183 at fb27250, MeasuredReconstruction.lean.
-- Adapted from this LOT tree, o060/b5c2657 at b5c2657, MeasuredReconstruction.lean.
-- Adapted from this LOT tree, o060/x0156 at b69b38a, MeasuredReconstruction.lean.
import Submission.Obl.Weinstein__cofinalCoulombWallCrossings.TrialTemporal

/-! # Reconstructing the physical cylinder from its spatial and exact measured coordinates -/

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
  (referenceConfig reference_solves onSmooth onMeasured onMeasured_smooth scalarBlock)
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

open Filter
open scoped Topology
local notation "Q₀" => onMeasured g scalarBlock

private def backgroundSection : Domain g :=
  ofSmooth g (v := fun p => (g.frame.components h p,(0:Spinor),(0:ℝ)))
    ((contMDiff_pi_module_iff.mpr fun j => contMDiff_oneForm_apply h (g.frame.vec j)).prodMk_space
      (contMDiff_const.prodMk_space contMDiff_const))

private def combinedSection (u v : Domain g) : Domain g := backgroundSection g h + (u-S u) + S v

omit [FiniteDimensional ℝ E] [CompactSpace M] [BorelSpace M] [T2Space M] [I.Boundaryless] in
private theorem combined_point (u v : Domain g) (x : M) :
    field g (combinedSection g h u v) x =
      (g.frame.components h x + (field g u x).1,(field g u x).2.1,(field g v x).2.2) := by
  simp only [combinedSection,map_add,map_sub,Pi.add_apply,Pi.sub_apply]
  change (g.frame.components h x,(0:Spinor),(0:ℝ)) +
      (field g u x - ((0:Fin 3 → ℝ),(0:Spinor),(field g u x).2.2)) +
      ((0:Fin 3 → ℝ),(0:Spinor),(field g v x).2.2) = _
  ext <;> simp

/-- A fixed affine map recovers the whole physical field from a spatial coordinate
and the signed exact column giving the scalar potential. -/
def reconstructed (u z : SectionL2 g) : SectionL2 g :=
  smoothAsLp g (backgroundSection g h) + (u-Q₀ u) + Q₀ (measuredPrimitive g z)

private theorem reconstructed_core (u v : Domain g) (z : SectionL2 g)
    (hz : measuredPrimitive g z = smoothAsLp g v) :
    reconstructed g h (smoothAsLp g u) z = smoothAsLp g (combinedSection g h u v) := by
  simp only [reconstructed,combinedSection,hz,onMeasured_smooth,map_add,map_sub]

theorem trajectory_reconstructed (n : ℕ) (d : ℝ → C n) (z : ℝ → X n)
    (hF : TimePath.Smooth I (trajectoryField g h n d z)) (t : ℝ) :
    KineticTests.path g hF t = reconstructed g h (smoothAsLp g (d t).val) (-smoothAsLp g (z t).val) := by
  have hz : measuredPrimitive g (-smoothAsLp g (z t).val) = smoothAsLp g (potentialLift g n (-z t)) := by
    rw [potentialLift_measured]
    exact congrArg (measuredPrimitive g) ((smoothAsLp g).map_neg (z t).val).symm
  rw [KineticTests.at_slice,reconstructed_core g h _ _ _ hz]
  apply congrArg (smoothAsLp g)
  apply field_injective g
  funext x
  exact (combined_point g h (d t).val (potentialLift g n (-z t)) x).symm

local notation "g₀" => And.left (reference_solves g 0)
local notation "A₀" => operator g g₀ 0 1

/-- The smooth representative uses the same choice of based scalar as the finite windows. -/
theorem limit_reconstructed (u v : ℝ → Domain g) {W : ℝ × M → Variation} (hW : TimePath.Smooth I W)
    (fieldEq : ∀ t x, W (t,x) = (g.frame.components h x + (field g (u t) x).1,(field g (u t) x).2.1,
      (field g (GaugePrimitive.basedPart g g₀ 0 1 (v t)) x).2.2)) (t : ℝ) :
    KineticTests.path g hW t = reconstructed g h (smoothAsLp g (u t)) (smoothAsLp g (A₀ (v t))) := by
  rw [KineticTests.at_slice,reconstructed_core g h _ _ _ (measuredPrimitive_action g (v t))]
  apply congrArg (smoothAsLp g)
  apply field_injective g
  exact funext fun x => (fieldEq t x).trans (combined_point g h _ _ x).symm

/-- Compact-open convergence of both measured coordinates gives the local
physical convergence required by the action and residual limit theorems. -/
theorem reconstructed_limit {u z : ℕ → C(ℝ,SectionL2 g)} {U Z : C(ℝ,SectionL2 g)}
    (hu : Tendsto u atTop (𝓝 U)) (hz : Tendsto z atTop (𝓝 Z))
    {F : ℕ → C(ℝ,SectionL2 g)} {W : C(ℝ,SectionL2 g)}
    (row : ∀ n t, F n t = reconstructed g h (u n t) (z n t))
    (lim : ∀ t, W t = reconstructed g h (U t) (Z t)) : Tendsto F atTop (𝓝 W) := by
  let Q : C(SectionL2 g,SectionL2 g) := ⟨Q₀,(Q₀).continuous⟩
  let V : C(SectionL2 g,SectionL2 g) := ⟨(Q₀).comp (measuredPrimitive g),((Q₀).comp (measuredPrimitive g)).continuous⟩
  let b := ContinuousMap.const ℝ (smoothAsLp g (backgroundSection g h))
  have q := ((ContinuousMap.continuous_postcomp Q).tendsto U).comp hu
  have v := ((ContinuousMap.continuous_postcomp V).tendsto Z).comp hz
  let f (x y : C(ℝ,SectionL2 g)) := b+(x-Q.comp x)+V.comp y
  have lt : Tendsto (fun n => f (u n) (z n)) atTop (𝓝 (f U Z)) := (tendsto_const_nhds.add (hu.sub q)).add v
  have first : F = fun n => f (u n) (z n) := funext fun n => ContinuousMap.ext (row n)
  have last : W = f U Z := ContinuousMap.ext lim
  rwa [first,last]

end Submission.Obl.Weinstein__cofinalCoulombWallCrossings.CoulombMetric
