-- Adapted from this LOT tree, o060/x0158 at 0829e7d, NormalizedCoulombGrading.lean.
-- Adapted from this LOT tree, o058/x0147 at ccc446a, NormalizedCoulombGrading.lean.
import Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.PhysicalCoulombGrading
import Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.ReducibleGaugeIndex

/-! Reference-normalized grading on the actual Coulomb spaces. The residual
constant phase contributes the fixed shift of one. -/

noncomputable section
namespace Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.CoulombGrading

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.InfinitesimalGauge
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.CoulombAction (referenceConfig reference_solves onSmooth scalarBlock)
open CoulombAction CoulombNullity GaugeInertia MorseIndex HessianGradient Module Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace
open scoped Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.MorseIndex
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] [CompactSpace M] [BorelSpace M] [T2Space M] [I.Boundaryless]
  [ConnectedSpace M] {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)
  {h : OneForm I (M := M)} {r : ℝ} {u : Configuration I M} (hu : Solves g h r u)

local notation "S" => onSmooth g scalarBlock
local notation "A" => operator g (And.left hu) r 1
local notation "R" => reference g
local notation "p₀" => S (scalarTest g (contMDiff_const (c := (1 : ℝ))))

private theorem constant_in_window (n : ℕ) : p₀ ∈ scalarSpace R S n := by
  apply (mem_scalarSpace R S n _).mpr
  refine ⟨Submodule.subset_span ⟨0,by simp,?_⟩,scalar_idem g _⟩
  rw [zero_smul]
  exact ref_constant g

theorem reducible_scalar_column (red : u.spinor = 0) (v : Domain g) (sv : S v = v) :
    A v = (R).op v := by
  rw [← sv]
  apply field_injective g
  change field g (A (S v)) = field g (operator g (And.left (reference_solves g 0)) 0 1 (S v))
  rw [GaugeModes.scalar_image g hu,GaugeModes.scalar_image g (reference_solves g 0)]
  have spin : scaledSpinor r u = scaledSpinor 0 (referenceConfig g 0) := by
    funext x
    change Real.sqrt (2*r) • u.spinor x = Real.sqrt (2*0) • (0:Spinor)
    rw [congrFun red x]
    exact (smul_zero _).trans (smul_zero _).symm
  rw [spin]

/-- At a reducible monopole the scalar constant is a stabilizer. Removing
it from the scalar count gives an exact spectral index on the ordinary
spatial window for every cutoff, including at a degenerate reducible. -/
theorem reducible_count (red : u.spinor = 0) (n : ℕ) :
    below (compress R n A) 0 = below (compression A (spatialSpace R S n)) 0 +
      (finrank ℝ (scalarSpace R S n) : ℤ) - 1 := by
  have count := reducible_index_range R S A (operator_symmetric g hu.1 r 1) (scalar_symm g) (scalar_idem g)
    (GaugeModes.scalar_orth g (reference_solves g 0)) n (ref_invariant g n) (reducible_scalar_column g hu red)
    (GaugeModes.scalar_square g hu)
  have rank := scalar_range_rank R S n p₀ (constant_in_window g n) (ref_nonzero g) (ref_constant g)
    (ref_constants g)
  omega

theorem reference_count (n : ℕ) :
    below (compress R n (R).op) 0 = below (compression (R).op (spatialSpace R S n)) 0 +
      (finrank ℝ (scalarSpace R S n) : ℤ) - 1 := reducible_count g (reference_solves g 0) rfl n

/-- The frozen spectral-flow degree is the ordinary reference Coulomb index
minus the phase-reduced endpoint Coulomb index, with a fixed shift of one. -/
theorem normalized_grading (hr : 0 < r) (irr : ∃ x, u.spinor x ≠ 0)
    (regular : inGap g r u 1 0) {d : ℤ} (grade : HasGrading g r u d) :
    ∀ᶠ n : ℕ in atTop, d = below (compression (R).op (spatialSpace R S n)) 0 -
      below (compression A (transverseSpace R S (phase g h hu) n)) 0 - 1 := by
  filter_upwards [grading_formula g hu hr irr regular grade] with n hn
  have count := reference_count g n
  omega

end Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.CoulombGrading
