-- Adapted from this LOT tree, o070/x0183 at fb27250, MeasuredForceTests.lean.
-- Adapted from this LOT tree, o060/b5c2657 at b5c2657, MeasuredForceTests.lean.
-- Adapted from this LOT tree, o060/x0156 at 41bfad9, MeasuredForceTests.lean.
import Submission.Obl.Weinstein__cofinalCoulombWallCrossings.SpatialDuality

/-! # Testing a measured spatial defect after a bounded magnetic forcing -/

noncomputable section
namespace Submission.Obl.Weinstein__cofinalCoulombWallCrossings.QuadraticTests

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__irreducibleActionHalfArcs (physical_inner_pair)
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
open VariationHilbert HessianGradient SpectralBands MeasureTheory Set Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

local instance : IsFiniteMeasure g.vol := Submission.Obl.Weinstein__framedPrimitivePairing.framed_volume_finite g

/-- A smooth spatial row differs from a bounded magnetic force by a small
measured error in its magnetic and spinor coordinates. -/
def MeasuredForce (R : M → Variation) (δ ε : ℝ) : Prop :=
  ∃ K : M → Fin 3 → ℝ, Continuous K ∧ (∀ x j, |K x j| ≤ δ) ∧
    ∃ e : SectionL2 g, ‖e‖ ≤ ε ∧ ∀ᵐ x ∂g.vol, (fiberEquiv.symm (e x)).1 = (R x).1 + K x ∧
      (fiberEquiv.symm (e x)).2.1 = (R x).2.1

/-- The scalar component is free. Each magnetic coordinate costs its own
L¹ test mass, while the remaining measured defect costs the L² test norm. -/
theorem measured_force_test {R : M → Variation} {K : M → Fin 3 → ℝ} (cK : Continuous K)
    (e : SectionL2 g) {δ ε : ℝ} (he : ‖e‖ ≤ ε) (force : ∀ x j, |K x j| ≤ δ)
    (rows : ∀ᵐ x ∂g.vol, (fiberEquiv.symm (e x)).1 = (R x).1 + K x ∧
      (fiberEquiv.symm (e x)).2.1 = (R x).2.1)
    (z : Domain g) (sz : ∀ x, (field g z x).2.2 = 0) :
    |∫ x, ⟪fiberEquiv (field g z x),fiberEquiv (R x)⟫ ∂g.vol| ≤
      δ * magneticMass g z + ε * ‖smoothAsLp g z‖ := by
  let b := fun x => ∑ j, (field g z x).1 j * K x j
  let m := fun x => ∑ j, |(field g z x).1 j|
  have coord (j : Fin 3) : Continuous (fun x => (field g z x).1 j) :=
    (continuous_apply j).comp (field_smooth g z).continuous.fst
  have cb : Continuous b := continuous_finsetSum _ fun j _ => (coord j).mul ((continuous_apply j).comp cK)
  have cm : Continuous m := continuous_finsetSum _ fun j _ => (coord j).abs
  have integr {f : M → ℝ} (cf : Continuous f) : Integrable f g.vol :=
    cf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have bound : |∫ x, b x ∂g.vol| ≤ δ * magneticMass g z := by
    calc
      _ ≤ ∫ x, |b x| ∂g.vol := abs_integral_le_integral_abs
      _ ≤ ∫ x, δ*m x ∂g.vol := integral_mono (integr cb.abs) (integr (cm.const_mul δ)) (fun x => by
        change |∑ j, (field g z x).1 j*K x j| ≤ δ * ∑ j, |(field g z x).1 j|
        rw [Finset.mul_sum]
        apply (Finset.abs_sum_le_sum_abs _ _).trans
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul,mul_comm δ]
        exact mul_le_mul_of_nonneg_left (force x j) (abs_nonneg _))
      _ = _ := integral_const_mul _ _
  have split : (fun x => ⟪fiberEquiv (field g z x),fiberEquiv (R x)⟫) =ᵐ[g.vol]
        (fun x => ⟪smoothAsLp g z x,e x⟫-b x) := by
    filter_upwards [smoothAsLp_ae g z,rows] with x hz hr
    rw [hz,← fiberEquiv.apply_symm_apply (e x),physical_inner_pair,physical_inner_pair]
    simp only [variationPair,hr.1,hr.2,sz,zero_mul,add_zero,Pi.add_apply,mul_add,Finset.sum_add_distrib,b]
    ring
  rw [integral_congr_ae split,integral_sub (f := fun x => ⟪smoothAsLp g z x,e x⟫) (g := b)
    (L2.integrable_inner _ _) (integr cb),← L2.inner_def]
  apply (abs_sub _ _).trans
  have innerBound := (abs_real_inner_le_norm (smoothAsLp g z) e).trans
    (mul_le_mul_of_nonneg_left he (norm_nonneg _))
  linarith only [innerBound,bound]

end Submission.Obl.Weinstein__cofinalCoulombWallCrossings.QuadraticTests
