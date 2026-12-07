import Submission.Lib.TetrahedronIntegral

/-!
# Differential forms on ranges of pair separations

A form on the Euclidean pair chart may have bounded spatial support when its
chord length is restricted to an interval. Tangential restriction to a side
of the parameter square uses the same pair coordinates at every degree.
-/

namespace Submission.Lib.PairFormRegion

open Submission.Lib.TetrahedronIntegral
open scoped ContDiff

abbrev Form (k : ℕ) := PairChart → PairChart [⋀^Fin k]→L[ℝ] ℝ

/-- Test a property over the parameter square at the specified chord lengths. -/
def On (lengths : Set ℝ) (P : PairChart → Prop) : Prop :=
  ∀ z : PairChart, z.1 ∈ square → ‖z.2.2 - z.2.1‖ ∈ lengths → P z

/-- One bound on the support works for every chord and parameter in the region. -/
def Bounded {k : ℕ} (lengths : Set ℝ) (η : Form k) : Prop :=
  ∃ R : ℝ, On lengths (fun z ↦ R < max ‖z.2.1‖ ‖z.2.2‖ → η z = 0)

/-- The four inclusions, in the order bottom, top, left, right. -/
def side (i : Fin 4) (w : ℝ × E × E) : PairChart :=
  (![ (0, w.1), (1, w.1), (w.1, 0), (w.1, 1) ] i, w.2)

/-- The pullback to each indicated part of a side vanishes. -/
def ZeroSides {k : ℕ} (lengths : Set ℝ) (η : Form k) : Prop :=
  ∀ (i : Fin 4) (w : ℝ × E × E), w.1 ∈ Set.Icc 0 1 →
    ‖w.2.2 - w.2.1‖ ∈ lengths →
    (η (side i w)).compContinuousLinearMap (fderiv ℝ (side i) w) = 0

/-- A smooth primitive with bounded spatial support and zero tangential side traces. -/
def IsRelativePrimitive {k : ℕ} (lengths : Set ℝ) (δ : Form (k + 1)) (B : Form k) : Prop :=
  On lengths (fun z ↦ ContDiffAt ℝ ∞ B z ∧ extDeriv B z = δ z) ∧
    Bounded lengths B ∧ ZeroSides lengths B

end Submission.Lib.PairFormRegion
