/-
Adapted from this LOT tree, obligation o093, session x0544, branch x0544,
Submission/Obl/k4_scalar_critical_path_terminal/ComposedPacketFloors.lean.
Its original attribution comments are retained below.
-/
import Submission.Obl.k4_scalar_guarded_entropic_path.PathGeometry.BudgetedPacketFloors
import Submission.Obl.k4_scalar_guarded_entropic_path.PathGeometry.FrameBudgets

/-! Original scalar frames provide packet families for the common-law
floor restoration, with exact original blocks and full assignments. -/

set_option autoImplicit false

namespace Submission.Obl.k4_scalar_guarded_entropic_path.PathGeometry.PathPruning

open MeasureTheory Set
open scoped ENNReal
open Submission.Obl.k4_scalar_linear_critical_extremizers.Split
open PathMeasures

noncomputable section

private theorem weight_cast {p : Code} {n m : ℕ} (h : n = m) (g : Fin (W p n)) :
    ω p m (Fin.cast (congrArg (W p) h) g) = ω p n g := by
  cases h
  rfl

private theorem prior_cast {p : Code} {n m : ℕ} (h : n = m) (g : Fin (W p n)) :
    ν p m (Fin.cast (congrArg (W p) h) g) = ν p n g := by
  cases h
  rfl

/-- Reindex a composed original frame along the remaining sample map.
The cells use the common final-space view; their full-prior budgets use
the unchanged original scalar frame. No later incidence mask enters it. -/
def PacketFamily.ofScalarFrame {p q z : Code} {r : ℝ} (frame : ScalarFrame p q r)
    (view : RefinementChain p z) (sample : ℕ → ℕ)
    (hsample : ∀ k, frame.frame.sample (sample k) = view.sample k)
    (hbudget : ∀ k, frame.frame.referenceBudget k ≤ 1) : PacketFamily z where
  parent := p
  view := view
  count k := W q (sample k)
  world k i := Fin.cast (congrArg (W p) (hsample k)) (frame.frame.world (sample k) i)
  assignment k i := frame.frame.assignment (sample k) i
  timeBlock k i := I (frame.generation (sample k)) (frame.block (sample k) i)
  duration k := frame.frame.duration (sample k)
  measurable_assignment k i := frame.frame.assignment_measurable (sample k) i
  measurable_timeBlock _ _ := measurableSet_Icc
  budget k := by
    calc
      _ = frame.frame.referenceBudget (sample k) := by
        unfold OriginalFrame.referenceBudget
        apply Finset.sum_congr rfl
        intro i _
        rw [weight_cast (p := p) (hsample k) (frame.frame.world (sample k) i),
          prior_cast (p := p) (hsample k) (frame.frame.world (sample k) i), mul_assoc]
      _ ≤ 1 := hbudget (sample k)

end

end Submission.Obl.k4_scalar_guarded_entropic_path.PathGeometry.PathPruning
