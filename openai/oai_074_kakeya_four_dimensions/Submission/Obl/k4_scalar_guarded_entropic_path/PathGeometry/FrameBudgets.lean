/-
Adapted from this LOT tree, obligation o093, session x0544, branch x0544,
Submission/Obl/k4_scalar_critical_path_terminal/FrameBudgets.lean.
Its original attribution comments are retained below.
-/
import Submission.Obl.k4_scalar_guarded_entropic_path.PathGeometry.ScalarFrames
import Submission.Obl.k4_scalar_guarded_entropic_path.PathGeometry.PathPrefixes
import Submission.Obl.k4_quadratic_atlas_normalization.AssignmentMass

/-! Full original assignment budgets for composed scalar path prefixes. -/

set_option autoImplicit false

namespace Submission.Obl.k4_scalar_guarded_entropic_path.PathGeometry

open MeasureTheory Set Filter
open scoped ENNReal
open Submission.Obl.k4_scalar_linear_critical_extremizers.Split

namespace OriginalFrame

/-- The full original reference budget, before any later incidence selection. -/
noncomputable def referenceBudget {p q : Code} (frame : OriginalFrame p q) (k : ℕ) : ENNReal :=
  ∑ i : Fin (W q k), ENNReal.ofReal (ω p (frame.sample k) (frame.world k i)) *
    (ENNReal.ofReal (frame.duration k) *
      ν p (frame.sample k) (frame.world k i) (frame.assignment k i))

end OriginalFrame

namespace ScalarFrame

variable {p q z : Code} {r s : ℝ}

/-- Full assignments are disjoint within each ORIGINAL world and time block. -/
def Separated (a : ScalarFrame p q r) : Prop :=
  ∀ (k : ℕ) (i i' : Fin (W q k)), i ≠ i' →
    a.frame.world k i = a.frame.world k i' → a.block k i = a.block k i' →
      Disjoint (a.frame.assignment k i) (a.frame.assignment k i')

theorem ofRefinement_separated {b h : ℝ} (w : RefinementWitness p q r b h)
    (hp : Exact p) : (ofRefinement w hp).Separated := by
  intro k i i' hii hworld hblock
  exact (w.charts k).2.2.2.2.1 i i' hii hworld hblock

theorem refl_separated (p : Code) (hp : Exact p) : (refl p hp).Separated := by
  intro k i i' hii hworld _
  exact (hii hworld).elim

/-- Concatenated block digits distinguish the two possible sources of
disjointness: separate parent assignments or separate child assignments. -/
theorem comp_separated (parent : ScalarFrame p q r) (child : ScalarFrame q z s)
    (hp : Exact p) (hparent : parent.Separated) (hchild : child.Separated) :
    (parent.comp child hp).Separated := by
  intro k i i' hii hworld hblock
  obtain ⟨hparentBlock, hchildBlock⟩ :=
    Submission.Obl.k4_native_finite_terminal_atlas_lift.compositeBlock_injective hblock
  apply Set.disjoint_left.mpr
  intro l hl hl'
  change l ∈ parent.frame.assignment (child.frame.sample k) (child.frame.world k i) ∩
    (parent.frame.coefficient _ _) ⁻¹' child.frame.assignment k i at hl
  change l ∈ parent.frame.assignment (child.frame.sample k) (child.frame.world k i') ∩
    (parent.frame.coefficient _ _) ⁻¹' child.frame.assignment k i' at hl'
  by_cases hchildWorld : child.frame.world k i = child.frame.world k i'
  · have hd := Set.disjoint_left.mp (hchild k i i' hii hchildWorld hchildBlock)
    apply hd hl.2
    rw [hchildWorld]
    exact hl'.2
  · exact Set.disjoint_left.mp
      (hparent (child.frame.sample k) _ _ hchildWorld hworld hparentBlock) hl.1 hl'.1

/-- One complete prefix costs at most one unit of ORIGINAL reference mass,
regardless of its number of packets. -/
theorem original_budget_le_one (a : ScalarFrame p q r) (hp : Exact p)
    (ha : a.Separated) (k : ℕ) : a.frame.referenceBudget k ≤ 1 := by
  change (∑ i : Fin (W q k), ENNReal.ofReal (ω p (a.frame.sample k) (a.frame.world k i)) *
    (ENNReal.ofReal (a.frame.duration k) *
      ν p (a.frame.sample k) (a.frame.world k i) (a.frame.assignment k i))) ≤ 1
  have hbudget :=
    Submission.Obl.k4_quadratic_atlas_normalization.weighted_assignment_budget_ofReal
      (ν p (a.frame.sample k)) (ω p (a.frame.sample k))
      (a.frame.world k) (a.block k) (a.frame.assignment k)
      (fun i => ((hp.2.1 _).2.2.2.1 i).1) ((hp.2.1 _).2.1) ((hp.2.1 _).2.2.1)
      (a.frame.assignment_measurable k) (ha k)
  have hlength : ENNReal.ofReal (a.frame.duration k) *
      (Fintype.card (Fin (2 ^ a.generation k)) : ENNReal) = 1 := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (a.frame.duration_pos k).le]
    rw [a.duration_dyadic]
    norm_num only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
    rw [inv_mul_cancel₀ (pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0))]
    norm_num
  calc
    _ = ENNReal.ofReal (a.frame.duration k) *
        ∑ i : Fin (W q k), ENNReal.ofReal (ω p (a.frame.sample k) (a.frame.world k i)) *
          ν p (a.frame.sample k) (a.frame.world k i) (a.frame.assignment k i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ ENNReal.ofReal (a.frame.duration k) *
        (Fintype.card (Fin (2 ^ a.generation k)) : ENNReal) :=
      mul_le_mul' le_rfl hbudget
    _ = 1 := hlength

end ScalarFrame

namespace PathNodes.GridPath

/-- Truncate the actual layer witnesses along the exact same path prefix. -/
def takeLayerWitnesses {ctx : CriticalContext} {source : MaximizingFamily ctx}
    {start : ℝ} {targets : List ℝ} (path : GridPath ctx source start targets)
    (n i : ℕ) : path.LayerWitnesses i → (path.take n).LayerWitnesses i :=
  match n with
  | 0 => fun _ => by cases path <;> exact PUnit.unit
  | n + 1 =>
      match path with
      | .nil _ _ => fun _ => PUnit.unit
      | .cons _ _ _ _ _ tail => fun w => ⟨w.1, tail.takeLayerWitnesses n i w.2⟩

/-- The canonical frame from the actual layer witnesses preserves
original world/block disjointness at every finite prefix. -/
theorem toScalarFrame_separated {ctx : CriticalContext} {source : MaximizingFamily ctx}
    {start : ℝ} {targets : List ℝ} (path : GridPath ctx source start targets) (i : ℕ)
    (w : path.LayerWitnesses i) : (path.toScalarFrame i w).Separated := by
  induction path with
  | nil => exact ScalarFrame.refl_separated _ _
  | @cons currentSource _ r rs hstart hr node tail ih =>
    exact ScalarFrame.comp_separated _ _ (currentSource.angular i).1
      (ScalarFrame.ofRefinement_separated w.1 (currentSource.angular i).1) (ih w.2)

theorem original_budget_le_one {ctx : CriticalContext} {source : MaximizingFamily ctx}
    {start : ℝ} {targets : List ℝ} (path : GridPath ctx source start targets) (i : ℕ)
    (w : path.LayerWitnesses i) (k : ℕ) : (path.toOriginalFrame i w).referenceBudget k ≤ 1 := by
  have hb := (path.toScalarFrame i w).original_budget_le_one (source.angular i).1
    (path.toScalarFrame_separated i w) k
  simpa only [path.toScalarFrame_frame i w] using hb

/-- Every composed prefix uses the unchanged root probability weights and
has reference budget at most one, all along the same witnessed path. -/
theorem prefix_original_budget_le_one {ctx : CriticalContext} {source : MaximizingFamily ctx}
    {start : ℝ} {targets : List ℝ} (path : GridPath ctx source start targets) (i : ℕ)
    (w : path.LayerWitnesses i) (n k : ℕ) :
    ((path.take n).toOriginalFrame i (path.takeLayerWitnesses n i w)).referenceBudget k ≤ 1 :=
  (path.take n).original_budget_le_one i (path.takeLayerWitnesses n i w) k

end PathNodes.GridPath

end Submission.Obl.k4_scalar_guarded_entropic_path.PathGeometry
