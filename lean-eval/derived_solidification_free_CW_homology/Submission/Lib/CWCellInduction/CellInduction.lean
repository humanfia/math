-- Adapted from: here:o003
-- Adapted from this LOT tree, o003, session x0032, commit 8e14f3d.
-- Source: Submission/Obl/dsol_m_cw_comparison/CellInduction.lean.
import Submission.Lib.CWCellInduction.CellPushout

noncomputable section

open Topology TopologicalSpace Set CategoryTheory CategoryTheory.Limits
open Submission.Lib.CellAttachment

namespace Submission.Lib.CWCellInduction

variable {X : Type} [TopologicalSpace X] [T2Space X] {C : Set X} [CWComplex C]

/-- The CW structure inherited from the complementary subcomplex. -/
abbrev otherCellsCW (a : CellIndex C) (ha : ∀ b : CellIndex C, b.1 ≤ a.1) :
    CWComplex (otherCells a) :=
  inferInstanceAs (CWComplex (removeTopCell a ha : Set X))

def otherCellIndexEquiv (a : CellIndex C) (ha : ∀ b : CellIndex C, b.1 ≤ a.1) :
    letI := otherCellsCW a ha
    CellIndex (otherCells a) ≃ {b : CellIndex C // b ≠ a} := by
  letI := otherCellsCW a ha
  exact {
    toFun b := ⟨⟨b.1, b.2.1⟩, b.2.2⟩
    invFun b := ⟨b.1.1, ⟨b.1.2, b.2⟩⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

lemma otherCells_card_lt [CWComplex.Finite C] (a : CellIndex C)
    (ha : ∀ b : CellIndex C, b.1 ≤ a.1) :
    letI := otherCellsCW a ha
    Nat.card (CellIndex (otherCells a)) < Nat.card (CellIndex C) := by
  classical
  letI : Finite (CellIndex C) := CWComplex.finite_cells_of_finite
  letI := Fintype.ofFinite (CellIndex C)
  letI := otherCellsCW a ha
  rw [Nat.card_congr (otherCellIndexEquiv a ha), Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card]
  exact Fintype.card_subtype_lt (x := a) (by simp)

/-- Induction over the finitely many cells, using genuine compact Hausdorff
attaching pushouts. The step only needs an assertion about the base of the square. -/
theorem finiteCW_subspace_induction (P : TopCat → Prop)
    (hempty : P empty)
    (hiso : ∀ {Y Z : TopCat}, (Y ≅ Z) → P Y → P Z)
    (hattach : ∀ s : Square, P s.base → P s.space)
    (C : Set X) [CWComplex C] [CWComplex.Finite C] : P (TopCat.of C) := by
  classical
  generalize hn : Nat.card (CellIndex C) = n
  induction n using Nat.strong_induction_on generalizing C with
  | ind n ih =>
    letI : Finite (CellIndex C) := CWComplex.finite_cells_of_finite
    cases isEmpty_or_nonempty (CellIndex C) with
    | inl h =>
      letI : IsEmpty C := ⟨fun x => by
        obtain ⟨a, _⟩ := cellPresentation_surjective (C := C) x
        exact h.false a.1⟩
      exact hiso (TopCat.isoOfHomeo (Homeomorph.empty : PEmpty.{1} ≃ₜ C)) hempty
    | inr h =>
      letI := Fintype.ofFinite (CellIndex C)
      obtain ⟨a, _, ha⟩ := Finset.exists_max_image (Finset.univ : Finset (CellIndex C))
        Sigma.fst Finset.univ_nonempty
      have ha' : ∀ b : CellIndex C, b.1 ≤ a.1 := fun b => ha b (Finset.mem_univ b)
      letI := otherCellsCW a ha'
      letI : CWComplex.Finite (otherCells a) :=
        inferInstanceAs (CWComplex.Finite (removeTopCell a ha' : Set X))
      apply hattach (cellAttachmentSquare a ha')
      exact ih (Nat.card (CellIndex (otherCells a)))
        (by rw [← hn]; exact otherCells_card_lt a ha') (otherCells a) rfl

/-- A property of spaces invariant under homeomorphism and preserved by attaching
one cell holds on every finite Hausdorff CW space. -/
theorem finiteCW_induction (P : TopCat → Prop)
    (hempty : P empty)
    (hiso : ∀ {Y Z : TopCat}, (Y ≅ Z) → P Y → P Z)
    (hattach : ∀ s : Square, P s.base → P s.space)
    (X : TopCat) [T2Space X] [CWComplex (univ : Set X)]
    [CWComplex.Finite (univ : Set X)] : P X := by
  exact hiso (TopCat.isoOfHomeo (Homeomorph.Set.univ X))
    (finiteCW_subspace_induction P hempty hiso hattach (univ : Set X))

end Submission.Lib.CWCellInduction
