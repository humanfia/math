import Submission.Obl.hs304_semialgebraic_generic_simplicial_product.SourceBoxes
import Submission.Obl.hs304_semialgebraic_generic_simplicial_product.RelativeVerticalPolynomials

set_option autoImplicit false

namespace Submission.Obl.hs304_semialgebraic_generic_simplicial_product

open Set
open Submission.Lib.HS304SimplicialLocalProducts

noncomputable section

/-- The lower source box together with the projection-test zero sets in it. -/
def projectionTestFamily {B κ : Type} (n : ℕ) (M : ℝ) (u : B → (κ → ℝ))
    (H : Finset (MvPolynomial (Fin n ⊕ κ) ℝ)) :
    Option H → Set (B × (Fin n → ℝ)) := fun i =>
  match i with
  | none => Set.univ ×ˢ sourceBox n M
  | some p => (Set.univ ×ˢ sourceBox n M) ∩
      {z | MvPolynomial.eval (Sum.elim z.2 (u z.1)) p.val = 0}

theorem projectionTestFamily_union_iff {B κ : Type} (n : ℕ) (M : ℝ)
    (u : B → (κ → ℝ)) (H : Finset (MvPolynomial (Fin n ⊕ κ) ℝ))
    (b : B) (x : Fin n → ℝ) :
    (∃ i, (b, x) ∈ projectionTestFamily n M u H i) ↔ x ∈ sourceBox n M := by
  constructor
  · rintro ⟨i, hi⟩
    cases i with
    | none => exact hi.2
    | some p => exact hi.1.2
  · intro hx
    exact ⟨none, trivial, hx⟩

/-- Apply the source-dimension induction to the box and all projection
tests, then shrink to a connected parameter open. The inverse chart gives
continuous actual coordinates and every zero test is exactly a subcomplex. -/
theorem generic_projection_test_family_model
    {B κ : Type} [TopologicalSpace B] [T2Space B] [LocallyConnectedSpace B] [Fintype κ]
    (n : ℕ) (ih : GenericCompatibleFamilyTriangulation n)
    (M : ℝ) (u : B → (κ → ℝ)) (hu : Continuous u)
    (H : Finset (MvPolynomial (Fin n ⊕ κ) ℝ))
    (V : TopologicalSpace.Opens B) (hV : (V : Set B).Nonempty) :
    ∃ W : TopologicalSpace.Opens B, W ≤ V ∧ (W : Set B).Nonempty ∧
      IsPreconnected (W : Set B) ∧
      ∃ F : CompatibleFamilyProduct (projectionTestFamily n M u H) W,
        (∀ y : W × realization F.complex, F.sourceCoordinates y ∈ sourceBox n M) ∧
        ∀ (p : H) (y : W × realization F.complex),
          MvPolynomial.eval (Sum.elim (F.sourceCoordinates y) (u y.1.val)) p.val = 0 ↔
            y.2.val ∈ realization (F.subcomplex (some p)) := by
  classical
  let S := projectionTestFamily n M u H
  have hpoly (i : Option H) : RelativePolynomialSet u (S i) := by
    cases i with
    | none => exact relativePolynomialSet_source u (polynomialSet_sourceBox n M)
    | some p =>
        exact (relativePolynomialSet_source u (polynomialSet_sourceBox n M)).inter
          (relativePolynomialSet_zero u p.val)
  have hclosed (i : Option H) : IsClosed (S i) := by
    cases i with
    | none => exact isClosed_univ.prod (isCompact_sourceBox n M).isClosed
    | some p =>
        exact (isClosed_univ.prod (isCompact_sourceBox n M).isClosed).inter
          (isClosed_eq (p.val.continuous_eval.comp (continuous_source_parameter_coordinates u hu))
            continuous_const)
  have hbound : ∃ C : Set (Fin n → ℝ), IsCompact C ∧ ∀ i z, z ∈ S i → z.2 ∈ C := by
    refine ⟨sourceBox n M, isCompact_sourceBox n M, ?_⟩
    intro i z hz
    exact (projectionTestFamily_union_iff n M u H z.1 z.2).mp ⟨i, hz⟩
  obtain ⟨U, hUV, hU, ⟨F₀⟩⟩ := ih u hu S hpoly hclosed hbound V hV
  obtain ⟨b, hb⟩ := hU
  obtain ⟨T, hTU, hT, hbT, hTc⟩ :=
    (locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp
      (inferInstance : LocallyConnectedSpace B)) b U (U.isOpen.mem_nhds hb)
  let W : TopologicalSpace.Opens B := ⟨T, hT⟩
  let F := F₀.restrict W hTU
  have hcoords (y : W × realization F.complex) : F.sourceCoordinates y ∈ sourceBox n M := by
    have hy := (F.homeomorph.symm y).property
    change ∃ i, ((F.homeomorph.symm y).val.1.val, F.sourceCoordinates y) ∈ S i at hy
    rw [F.inverse_base] at hy
    exact (projectionTestFamily_union_iff n M u H y.1.val (F.sourceCoordinates y)).mp hy
  refine ⟨W, hTU.trans hUV, ⟨b, hbT⟩, hTc.isPreconnected, F, hcoords, ?_⟩
  intro p y
  have hh := F.sourceCoordinates_member_iff (some p) y
  change ((True ∧ F.sourceCoordinates y ∈ sourceBox n M) ∧
    MvPolynomial.eval (Sum.elim (F.sourceCoordinates y) (u y.1.val)) p.val = 0) ↔ _ at hh
  simpa only [true_and, hcoords y] using hh

end

end Submission.Obl.hs304_semialgebraic_generic_simplicial_product
