-- Copied for o258 from this LOT tree, obligation o252 (hs304_reduced_stage_chain),
-- branch x1223 (sessions x1223/x1298 and, for the files it merged, x1218), file
-- Submission/Obl/hs304_reduced_stage_chain/ReducedComparison.lean; only the namespace is renamed.
-- Adapted from this LOT tree, obligation o242, session x1074, branch x1074
-- at 9b45f530; source: Submission/Obl/hs304_translated_pole_localization_data/ReducedComparison.lean.
import Submission.Obl.hs304_hemisphere_two_region_base.PresentationTransport

set_option autoImplicit false

namespace Submission.Obl.hs304_hemisphere_two_region_base

open Submission.Lib.HS304CharacterLattice Submission.Lib.HS304FiniteAlgebra

noncomputable section

universe u

/-- Remove the same augmentation from both sides of a comparison. The
source augmentation is its actual composite with the comparison map. -/
def reducedComparison (c : Comparison.{u}) {P : Type u} [AddCommGroup P]
    (a : c.target →+ P) : Comparison.{u} where
  source := AddCommGrpCat.of (a.comp c.map).ker
  target := AddCommGrpCat.of a.ker
  map :=
    { toFun := fun x => ⟨c.map x.val, x.property⟩
      map_zero' := Subtype.ext c.map.map_zero
      map_add' := fun x y => Subtype.ext (c.map.map_add x.val y.val) }

/-- An integral isomorphism remains one after taking the two compatible
augmentation kernels. No splitting of the augmentation is required. -/
theorem reducedComparison_base (c : Comparison.{u}) {P : Type u} [AddCommGroup P]
    (a : c.target →+ P) (h : HasExponentBound c.map 1) :
    HasExponentBound (reducedComparison c a).map 1 := by
  constructor
  · intro x hx
    apply Subtype.ext
    exact h.1 x.val (congrArg Subtype.val hx)
  · intro y
    obtain ⟨x, hx⟩ := h.2 y.val
    have hxy : c.map x = y.val := by simpa only [one_nsmul] using hx
    refine ⟨⟨x, ?_⟩, ?_⟩
    · change a (c.map x) = 0
      rw [hxy]
      exact y.property
    · apply Subtype.ext
      exact hx

private def kernelSubtypeEquiv {A P : Type u} [AddCommGroup A] [AddCommGroup P]
    [Subsingleton P] (f : A →+ P) : f.ker ≃+ A :=
  AddEquiv.ofBijective f.ker.subtype
    ⟨Subtype.val_injective, fun x => ⟨⟨x, Subsingleton.elim _ _⟩, rfl⟩⟩

/-- If the augmentation group is zero, forgetting the kernel condition is
an integral presentation equivalence which retains the comparison map. -/
def reducedComparison_forget (c : Comparison.{u}) {P : Type u} [AddCommGroup P]
    [Subsingleton P] (a : c.target →+ P) : ComparisonEquiv (reducedComparison c a) c where
  sourceEquiv := kernelSubtypeEquiv (a.comp c.map)
  targetEquiv := kernelSubtypeEquiv a
  comm _ := rfl

end
end Submission.Obl.hs304_hemisphere_two_region_base
