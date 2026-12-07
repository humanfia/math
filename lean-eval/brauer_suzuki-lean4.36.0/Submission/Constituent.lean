import Submission.ClassSum
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.RepresentationTheory.Maschke

set_option backward.isDefEq.respectTransparency false

namespace Submission.Constituent

open scoped MonoidAlgebra

/-- The augmentation subrepresentation is nonzero as soon as the underlying
permutation set has two distinct points. -/
theorem augmentation_nontrivial_of_ne
    {k G X : Type*} [CommRing k] [Nontrivial k] [Group G] [MulAction G X]
    (x y : X) (hxy : x ≠ y) :
    Nontrivial (Helpers.permutationAugmentationSubrepresentation k G X) := by
  let f : X →₀ k := Finsupp.single x 1 - Finsupp.single y 1
  have hfAug :
      Helpers.permutationAugmentation k G X f = 0 := by
    rw [Helpers.permutationAugmentation_apply]
    simp [f]
  let f₀ : Helpers.permutationAugmentationSubrepresentation k G X :=
    ⟨f, hfAug⟩
  let z : Helpers.permutationAugmentationSubrepresentation k G X :=
    ⟨0, by
      change Helpers.permutationAugmentation k G X 0 = 0
      simp⟩
  refine ⟨⟨f₀, z, ?_⟩⟩
  intro hf
  have hfx := DFunLike.congr_fun (congrArg Subtype.val hf) x
  have hyx : y ≠ x := hxy.symm
  simp [f₀, z, f, hyx] at hfx

/-- A nonzero finite characteristic-zero representation contains an
irreducible submodule. -/
theorem exists_simple_submodule
    {G V : Type*} [Group G] [Finite G]
    [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) [Nontrivial V] :
    ∃ W : Submodule ℂ[G] ρ.asModule, IsSimpleModule ℂ[G] W := by
  letI : NeZero (Nat.card G : ℂ) := by
    exact ⟨Nat.cast_ne_zero.mpr (Nat.card_pos.ne')⟩
  letI : IsSemisimpleModule ℂ[G] ρ.asModule := by
    rw [← Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule]
    infer_instance
  letI : Nontrivial ρ.asModule := ρ.asModuleEquiv.toEquiv.nontrivial
  exact IsSemisimpleModule.exists_simple_submodule ℂ[G] ρ.asModule

end Submission.Constituent
