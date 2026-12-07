import Mathlib
import Submission.Lib.GroupHomExtension.Descent
namespace Submission.Obl.Mazur__abelian_five_torsion_finite_flat
open TopologicalSpace CategoryTheory AlgebraicGeometry Limits
/-- A closed subset of a Noetherian space cannot be strictly contained in its
image under a continuous self-map. Otherwise intersecting it with its preimage
gives a smaller closed subset with the same property. -/
theorem image_eq_of_closed_subset_image {X : Type*} [TopologicalSpace X] [NoetherianSpace X]
    {f : X → X} (hf : Continuous f) {Z : Set X} (hZ : IsClosed Z) (h : Z ⊆ f '' Z) :
    f '' Z = Z := by
  lift Z to Closeds X using hZ
  revert h
  apply wellFounded_lt.induction Z
  clear Z
  intro Z ih h
  by_contra hne
  let W : Closeds X := ⟨Z ∩ f ⁻¹' Z, Z.isClosed.inter (Z.isClosed.preimage hf)⟩
  have him : f '' (W : Set X) = Z := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx.2
    · intro hy
      obtain ⟨x, hx, rfl⟩ := h hy
      exact ⟨x, ⟨hx, hy⟩, rfl⟩
  have hlt : W < Z := by
    apply lt_of_le_of_ne (show W ≤ Z from Set.inter_subset_left)
    intro heq
    exact hne (by rwa [heq] at him)
  have he := ih W hlt (show (W : Set X) ⊆ f '' W by rw [him]; exact hlt.le)
  exact hlt.ne (SetLike.coe_injective (he.symm.trans him))
/-- A closed continuous endomorphism of an irreducible Noetherian scheme
has at most its generic point over the generic point. -/
theorem preimage_generic_subset {X : Scheme} [NoetherianSpace X] [IrreducibleSpace X]
    (f : X ⟶ X) (hf : IsClosedMap f) :
    f ⁻¹' {genericPoint X} ⊆ {genericPoint X} := by
  intro x hx
  change f x = genericPoint X at hx
  have him : f '' closure {x} = Set.univ := by
    rw [← hf.closure_image_eq_of_continuous f.continuous, Set.image_singleton, hx,
      (genericPoint_spec X).def]
  have he := image_eq_of_closed_subset_image f.continuous isClosed_closure
    (Z := closure {x}) (by rw [him]; exact Set.subset_univ _)
  exact IsGenericPoint.eq (he.symm.trans him) (genericPoint_spec X)
open Submission.Lib.GroupHomExtension
/-- A proper endomorphism over a base is finite on a neighborhood of the
generic point of any irreducible Noetherian fiber. -/
theorem exists_finite_near_fiber_generic {S : Scheme} {X : Over S} (f : X ⟶ X)
    [IsProper f.left] (s : S) [IrreducibleSpace (X.hom.fiber s)]
    [NoetherianSpace (X.hom.fiber s)] :
    ∃ U : X.left.Opens, X.hom.fiberι s (genericPoint (X.hom.fiber s)) ∈ U ∧
      IsFinite (f.left ∣_ U) := by
  let η := genericPoint (X.hom.fiber s)
  let f' := ((Over.pullback (S.fromSpecResidueField s)).map f).left
  have sq := base_change_square (S.fromSpecResidueField s) f
  have : IsProper f' := MorphismProperty.of_isPullback (P := @IsProper) sq.flip inferInstance
  have hf : (f' ⁻¹' {η}).Finite := (Set.finite_singleton η).subset
    (preimage_generic_subset (X := X.hom.fiber s) f' f'.isClosedMap)
  apply exists_isFinite_morphismRestrict_of_finite_preimage_singleton
  have he := Scheme.image_preimage_eq_of_isPullback sq ({η} : Set (X.hom.fiber s))
  change X.hom.fiberι s '' (f' ⁻¹' {η}) = f.left ⁻¹' (X.hom.fiberι s '' {η}) at he
  rw [Set.image_singleton] at he
  rw [← he]
  exact hf.image _
/-- A proper map over a dense base change is surjective if its restriction
there is surjective and its target is open over the base. -/
theorem surjective_of_dense_base_change {S T : Scheme} (j : T ⟶ S) [IsDominant j]
    {X Y : Over S} (f : X ⟶ Y) [IsProper f.left] [UniversallyOpen Y.hom]
    [Surjective ((Over.pullback j).map f).left] : Surjective f.left := by
  let q := pullback.fst Y.hom j
  have hd : DenseRange q := by
    change Dense (Set.range (pullback.fst Y.hom j))
    rw [Scheme.Pullback.range_fst]
    exact j.denseRange.preimage Y.hom.isOpenMap
  have h : Set.range q ⊆ Set.range f.left := by
    rintro _ ⟨y, rfl⟩
    obtain ⟨x, rfl⟩ := ((Over.pullback j).map f).left.surjective y
    exact ⟨pullback.fst X.hom j x, congrArg (fun g : (pullback X.hom j : Scheme) ⟶ Y.left => g x) (base_change_square j f).w.symm⟩
  exact ⟨Set.range_eq_univ.mp (f.left.isClosedMap.isClosed_range.closure_eq.symm.trans (hd.mono h).closure_eq)⟩
end Submission.Obl.Mazur__abelian_five_torsion_finite_flat
