import Mathlib
namespace Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction.SplitTorus
open AlgebraicGeometry CategoryTheory MonObj MonoidalCategory
open scoped CategoryTheory.Obj
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable (k : Type u) [Field k]
variable (L : Type u) [AddCommGroup L]
/-- The split diagonalizable group with character lattice L. -/
abbrev scheme : Grp (Over (Spec (.of k))) :=
  (hopfSpec (.of k)).obj (.op (CommHopfAlgCat.of k (AddMonoidAlgebra k L)))
variable {L} {M N : Type u} [AddCommGroup M] [AddCommGroup N]
/-- The split-torus homomorphism contravariantly induced by a map of character groups. -/
def map (f : L →+ M) : scheme k M ⟶ scheme k L :=
  (hopfSpec (.of k)).map (CommHopfAlgCat.ofHom (AddMonoidAlgebra.mapDomainBialgHom k f)).op
/-- Pullback on the character groups, recovered from the bialgebra map. -/
def character (f : scheme k M ⟶ scheme k L) : L →+ M :=
  AddMonoidAlgebra.mapDomainOfBialgHom ((hopfSpec.fullyFaithful (R := .of k) |>.preimage (X := .op (.of k (AddMonoidAlgebra k M))) (Y := .op (.of k (AddMonoidAlgebra k L))) f).unop.hom)
theorem map_character (f : scheme k M ⟶ scheme k L) : map k (character k f) = f := by
  delta map character
  rw [AddMonoidAlgebra.mapDomainBialgHom_mapDomainOfBialgHom]
  exact (hopfSpec.fullyFaithful (R := .of k)).map_preimage _
theorem character_map (f : L →+ M) : character k (map k f) = f := by
  delta character map
  rw [Functor.FullyFaithful.preimage_map]
  exact AddMonoidAlgebra.mapDomainOfBialgHom_mapDomainBialgHom f
theorem map_id : map k (AddMonoidHom.id L) = 𝟙 _ := by
  delta map
  rw [AddMonoidAlgebra.mapDomainBialgHom_id]
  exact (hopfSpec (.of k)).map_id _
theorem map_comp (g : M →+ N) (f : L →+ M) : map k (g.comp f) = map k g ≫ map k f := by
  delta map
  rw [AddMonoidAlgebra.mapDomainBialgHom_comp, ← Functor.map_comp]
  rfl
variable (L) (R : Type u) [CommRing R] [Algebra k R]
/-- On any test algebra a point of the split torus is a character valued in the units. -/
def points : (Multiplicative L →* Rˣ) ≃* ((Spec (.of R)).asOver (Spec (.of k)) ⟶ (scheme k L).X) :=
  (MonoidHom.toHomUnitsMulEquiv.symm.trans (AddMonoidAlgebra.liftMulEquiv k R L)).trans Spec.mapMulEquiv
variable {L R}
theorem points_map (f : L →+ M) (b : Multiplicative M →* Rˣ) :
    points k M R b ≫ (map k f).hom.hom = points k L R (b.comp f.toMultiplicative) := by
  apply Over.OverMorphism.ext
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  change ((AddMonoidAlgebra.lift k R M ((Units.coeHom R).comp b)).comp
    (AddMonoidAlgebra.mapDomainBialgHom k f).toAlgHom).toRingHom =
    (AddMonoidAlgebra.lift k R L ((Units.coeHom R).comp (b.comp f.toMultiplicative))).toRingHom
  apply congrArg AlgHom.toRingHom
  apply AddMonoidAlgebra.algHom_ext
  · intro x
    simp
  · exact Subsingleton.elim _ _
/-- Addition on character maps corresponds to the pointwise group law on torus morphisms. -/
theorem map_add (f g : L →+ M) :
    (map k (f+g)).hom.hom = (map k f).hom.hom * (map k g).hom.hom := by
  let R := AddMonoidAlgebra k M
  obtain ⟨b,hb⟩ := (points k M R).surjective (𝟙 _)
  have ev (f : L →+ M) : (map k f).hom.hom = points k L R (b.comp f.toMultiplicative) := by
    simpa only [hb, Category.id_comp] using points_map k f b
  rw [ev, ev f, ev g]
  exact (congrArg (points k L R) (MonoidHom.ext fun x ↦ b.map_mul _ _)).trans ((points k L R).map_mul _ _)
theorem map_zero : (map k (0 : L →+ M)).hom.hom = 1 := by
  have h := map_add k (0 : L →+ M) 0
  rw [add_zero] at h
  exact mul_left_cancel ((_root_.mul_one _).trans h) |>.symm
end
end Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction.SplitTorus
