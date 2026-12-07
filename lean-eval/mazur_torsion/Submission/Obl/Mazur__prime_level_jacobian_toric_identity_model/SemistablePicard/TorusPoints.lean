import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard.TorusNaturality
import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction.SplitTorus
import Submission.Lib.SplitToricReduction
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard
open AlgebraicGeometry CategoryTheory MonoidalCategory
open Submission.Lib.SplitToricReduction
open Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.ScalarCover
open Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction
open LevelCrossings
open scoped CategoryTheory.Obj
noncomputable section
universe u
def latticeUnits (ι U : Type*) [CommGroup U] : (ι → U) ≃* (Multiplicative (FreeAbelianGroup ι) →* U) :=
  AddEquiv.toMultiplicative ((FreeAbelianGroup.liftAddEquiv (α := ι) (G := Additive U)).trans
    AddMonoidHom.toMultiplicativeLeftAddEquiv)
theorem latticeUnits_generator {ι U : Type*} [CommGroup U] (f : ι → U) (i : ι) :
    latticeUnits ι U f (Multiplicative.ofAdd (FreeAbelianGroup.of i)) = f i :=
  FreeAbelianGroup.lift_apply_of (Additive.ofMul ∘ f) i
theorem latticeUnits_natural {ι U V : Type*} [CommGroup U] [CommGroup V] (m : U →* V) (f : ι → U) :
    latticeUnits ι V (fun i ↦ m (f i)) = m.comp (latticeUnits ι U f) := by
  apply (latticeUnits ι V).symm.injective
  rw [MulEquiv.symm_apply_apply]
  funext i
  exact congrArg m (latticeUnits_generator f i).symm
theorem points_baseChange {k L A B : Type u} [Field k] [AddCommGroup L]
    [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] (h : A →ₐ[k] B) (χ : Multiplicative L →* Aˣ) :
    specMap h ≫ SplitTorus.points k L A χ =
      SplitTorus.points k L B ((Units.map h.toRingHom.toMonoidHom).comp χ) := by
  apply Over.OverMorphism.ext
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  change (h.comp (AddMonoidAlgebra.lift k A L ((Units.coeHom A).comp χ))).toRingHom =
    (AddMonoidAlgebra.lift k B L ((Units.coeHom B).comp ((Units.map h.toRingHom.toMonoidHom).comp χ))).toRingHom
  apply congrArg AlgHom.toRingHom
  apply AddMonoidAlgebra.algHom_ext
  · intro x
    simp
  · exact Subsingleton.elim _ _
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [IsAlgClosed k] [CharP k p] [Algebra (ZMod p) k]
    (M : TorusMark p k)
abbrev TorusMark.lattice := FreeAbelianGroup {i : nodeSet M.P // i ≠ M.origin}
omit [IsAlgClosed k] [CharP k p] [Algebra (ZMod p) k] in
theorem TorusMark.lattice_free : Module.Free ℤ M.lattice := Module.Free.of_basis (FreeAbelianGroup.basis _)
omit [IsAlgClosed k] [CharP k p] [Algebra (ZMod p) k] in
theorem TorusMark.lattice_finite : Module.Finite ℤ M.lattice := by
  classical
  exact Module.Finite.of_basis (FreeAbelianGroup.basis _)
open CategoryTheory.MonObj
def TorusMark.points (A : Type) [CommRing A] [Algebra k A] [_root_.IsReduced A] :
    M.classes A ≃* (affine k A ⟶ (splitTorus k M.lattice).X) :=
  (M.coordinates A).trans ((latticeUnits _ Aˣ).trans (SplitTorus.points k M.lattice A))
theorem TorusMark.points_natural {A B : Type} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    [_root_.IsReduced A] [_root_.IsReduced B] (h : A →ₐ[k] B) (L : M.classes A) :
    M.points B (M.pull h L) = specMap h ≫ M.points A L := by
  change SplitTorus.points k M.lattice B (latticeUnits _ Bˣ (M.coordinates B (M.pull h L))) =
    specMap h ≫ SplitTorus.points k M.lattice A (latticeUnits _ Aˣ (M.coordinates A L))
  rw [M.coordinates_natural,latticeUnits_natural,points_baseChange]
end
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard
