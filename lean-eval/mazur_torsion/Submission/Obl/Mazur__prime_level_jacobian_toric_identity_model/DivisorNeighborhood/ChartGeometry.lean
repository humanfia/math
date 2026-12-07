import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.DivisorNeighborhood.ModularEtale
import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard.ModularFunctions
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.HilbertFamily
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.DivisorNeighborhood
open AlgebraicGeometry CategoryTheory Limits
open Submission.Lib.CurvePicard Submission.Lib.CurvePicardDiagonal
open Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
open Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.ArithmeticCurve
open Submission.Obl.Mazur__hecke_translate_unramified_stalk.MarkedRestriction
open HilbertChart SemistablePicard
open scoped TensorProduct
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra AddCommGroup.toIntModule
attribute [local instance 2100] Algebra.toModule
set_option backward.isDefEq.respectTransparency false
variable (p : ℕ) [Fact p.Prime]
abbrev finiteMark (R : Type) [CommRing R] := specialMark ℤ R (inclusion p 0)
theorem finiteMark_open (R : Type) [CommRing R] : IsOpenImmersion (finiteMark p R).left := by
  let f := inclusion p 0
  let F := Over.pullback (scalarMap ℤ R)
  have h : IsOpenImmersion f.left := open_inclusion p 0
  have : IsOpenImmersion (F.map f).left :=
    MorphismProperty.of_isPullback (Submission.Lib.GroupHomExtension.base_change_square _ f).flip h
  change IsOpenImmersion ((affineFiberIso ℤ R (chartOrder p 0)).inv.left ≫ (F.map f).left)
  infer_instance
def localizedOpen (R : Type) [CommRing R] (s : finiteOrder p R) :
    AffineOpen (fiber p R) (Localization.Away s) where
  j := Spec.map (CommRingCat.ofHom (algebraMap (finiteOrder p R) (Localization.Away s))) ≫ (finiteMark p R).left
  openImmersion := by
    have := finiteMark_open p R
    have := Scheme.isOpenImmersion_SpecMap_localizationAway (R := .of (finiteOrder p R)) s
    infer_instance
  over_base := by
    rw [Category.assoc,(finiteMark p R).w]
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    rfl
variable {R S : Type} [CommRing R] [Field S]
set_option maxHeartbeats 600000 in
theorem finiteMark_change (c : R →+* S) :
    (finiteMark p S).left ≫ ModularAdicPicard.change p c =
      Spec.map (CommRingCat.ofHom (orderReduction p c).toRingHom) ≫ (finiteMark p R).left := by
  apply pullback.hom_ext
  · rw [Category.assoc,Category.assoc,specialMark_square]
    change (finiteMark p S).left ≫ (pullback.lift _ _ _) ≫ pullback.fst _ _ = _
    rw [pullback.lift_fst,specialMark_square,← Category.assoc,← Spec.map_comp]
    apply congrArg (· ≫ (inclusion p 0).left)
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro b
    change (1:S) ⊗ₜ[ℤ] b = c 1 ⊗ₜ[ℤ] b
    rw [map_one]
  · rw [Category.assoc,Category.assoc]
    change (finiteMark p S).left ≫ (pullback.lift _ _ _) ≫ pullback.snd _ _ = _
    rw [pullback.lift_snd,← Category.assoc]
    change ((finiteMark p S).left ≫ (fiber p S).hom) ≫ Spec.map _ =
      Spec.map _ ≫ (finiteMark p R).left ≫ (fiber p R).hom
    have hS := (finiteMark p S).w
    have hR := (finiteMark p R).w
    change (finiteMark p S).left ≫ (fiber p S).hom = _ at hS
    change (finiteMark p R).left ≫ (fiber p R).hom = _ at hR
    rw [hS,hR]
    change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
    rw [←Spec.map_comp,←Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    rintro z
    change c z ⊗ₜ[ℤ] (1 : chartOrder p 0) = c z ⊗ₜ[ℤ] _
    rfl
end
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.DivisorNeighborhood
