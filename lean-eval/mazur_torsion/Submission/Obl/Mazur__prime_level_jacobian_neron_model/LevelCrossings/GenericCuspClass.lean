-- Adapted from this LOT tree, o098/x0233 at 5ba9177, Submission/Obl/Mazur__prime_level_jacobian_split_toric_reduction/LevelCrossings/GenericCuspClass.lean.
-- Adapted from this tree, o097/x0221, NodalCurve/GenericCuspClass.lean at 8059307.
import Submission.Obl.Mazur__prime_level_jacobian_neron_model.LevelCrossings.VerticalCusps
import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard.GenericJacobian
import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ConstantDescent.ConstantKummer
namespace Submission.Obl.Mazur__prime_level_jacobian_neron_model.LevelCrossings.IntegralCusps
open Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Opposite MonObj
open Submission.Lib.CurvePicard Submission.Lib.CurvePicardDiagonal
open Submission.Lib.GeometricDivisors Submission.Lib.PointedAlbanese
open Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag
open Submission.Obl.Mazur__hecke_translate_unramified_stalk.MarkedRestriction
open ArithmeticCurve MarkedProjectiveLine
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
private theorem trivial_at_test {K : Type u} [Field K] {C : Over (Spec (.of K))}
    {L : Picard.Group C.left} (h : Picard.pull (pullback.fst C.hom (geometricPoint K)) L = 1)
    {F : Type u} [Field F] [IsAlgClosed F] (t : Spec (.of F) ⟶ Spec (.of K)) :
    Picard.pull (pullback.fst C.hom t) L = 1 := by
  let := (Spec.preimage t).hom.toAlgebra
  let q : AlgebraicClosure K →ₐ[K] F := IsAlgClosed.lift
  let j := Spec.map (CommRingCat.ofHom q.toRingHom)
  have hj : j ≫ geometricPoint K = t := by
    refine Eq.trans ?_ (Spec.map_preimage t)
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext q.commutes))
  let g : pullback C.hom t ⟶ pullback C.hom (geometricPoint K) := pullback.lift
    (pullback.fst C.hom t) (pullback.snd C.hom t ≫ j) (by rw [Category.assoc,hj,pullback.condition])
  exact (congrArg (fun f ↦ Picard.pull f L) (pullback.lift_fst (f := C.hom) (g := geometricPoint K) ..)).symm.trans
    ((Picard.pull_comp_apply g _ L).trans ((congrArg (Picard.pull g) h).trans (map_one _)))
/-- The line classes of a pointed smooth proper geometrically integral curve
over a characteristic-zero field inject into the geometric line classes. -/
theorem geometric_pull_injective {K : Type u} [Field K] [CharZero K]
    {C : Over (Spec (.of K))} [GeometricallyIntegral C.hom] [SmoothOfRelativeDimension 1 C.hom]
    [IsProper C.hom] (c : Over.mk (𝟙 _) ⟶ C) :
    Function.Injective (Picard.pull (pullback.fst C.hom (geometricPoint K))) := by
  apply (injective_iff_map_eq_one _).mpr
  intro L hL
  let S := Spec (.of K)
  let T := Over.mk (𝟙 S)
  let j := geometricPoint K
  let U := Over.mk j
  let g : U ⟶ T := Over.homMk j (Category.comp_id _)
  let f := pullback.fst C.hom (𝟙 S)
  have hf {F : Type u} [Field F] {t : Spec (.of F) ⟶ S} (x : Over.mk t ⟶ T) :
      (C ◁ x).left ≫ f = pullback.fst C.hom t := Over.whiskerLeft_left_fst ..
  have : Subsingleton T.left := inferInstanceAs (Subsingleton (Spec (.of K)))
  let A : RelativePicard.classes c T := ⟨Picard.pull f L, Picard.eq_one_of_subsingleton _, by
    intro F _ _ t x
    exact ((Picard.pull_comp_apply (C ◁ x).left f L).symm.trans
      ((congrArg (fun a ↦ Picard.pull a L) (hf x)).trans (trivial_at_test hL t))).symm ▸
        (degreeZeroClasses C t).one_mem⟩
  have hg : RelativePicard.pull c g A = 1 := by
    apply Subtype.ext
    change Picard.pull (C ◁ g).left (Picard.pull f L) = 1
    exact (Picard.pull_comp_apply (C ◁ g).left f L).symm.trans
      ((congrArg (fun a ↦ Picard.pull a L) (hf g)).trans hL)
  obtain ⟨J,⟨e⟩⟩ := SemistablePicard.picard_over_field c
  let b : T ⟶ J.group.X := e.inv.app (op T) A
  have hb : g ≫ b = 1 := by
    have ee := congr($(e.inv.naturality g.op) A)
    change (e.inv.app (op U)) (RelativePicard.pull c g A) = g ≫ b at ee
    rw [hg,map_one] at ee
    exact ee.symm
  have : Epi g.left := Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ConstantDescent.field_base_epi K (AlgebraicClosure K)
  have : Epi g := Over.epi_of_epi_left _
  have hb' : b = 1 := (cancel_epi g).mp (hb.trans (MonObj.comp_one g).symm)
  have hA : A = 1 := by
    have eq := congr($(e.inv_hom_id_app (op T)) A)
    change (e.hom.app (op T)) b = A at eq
    rw [hb',map_one] at eq
    exact eq.symm
  have eq : Picard.pull f L = 1 := congrArg Subtype.val hA
  let d : C.left ⟶ pullback C.hom (𝟙 S) := pullback.lift (𝟙 _) C.hom (by simp)
  have hd : d ≫ f = 𝟙 _ := pullback.lift_fst ..
  calc L = Picard.pull (d ≫ f) L := by rw [hd,Picard.pull_id_apply]
       _ = 1 := by rw [Picard.pull_comp_apply,eq,map_one]
variable (p : ℕ) [Fact p.Prime]
attribute [local instance] integral
/-- The vertical cusp class is trivial over every characteristic-zero field,
including the actual fraction field of the strict Witt trait at the level. -/
theorem vertical_charZero (E F : EffectiveEquations (model p).left)
    (hE : ∀ y, stalkIdeal (cusp p).left.ker y =
      Ideal.span {(model p).left.presheaf.germ _ y (E.mem y) (E.sectionAt y)})
    (hF : ∀ y, stalkIdeal (zeroSection p).left.ker y =
      Ideal.span {(model p).left.presheaf.germ _ y (F.mem y) (F.sectionAt y)})
    (K : Type) [Field K] [CharZero K] :
    Picard.pull (pullback.fst (model p).hom (scalarMap ℤ K)) ((E.lineClass / F.lineClass) ^ (p - 1)) = 1 := by
  let C := fiber p ℚ
  obtain ⟨d,hd,hs⟩ := dimension_away p
  have : SmoothOfRelativeDimension 1 C.hom := hs ℚ (isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr hd))
  have : IsProper C.hom := proper_fiber p ℚ
  have : GeometricallyIntegral C.hom := integral_generic p
  let L := (E.lineClass / F.lineClass) ^ (p - 1)
  let f := pullback.fst (model p).hom (scalarMap ℤ ℚ)
  have hr : Picard.pull f L = 1 := by
    apply geometric_pull_injective (C := C) (sectionOver p ℚ)
    exact (Picard.pull_comp_apply (pullback.fst C.hom (geometricPoint ℚ)) f L).symm.trans
      ((vertical_geometric p E F hE hF).trans (map_one _).symm)
  let j := Spec.algebraMap ℚ K
  rw [← iterated_inv_fst p j, Picard.pull_comp_apply, Picard.pull_comp_apply]
  have e := congrArg (Picard.pull (pullback.fst C.hom j)) hr
  have z := congrArg (Picard.pull (iterated p j).inv.left) (e.trans (map_one _))
  exact z.trans (map_one _)
end
end Submission.Obl.Mazur__prime_level_jacobian_neron_model.LevelCrossings.IntegralCusps
