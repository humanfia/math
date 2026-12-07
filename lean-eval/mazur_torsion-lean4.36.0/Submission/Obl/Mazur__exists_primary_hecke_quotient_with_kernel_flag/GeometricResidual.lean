import Submission.Lib.PrimeEisensteinQuotient
import Submission.Lib.AbelianTorsionPoints
import Submission.Lib.AbelianQuotientPoints.PointFiniteness
import Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.ResidualIsogeny
namespace Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag
open AlgebraicGeometry CategoryTheory Limits MonObj
open Submission.Lib.PointedAlbanese Submission.Lib.GeometricDivisors
open Submission.Lib.PrimeEisensteinQuotient Submission.Lib.CuspidalTorsion
universe u
/-- Every field-valued fiber of a quasi-compact locally quasi-finite map
has finitely many points with values in the same field. -/
theorem finite_fieldPoint_fiber {K : Type u} [Field K] {V : Scheme.{u}} {X Y : Over V}
    (f : X ⟶ Y) [LocallyQuasiFinite f.left] [QuasiCompact f.left]
    (t : Spec (.of K) ⟶ V) (y : Over.mk t ⟶ Y) :
    Finite {x : Over.mk t ⟶ X // x ≫ f = y} := by
  let F : Over (Spec (.of K)) := Over.mk (pullback.snd f.left y.left)
  let D := Over.mk (𝟙 (Spec (.of K)))
  let π : F ⟶ D := Over.homMk F.hom (Category.comp_id _)
  have : LocallyQuasiFinite π.left := inferInstanceAs (LocallyQuasiFinite (pullback.snd f.left y.left))
  have : QuasiCompact π.left := inferInstanceAs (QuasiCompact (pullback.snd f.left y.left))
  have : Subsingleton (D ⟶ D) := ⟨Over.mkIdTerminal.hom_ext⟩
  have : Finite (D ⟶ D) := Finite.of_subsingleton
  have : Finite (D ⟶ F) := Submission.Lib.AbelianQuotientPoints.finite_rationalPoints_of_quasiFinite π
  let toFiber (x : {x : Over.mk t ⟶ X // x ≫ f = y}) : D ⟶ F :=
    Over.homMk (pullback.lift x.val.left (𝟙 _) (by
      rw [Category.id_comp]
      exact congrArg Over.Hom.left x.property)) (pullback.lift_snd _ _ _)
  apply Finite.of_injective toFiber
  intro x z e
  apply Subtype.ext
  apply Over.OverMorphism.ext
  simpa only [toFiber, Over.homMk_left, pullback.lift_fst] using
    congrArg (fun a : D ⟶ F ↦ a.left ≫ pullback.fst f.left y.left) e
/-- A Galois automorphism acts on the geometric points by precomposition
with its spectrum. -/
noncomputable def galoisOnPoints (A : AbelianScheme baseQ)
    (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) :
    geometricGroup A →+ geometricGroup A := by
  let j : Over.mk (geometricPoint ℚ) ⟶ Over.mk (geometricPoint ℚ) :=
    Over.homMk (Spec.map (CommRingCat.ofHom σ.toRingHom)) (by
      change Spec.map _ ≫ Spec.map _ = Spec.map _
      rw [← Spec.map_comp]
      exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext σ.commutes)))
  exact ((yonedaGrpObj A.group.X).map j.op).hom.toAdditive
/-- The image of a rational point in the additive group of geometric points. -/
noncomputable abbrev geometricAdd {B : AbelianScheme baseQ} (P : Over.mk (𝟙 baseQ) ⟶ B.group.X) :
    geometricGroup B := @Additive.ofMul (Points B.group.X) (geometric P)
/-- Extension to the algebraic closure preserves the order of a rational point. -/
theorem addOrder_geometricAdd {B : AbelianScheme baseQ} (P : Over.mk (𝟙 baseQ) ⟶ B.group.X) :
    addOrderOf (geometricAdd P) = orderOf P := by
  let j : Over.mk (geometricPoint ℚ) ⟶ Over.mk (𝟙 baseQ) :=
    Over.homMk (geometricPoint ℚ) (Category.comp_id _)
  let extP := ((yonedaGrpObj B.group.X).map j.op).hom
  have hext : Function.Injective extP := by
    intro x y e
    apply Submission.Lib.AbelianQuotientPoints.rationalPoint_injective B.group.X
    have h := congrArg (fun a : Points B.group.X ↦ a.left (IsLocalRing.closedPoint (AlgebraicClosure ℚ))) e
    change x.left (geometricPoint ℚ _) = y.left (geometricPoint ℚ _) at h
    simpa only [Subsingleton.elim (geometricPoint ℚ (IsLocalRing.closedPoint (AlgebraicClosure ℚ)))
      (IsLocalRing.closedPoint ℚ)] using h
  exact (addOrderOf_ofMul_eq_orderOf (geometric P)).trans (orderOf_injective extP hext P)
/-- The Galois action fixes the image whenever that image is a multiple
of a rational point. -/
theorem fixed_on_preimage_of_rational_cyclic {A B : AbelianScheme baseQ}
    (q : A.group ⟶ B.group) (P : Over.mk (𝟙 baseQ) ⟶ B.group.X)
    (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (x : geometricGroup A)
    (hx : onPoints q x ∈ AddSubgroup.zmultiples (geometricAdd P)) :
    onPoints q (galoisOnPoints A σ x) = onPoints q x := by
  let j : Over.mk (geometricPoint ℚ) ⟶ Over.mk (𝟙 baseQ) :=
    Over.homMk (geometricPoint ℚ) (Category.comp_id _)
  obtain ⟨n, hn⟩ := hx
  change galoisOnPoints B σ (onPoints q x) = onPoints q x
  rw [← hn, map_zsmul]
  congr 1
  change _ ≫ j ≫ P = j ≫ P
  rw [← Category.assoc]
  exact congrArg (· ≫ P) (Over.mkIdTerminal.hom_ext _ j)
end Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag
