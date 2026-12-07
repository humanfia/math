import Submission.Obl.Mazur__hecke_translate_unramified_stalk.DivisionMark
import Submission.Obl.Mazur__hecke_translate_unramified_stalk.MarkedRestriction
namespace Submission.Obl.Mazur__hecke_translate_unramified_stalk.MarkedRestriction
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory MonObj CartesianMonoidalCategory Opposite
open Bialgebra Coalgebra TensorProduct
open Submission.Lib.PointedAlbanese Submission.Lib.GeometricDivisors
open Submission.Lib.AbelianSchemeTorsion FrobeniusTorsor
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
variable (R k : Type u) [CommRing R] [CommRing k] [Algebra R k]
abbrev scalarMap := Spec.map (CommRingCat.ofHom (algebraMap R k))
/-- The affine base change with the new coefficient ring in the left tensor factor. -/
def affineFiberIso (B : Type u) [CommRing B] [Algebra R B] :
    (Over.pullback (scalarMap R k)).obj (affine R B) ≅ affine k (k ⊗[R] B) :=
  (pullbackSymmetry .. ≪≫ pullbackSpecIso' R k B).asOver (Spec (.of k))
/-- Restriction along the base change of an integral marked affine fiber. -/
def specialMark {B : Type u} [CommRing B] [Algebra R B] {X : Over (Spec (.of R))}
    (j : affine R B ⟶ X) :
    affine k (k ⊗[R] B) ⟶ (Over.pullback (scalarMap R k)).obj X :=
  (affineFiberIso R k B).inv ≫ (Over.pullback (scalarMap R k)).map j
/-- The marked affine fiber and its special fiber form the required square
over the immersion of the closed fiber of the ambient scheme. -/
theorem specialMark_square {B : Type u} [CommRing B] [Algebra R B] {X : Over (Spec (.of R))}
    (j : affine R B ⟶ X) :
    (specialMark R k j).left ≫ pullback.fst X.hom (scalarMap R k) =
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight : B →ₐ[R] k ⊗[R] B).toRingHom) ≫ j.left := by
  let i := scalarMap R k
  let F := Over.pullback i
  have h := (Submission.Lib.GroupHomExtension.base_change_square i j).w
  change ((affineFiberIso R k B).inv.left ≫ (F.map j).left) ≫ _ = _
  rw [Category.assoc, h, ← Category.assoc]
  congr 1
  change (pullbackSymmetry .. ≪≫ pullbackSpecIso' R k B).inv ≫ pullback.fst _ _ = _
  simp only [Iso.trans_inv, Category.assoc, pullbackSymmetry_inv_comp_fst, pullbackSpecIso']
  exact pullbackSpecIso_inv_snd R k B
private def affineFiberGrpIso (B : Type u) [CommRing B] [HopfAlgebra R B] :
    (Over.pullback (scalarMap R k)).mapGrp.obj ((hopfSpec (.of R)).obj (op (.of R B))) ≅
      (hopfSpec (.of k)).obj (op (.of k (k ⊗[R] B))) := by
  let F := Over.pullback (scalarMap R k)
  let H := (hopfSpec (.of R)).obj (op (.of R B))
  let M := (hopfSpec (.of k)).obj (op (.of k (k ⊗[R] B)))
  letI : GrpObj (F.obj H.X) := F.grpObjObj (G := H.X)
  let e := affineFiberIso R k B
  have he : @IsMonHom _ _ _ (F.obj H.X) M.X _ _ e.hom := by
    exact inferInstanceAs (IsMonHom ((pullbackSymmetry .. ≪≫ pullbackSpecIso' R k B).hom.asOver (Spec (.of k))))
  exact @Grp.mkIso' _ _ _ (F.obj H.X) M.X e _ _ he
variable {R k : Type u} [CommRing R] [Field k] [Algebra R k]
/-- The integral marked fiber lies over the chosen section of the curve. -/
theorem mark_projects {C : Over (Spec (.of R))} (J : AbelianScheme (Spec (.of R)))
    (b : C ⟶ J.group.X) (n : ℕ) (c : 𝟙_ (Over (Spec (.of R))) ⟶ C) (hc : c ≫ b = η[J.group.X])
    (B : CommHopfAlgCat.{u} R) (e : (hopfSpec (.of R)).obj (op B) ≅ subgroup n J) :
    (e.hom.hom.hom ≫ markFiber J b n c hc).left ≫ (pullback.fst b (power J n)).left =
      Spec.map (CommRingCat.ofHom (algebraMap R B)) ≫ c.left := by
  rw [← Over.comp_left, Category.assoc, show markFiber J b n c hc ≫ pullback.fst _ _ = _ from
    pullback.lift_fst .., ← Category.assoc]
  change (e.hom.hom.hom ≫ toUnit _).left ≫ c.left = _
  rw [toUnit_unique (e.hom.hom.hom ≫ _) (toUnit _)]
  rfl
/-- Evaluation of the counit of a lifted coordinate gives its marked value. -/
theorem marked_counit {B D : Type u} [CommRing B] [Bialgebra R B] [CommRing D] [Bialgebra k D]
    (φ : D →ₐc[k] k ⊗[R] B) (x : D) (a : B) (h : (1 : k) ⊗ₜ[R] a = φ x) :
    algebraMap R k (counit (R := R) a) = counit (R := k) x := by
  have he := (congrArg (counit (R := k)) h).trans (CoalgHomClass.counit_comp_apply φ x)
  simpa only [TensorProduct.counit_tmul, counit_one, Algebra.smul_def, _root_.mul_one] using he
/-- The coordinate homomorphism of a special witness is nonconstant, while
each coordinate extends from the marked group fiber to the special division cover. -/
theorem division_coordinates {C : Over (Spec (.of R))} (J : AbelianScheme (Spec (.of R)))
    (b : C ⟶ J.group.X) (n : ℕ) (c : 𝟙_ (Over (Spec (.of R))) ⟶ C) (hc : c ≫ b = η[J.group.X])
    (B : CommHopfAlgCat.{u} R) (e : (hopfSpec (.of R)).obj (op B) ≅ subgroup n J)
    (w : Witness (baseChange (scalarMap R k) J) ((Over.pullback (scalarMap R k)).map b) n) :
    let u := specialMark R k (e.hom.hom.hom ≫ markFiber J b n c hc)
    ∃ D : CommHopfAlgCat.{u} k, IsCocomm k D ∧ Module.Finite k D ∧ ∃ φ : D →ₐc[k] k ⊗[R] B,
      (∀ x, ∃ z, evaluation u.left z = φ x) ∧
        ¬ ∀ x, φ x = algebraMap k (k ⊗[R] B) (counit (R := k) x) := by
  let i := scalarMap R k
  let F := Over.pullback i
  obtain ⟨φ, hφ, v, hv⟩ := extension_after_baseChange J b n c hc i w
  let H := (hopfSpec (.of k)).obj (op (.of k (k ⊗[R] B)))
  let E : H ≅ F.mapGrp.obj (subgroup n J) :=
    (affineFiberGrpIso R k B).symm ≪≫ F.mapGrp.mapIso e
  have := w.commutative
  have := w.finite
  let u := specialMark R k (e.hom.hom.hom ≫ markFiber J b n c hc)
  apply coordinates_of_extension (.of k (k ⊗[R] B)) u w.target (E.hom ≫ φ) v
  · change ((affineFiberIso R k B).inv ≫ F.map (e.hom.hom.hom ≫ markFiber J b n c hc)) ≫ v =
        ((affineFiberIso R k B).inv ≫ F.map e.hom.hom.hom) ≫ φ.hom.hom
    rw [F.map_comp, Category.assoc, Category.assoc, hv, Category.assoc]
  · intro he
    exact hφ ((cancel_epi E.hom.hom.hom).mp (he.trans (comp_one _).symm))
end
end Submission.Obl.Mazur__hecke_translate_unramified_stalk.MarkedRestriction
