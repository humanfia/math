import Submission.Lib.GeometricDivisorDescent
namespace Submission.Obl.Mazur__abelian_hom_of_geometric_divisor_relations
open AlgebraicGeometry CategoryTheory CartesianMonoidalCategory MonoidalCategory MonObj
open Submission.Lib.PointedAlbanese Submission.Lib.GeometricDivisors
open Submission.Lib.GeometricDivisorDescent
universe u
variable {K : Type u} [Field K] {X : Over (Spec (.of K))}
  {A B : AbelianScheme (Spec (.of K))} {a : X ⟶ A.group.X} {f : X ⟶ B.group.X}
/-- A pair of divisor evaluations on a common smooth geometrically irreducible parameter variety.
The section over the identity allows either summand to be omitted when adding families. -/
structure DivisorFamily (a : X ⟶ A.group.X) (f : X ⟶ B.group.X) where
  V : Over (Spec (.of K))
  smooth : Smooth V.hom
  irred : GeometricallyIrreducible V.hom
  q : V ⟶ A.group.X
  r : V ⟶ B.group.X
  base : 𝟙_ _ ⟶ V
  base_q : base ≫ q = 1
  E : Points V → DivisorZero X
  eval_q : ∀ v, v ≫ q = value A a (E v)
  eval_r : ∀ v, v ≫ r = value B f (E v)
variable {S : Scheme.{u}} {U V W G : Over S} [GrpObj G]
/-- The group product of two independent families. -/
noncomputable def productMap (p : U ⟶ G) (q : V ⟶ G) : U ⊗ V ⟶ G :=
  (fst U V ≫ p) * (snd U V ≫ q)
lemma lift_productMap (p : U ⟶ G) (q : V ⟶ G) (x : W ⟶ U) (y : W ⟶ V) :
    lift x y ≫ productMap p q = (x ≫ p) * (y ≫ q) := by
  simp [productMap, comp_mul]
attribute [local instance] DivisorFamily.smooth DivisorFamily.irred
lemma value_add (A : AbelianScheme (Spec (.of K))) (a : X ⟶ A.group.X)
    (D E : DivisorZero X) : value A a (D + E) = value A a D * value A a E :=
  (valueHom A a).map_mul (Multiplicative.ofAdd D) (Multiplicative.ofAdd E)
lemma value_zsmul (A : AbelianScheme (Spec (.of K))) (a : X ⟶ A.group.X)
    (n : ℤ) (D : DivisorZero X) : value A a (n • D) = (value A a D) ^ n :=
  (valueHom A a).map_zpow (Multiplicative.ofAdd D) n
/-- The sum of the divisors in two families, on the product of the parameter schemes. -/
noncomputable def DivisorFamily.add (F H : DivisorFamily a f) : DivisorFamily a f where
  V := F.V ⊗ H.V
  smooth := by rw [Over.tensorObj_hom]; infer_instance
  irred := by rw [Over.tensorObj_hom]; apply GeometricallyIrreducible.comp
  q := productMap F.q H.q
  r := productMap F.r H.r
  base := lift F.base H.base
  base_q := by rw [lift_productMap, F.base_q, H.base_q, _root_.one_mul]
  E := fun v => F.E (v ≫ fst _ _) + H.E (v ≫ snd _ _)
  eval_q := by
    intro v
    rw [productMap, comp_mul, value_add, ← F.eval_q, ← H.eval_q, Category.assoc, Category.assoc]
  eval_r := by
    intro v
    rw [productMap, comp_mul, value_add, ← F.eval_r, ← H.eval_r, Category.assoc, Category.assoc]
variable {c : Over.mk (𝟙 _) ⟶ X}
private lemma value_multiple_difference (A : AbelianScheme (Spec (.of K))) (a : X ⟶ A.group.X)
    (ha : c ≫ a = η[A.group.X]) (n : ℤ) (x : Points X) :
    x ≫ a ^ n = value A a (n • pointDifference x (toUnit _ ≫ c)) := by
  rw [value_zsmul, value_pointDifference, Category.assoc, ha,
    show toUnit _ ≫ η[A.group.X] = (1 : Points A.group.X) by rfl, div_one, GrpObj.comp_zpow]
/-- The one-parameter family of multiples of the difference from the marked point. -/
noncomputable def DivisorFamily.multiple [Smooth X.hom]
    [GeometricallyIrreducible X.hom] (ha : c ≫ a = η[A.group.X])
    (hf : c ≫ f = η[B.group.X]) (n : ℤ) : DivisorFamily a f where
  V := X
  smooth := inferInstance
  irred := inferInstance
  q := a ^ n
  r := f ^ n
  base := c
  base_q := by rw [GrpObj.comp_zpow, ha, one_eq_one, one_zpow]
  E := fun x => n • pointDifference x (toUnit _ ≫ c)
  eval_q := value_multiple_difference A a ha n
  eval_r := value_multiple_difference B f hf n
/-- Every divisor value is achieved by some finite product of one-parameter families. -/
lemma exists_family_of_value [Smooth X.hom] [GeometricallyIrreducible X.hom]
    (ha : c ≫ a = η[A.group.X]) (hf : c ≫ f = η[B.group.X]) (D : DivisorZero X) :
    ∃ (F : DivisorFamily a f) (v : Points F.V), v ≫ F.q = value A a D := by
  classical
  let := A.commutative
  let P (z : Points A.group.X) := ∃ (F : DivisorFamily a f) (v : Points F.V), v ≫ F.q = z
  change P (∏ x ∈ D.val.support, (x ≫ a) ^ D.val x)
  apply Finset.prod_induction
  · rintro _ _ ⟨F, x, rfl⟩ ⟨H, y, rfl⟩
    exact ⟨F.add H, lift x y, lift_productMap ..⟩
  · let F := DivisorFamily.multiple ha hf 0
    exact ⟨F, toUnit _ ≫ F.base, by rw [Category.assoc, F.base_q, comp_one]⟩
  · intro x _
    exact ⟨DivisorFamily.multiple ha hf (D.val x), x, GrpObj.comp_zpow ..⟩
end Submission.Obl.Mazur__abelian_hom_of_geometric_divisor_relations
