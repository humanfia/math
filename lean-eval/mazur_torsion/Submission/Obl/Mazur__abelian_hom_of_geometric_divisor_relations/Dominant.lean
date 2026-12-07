import Submission.Obl.Mazur__abelian_hom_of_geometric_divisor_relations.Families
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
namespace Submission.Obl.Mazur__abelian_hom_of_geometric_divisor_relations
open AlgebraicGeometry CategoryTheory CartesianMonoidalCategory MonoidalCategory MonObj
open Submission.Lib.PointedAlbanese Submission.Lib.GeometricDivisors
universe u
variable {K : Type u} [Field K] {X : Over (Spec (.of K))}
  {A B : AbelianScheme (Spec (.of K))} {a : X ⟶ A.group.X} {f : X ⟶ B.group.X}
/-- A nonempty open in a scheme locally of finite type over a field contains
the image of a point over its algebraic closure. -/
lemma geometric_point_in_open {Y : Over (Spec (.of K))} [LocallyOfFiniteType Y.hom]
    (U : Y.left.Opens) (hU : (U : Set Y.left).Nonempty) :
    ∃ z : Points Y, z.left (IsLocalRing.closedPoint (AlgebraicClosure K)) ∈ U := by
  let W := Over.mk (U.ι ≫ Y.hom)
  let j : W ⟶ Y := Over.homMk U.ι rfl
  have : Subsingleton (𝟙_ (Over (Spec (.of K)))).left := inferInstanceAs (Subsingleton (Spec (.of K)))
  have : Surjective (toUnit W).left := ⟨fun s => ⟨⟨_, hU.some_mem⟩, Subsingleton.elim _ s⟩⟩
  have : LocallyOfFiniteType (toUnit W).left := inferInstanceAs (LocallyOfFiniteType (U.ι ≫ Y.hom))
  obtain ⟨w, _⟩ := Submission.Lib.AbelianTorsionPoints.lift_geometric_points_of_surjective
    (toUnit W) (geometricPoint K) (toUnit _)
  exact ⟨w ≫ j, (w.left (IsLocalRing.closedPoint (AlgebraicClosure K))).2⟩
attribute [local instance] DivisorFamily.irred
local instance (F : DivisorFamily a f) : IrreducibleSpace F.V.left :=
  GeometricallyIrreducible.irreducibleSpace_of_subsingleton F.V.hom
private noncomputable def genericImage (F : DivisorFamily a f) : A.group.X.left :=
  F.q.left (genericPoint F.V.left)
/-- Factoring a family through a second family gives a specialization of generic images. -/
private lemma genericImage_le_of_factor {F H : DivisorFamily a f} (i : F.V ⟶ H.V)
    (hi : i ≫ H.q = F.q) : genericImage F ≤ genericImage H := by
  change _ ⤳ F.q.left (genericPoint F.V.left)
  rw [← hi]
  exact (genericPoint_specializes (i.left (genericPoint F.V.left))).map H.q.left.continuous
private lemma genericImage_le_sum (F H : DivisorFamily a f) :
    genericImage F ≤ genericImage (F.add H) ∧ genericImage H ≤ genericImage (F.add H) := by
  constructor
  · apply genericImage_le_of_factor (lift (𝟙 _) (toUnit _ ≫ H.base))
    change _ ≫ productMap F.q H.q = F.q
    rw [lift_productMap, Category.id_comp, Category.assoc, H.base_q, comp_one, _root_.mul_one]
  · apply genericImage_le_of_factor (lift (toUnit _ ≫ F.base) (𝟙 _))
    change _ ≫ productMap F.q H.q = H.q
    rw [lift_productMap, Category.id_comp, Category.assoc, F.base_q, comp_one, _root_.one_mul]
private lemma coheight_finite {Y : Scheme.{u}} [IsLocallyNoetherian Y] (y : Y) :
    Order.coheight y < ⊤ := by
  have h := ringKrullDim_lt_top (R := Y.presheaf.stalk y)
  rw [ringKrullDim_stalk_eq_coheight, ← WithBot.coe_top] at h
  exact WithBot.coe_lt_coe.mp h
/-- Minimize the codimension of the generic image. Adding any further family gives a
generalization, so minimality forces it to be the same point. -/
lemma exists_dominant_family [Smooth X.hom] [GeometricallyIrreducible X.hom]
    {c : Over.mk (𝟙 _) ⟶ X} (ha : c ≫ a = η[A.group.X]) (hf : c ≫ f = η[B.group.X])
    (hs : Function.Surjective (value A a)) :
    ∃ F : DivisorFamily a f, IsDominant F.q.left := by
  have := A.smooth
  have := LocallyOfFiniteType.isLocallyNoetherian A.group.X.hom
  have : Nonempty (DivisorFamily a f) := ⟨DivisorFamily.multiple ha hf 1⟩
  let codim (F : DivisorFamily a f) := Order.coheight (genericImage F)
  let F := Function.argmin codim
  have hmax (H : DivisorFamily a f) : genericImage H ≤ genericImage F := by
    obtain ⟨hF, hH⟩ := genericImage_le_sum F H
    refine hH.trans ?_
    by_contra hnot
    have hlt : genericImage F < genericImage (F.add H) := ⟨hF, hnot⟩
    exact Function.not_lt_argmin codim (F.add H)
      (Order.coheight_strictAnti hlt (coheight_finite _))
  refine ⟨F, ⟨dense_iff_inter_open.mpr ?_⟩⟩
  intro U hopen hU
  obtain ⟨z, hz⟩ := geometric_point_in_open (Y := A.group.X) ⟨U, hopen⟩ hU
  obtain ⟨D, hD⟩ := hs z
  obtain ⟨H, v, hv⟩ := exists_family_of_value ha hf D
  have h : genericImage H ⤳ z.left (IsLocalRing.closedPoint (AlgebraicClosure K)) := by
    rw [← hD, ← hv]
    exact (genericPoint_specializes _).map H.q.left.continuous
  exact ⟨genericImage F, Specializes.mem_open (Specializes.trans (hmax H) h)
    hopen hz, ⟨_, rfl⟩⟩
end Submission.Obl.Mazur__abelian_hom_of_geometric_divisor_relations
