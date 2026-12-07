import Submission.Obl.Mazur__abelian_prime_torsion_simple_quotient.Descent
import Submission.Obl.Mazur__abelian_prime_torsion_simple_quotient.Extension
import Submission.Obl.Mazur__abelian_prime_torsion_simple_quotient.Slice
import Submission.Obl.Mazur__abelian_prime_torsion_simple_quotient.Fiber
import Submission.Lib.GroupSchemePower
namespace Submission.Obl.Mazur__abelian_prime_torsion_simple_quotient
open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj
open IsLocalRing TopologicalSpace
open Submission.Lib.PointedAlbanese
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {S : Scheme.{u}}
private abbrev genericBase (A : Over S) [IsIntegral A.left] :=
  A.left.fromSpecStalk (genericPoint A.left) ≫ A.hom
private abbrev genericPointMap (A : Over S) [IsIntegral A.left] :
    Over.mk (genericBase A) ⟶ A := Over.homMk (A.left.fromSpecStalk (genericPoint A.left))
private theorem factor_generic {A : Over S} [IsIntegral A.left] {E : Type u} [Field E]
    {s : Spec (.of E) ⟶ S} (b : Over.mk s ⟶ A) [IsDominant b.left] :
    ∃ v : Over.mk s ⟶ Over.mk (genericBase A), v ≫ genericPointMap A = b := by
  let z := b.left (closedPoint E)
  have : Nonempty (Over.mk s).left := ⟨closedPoint E⟩
  have hr : Set.range b.left = {z} := Set.range_eq_singleton (fun x ↦
    congrArg b.left (Subsingleton.elim (α := Spec (.of E)) x _))
  have hz : IsGenericPoint z Set.univ := by
    change closure {z} = Set.univ; rw [← hr]; exact b.left.denseRange.closure_eq
  have he : z = genericPoint A.left := hz.eq (genericPoint_spec _)
  have at_point (y : A.left) (h : z = y) :
      ∃ t : Spec (.of E) ⟶ Spec (A.left.presheaf.stalk y), t ≫ A.left.fromSpecStalk y = b.left := by
    subst y
    exact ⟨_, Scheme.Spec_stalkClosedPointTo_fromSpecStalk _⟩
  obtain ⟨t, ht⟩ := at_point _ he
  refine ⟨Over.homMk t (by change t ≫ _ ≫ A.hom = s; rw [← Category.assoc, ht]; exact b.w),
    Over.OverMorphism.ext ht⟩
/-- The trace on the generic finite slice extends over the abelian variety.
Its evaluations on all dominant geometric points are the corresponding fiber sums. -/
private theorem regular_trace {K : Type u} [Field K] [CharZero K]
    (A D : AbelianScheme (Spec (.of K))) [IsCommMonObj D.group.X] {X : Over (Spec (.of K))}
    (q : X ⟶ A.group.X) (w : X ⟶ D.group.X)
    [IsIntegral A.group.X.left] (U : A.group.X.left.Opens) (hU : genericPoint A.group.X.left ∈ U)
    (hq : genericPoint A.group.X.left ∈ Set.range q.left) [IsFinite (q.left ∣_ U)] :
    ∃ (n : ℕ) (_ : 0 < n) (g : A.group.X ⟶ D.group.X), ∀ (E : Type u) [Field E] [IsAlgClosed E]
        (s : Spec (.of E) ⟶ Spec (.of K)) (b : Over.mk s ⟶ A.group.X) (_ : IsDominant b.left),
        ∃ e : Fin n ≃ Lifts q b, b ≫ g = ∏ j, (e j).val ≫ w := by
  have := A.smooth
  have := A.proper
  have := Submission.Lib.AbelianRigidity.geometricallyIntegral_abelianScheme A
  have := D.proper
  let a := genericPointMap A.group.X
  let F := A.group.X.left.functionField
  have : CharZero F := RingHom.charZero_iff (Spec.preimage (genericBase A.group.X)).hom.injective |>.mp inferInstance
  have ha : a.left (closedPoint F) = genericPoint A.group.X.left := Scheme.fromSpecStalk_closedPoint
  obtain ⟨n, hn, r, H⟩ := trace_finite_fiber (F := F) q w a U (ha ▸ hU) (ha ▸ hq)
  let p := Scheme.PartialMap.ofFromSpecStalk A.group.X.hom D.group.X.hom r.left r.w
  have hp : p.IsOver A.group.X.hom D.group.X.hom := ⟨Scheme.PartialMap.ofFromSpecStalk_comp _ _ _ _⟩
  obtain ⟨g, hg⟩ := extend_to_proper_group A.group.X D.group.X p
  have hag : a ≫ g = r := by
    apply Over.OverMorphism.ext
    have hx := Scheme.PartialMap.mem_domain_ofFromSpecStalk A.group.X.hom D.group.X.hom r.left r.w
    change A.group.X.left.fromSpecStalk (genericPoint _) ≫ g.left = r.left
    rw [← p.domain.fromSpecStalkOfMem_ι (genericPoint _) hx, Category.assoc, hg]
    exact Scheme.PartialMap.fromSpecStalkOfMem_ofFromSpecStalk _ _ _ _
  refine ⟨n, hn, g, fun E _ _ s b hb ↦ ?_⟩
  obtain ⟨v, rfl⟩ := factor_generic b
  obtain ⟨e, he⟩ := H E s v
  exact ⟨e, (Category.assoc ..).trans ((congrArg (v ≫ ·) hag).trans he)⟩
private def translateLifts {A D Z T : Over S} [GrpObj A] [GrpObj D] (m : D ⟶ A) [IsMonHom m]
    (i : Z ⟶ A) (a : T ⟶ A) (t : T ⟶ D) :
    Lifts (sliceSum m i) a ≃ Lifts (sliceSum m i) ((t ≫ m) * a) where
  toFun b := ⟨lift (t * (b.val ≫ fst D Z)) (b.val ≫ snd D Z), by
    apply Eq.trans _ (congrArg ((t ≫ m) * ·) b.2)
    simp [sliceSum, comp_mul, mul_comp, _root_.mul_assoc]⟩
  invFun b := ⟨lift (t⁻¹ * (b.val ≫ fst D Z)) (b.val ≫ snd D Z), by
    have e := b.2
    simp only [sliceSum, comp_mul] at e ⊢
    rw [lift_fst_assoc, lift_snd_assoc, mul_comp, GrpObj.inv_comp, _root_.mul_assoc]
    simpa only [Category.assoc, inv_mul_cancel_left] using congrArg ((t ≫ m)⁻¹ * ·) e⟩
  left_inv b := Subtype.ext (by ext1 <;> simp)
  right_inv b := Subtype.ext (by ext1 <;> simp)
private theorem translated_sum {A D Z T : Over S} [GrpObj A] [GrpObj D] [IsCommMonObj D]
    (m : D ⟶ A) [IsMonHom m] (i : Z ⟶ A) (a : T ⟶ A) (t : T ⟶ D) {n : ℕ}
    (e : Fin n ≃ Lifts (sliceSum m i) a) (e' : Fin n ≃ Lifts (sliceSum m i) ((t ≫ m) * a)) :
    (∏ j, (e' j).val ≫ fst D Z) = t ^ n * ∏ j, (e j).val ≫ fst D Z := by
  let perm := (e.trans (translateLifts m i a t)).trans e'.symm
  rw [← Equiv.prod_comp perm (fun j ↦ (e' j).val ≫ fst D Z)]
  simp only [perm, Equiv.trans_apply, Equiv.apply_symm_apply, translateLifts, Equiv.coe_fn_mk,
    lift_fst, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
private theorem surjective_of_section {P Q : Over S} (f : P ⟶ Q) (s : Q ⟶ P)
    (hs : s ≫ f = 𝟙 Q) : Surjective f.left :=
  ⟨fun x ↦ ⟨s.left x, congrArg (fun h : Q ⟶ Q ↦ h.left x) hs⟩⟩
/-- The trace on a transverse slice to the image of a finite homomorphism
is nonconstant. Translating by a point of the source translates the trace
by a positive multiple of that point. -/
theorem finite_hom_reciprocity : FiniteHomReciprocity := by
  intro D A m hm hD
  let X := A.group.X
  let Y := D.group.X
  have := A.proper
  have := A.smooth
  have := D.proper
  have := D.smooth
  have := D.commutative
  have := Submission.Lib.AbelianRigidity.geometricallyIntegral_abelianScheme A
  have := Submission.Lib.AbelianRigidity.geometricallyIntegral_abelianScheme D
  have := GeometricallyIntegral.isIntegral_of_subsingleton X.hom
  have := GeometricallyIntegral.isIntegral_of_subsingleton Y.hom
  have := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have := LocallyOfFiniteType.isLocallyNoetherian Y.hom
  have := QuasiCompact.compactSpace_of_compactSpace X.hom
  have : IsNoetherian X.left := ⟨⟩
  obtain ⟨Z,i,U,hU,hq,hfin⟩ := exists_finite_slice m.hom.hom (genericPoint X.left)
  obtain ⟨n,hn,g,H⟩ := regular_trace A D (sliceSum m.hom.hom i) (fst Y Z) U hU hq
  let c := η[X] ≫ g
  let f := g / (toUnit X ≫ c)
  have hf : η[X] ≫ f = η[Y] := by
    rw [show f = _ / _ from rfl, GrpObj.comp_div, ← Category.assoc,
      toUnit_unique (η[X] ≫ toUnit X) (𝟙 _), Category.id_comp]
    exact (div_self' c).trans (MonObj.one_eq_one Y).symm
  have := Submission.Lib.AbelianRigidity.isMonHom_of_pointed_abelianScheme f hf
  refine ⟨Grp.homMk f, ?_⟩
  change f ≠ 1
  intro hz
  have hg : g = toUnit X ≫ c := div_eq_one.mp hz
  let P := X ⊗ Y
  have : IsIntegral P.left := inferInstanceAs (IsIntegral (Limits.pullback X.hom Y.hom))
  let z := genericPoint P.left
  let E := AlgebraicClosure (P.left.residueField z)
  let geom := Spec.map (CommRingCat.ofHom (algebraMap (P.left.residueField z) E)) ≫ P.left.fromSpecResidueField z
  let s := geom ≫ P.hom
  let p : Over.mk s ⟶ P := Over.homMk geom
  have : IsDominant p.left := by
    refine ⟨(dense_iff_closure_eq.mpr (genericPoint_spec P.left)).mono (Set.singleton_subset_iff.mpr ?_)⟩
    exact ⟨closedPoint E, P.left.fromSpecResidueField_apply z _⟩
  let a := p ≫ fst X Y
  let t := p ≫ snd X Y
  let δ := (snd X Y ≫ m.hom.hom) * fst X Y
  let a' := (t ≫ m.hom.hom) * a
  have eδ : p ≫ δ = a' := by simp [δ, a', a, t, comp_mul]
  have : Surjective (fst X Y).left := surjective_of_section _ (lift (𝟙 X) (1 : X ⟶ Y)) (lift_fst ..)
  have : Surjective (snd X Y).left := surjective_of_section _ (lift (1 : Y ⟶ X) (𝟙 Y)) (lift_snd ..)
  have : Surjective δ.left := surjective_of_section _ (lift (𝟙 X) (1 : X ⟶ Y)) (by
    simp [δ, comp_mul]; exact lift_fst ..)
  have : IsDominant a.left := inferInstanceAs (IsDominant (p.left ≫ (fst X Y).left))
  have : IsDominant t.left := inferInstanceAs (IsDominant (p.left ≫ (snd X Y).left))
  have : IsDominant a'.left := eδ ▸ inferInstanceAs (IsDominant (p.left ≫ δ.left))
  obtain ⟨e, he⟩ := H E s a inferInstance
  obtain ⟨e', he'⟩ := H E s a' inferInstance
  have hsum : a' ≫ g = t ^ n * (a ≫ g) :=
    he'.trans ((translated_sum m.hom.hom i a t e e').trans (congrArg (t ^ n * ·) he.symm))
  have same : a' ≫ g = a ≫ g := (congrArg (a' ≫ ·) hg).trans <|
    (show a' ≫ toUnit X ≫ c = a ≫ toUnit X ≫ c by
      rw [← Category.assoc a' (toUnit X) c, ← Category.assoc a (toUnit X) c]
      exact congrArg (· ≫ c) (toUnit_unique _ _)).trans (congrArg (a ≫ ·) hg.symm)
  have ht : t ^ n = 1 := mul_right_cancel (hsum.symm.trans (same.trans (_root_.one_mul _).symm))
  let d := (𝟙 Y : Y ⟶ Y) ^ n
  have hd : d = 1 := Submission.Lib.SmoothCurveExtension.restrict_injective t (by
    change t ≫ (𝟙 Y : Y ⟶ Y) ^ n = t ≫ 1
    simpa only [comp_pow, Category.comp_id, comp_one] using ht)
  have : Surjective d.left := Submission.Lib.GroupSchemePower.surjective_power_of_irreducible Y n
    (Nat.cast_ne_zero.mpr hn.ne')
  apply hD
  apply Submission.Lib.SmoothCurveExtension.restrict_injective d
  change d ≫ (𝟙 Y : Y ⟶ Y) = d ≫ (1 : Y ⟶ Y)
  simpa only [Category.comp_id, comp_one] using hd
end
end Submission.Obl.Mazur__abelian_prime_torsion_simple_quotient
