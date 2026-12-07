import Submission.Lib.EtaleGroupPower.FirstOrder
namespace Submission.Lib.EtaleGroupPower
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
universe u
/-- An affine test scheme over the ground field. -/
noncomputable def algebraTest (k C : Type u) [Field k] [CommRing C] [Algebra k C] : Over (Spec (.of k)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k C)))
/-- The change of affine test scheme induced by an algebra map. -/
noncomputable def algebraTestMap {k B C : Type u} [Field k] [CommRing B] [CommRing C]
    [Algebra k B] [Algebra k C] (a : B →ₐ[k] C) : algebraTest k C ⟶ algebraTest k B :=
  Over.homMk (Spec.map (CommRingCat.ofHom a.toRingHom)) (by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]; apply congrArg Spec.map
    exact CommRingCat.hom_ext (RingHom.ext a.commutes))
variable {k C : Type u} [Field k] [CommRing C] [Algebra k C] (I : Ideal C)
local instance : Module kᵐᵒᵖ I := Module.compHom I (RingEquiv.toOpposite k).symm.toRingHom
local instance : IsCentralScalar k I := ⟨fun _ _ ↦ rfl⟩
private theorem square_zero_product (hI : I ^ 2 = ⊥) (a b : I) : (a : C) * b = 0 := by
  have h := Ideal.mul_mem_mul a.property b.property
  simpa only [← pow_two, hI, Ideal.mem_bot] using h
/-- Evaluation of a square-zero tangent vector in an actual square-zero ideal. -/
noncomputable def squareZeroEvaluation (hI : I ^ 2 = ⊥) : TrivSqZeroExt k I →ₐ[k] C :=
  TrivSqZeroExt.liftEquivOfComm ⟨I.subtype.restrictScalars k, square_zero_product I hI⟩
private theorem squareZeroEvaluation_apply (hI : I ^ 2 = ⊥) (z : TrivSqZeroExt k I) :
    squareZeroEvaluation I hI z = algebraMap k C z.fst + z.snd := by
  simp [squareZeroEvaluation, TrivSqZeroExt.lift_def]
/-- A map reducing in a square-zero quotient to a given augmentation factors
through a trivial square-zero extension of the ground field. -/
private noncomputable def squareZeroFactor {B : Type u} [CommRing B] (hI : I^2 = ⊥)
    (a : B →+* k) (b : B →+* C)
    (h : ∀ x, Ideal.Quotient.mk I (b x) = Ideal.Quotient.mk I (algebraMap k C (a x))) :
    B →+* TrivSqZeroExt k I where
  toFun x := (a x, ⟨b x - algebraMap k C (a x), Ideal.Quotient.eq.mp (h x)⟩)
  map_zero' := TrivSqZeroExt.ext (map_zero _) (Subtype.ext (by simp))
  map_one' := TrivSqZeroExt.ext (map_one _) (Subtype.ext (by simp))
  map_add' x y := TrivSqZeroExt.ext (map_add _ x y) (Subtype.ext (by
    change b (x+y) - algebraMap k C (a (x+y)) = (b x - algebraMap k C (a x)) + (b y - algebraMap k C (a y))
    simp; abel))
  map_mul' x y := TrivSqZeroExt.ext (map_mul _ x y) (Subtype.ext (by
    change b (x*y) - algebraMap k C (a (x*y)) = a x • (b y - algebraMap k C (a y)) + a y • (b x - algebraMap k C (a x))
    simp only [map_mul, Algebra.smul_def]
    have hxy := square_zero_product I hI ⟨_, Ideal.Quotient.eq.mp (h x)⟩ ⟨_, Ideal.Quotient.eq.mp (h y)⟩
    dsimp at hxy
    linear_combination hxy))
private noncomputable def squareZeroEvaluationMap (hI : I^2 = ⊥) :
    algebraTest k C ⟶ infinitesimalTest k I := algebraTestMap (squareZeroEvaluation I hI)
private theorem eval_joint_ext (hI : I^2 = ⊥) {Z : Scheme.{u}}
    {x y : (infinitesimalTest k I).left ⟶ Z}
    (h₁ : (infinitesimalOrigin k I).left ≫ x = (infinitesimalOrigin k I).left ≫ y)
    (h₂ : (squareZeroEvaluationMap (k := k) I hI).left ≫ x = (squareZeroEvaluationMap (k := k) I hI).left ≫ y) : x = y := by
  have : Subsingleton ↥(Spec (.of (TrivSqZeroExt k I))) := subsingleton_infinitesimalTest k I
  apply hom_ext_of_square_zero_projections (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k I).toRingHom)
    (CommRingCat.ofHom (squareZeroEvaluation I hI).toRingHom) _ h₁ h₂
  intro a b hp hq
  change a.fst = b.fst at hp
  change squareZeroEvaluation I hI a = squareZeroEvaluation I hI b at hq
  rw [squareZeroEvaluation_apply, squareZeroEvaluation_apply, hp] at hq
  exact TrivSqZeroExt.ext hp (Subtype.ext (add_left_cancel hq))
theorem nilpotent_test_surjective (hI : I^2 = ⊥) :
    Surjective (algebraTestMap (Ideal.Quotient.mkₐ k I)).left := by
  constructor
  apply (PrimeSpectrum.comap_quotientMk_bijective_of_le_nilradical (I := I) ?_).surjective
  intro x hx
  refine ⟨2, ?_⟩
  have hm : x*x ∈ I*I := Ideal.mul_mem_mul hx hx
  simpa only [← pow_two, hI, Ideal.zero_eq_bot] using hm
private theorem squareZero_congruence_factor (hI : I^2 = ⊥) {G : Over (Spec (.of k))} [MonObj G]
    (x : algebraTest k C ⟶ G) (hx : algebraTestMap (Ideal.Quotient.mkₐ k I) ≫ x = 1) :
    ∃ y : infinitesimalTest k I ⟶ G, infinitesimalOrigin k I ≫ y = η[G] ∧
      squareZeroEvaluationMap (k := k) I hI ≫ y = x := by
  let e : Spec (.of k) ⟶ G.left := η[G].left
  let pt := IsLocalRing.closedPoint k
  obtain ⟨U, hU, hu, -⟩ := exists_isAffineOpen_mem_and_subset (x := e pt) (U := ⊤) (by simp)
  let v := hU.fromSpec
  have he : Set.range e ⊆ Set.range v := by
    rw [show Set.range v = U from hU.range_fromSpec]
    rintro _ ⟨p, rfl⟩
    exact Subsingleton.elim p pt ▸ hu
  let red := algebraTestMap (Ideal.Quotient.mkₐ k I)
  have hx' : red.left ≫ x.left = (algebraTest k (C ⧸ I)).hom ≫ e := congrArg Over.Hom.left hx
  have hr : Set.range x.left ⊆ Set.range v := by
    rintro _ ⟨z, rfl⟩
    have : Surjective red.left := nilpotent_test_surjective I hI
    obtain ⟨b, rfl⟩ := red.left.surjective z
    apply he
    exact ⟨_, (congrArg (fun g : (algebraTest k (C ⧸ I)).left ⟶ G.left ↦ g b) hx').symm⟩
  let a := Spec.preimage (IsOpenImmersion.lift v e he)
  let b := Spec.preimage (IsOpenImmersion.lift v x.left hr)
  have ha : Spec.map a ≫ v = e := by rw [show Spec.map a = _ from Spec.map_preimage _]; exact IsOpenImmersion.lift_fac v e he
  have hb : Spec.map b ≫ v = x.left := by rw [show Spec.map b = _ from Spec.map_preimage _]; exact IsOpenImmersion.lift_fac v x.left hr
  have hC : b ≫ CommRingCat.ofHom (Ideal.Quotient.mk I) = a ≫ CommRingCat.ofHom (algebraMap k (C ⧸ I)) := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_comp]
    apply (cancel_mono v).mp
    rw [Category.assoc, hb, Category.assoc, ha]; exact hx'
  have hrings (t : Γ(G.left, U)) : Ideal.Quotient.mk I (b t) = Ideal.Quotient.mk I (algebraMap k C (a t)) :=
    congrArg (fun φ : Γ(G.left,U) ⟶ CommRingCat.of (C ⧸ I) ↦ φ t) hC
  let l : Γ(G.left, U) →+* TrivSqZeroExt k I := squareZeroFactor (k := k) I hI a.hom b.hom hrings
  let y : (infinitesimalTest k I).left ⟶ G.left := Spec.map (CommRingCat.ofHom l) ≫ v
  have hy₁ : (infinitesimalOrigin k I).left ≫ y = e := by
    change Spec.map _ ≫ Spec.map _ ≫ v = _
    rw [← Spec.map_comp_assoc]; exact ha
  have hy₂ : (squareZeroEvaluationMap (k := k) I hI).left ≫ y = x.left := by
    change Spec.map _ ≫ Spec.map _ ≫ v = _
    rw [← Spec.map_comp_assoc, ← hb]
    congr 2
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro t
    change squareZeroEvaluation I hI (l t) = b t
    rw [squareZeroEvaluation_apply]
    change algebraMap k C (a t) + (b t - algebraMap k C (a t)) = b t
    abel
  have hw : y ≫ G.hom = (infinitesimalTest k I).hom := by
    apply eval_joint_ext (k := k) I hI
    · rw [← Category.assoc, hy₁]; exact η[G].w.trans (infinitesimalOrigin k I).w.symm
    · rw [← Category.assoc, hy₂]; exact x.w.trans (squareZeroEvaluationMap (k := k) I hI).w.symm
  exact ⟨Over.homMk y hw, Over.OverMorphism.ext hy₁, Over.OverMorphism.ext hy₂⟩
/-- Powers by an invertible integer act bijectively on the kernel of reduction
of affine group points through a square-zero ideal. -/
theorem bijective_squareZero_pow (hI : I^2 = ⊥) (G : Over (Spec (.of k))) [MonObj G]
    (n : ℕ) (hn : (n : k) ≠ 0) :
    Function.Bijective (fun x : {x : algebraTest k C ⟶ G // algebraTestMap (Ideal.Quotient.mkₐ k I) ≫ x = 1} ↦
      (⟨x.val^n, by rw [comp_pow, x.property, one_pow]⟩ :
        {x : algebraTest k C ⟶ G // algebraTestMap (Ideal.Quotient.mkₐ k I) ≫ x = 1})) := by
  let red := algebraTestMap (Ideal.Quotient.mkₐ k I)
  let ev := squareZeroEvaluationMap (k := k) I hI
  let O := infinitesimalOrigin k I
  have hred : red ≫ ev = toUnit _ ≫ O := by
    apply Over.OverMorphism.ext
    change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
    rw [← Spec.map_comp, ← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro z
    change Ideal.Quotient.mk I (squareZeroEvaluation I hI z) = algebraMap k (C ⧸ I) z.fst
    rw [squareZeroEvaluation_apply, map_add, (Ideal.Quotient.eq_zero_iff_mem).mpr z.snd.property, add_zero]
    rfl
  let K := {x : algebraTest k C ⟶ G // red ≫ x = 1}
  let T := {x : infinitesimalTest k I ⟶ G // O ≫ x = η[G]}
  let E (x : T) : K := ⟨ev ≫ x.val, by rw [← Category.assoc, hred, Category.assoc, x.property, Hom.one_def]⟩
  have he : Function.Bijective E := by
    constructor
    · intro x y h
      apply Subtype.ext
      apply Over.OverMorphism.ext
      apply eval_joint_ext (k := k) I hI
      · exact congrArg Over.Hom.left (x.property.trans y.property.symm)
      · exact congrArg (fun z : K ↦ z.val.left) h
    · intro x
      obtain ⟨y, hy, h⟩ := squareZero_congruence_factor I hI x.val x.property
      exact ⟨⟨y, hy⟩, Subtype.ext h⟩
  let P (x : T) : T := ⟨x.val^n, by rw [comp_pow, x.property]; exact one_pow _⟩
  let Q (x : K) : K := ⟨x.val^n, by rw [comp_pow, x.property, one_pow]⟩
  have h : Q ∘ E = E ∘ P := funext fun x ↦ Subtype.ext (by simp [Q, E, P, comp_pow])
  have hb : Function.Bijective P := bijective_infinitesimal_pow n hn
  have hc : Function.Bijective (Q ∘ E) := h ▸ he.comp hb
  refine ⟨?_, Function.Surjective.of_comp hc.surjective⟩
  intro x y hxy
  obtain ⟨a, rfl⟩ := he.2 x
  obtain ⟨b, rfl⟩ := he.2 y
  exact congrArg E (hc.1 hxy)
end Submission.Lib.EtaleGroupPower
