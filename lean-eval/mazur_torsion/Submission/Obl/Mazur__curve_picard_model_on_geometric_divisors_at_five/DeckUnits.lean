import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.DescendedFrames
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.ScalarCover
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
namespace DeckAction
set_option backward.isDefEq.respectTransparency false
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Filter Topology
open Submission.Lib.CurvePicard Picard RegularFamilies
universe u
noncomputable section
variable {X Y Z : Scheme.{u}} {q : Y ⟶ X} {G : Type*} [Group G] (A : DeckAction q G)
/-- Sections of a torsor over the same base point differ Zariski locally
by a deck transformation. This also makes sense for a disconnected cover. -/
def LocallyTransitive : Prop :=
  ∀ {B : Scheme.{u}} (f h : B ⟶ Y), f ≫ q = h ≫ q → ∀ x : B,
    ∃ (g : G) (U : B.Opens), x ∈ U ∧ U.ι ≫ f ≫ A.hom g = U.ι ≫ h
variable (ht : A.LocallyTransitive)
include ht in
theorem transitive_on_fiber (y z : Y) (e : q y = q z) : ∃ g, A.hom g y = z := by
  obtain ⟨t, h₁, h₂⟩ := Scheme.Pullback.exists_preimage_pullback (f := q) (g := q) y z e
  obtain ⟨g,U,hu,hg⟩ := ht _ _ pullback.condition t
  exact ⟨g, h₁ ▸ h₂ ▸ congr($(hg) (⟨t,hu⟩ : U))⟩
include ht in
theorem pull_eq_of_invariant {U : X.Opens} {d : Families Y}
    (hd : ∀ g y, y ∈ q ⁻¹ᵁ U → d y = pullFamilies (A.hom g) d y) {B : Scheme.{u}}
    (f h : B ⟶ Y) (hf : f ≫ q = h ≫ q) (im : ∀ z : B, f z ∈ q ⁻¹ᵁ U) :
    pullFamilies f d = pullFamilies h d := by
  funext z
  obtain ⟨g,V,hz,he⟩ := ht f h hf z
  have H : pullFamilies (V.ι ≫ f) d = pullFamilies (V.ι ≫ h) d := by
    calc
      _ = pullFamilies (V.ι ≫ f) (pullFamilies (A.hom g) d) := by
        funext w
        exact congrArg (Units.map ((V.ι ≫ f).stalkMap w).hom.toMonoidHom) (hd g _ (im w.val))
      _ = _ := by rw [RegularFamilies.pull_comp, Category.assoc, he]
  rw [← RegularFamilies.pull_comp, ← RegularFamilies.pull_comp] at H
  apply Units.ext
  apply (ConcreteCategory.bijective_of_isIso (V.ι.stalkMap (⟨z,hz⟩ : V))).injective
  exact congrArg Units.val (congrFun H ⟨z,hz⟩)
def unitFamily (X : Scheme.{u}) (v : Γ(X,⊤)ˣ) : Families X := fun x => unitGerm ⊤ x trivial v
theorem unitFamily_reg (X : Scheme.{u}) (v : Γ(X,⊤)ˣ) (x : X) : unitFamily X v ∈ regularAt X x :=
  ⟨⊤,trivial,v,fun _ _ => rfl⟩
theorem unitFamily_pull (f : Y ⟶ X) (v : Γ(X,⊤)ˣ) :
    pullFamilies f (unitFamily X v) = unitFamily Y (Units.map f.appTop.hom.toMonoidHom v) :=
  funext fun y => Units.ext <| f.germ_stalkMap_apply ⊤ y trivial v.val
theorem unitFamily_injective (X : Scheme.{u}) : Function.Injective (unitFamily X) := by
  intro a b h
  exact Units.ext (TopCat.Presheaf.section_ext X.sheaf _ _ _ fun x _ => congrArg Units.val (congrFun h x))
private theorem global_unit_of_invariant {B E : Scheme.{u}} (p : E ⟶ B) [EffectiveEpi p]
    (v : Γ(E,⊤)ˣ) (h : ∀ {V : Scheme.{u}} (f g : V ⟶ E), f ≫ p = g ≫ p →
      pullFamilies f (unitFamily E v) = pullFamilies g (unitFamily E v)) :
    ∃ w : Γ(B,⊤)ˣ, Units.map p.appTop.hom.toMonoidHom w = v := by
  let f := pullback.fst p p
  let g := pullback.snd p p
  have H := h f g pullback.condition
  simp only [unitFamily_pull] at H
  have eq := unitFamily_injective _ H
  obtain ⟨s,hs⟩ := ScalarCover.exists_global_section p (.of_hasPullback p p) v.val (congrArg Units.val eq)
  obtain ⟨t,ht⟩ := ScalarCover.exists_global_section p (.of_hasPullback p p) (v⁻¹).val
    (congrArg (fun z => (z⁻¹).val) eq)
  have hst : s * t = 1 := ScalarCover.appTop_injective_of_epi p (by rw [map_mul,hs,ht,map_one,v.mul_inv])
  exact ⟨⟨s,t,hst,mul_comm s t ▸ hst⟩, Units.ext hs⟩
include ht in
theorem descendsUnits [Flat q] [QuasiCompact q] [Surjective q] : A.DescendsUnits := by
  intro U d reg fixed
  let V := q ⁻¹ᵁ U
  let p := q ∣_ U
  let e := pullFamilies V.ι d
  have regE (z : V) (_ : z ∈ (⊤ : (V : Scheme).Opens)) : e ∈ regularAt V z :=
    regular_pull V.ι z d (reg _ z.prop)
  obtain ⟨v,hv⟩ := exists_section e regE
  have hv' : unitFamily V v = e := funext fun z => hv z trivial
  have w : V.ι ≫ q = p ≫ U.ι := (morphismRestrict_ι _ _).symm
  have : Flat p := MorphismProperty.of_isPullback (P := @Flat) (isPullback_morphismRestrict q U).flip inferInstance
  have : QuasiCompact p := MorphismProperty.of_isPullback (P := @QuasiCompact) (isPullback_morphismRestrict q U).flip inferInstance
  have : Surjective p := MorphismProperty.of_isPullback (P := @Surjective) (isPullback_morphismRestrict q U).flip inferInstance
  obtain ⟨b,hb⟩ := global_unit_of_invariant p v fun {B} f g he => by
    rw [hv']
    change pullFamilies f (pullFamilies V.ι d) = pullFamilies g (pullFamilies V.ι d)
    rw [RegularFamilies.pull_comp, RegularFamilies.pull_comp]
    apply A.pull_eq_of_invariant ht fixed _ _ _ (fun z => (f z).prop)
    simpa only [Category.assoc, w] using he =≫ U.ι
  obtain ⟨a,ha⟩ := OpenPicard.extend_family U.ι (unitFamily U b)
  refine ⟨a, fun x hx => OpenPicard.regular_of_pull U.ι (y := ⟨x,hx⟩) ?_, ?_⟩
  · rw [ha]
    exact unitFamily_reg ..
  · have h := calc
      pullFamilies V.ι (pullFamilies q a) = pullFamilies p (pullFamilies U.ι a) := by
        rw [RegularFamilies.pull_comp, RegularFamilies.pull_comp, w]
      _ = pullFamilies V.ι d := by rw [ha, unitFamily_pull, hb, hv']
    intro y hy
    apply Units.ext
    apply (ConcreteCategory.bijective_of_isIso (V.ι.stalkMap (⟨y,hy⟩ : V))).injective
    exact congrArg Units.val (congrFun h ⟨y,hy⟩)
theorem injective_stalk (q : Y ⟶ X) [Flat q] (y : Y) : Function.Injective (q.stalkMap y).hom := by
  let f := (q.stalkMap y).hom
  let := f.toAlgebra
  have : Module.Flat (X.presheaf.stalk (q y)) (Y.presheaf.stalk y) := Flat.stalkMap q y
  have : IsLocalHom (algebraMap (X.presheaf.stalk (q y)) (Y.presheaf.stalk y)) :=
    inferInstanceAs (IsLocalHom (q.stalkMap y).hom)
  have : Module.FaithfullyFlat (X.presheaf.stalk (q y)) (Y.presheaf.stalk y) :=
    Module.FaithfullyFlat.of_flat_of_isLocalHom
  exact FaithfulSMul.algebraMap_injective (X.presheaf.stalk (q y)) (Y.presheaf.stalk y)
end
end DeckAction
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
