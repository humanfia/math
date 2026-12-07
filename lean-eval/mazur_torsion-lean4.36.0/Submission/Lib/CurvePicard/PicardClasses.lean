import Mathlib.AlgebraicGeometry.FunctionField
import Submission.Lib.CurvePicard.LocalEquations
namespace Submission.Lib.CurvePicard
open AlgebraicGeometry CategoryTheory Filter Topology TopologicalSpace
universe u
noncomputable section
namespace Picard
variable {X Y Z : Scheme.{u}}
/-- One unit at each stalk, with no continuity condition. -/
abbrev Families (X : Scheme.{u}) := (x : X) → (X.presheaf.stalk x)ˣ
/-- Sections give regular families of stalk units on their domain. -/
abbrev unitGerm (U : X.Opens) (x : X) (hx : x ∈ U) :
    Γ(X, U)ˣ →* (X.presheaf.stalk x)ˣ :=
  Units.map (X.presheaf.germ U x hx).hom.toMonoidHom
abbrev unitRes {U V : X.Opens} (i : U ≤ V) : Γ(X, V)ˣ →* Γ(X, U)ˣ :=
  Units.map (X.presheaf.map i.hom.op).hom.toMonoidHom
theorem unitGerm_res {U V : X.Opens} (i : U ≤ V) (x : X) (hx : x ∈ U) (s : Γ(X,V)ˣ) :
    unitGerm U x hx (unitRes i s) = unitGerm V x (i hx) s :=
  Units.ext <| X.presheaf.germ_res_apply i.hom x hx s.val
/-- A family regular at a point agrees locally with a regular unit. -/
def regularAt (X : Scheme.{u}) (x : X) : Subgroup (Families X) where
  carrier := {a | ∃ (U : X.Opens) (_ : x ∈ U) (s : Γ(X, U)ˣ),
    ∀ y (hy : y ∈ U), a y = unitGerm U y hy s}
  one_mem' := ⟨⊤, trivial, 1, fun _ _ => (map_one _).symm⟩
  mul_mem' {a b} := by
    rintro ⟨U, hxU, s, hs⟩ ⟨V, hxV, t, ht⟩
    refine ⟨U ⊓ V, ⟨hxU, hxV⟩, unitRes inf_le_left s * unitRes inf_le_right t, ?_⟩
    intro y hy
    rw [map_mul, unitGerm_res, unitGerm_res]
    exact congrArg₂ (· * ·) (hs y hy.1) (ht y hy.2)
  inv_mem' {a} := by
    rintro ⟨U, hx, s, hs⟩
    exact ⟨U, hx, s⁻¹, fun y hy => (congrArg Inv.inv (hs y hy)).trans (map_inv _ _).symm⟩
abbrev Group (X : Scheme.{u}) := LocalEquations.Classes (regularAt X)
/-- Pull back stalkwise trivializations along a morphism of schemes. -/
def pullFamilies (f : X ⟶ Y) : Families Y →* Families X where
  toFun s x := Units.map (f.stalkMap x).hom.toMonoidHom (s (f x))
  map_one' := funext fun _ => map_one _
  map_mul' _ _ := funext fun _ => map_mul _ _ _
theorem regular_pull (f : X ⟶ Y) (x : X) (a : Families Y) (ha : a ∈ regularAt Y (f x)) :
    pullFamilies f a ∈ regularAt X x := by
  obtain ⟨U, hxU, s, hs⟩ := ha
  refine ⟨f ⁻¹ᵁ U, hxU, Units.map (f.app U).hom.toMonoidHom s, fun y hy => Units.ext ?_⟩
  change f.stalkMap y (a (f y)).val = X.presheaf.germ _ y _ (f.app U s.val)
  rw [hs (f y) hy]
  exact f.germ_stalkMap_apply U y hy s.val
/-- The inverse image homomorphism of line bundle classes. -/
def pull (f : X ⟶ Y) : Group Y →* Group X :=
  LocalEquations.pull f f.continuous (pullFamilies f) (regular_pull f)
theorem pull_id_apply (a : Group X) : pull (𝟙 X) a = a := by
  induction a using QuotientGroup.induction_on with
  | H e =>
    apply congrArg QuotientGroup.mk
    apply Subtype.ext
    funext x y
    apply Units.ext
    change (𝟙 X : X ⟶ X).stalkMap y _ = _
    rw [Scheme.Hom.stalkMap_id]
    rfl
theorem pull_comp_apply (f : X ⟶ Y) (g : Y ⟶ Z) (a : Group Z) :
    pull (f ≫ g) a = pull f (pull g a) := by
  induction a using QuotientGroup.induction_on with
  | H e =>
    apply congrArg QuotientGroup.mk
    apply Subtype.ext
    funext x y
    apply Units.ext
    change (f ≫ g).stalkMap y _ = _
    rw [Scheme.Hom.stalkMap_comp]
    rfl
/-- All line bundles on a scheme with only one point have a global frame. -/
theorem eq_one_of_subsingleton [Subsingleton X] (a : Group X) : a = 1 := by
  induction a using QuotientGroup.induction_on with
  | H e =>
    apply (QuotientGroup.eq_one_iff _).mpr
    classical
    rcases isEmpty_or_nonempty (↥X) with h | hx
    · exact ⟨1, fun x => isEmptyElim x⟩
    · obtain ⟨x⟩ := hx
      refine ⟨e.val x, fun y => ?_⟩
      obtain rfl := Subsingleton.elim y x
      change (e.val y / e.val y) ∈ regularAt X y
      rw [div_self']
      exact (regularAt X y).one_mem
end Picard
end
end Submission.Lib.CurvePicard
