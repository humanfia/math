import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.MarkedAction
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.OpenSections
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter Topology
open Submission.Lib.CurvePicard Picard
universe u
noncomputable section
variable {X Y Z : Scheme.{u}}
namespace FrameSections
def pullOn (f : Y ⟶ X) {U : X.Opens} {V : Y.Opens} (h : V ≤ f ⁻¹ᵁ U) :
    Values U →+* Values V :=
  RingHom.pi fun y => (f.stalkMap y.val).hom.comp (Pi.evalRingHom (fun x : U => X.presheaf.stalk x.val) ⟨f y.val, h y.prop⟩)
theorem regular_pullOn (f : Y ⟶ X) {U : X.Opens} {V : Y.Opens} (h : V ≤ f ⁻¹ᵁ U)
    {s : Values U} {y : V} (hs : Regular s ⟨f y.val, h y.prop⟩) : Regular (pullOn f h s) y :=
  regular_res h (regular_pullValues f (y := ⟨y.val,h y.prop⟩) hs)
theorem pullOn_unitValues (f : Y ⟶ X) {U : X.Opens} {V : Y.Opens} (h : V ≤ f ⁻¹ᵁ U)
    (a : Families X) : pullOn f h (unitValues U a) = unitValues V (pullFamilies f a) := rfl
/-- A change identifying frames takes a section in the second frames to
a section in the first. -/
theorem change_mem {e f : Frames X} {U : X.Opens} {d : Families X}
    (h : FrameDescent.Identifies U e.val f.val d) {s : Values U} (hs : s ∈ sections f U) :
    unitValues U d * s ∈ sections e U := by
  intro x
  have hreg := regular_unitValues (U := U) (x := x) ((regularAt X x.val).inv_mem (h x.val x.prop))
  convert (regularRing x).mul_mem (hs x) hreg using 1
  funext y
  change (d y.val).val * s y * ((e.val x.val y.val)⁻¹).val =
    (s y * ((f.val x.val y.val)⁻¹).val) * (((e.val x.val y.val / f.val x.val y.val / d y.val)⁻¹)).val
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv, Units.val_mul]
  linear_combination -(s y * (d y.val).val * ((e.val x.val y.val)⁻¹).val) * (f.val x.val y.val).mul_inv
end FrameSections
/-- Right action on a scheme by maps over the base. -/
structure DeckAction (q : Y ⟶ X) (G : Type*) [Group G] where
  hom (g : G) : Y ⟶ Y
  one : hom 1 = 𝟙 _
  mul (g k) : hom (g * k) = hom g ≫ hom k
  over (g) : hom g ≫ q = q
namespace DeckAction
open FrameSections
variable {G : Type*} [Group G] {q : Y ⟶ X} (A : DeckAction q G)
theorem fiber_eq (g : G) (y : Y) : q (A.hom g y) = q y := congr($(A.over g) y)
theorem stays (g : G) (U : X.Opens) : q ⁻¹ᵁ U ≤ A.hom g ⁻¹ᵁ q ⁻¹ᵁ U := by
  intro y hy
  change q (A.hom g y) ∈ U
  rwa [A.fiber_eq]
abbrev pull (g : G) (U : X.Opens) : Values (q ⁻¹ᵁ U) →+* Values (q ⁻¹ᵁ U) :=
  pullOn (A.hom g) (A.stays g U)
theorem pull_one (U : X.Opens) (s : Values (q ⁻¹ᵁ U)) : A.pull 1 U s = s := by
  funext y
  change (A.hom 1).stalkMap y.val (s ⟨_,_⟩) = _
  generalize_proofs h
  revert h
  rw [A.one]
  intro h
  rw [Scheme.Hom.stalkMap_id]
  rfl
theorem pull_mul (g k : G) (U : X.Opens) (s : Values (q ⁻¹ᵁ U)) :
    A.pull g U (A.pull k U s) = A.pull (g * k) U s := by
  funext y
  change _ = (A.hom (g * k)).stalkMap y.val (s ⟨_,_⟩)
  generalize_proofs h
  revert h
  rw [A.mul]
  intro h
  rw [Scheme.Hom.stalkMap_comp]
  rfl
variable (D : FrameDescent.ActionFrames A.hom)
def act (g : G) (U : X.Opens) : Values (q ⁻¹ᵁ U) →+ Values (q ⁻¹ᵁ U) :=
  (AddMonoidHom.mulLeft (unitValues _ (D.change g))).comp (A.pull g U).toAddMonoidHom
theorem act_one (U : X.Opens) (s : Values (q ⁻¹ᵁ U)) : A.act D 1 U s = s := by
  change unitValues _ (D.change 1) * A.pull 1 U s = s
  rw [D.one, A.pull_one]
  exact one_mul s
theorem act_mul (g k : G) (U : X.Opens) (s : Values (q ⁻¹ᵁ U)) :
    A.act D g U (A.act D k U s) = A.act D (g * k) U s := by
  change unitValues _ _ * (A.pull g U) (unitValues _ _ * A.pull k U s) =
    unitValues _ _ * A.pull (g * k) U s
  rw [map_mul, D.mul, ← mul_assoc, A.pull_mul]
  rfl
theorem act_smul (g : G) (U : X.Opens) (b s : Values (q ⁻¹ᵁ U)) :
    A.act D g U (b * s) = A.pull g U b * A.act D g U s := by
  change unitValues _ _ * (A.pull g U) (b * s) = _ * (unitValues _ _ * A.pull g U s)
  rw [map_mul, mul_left_comm]
theorem act_mem (g : G) (U : X.Opens) {s : Values (q ⁻¹ᵁ U)} (hs : s ∈ sections D.equations (q ⁻¹ᵁ U)) :
    A.act D g U s ∈ sections D.equations (q ⁻¹ᵁ U) := by
  apply change_mem (e := D.equations) (f := pullFrames (A.hom g) D.equations)
    (fun x _ => D.identifies g x trivial)
  intro y
  let z : q ⁻¹ᵁ U := ⟨A.hom g y.val, A.stays g U y.prop⟩
  have h := regular_pullOn (A.hom g) (A.stays g U) (y := y) (hs z)
  change Regular _ y
  rw [map_mul, pullOn_unitValues, map_inv] at h
  exact h
end DeckAction
end
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
