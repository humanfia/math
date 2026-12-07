import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.CurveCohomology
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.SectionIdeal
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.NodeEuler
open AlgebraicGeometry CategoryTheory TopologicalSpace
open Submission.Lib.CurvePicard Submission.Lib.FiniteProjectiveLineFiber
open Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
open FrameSections
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
variable {X : Scheme.{u}} {U : X.Opens}
private theorem regular_cancel {a b c : Values U} (x : U)
    (ha : Regular a x) (hb : Regular b x) (h : a = b * c) (hr : ∀ y, IsLeftRegular (b y)) :
    Regular c x := by
  obtain ⟨V,hV,l,A,hA⟩ := ha
  obtain ⟨W,hW,r,B,hB⟩ := hb
  obtain ⟨Z,hZ,C,hC⟩ := X.presheaf.exists_germ_eq (c x)
  let P := W ⊓ Z
  let m : P ≤ W := inf_le_left
  let n : P ≤ Z := inf_le_right
  let D := X.presheaf.map m.hom.op B * X.presheaf.map n.hom.op C
  have hd (y : P) : germs P D y = b ⟨y.val,r (m y.prop)⟩ * germs Z C ⟨y.val,n y.prop⟩ := by
    change (X.presheaf.germ P y.val y.prop).hom (_ * _) = _
    rw [map_mul,X.presheaf.germ_res_apply,X.presheaf.germ_res_apply]
    exact congrArg (· * _) (hB ⟨y.val,m y.prop⟩).symm
  have hx : x.val ∈ P := ⟨hW,hZ⟩
  have eq : germs V A ⟨x.val,hV⟩ = germs P D ⟨x.val,hx⟩ := by
    rw [← hA,hd]
    exact (congrFun h x).trans (congrArg (b x * ·) hC.symm)
  obtain ⟨O,hO,i,j,he⟩ := X.presheaf.germ_eq x.val hV hx A D eq
  let nz : O ≤ Z := j.le.trans n
  refine ⟨O,hO,i.le.trans l,X.presheaf.map nz.hom.op C,fun y ↦ ?_⟩
  let z : U := ⟨y.val,l (i.le y.prop)⟩
  apply hr z
  change b z * c z = b z * X.presheaf.germ O y.val y.prop _
  rw [X.presheaf.germ_res_apply]
  exact (congrFun h z).symm.trans ((hA ⟨y.val,i.le y.prop⟩).trans
    ((X.presheaf.germ_ext O y.prop i j he).trans (hd ⟨y.val,j.le y.prop⟩)))
private theorem frame_mul {e f : Frames X} (x : U) (a b : Values U) :
    (a * b) * unitValues U ((e*f).val x.val)⁻¹ =
      (a * unitValues U (e.val x.val)⁻¹) * (b * unitValues U (f.val x.val)⁻¹) := by
  funext y
  change (a y * b y) * ↑((e.val x.val y.val * f.val x.val y.val)⁻¹) = _
  simp only [mul_inv_rev,Units.val_mul]
  change a y * b y * (↑((f.val x.val y.val)⁻¹) * ↑((e.val x.val y.val)⁻¹)) =
    (a y * ↑((e.val x.val y.val)⁻¹)) * (b y * ↑((f.val x.val y.val)⁻¹))
  ring
theorem product_mem {e f : Frames X} {a b : Values U} (ha : a ∈ sections e U) (hb : b ∈ sections f U) :
    a*b ∈ sections (e*f) U := fun x ↦ (frame_mul (e := e) (f := f) x a b).symm ▸ (regularRing x).mul_mem (ha x) (hb x)
variable {k : Type u} [Field k] (q : X ⟶ Spec (.of k))
  (E : CartierIdeal.Presentation X) (F : Frames X)
def addPole (U : X.Opens) : overSections q F U →ₗ[k] overSections q (F*E.frames⁻¹) U where
  toFun s := ⟨_,product_mem s.prop (SectionIdeal.restrict (le_top (a := U)) (SectionIdeal.canonicalSection E)).prop⟩
  map_add' _ _ := Subtype.ext (add_mul ..)
  map_smul' _ _ := Subtype.ext (mul_assoc ..)
theorem addPole_injective (U : X.Opens) : Function.Injective (addPole q E F U) := by
  intro a b h
  apply Subtype.ext
  funext y
  apply (E.regular y.val).right_of_commute (fun _ ↦ Commute.all ..)
  exact congrArg (fun t : overSections q (F*E.frames⁻¹) U ↦ t.val y) h
theorem mem_addPole (U : X.Opens) (t : overSections q (F*E.frames⁻¹) U) :
    t ∈ (addPole q E F U).range ↔ ∀ y : U, E.generator y.val ∣ t.val y := by
  constructor
  · rintro ⟨s,rfl⟩ y
    exact ⟨s.val y,mul_comm ..⟩
  · intro h
    choose v hv using h
    let b := SectionIdeal.restrict (le_top (a := U)) (SectionIdeal.canonicalSection E)
    have he : t.val = b.val * v := funext hv
    have hm : v ∈ sections F U := by
      intro x
      apply regular_cancel x (a := t.val * unitValues U ((F*E.frames⁻¹).val x.val)⁻¹)
        (b := b.val * unitValues U (E.frames⁻¹.val x.val)⁻¹) (t.prop x) (b.prop x)
      · rw [he,mul_comm b.val v,frame_mul,mul_comm]
      · intro y
        exact (E.regular y.val).mul (Units.isRegular _).left
    refine ⟨⟨v,hm⟩,Subtype.ext ?_⟩
    exact (mul_comm v b.val).trans he.symm
end
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.NodeEuler
