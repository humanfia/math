import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.FrameChange
import Submission.Lib.CuspidalDivisorCriterion.DivisorConstant
import Submission.Lib.CurvePicard.Weil
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.FrameSections
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter Topology
open Submission.Lib.CurvePicard Submission.Lib.CuspidalDivisorCriterion
open Submission.Lib.FiniteProjectiveLineFiber
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
variable {X : Scheme.{u}} [IsIntegral X] {U : X.Opens}
abbrev stalkRat (x : X) := algebraMap (X.presheaf.stalk x) X.functionField
def gauge (x : X) : Picard.Families X →* X.functionFieldˣ :=
  Cartier.genericValue X / (rationalUnit x).comp (Pi.evalMonoidHom _ x)
theorem gauge_eq {x : X} {c d : Picard.Families X} (h : c / d ∈ Picard.regularAt X x) :
    gauge x c = gauge x d := by
  apply div_eq_one.mp
  rw [← map_div]
  exact div_eq_one.mpr (Cartier.genericValue_eq h)
abbrev genericIn (U : X.Opens) [Nonempty U] : U :=
  ⟨genericPoint X, ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr (by simpa using (inferInstance : Nonempty U))⟩
theorem regular_value [Nonempty U] (s : Values U) {x : U} (h : Regular s x) :
    stalkRat x.val (s x) = stalkRat (genericPoint X) (s (genericIn U)) := by
  obtain ⟨V,hV,i,t,ht⟩ := h
  have : Nonempty V := ⟨x.val,hV⟩
  rw [ht ⟨x.val,hV⟩,ht (genericIn V)]
  exact (X.algebraMap_germ_eq_germToFunctionField hV t).trans
    (X.algebraMap_germ_eq_germToFunctionField (genericIn V).prop t).symm
theorem regular_of_value (s : Values U) (x : U) (V : X.Opens) (hx : x.val ∈ V)
    (h : ∀ y : U, y.val ∈ V → stalkRat y.val (s y) = stalkRat x.val (s x)) : Regular s x := by
  obtain ⟨W,hW,t,ht⟩ := X.presheaf.exists_germ_eq (s x)
  have : Nonempty W := ⟨x.val,hW⟩
  refine ⟨(V ⊓ W) ⊓ U,⟨⟨hx,hW⟩,x.prop⟩,inf_le_right,
    X.presheaf.map (homOfLE (inf_le_left.trans (inf_le_right : V ⊓ W ≤ W))).op t,fun y => ?_⟩
  apply IsFractionRing.injective _ X.functionField
  change stalkRat y.val (s ⟨y.val,y.prop.2⟩) = stalkRat y.val (X.presheaf.germ _ y.val y.prop _)
  rw [X.presheaf.germ_res_apply, X.algebraMap_germ_eq_germToFunctionField, h ⟨y.val,y.prop.2⟩ y.prop.1.1, ← ht]
  exact X.algebraMap_germ_eq_germToFunctionField hW t
private theorem normalized_value (c : Picard.Families X) (x : X) (s : X.presheaf.stalk x) :
    stalkRat x s * (gauge x c).val =
      stalkRat x (s * (c x)⁻¹.val) * (Cartier.genericValue X c).val := by
  change stalkRat x s * (Cartier.genericValue X c / rationalUnit x (c x)).val = _
  rw [map_mul,Units.val_div_eq_div_val,div_eq_mul_inv]
  change _ = stalkRat x s * (rationalUnit x ((c x)⁻¹)).val * _
  rw [map_inv,Units.val_inv_eq_inv_val]
  ring
variable (e : Frames X)
theorem rational_value [Nonempty U] (s : sections e U) (x : U) :
    stalkRat x.val (s.val x) * (gauge x.val (e.val x.val)).val =
      stalkRat (genericPoint X) (s.val (genericIn U)) := by
  rw [normalized_value]
  have hv := regular_value _ (s.prop x)
  change stalkRat x.val (s.val x * ((e.val x.val x.val)⁻¹).val) =
    stalkRat (genericPoint X) (s.val (genericIn U) * ((e.val x.val (genericPoint X))⁻¹).val) at hv
  rw [hv,map_mul]
  change _ * (rationalUnit _ ((e.val x.val (genericPoint X))⁻¹)).val *
    (rationalUnit _ (e.val x.val (genericPoint X))).val = _
  rw [map_inv,mul_assoc,Units.inv_mul, mul_one]
theorem sections_of_rational (s : Values U) (z : X.functionField)
    (h : ∀ y : U, stalkRat y.val (s y) * (gauge y.val (e.val y.val)).val = z) :
    s ∈ sections e U := by
  intro x
  obtain ⟨V,hx,hV⟩ := exists_frame_neighborhood e x.val
  apply regular_of_value _ x V hx
  intro y hy
  apply (Cartier.genericValue X (e.val x.val)).isUnit.mul_left_inj.mp
  have eq := (h y).trans (h x).symm
  rw [gauge_eq (hV ⟨y.val,hy⟩), normalized_value,normalized_value] at eq
  exact eq
variable {k : Type u} [Field k] (p : X ⟶ Spec (.of k))
abbrev functionScalars := (curveConstant p).toAlgebra
def rationalMap (U : X.Opens) [Nonempty U] :
    letI := functionScalars p
    overSections p e U →ₗ[k] X.functionField :=
  letI := functionScalars p
  { toFun s := stalkRat (genericPoint X) (s.val (genericIn U))
    map_add' s t := map_add _ _ _
    map_smul' c s := by
      let := openScalars p U
      change stalkRat (genericPoint X) (germs U (algebraMap k Γ(X,U) c) (genericIn U) *
        s.val (genericIn U)) = curveConstant p c * _
      rw [map_mul]
      congr 1
      rw [show stalkRat (genericPoint X) (germs U (algebraMap k Γ(X,U) c) (genericIn U)) =
        X.germToFunctionField U (algebraMap k Γ(X,U) c) from X.algebraMap_germ_eq_germToFunctionField _ _]
      exact X.presheaf.germ_res_apply (homOfLE (show U ≤ ⊤ from le_top)) (genericPoint X) (genericIn U).prop _ }
theorem rationalMap_injective (U : X.Opens) [Nonempty U] : Function.Injective (rationalMap e p U) := by
  intro s t h
  apply Subtype.ext
  funext x
  apply IsFractionRing.injective _ X.functionField
  apply (gauge x.val (e.val x.val)).isUnit.mul_left_inj.mp
  exact (rational_value e s x).trans (h.trans (rational_value e t x).symm)
theorem mem_range_rationalMap (U : X.Opens) [Nonempty U] (z : X.functionField) :
    letI := functionScalars p
    z ∈ (rationalMap e p U).range ↔
      ∀ x : U, ∃ t : X.presheaf.stalk x.val, stalkRat x.val t * (gauge x.val (e.val x.val)).val = z := by
  let := functionScalars p
  constructor
  · rintro ⟨s,rfl⟩ x
    exact ⟨_,rational_value e s x⟩
  · intro h
    choose s hs using h
    let s' : sections e U := ⟨s,sections_of_rational e s z hs⟩
    exact ⟨s', (rational_value e s' (genericIn U)).symm.trans (hs _)⟩
end
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.FrameSections
