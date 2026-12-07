import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.CurveCohomology
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.FrameSections
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter Topology
open Submission.Lib.CurvePicard
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
variable {R : Type u} [CommRing R] {X : Scheme.{u}} {U V : X.Opens}
def coordsUnit (U : X.Opens) : Picard.Families X →* (Values U)ˣ where
  toFun b := {
    val := unitValues U b
    inv := unitValues U b⁻¹
    val_inv := funext fun y => (b y.val).val_inv
    inv_val := funext fun y => (b y.val).inv_val }
  map_one' := rfl
  map_mul' _ _ := rfl
variable {e e' : Frames X}
def ChangeOn (e e' : Frames X) (b : Picard.Families X) (U : X.Opens) : Prop :=
  ∀ x : U, e.val x.val * b / e'.val x.val ∈ Picard.regularAt X x.val
theorem ChangeOn.inv {b : Picard.Families X} (h : ChangeOn e e' b U) : ChangeOn e' e b⁻¹ U := by
  intro x
  convert (Picard.regularAt X x.val).inv_mem (h x) using 1
  simp [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
theorem ChangeOn.mem {b : Picard.Families X} (h : ChangeOn e e' b U)
    (s : sections e U) : s.val * unitValues U b ∈ sections e' U := by
  intro x
  have he : s.val * unitValues U (e.val x.val)⁻¹ * unitValues U (e.val x.val * b / e'.val x.val) =
      s.val * unitValues U b * unitValues U (e'.val x.val)⁻¹ := by
    change s.val * ↑(coordsUnit U (e.val x.val)⁻¹) * ↑(coordsUnit U (_ * _ / _)) =
      s.val * ↑(coordsUnit U b) * ↑(coordsUnit U (e'.val x.val)⁻¹)
    simp [div_eq_mul_inv, mul_assoc]
  exact he ▸ (regularRing x).mul_mem (s.prop x) (regular_unitValues (h x))
def changeEquiv (p : X ⟶ Spec (.of R)) {b : Picard.Families X} (h : ChangeOn e e' b U) :
    overSections p e U ≃ₗ[R] overSections p e' U where
  toFun s := ⟨s.val * unitValues U b, h.mem s⟩
  invFun s := ⟨s.val * unitValues U b⁻¹, h.inv.mem s⟩
  left_inv s := Subtype.ext (show s.val * ↑(coordsUnit U b) * ↑(coordsUnit U b⁻¹) = s.val by simp [mul_assoc])
  right_inv s := Subtype.ext (show s.val * ↑(coordsUnit U b⁻¹) * ↑(coordsUnit U b) = s.val by simp [mul_assoc])
  map_add' _ _ := Subtype.ext (add_mul ..)
  map_smul' r s := Subtype.ext (mul_assoc ..)
theorem good_congr (p : X ⟶ Spec (.of R)) (C : PencilCover p) {e e' : Frames X}
    (he : (QuotientGroup.mk e : Picard.Group X) = QuotientGroup.mk e') (m : ℕ) :
    Good C e m ↔ Good C e' m := by
  obtain ⟨c,hc⟩ := QuotientGroup.eq_iff_div_mem.mp he
  have h (U : X.Opens) : ChangeOn e e' c⁻¹ U := by
    intro x
    convert hc x.val using 1
    change e.val x.val * c⁻¹ / e'.val x.val = (e.val x.val / e'.val x.val) / c
    simp [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
  let l := changeEquiv p (h C.l.U)
  let r := changeEquiv p (h C.r.U)
  let w := changeEquiv p (h (C.l.U ⊓ C.r.U))
  have comm (a : overSections p e C.l.U × overSections p e C.r.U) :
      differential C e' (l a.1,r a.2) = w (differential C e a) := by
    apply Subtype.ext
    funext y
    let z := ((c y.val)⁻¹).val
    let s := a.1.val ⟨y.val,y.prop.1⟩
    let t := a.2.val ⟨y.val,y.prop.2⟩
    change s * z + -(t * z) = (s + -t) * z
    rw [add_mul,neg_mul]
  refine and_congr ?_ (by rw [(changeEquiv p (h ⊤)).finrank_eq])
  constructor
  · intro hd z
    obtain ⟨a,ha⟩ := hd (w.symm z)
    exact ⟨_,(comm a).trans (by rw [ha,w.apply_symm_apply])⟩
  · intro hd z
    obtain ⟨a,ha⟩ := hd (w z)
    refine ⟨(l.symm a.1,r.symm a.2),w.injective ?_⟩
    rw [← comm,l.apply_symm_apply,r.apply_symm_apply]
    exact ha
def extendUnit (U : X.Opens) (a : Γ(X,U)ˣ) : Picard.Families X :=
  fun x => open Classical in if hx : x ∈ U then Picard.unitGerm U x hx a else 1
theorem extendUnit_mem (U : X.Opens) (a : Γ(X,U)ˣ) {x : X} (hx : x ∈ U) :
    extendUnit U a ∈ Picard.regularAt X x :=
  ⟨U,hx,a,fun _ hy => dite_eq_left hy⟩
variable (hUV : U ⊔ V = ⊤) (a : Γ(X,U ⊓ V)ˣ)
def clutch : Frames X := by
  classical
  let c := extendUnit (U ⊓ V) a
  let v (x : X) : Picard.Families X := if x ∈ U then 1 else c
  refine ⟨v,fun x => ?_⟩
  by_cases hx : x ∈ U
  · filter_upwards [U.isOpen.mem_nhds hx] with y hy
    have hy' : y ∈ U := hy
    simp [v,hx,hy']
  · have hV : x ∈ V := (show x ∈ U ∨ x ∈ V from hUV.ge (Set.mem_univ x)).resolve_left hx
    filter_upwards [V.isOpen.mem_nhds hV] with y hy
    by_cases hy' : y ∈ U
    · simpa [v,hx,hy'] using (Picard.regularAt X y).inv_mem (extendUnit_mem (U ⊓ V) a ⟨hy',hy⟩)
    · simp [v,hx,hy']
theorem clutch_left (e : Frames X) : ChangeOn e (e * clutch hUV a) 1 U := by
  classical
  intro x
  change e.val x.val * 1 / (e.val x.val * (if x.val ∈ U then 1 else extendUnit (U ⊓ V) a)) ∈ _
  simp [x.prop]
theorem clutch_right (e : Frames X) : ChangeOn e (e * clutch hUV a) (extendUnit (U ⊓ V) a) V := by
  classical
  intro x
  change e.val x.val * _ / (e.val x.val * (if x.val ∈ U then 1 else _)) ∈ _
  by_cases hx : x.val ∈ U
  · simpa [hx] using extendUnit_mem (U ⊓ V) a (x := x.val) ⟨hx,x.prop⟩
  · simp [hx]
end
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.FrameSections
