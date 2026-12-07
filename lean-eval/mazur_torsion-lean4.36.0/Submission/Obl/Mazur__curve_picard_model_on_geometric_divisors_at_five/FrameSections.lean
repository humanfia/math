import Submission.Lib.CurvePicard.PicardClasses
import Mathlib.AlgebraicGeometry.Modules.Tilde
import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import Mathlib.Topology.Sheaves.LocalPredicate
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.FrameSections
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter Topology Opposite
open Submission.Lib.CurvePicard
open TopCat
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
universe u
noncomputable section
variable {X : Scheme.{u}}
abbrev Frames (X : Scheme.{u}) := LocalEquations.equations (Picard.regularAt X)
abbrev Values (U : X.Opens) := (x : U) → X.presheaf.stalk x.val
def germs (U : X.Opens) : Γ(X, U) →+* Values U :=
  RingHom.pi fun x => (X.presheaf.germ U x x.prop).hom
theorem germs_injective (U : X.Opens) : Function.Injective (germs U) :=
  fun a b h => TopCat.Presheaf.section_ext X.sheaf U a b fun x hx => congrFun h ⟨x,hx⟩
/-- Regularity of a family of stalk elements near a specified point. -/
def Regular {U : X.Opens} (s : Values U) (x : U) : Prop :=
  ∃ (V : X.Opens) (_ : x.val ∈ V) (i : V ≤ U) (t : Γ(X,V)),
    ∀ y : V, s ⟨y.val, i y.prop⟩ = germs V t y
theorem regular_germs {U : X.Opens} (t : Γ(X,U)) (x : U) : Regular (germs U t) x :=
  ⟨U, x.prop, le_rfl, t, fun _ => rfl⟩
private theorem res_germ {U V : X.Opens} (i : V ≤ U) (t : Γ(X,U)) (y : V) :
    germs V (X.presheaf.map i.hom.op t) y = germs U t ⟨y.val,i y.prop⟩ :=
  X.presheaf.germ_res_apply i.hom y.val y.prop t
theorem regular_iff_germs {U : X.Opens} {s : Values U} :
    (∀ x, Regular s x) ↔ ∃ t : Γ(X,U), germs U t = s := by
  constructor
  · intro h
    choose V hV i t ht using h
    have comp : TopCat.Presheaf.IsCompatible X.presheaf V t := by
      intro x y
      apply germs_injective
      funext z
      change germs _ (X.presheaf.map inf_le_left.hom.op _) z =
        germs _ (X.presheaf.map inf_le_right.hom.op _) z
      rw [res_germ, res_germ, ← ht x, ← ht y]
    obtain ⟨a, ha, -⟩ := X.sheaf.existsUnique_gluing' V U (fun x => (i x).hom)
      (fun z hz => Opens.mem_iSup.mpr ⟨⟨z,hz⟩, hV ⟨z,hz⟩⟩) t comp
    refine ⟨a, funext fun x => ?_⟩
    exact (res_germ (i x) a ⟨x.val, hV x⟩).symm.trans
      ((congrArg (fun b => germs (V x) b ⟨x.val,hV x⟩) (ha x)).trans (ht x _).symm)
  · rintro ⟨t, rfl⟩
    exact regular_germs t
theorem regular_res {U V : X.Opens} (i : V ≤ U) {s : Values U} {x : V}
    (h : Regular s ⟨x.val,i x.prop⟩) :
    Regular (fun y : V => s ⟨y.val,i y.prop⟩) x := by
  obtain ⟨W, hx, j, a, ha⟩ := h
  exact ⟨W ⊓ V, ⟨hx,x.prop⟩, inf_le_right, X.presheaf.map inf_le_left.hom.op a,
    fun z => (ha ⟨z.val,z.prop.1⟩).trans (res_germ inf_le_left a z).symm⟩
theorem regular_congr {U : X.Opens} {s t : Values U} (x : U)
    (V : X.Opens) (hx : x.val ∈ V) (h : ∀ y : U, y.val ∈ V → s y = t y)
    (hs : Regular s x) : Regular t x := by
  obtain ⟨W, hw, i, a, ha⟩ := hs
  refine ⟨W ⊓ V, ⟨hw,hx⟩, inf_le_left.trans i, X.presheaf.map inf_le_left.hom.op a, ?_⟩
  intro y
  exact (h _ y.prop.2).symm.trans ((ha ⟨y.val,y.prop.1⟩).trans (res_germ inf_le_left a y).symm)
private theorem regular_op {U : X.Opens} (op : ∀ {R : Type u} [CommRing R], R → R → R)
    (hn : ∀ {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) a b,
      f (op a b) = op (f a) (f b)) {s t : Values U} {x : U} (h : Regular s x) (h' : Regular t x) :
    Regular (fun y => op (s y) (t y)) x := by
  obtain ⟨V,hv,i,a,ha⟩ := h
  obtain ⟨W,hw,j,b,hb⟩ := h'
  refine ⟨V ⊓ W, ⟨hv,hw⟩, inf_le_left.trans i, op (X.presheaf.map inf_le_left.hom.op a)
    (X.presheaf.map inf_le_right.hom.op b), ?_⟩
  intro z
  change _ = (X.presheaf.germ _ z.val z.prop).hom _
  rw [hn]
  change _ = op (germs _ _ z) (germs _ _ z)
  rw [res_germ, res_germ, ← ha, ← hb]
/-- Locally regular stalk families form a ring even when the scheme is nonreduced. -/
def regularRing {U : X.Opens} (x : U) : Subring (Values U) where
  carrier := {s | Regular s x}
  one_mem' := (germs U).map_one ▸ regular_germs 1 x
  zero_mem' := (germs U).map_zero ▸ regular_germs 0 x
  add_mem' := regular_op (· + ·) (fun f => f.map_add)
  mul_mem' := regular_op (· * ·) (fun f => f.map_mul)
  neg_mem' {s} hs := by
    obtain ⟨V,hv,i,a,ha⟩ := hs
    exact ⟨V,hv,i,-a,fun z => by rw [map_neg]; exact congrArg Neg.neg (ha z)⟩
abbrev unitValues (U : X.Opens) (c : Picard.Families X) : Values U := fun x => (c x.val).val
theorem regular_unitValues {U : X.Opens} {c : Picard.Families X} {x : U}
    (h : c ∈ Picard.regularAt X x.val) : unitValues U c ∈ regularRing x := by
  obtain ⟨V,hv,t,ht⟩ := h
  refine ⟨V ⊓ U, ⟨hv,x.prop⟩, inf_le_right, X.presheaf.map inf_le_left.hom.op t.val, fun y => ?_⟩
  exact (congrArg Units.val (ht y.val y.prop.1)).trans (res_germ inf_le_left t.val y).symm
scoped instance valuesAlgebra (U : X.Opens) : Algebra Γ(X,U) (Values U) := (germs U).toAlgebra
/-- The coordinates of a section divided by its frame are regular at each point. -/
def sections (e : Frames X) (U : X.Opens) : Submodule Γ(X,U) (Values U) where
  carrier := {s | ∀ x : U, s * unitValues U (e.val x.val)⁻¹ ∈ regularRing x}
  zero_mem' x := by rw [zero_mul]; exact (regularRing x).zero_mem
  add_mem' {a b} ha hb x := by rw [add_mul]; exact (regularRing x).add_mem (ha x) (hb x)
  smul_mem' a b hb x := by
    change germs U a * b * _ ∈ _
    rw [mul_assoc]
    exact (regularRing x).mul_mem (regular_germs a x) (hb x)
theorem mem_sections_in_frame {e : Frames X} {U : X.Opens} {c : Picard.Families X}
    (hc : ∀ x : U, e.val x.val / c ∈ Picard.regularAt X x.val) (s : Values U) :
    s ∈ sections e U ↔ ∃ t : Γ(X,U), s = germs U t * unitValues U c := by
  have hinv (x : U) : c / e.val x.val ∈ Picard.regularAt X x.val := by
    simpa only [inv_div] using (Picard.regularAt X x.val).inv_mem (hc x)
  constructor
  · intro hs
    have h : ∀ x : U, Regular (s * unitValues U c⁻¹) x := by
      intro x
      have eq : s * unitValues U (e.val x.val)⁻¹ * unitValues U (e.val x.val / c) =
          s * unitValues U c⁻¹ := by
        funext y
        change (s y * ↑((e.val x.val y.val)⁻¹)) * ↑(e.val x.val y.val / c y.val) =
          s y * ↑((c y.val)⁻¹)
        simp [div_eq_mul_inv, mul_assoc]
      exact eq ▸ (regularRing x).mul_mem (hs x) (regular_unitValues (hc x))
    obtain ⟨t,ht⟩ := regular_iff_germs.mp h
    refine ⟨t, ?_⟩
    rw [ht]
    funext y
    change s y = s y * ↑((c y.val)⁻¹) * ↑(c y.val)
    simp [mul_assoc]
  · rintro ⟨t,rfl⟩ x
    have eq : germs U t * unitValues U (c / e.val x.val) =
        germs U t * unitValues U c * unitValues U (e.val x.val)⁻¹ := by
      funext y
      change germs U t y * ↑(c y.val / e.val x.val y.val) =
        germs U t y * ↑(c y.val) * ↑((e.val x.val y.val)⁻¹)
      simp [div_eq_mul_inv, mul_assoc]
    exact eq ▸ (regularRing x).mul_mem (regular_germs t x) (regular_unitValues (hinv x))
/-- On each frame domain the sections are freely generated by the frame. -/
def frameEquiv (e : Frames X) (U : X.Opens) (c : Picard.Families X)
    (hc : ∀ x : U, e.val x.val / c ∈ Picard.regularAt X x.val) :
    Γ(X,U) ≃ₗ[Γ(X,U)] sections e U :=
  LinearEquiv.ofBijective
    { toFun t := ⟨germs U t * unitValues U c, (mem_sections_in_frame hc _).mpr ⟨_,rfl⟩⟩
      map_add' a b := Subtype.ext (by simp [add_mul])
      map_smul' a b := Subtype.ext (show germs U (a*b) * _ = germs U a * (germs U b * _) by
        rw [map_mul, mul_assoc]) }
    ⟨fun a b h => germs_injective U <| funext fun y => by
        have hz := congrArg (fun v : sections e U => v.val y) h
        exact (c y.val).isUnit.mul_left_inj.mp hz,
      fun s => by obtain ⟨t, ht⟩ := (mem_sections_in_frame hc s.val).mp s.prop
                  exact ⟨t, Subtype.ext ht.symm⟩⟩
def predicate (e : Frames X) : TopCat.LocalPredicate (X := X) (fun x => X.presheaf.stalk x) where
  pred {U} s := s ∈ sections e U
  res i s hs x := regular_res i.le (hs (i x))
  locality s h x := by
    obtain ⟨V,hV,i,ht⟩ := h x
    obtain ⟨W,hw,j,a,ha⟩ := ht ⟨x.val,hV⟩
    exact ⟨W,hw,j.trans i.le,a,ha⟩
def modulePresheaf (e : Frames X) : X.PresheafOfModules where
  obj U := ModuleCat.of _ (sections e U.unop)
  map {U V} i := ModuleCat.ofHom (Y := (ModuleCat.restrictScalars (X.ringCatSheaf.obj.map i).hom).obj
    (ModuleCat.of _ (sections e V.unop))) {
    toFun s := ⟨fun x => s.val (i.unop x), (predicate e).res i.unop s.val s.prop⟩
    map_add' _ _ := rfl
    map_smul' r s := by
      apply Subtype.ext
      funext x
      exact congrArg (· * s.val (i.unop x))
        (X.presheaf.germ_res_apply i.unop x.val x.prop r).symm }
  map_id _ := rfl
  map_comp _ _ := rfl
/-- The locally free sheaf associated to a representative of a line class. -/
def sheaf (e : Frames X) : X.Modules where
  val := modulePresheaf e
  isSheaf := (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget AddCommGrpCat) _).mpr
    (TopCat.subpresheafToTypes.isSheaf (predicate e))
variable (e : Frames X)
/-- A choice of ordinary frame identifies the restricted sheaf with the structure sheaf. -/
def overFrameIso (U : X.Opens) (c : Picard.Families X)
    (hc : ∀ x : U, e.val x.val / c ∈ Picard.regularAt X x.val) :
    SheafOfModules.unit _ ≅ (sheaf e).over U :=
  (SheafOfModules.fullyFaithfulForget _).preimageIso <|
    PresheafOfModules.isoMk (fun W => (frameEquiv e W.unop.left c
      (fun x => hc ⟨x.val,W.unop.hom.le x.prop⟩)).toModuleIso) <| by
      intro V W i
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro a
      apply Subtype.ext
      funext x
      exact congrArg (· * (c x.val).val) (X.presheaf.germ_res_apply i.unop.left x.val x.prop a)
theorem exists_frame_neighborhood (x : X) :
    ∃ U : X.Opens, x ∈ U ∧ ∀ y : U, e.val y.val / e.val x ∈ Picard.regularAt X y.val := by
  obtain ⟨V, hV, ho, hx⟩ := mem_nhds_iff.mp (e.prop x)
  exact ⟨⟨V,ho⟩, hx, fun y => hV y.prop⟩
theorem locallyFree : (sheaf e).IsLocallyFree := by
  choose U hx hU using exists_frame_neighborhood e
  let iso (x : X) : SheafOfModules.free PUnit.{u+1} ≅ (sheaf e).over (U x) :=
    Limits.coproductUniqueIso (fun _ : PUnit.{u+1} => SheafOfModules.unit _) ≪≫
      overFrameIso e (U x) (e.val x) (hU x)
  let data : (sheaf e).LocalGeneratorsData := {
    I := X
    X := U
    coversTop := (Opens.coversTop_iff _ _).mpr (top_unique (fun x _ =>
      Opens.mem_iSup.mpr ⟨x,hx x⟩))
    generators x := {
      I := PUnit.{u+1}
      s := ((sheaf e).over (U x)).freeHomEquiv (iso x).hom
      epi := by rw [Equiv.symm_apply_apply]; infer_instance } }
  have : data.IsLocallyFreeData := by
    constructor
    intro x
    dsimp only [data, SheafOfModules.GeneratingSections.π]
    rw [Equiv.symm_apply_apply]
    infer_instance
  exact data.isLocallyFree
theorem quasicoherent : (sheaf e).IsQuasicoherent := by
  have := locallyFree e
  infer_instance
end
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.FrameSections
