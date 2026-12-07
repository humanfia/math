import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.WeilSections
import Submission.Lib.CurvePicard.CurvePoints
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.FrameSections
open AlgebraicGeometry CategoryTheory TopologicalSpace
open Submission.Lib.CurvePicard CurveDivisors
open Submission.Lib.CuspidalDivisorCriterion
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
variable {X : Scheme.{u}} [IsIntegral X] {k : Type u} [Field k] (p : X ⟶ Spec (.of k))
abbrev scalarAt (x : X) : k →+* X.presheaf.stalk x :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop ≫ X.presheaf.germ ⊤ x trivial).hom
def stalkModule (x : X) : ModuleCat k :=
  letI := (scalarAt p x).toAlgebra
  ModuleCat.of k (X.presheaf.stalk x)
def stalkLinear (x : X) : stalkModule p x →ₗ[k] functionModule p :=
  letI := (scalarAt p x).toAlgebra
  letI := functionScalars p
  AlgHom.toLinearMap (A := X.presheaf.stalk x) (B := X.functionField) {
    toRingHom := stalkRat x
    commutes' _ := X.algebraMap_germ_eq_germToFunctionField (U := ⊤) (x := x) trivial _ }
variable [IsAlgClosed k] [SmoothOfRelativeDimension 1 p]
private theorem residue_projection (x : Point X) :
    ∃ ρ : X.presheaf.stalk x.val →+* k, ρ.comp (scalarAt p x.val) = RingHom.id k ∧
      RingHom.ker ρ = IsLocalRing.maximalIdeal _ := by
  obtain ⟨a,rfl⟩ := (geometricCurvePoints p).surjective x
  let y := a.val (IsLocalRing.closedPoint k)
  let ρ := Scheme.stalkClosedPointTo a.val
  have eq : ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop ≫ X.presheaf.germ ⊤ y trivial) ≫ ρ = 𝟙 _ := by
    simp only [Category.assoc]
    rw [Scheme.germ_stalkClosedPointTo]
    change (Scheme.ΓSpecIso _).inv ≫ p.appTop ≫ a.val.appTop ≫ (Scheme.ΓSpecIso _).hom = _
    rw [← Scheme.Hom.comp_appTop_assoc,a.prop]
    simp
  have h : ρ.hom.comp (scalarAt p y) = RingHom.id k := congrArg CommRingCat.Hom.hom eq
  exact ⟨ρ.hom,h,IsLocalRing.ker_eq_maximalIdeal _ (fun r => ⟨scalarAt p y r,DFunLike.congr_fun h r⟩)⟩
def residueLinear (x : Point X) : stalkModule p x.val →ₗ[k] k :=
  letI := (scalarAt p x.val).toAlgebra
  let ρ := (residue_projection p x).choose
  AlgHom.toLinearMap (A := X.presheaf.stalk x.val) (B := k) {
    toRingHom := ρ
    commutes' r := DFunLike.congr_fun (residue_projection p x).choose_spec.1 r }
theorem residueLinear_eq_zero (x : Point X) (a : X.presheaf.stalk x.val) :
    residueLinear p x a = 0 ↔ a ∈ IsLocalRing.maximalIdeal _ := by
  rw [← (residue_projection p x).choose_spec.2]
  rfl
variable [IsLocallyNoetherian X] [NoetherianSpace X]
  (hd : ∀ x : Point X, IsDiscreteValuationRing (X.presheaf.stalk x.val))
  (D : Point X →₀ ℤ) (U : X.Opens) [Nonempty U] (x : Point X)
def orderScale : X.functionFieldˣ := (exists_order_one hd x).choose ^ (D x)
omit [NoetherianSpace X] in
theorem orderScale_ord : X.ord (orderScale hd D x).val x.val = D x := by
  rw [orderScale,Units.val_zpow_eq_zpow_val,Scheme.ord_zpow,(exists_order_one hd x).choose_spec,mul_one]
def scaledStalk (hx : x.val ∈ U) : weilSpace hd D p U →ₗ[k] stalkModule p x.val := by
  let := functionScalars p
  let j := stalkLinear p x.val
  let b := orderScale hd D x
  let t0 : weilSpace hd D p U →ₗ[k] X.functionField := (weilSpace hd D p U).subtype
  let t : weilSpace hd D p U →ₗ[k] X.functionField := b⁻¹.val • t0
  let lift := LinearEquiv.ofInjective j (IsFractionRing.injective (X.presheaf.stalk x.val) X.functionField)
  refine lift.symm.toLinearMap.comp (t.codRestrict j.range fun z => ?_)
  change ∃ a : X.presheaf.stalk x.val, stalkRat x.val a = b⁻¹.val * (show X.functionField from z.val)
  have := hd x
  apply (Scheme.exists_algebraMap_eq_iff_ord_nonneg _).mpr
  obtain hz | h := (mem_weilSpace hd D p U z.val).mp z.prop
  · rw [hz,mul_zero,Scheme.ord_zero,Pi.zero_apply]
  · by_cases hz : (z.val : X.functionField) = 0
    · rw [hz,mul_zero,Scheme.ord_zero,Pi.zero_apply]
    · rw [Scheme.ord_mul b⁻¹.ne_zero hz,Units.val_inv_eq_inv_val,Scheme.ord_inv,orderScale_ord]
      have := h x hx
      omega
omit [IsAlgClosed k] [SmoothOfRelativeDimension 1 p] in
theorem scaledStalk_spec (hx : x.val ∈ U) (z : weilSpace hd D p U) :
    stalkRat x.val (scaledStalk p hd D U x hx z) =
      (orderScale hd D x)⁻¹.val * (show X.functionField from z.val) := by
  let := functionScalars p
  let j := stalkLinear p x.val
  let lift := LinearEquiv.ofInjective j (IsFractionRing.injective (X.presheaf.stalk x.val) X.functionField)
  exact congrArg Subtype.val (lift.apply_symm_apply _)
def pointEvaluation (hx : x.val ∈ U) : weilSpace hd D p U →ₗ[k] k :=
  (residueLinear p x).comp (scaledStalk p hd D U x hx)
theorem pointEvaluation_eq_zero (hx : x.val ∈ U) (z : weilSpace hd D p U) (hz : z.val ≠ 0) :
    pointEvaluation p hd D U x hx z = 0 ↔ D x + 1 ≤ X.ord z.val x.val := by
  have := hd x
  let a := scaledStalk p hd D U x hx z
  let b := orderScale hd D x
  have ha : a ≠ (0 : X.presheaf.stalk x.val) := by
    intro h
    have he := scaledStalk_spec p hd D U x hx z
    exact mul_ne_zero b⁻¹.ne_zero hz (he.symm.trans (by change stalkRat x.val a = 0; rw [h,map_zero]))
  rw [pointEvaluation,LinearMap.comp_apply,residueLinear_eq_zero,Scheme.mem_maximalIdeal_iff_one_le_ord ha,
    scaledStalk_spec,Scheme.ord_mul b⁻¹.ne_zero hz,Units.val_inv_eq_inv_val,Scheme.ord_inv,orderScale_ord]
  omega
def pointInclusion : weilSpace hd (D + Finsupp.single x 1) p U →ₗ[k] weilSpace hd D p U :=
  Submodule.inclusion (le_weilSpace hd _ p le_rfl (fun y _ => by
    classical
    change D y ≤ D y + Finsupp.single x 1 y
    simp [Finsupp.single_apply]
    split <;> omega))
omit [IsAlgClosed k] [SmoothOfRelativeDimension 1 p] in
theorem mem_pointInclusion (z : weilSpace hd D p U) :
    z ∈ (pointInclusion p hd D U x).range ↔
      (x.val ∈ U → z.val ≠ 0 → D x + 1 ≤ X.ord z.val x.val) := by
  classical
  have eq : z ∈ (pointInclusion p hd D U x).range ↔ z.val ∈ weilSpace hd (D + Finsupp.single x 1) p U :=
    ⟨fun ⟨a,ha⟩ => (congrArg Subtype.val ha) ▸ a.prop,fun h => ⟨⟨z.val,h⟩,Subtype.ext rfl⟩⟩
  rw [eq,mem_weilSpace]
  constructor
  · rintro (hz | h) hx hn
    · exact (hn hz).elim
    · simpa using h x hx
  · intro h
    obtain hz | hn := eq_or_ne (z.val : X.functionField) 0
    · exact Or.inl hz
    · right
      intro y hy
      obtain rfl | hxy := eq_or_ne x y
      · simpa using h hy hn
      · simpa [Finsupp.single_eq_of_ne (Ne.symm hxy)] using
          (((mem_weilSpace hd D p U z.val).mp z.prop).resolve_left hn y hy)
open Classical in
theorem pointInclusion_cokernel (hU : IsAffineOpen U) :
    let q := weilSpace hd D p U ⧸ (pointInclusion p hd D U x).range
    Module.Finite k q ∧ Module.finrank k q = (if x.val ∈ U then 1 else 0) := by
  classical
  let j := pointInclusion p hd D U x
  by_cases hx : x.val ∈ U
  · let v := pointEvaluation p hd D U x hx
    have hv : v.ker = j.range := by
      ext z
      rw [LinearMap.mem_ker,mem_pointInclusion]
      by_cases hz : z = 0
      · simp [hz]
      · have hn : z.val ≠ 0 := fun h => hz (Subtype.ext h)
        simpa [hx,hn,v] using pointEvaluation_eq_zero p hd D U x hx z hn
    obtain ⟨z,hz,ho⟩ := exists_exact_order hd D p U hU x hx
    have hn : v z ≠ 0 := fun h => by
      have := (pointEvaluation_eq_zero p hd D U x hx z hz).mp h
      omega
    have surj : Function.Surjective v := fun r => ⟨(r / v z) • z,by simp [hn]⟩
    let q := (Submodule.quotEquivOfEq _ _ hv.symm).trans (v.quotKerEquivOfSurjective surj)
    exact ⟨Module.Finite.equiv q.symm,by rw [q.finrank_eq,Module.finrank_self,ite_eq_left hx]⟩
  · have he : j.range = ⊤ := top_unique fun z _ => (mem_pointInclusion p hd D U x z).mpr (fun h => (hx h).elim)
    change Module.Finite k (_ ⧸ j.range) ∧ Module.finrank k (_ ⧸ j.range) = _
    rw [he,ite_eq_right hx]
    exact ⟨inferInstance,Module.finrank_zero_of_subsingleton⟩
end
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.FrameSections
