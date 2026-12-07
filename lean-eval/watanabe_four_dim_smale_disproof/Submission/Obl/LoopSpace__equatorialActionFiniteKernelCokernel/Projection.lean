module

public import Mathlib
public import LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris
import all LeanPool.HopfProblem.CuspFibre.CuspCentralHomology2
import all LeanPool.HopfProblem.HomologyTheory.SphereHomology1
import all LeanPool.HopfProblem.HomologyTheory.SphereHomology2
import all LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris
import all LeanPool.HopfProblem.TorusHomology.PeriodTorusHigherHomology1
import all LeanPool.HopfProblem.TorusHomology.PeriodTorusHigherHomology2

/-! # The projection summand for products with the two-sphere -/

namespace Submission.Obl.LoopSpace__equatorialActionFiniteKernelCokernel

open Mathoverflow1973 Mathoverflow1973.SingularMayerVietoris
open Mathoverflow1973.PeriodTorusHigherHomology

open scoped ContinuousMap

noncomputable section

public abbrev H (X : Type) [TopologicalSpace X] (j : ℕ) :=
  (SingularHomology X j : Type)

public abbrev inducedAdd {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X,Y)) (j : ℕ) :=
  (singularHomologyMap f j).toAddMonoidHom

public abbrev SphereTwo := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

private def insertPoint {T X : Type} [TopologicalSpace T] [TopologicalSpace X] (a : T) :
    C(X,T × X) := (ContinuousMap.const X a).prodMk (ContinuousMap.id X)

private def kerCongr {D E A : Type} [AddCommGroup D] [AddCommGroup E] [AddCommGroup A]
    (p : D →+ A) (q : E →+ A) (e : D ≃+ E) (he : ∀ d, q (e d) = p d) :
    p.ker ≃+ q.ker where
  toFun d := ⟨e d.1, (he _).trans d.2⟩
  invFun t := ⟨e.symm t.1, (he _).symm.trans (by rw [e.apply_symm_apply]; exact t.2)⟩
  left_inv d := Subtype.ext (e.symm_apply_apply _)
  right_inv t := Subtype.ext (e.apply_symm_apply _)
  map_add' a b := Subtype.ext (map_add e _ _)

private def splitKerEquiv {D E A C : Type} [AddCommGroup D] [AddCommGroup E]
    [AddCommGroup A] [AddCommGroup C] (p : D →+ A) (s : A →+ D) (δ : D →+ E) (q : E →+ C)
    (hs : ∀ a, p (s a) = a) (hδ : δ.ker = s.range) (hq : δ.range = q.ker) :
    p.ker ≃+ q.ker := by
  let f : p.ker →+ q.ker := (δ.comp p.ker.subtype).codRestrict q.ker fun d ↦
    hq ▸ (show δ d.val ∈ δ.range from ⟨d.val, rfl⟩)
  apply AddEquiv.ofBijective f
  constructor
  · apply (injective_iff_map_eq_zero f).2
    intro d hd
    have h : d.val ∈ δ.ker := congrArg Subtype.val hd
    rw [hδ] at h
    obtain ⟨a, ha⟩ := h
    have hz := hs a
    rw [ha, show p d.val = 0 from d.2] at hz
    exact Subtype.ext (ha.symm.trans (hz ▸ s.map_zero))
  · rintro ⟨t, ht⟩
    rw [← hq] at ht
    obtain ⟨d, hd⟩ := ht
    have hz : s (p d) ∈ δ.ker := hδ ▸ (show s (p d) ∈ s.range from ⟨_, rfl⟩)
    refine ⟨⟨d - s (p d), by change p (_ - _) = 0; simp [hs]⟩, Subtype.ext ?_⟩
    change δ (d - s (p d)) = t
    rw [map_sub, show δ (s (p d)) = 0 from hz, sub_zero, hd]

private def preimageProd {T : Type} [TopologicalSpace T] (U : Set T)
    (X : Type) [TopologicalSpace X] : ↥((Prod.fst : T × X → T) ⁻¹' U) ≃ₜ U × X where
  toFun z := (⟨z.1.1, z.2⟩, z.1.2)
  invFun z := ⟨(z.1.1,z.2),z.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
    (continuous_snd.comp continuous_subtype_val)
  continuous_invFun := ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).subtype_mk _

private def chartProj {T X : Type} [TopologicalSpace T] [TopologicalSpace X]
    (U : Set T) : C(↥((Prod.fst : T × X → T) ⁻¹' U), X) :=
  ContinuousMap.snd.comp (preimageProd U X).toHomotopyEquiv.toFun

private theorem chart_bijective {T : Type} [TopologicalSpace T] (U : Set T)
    [ContractibleSpace U] (X : Type) [TopologicalSpace X] (j : ℕ) :
    Function.Bijective (singularHomologyMap (chartProj (X := X) U) j) := by
  let e := (preimageProd U X).toHomotopyEquiv.trans
    (((ContractibleSpace.hequiv_unit U).some.prodCongr (.refl X)).trans
      (Homeomorph.uniqueProd Unit X).toHomotopyEquiv)
  exact (homotopyEquivHomologyEquiv e j).bijective

private theorem comp_apply {T X Y : Type} [TopologicalSpace T] [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(T,X)) (g : C(X,Y)) (j : ℕ) (x : H T j) :
    singularHomologyMap g j (singularHomologyMap f j x) =
      singularHomologyMap (g.comp f) j x := by
  rw [singularHomologyMap_comp, LinearMap.comp_apply]

private theorem section_proj {T X : Type} [TopologicalSpace T] [TopologicalSpace X]
    (a : T) (j : ℕ) (x : H X j) :
    singularHomologyMap ContinuousMap.snd j (singularHomologyMap (insertPoint a) j x) = x := by
  rw [comp_apply, show ContinuousMap.snd.comp (insertPoint a) = ContinuousMap.id X from rfl,
    singularHomologyMap_id]
  rfl

private theorem chart_inclusion {T X : Type} [TopologicalSpace T] [TopologicalSpace X]
    (U : Set T) [ContractibleSpace U] (a : T) (ha : a ∈ U) (j : ℕ)
    (x : H ((Prod.fst : T × X → T) ⁻¹' U) j) :
    singularHomologyMap (subtypeInclusion _) j x =
      singularHomologyMap (insertPoint a) j (singularHomologyMap (chartProj U) j x) := by
  let i := (preimageProd U X).symm.toHomotopyEquiv.toFun.comp (insertPoint (⟨a, ha⟩ : U))
  let p := chartProj (X := X) U
  have hi (b : H X j) : singularHomologyMap p j (singularHomologyMap i j b) = b := by
    rw [comp_apply, show p.comp i = ContinuousMap.id X from rfl, singularHomologyMap_id]
    rfl
  have hx := (chart_bijective U X j).1 (hi (singularHomologyMap p j x))
  conv_lhs => rw [← hx, comp_apply]
  rfl

private abbrev PK (T X : Type) [TopologicalSpace T] [TopologicalSpace X] (j : ℕ) :=
  (inducedAdd (ContinuousMap.snd : C(T × X, X)) j).ker

private def changeParam {T Y : Type} [TopologicalSpace T] [TopologicalSpace Y]
    (e : T ≃ₕ Y) (X : Type) [TopologicalSpace X] (j : ℕ) : PK T X j ≃+ PK Y X j :=
  kerCongr _ _ (homotopyEquivHomologyEquiv (e.prodCongr (.refl X)) j).toAddEquiv
    (fun x ↦ comp_apply _ _ _ x)

private def coverStep {T : Type} [TopologicalSpace T] (U V : Set T)
    (hU : IsOpen U) (hV : IsOpen V) (hc : U ∪ V = Set.univ)
    [ContractibleSpace U] [ContractibleSpace V] (a : T) (ha : a ∈ U ∩ V)
    (X : Type) [TopologicalSpace X] (j : ℕ) :
    PK T X (j+1) ≃+ PK (U ∩ V : Set T) X j := by
  let A := (Prod.fst : T × X → T) ⁻¹' U
  let B := (Prod.fst : T × X → T) ⁻¹' V
  let W := (U ∩ V : Set T)
  have hA := hU.preimage (continuous_fst (X := T) (Y := X))
  have hB := hV.preimage (continuous_fst (X := T) (Y := X))
  have hcov : A ∪ B = Set.univ := by rw [← Set.preimage_union, hc, Set.preimage_univ]
  let δ := connectingHomomorphism A B hA hB hcov j
  let q := singularHomologyMap (chartProj (X := X) W) j
  let s := singularHomologyMap (insertPoint (X := X) a) (j+1)
  have hright : δ.ker = s.range := by
    rw [← exact_at_ambient A B hA hB hcov]
    ext z
    constructor
    · rintro ⟨⟨x,y⟩,rfl⟩
      rw [rightHomologyMap_apply, chart_inclusion U a ha.1, chart_inclusion V a ha.2,
        ← map_add]
      exact ⟨_,rfl⟩
    · rintro ⟨b,rfl⟩
      let i := (preimageProd U X).symm.toHomotopyEquiv.toFun.comp (insertPoint (⟨a,ha.1⟩ : U))
      exact ⟨(singularHomologyMap i (j+1) b,0), by
        rw [rightHomologyMap_apply, map_zero, add_zero, comp_apply]; rfl⟩
  have hleft : δ.range = q.ker := by
    rw [exact_at_intersection A B hA hB hcov]
    let iu := ContinuousMap.inclusion (Set.inter_subset_left : A ∩ B ⊆ A)
    let iv := ContinuousMap.inclusion (Set.inter_subset_right : A ∩ B ⊆ B)
    have pu (x : H (A ∩ B : Set _) j) :
        singularHomologyMap (chartProj U) j (singularHomologyMap iu j x) = q x :=
      comp_apply _ _ _ x
    have pv (x : H (A ∩ B : Set _) j) :
        singularHomologyMap (chartProj V) j (singularHomologyMap iv j x) = q x :=
      comp_apply _ _ _ x
    ext x
    rw [LinearMap.mem_ker, leftHomologyMap_apply]
    change (singularHomologyMap iu j x, -singularHomologyMap iv j x) = 0 ↔ q x = 0
    constructor
    · intro h
      rw [← pu, show singularHomologyMap iu j x = 0 from congrArg Prod.fst h, map_zero]
    · intro h
      have hu := (chart_bijective U X j).1 ((pu x).trans (h.trans (map_zero _).symm))
      have hv := (chart_bijective V X j).1 ((pv x).trans (h.trans (map_zero _).symm))
      rw [hu,hv,neg_zero]
      rfl
  exact (splitKerEquiv _ s.toAddMonoidHom δ.toAddMonoidHom q.toAddMonoidHom
    (section_proj a _) (congrArg Submodule.toAddSubgroup hright)
    (congrArg Submodule.toAddSubgroup hleft)).trans
    (kerCongr _ _ (homeomorphHomologyEquiv (preimageProd W X) j).toAddEquiv
      (fun x ↦ comp_apply _ _ _ x))

/-- In degree j+2 the projection kernel for S² × X is isomorphic to Hⱼ(X).
The boundary for the two-chart cover reduces it to the circle projection kernel. -/
public def sphereProjectionKernel (X : Type) [TopologicalSpace X] (j : ℕ) :
    (inducedAdd (ContinuousMap.snd : C(SphereTwo × X, X)) (j+2)).ker ≃+ H X j := by
  let S := SphereHomology.UnitSphere 1
  let T := CuspCentralHomology.Suspension S
  let U : Set T := CuspCentralHomology.Suspension.northOpen
  let V : Set T := CuspCentralHomology.Suspension.southOpen
  let e := (CuspCentralHomology.Suspension.middleBandHomotopyEquiv (X := S)).trans
    (SphereHomology.sphereCircleHomeomorph.trans SphereHomology.unitCircleAddCircleHomeomorph).toHomotopyEquiv
  let a : (U ∩ V : Set T) := e.invFun 0
  letI : Nonempty S := ⟨SphereHomology.basePoint 1⟩
  letI : ContractibleSpace U := CuspCentralHomology.Suspension.northOpen_contractibleSpace
  letI : ContractibleSpace V := CuspCentralHomology.Suspension.southOpen_contractibleSpace
  let E := circleProductHomologyEquiv X j
  let q := AddMonoidHom.fst (H X (j+1)) (H X j)
  let k : q.ker ≃+ H X j :=
    { toFun := fun z ↦ z.val.2
      invFun := fun z ↦ ⟨(0,z),rfl⟩
      left_inv := fun z ↦ Subtype.ext (Prod.ext z.prop.symm rfl)
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  exact (changeParam (SphereHomology.suspensionSphereHomeomorph 1).symm.toHomotopyEquiv X _).trans
    ((coverStep U V CuspCentralHomology.Suspension.northOpen_isOpen
      CuspCentralHomology.Suspension.southOpen_isOpen CuspCentralHomology.Suspension.open_cover
      a.val a.prop X (j+1)).trans
      ((changeParam e X (j+1)).trans ((kerCongr _ q E.toAddEquiv (fun _ ↦ rfl)).trans k)))

end
end Submission.Obl.LoopSpace__equatorialActionFiniteKernelCokernel
