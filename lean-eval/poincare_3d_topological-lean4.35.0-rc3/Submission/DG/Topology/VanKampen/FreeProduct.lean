-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Algebra/Group/FreeProduct.lean, DifferentialGeometry/Topology/VanKampen/FreeProduct.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Algebra.Group.PUnit
import Mathlib.Algebra.Group.ULift
import Mathlib.GroupTheory.Coprod.Basic
import Mathlib.GroupTheory.CoprodI
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Submission.DG.Topology.VanKampen.AmalgamatedProduct

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Algebra/Group/FreeProduct.lean ======
section


set_option autoImplicit false

universe u v

namespace DifferentialGeometry.Algebra.Group

theorem coprodI_subsingleton_iff {ι : Type u} (G : ι → Type v) [∀ i, Group (G i)] :
    Subsingleton (Monoid.CoprodI G) ↔ ∀ i, Subsingleton (G i) := by
  constructor
  · intro h i
    constructor
    intro x y
    apply Monoid.CoprodI.of_injective i
    exact h.elim _ _
  · intro h
    constructor
    intro x y
    suffices all_eq_one : ∀ z : Monoid.CoprodI G, z = 1 by
      exact (all_eq_one x).trans (all_eq_one y).symm
    intro z
    induction z using Monoid.CoprodI.induction_on with
    | one => rfl
    | of i g =>
        have hg : g = 1 := (h i).elim _ _
        simp [hg]
    | mul x y hx hy => simp [hx, hy]

universe w x

def coprodIMap {ι : Type u}
    (G : ι → Type v) (H : ι → Type w)
    [∀ i, Group (G i)] [∀ i, Group (H i)]
    (f : ∀ i, G i →* H i) : Monoid.CoprodI G →* Monoid.CoprodI H :=
  Monoid.CoprodI.lift fun i ↦
    (Monoid.CoprodI.of : H i →* Monoid.CoprodI H).comp (f i)

@[simp]
theorem coprodIMap_comp_of {ι : Type u}
    (G : ι → Type v) (H : ι → Type w)
    [∀ i, Group (G i)] [∀ i, Group (H i)]
    (f : ∀ i, G i →* H i) (i : ι) :
    (coprodIMap G H f).comp (Monoid.CoprodI.of : G i →* Monoid.CoprodI G) =
      (Monoid.CoprodI.of : H i →* Monoid.CoprodI H).comp (f i) := by
  exact Monoid.CoprodI.lift_comp_of _ i

@[simp]
theorem coprodIMap_of {ι : Type u}
    (G : ι → Type v) (H : ι → Type w)
    [∀ i, Group (G i)] [∀ i, Group (H i)]
    (f : ∀ i, G i →* H i) (i : ι) (g : G i) :
    coprodIMap G H f (Monoid.CoprodI.of g) = Monoid.CoprodI.of (f i g) := by
  rw [← MonoidHom.comp_apply, coprodIMap_comp_of]
  rfl

def coprodIMulEquiv {ι : Type u}
    (G : ι → Type v) (H : ι → Type w)
    [∀ i, Group (G i)] [∀ i, Group (H i)]
    (e : ∀ i, G i ≃* H i) : Monoid.CoprodI G ≃* Monoid.CoprodI H :=
  MonoidHom.toMulEquiv
    (coprodIMap G H fun i ↦ (e i).toMonoidHom)
    (coprodIMap H G fun i ↦ (e i).symm.toMonoidHom)
    (by
      apply Monoid.CoprodI.ext_hom
      intro i
      ext g
      simp)
    (by
      apply Monoid.CoprodI.ext_hom
      intro i
      ext h
      simp)

@[simp]
theorem coprodIMulEquiv_comp_of {ι : Type u}
    (G : ι → Type v) (H : ι → Type w)
    [∀ i, Group (G i)] [∀ i, Group (H i)]
    (e : ∀ i, G i ≃* H i) (i : ι) :
    (↑(coprodIMulEquiv G H e) : Monoid.CoprodI G →* Monoid.CoprodI H).comp
        (Monoid.CoprodI.of : G i →* Monoid.CoprodI G) =
      (Monoid.CoprodI.of : H i →* Monoid.CoprodI H).comp (e i).toMonoidHom := by
  exact coprodIMap_comp_of G H (fun i ↦ (e i).toMonoidHom) i

noncomputable def coprodIReindexEquiv
    {ι : Type u} {κ : Type v} (G : ι → Type w) (H : κ → Type x)
    [∀ i, Group (G i)] [∀ j, Group (H j)]
    (e : ι ≃ κ) (f : ∀ i, G i ≃* H (e i)) :
    Monoid.CoprodI G ≃* Monoid.CoprodI H := by
  let forward : Monoid.CoprodI G →* Monoid.CoprodI H :=
    Monoid.CoprodI.lift fun i ↦
      (Monoid.CoprodI.of : H (e i) →* Monoid.CoprodI H).comp
        (f i).toMonoidHom
  let inverseFactors : ∀ j, H j →* Monoid.CoprodI G :=
    Equiv.piCongrLeft (fun j ↦ H j →* Monoid.CoprodI G) e fun i ↦
      (Monoid.CoprodI.of : G i →* Monoid.CoprodI G).comp
        (f i).symm.toMonoidHom
  let inverse : Monoid.CoprodI H →* Monoid.CoprodI G :=
    Monoid.CoprodI.lift inverseFactors
  refine MonoidHom.toMulEquiv forward inverse ?_ ?_
  · apply Monoid.CoprodI.ext_hom
    intro i
    ext g
    simp [forward, inverse, inverseFactors]
  · apply Monoid.CoprodI.ext_hom
    intro j
    obtain ⟨i, rfl⟩ := e.surjective j
    ext h
    simp [forward, inverse, inverseFactors]

@[simp]
theorem coprodIReindexEquiv_comp_of
    {ι : Type u} {κ : Type v} (G : ι → Type w) (H : κ → Type x)
    [∀ i, Group (G i)] [∀ j, Group (H j)]
    (e : ι ≃ κ) (f : ∀ i, G i ≃* H (e i)) (i : ι) :
    (↑(coprodIReindexEquiv G H e f) : Monoid.CoprodI G →* Monoid.CoprodI H).comp
        (Monoid.CoprodI.of : G i →* Monoid.CoprodI G) =
      (Monoid.CoprodI.of : H (e i) →* Monoid.CoprodI H).comp
        (f i).toMonoidHom := by
  rfl

noncomputable def coprodIEmptyEquivPUnit
    (G : Empty → Type v) [∀ i, Group (G i)] :
    Monoid.CoprodI G ≃* PUnit := by
  letI : Subsingleton (Monoid.CoprodI G) :=
    (coprodI_subsingleton_iff G).mpr fun i ↦ i.elim
  letI : Unique (Monoid.CoprodI G) :=
    { default := 1
      uniq := fun x ↦ Subsingleton.elim x 1 }
  exact MulEquiv.ofUnique

def coprodISingletonToFactor (H : Type v) [Group H] :
    Monoid.CoprodI (fun _ : PUnit ↦ H) →* H :=
  Monoid.CoprodI.lift fun _ ↦ MonoidHom.id H

def factorToCoprodISingleton (H : Type v) [Group H] :
    H →* Monoid.CoprodI (fun _ : PUnit ↦ H) :=
  Monoid.CoprodI.of (M := fun _ : PUnit ↦ H) (i := PUnit.unit)

theorem coprodISingletonMaps_forward_inverse (H : Type v) [Group H] :
    (coprodISingletonToFactor H).comp (factorToCoprodISingleton H) =
      MonoidHom.id H := by
  ext h
  simp [coprodISingletonToFactor, factorToCoprodISingleton]

theorem coprodISingletonMaps_inverse_forward (H : Type v) [Group H] :
    (factorToCoprodISingleton H).comp (coprodISingletonToFactor H) =
      MonoidHom.id (Monoid.CoprodI (fun _ : PUnit ↦ H)) := by
  apply Monoid.CoprodI.ext_hom
  intro i
  rcases i with ⟨⟩
  ext h
  simp [factorToCoprodISingleton, coprodISingletonToFactor]

def coprodISingletonEquiv (H : Type v) [Group H] :
    Monoid.CoprodI (fun _ : PUnit ↦ H) ≃* H :=
  MonoidHom.toMulEquiv
    (coprodISingletonToFactor H)
    (factorToCoprodISingleton H)
    (coprodISingletonMaps_inverse_forward H)
    (coprodISingletonMaps_forward_inverse H)

@[simp]
theorem coprodISingletonEquiv_of (H : Type v) [Group H] (h : H) :
    coprodISingletonEquiv H
      (Monoid.CoprodI.of (M := fun _ : PUnit ↦ H) (i := PUnit.unit) h) = h := by
  rfl

abbrev boolCoprodFamily (G : Type u) (H : Type v) : Bool → Type (max u v)
  | false => ULift.{v} G
  | true => ULift.{u} H

instance boolCoprodFamilyGroup (G : Type u) (H : Type v) [Group G] [Group H]
    (i : Bool) : Group (boolCoprodFamily G H i) := by
  cases i <;> simp only [boolCoprodFamily] <;> infer_instance

def coprodIBoolToCoprod (G : Type u) (H : Type v) [Group G] [Group H] :
    Monoid.CoprodI (boolCoprodFamily G H) →* Monoid.Coprod G H :=
  Monoid.CoprodI.lift fun
    | false => Monoid.Coprod.inl.comp
        (MulEquiv.ulift : ULift.{v} G ≃* G).toMonoidHom
    | true => Monoid.Coprod.inr.comp
        (MulEquiv.ulift : ULift.{u} H ≃* H).toMonoidHom

def coprodToCoprodIBool (G : Type u) (H : Type v) [Group G] [Group H] :
    Monoid.Coprod G H →* Monoid.CoprodI (boolCoprodFamily G H) :=
  Monoid.Coprod.lift
    ((Monoid.CoprodI.of : boolCoprodFamily G H false →*
      Monoid.CoprodI (boolCoprodFamily G H)).comp
        (MulEquiv.ulift : ULift.{v} G ≃* G).symm.toMonoidHom)
    ((Monoid.CoprodI.of : boolCoprodFamily G H true →*
      Monoid.CoprodI (boolCoprodFamily G H)).comp
        (MulEquiv.ulift : ULift.{u} H ≃* H).symm.toMonoidHom)

theorem coprodIBoolMaps_forward_inverse (G : Type u) (H : Type v) [Group G] [Group H] :
    (coprodIBoolToCoprod G H).comp (coprodToCoprodIBool G H) =
      MonoidHom.id (Monoid.Coprod G H) := by
  apply Monoid.Coprod.hom_ext
  · ext g
    simp [coprodIBoolToCoprod, coprodToCoprodIBool]
  · ext h
    simp [coprodIBoolToCoprod, coprodToCoprodIBool]

theorem coprodIBoolMaps_inverse_forward (G : Type u) (H : Type v) [Group G] [Group H] :
    (coprodToCoprodIBool G H).comp (coprodIBoolToCoprod G H) =
      MonoidHom.id (Monoid.CoprodI (boolCoprodFamily G H)) := by
  apply Monoid.CoprodI.ext_hom
  intro i
  cases i <;> ext g <;> simp [coprodIBoolToCoprod, coprodToCoprodIBool]

def coprodIBoolEquivCoprod (G : Type u) (H : Type v) [Group G] [Group H] :
    Monoid.CoprodI (boolCoprodFamily G H) ≃* Monoid.Coprod G H :=
  MonoidHom.toMulEquiv (coprodIBoolToCoprod G H) (coprodToCoprodIBool G H)
    (coprodIBoolMaps_inverse_forward G H) (coprodIBoolMaps_forward_inverse G H)

theorem coprodIBoolEquivCoprod_of_false (G : Type u) (H : Type v) [Group G] [Group H]
    (g : ULift.{v} G) :
    coprodIBoolEquivCoprod G H (Monoid.CoprodI.of (i := false) g) =
      Monoid.Coprod.inl g.down := by
  rfl

theorem coprodIBoolEquivCoprod_of_true (G : Type u) (H : Type v) [Group G] [Group H]
    (h : ULift.{u} H) :
    coprodIBoolEquivCoprod G H (Monoid.CoprodI.of (i := true) h) =
      Monoid.Coprod.inr h.down := by
  rfl

end DifferentialGeometry.Algebra.Group
end
-- ====== end DifferentialGeometry/Topology/Algebra/Group/FreeProduct.lean ======

-- ====== begin DifferentialGeometry/Topology/VanKampen/FreeProduct.lean ======
section


set_option autoImplicit false

open CategoryTheory Set

universe u

namespace DifferentialGeometry.Topology.VanKampen

abbrev fundamentalGroupFreeProduct {X : Type u} [TopologicalSpace X]
    (U V : Set X) (x₀ : X) (hx₀ : x₀ ∈ U ∩ V) :=
  Monoid.CoprodI (fundamentalGroupFactor U V x₀ hx₀)

noncomputable def fundamentalGroupFreeProductLeft {X : Type u} [TopologicalSpace X]
    (U V : Set X) (x₀ : X) (hx₀ : x₀ ∈ U ∩ V) :
    GrpCat.of (FundamentalGroup U (leftBasepoint U x₀ hx₀.1)) ⟶
      GrpCat.of (fundamentalGroupFreeProduct U V x₀ hx₀) :=
  GrpCat.ofHom (Monoid.CoprodI.of
    (M := fundamentalGroupFactor U V x₀ hx₀) (i := false))

noncomputable def fundamentalGroupFreeProductRight {X : Type u} [TopologicalSpace X]
    (U V : Set X) (x₀ : X) (hx₀ : x₀ ∈ U ∩ V) :
    GrpCat.of (FundamentalGroup V (rightBasepoint V x₀ hx₀.2)) ⟶
      GrpCat.of (fundamentalGroupFreeProduct U V x₀ hx₀) :=
  GrpCat.ofHom (Monoid.CoprodI.of
    (M := fundamentalGroupFactor U V x₀ hx₀) (i := true))

theorem fundamentalGroupFreeProduct_coverSquare_commutes
    {X : Type u} [TopologicalSpace X]
    (U V : Set X) (x₀ : X) (hx₀ : x₀ ∈ U ∩ V)
    [SimplyConnectedSpace (↑(U ∩ V))] :
    fundamentalGroupInterToLeft U V x₀ hx₀ ≫
        fundamentalGroupFreeProductLeft U V x₀ hx₀ =
      fundamentalGroupInterToRight U V x₀ hx₀ ≫
        fundamentalGroupFreeProductRight U V x₀ hx₀ := by
  apply GrpCat.ext
  intro w
  change Monoid.CoprodI.of (M := fundamentalGroupFactor U V x₀ hx₀) (i := false)
      ((fundamentalGroupInterToLeft U V x₀ hx₀).hom w) =
    Monoid.CoprodI.of (M := fundamentalGroupFactor U V x₀ hx₀) (i := true)
      ((fundamentalGroupInterToRight U V x₀ hx₀).hom w)
  have hw : w = 1 := Subsingleton.elim _ _
  subst w
  simp only [map_one]

noncomputable def freeProductToFundamentalGroup
    {X : Type u} [TopologicalSpace X]
    (U V : Set X) (x₀ : X) (hx₀ : x₀ ∈ U ∩ V) :
    GrpCat.of (fundamentalGroupFreeProduct U V x₀ hx₀) ⟶
      GrpCat.of (FundamentalGroup X x₀) :=
  GrpCat.ofHom (Monoid.CoprodI.lift (fundamentalGroupFactorToAmbient U V x₀ hx₀))

theorem fundamentalGroupFreeProductLeft_toFundamentalGroup
    {X : Type u} [TopologicalSpace X]
    (U V : Set X) (x₀ : X) (hx₀ : x₀ ∈ U ∩ V) :
    fundamentalGroupFreeProductLeft U V x₀ hx₀ ≫
        freeProductToFundamentalGroup U V x₀ hx₀ =
      fundamentalGroupLeftToAmbient U x₀ hx₀.1 := by
  apply GrpCat.ext
  intro g
  change Monoid.CoprodI.lift (fundamentalGroupFactorToAmbient U V x₀ hx₀)
      (Monoid.CoprodI.of (M := fundamentalGroupFactor U V x₀ hx₀) (i := false) g) =
    (fundamentalGroupLeftToAmbient U x₀ hx₀.1).hom g
  rw [Monoid.CoprodI.lift_of]
  rfl

theorem fundamentalGroupFreeProductRight_toFundamentalGroup
    {X : Type u} [TopologicalSpace X]
    (U V : Set X) (x₀ : X) (hx₀ : x₀ ∈ U ∩ V) :
    fundamentalGroupFreeProductRight U V x₀ hx₀ ≫
        freeProductToFundamentalGroup U V x₀ hx₀ =
      fundamentalGroupRightToAmbient V x₀ hx₀.2 := by
  apply GrpCat.ext
  intro g
  change Monoid.CoprodI.lift (fundamentalGroupFactorToAmbient U V x₀ hx₀)
      (Monoid.CoprodI.of (M := fundamentalGroupFactor U V x₀ hx₀) (i := true) g) =
    (fundamentalGroupRightToAmbient V x₀ hx₀.2).hom g
  rw [Monoid.CoprodI.lift_of]
  rfl

noncomputable def fundamentalGroupToFreeProduct
    {X : Type u} [TopologicalSpace X]
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = univ)
    (x₀ : X) (hx₀ : x₀ ∈ U ∩ V)
    [PathConnectedSpace U] [PathConnectedSpace V]
    [SimplyConnectedSpace (↑(U ∩ V))] :
    GrpCat.of (FundamentalGroup X x₀) ⟶
      GrpCat.of (fundamentalGroupFreeProduct U V x₀ hx₀) :=
  (fundamentalGroup_isPushout U V hU hV hcover x₀ hx₀).desc
    (fundamentalGroupFreeProductLeft U V x₀ hx₀)
    (fundamentalGroupFreeProductRight U V x₀ hx₀)
    (fundamentalGroupFreeProduct_coverSquare_commutes U V x₀ hx₀)

theorem fundamentalGroupLeftToAmbient_toFreeProduct
    {X : Type u} [TopologicalSpace X]
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = univ)
    (x₀ : X) (hx₀ : x₀ ∈ U ∩ V)
    [PathConnectedSpace U] [PathConnectedSpace V]
    [SimplyConnectedSpace (↑(U ∩ V))] :
    fundamentalGroupLeftToAmbient U x₀ hx₀.1 ≫
        fundamentalGroupToFreeProduct U V hU hV hcover x₀ hx₀ =
      fundamentalGroupFreeProductLeft U V x₀ hx₀ := by
  apply (fundamentalGroup_isPushout U V hU hV hcover x₀ hx₀).inl_desc

theorem fundamentalGroupRightToAmbient_toFreeProduct
    {X : Type u} [TopologicalSpace X]
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = univ)
    (x₀ : X) (hx₀ : x₀ ∈ U ∩ V)
    [PathConnectedSpace U] [PathConnectedSpace V]
    [SimplyConnectedSpace (↑(U ∩ V))] :
    fundamentalGroupRightToAmbient V x₀ hx₀.2 ≫
        fundamentalGroupToFreeProduct U V hU hV hcover x₀ hx₀ =
      fundamentalGroupFreeProductRight U V x₀ hx₀ := by
  apply (fundamentalGroup_isPushout U V hU hV hcover x₀ hx₀).inr_desc

theorem freeProductCanonicalMaps_forward_inverse
    {X : Type u} [TopologicalSpace X]
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = univ)
    (x₀ : X) (hx₀ : x₀ ∈ U ∩ V)
    [PathConnectedSpace U] [PathConnectedSpace V]
    [SimplyConnectedSpace (↑(U ∩ V))] :
    fundamentalGroupToFreeProduct U V hU hV hcover x₀ hx₀ ≫
        freeProductToFundamentalGroup U V x₀ hx₀ =
      𝟙 (GrpCat.of (FundamentalGroup X x₀)) := by
  apply (fundamentalGroup_isPushout U V hU hV hcover x₀ hx₀).hom_ext
  · rw [← Category.assoc, fundamentalGroupLeftToAmbient_toFreeProduct,
      fundamentalGroupFreeProductLeft_toFundamentalGroup, Category.comp_id]
  · rw [← Category.assoc, fundamentalGroupRightToAmbient_toFreeProduct,
      fundamentalGroupFreeProductRight_toFundamentalGroup, Category.comp_id]

theorem freeProductCanonicalMaps_inverse_forward
    {X : Type u} [TopologicalSpace X]
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = univ)
    (x₀ : X) (hx₀ : x₀ ∈ U ∩ V)
    [PathConnectedSpace U] [PathConnectedSpace V]
    [SimplyConnectedSpace (↑(U ∩ V))] :
    freeProductToFundamentalGroup U V x₀ hx₀ ≫
        fundamentalGroupToFreeProduct U V hU hV hcover x₀ hx₀ =
      𝟙 (GrpCat.of (fundamentalGroupFreeProduct U V x₀ hx₀)) := by
  apply GrpCat.hom_ext
  apply Monoid.CoprodI.ext_hom
  intro i
  cases i with
  | false =>
      have hleft : fundamentalGroupFreeProductLeft U V x₀ hx₀ ≫
            (freeProductToFundamentalGroup U V x₀ hx₀ ≫
              fundamentalGroupToFreeProduct U V hU hV hcover x₀ hx₀) =
          fundamentalGroupFreeProductLeft U V x₀ hx₀ ≫ 𝟙 _ := by
        rw [← Category.assoc, fundamentalGroupFreeProductLeft_toFundamentalGroup,
          fundamentalGroupLeftToAmbient_toFreeProduct, Category.comp_id]
      simpa only [fundamentalGroupFreeProductLeft, GrpCat.hom_comp,
        GrpCat.hom_id, GrpCat.hom_ofHom] using congrArg GrpCat.Hom.hom hleft
  | true =>
      have hright : fundamentalGroupFreeProductRight U V x₀ hx₀ ≫
            (freeProductToFundamentalGroup U V x₀ hx₀ ≫
              fundamentalGroupToFreeProduct U V hU hV hcover x₀ hx₀) =
          fundamentalGroupFreeProductRight U V x₀ hx₀ ≫ 𝟙 _ := by
        rw [← Category.assoc, fundamentalGroupFreeProductRight_toFundamentalGroup,
          fundamentalGroupRightToAmbient_toFreeProduct, Category.comp_id]
      simpa only [fundamentalGroupFreeProductRight, GrpCat.hom_comp,
        GrpCat.hom_id, GrpCat.hom_ofHom] using congrArg GrpCat.Hom.hom hright

noncomputable def fundamentalGroupEquivFreeProduct
    {X : Type u} [TopologicalSpace X]
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = univ)
    (x₀ : X) (hx₀ : x₀ ∈ U ∩ V)
    [PathConnectedSpace U] [PathConnectedSpace V]
    [SimplyConnectedSpace (↑(U ∩ V))] :
    fundamentalGroupFreeProduct U V x₀ hx₀ ≃* FundamentalGroup X x₀ :=
  MonoidHom.toMulEquiv
    (freeProductToFundamentalGroup U V x₀ hx₀).hom
    (fundamentalGroupToFreeProduct U V hU hV hcover x₀ hx₀).hom
    (congrArg GrpCat.Hom.hom <|
      freeProductCanonicalMaps_inverse_forward U V hU hV hcover x₀ hx₀)
    (congrArg GrpCat.Hom.hom <|
      freeProductCanonicalMaps_forward_inverse U V hU hV hcover x₀ hx₀)

theorem fundamentalGroupEquivFreeProduct_comp_left
    {X : Type u} [TopologicalSpace X]
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = univ)
    (x₀ : X) (hx₀ : x₀ ∈ U ∩ V)
    [PathConnectedSpace U] [PathConnectedSpace V]
    [SimplyConnectedSpace (↑(U ∩ V))] :
    (fundamentalGroupEquivFreeProduct U V hU hV hcover x₀ hx₀).toMonoidHom.comp
        (fundamentalGroupFreeProductLeft U V x₀ hx₀).hom =
      (fundamentalGroupLeftToAmbient U x₀ hx₀.1).hom := by
  exact congrArg GrpCat.Hom.hom
    (fundamentalGroupFreeProductLeft_toFundamentalGroup U V x₀ hx₀)

theorem fundamentalGroupEquivFreeProduct_comp_right
    {X : Type u} [TopologicalSpace X]
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = univ)
    (x₀ : X) (hx₀ : x₀ ∈ U ∩ V)
    [PathConnectedSpace U] [PathConnectedSpace V]
    [SimplyConnectedSpace (↑(U ∩ V))] :
    (fundamentalGroupEquivFreeProduct U V hU hV hcover x₀ hx₀).toMonoidHom.comp
        (fundamentalGroupFreeProductRight U V x₀ hx₀).hom =
      (fundamentalGroupRightToAmbient V x₀ hx₀.2).hom := by
  exact congrArg GrpCat.Hom.hom
    (fundamentalGroupFreeProductRight_toFundamentalGroup U V x₀ hx₀)

end DifferentialGeometry.Topology.VanKampen
end
-- ====== end DifferentialGeometry/Topology/VanKampen/FreeProduct.lean ======
