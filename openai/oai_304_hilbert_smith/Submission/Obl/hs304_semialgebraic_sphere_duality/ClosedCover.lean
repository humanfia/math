import Submission.Obl.hs304_semialgebraic_sphere_duality.BallDual

/-!
# Closed-cover triangles of constant coefficients

For closed subsets `A, B` of a Hausdorff space `X`, the actual sequence
`0 ⟶ LC (A ∪ B) ⟶ LC A ⊞ LC B ⟶ LC (A ∩ B) ⟶ 0` of direct-image coefficient
sheaves is short exact, so every triangulated, isomorphism-closed property of
`Ambient X` containing the constant complexes of `A`, `B` and `A ∩ B`
contains that of `A ∪ B`.

Adapted from session x0610 of this LOT tree (obligation o165, branch x0610,
Submission/Lib/HS304PolyhedronCutoff/{ClosedCoverSections,ClosedCoverSheaf,
ClosedSubsetSheaf,ClosedSubsetSurjection,SheafKernels,SubsetUnionTriangle,
ClosedSubsetDerived,SubsetFiniteModels}.lean), specialized to real coefficients.
-/

set_option autoImplicit false

namespace Submission.Obl.hs304_semialgebraic_sphere_duality

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TopologicalSpace Opposite
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CoefficientSheaf

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

noncomputable section

local instance closedCoverDerivedChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X

local instance closedCoverPushAdditive {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (TopCat.Sheaf.pushforward (ModuleCat ℝ) f).Additive where
  map_add := by intros; rfl

section Sections

variable {X : Type*} [TopologicalSpace X]

/-- Sections on `A ∩ U` and `B ∩ U` of a closed cover glue on `U`. -/
theorem closedCover_preimage_sections_glue (A B U : Set X)
    (hA : IsClosed A) (hB : IsClosed B) (hcover : A ∪ B = Set.univ)
    (f : LocallyConstant {x : A | (x.1 : X) ∈ U} ℝ)
    (g : LocallyConstant {x : B | (x.1 : X) ∈ U} ℝ)
    (hfg : ∀ (x : X) (ha : x ∈ A) (hb : x ∈ B) (hu : x ∈ U),
      f ⟨⟨x, ha⟩, hu⟩ = g ⟨⟨x, hb⟩, hu⟩) :
    ∃ s : LocallyConstant U ℝ,
      (∀ x, s ⟨x.1.1, x.2⟩ = f x) ∧ (∀ x, s ⟨x.1.1, x.2⟩ = g x) := by
  classical
  let AU : Set U := {x | (x.1 : X) ∈ A}
  let BU : Set U := {x | (x.1 : X) ∈ B}
  have hAU : IsClosed AU := hA.preimage continuous_subtype_val
  have hBU : IsClosed BU := hB.preimage continuous_subtype_val
  have hU : AU ∪ BU = Set.univ := by
    ext x
    have hx : x.1 ∈ A ∪ B := by rw [hcover]; trivial
    simp only [Set.mem_union, Set.mem_univ, iff_true]
    exact hx
  let f' : LocallyConstant AU ℝ := f.comap
    ⟨fun x => ⟨⟨x.1.1, x.2⟩, x.1.2⟩, by fun_prop⟩
  let g' : LocallyConstant BU ℝ := g.comap
    ⟨fun x => ⟨⟨x.1.1, x.2⟩, x.1.2⟩, by fun_prop⟩
  have hagree : ∀ x (hx : x ∈ AU ∩ BU), f' ⟨x, hx.1⟩ = g' ⟨x, hx.2⟩ := by
    intro x hx
    exact hfg x.1 hx.1 hx.2 x.2
  refine ⟨LocallyConstant.piecewise hAU hBU hU f' g' hagree, ?_, ?_⟩
  · intro x
    exact LocallyConstant.piecewise_apply_left hAU hBU hU f' g' hagree
      ⟨x.1.1, x.2⟩ x.1.2
  · intro x
    exact LocallyConstant.piecewise_apply_right hAU hBU hU f' g' hagree
      ⟨x.1.1, x.2⟩ x.1.2

end Sections

variable {X : TopCat.{0}}

/-- Restriction between the actual direct images for nested subspaces. -/
def subsetCoefficientRestriction (A B : Set X) (h : B ⊆ A) :
    subsetCoefficientSheaf A ⟶ subsetCoefficientSheaf B where
  hom := {
    app U := ModuleCat.ofHom (LocallyConstant.comapₗ ℝ
      (show C({x : B | (x.1 : X) ∈ U.unop}, {x : A | (x.1 : X) ∈ U.unop}) from
        ⟨fun x => ⟨⟨x.1.1, h x.1.2⟩, x.2⟩, by fun_prop⟩))
    naturality := by intro U V i; ext f; rfl }

theorem ambientCoefficientRestriction_comp (A B : Set X) (h : B ⊆ A) :
    ambientCoefficientRestriction A ≫ subsetCoefficientRestriction A B h =
      ambientCoefficientRestriction B := by
  apply CategoryTheory.Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  ext f
  rfl

/-- Constant coefficients on a closed subspace extend locally in any larger
subspace. -/
theorem subsetCoefficientRestriction_epi (A B : Set X) (h : B ⊆ A) (hB : IsClosed B) :
    Epi (subsetCoefficientRestriction A B h) := by
  classical
  apply (TopCat.Sheaf.isLocallySurjective_iff_epi _).mp
  apply (TopCat.Presheaf.isLocallySurjective_iff _).mpr
  intro U t x hxU
  change LocallyConstant {y : B | (y.1 : X) ∈ U} ℝ at t
  let q : C(B, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let D : Set B := q ⁻¹' (U : Set X)
  have hD : IsOpen D := U.isOpen.preimage q.continuous
  have hDx : q ⁻¹' {x} ⊆ D := by
    intro y hy
    change (y.1 : X) ∈ U
    change (y.1 : X) = x at hy
    rw [hy]
    exact hxU
  let a : ℝ := if hxB : x ∈ B then t ⟨⟨x, hxB⟩, hxU⟩ else 0
  have heq : ∀ y : q ⁻¹' {x},
      t ⟨y.1, hDx y.2⟩ = (LocallyConstant.const D a) ⟨y.1, hDx y.2⟩ := by
    intro y
    have hy : (y.1.1 : X) = x := y.2
    have hxB : x ∈ B := hy ▸ y.1.2
    change t ⟨y.1, hDx y.2⟩ = a
    dsimp only [a]
    rw [dite_eq_left hxB]
    apply congrArg t
    exact Subtype.ext (Subtype.ext hy)
  obtain ⟨V, hV, hxV, hVD, hconst⟩ := locallyConstant_equal_near_fiber q
    hB.isClosedMap_subtype_val x D hD hDx t (LocallyConstant.const D a) heq
  let W : Opens X := ⟨V ∩ U, hV.inter U.isOpen⟩
  have hWU : W ≤ U := fun _ hz => hz.2
  refine ⟨W, hWU, ⟨LocallyConstant.const {y : A | (y.1 : X) ∈ W} a, ?_⟩, hxV, hxU⟩
  apply LocallyConstant.ext
  intro y
  exact (hconst ⟨y.1, y.2.1⟩).symm

/-- Sections of the sheaf biproduct, with their actual two projections. -/
def sheafBiprodSectionsEquiv (F G : RealSheaf X) (U : (Opens X)ᵒᵖ) :
    ((F ⊞ G).obj.obj U) ≃ₗ[ℝ] (F.obj.obj U × G.obj.obj U) where
  toFun t := ((biprod.fst : F ⊞ G ⟶ F).hom.app U t,
    (biprod.snd : F ⊞ G ⟶ G).hom.app U t)
  invFun t := (biprod.inl : F ⟶ F ⊞ G).hom.app U t.1 +
    (biprod.inr : G ⟶ F ⊞ G).hom.app U t.2
  map_add' _ _ := by ext <;> apply map_add
  map_smul' _ _ := by ext <;> apply map_smul
  left_inv t := by
    have h := congrArg (fun m : F ⊞ G ⟶ F ⊞ G => (m.hom.app U).hom t)
      (biprod.total (X := F) (Y := G))
    exact h
  right_inv t := by
    have h11 := congrArg (fun m : F ⟶ F => (m.hom.app U).hom t.1)
      (biprod.inl_fst (X := F) (Y := G))
    have h12 := congrArg (fun m : G ⟶ F => (m.hom.app U).hom t.2)
      (biprod.inr_fst (X := F) (Y := G))
    have h21 := congrArg (fun m : F ⟶ G => (m.hom.app U).hom t.1)
      (biprod.inl_snd (X := F) (Y := G))
    have h22 := congrArg (fun m : G ⟶ G => (m.hom.app U).hom t.2)
      (biprod.inr_snd (X := F) (Y := G))
    change ((biprod.fst : F ⊞ G ⟶ F).hom.app U).hom
      (((biprod.inl : F ⟶ F ⊞ G).hom.app U).hom t.1) = t.1 at h11
    change ((biprod.fst : F ⊞ G ⟶ F).hom.app U).hom
      (((biprod.inr : G ⟶ F ⊞ G).hom.app U).hom t.2) = 0 at h12
    change ((biprod.snd : F ⊞ G ⟶ G).hom.app U).hom
      (((biprod.inl : F ⟶ F ⊞ G).hom.app U).hom t.1) = 0 at h21
    change ((biprod.snd : F ⊞ G ⟶ G).hom.app U).hom
      (((biprod.inr : G ⟶ F ⊞ G).hom.app U).hom t.2) = t.2 at h22
    apply Prod.ext
    · change ((biprod.fst : F ⊞ G ⟶ F).hom.app U).hom _ = _
      rw [map_add, h11, h12]
      exact add_zero _
    · change ((biprod.snd : F ⊞ G ⟶ G).hom.app U).hom _ = _
      rw [map_add, h21, h22]
      exact zero_add _

/-- The constant-coefficient restriction-and-difference complex for two
subspaces, formed in the actual category of module sheaves. -/
def closedCoverSheafComplex (A B : Set X) : ShortComplex (RealSheaf X) where
  X₁ := LC X
  X₂ := subsetCoefficientSheaf A ⊞ subsetCoefficientSheaf B
  X₃ := subsetCoefficientSheaf (A ∩ B)
  f := biprod.lift (ambientCoefficientRestriction A) (ambientCoefficientRestriction B)
  g := biprod.fst ≫ subsetCoefficientRestriction A (A ∩ B) Set.inter_subset_left -
    biprod.snd ≫ subsetCoefficientRestriction B (A ∩ B) Set.inter_subset_right
  zero := by
    simp only [Preadditive.comp_sub, ← Category.assoc, biprod.lift_fst, biprod.lift_snd,
      ambientCoefficientRestriction_comp, sub_self]

theorem closedCoverSheafComplex_f_sections (A B : Set X) (U : (Opens X)ᵒᵖ)
    (s : LocallyConstant U.unop ℝ) :
    sheafBiprodSectionsEquiv _ _ U
      (((closedCoverSheafComplex A B).f.hom.app U).hom s) =
        (((ambientCoefficientRestriction A).hom.app U).hom s,
         ((ambientCoefficientRestriction B).hom.app U).hom s) := by
  apply Prod.ext
  · exact congrArg (fun m => (m.hom.app U).hom s)
      (biprod.lift_fst (ambientCoefficientRestriction A) (ambientCoefficientRestriction B))
  · exact congrArg (fun m => (m.hom.app U).hom s)
      (biprod.lift_snd (ambientCoefficientRestriction A) (ambientCoefficientRestriction B))

theorem closedCoverSheafComplex_exact_and_mono (A B : Set X) (hA : IsClosed A)
    (hB : IsClosed B) (hcover : A ∪ B = Set.univ) :
    (closedCoverSheafComplex A B).Exact ∧ Mono (closedCoverSheafComplex A B).f := by
  apply sheaf_exact_and_mono_of_sections
  · intro U t
    constructor
    · intro ht
      let p : LocallyConstant {x : A | (x.1 : X) ∈ U.unop} ℝ ×
          LocallyConstant {x : B | (x.1 : X) ∈ U.unop} ℝ :=
        sheafBiprodSectionsEquiv _ _ U t
      have hagree : ∀ (x : X) (ha : x ∈ A) (hb : x ∈ B) (hu : x ∈ U.unop),
          p.1 ⟨⟨x, ha⟩, hu⟩ = p.2 ⟨⟨x, hb⟩, hu⟩ := by
        intro x ha hb hu
        have hx := congrArg
          (fun s : LocallyConstant {y : ↥(A ∩ B) | (y.1 : X) ∈ U.unop} ℝ =>
            s ⟨⟨x, ha, hb⟩, hu⟩) ht
        exact sub_eq_zero.mp hx
      obtain ⟨s, hsA, hsB⟩ := closedCover_preimage_sections_glue A B U.unop
        hA hB hcover p.1 p.2 hagree
      refine ⟨s, ?_⟩
      apply (sheafBiprodSectionsEquiv _ _ U).injective
      rw [closedCoverSheafComplex_f_sections]
      apply Prod.ext
      · exact LocallyConstant.ext fun x => hsA x
      · exact LocallyConstant.ext fun x => hsB x
    · rintro ⟨s, rfl⟩
      have hz := congrArg (fun m => (m.hom.app U).hom s)
        (closedCoverSheafComplex A B).zero
      exact hz
  · intro U s t hst
    change LocallyConstant U.unop ℝ at s t
    have hp := congrArg (sheafBiprodSectionsEquiv _ _ U) hst
    rw [closedCoverSheafComplex_f_sections, closedCoverSheafComplex_f_sections] at hp
    apply LocallyConstant.ext
    intro x
    have hx : (x.1 : X) ∈ A ∪ B := by rw [hcover]; trivial
    rcases hx with hx | hx
    · exact congrArg (fun p : LocallyConstant {y : A | (y.1 : X) ∈ U.unop} ℝ ×
          LocallyConstant {y : B | (y.1 : X) ∈ U.unop} ℝ =>
        p.1 ⟨⟨x.1, hx⟩, x.2⟩) hp
    · exact congrArg (fun p : LocallyConstant {y : A | (y.1 : X) ∈ U.unop} ℝ ×
          LocallyConstant {y : B | (y.1 : X) ∈ U.unop} ℝ =>
        p.2 ⟨⟨x.1, hx⟩, x.2⟩) hp

/-- The finite closed-cover sequence of actual constant-coefficient sheaves
is short exact. -/
theorem closedCoverSheafComplex_shortExact (A B : Set X) (hA : IsClosed A) (hB : IsClosed B)
    (hcover : A ∪ B = Set.univ) : (closedCoverSheafComplex A B).ShortExact := by
  obtain ⟨he, hm⟩ := closedCoverSheafComplex_exact_and_mono A B hA hB hcover
  let := hm
  have : Epi (subsetCoefficientRestriction A (A ∩ B) Set.inter_subset_left) :=
    subsetCoefficientRestriction_epi A (A ∩ B) Set.inter_subset_left (hA.inter hB)
  have : Epi (closedCoverSheafComplex A B).g := by
    apply epi_of_epi_fac
      (f := (biprod.inl : subsetCoefficientSheaf A ⟶
        subsetCoefficientSheaf A ⊞ subsetCoefficientSheaf B))
      (h := subsetCoefficientRestriction A (A ∩ B) Set.inter_subset_left)
    simp [closedCoverSheafComplex, Preadditive.comp_sub]
  exact ⟨he⟩

/-- A homeomorphism over the base identifies the actual direct-image
coefficient sheaves. -/
def locallyConstantPushIsoOfHomeomorph {Y Z : TopCat.{0}} (e : X ≃ₜ Y) (f : X ⟶ Z)
    (g : Y ⟶ Z) (h : ∀ x, g (e x) = f x) :
    locallyConstantPushforward ℝ ℝ f ≅ locallyConstantPushforward ℝ ℝ g where
  hom := { hom := {
    app U := ModuleCat.ofHom (LocallyConstant.comapₗ ℝ
      (show C(g ⁻¹' (U.unop : Set Z), f ⁻¹' (U.unop : Set Z)) from
        ⟨fun y => ⟨e.symm y.1, by
          change f (e.symm y.1) ∈ U.unop
          rw [← h, e.apply_symm_apply]
          exact y.2⟩, by fun_prop⟩))
    naturality := by intro U V i; ext s; rfl } }
  inv := { hom := {
    app U := ModuleCat.ofHom (LocallyConstant.comapₗ ℝ
      (show C(f ⁻¹' (U.unop : Set Z), g ⁻¹' (U.unop : Set Z)) from
        ⟨fun x => ⟨e x.1, by
          change g (e x.1) ∈ U.unop
          rw [h]
          exact x.2⟩, by fun_prop⟩))
    naturality := by intro U V i; ext s; rfl } }
  hom_inv_id := by
    apply CategoryTheory.Sheaf.hom_ext
    apply NatTrans.ext
    funext U
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    change LocallyConstant (f ⁻¹' (U.unop : Set Z)) ℝ at s
    apply LocallyConstant.ext
    intro x
    change s ⟨e.symm (e x.1), _⟩ = s x
    congr 1
    exact Subtype.ext (e.symm_apply_apply x.1)
  inv_hom_id := by
    apply CategoryTheory.Sheaf.hom_ext
    apply NatTrans.ext
    funext U
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    change LocallyConstant (g ⁻¹' (U.unop : Set Z)) ℝ at s
    apply LocallyConstant.ext
    intro x
    change s ⟨e (e.symm x.1), _⟩ = s x
    congr 1
    exact Subtype.ext (e.apply_symm_apply x.1)

/-- A nested subspace has exactly the topology of its direct subspace. -/
def nestedSubsetHomeomorph (C A : Set X) (hAC : A ⊆ C) :
    ↥((Subtype.val : C → X) ⁻¹' A) ≃ₜ A where
  toFun := fun x => ⟨x.1.1, x.2⟩
  invFun := fun x => ⟨⟨x.1, hAC x.2⟩, x.2⟩
  left_inv := by intro x; rfl
  right_inv := by intro x; rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Removing the redundant middle subspace from a nested inclusion gives the
same actual direct-image coefficient sheaf. -/
def nestedSubsetCoefficientIso (C A : Set X) (hAC : A ⊆ C) :
    (TopCat.Sheaf.pushforward (ModuleCat ℝ)
      (show TopCat.of C ⟶ X from TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)).obj
        (subsetCoefficientSheaf (X := TopCat.of C) (Subtype.val ⁻¹' A)) ≅
      subsetCoefficientSheaf A := by
  let e := nestedSubsetHomeomorph C A hAC
  let f : TopCat.of ↥((Subtype.val : C → X) ⁻¹' A) ⟶ X :=
    TopCat.ofHom ⟨fun x => x.1.1, by fun_prop⟩
  let g : TopCat.of A ⟶ X := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  change locallyConstantPushforward ℝ ℝ f ≅ locallyConstantPushforward ℝ ℝ g
  exact locallyConstantPushIsoOfHomeomorph e f g (fun _ => rfl)

/-- The actual direct image of constant coefficients on a subspace, placed in
degree zero. -/
def subsetCoefficientComplex (X : TopCat.{0}) (A : Set X) : Ambient X :=
  (DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).obj (subsetCoefficientSheaf A)

theorem subsetCoefficientSheaf_empty_isZero (X : TopCat.{0}) :
    IsZero (subsetCoefficientSheaf (X := X) ∅) := by
  rw [IsZero.iff_id_eq_zero]
  apply CategoryTheory.Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro s
  apply LocallyConstant.ext
  intro x
  exact False.elim x.1.2

theorem subsetCoefficientComplex_empty_isZero (X : TopCat.{0}) :
    IsZero (subsetCoefficientComplex X ∅) :=
  (DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).map_isZero
    (subsetCoefficientSheaf_empty_isZero X)

/-- Closed-cover triangles preserve any fixed triangulated property of the
actual subspace coefficient complexes. -/
theorem subsetCoefficientComplex_union (X : TopCat.{0}) [T2Space X]
    (P : ObjectProperty (Ambient X)) [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]
    (A B : Set X) (hA : IsClosed A) (hB : IsClosed B)
    (hPA : P (subsetCoefficientComplex X A)) (hPB : P (subsetCoefficientComplex X B))
    (hPAB : P (subsetCoefficientComplex X (A ∩ B))) :
    P (subsetCoefficientComplex X (A ∪ B)) := by
  let C : Set X := A ∪ B
  let q : TopCat.of C ⟶ X := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let F := TopCat.Sheaf.pushforward (ModuleCat ℝ) q
  have : F.Additive := ⟨by intros; rfl⟩
  have : F.PreservesHomology := closed_injective_pushforward_exact q
    (hA.union hB).isClosedMap_subtype_val Subtype.val_injective
  have : PreservesFiniteColimits F := F.preservesFiniteColimits_of_preservesHomology
  let A' : Set C := Subtype.val ⁻¹' A
  let B' : Set C := Subtype.val ⁻¹' B
  have hcover : A' ∪ B' = Set.univ := by
    ext x
    exact iff_true_intro x.2
  let S := closedCoverSheafComplex (X := TopCat.of C) A' B'
  have hS : (S.map F).ShortExact :=
    (closedCoverSheafComplex_shortExact (X := TopCat.of C) A' B'
      (hA.preimage continuous_subtype_val) (hB.preimage continuous_subtype_val)
      hcover).map_of_exact F
  let J := DerivedCategory.Plus.singleFunctor (RealSheaf X) 0
  have : J.Additive := by dsimp [J]; infer_instance
  have : PreservesBinaryBiproducts (F ⋙ J) :=
    preservesBinaryBiproducts_of_preservesBinaryProducts (F ⋙ J)
  have hFA : P (J.obj (F.obj (subsetCoefficientSheaf (X := TopCat.of C) A'))) := by
    exact P.prop_of_iso (J.mapIso (nestedSubsetCoefficientIso C A Set.subset_union_left)).symm hPA
  have hFB : P (J.obj (F.obj (subsetCoefficientSheaf (X := TopCat.of C) B'))) := by
    exact P.prop_of_iso (J.mapIso (nestedSubsetCoefficientIso C B Set.subset_union_right)).symm hPB
  have hFAB : P (J.obj (F.obj (subsetCoefficientSheaf (X := TopCat.of C) (A' ∩ B')))) := by
    exact P.prop_of_iso (J.mapIso (nestedSubsetCoefficientIso C (A ∩ B)
      (Set.inter_subset_left.trans Set.subset_union_left))).symm hPAB
  have hsum : P (J.obj (F.obj (subsetCoefficientSheaf (X := TopCat.of C) A' ⊞
      subsetCoefficientSheaf (X := TopCat.of C) B'))) := by
    have hb := P.ext_of_isTriangulatedClosed₂
      (binaryBiproductTriangle (J.obj (F.obj (subsetCoefficientSheaf (X := TopCat.of C) A')))
        (J.obj (F.obj (subsetCoefficientSheaf (X := TopCat.of C) B'))))
      (binaryBiproductTriangle_distinguished _ _) hFA hFB
    exact P.prop_of_iso ((F ⋙ J).mapBiprod
      (subsetCoefficientSheaf (X := TopCat.of C) A')
      (subsetCoefficientSheaf (X := TopCat.of C) B')).symm hb
  exact triangulated_property_of_shortExact P hS hsum hFAB

end
end Submission.Obl.hs304_semialgebraic_sphere_duality
