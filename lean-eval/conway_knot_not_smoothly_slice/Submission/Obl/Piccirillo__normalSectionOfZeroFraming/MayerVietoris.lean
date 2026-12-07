/-
Copyright (c) 2026 Boris Alexeev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris
import all LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris
public import LeanPool.HopfProblem.TorusHomology.PeriodTorusHigherHomology1
import all LeanPool.HopfProblem.TorusHomology.PeriodTorusHigherHomology1

/-! Naturality for the open-cover connecting map.
Adapted from LeanPool.HopfProblem, HomologyTheory/FirstHurewicz3.lean.
The module containing naturality is not prebuilt. -/

open Set Function Filter Topology
open scoped CategoryTheory ContinuousMap
open Mathoverflow1973 Mathoverflow1973.SingularMayerVietoris

public noncomputable section
namespace Submission.Obl.Piccirillo__normalSectionOfZeroFraming

private def
    coverRestriction {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (A : Set X) (B : Set Y) (hf : Set.MapsTo f A B) : C(A, B) :=
  ⟨fun x => ⟨f x, hf x.property⟩, (f.continuous.comp continuous_subtype_val).subtype_mk _⟩

def intersectionRestriction {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(X, Y)) (U V : Set X) (U' V' : Set Y) (hfU : Set.MapsTo f U U')
    (hfV : Set.MapsTo f V V') : C((U ∩ V : Set X), (U' ∩ V' : Set Y)) :=
  coverRestriction f (U ∩ V) (U' ∩ V') (fun _ hx => ⟨hfU hx.1, hfV hx.2⟩)

private theorem coverRestriction_ambient {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(X, Y)) (A : Set X) (B : Set Y) (hf : Set.MapsTo f A B) :
    FirstHurewicz.singularChainMap (coverRestriction f A B hf) ≫
        FirstHurewicz.singularChainMap (subtypeInclusion B) =
      FirstHurewicz.singularChainMap (subtypeInclusion A) ≫ FirstHurewicz.singularChainMap f := by
  let F :=
    ((AlgebraicTopology.singularChainComplexFunctor.{0} (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ ℤ))
  have h₁ :=
    F.map_comp (TopCat.ofHom (coverRestriction f A B hf)) (TopCat.ofHom (subtypeInclusion B))
  have h₂ := F.map_comp (TopCat.ofHom (subtypeInclusion A)) (TopCat.ofHom f)
  exact h₁.symm.trans h₂

private theorem
    coverRestriction_intersection_left {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(X, Y)) (U V : Set X) (U' V' : Set Y) (hfU : Set.MapsTo f U U')
    (hfV : Set.MapsTo f V V') :
    intersectionToLeft U V ≫ FirstHurewicz.singularChainMap (coverRestriction f U U' hfU) =
      FirstHurewicz.singularChainMap (intersectionRestriction f U V U' V' hfU hfV) ≫
        intersectionToLeft U' V' := by
  let F :=
    ((AlgebraicTopology.singularChainComplexFunctor.{0} (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ ℤ))
  have h₁ :=
    F.map_comp (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_left : U ∩ V ⊆ U)))
      (TopCat.ofHom (coverRestriction f U U' hfU))
  have h₂ :=
    F.map_comp (TopCat.ofHom (intersectionRestriction f U V U' V' hfU hfV))
      (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_left : U' ∩ V' ⊆ U')))
  exact h₁.symm.trans h₂

private theorem coverRestriction_intersection_right {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) (U V : Set X) (U' V' : Set Y)
    (hfU : Set.MapsTo f U U') (hfV : Set.MapsTo f V V') :
    intersectionToRight U V ≫ FirstHurewicz.singularChainMap (coverRestriction f V V' hfV) =
      FirstHurewicz.singularChainMap (intersectionRestriction f U V U' V' hfU hfV) ≫
        intersectionToRight U' V' := by
  let F :=
    ((AlgebraicTopology.singularChainComplexFunctor.{0} (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ ℤ))
  have h₁ :=
    F.map_comp (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_right : U ∩ V ⊆ V)))
      (TopCat.ofHom (coverRestriction f V V' hfV))
  have h₂ :=
    F.map_comp (TopCat.ofHom (intersectionRestriction f U V U' V' hfU hfV))
      (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_right : U' ∩ V' ⊆ V')))
  exact h₁.symm.trans h₂

private theorem
    inducedChain_mem_small_of_mapsTo {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(X, Y)) (U V : Set X) (U' V' : Set Y) (hfU : Set.MapsTo f U U')
    (hfV : Set.MapsTo f V V') (n : ℕ) (c : FirstHurewicz.Chains X n)
    (hc : c ∈ smallChainSubmodule U V n) :
    FirstHurewicz.inducedChain f n c ∈ smallChainSubmodule U' V' n := by
  have hle :
    smallChainSubmodule U V n ≤
      (smallChainSubmodule U' V' n).comap (FirstHurewicz.inducedChain f n) := by
    rw [smallChainSubmodule_eq_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨σ, hσ, rfl⟩
    change
      FirstHurewicz.inducedChain f n (FirstHurewicz.simplexChain X n σ) ∈
        smallChainSubmodule U' V' n
    rw [FirstHurewicz.inducedChain_simplex]
    apply simplexChain_mem_small
    rcases hσ with hσ | hσ
    · left
      rintro _ ⟨s, rfl⟩
      exact hfU (hσ ⟨s, rfl⟩)
    · right
      rintro _ ⟨s, rfl⟩
      exact hfV (hσ ⟨s, rfl⟩)
  exact hle hc

private def
    smallMapOfMapsTo {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (U V : Set X) (U' V' : Set Y) (hfU : Set.MapsTo f U U')
    (hfV : Set.MapsTo f V V') : smallComplex U V ⟶ smallComplex U' V' :=
  liftToSmall U' V' (smallInclusion U V ≫ FirstHurewicz.singularChainMap f)
    (fun n c => inducedChain_mem_small_of_mapsTo f U V U' V' hfU hfV n c.1 c.2)

private theorem smallMapOfMapsTo_inclusion {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(X, Y)) (U V : Set X) (U' V' : Set Y) (hfU : Set.MapsTo f U U')
    (hfV : Set.MapsTo f V V') :
    smallMapOfMapsTo f U V U' V' hfU hfV ≫ smallInclusion U' V' =
      smallInclusion U V ≫ FirstHurewicz.singularChainMap f :=
  liftToSmall_inclusion U' V' _ _

private theorem toSmallLeft_smallMapOfMapsTo {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(X, Y)) (U V : Set X) (U' V' : Set Y) (hfU : Set.MapsTo f U U')
    (hfV : Set.MapsTo f V V') :
    toSmallLeft U V ≫ smallMapOfMapsTo f U V U' V' hfU hfV =
      FirstHurewicz.singularChainMap (coverRestriction f U U' hfU) ≫ toSmallLeft U' V' := by
  apply (CategoryTheory.cancel_mono (smallInclusion U' V')).mp
  calc
    (toSmallLeft U V ≫ smallMapOfMapsTo f U V U' V' hfU hfV) ≫ smallInclusion U' V' =
        toSmallLeft U V ≫ (smallMapOfMapsTo f U V U' V' hfU hfV ≫ smallInclusion U' V') :=
      CategoryTheory.Category.assoc _ _ _
    _ = toSmallLeft U V ≫ (smallInclusion U V ≫ FirstHurewicz.singularChainMap f) :=
      (congrArg (toSmallLeft U V ≫ ·) (smallMapOfMapsTo_inclusion f U V U' V' hfU hfV))
    _ = (toSmallLeft U V ≫ smallInclusion U V) ≫ FirstHurewicz.singularChainMap f :=
      (CategoryTheory.Category.assoc _ _ _).symm
    _ = FirstHurewicz.singularChainMap (subtypeInclusion U) ≫ FirstHurewicz.singularChainMap f :=
      (congrArg (· ≫ FirstHurewicz.singularChainMap f) (toSmallLeft_inclusion U V))
    _ =
        FirstHurewicz.singularChainMap (coverRestriction f U U' hfU) ≫
          FirstHurewicz.singularChainMap (subtypeInclusion U') :=
      (coverRestriction_ambient f U U' hfU).symm
    _ =
        FirstHurewicz.singularChainMap (coverRestriction f U U' hfU) ≫
          (toSmallLeft U' V' ≫ smallInclusion U' V') :=
      (congrArg (FirstHurewicz.singularChainMap (coverRestriction f U U' hfU) ≫ ·)
        (toSmallLeft_inclusion U' V').symm)
    _ =
        (FirstHurewicz.singularChainMap (coverRestriction f U U' hfU) ≫ toSmallLeft U' V') ≫
          smallInclusion U' V' :=
      (CategoryTheory.Category.assoc _ _ _).symm

private theorem
    toSmallRight_smallMapOfMapsTo {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(X, Y)) (U V : Set X) (U' V' : Set Y) (hfU : Set.MapsTo f U U')
    (hfV : Set.MapsTo f V V') :
    toSmallRight U V ≫ smallMapOfMapsTo f U V U' V' hfU hfV =
      FirstHurewicz.singularChainMap (coverRestriction f V V' hfV) ≫ toSmallRight U' V' := by
  apply (CategoryTheory.cancel_mono (smallInclusion U' V')).mp
  calc
    (toSmallRight U V ≫ smallMapOfMapsTo f U V U' V' hfU hfV) ≫ smallInclusion U' V' =
        toSmallRight U V ≫ (smallMapOfMapsTo f U V U' V' hfU hfV ≫ smallInclusion U' V') :=
      CategoryTheory.Category.assoc _ _ _
    _ = toSmallRight U V ≫ (smallInclusion U V ≫ FirstHurewicz.singularChainMap f) :=
      (congrArg (toSmallRight U V ≫ ·) (smallMapOfMapsTo_inclusion f U V U' V' hfU hfV))
    _ = (toSmallRight U V ≫ smallInclusion U V) ≫ FirstHurewicz.singularChainMap f :=
      (CategoryTheory.Category.assoc _ _ _).symm
    _ = FirstHurewicz.singularChainMap (subtypeInclusion V) ≫ FirstHurewicz.singularChainMap f :=
      (congrArg (· ≫ FirstHurewicz.singularChainMap f) (toSmallRight_inclusion U V))
    _ =
        FirstHurewicz.singularChainMap (coverRestriction f V V' hfV) ≫
          FirstHurewicz.singularChainMap (subtypeInclusion V') :=
      (coverRestriction_ambient f V V' hfV).symm
    _ =
        FirstHurewicz.singularChainMap (coverRestriction f V V' hfV) ≫
          (toSmallRight U' V' ≫ smallInclusion U' V') :=
      (congrArg (FirstHurewicz.singularChainMap (coverRestriction f V V' hfV) ≫ ·)
        (toSmallRight_inclusion U' V').symm)
    _ =
        (FirstHurewicz.singularChainMap (coverRestriction f V V' hfV) ≫ toSmallRight U' V') ≫
          smallInclusion U' V' :=
      (CategoryTheory.Category.assoc _ _ _).symm

private def
    coverMiddleMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (U V : Set X) (U' V' : Set Y) (hfU : Set.MapsTo f U U')
    (hfV : Set.MapsTo f V V') : middleComplex U V ⟶ middleComplex U' V' :=
  CategoryTheory.Limits.biprod.map (FirstHurewicz.singularChainMap (coverRestriction f U U' hfU))
    (FirstHurewicz.singularChainMap (coverRestriction f V V' hfV))

private theorem
    intersectionRestriction_leftMap {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(X, Y)) (U V : Set X) (U' V' : Set Y) (hfU : Set.MapsTo f U U')
    (hfV : Set.MapsTo f V V') :
    FirstHurewicz.singularChainMap (intersectionRestriction f U V U' V' hfU hfV) ≫ leftMap U' V' =
      leftMap U V ≫ coverMiddleMap f U V U' V' hfU hfV := by
  change
    FirstHurewicz.singularChainMap (intersectionRestriction f U V U' V' hfU hfV) ≫
        CategoryTheory.Limits.biprod.lift (intersectionToLeft U' V')
          (-(intersectionToRight U' V')) =
      CategoryTheory.Limits.biprod.lift (intersectionToLeft U V) (-(intersectionToRight U V)) ≫
        CategoryTheory.Limits.biprod.map
          (FirstHurewicz.singularChainMap (coverRestriction f U U' hfU))
          (FirstHurewicz.singularChainMap (coverRestriction f V V' hfV))
  apply CategoryTheory.Limits.biprod.hom_ext
  · simp only [CategoryTheory.Category.assoc, CategoryTheory.Limits.biprod.lift_fst,
      CategoryTheory.Limits.biprod.map_fst, CategoryTheory.Limits.biprod.lift_fst_assoc]
    exact (coverRestriction_intersection_left f U V U' V' hfU hfV).symm
  · simp only [CategoryTheory.Category.assoc, CategoryTheory.Limits.biprod.lift_snd,
      CategoryTheory.Limits.biprod.map_snd, CategoryTheory.Limits.biprod.lift_snd_assoc,
      CategoryTheory.Preadditive.comp_neg, CategoryTheory.Preadditive.neg_comp]
    exact congrArg Neg.neg (coverRestriction_intersection_right f U V U' V' hfU hfV).symm

private theorem coverMiddleMap_rightMap {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(X, Y)) (U V : Set X) (U' V' : Set Y) (hfU : Set.MapsTo f U U')
    (hfV : Set.MapsTo f V V') :
    coverMiddleMap f U V U' V' hfU hfV ≫ rightMap U' V' =
      rightMap U V ≫ smallMapOfMapsTo f U V U' V' hfU hfV := by
  change
    CategoryTheory.Limits.biprod.map
          (FirstHurewicz.singularChainMap (coverRestriction f U U' hfU))
          (FirstHurewicz.singularChainMap (coverRestriction f V V' hfV)) ≫
        CategoryTheory.Limits.biprod.desc (toSmallLeft U' V') (toSmallRight U' V') =
      CategoryTheory.Limits.biprod.desc (toSmallLeft U V) (toSmallRight U V) ≫
        smallMapOfMapsTo f U V U' V' hfU hfV
  apply CategoryTheory.Limits.biprod.hom_ext'
  · simp only [CategoryTheory.Limits.biprod.inl_map_assoc,
      CategoryTheory.Limits.biprod.inl_desc_assoc, CategoryTheory.Limits.biprod.inl_desc]
    exact (toSmallLeft_smallMapOfMapsTo f U V U' V' hfU hfV).symm
  · simp only [CategoryTheory.Limits.biprod.inr_map_assoc,
      CategoryTheory.Limits.biprod.inr_desc_assoc, CategoryTheory.Limits.biprod.inr_desc]
    exact (toSmallRight_smallMapOfMapsTo f U V U' V' hfU hfV).symm

private def chainSequenceMapOfMapsTo {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(X, Y)) (U V : Set X) (U' V' : Set Y) (hfU : Set.MapsTo f U U')
    (hfV : Set.MapsTo f V V') : chainSequence U V ⟶ chainSequence U' V'
    where
  τ₁ := FirstHurewicz.singularChainMap (intersectionRestriction f U V U' V' hfU hfV)
  τ₂ := coverMiddleMap f U V U' V' hfU hfV
  τ₃ := smallMapOfMapsTo f U V U' V' hfU hfV
  comm₁₂ := intersectionRestriction_leftMap f U V U' V' hfU hfV
  comm₂₃ := coverMiddleMap_rightMap f U V U' V' hfU hfV

private theorem smallHomologyComparison_naturality_of_comm {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) (U V : Set X) (U' V' : Set Y)
    (g : smallComplex U V ⟶ smallComplex U' V')
    (hg : g ≫ smallInclusion U' V' = smallInclusion U V ≫ FirstHurewicz.singularChainMap f)
    (n : ℕ) (a : SmallHomology U V n) :
    smallHomologyComparison U' V' n (homologyLinearMap g n a) =
      singularHomologyMap f n (smallHomologyComparison U V n a) := by
  have h := congrArg (fun q => homologyLinearMap q n) hg
  rw [homologyLinearMap_comp, homologyLinearMap_comp] at h
  exact LinearMap.congr_fun h a

private theorem connectingHomomorphism_naturality_of_sequenceMap {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) (U V : Set X) (U' V' : Set Y)
    (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = Set.univ) (hU' : IsOpen U')
    (hV' : IsOpen V') (hcover' : U' ∪ V' = Set.univ) (φ : chainSequence U V ⟶ chainSequence U' V')
    (hφ : φ.τ₃ ≫ smallInclusion U' V' = smallInclusion U V ≫ FirstHurewicz.singularChainMap f)
    (n : ℕ) :
    (homologyLinearMap φ.τ₁ n).comp (connectingHomomorphism U V hU hV hcover n) =
      (connectingHomomorphism U' V' hU' hV' hcover' n).comp (singularHomologyMap f (n + 1)) := by
  apply LinearMap.ext
  intro a
  obtain ⟨b, hb⟩ := (smallHomologyEquiv U V hU hV hcover (n + 1)).surjective a
  have hb' : smallHomologyComparison U V (n + 1) b = a := hb
  change
    homologyLinearMap φ.τ₁ n (connectingHomomorphism U V hU hV hcover n a) =
      connectingHomomorphism U' V' hU' hV' hcover' n (singularHomologyMap f (n + 1) a)
  rw [← hb', connectingHomomorphism_comparison]
  have hδ :
    homologyLinearMap φ.τ₁ n (smallConnectingMap U V n b) =
      smallConnectingMap U' V' n (homologyLinearMap φ.τ₃ (n + 1) b) :=
    LinearMap.congr_fun
      (connectingMap_naturality (chainSequence_shortExact U V) φ (chainSequence_shortExact U' V')
        n)
      b
  have hc :=
    (connectingHomomorphism_comparison U' V' hU' hV' hcover' n
        (homologyLinearMap φ.τ₃ (n + 1) b)).symm
  have hn :=
    congrArg (connectingHomomorphism U' V' hU' hV' hcover' n)
      (smallHomologyComparison_naturality_of_comm f U V U' V' φ.τ₃ hφ (n + 1) b)
  exact hδ.trans (hc.trans hn)

private theorem
    connectingHomomorphism_naturality {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(X, Y)) (U V : Set X) (U' V' : Set Y) (hfU : Set.MapsTo f U U')
    (hfV : Set.MapsTo f V V') (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = Set.univ)
    (hU' : IsOpen U') (hV' : IsOpen V') (hcover' : U' ∪ V' = Set.univ) (n : ℕ) :
    (singularHomologyMap (intersectionRestriction f U V U' V' hfU hfV) n).comp
        (connectingHomomorphism U V hU hV hcover n) =
      (connectingHomomorphism U' V' hU' hV' hcover' n).comp (singularHomologyMap f (n + 1)) :=
  connectingHomomorphism_naturality_of_sequenceMap f U V U' V' hU hV hcover hU' hV' hcover'
    (chainSequenceMapOfMapsTo f U V U' V' hfU hfV)
    (smallMapOfMapsTo_inclusion f U V U' V' hfU hfV) n

private theorem connectingHomomorphism_naturality_apply {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) (U V : Set X) (U' V' : Set Y)
    (hfU : Set.MapsTo f U U') (hfV : Set.MapsTo f V V') (hU : IsOpen U) (hV : IsOpen V)
    (hcover : U ∪ V = Set.univ) (hU' : IsOpen U') (hV' : IsOpen V') (hcover' : U' ∪ V' = Set.univ)
    (n : ℕ) (a : SingularHomology X (n + 1)) :
    singularHomologyMap (intersectionRestriction f U V U' V' hfU hfV) n
        (connectingHomomorphism U V hU hV hcover n a) =
      connectingHomomorphism U' V' hU' hV' hcover' n (singularHomologyMap f (n + 1) a) :=
  LinearMap.congr_fun
    (connectingHomomorphism_naturality f U V U' V' hfU hfV hU hV hcover hU' hV' hcover' n) a

open Mathoverflow1973.PeriodTorusHigherHomology

theorem homologyMap_zero_of_null {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f : C(X, Y)} (h : f.Nullhomotopic) {n : ℕ} (hn : n ≠ 0) :
    singularHomologyMap f n = 0 := by
  obtain ⟨y, hy⟩ := h
  rw [homotopic_homologyMap hy]
  change singularHomologyMap ((ContinuousMap.const Unit y).comp (ContinuousMap.const X ())) n = 0
  rw [singularHomologyMap_comp]
  let _ := point_homology_subsingleton n hn
  apply LinearMap.ext
  intro a
  exact (congrArg (singularHomologyMap (ContinuousMap.const Unit y) n)
    (Subsingleton.elim (singularHomologyMap (ContinuousMap.const X ()) n a) 0)).trans (map_zero _)

abbrev Punct (E : Type) [Zero E] := {x : E // x ≠ 0}

section
set_option linter.unusedSectionVars false
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

@[expose] def punctMap (f : C(E, E)) (hf : ∀ x ≠ 0, f x ≠ 0) : C(Punct E, Punct E) :=
  ⟨fun x => ⟨f x.val, hf _ x.2⟩, (f.continuous.comp continuous_subtype_val).subtype_mk _⟩

@[expose] def suspend (f : C(E, E)) : C(ℝ × E, ℝ × E) :=
  ⟨fun x => (x.1, f x.2), continuous_fst.prodMk (f.continuous.comp continuous_snd)⟩

theorem suspend_ne (f : C(E, E)) (hf : ∀ x ≠ 0, f x ≠ 0) :
    ∀ z ≠ 0, suspend f z ≠ 0 := by
  intro ⟨r, x⟩ hz he
  have h := Prod.mk.inj he
  exact hz (Prod.ext h.1 (by by_contra hn; exact hf _ hn h.2))

private def side (E : Type) [NormedAddCommGroup E] (a : ℝ) : Set (Punct (ℝ × E)) :=
  {z | 0 < a * z.val.1 ∨ z.val.2 ≠ 0}

private theorem side_open (a : ℝ) : IsOpen (side E a) :=
  (isOpen_lt continuous_const (continuous_const.mul (continuous_fst.comp continuous_subtype_val))).union
    (isOpen_ne_fun (continuous_snd.comp continuous_subtype_val) continuous_const)

private theorem sides_cover : side E 1 ∪ side E (-1) = univ := by
  apply eq_univ_of_forall
  rintro ⟨⟨r,x⟩, hz⟩
  change (0 < 1*r ∨ x ≠ 0) ∨ (0 < -1*r ∨ x ≠ 0)
  by_cases hx : x = 0
  · have hr : r ≠ 0 := fun h => hz (Prod.ext h hx)
    rcases lt_or_gt_of_ne hr with h | h
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inl (Or.inl (by linarith))
  · exact Or.inl (Or.inr hx)

private def equator : C(Punct E, ↥(side E 1 ∩ side E (-1))) :=
  ⟨fun x => ⟨⟨(0,x.val), fun h => x.2 (congrArg Prod.snd h)⟩, Or.inr x.2, Or.inr x.2⟩,
    ((continuous_const.prodMk continuous_subtype_val).subtype_mk _).subtype_mk _⟩

private theorem overlap_ne (z : ↥(side E 1 ∩ side E (-1))) : z.val.val.2 ≠ 0 := by
    have hu : 0 < 1 * z.val.val.1 ∨ z.val.val.2 ≠ 0 := z.2.1
    have hv : 0 < -1 * z.val.val.1 ∨ z.val.val.2 ≠ 0 := z.2.2
    rcases hu with h | h
    · rcases hv with h' | h'
      · linarith
      · exact h'
    · exact h

private def projectEquator : C(↥(side E 1 ∩ side E (-1)), Punct E) :=
  ⟨fun z => ⟨z.val.val.2, overlap_ne z⟩, ((continuous_snd.comp continuous_subtype_val).comp continuous_subtype_val).subtype_mk _⟩

private def equatorInSide (a : ℝ) : C(Punct E, side E a) :=
  ⟨fun x => ⟨⟨(0,x.val), fun h => x.2 (congrArg Prod.snd h)⟩, Or.inr x.2⟩,
    ((continuous_const.prodMk continuous_subtype_val).subtype_mk _).subtype_mk _⟩

private theorem equatorInSide_null {a : ℝ} (ha : a ≠ 0) :
    (equatorInSide (E := E) a).Nullhomotopic := by
  let pt : side E a := ⟨⟨(a,0), fun h => ha (congrArg Prod.fst h)⟩, Or.inl (mul_self_pos.mpr ha)⟩
  let val (z : unitInterval × Punct E) : ℝ × E := (z.1.val * a, (1-z.1.val) • z.2.val)
  have mem (z : unitInterval × Punct E) : 0 < a * (val z).1 ∨ (val z).2 ≠ 0 := by
    rcases eq_or_lt_of_le z.1.property.1 with ht | ht
    · exact Or.inr (by simpa [val, ← ht] using z.2.property)
    · exact Or.inl (by simpa [val, mul_left_comm] using mul_pos ht (mul_self_pos.mpr ha))
  have avoid (z) : val z ≠ 0 := by
    intro h
    rcases mem z with h' | h' <;> simp [h] at h'
  exact ⟨pt, ⟨{
    toFun := fun z => ⟨⟨val z, avoid z⟩, mem z⟩
    continuous_toFun := ((show Continuous val by dsimp [val]; fun_prop).subtype_mk _).subtype_mk _
    map_zero_left := fun x => Subtype.ext (Subtype.ext (by simp [val, equatorInSide]))
    map_one_left := fun x => Subtype.ext (Subtype.ext (by simp [val, pt])) }⟩⟩

/-- The connecting map for the two sides of a punctured product detects the induced
map on its equator. -/
theorem homology_zero_of_suspension (f : C(E, E)) (hf : ∀ x ≠ 0, f x ≠ 0) (n : ℕ)
    (hn : n ≠ 0) (hh : singularHomologyMap (punctMap (suspend f) (suspend_ne f hf)) (n+1) = 0) :
    singularHomologyMap (punctMap f hf) n = 0 := by
  let U := side E 1
  let V := side E (-1)
  let F := punctMap (suspend f) (suspend_ne f hf)
  have maps (a : ℝ) : MapsTo F (side E a) (side E a) := fun z hz => hz.imp id (hf _)
  let i := equator (E := E)
  let r := projectEquator (E := E)
  let j := intersectionRestriction F U V U V (maps 1) (maps (-1))
  have fac : punctMap f hf = r.comp (j.comp i) := rfl
  rw [fac, singularHomologyMap_comp, singularHomologyMap_comp]
  apply LinearMap.ext
  intro x
  let y := singularHomologyMap i n x
  have hy : y ∈ LinearMap.range (connectingHomomorphism U V (side_open _) (side_open _) sides_cover n) := by
    rw [exact_at_intersection, LinearMap.mem_ker, leftHomologyMap_apply]
    apply Prod.ext
    · change singularHomologyMap _ n (singularHomologyMap i n x) = 0
      rw [← LinearMap.comp_apply, ← singularHomologyMap_comp]
      exact LinearMap.congr_fun (homologyMap_zero_of_null (equatorInSide_null (E := E) one_ne_zero) hn) x
    · change -(singularHomologyMap _ n (singularHomologyMap i n x)) = 0
      rw [neg_eq_zero, ← LinearMap.comp_apply, ← singularHomologyMap_comp]
      exact LinearMap.congr_fun (homologyMap_zero_of_null (equatorInSide_null (E := E) (neg_ne_zero.mpr one_ne_zero)) hn) x
  obtain ⟨z,hz⟩ := hy
  have hj := connectingHomomorphism_naturality_apply F U V U V (maps 1) (maps (-1))
    (side_open _) (side_open _) sides_cover (side_open _) (side_open _) sides_cover n z
  rw [hz, show singularHomologyMap F (n+1) = 0 from hh, LinearMap.zero_apply, map_zero] at hj
  change singularHomologyMap r n (singularHomologyMap j n y) = 0
  rw [show singularHomologyMap j n y = 0 from hj, map_zero]

end
end Submission.Obl.Piccirillo__normalSectionOfZeroFraming
