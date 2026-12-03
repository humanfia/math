module

public import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomotopyInvariance

@[expose] public section

/-!
# Homology comparison from boundary lifting

A map of simplicial sets that lifts against every simplex boundary has a
simplicial section and a homotopy inverse. Its homology maps are isomorphisms
for arbitrary coefficients.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite
open scoped Simplicial

namespace Submission.Obl.hs304_odd_em_integral_doldkan_homology_model

universe u v w

noncomputable section

/-- The disjoint union of two copies of a simplicial set, written pointwise. -/
def double (X : SSet.{u}) : SSet.{u} where
  obj d := X.obj d ⊕ X.obj d
  map f := ↾Sum.map (X.map f) (X.map f)
  map_id d := by ext x; cases x <;> simp
  map_comp f g := by ext x; cases x <;> simp

def doubleInl (X : SSet.{u}) : X ⟶ double X where
  app _ := ↾Sum.inl

def doubleInr (X : SSet.{u}) : X ⟶ double X where
  app _ := ↾Sum.inr

def doubleDesc {X Y : SSet.{u}} (f g : X ⟶ Y) : double X ⟶ Y where
  app d := ↾Sum.elim (f.app d) (g.app d)
  naturality a b h := by
    ext x
    cases x with
    | inl x => exact ConcreteCategory.congr_hom (f.naturality h) x
    | inr x => exact ConcreteCategory.congr_hom (g.naturality h) x

@[reassoc (attr := simp)]
theorem doubleInl_desc {X Y : SSet.{u}} (f g : X ⟶ Y) :
    doubleInl X ≫ doubleDesc f g = f := rfl

@[reassoc (attr := simp)]
theorem doubleInr_desc {X Y : SSet.{u}} (f g : X ⟶ Y) :
    doubleInr X ≫ doubleDesc f g = g := rfl

theorem double_hom_ext {X Y : SSet.{u}} {f g : double X ⟶ Y}
    (h₀ : doubleInl X ≫ f = doubleInl X ≫ g)
    (h₁ : doubleInr X ≫ f = doubleInr X ≫ g) : f = g := by
  ext d x
  cases x with
  | inl x => exact ConcreteCategory.congr_hom (congr_app h₀ d) x
  | inr x => exact ConcreteCategory.congr_hom (congr_app h₁ d) x

/-- Both ends of the standard simplicial cylinder. -/
def cylinderEnds (X : SSet.{u}) : double X ⟶ X ⊗ Δ[1] :=
  doubleDesc SSet.ι₀ SSet.ι₁

local instance cylinderEnds_mono (X : SSet.{u}) : Mono (cylinderEnds X) := by
  rw [NatTrans.mono_iff_mono_app]
  intro d
  apply (CategoryTheory.mono_iff_injective _).2
  intro a b hab
  cases d using Opposite.rec with | _ d =>
    obtain ⟨n⟩ := d
    cases a with
    | inl a =>
      cases b with
      | inl b => exact congrArg Sum.inl (congrArg Prod.fst hab)
      | inr b =>
        have h := congrArg (fun z => z.2 (0 : Fin (n + 1))) hab
        exact (Fin.zero_ne_one h).elim
    | inr a =>
      cases b with
      | inl b =>
        have h := congrArg (fun z => z.2 (0 : Fin (n + 1))) hab
        exact (Fin.zero_ne_one h.symm).elim
      | inr b => exact congrArg Sum.inr (congrArg Prod.fst hab)

variable {X Y : SSet.{u}} (p : X ⟶ Y)

/-- The boundary lifting condition used for a comparison map. -/
def LiftsBoundaries : Prop :=
  ∀ n : ℕ, HasLiftingProperty (SSet.boundary.{u} n).ι p

theorem lifts_mono (hp : LiftsBoundaries p) {A B : SSet.{u}} (i : A ⟶ B)
    [Mono i] : HasLiftingProperty i p := by
  have h : SSet.modelCategoryQuillen.I.rlp p := by
    rintro _ _ _ ⟨n⟩
    exact hp n
  rw [← SSet.rlp_monomorphisms] at h
  exact h i (MorphismProperty.monomorphisms.infer_property i)

/-- Boundary lifting supplies a simplicial section. -/
def boundarySection (hp : LiftsBoundaries p) : Y ⟶ X := by
  letI := lifts_mono p hp (⊥ : Y.Subcomplex).ι
  exact (show CommSq (SSet.Subcomplex.isInitialBot.to X)
    (⊥ : Y.Subcomplex).ι p (𝟙 Y) from
    ⟨SSet.Subcomplex.isInitialBot.hom_ext _ _⟩).lift

@[reassoc (attr := simp)]
theorem boundarySection_comp (hp : LiftsBoundaries p) : boundarySection p hp ≫ p = 𝟙 Y := by
  letI := lifts_mono p hp (⊥ : Y.Subcomplex).ι
  exact (show CommSq (SSet.Subcomplex.isInitialBot.to X)
    (⊥ : Y.Subcomplex).ι p (𝟙 Y) from
    ⟨SSet.Subcomplex.isInitialBot.hom_ext _ _⟩).fac_right

/-- The section of a map with boundary lifting is a simplicial homotopy inverse. -/
def boundarySectionHomotopy (hp : LiftsBoundaries p) :
    SSet.Homotopy (p ≫ boundarySection p hp) (𝟙 X) := by
  letI := lifts_mono p hp (cylinderEnds X)
  let sq : CommSq (doubleDesc (p ≫ boundarySection p hp) (𝟙 X))
      (cylinderEnds X) p (fst X Δ[1] ≫ p) := by
    constructor
    apply double_hom_ext <;> simp [cylinderEnds, Category.assoc]
  refine { h := sq.lift, h₀ := ?_, h₁ := ?_, rel := ?_ }
  · change SSet.ι₀ ≫ sq.lift = p ≫ boundarySection p hp
    have h := doubleInl X ≫= sq.fac_left
    simpa only [cylinderEnds, doubleInl_desc_assoc, doubleInl_desc] using h
  · change SSet.ι₁ ≫ sq.lift = 𝟙 X
    have h := doubleInr X ≫= sq.fac_left
    simpa only [cylinderEnds, doubleInr_desc_assoc, doubleInr_desc] using h
  · ext d x
    exact (show False from x.1.property).elim

variable {C : Type v} [Category.{w} C] [Preadditive C] [HasCoproducts.{u} C]
  [CategoryWithHomology C]

/-- Boundary lifting gives an isomorphism on simplicial homology. -/
def homologyIsoOfLiftsBoundaries (hp : LiftsBoundaries p) (R : C) (q : ℕ) :
    X.homology R q ≅ Y.homology R q where
  hom := SSet.homologyMap p R q
  inv := SSet.homologyMap (boundarySection p hp) R q
  hom_inv_id := by
    rw [← SSet.homologyMap_comp,
      (boundarySectionHomotopy p hp).congr_homologyMap R q, SSet.homologyMap_id]
  inv_hom_id := by
    rw [← SSet.homologyMap_comp, boundarySection_comp, SSet.homologyMap_id]

end

end Submission.Obl.hs304_odd_em_integral_doldkan_homology_model
