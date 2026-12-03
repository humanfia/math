-- Adapted from this LOT tree, o192, session x0685, commit 21d23419,
-- Submission/Obl/hs304_semialgebraic_sheet_signature/ClopenAmbient.lean; renamed into the ancestor obligation namespace.
import Submission.Obl.hs304_open_core_image_duality.Ambient

/-!
# Derived sheaves over a two-piece open partition

For a space covered by the images of two open embeddings with disjoint images,
the actual derived inverse images along the two embeddings are jointly fully
faithful on the bounded-below derived category of sheaves. The proof shows that
the sum of the two adjunction units is invertible, by derived stalks.
-/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_sphere_unit_degree

open CategoryTheory CategoryTheory.Limits Topology
open Submission.Obl.hs304_open_core_image_duality
open Submission.Obl.hs304_open_core_image_duality.AmbientSupport
open Submission.Obl.hs304_open_core_image_duality.AmbientSupport.Embeddings
open Submission.Obl.hs304_open_core_image_duality.AmbientSupport.ClosedSupport
open Submission.Lib.HS304SheafCharacters
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

/-- A morphism into a biproduct is invertible when its first component is
invertible and the second summand is zero. -/
theorem isIso_biprod_lift_of_isZero {C : Type*} [Category* C] [Preadditive C]
    [HasBinaryBiproducts C] {X A B : C} (a : X ⟶ A) (b : X ⟶ B) [IsIso a] (hB : IsZero B) :
    IsIso (biprod.lift a b) := by
  refine ⟨⟨biprod.fst ≫ inv a, by simp, ?_⟩⟩
  apply biprod.hom_ext
  · simp
  · exact hB.eq_of_tgt _ _

/-- The second-summand counterpart of `isIso_biprod_lift_of_isZero`. -/
theorem isIso_biprod_lift_of_isZero' {C : Type*} [Category* C] [Preadditive C]
    [HasBinaryBiproducts C] {X A B : C} (a : X ⟶ A) (b : X ⟶ B) [IsIso b] (hA : IsZero A) :
    IsIso (biprod.lift a b) := by
  refine ⟨⟨biprod.snd ≫ inv b, by simp, ?_⟩⟩
  apply biprod.hom_ext
  · exact hA.eq_of_tgt _ _
  · simp

variable {K : Type} [Field K] {X U₁ U₂ : TopCat.{0}}
  [HasDerivedCategory.{1} (TopCat.Sheaf (ModuleCat.{0} K) X)]
  [HasDerivedCategory.{1} (TopCat.Sheaf (ModuleCat.{0} K) U₁)]
  [HasDerivedCategory.{1} (TopCat.Sheaf (ModuleCat.{0} K) U₂)]
  [HasDerivedCategory (ModuleCat.{0} K)]

local notation "pull" => Submission.Lib.HS304DerivedSheaves.derivedPullback (R := K)
local notation "push" => Submission.Lib.HS304DerivedSheaves.derivedPushforward (R := K)
local notation "adj" => Submission.Lib.HS304DerivedSheaves.derivedPullbackPushforwardAdjunction
  (R := K)

/-- Along an inducing map, the inverse image of the adjunction unit is invertible. -/
theorem pull_unit_isIso (j : U₁ ⟶ X) (hj : IsInducing j)
    (N : DerivedCategory.Plus (TopCat.Sheaf (ModuleCat.{0} K) X)) :
    IsIso ((pull j).map ((adj j).unit.app N)) := by
  have := derivedInducingCounit_isIso K j hj
  have h := (adj j).left_triangle_components N
  have : IsIso ((adj j).counit.app ((pull j).obj N)) := inferInstance
  have : (pull j).map ((adj j).unit.app N) = inv ((adj j).counit.app ((pull j).obj N)) := by
    rw [← cancel_mono ((adj j).counit.app ((pull j).obj N)), IsIso.inv_hom_id]
    exact h
  rw [this]
  infer_instance

/-- On the image of an inducing map, the derived stalks of the adjunction unit are
invertible. -/
theorem stalk_unit_isIso (j : U₁ ⟶ X) (hj : IsInducing j)
    (N : DerivedCategory.Plus (TopCat.Sheaf (ModuleCat.{0} K) X)) (y : U₁) :
    IsIso ((sheafStalk (K := K) (j y)).rightDerivedFunctorPlus.map ((adj j).unit.app N)) := by
  have := pull_unit_isIso j hj N
  let Ly := (sheafStalk (K := K) y).rightDerivedFunctorPlus
  let α := derivedPullbackStalkNatIso (K := K) j y
  have e : (sheafStalk (K := K) (j y)).rightDerivedFunctorPlus.map ((adj j).unit.app N) ≫
      α.hom.app _ = α.hom.app _ ≫ Ly.map ((pull j).map ((adj j).unit.app N)) :=
    α.hom.naturality ((adj j).unit.app N)
  have hiso : IsIso ((sheafStalk (K := K) (j y)).rightDerivedFunctorPlus.map
      ((adj j).unit.app N) ≫ α.hom.app _) := by
    rw [e]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (α.hom.app _)

variable (j₁ : U₁ ⟶ X) (j₂ : U₂ ⟶ X)

/-- The sum of the two adjunction units. -/
def unitSum (N : DerivedCategory.Plus (TopCat.Sheaf (ModuleCat.{0} K) X)) :
    N ⟶ (push j₁).obj ((pull j₁).obj N) ⊞ (push j₂).obj ((pull j₂).obj N) :=
  biprod.lift ((adj j₁).unit.app N) ((adj j₂).unit.app N)

variable {j₁ j₂}

/-- For two open embeddings with disjoint images covering the space, the sum of the
adjunction units is invertible. -/
theorem unitSum_isIso (h₁ : IsOpenEmbedding j₁) (h₂ : IsOpenEmbedding j₂)
    (hdisj : Disjoint (Set.range j₁) (Set.range j₂))
    (hcover : Set.range j₁ ∪ Set.range j₂ = Set.univ)
    (N : DerivedCategory.Plus (TopCat.Sheaf (ModuleCat.{0} K) X)) :
    IsIso (unitSum j₁ j₂ N) := by
  have hcl₁ : IsClosed (Set.range j₁) := by
    have : Set.range j₁ = (Set.range j₂)ᶜ := by
      ext x
      constructor
      · intro hx hx'
        exact Set.disjoint_left.mp hdisj hx hx'
      · intro hx
        have : x ∈ Set.range j₁ ∪ Set.range j₂ := hcover ▸ Set.mem_univ x
        exact this.resolve_right hx
    rw [this]
    exact h₂.isOpen_range.isClosed_compl
  have hcl₂ : IsClosed (Set.range j₂) := by
    have : Set.range j₂ = (Set.range j₁)ᶜ := by
      ext x
      constructor
      · intro hx hx'
        exact Set.disjoint_left.mp hdisj hx' hx
      · intro hx
        have : x ∈ Set.range j₁ ∪ Set.range j₂ := hcover ▸ Set.mem_univ x
        exact this.resolve_left hx
    rw [this]
    exact h₁.isOpen_range.isClosed_compl
  rw [derivedSheaf_isIso_iff_derivedStalks]
  intro x
  let L := (sheafStalk (K := K) x).rightDerivedFunctorPlus
  have : L.Additive := inferInstance
  have : PreservesBinaryBiproducts L := preservesBinaryBiproducts_of_preservesBiproducts L
  let P₁ := (push j₁).obj ((pull j₁).obj N)
  let P₂ := (push j₂).obj ((pull j₂).obj N)
  have hL : L.map (unitSum j₁ j₂ N) ≫ (L.mapBiprod P₁ P₂).hom =
      biprod.lift (L.map ((adj j₁).unit.app N)) (L.map ((adj j₂).unit.app N)) := by
    apply biprod.hom_ext <;> simp [unitSum, P₁, P₂, ← Functor.map_comp]
  suffices IsIso (L.map (unitSum j₁ j₂ N) ≫ (L.mapBiprod P₁ P₂).hom) from
    IsIso.of_isIso_comp_right _ (L.mapBiprod P₁ P₂).hom
  rw [hL]
  have hx : x ∈ Set.range j₁ ∪ Set.range j₂ := hcover ▸ Set.mem_univ x
  rcases hx with ⟨y, rfl⟩ | ⟨y, rfl⟩
  · have := stalk_unit_isIso j₁ h₁.isInducing N y
    have hz : IsZero (L.obj ((push j₂).obj ((pull j₂).obj N))) :=
      derivedPushforward_stalk_isZero_of_not_mem_range j₂ hcl₂ _ _
        (fun hy => Set.disjoint_left.mp hdisj ⟨y, rfl⟩ hy)
    exact isIso_biprod_lift_of_isZero _ _ hz
  · have := stalk_unit_isIso j₂ h₂.isInducing N y
    have hz : IsZero (L.obj ((push j₁).obj ((pull j₁).obj N))) :=
      derivedPushforward_stalk_isZero_of_not_mem_range j₁ hcl₁ _ _
        (fun hy => Set.disjoint_left.mp hdisj hy ⟨y, rfl⟩)
    exact isIso_biprod_lift_of_isZero' _ _ hz

/-- Naturality of the first adjunction unit, in the form used below. -/
theorem unit₁_naturality {A B : DerivedCategory.Plus (TopCat.Sheaf (ModuleCat.{0} K) X)}
    (φ : A ⟶ B) : φ ≫ (adj j₁).unit.app B = (adj j₁).unit.app A ≫ (push j₁).map ((pull j₁).map φ) :=
  (adj j₁).unit.naturality φ

/-- Naturality of the second adjunction unit, in the form used below. -/
theorem unit₂_naturality {A B : DerivedCategory.Plus (TopCat.Sheaf (ModuleCat.{0} K) X)}
    (φ : A ⟶ B) : φ ≫ (adj j₂).unit.app B = (adj j₂).unit.app A ≫ (push j₂).map ((pull j₂).map φ) :=
  (adj j₂).unit.naturality φ

variable (h₁ : IsOpenEmbedding j₁) (h₂ : IsOpenEmbedding j₂)
  (hdisj : Disjoint (Set.range j₁) (Set.range j₂))
  (hcover : Set.range j₁ ∪ Set.range j₂ = Set.univ)
include h₁ h₂ hdisj hcover

/-- The two inverse images are jointly faithful. -/
theorem pull_jointly_faithful {M N : DerivedCategory.Plus (TopCat.Sheaf (ModuleCat.{0} K) X)}
    (f g : M ⟶ N) (e₁ : (pull j₁).map f = (pull j₁).map g)
    (e₂ : (pull j₂).map f = (pull j₂).map g) : f = g := by
  have := unitSum_isIso h₁ h₂ hdisj hcover N
  rw [← cancel_mono (unitSum j₁ j₂ N)]
  apply biprod.hom_ext
  · simp only [unitSum, Category.assoc, biprod.lift_fst]
    rw [unit₁_naturality f, unit₁_naturality g, e₁]
  · simp only [unitSum, Category.assoc, biprod.lift_snd]
    rw [unit₂_naturality f, unit₂_naturality g, e₂]

/-- The two inverse images are jointly full. -/
theorem pull_jointly_full {M N : DerivedCategory.Plus (TopCat.Sheaf (ModuleCat.{0} K) X)}
    (a₁ : (pull j₁).obj M ⟶ (pull j₁).obj N) (a₂ : (pull j₂).obj M ⟶ (pull j₂).obj N) :
    ∃ f : M ⟶ N, (pull j₁).map f = a₁ ∧ (pull j₂).map f = a₂ := by
  have := unitSum_isIso h₁ h₂ hdisj hcover N
  let f := biprod.lift ((adj j₁).homEquiv _ _ a₁) ((adj j₂).homEquiv _ _ a₂) ≫
    inv (unitSum j₁ j₂ N)
  have hf : f ≫ unitSum j₁ j₂ N =
      biprod.lift ((adj j₁).homEquiv _ _ a₁) ((adj j₂).homEquiv _ _ a₂) := by
    simp [f]
  have hf₁ : f ≫ (adj j₁).unit.app N = (adj j₁).homEquiv _ _ a₁ := by
    have := congrArg (· ≫ biprod.fst) hf
    simpa [unitSum] using this
  have hf₂ : f ≫ (adj j₂).unit.app N = (adj j₂).homEquiv _ _ a₂ := by
    have := congrArg (· ≫ biprod.snd) hf
    simpa [unitSum] using this
  refine ⟨f, ?_, ?_⟩
  · apply ((adj j₁).homEquiv _ _).injective
    rw [← hf₁, Adjunction.homEquiv_unit, unit₁_naturality f]
  · apply ((adj j₂).homEquiv _ _).injective
    rw [← hf₂, Adjunction.homEquiv_unit, unit₂_naturality f]

end

end Submission.Obl.hs304_sphere_unit_degree
