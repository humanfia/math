import Submission.Obl.hs304_compact_source_germ_calculus.Extension
import Submission.Obl.hs304_open_core_image_duality.AmbientSupport.DerivedClosedSupport

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_compact_cylinder_neutral

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open Submission.Lib.HS304SheafWitt
open Submission.Obl.hs304_compact_source_germ_calculus
open scoped Submission.Obl.hs304_compact_source_germ_calculus
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

local instance openClosedDerivedChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance openClosedModuleDerivedChoice : HasDerivedCategory (ModuleCat.{0} ℝ) :=
  HasDerivedCategory.standard (ModuleCat.{0} ℝ)

namespace OpenClosedTriangle

abbrev closedPullback {X K : TopCat.{0}} (i : K ⟶ X) : Ambient X ⥤ Ambient K :=
  Submission.Lib.HS304DerivedSheaves.derivedPullback (R := ℝ) i

abbrev closedPush {X K : TopCat.{0}} (i : K ⟶ X) : Ambient K ⥤ Ambient X :=
  Submission.Lib.HS304DerivedSheaves.derivedPushforward (R := ℝ) i

abbrev closedAdjunction {X K : TopCat.{0}} (i : K ⟶ X) :
    closedPullback i ⊣ closedPush i :=
  Submission.Lib.HS304DerivedSheaves.derivedPullbackPushforwardAdjunction (R := ℝ) i

/-- The actual localization triangle for complementary open and closed
embeddings. Both its first map and its second map are the specified adjunction
counit and unit, respectively. -/
theorem exists_distinguished {X U K : TopCat.{0}} (j : U ⟶ X)
    (hj : Topology.IsOpenEmbedding j) (i : K ⟶ X) (hi : Topology.IsClosedEmbedding i)
    (hcomplement : Set.range i = (Set.range j)ᶜ) (A : Ambient X) :
    ∃ δ : (closedPush i).obj ((closedPullback i).obj A) ⟶
        ((derivedExtension j hj).obj ((derivedRestriction j hj).obj A))⟦(1 : ℤ)⟧,
      Triangle.mk ((derivedExtensionAdjunction j hj).counit.app A)
        ((closedAdjunction i).unit.app A) δ ∈ distTriang (Ambient X) := by
  let J := (derivedExtension j hj).obj ((derivedRestriction j hj).obj A)
  let ε : J ⟶ A := (derivedExtensionAdjunction j hj).counit.app A
  obtain ⟨C, f, w, hT⟩ := distinguished_cocone_triangle ε
  let T := Triangle.mk ε f w
  have hGC : IsZero ((derivedRestriction j hj).obj C) := by
    have := derivedRestriction_map_counit_isIso j hj A
    exact Triangle.isZero₃_of_isIso₁ _ ((derivedRestriction j hj).map_distinguished T hT) this
  have hunit : IsIso ((closedAdjunction i).unit.app C) := by
    apply Submission.Obl.hs304_open_core_image_duality.AmbientSupport.ClosedSupport.derived_unit_isIso_of_cohomology_supported i hi C
    intro x hx r
    have hxj : x ∈ Set.range j := by
      by_contra hn
      apply hx
      rw [hcomplement]
      exact hn
    obtain ⟨u, rfl⟩ := hxj
    exact (isZero_derivedRestriction_iff j hj C).mp hGC u r
  have hQJ : IsZero ((closedPullback i).obj J) := by
    apply (Submission.Obl.hs304_open_core_image_duality.AmbientSupport.ClosedSupport.derivedPullback_isZero_iff_stalks i J).mpr
    intro k
    apply (Submission.Obl.hs304_open_core_image_duality.AmbientSupport.exactDerived_isZero_iff_image_homology
      (Submission.Lib.HS304SheafCharacters.sheafStalk (K := ℝ) (i k)) J).mpr
    intro r
    have hk : i k ∉ Set.range j := by
      have hmem : i k ∈ Set.range i := Set.mem_range_self k
      rw [hcomplement] at hmem
      exact hmem
    exact stalkZero_derivedExtension j hj ((derivedRestriction j hj).obj A) (i k) hk r
  have hf : IsIso ((closedPullback i).map f) :=
    (Triangle.isZero₁_iff_isIso₂ _ ((closedPullback i).map_distinguished T hT)).mp hQJ
  let c : C ≅ (closedPush i).obj ((closedPullback i).obj A) :=
    asIso ((closedAdjunction i).unit.app C) ≪≫
      (closedPush i).mapIso (asIso ((closedPullback i).map f)).symm
  have hfc : f ≫ c.hom = (closedAdjunction i).unit.app A := by
    change f ≫ ((closedAdjunction i).unit.app C ≫
      (closedPush i).map (inv ((closedPullback i).map f))) = _
    have hn : f ≫ (closedAdjunction i).unit.app C = (closedAdjunction i).unit.app A ≫
        (closedPush i).map ((closedPullback i).map f) := by
      simpa only [Functor.id_map, Functor.comp_map] using (closedAdjunction i).unit.naturality f
    rw [← Category.assoc, hn, Category.assoc,
      ← Functor.map_comp, IsIso.hom_inv_id, CategoryTheory.Functor.map_id]
    exact Category.comp_id _
  let T' := Triangle.mk ε ((closedAdjunction i).unit.app A) (c.inv ≫ w)
  refine ⟨c.inv ≫ w, isomorphic_distinguished T hT T' ?_⟩
  refine (Triangle.isoMk T T' (Iso.refl J) (Iso.refl A) c ?_ ?_ ?_).symm
  · change ε ≫ (𝟙 A) = (𝟙 J) ≫ ε
    simp
  · change f ≫ c.hom = (𝟙 A) ≫ (closedAdjunction i).unit.app A
    simpa only [Category.id_comp] using hfc
  · change w ≫ (shiftFunctor (Ambient X) (1 : ℤ)).map (𝟙 J) = c.hom ≫ c.inv ≫ w
    simp

/-- The actual total derived stalk, with the module derived category fixed. -/
abbrev stalk {X : TopCat.{0}} (x : X) :
    Ambient X ⥤ DerivedCategory.Plus (ModuleCat.{0} ℝ) :=
  (Submission.Lib.HS304SheafCharacters.sheafStalk (K := ℝ) x).rightDerivedFunctorPlus

theorem stalk_map_fst_isIso {X : TopCat.{0}} (x : X) (A B : Ambient X)
    (hB : IsZero ((stalk x).obj B)) :
    IsIso ((stalk x).map (biprod.fst : A ⊞ B ⟶ A)) := by
  have hinl : IsIso ((stalk x).map (biprod.inl : A ⟶ A ⊞ B)) :=
    (Triangle.isZero₃_iff_isIso₁ _ ((stalk x).map_distinguished _
      (binaryBiproductTriangle_distinguished A B))).mp hB
  have : IsIso ((stalk x).map (biprod.inl : A ⟶ A ⊞ B) ≫
      (stalk x).map (biprod.fst : A ⊞ B ⟶ A)) := by
    rw [← Functor.map_comp, biprod.inl_fst, CategoryTheory.Functor.map_id]
    infer_instance
  exact IsIso.of_isIso_comp_left ((stalk x).map (biprod.inl : A ⟶ A ⊞ B)) _

theorem stalk_map_snd_isIso {X : TopCat.{0}} (x : X) (A B : Ambient X)
    (hA : IsZero ((stalk x).obj A)) :
    IsIso ((stalk x).map (biprod.snd : A ⊞ B ⟶ B)) :=
  (Triangle.isZero₁_iff_isIso₂ _ ((stalk x).map_distinguished _
    (binaryBiproductTriangle_distinguished A B))).mp hA

/-- The actual closed-restriction unit is a stalk isomorphism along the image. -/
theorem stalk_map_unit_isIso {X K : TopCat.{0}} (i : K ⟶ X)
    (hi : Topology.IsInducing i) (A : Ambient X) (k : K) :
    IsIso ((stalk (i k)).map ((closedAdjunction i).unit.app A)) := by
  have hc : IsIso (closedAdjunction i).counit :=
    Submission.Obl.hs304_open_core_image_duality.AmbientSupport.Embeddings.derivedInducingCounit_isIso
      ℝ i hi
  have hQ : IsIso ((closedPullback i).map ((closedAdjunction i).unit.app A)) := by
    have : IsIso ((closedPullback i).map ((closedAdjunction i).unit.app A) ≫
        (closedAdjunction i).counit.app ((closedPullback i).obj A)) := by
      rw [(closedAdjunction i).left_triangle_components A]
      exact IsIso.id _
    exact IsIso.of_isIso_comp_right ((closedPullback i).map ((closedAdjunction i).unit.app A))
      ((closedAdjunction i).counit.app ((closedPullback i).obj A))
  let e : stalk (i k) ≅ closedPullback i ⋙ stalk k :=
    Submission.Obl.hs304_open_core_image_duality.AmbientSupport.ClosedSupport.derivedPullbackStalkNatIso i k
  have hn : (stalk (i k)).map ((closedAdjunction i).unit.app A) ≫
      e.hom.app ((closedPush i).obj ((closedPullback i).obj A)) =
      e.hom.app A ≫ (stalk k).map ((closedPullback i).map ((closedAdjunction i).unit.app A)) := by
    exact e.hom.naturality ((closedAdjunction i).unit.app A)
  have : IsIso ((stalk (i k)).map ((closedAdjunction i).unit.app A) ≫
      e.hom.app ((closedPush i).obj ((closedPullback i).obj A))) := by
    rw [hn]
    change IsIso (e.hom.app A ≫ (stalk k).map ((closedPullback i).map
      ((closedAdjunction i).unit.app A)))
    infer_instance
  exact IsIso.of_isIso_comp_right ((stalk (i k)).map ((closedAdjunction i).unit.app A))
    (e.hom.app ((closedPush i).obj ((closedPullback i).obj A)))

/-- The pair of actual closed-restriction units. -/
def pairUnit {X K₀ K₁ : TopCat.{0}} (i₀ : K₀ ⟶ X) (i₁ : K₁ ⟶ X) (A : Ambient X) :
    A ⟶ (closedPush i₀).obj ((closedPullback i₀).obj A) ⊞
      (closedPush i₁).obj ((closedPullback i₁).obj A) :=
  biprod.lift ((closedAdjunction i₀).unit.app A) ((closedAdjunction i₁).unit.app A)

/-- A derived object supported on two disjoint closed images is the direct
sum of its two actual closed restrictions. -/
theorem pairUnit_isIso_of_supported {X K₀ K₁ : TopCat.{0}} (i₀ : K₀ ⟶ X)
    (h₀ : Topology.IsClosedEmbedding i₀) (i₁ : K₁ ⟶ X)
    (h₁ : Topology.IsClosedEmbedding i₁) (hd : Disjoint (Set.range i₀) (Set.range i₁))
    (A : Ambient X)
    (hA : ∀ x : X, x ∉ Set.range i₀ ∪ Set.range i₁ → IsZero ((stalk x).obj A)) :
    IsIso (pairUnit i₀ i₁ A) := by
  apply (Submission.Obl.hs304_open_core_image_duality.AmbientSupport.derivedSheaf_isIso_iff_derivedStalks
    (pairUnit i₀ i₁ A)).mpr
  intro x
  let B₀ := (closedPush i₀).obj ((closedPullback i₀).obj A)
  let B₁ := (closedPush i₁).obj ((closedPullback i₁).obj A)
  have hz₀ (hx : x ∉ Set.range i₀) : IsZero ((stalk x).obj B₀) :=
    Submission.Obl.hs304_open_core_image_duality.AmbientSupport.derivedPushforward_stalk_isZero_of_not_mem_range
      i₀ h₀.isClosed_range _ x hx
  have hz₁ (hx : x ∉ Set.range i₁) : IsZero ((stalk x).obj B₁) :=
    Submission.Obl.hs304_open_core_image_duality.AmbientSupport.derivedPushforward_stalk_isZero_of_not_mem_range
      i₁ h₁.isClosed_range _ x hx
  by_cases hx₀ : x ∈ Set.range i₀
  · have hx₁ : x ∉ Set.range i₁ := fun hx₁ => Set.disjoint_left.mp hd hx₀ hx₁
    have hp : IsIso ((stalk x).map (biprod.fst : B₀ ⊞ B₁ ⟶ B₀)) :=
      stalk_map_fst_isIso x B₀ B₁ (hz₁ hx₁)
    have hu : IsIso ((stalk x).map ((closedAdjunction i₀).unit.app A)) := by
      obtain ⟨k, rfl⟩ := hx₀
      exact stalk_map_unit_isIso i₀ h₀.isEmbedding.isInducing A k
    have : IsIso ((stalk x).map (pairUnit i₀ i₁ A) ≫
        (stalk x).map (biprod.fst : B₀ ⊞ B₁ ⟶ B₀)) := by
      rw [← Functor.map_comp, pairUnit, biprod.lift_fst]
      exact hu
    exact IsIso.of_isIso_comp_right ((stalk x).map (pairUnit i₀ i₁ A))
      ((stalk x).map (biprod.fst : B₀ ⊞ B₁ ⟶ B₀))
  · by_cases hx₁ : x ∈ Set.range i₁
    · have hp : IsIso ((stalk x).map (biprod.snd : B₀ ⊞ B₁ ⟶ B₁)) :=
        stalk_map_snd_isIso x B₀ B₁ (hz₀ hx₀)
      have hu : IsIso ((stalk x).map ((closedAdjunction i₁).unit.app A)) := by
        obtain ⟨k, rfl⟩ := hx₁
        exact stalk_map_unit_isIso i₁ h₁.isEmbedding.isInducing A k
      have : IsIso ((stalk x).map (pairUnit i₀ i₁ A) ≫
          (stalk x).map (biprod.snd : B₀ ⊞ B₁ ⟶ B₁)) := by
        rw [← Functor.map_comp, pairUnit, biprod.lift_snd]
        exact hu
      exact IsIso.of_isIso_comp_right ((stalk x).map (pairUnit i₀ i₁ A))
        ((stalk x).map (biprod.snd : B₀ ⊞ B₁ ⟶ B₁))
    · apply (hA x (fun hx => hx.elim hx₀ hx₁)).isIso
      exact Triangle.isZero₂_of_isZero₁₃ _ ((stalk x).map_distinguished _
        (binaryBiproductTriangle_distinguished B₀ B₁)) (hz₀ hx₀) (hz₁ hx₁)

/-- Pullback along an image disjoint from the open image kills extension by zero. -/
theorem pullback_extension_isZero {X U K : TopCat.{0}} (j : U ⟶ X)
    (hj : Topology.IsOpenEmbedding j) (i : K ⟶ X)
    (hd : Disjoint (Set.range i) (Set.range j)) (A : Ambient U) :
    IsZero ((closedPullback i).obj ((derivedExtension j hj).obj A)) := by
  apply (Submission.Obl.hs304_open_core_image_duality.AmbientSupport.ClosedSupport.derivedPullback_isZero_iff_stalks i _).mpr
  intro k
  apply (Submission.Obl.hs304_open_core_image_duality.AmbientSupport.exactDerived_isZero_iff_image_homology
    (Submission.Lib.HS304SheafCharacters.sheafStalk (K := ℝ) (i k)) _).mpr
  intro r
  exact stalkZero_derivedExtension j hj A (i k)
    (fun hk => Set.disjoint_left.mp hd (Set.mem_range_self k) hk) r

/-- The localization triangle with two disjoint closed boundary components,
using the pair of actual restriction units as its boundary map. -/
theorem exists_distinguished_pair {X U K₀ K₁ : TopCat.{0}} (j : U ⟶ X)
    (hj : Topology.IsOpenEmbedding j) (i₀ : K₀ ⟶ X)
    (h₀ : Topology.IsClosedEmbedding i₀) (i₁ : K₁ ⟶ X)
    (h₁ : Topology.IsClosedEmbedding i₁) (hd : Disjoint (Set.range i₀) (Set.range i₁))
    (hcomplement : Set.range i₀ ∪ Set.range i₁ = (Set.range j)ᶜ) (A : Ambient X) :
    ∃ δ : ((closedPush i₀).obj ((closedPullback i₀).obj A) ⊞
        (closedPush i₁).obj ((closedPullback i₁).obj A)) ⟶
        ((derivedExtension j hj).obj ((derivedRestriction j hj).obj A))⟦(1 : ℤ)⟧,
      Triangle.mk ((derivedExtensionAdjunction j hj).counit.app A)
        (pairUnit i₀ i₁ A) δ ∈ distTriang (Ambient X) := by
  let J := (derivedExtension j hj).obj ((derivedRestriction j hj).obj A)
  let ε : J ⟶ A := (derivedExtensionAdjunction j hj).counit.app A
  obtain ⟨C, f, w, hT⟩ := distinguished_cocone_triangle ε
  let T := Triangle.mk ε f w
  have hGC : IsZero ((derivedRestriction j hj).obj C) := by
    have := derivedRestriction_map_counit_isIso j hj A
    exact Triangle.isZero₃_of_isIso₁ _ ((derivedRestriction j hj).map_distinguished T hT) this
  have hunit : IsIso (pairUnit i₀ i₁ C) := by
    apply pairUnit_isIso_of_supported i₀ h₀ i₁ h₁ hd C
    intro x hx
    have hxj : x ∈ Set.range j := by
      by_contra hn
      apply hx
      rw [hcomplement]
      exact hn
    obtain ⟨u, rfl⟩ := hxj
    apply (Submission.Obl.hs304_open_core_image_duality.AmbientSupport.exactDerived_isZero_iff_image_homology
      (Submission.Lib.HS304SheafCharacters.sheafStalk (K := ℝ) (j u)) C).mpr
    intro r
    exact (isZero_derivedRestriction_iff j hj C).mp hGC u r
  have hdisj₀ : Disjoint (Set.range i₀) (Set.range j) := by
    apply Set.disjoint_left.mpr
    intro x hx hjx
    have hn : x ∉ Set.range j := by
      rw [← Set.mem_compl_iff, ← hcomplement]
      exact Or.inl hx
    exact hn hjx
  have hdisj₁ : Disjoint (Set.range i₁) (Set.range j) := by
    apply Set.disjoint_left.mpr
    intro x hx hjx
    have hn : x ∉ Set.range j := by
      rw [← Set.mem_compl_iff, ← hcomplement]
      exact Or.inr hx
    exact hn hjx
  have hf₀ : IsIso ((closedPullback i₀).map f) :=
    (Triangle.isZero₁_iff_isIso₂ _ ((closedPullback i₀).map_distinguished T hT)).mp
      (pullback_extension_isZero j hj i₀ hdisj₀ _)
  have hf₁ : IsIso ((closedPullback i₁).map f) :=
    (Triangle.isZero₁_iff_isIso₂ _ ((closedPullback i₁).map_distinguished T hT)).mp
      (pullback_extension_isZero j hj i₁ hdisj₁ _)
  let c : C ≅ (closedPush i₀).obj ((closedPullback i₀).obj A) ⊞
      (closedPush i₁).obj ((closedPullback i₁).obj A) :=
    asIso (pairUnit i₀ i₁ C) ≪≫
      biprod.mapIso ((closedPush i₀).mapIso (asIso ((closedPullback i₀).map f)).symm)
        ((closedPush i₁).mapIso (asIso ((closedPullback i₁).map f)).symm)
  have hcomp (K : TopCat.{0}) (i : K ⟶ X) [IsIso ((closedPullback i).map f)] :
      f ≫ (closedAdjunction i).unit.app C ≫
        (closedPush i).map (inv ((closedPullback i).map f)) = (closedAdjunction i).unit.app A := by
    have hn : f ≫ (closedAdjunction i).unit.app C = (closedAdjunction i).unit.app A ≫
        (closedPush i).map ((closedPullback i).map f) :=
      (closedAdjunction i).unit.naturality f
    rw [← Category.assoc, hn, Category.assoc, ← Functor.map_comp, IsIso.hom_inv_id,
      CategoryTheory.Functor.map_id]
    exact Category.comp_id _
  have hfc : f ≫ c.hom = pairUnit i₀ i₁ A := by
    apply biprod.hom_ext
    · change (f ≫ (pairUnit i₀ i₁ C ≫ biprod.map
        ((closedPush i₀).map (inv ((closedPullback i₀).map f)))
        ((closedPush i₁).map (inv ((closedPullback i₁).map f))))) ≫ biprod.fst =
        pairUnit i₀ i₁ A ≫ biprod.fst
      simpa only [Category.assoc, biprod.map_fst, biprod.map_fst_assoc, pairUnit, biprod.lift_fst,
        biprod.lift_fst_assoc] using hcomp K₀ i₀
    · change (f ≫ (pairUnit i₀ i₁ C ≫ biprod.map
        ((closedPush i₀).map (inv ((closedPullback i₀).map f)))
        ((closedPush i₁).map (inv ((closedPullback i₁).map f))))) ≫ biprod.snd =
        pairUnit i₀ i₁ A ≫ biprod.snd
      simpa only [Category.assoc, biprod.map_snd, biprod.map_snd_assoc, pairUnit, biprod.lift_snd,
        biprod.lift_snd_assoc] using hcomp K₁ i₁
  let T' := Triangle.mk ε (pairUnit i₀ i₁ A) (c.inv ≫ w)
  refine ⟨c.inv ≫ w, isomorphic_distinguished T hT T' ?_⟩
  refine (Triangle.isoMk T T' (Iso.refl J) (Iso.refl A) c ?_ ?_ ?_).symm
  · change ε ≫ (𝟙 A) = (𝟙 J) ≫ ε
    simp
  · change f ≫ c.hom = (𝟙 A) ≫ pairUnit i₀ i₁ A
    simpa only [Category.id_comp] using hfc
  · change w ≫ (shiftFunctor (Ambient X) (1 : ℤ)).map (𝟙 J) = c.hom ≫ c.inv ≫ w
    simp

end OpenClosedTriangle
end

end Submission.Obl.hs304_compact_cylinder_neutral
