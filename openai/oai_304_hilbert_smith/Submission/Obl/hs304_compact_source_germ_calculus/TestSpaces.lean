-- Adapted from LOT tree oai_304_hilbert_smith, obligation o171, session x0630,
-- commit 812a90f (latest 28aba0b), file Submission/Obl/hs304_test_witt_localization/TestSpaces.lean.
import Submission.Lib.HS304SheafWitt.Basic
import Mathlib.Topology.Category.TopCat.Limits.Pullbacks
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_compact_source_germ_calculus

open Set Topology TopologicalSpace CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt

noncomputable section

/-- Open subspaces of the specified Euclidean test models are test spaces,
with the literal open subtype as their carrier. -/
def openTestSpace (X : TestSpace) (V : Opens X.top) : TestSpace where
  top := TopCat.of V
  euclidean := by
    obtain ⟨n, s, hs, ⟨e⟩⟩ := X.euclidean
    let f : X.top → EuclideanSpace ℝ (Fin n) := Subtype.val ∘ e
    have hf : IsEmbedding f := IsEmbedding.subtypeVal.comp e.isEmbedding
    have hr : range f = s := by
      change range (Subtype.val ∘ e) = s
      rw [range_comp, e.surjective.range_eq, image_univ, Subtype.range_coe]
    refine ⟨n, f '' (V : Set X.top), ?_, ⟨hf.homeomorphImage V⟩⟩
    exact V.isOpen.isLocallyClosed.image hf.isInducing (hr ▸ hs)

/-- The literal inclusion of an open test subspace. -/
def openTestInclusion (X : TestSpace) (V : Opens X.top) :
    C((openTestSpace X V).top, X.top) := ⟨Subtype.val, continuous_subtype_val⟩

theorem openTestInclusion_isOpenEmbedding (X : TestSpace) (V : Opens X.top) :
    IsOpenEmbedding (openTestInclusion X V) := V.isOpen.isOpenEmbedding_subtypeVal

theorem range_openTestInclusion (X : TestSpace) (V : Opens X.top) :
    range (openTestInclusion X V) = V := Subtype.range_coe

/-- An invariant open subset on which a self-map is the identity gives the
actual cartesian square used for proper/open base change. -/
theorem openTestInclusion_pullback (X : TestSpace) (V : Opens X.top)
    (g : C(X.top, X.top)) (hfix : EqOn g id V) (hpre : g ⁻¹' (V : Set X.top) = V) :
    IsPullback (TopCat.ofHom (openTestInclusion X V)) (𝟙 (openTestSpace X V).top)
      (TopCat.ofHom g) (TopCat.ofHom (openTestInclusion X V)) := by
  have w : TopCat.ofHom (openTestInclusion X V) ≫ TopCat.ofHom g =
      𝟙 (openTestSpace X V).top ≫ TopCat.ofHom (openTestInclusion X V) := by
    ext x
    exact hfix x.property
  apply IsPullback.of_isLimit' ⟨w⟩
  apply PullbackCone.isLimitAux'
  intro S
  have hmem : ∀ x : S.pt, S.fst x ∈ V := by
    intro x
    apply (Set.ext_iff.mp hpre (S.fst x)).mp
    change g (S.fst x) ∈ V
    have he : g (S.fst x) = (S.snd x).val :=
      ConcreteCategory.congr_hom S.condition x
    exact he.symm ▸ (S.snd x).property
  let l : S.pt ⟶ (openTestSpace X V).top := TopCat.ofHom
    ⟨fun x => ⟨S.fst x, hmem x⟩, S.fst.hom.continuous.subtype_mk _⟩
  refine ⟨l, ?_, ?_, ?_⟩
  · rfl
  · ext x
    apply Subtype.ext
    change S.fst x = (S.snd x).val
    calc
      S.fst x = g (S.fst x) := (hfix (hmem x)).symm
      _ = (S.snd x).val := ConcreteCategory.congr_hom S.condition x
  · intro m hm _
    ext x
    apply Subtype.ext
    exact ConcreteCategory.congr_hom hm x

end
end Submission.Obl.hs304_compact_source_germ_calculus
