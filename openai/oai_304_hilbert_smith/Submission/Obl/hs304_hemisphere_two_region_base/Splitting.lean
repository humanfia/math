-- Copied for o258 from this LOT tree, obligation o252 (hs304_reduced_stage_chain),
-- branch x1223 (sessions x1223/x1298 and, for the files it merged, x1218), file
-- Submission/Obl/hs304_reduced_stage_chain/Splitting.lean; only the namespace is renamed.
import Submission.Obl.hs304_compact_source_germ_calculus.Extension
import Submission.Lib.HS304TestTopology.OpenRestriction

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

/-!
# Splitting objects supported in two disjoint open sets

For disjoint open sets `U` and `V` of a space `X`, an object of the bounded-below
derived sheaf category whose cohomology stalks vanish off `U ∪ V` is the sum of its
two extensions by zero `j_! j^*` from `U` and from `V` (accepted o184 extension
lemmas). Morphisms between objects with disjoint closed supports vanish.
-/

namespace Submission.Obl.hs304_hemisphere_two_region_base

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TopologicalSpace Topology
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304TestTopology
open Submission.Obl.hs304_compact_source_germ_calculus
open scoped ZeroObject

noncomputable section

local instance splittingDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X

variable {X : TopCat.{0}}

/-- Restriction to an open set. -/
abbrev openRestrict (U : Opens X) : Ambient X ⥤ Ambient (TopCat.of U) :=
  derivedRestriction (openInclusion U) (openInclusion_isOpenEmbedding U)

/-- Extension by zero of the restriction to an open set. -/
abbrev openPart (U : Opens X) : Ambient X ⥤ Ambient X :=
  openRestrict U ⋙ derivedExtension (openInclusion U) (openInclusion_isOpenEmbedding U)

/-- The counit `j_! j^* A ⟶ A`. -/
abbrev openPartCounit (U : Opens X) (A : Ambient X) : (openPart U).obj A ⟶ A :=
  (derivedExtensionAdjunction (openInclusion U) (openInclusion_isOpenEmbedding U)).counit.app A

theorem range_openInclusion (U : Opens X) : Set.range (openInclusion U) = U := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact y.property
  · intro hx
    exact ⟨⟨x, hx⟩, rfl⟩

/-- The extension by zero from `U` vanishes off `U`. -/
theorem stalkZero_openPart (U : Opens X) (A : Ambient X) (x : X) (hx : x ∉ U) (r : ℤ) :
    StalkZero X ((openPart U).obj A) x r :=
  stalkZero_derivedExtension (openInclusion U) (openInclusion_isOpenEmbedding U) _ x
    (by rw [range_openInclusion]; exact hx) r

/-- An object vanishing on `U` restricts to zero on `U`. -/
theorem isZero_openRestrict (U : Opens X) (A : Ambient X)
    (hA : ∀ x : X, x ∈ U → ∀ r : ℤ, StalkZero X A x r) : IsZero ((openRestrict U).obj A) :=
  (isZero_derivedRestriction_iff (openInclusion U) (openInclusion_isOpenEmbedding U) A).2
    (fun y r => hA y.val y.property r)

/-- The sum of the two counits. -/
def splitMap (U V : Opens X) (A : Ambient X) : (openPart U).obj A ⊞ (openPart V).obj A ⟶ A :=
  biprod.desc (openPartCounit U A) (openPartCounit V A)

/-- Restricted to `U`, the sum of the counits is invertible when `U` and `V` are disjoint. -/
theorem isIso_restrict_splitMap (U V : Opens X) (hUV : Disjoint (U : Set X) (V : Set X)) (A : Ambient X) :
    IsIso ((openRestrict U).map (splitMap U V A)) := by
  let R := openRestrict U
  have hzero : IsZero (R.obj ((openPart V).obj A)) := by
    apply isZero_openRestrict
    intro x hx r
    exact stalkZero_openPart V A x (Set.disjoint_left.mp hUV hx) r
  have hcounit : IsIso (R.map (openPartCounit U A)) :=
    derivedRestriction_map_counit_isIso (openInclusion U) (openInclusion_isOpenEmbedding U) A
  have hfst : IsIso (R.map (biprod.fst : (openPart U).obj A ⊞ (openPart V).obj A ⟶ _)) := by
    refine ⟨⟨R.map biprod.inl, ?_, ?_⟩⟩
    · rw [← R.map_comp]
      have h : (biprod.fst ≫ biprod.inl : (openPart U).obj A ⊞ (openPart V).obj A ⟶ _) =
          𝟙 _ - biprod.snd ≫ biprod.inr := by
        rw [← biprod.total]; abel
      rw [h, R.map_sub, R.map_id, R.map_comp, hzero.eq_of_tgt (R.map biprod.snd) 0,
        zero_comp, sub_zero]
    · rw [← R.map_comp, biprod.inl_fst, R.map_id]
  have hmap : R.map (splitMap U V A) = R.map biprod.fst ≫ R.map (openPartCounit U A) := by
    have h : splitMap U V A = biprod.fst ≫ openPartCounit U A + biprod.snd ≫ openPartCounit V A := by
      apply biprod.hom_ext' <;> simp [splitMap]
    rw [h, R.map_add, R.map_comp, R.map_comp, hzero.eq_of_src (R.map (openPartCounit V A)) 0,
      comp_zero, add_zero]
  rw [hmap]
  infer_instance

/-- An object supported in two disjoint open sets is the sum of its two parts. -/
theorem isIso_splitMap (U V : Opens X) (hUV : Disjoint (U : Set X) (V : Set X)) (A : Ambient X)
    (S : Set X) (hA : SupportedIn X A S) (hS : S ⊆ (U : Set X) ∪ (V : Set X)) :
    IsIso (splitMap U V A) := by
  obtain ⟨C, g, h, hT⟩ := distinguished_cocone_triangle (splitMap U V A)
  have hC : IsZero C := by
    rw [ambient_isZero_iff]
    intro x r
    by_cases hxU : x ∈ U
    · exact (isIso_derivedRestriction_map_iff (openInclusion U) (openInclusion_isOpenEmbedding U)
        _ hT).1 (isIso_restrict_splitMap U V hUV A) ⟨x, hxU⟩ r
    · by_cases hxV : x ∈ V
      · have hsym : splitMap U V A = (biprod.braiding _ _).hom ≫ splitMap V U A := by
          apply biprod.hom_ext' <;> simp [splitMap]
        have hiso : IsIso ((openRestrict V).map (splitMap U V A)) := by
          rw [hsym, Functor.map_comp]
          have := isIso_restrict_splitMap V U hUV.symm A
          infer_instance
        exact (isIso_derivedRestriction_map_iff (openInclusion V)
          (openInclusion_isOpenEmbedding V) _ hT).1 hiso ⟨x, hxV⟩ r
      · have hxS : x ∉ S := fun h => (hS h).elim hxU hxV
        have hsum : ∀ r', StalkZero X ((openPart U).obj A ⊞ (openPart V).obj A) x r' := fun r' =>
          stalkZero_of_distinguished₂ _ (binaryBiproductTriangle_distinguished _ _) x r'
            (stalkZero_openPart U A x hxU r') (stalkZero_openPart V A x hxV r')
        exact stalkZero_of_distinguished₃ _ hT x r (hsum (1 + r)) (hA x hxS r)
  exact (Triangle.isZero₃_iff_isIso₁ _ hT).1 hC

/-- Morphisms between objects with disjoint supports, the target one closed, vanish. -/
theorem hom_eq_zero_of_disjoint {A B : Ambient X} {S S' : Set X} (hA : SupportedIn X A S)
    (hB : SupportedIn X B S') (hS' : IsClosed S') (hd : Disjoint S S') (f : A ⟶ B) : f = 0 := by
  let O : Opens X := ⟨S'ᶜ, hS'.isOpen_compl⟩
  have hSO : S ⊆ Set.range (openInclusion O) := by
    rw [range_openInclusion]
    intro x hx hx'
    exact Set.disjoint_left.mp hd hx hx'
  apply (derivedRestriction_map_bijective (openInclusion O) (openInclusion_isOpenEmbedding O)
    A B S hSO hA).1
  have hz : IsZero ((openRestrict O).obj B) := by
    apply isZero_openRestrict
    intro x hx r
    exact hB x hx r
  exact hz.eq_of_tgt _ _

end
end Submission.Obl.hs304_hemisphere_two_region_base
