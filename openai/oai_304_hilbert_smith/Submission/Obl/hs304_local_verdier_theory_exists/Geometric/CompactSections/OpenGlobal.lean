-- Adapted from this LOT tree, o164, session x0609, commit
-- 69b94def4bc4841bd0b7bc76e344a2890dfa93c6,
-- Submission/Obl/hs304_compact_source_duality/CompactSections/OpenGlobal.lean.
-- Original source attributions are retained below.
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactSections.OpenSoft
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactSections.OpenRestriction
import Submission.Lib.HS304TestTopology.OpenRestriction
import Submission.Obl.hs304_compact_source_germ_calculus.Extension

/-! On a compact ambient space, global sections of actual open extension
by zero are the actual compact sections on the open subspace. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SheafCharacters
open Submission.Lib.HS304TestTopology

noncomputable section

variable {X : TopCat.{0}} [CompactSpace X] [T2Space X]

/-- A global section of a sheaf zero off U has compact support inside U. -/
theorem globalSection_supported_in_open (F : RealSheaf X) (U : Opens X)
    (hzero : ∀ x : X, x ∉ U → IsZero (sheafStalk X F x))
    (s : F.obj.obj (op ⊤)) :
    ∃ K : Set X, IsCompact K ∧ K ⊆ U ∧ s ∈ sectionsSupportedIn F ⊤ K := by
  obtain ⟨Z, hZtop, hsZ, hZzero⟩ := exists_zeroOpen F ⊤ s
  refine ⟨Set.univ \ Z, isCompact_univ.diff Z.isOpen, ?_, ?_⟩
  · intro x hx
    by_contra hxU
    exact hx.2 (hZzero x trivial (hzero x hxU))
  · intro W hWtop hWK
    have hWZ : W ≤ Z := by
      intro x hx
      by_contra hxZ
      exact Set.disjoint_left.mp hWK hx ⟨trivial, hxZ⟩
    change F.obj.map (homOfLE hWtop).op s = 0
    rw [← sectionRestriction_comp F hWZ hZtop s, hsZ, map_zero]

/-- Actual restriction of a global section, retaining its compact support. -/
def supportedGlobalRestriction (F : RealSheaf X) (U : Opens X)
    (hzero : ∀ x : X, x ∉ U → IsZero (sheafStalk X F x)) :
    F.obj.obj (op ⊤) →ₗ[ℝ] compactSections F U where
  toFun s := ⟨F.obj.map (homOfLE (le_top : U ≤ ⊤)).op s, by
    obtain ⟨K, hK, hKU, hsK⟩ := globalSection_supported_in_open F U hzero s
    exact ⟨K, hK, hKU, sectionsSupportedIn_restrict F le_top K hsK⟩⟩
  map_add' s t := Subtype.ext (map_add _ s t)
  map_smul' r s := Subtype.ext (map_smul _ r s)

/-- Restriction and the unique compact extension by zero are inverse. -/
def supportedGlobalSectionsEquiv (F : RealSheaf X) (U : Opens X)
    (hzero : ∀ x : X, x ∉ U → IsZero (sheafStalk X F x)) :
    F.obj.obj (op ⊤) ≃ₗ[ℝ] compactSections F U :=
  LinearEquiv.ofBijective (supportedGlobalRestriction F U hzero) (by
    constructor
    · intro s t hst
      have he : F.obj.map (homOfLE (le_top : U ≤ ⊤)).op s =
          F.obj.map (homOfLE (le_top : U ≤ ⊤)).op t := congrArg Subtype.val hst
      exact compactExtension_unique F le_top _ s t
        ⟨rfl, globalSection_supported_in_open F U hzero s⟩
        ⟨he.symm, globalSection_supported_in_open F U hzero t⟩
    · intro s
      refine ⟨extendCompactSection F (le_top : U ≤ ⊤) s, ?_⟩
      apply Subtype.ext
      exact (extendCompactSection_spec F le_top s).1)

theorem supportedGlobalSectionsEquiv_naturality {F G : RealSheaf X} (a : F ⟶ G)
    (U : Opens X) (hF : ∀ x : X, x ∉ U → IsZero (sheafStalk X F x))
    (hG : ∀ x : X, x ∉ U → IsZero (sheafStalk X G x)) (s : F.obj.obj (op ⊤)) :
    supportedGlobalSectionsEquiv G U hG (a.hom.app (op ⊤) s) =
      compactSectionsMap a U (supportedGlobalSectionsEquiv F U hF s) := by
  apply Subtype.ext
  exact (ConcreteCategory.congr_hom
    (a.hom.naturality (homOfLE (le_top : U ≤ ⊤)).op) s).symm

/-- The actual global/compact comparison is natural in every real sheaf
on the open subset. No choice of a scalar or a cohomology generator is used. -/
def openExtensionGlobalCompactNatIso (U : Opens X) :
    openExtensionByZero ℝ (openInclusion U) (openInclusion_isOpenEmbedding U) ⋙
        moduleSheafGlobalSections (K := ℝ) X ≅
      compactSectionsFunctor (R := ℝ) (⊤ : Opens (TopCat.of U)) := by
  let i := openInclusion U
  let hi := openInclusion_isOpenEmbedding U
  let E := openExtensionByZero ℝ i hi
  let adj := openExtensionRestrictionAdjunction ℝ i hi
  letI := Submission.Obl.hs304_compact_source_germ_calculus.extensionSh_unit_isIso i hi
  let V : Opens X := hi.functor.obj ⊤
  have hz (G : RealSheaf (TopCat.of U)) (x : X) (hx : x ∉ V) :
      IsZero (sheafStalk X (E.obj G) x) :=
    Submission.Obl.hs304_compact_source_germ_calculus.extensionSh_stalk_isZero i hi G x
      (by rintro ⟨u, hu⟩; exact hx ⟨u, trivial, hu⟩)
  let e₁ : E ⋙ moduleSheafGlobalSections (K := ℝ) X ≅
      E ⋙ compactSectionsFunctor V :=
    NatIso.ofComponents (fun G => (supportedGlobalSectionsEquiv (E.obj G) V (hz G)).toModuleIso)
      (by
        intro G G' a
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro s
        exact supportedGlobalSectionsEquiv_naturality (E.map a) V (hz G) (hz G') s)
  exact e₁ ≪≫ Functor.isoWhiskerLeft E
      (openRestrictionCompactSectionsNatIso i hi (⊤ : Opens (TopCat.of U))).symm ≪≫
    (Functor.associator E (hi.sheafPullback (ModuleCat.{0} ℝ))
      (compactSectionsFunctor (⊤ : Opens (TopCat.of U)))).symm ≪≫
    Functor.isoWhiskerRight (asIso adj.unit).symm (compactSectionsFunctor ⊤) ≪≫
    Functor.leftUnitor _

end

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric
