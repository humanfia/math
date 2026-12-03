-- Adapted from this LOT tree, obligation o028, session x0078,
-- commit 348055ded2c6bb7dd9cdf11a725c021de8f7047a.
-- Original file: Submission/Obl/hs304_fixed_lattice_characters/PresheafLocalExactness.lean.
-- Original provenance comments are retained below.
import Mathlib.Topology.Sheaves.Abelian
import Mathlib.Topology.Sheaves.Sheafify
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.CategoryTheory.Sites.Abelian
import Mathlib.Algebra.Category.ModuleCat.Limits

/-! Exactness on a cofinal family of open neighbourhoods gives stalk exactness. -/

namespace Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ZeroObject

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

noncomputable section

variable (R : Type) [Ring R] (X : TopCat.{0})

/-- Evaluate the three presheaves and both maps on one open set. -/
def presheafSectionComplex (S : ShortComplex (TopCat.Presheaf (ModuleCat.{0} R) X))
    (U : Opens X) : ShortComplex (ModuleCat.{0} R) :=
  ShortComplex.mk (S.f.app (op U)) (S.g.app (op U)) (by
    change (S.f ≫ S.g).app (op U) = 0
    rw [S.zero]
    rfl)

/-- Local exactness is enough; exactness on every open set is not required. -/
theorem presheaf_stalk_exact_of_locally_exact
    (S : ShortComplex (TopCat.Presheaf (ModuleCat.{0} R) X))
    (hlocal : ∀ (x : X) (U : Opens X), x ∈ U →
      ∃ (V : Opens X), x ∈ V ∧ V ≤ U ∧
        (presheafSectionComplex R X S V).Exact)
    (x : X) : (S.map (TopCat.Presheaf.stalkFunctor (ModuleCat.{0} R) x)).Exact := by
  apply (ShortComplex.moduleCat_exact_iff _).mpr
  intro c hc
  obtain ⟨U, hxU, c, rfl⟩ := S.X₂.exists_germ_eq c
  change (TopCat.Presheaf.stalkFunctor (ModuleCat.{0} R) x).map S.g
    (S.X₂.germ U x hxU c) = 0 at hc
  rw [TopCat.Presheaf.stalkFunctor_map_germ_apply] at hc
  have hgerm : S.X₃.germ U x hxU (S.g.app (op U) c) =
      S.X₃.germ U x hxU 0 := hc.trans (map_zero _).symm
  obtain ⟨W, hxW, iWU, _, hW⟩ := S.X₃.germ_eq x hxU hxU _ _ hgerm
  have hcW : S.g.app (op W) (S.X₂.map iWU.op c) = 0 := by
    have hn := ConcreteCategory.congr_hom (S.g.naturality iWU.op) c
    change S.g.app (op W) (S.X₂.map iWU.op c) =
      S.X₃.map iWU.op (S.g.app (op U) c) at hn
    exact hn.trans (by simpa only [map_zero] using hW)
  obtain ⟨V, hxV, hVW, hV⟩ := hlocal x W hxW
  let iVW : V ⟶ W := homOfLE hVW
  have hcV : S.g.app (op V) (S.X₂.map iVW.op (S.X₂.map iWU.op c)) = 0 := by
    have hn := ConcreteCategory.congr_hom (S.g.naturality iVW.op) (S.X₂.map iWU.op c)
    change S.g.app (op V) (S.X₂.map iVW.op (S.X₂.map iWU.op c)) =
      S.X₃.map iVW.op (S.g.app (op W) (S.X₂.map iWU.op c)) at hn
    rw [hcW, map_zero] at hn
    exact hn
  obtain ⟨b, hb⟩ := (ShortComplex.moduleCat_exact_iff _).mp hV _ hcV
  refine ⟨S.X₁.germ V x hxV b, ?_⟩
  change (TopCat.Presheaf.stalkFunctor (ModuleCat.{0} R) x).map S.f
    (S.X₁.germ V x hxV b) = S.X₂.germ U x hxU c
  rw [TopCat.Presheaf.stalkFunctor_map_germ_apply]
  change S.X₂.germ V x hxV (S.f.app (op V) b) = S.X₂.germ U x hxU c
  change S.f.app (op V) b = S.X₂.map iVW.op (S.X₂.map iWU.op c) at hb
  rw [hb, S.X₂.germ_res_apply iVW x hxV, S.X₂.germ_res_apply iWU x hxW]

variable [HasSheafify (Opens.grothendieckTopology X) (ModuleCat.{0} R)]

/-- The actual sheafification, with topological presheaf and sheaf endpoints. -/
abbrev moduleSheafification :
    TopCat.Presheaf (ModuleCat.{0} R) X ⥤ TopCat.Sheaf (ModuleCat.{0} R) X :=
  presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{0} R)

scoped instance moduleSheafification_preservesZero :
    (moduleSheafification R X).PreservesZeroMorphisms where
  map_zero P Q := (presheafToSheaf (Opens.grothendieckTopology X)
    (ModuleCat.{0} R)).map_zero P Q

/-- The chosen sheafification unit, with the same topological endpoints. -/
def moduleSheafificationUnit : 𝟭 (TopCat.Presheaf (ModuleCat.{0} R) X) ⟶
    moduleSheafification R X ⋙ TopCat.Sheaf.forget (ModuleCat.{0} R) X :=
  (sheafificationAdjunction (Opens.grothendieckTopology X) (ModuleCat.{0} R)).unit

/-- Degreewise sheafification preserves an exact stalk calculation, since
the actual sheafification unit is an isomorphism on stalks. -/
theorem sheafification_exact_of_stalk_exact
    (S : ShortComplex (TopCat.Presheaf (ModuleCat.{0} R) X))
    (hS : ∀ x : X, (S.map (TopCat.Presheaf.stalkFunctor (ModuleCat.{0} R) x)).Exact) :
    (S.map (moduleSheafification R X)).Exact := by
  apply (TopCat.Sheaf.exact_iff_stalkFunctor_map_exact _).mpr
  intro x
  let P := TopCat.Presheaf.stalkFunctor (ModuleCat.{0} R) x
  let φ := P.mapShortComplex.map
    (S.mapNatTrans (moduleSheafificationUnit R X))
  have h₁ : IsIso φ.τ₁ :=
    TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x (ModuleCat.{0} R) S.X₁
  have h₂ : IsIso φ.τ₂ :=
    TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x (ModuleCat.{0} R) S.X₂
  have h₃ : IsIso φ.τ₃ :=
    TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x (ModuleCat.{0} R) S.X₃
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).mp (hS x)

/-- Sheafification of a presheaf map is monic whenever the original map
is monic at every stalk. -/
theorem sheafification_mono_of_stalk_mono
    {F G : TopCat.Presheaf (ModuleCat.{0} R) X} (f : F ⟶ G)
    (hf : ∀ x : X, Mono ((TopCat.Presheaf.stalkFunctor (ModuleCat.{0} R) x).map f)) :
    Mono ((moduleSheafification R X).map f) := by
  let S := ShortComplex.mk (0 : 0 ⟶ F) f (by simp)
  have hS (x : X) : (S.map (TopCat.Presheaf.stalkFunctor (ModuleCat.{0} R) x)).Exact := by
    have := hf x
    exact ((S.map _).exact_iff_mono (by simp [S])).mpr (hf x)
  have he := sheafification_exact_of_stalk_exact R X S hS
  exact he.mono_g (by simp [S])

end

end Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028
