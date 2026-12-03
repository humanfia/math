-- Adapted from LOT tree oai_304_hilbert_smith, obligation o165 (hs304_concrete_sphere_lattice),
-- session x0610, commit 231100d, file Submission/Obl/hs304_concrete_sphere_lattice/GeneratorCutoffSupport.lean;
-- only the namespace was moved to Submission.Obl.hs304_compact_source_germ_calculus.Poly.
import Submission.Obl.hs304_compact_source_germ_calculus.Poly.GeneratorCutoff
import Submission.Obl.hs304_compact_source_germ_calculus.Poly.CutoffImageSupport

set_option autoImplicit false

namespace Submission.Obl.hs304_compact_source_germ_calculus.Poly

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304TestTopology
open scoped ZeroObject

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

noncomputable section

local instance generatorCutoffSupportDerived (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance generatorCutoffSupportRestrictionAdditive {X : TopCat.{0}} (U : Opens X) :
    (topologicalRestriction ℝ U).Additive where
  map_add := by intros; rfl
local instance generatorCutoffSupportTriangulated (X : TopCat.{0}) :
    (testObjects X).IsTriangulated := testObjects_triangulated X
local instance generatorCutoffSupportIsoClosed (X : TopCat.{0}) :
    (testObjects X).IsClosedUnderIsomorphisms := by
  dsimp [testObjects]
  infer_instance

/-- A cutoff in the actual compact-source category: its source has one
compact cohomological support inside the requested open, and its actual map
is invertible near the requested closed locus. -/
def HasCompactCutoff (X : TopCat.{0}) (A : Ambient X) : Prop :=
  ∀ (L : Set X), IsClosed L → ∀ O : Opens X, L ⊆ O →
    ∃ (B : Ambient X) (s : B ⟶ A), testObjects X B ∧
      (∃ S : Set X, IsCompact S ∧ S ⊆ O ∧ ∀ x : X, x ∉ S → ∀ r : ℤ,
        IsZero (sheafStalk X (cohomologySheaf X B r) x)) ∧
      ∃ N : Opens X, L ⊆ N ∧ IsIso ((topologicalRestriction ℝ N).rightDerivedFunctorPlus.map s)

/-- Every literal compact finite-polyhedron generator has a cutoff with
actual compact image support and actual derived local agreement. -/
theorem generator_hasCompactCutoff {n : ℕ}
    (K : Geometry.SimplicialComplex ℝ (Fin n → ℝ)) (hK : K.faces.Finite)
    (X : TopCat.{0}) [T2Space X] (f : C(↥K.space, X)) :
    HasCompactCutoff X ((derivedPush (TopCat.ofHom f)).obj (realConstantComplex (TopCat.of ↥K.space))) := by
  intro L hL O hLO
  obtain ⟨U, C, N, hU, hC, hUC, hCO, hLN, hNU, htest, hiso⟩ :=
    exists_generator_cutoff_map K hK X f L hL O hLO
  let q : TopCat.of ↥K.space ⟶ X := TopCat.ofHom f
  let B := (derivedPush q).obj (cutoffCoefficientComplex (TopCat.of ↥K.space) C U)
  let s := (derivedPush q).map (cutoffToConstantComplex (TopCat.of ↥K.space) C U hC.isClosed hU hUC)
  refine ⟨B, s, htest, ⟨q '' C, hC.image q.hom.continuous, ?_, ?_⟩, N, hLN, hiso⟩
  · rintro x ⟨y, hy, rfl⟩
    exact hCO hy
  · intro x hx r
    exact derivedPush_cutoff_stalk_isZero q C U hC x hx r

theorem hasCompactCutoff_of_iso (X : TopCat.{0}) {A B : Ambient X}
    (e : A ≅ B) (hA : HasCompactCutoff X A) : HasCompactCutoff X B := by
  intro L hL O hLO
  obtain ⟨C, s, hC, hsupport, N, hLN, hs⟩ := hA L hL O hLO
  refine ⟨C, s ≫ e.hom, hC, hsupport, N, hLN, ?_⟩
  have : IsIso ((topologicalRestriction ℝ N).rightDerivedFunctorPlus.map s) := hs
  rw [Functor.map_comp]
  infer_instance

theorem zero_hasCompactCutoff (X : TopCat.{0}) : HasCompactCutoff X 0 := by
  intro L hL O hLO
  refine ⟨0, 𝟙 _, (testObjects X).prop_zero, ⟨∅, isCompact_empty, Set.empty_subset _, ?_⟩,
    ⊤, Set.subset_univ _, ?_⟩
  · intro x hx r
    let E := TopCat.Sheaf.forget (ModuleCat.{0} ℝ) X ⋙ TopCat.Presheaf.stalkFunctor (ModuleCat.{0} ℝ) x
    exact E.map_isZero ((DerivedCategory.Plus.homologyFunctor (RealSheaf X) r).map_isZero
      (isZero_zero (Ambient X)))
  · infer_instance

/-- The actual generating object property satisfies the cutoff statement;
finite-cone and retract closure are separate localization steps. -/
theorem generators_haveCompactCutoff (X : TopCat.{0}) [T2Space X] :
    generators X ≤ HasCompactCutoff X := by
  intro A hA
  rcases hA with rfl | ⟨n, K, hK, f, ⟨e⟩⟩
  · exact zero_hasCompactCutoff X
  · exact hasCompactCutoff_of_iso X e.symm (generator_hasCompactCutoff K hK X f)

end

end Submission.Obl.hs304_compact_source_germ_calculus.Poly
