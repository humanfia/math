/- Adapted from this LOT tree, obligation o094, session x0425,
commit cdba01f93eacaa382271890191555ff68638bc42, Submission/Obl/hs304_relative_dress_fiber_model/SectionHomology.lean.
This helper was shared before gate acceptance and is checked as part of o152.
The original file and its provenance comments are retained below. -/

import Submission.Obl.hs304_relative_dress_lower_e2_rows.SectionTransport
import Submission.Obl.hs304_relative_dress_lower_e2_rows.HomologyTools
import Submission.Obl.hs304_relative_dress_lower_e2_rows.SimplexInstances

namespace Submission.Obl.hs304_relative_dress_lower_e2_rows

open scoped Submission.Obl.hs304_relative_dress_lower_e2_rows

open CategoryTheory CategoryTheory.Limits ContinuousMap

noncomputable section

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C]
  [HasCoproducts.{0} C] [CategoryWithHomology C]
  {A A' E B : Type} [TopologicalSpace A] [TopologicalSpace A']
  [TopologicalSpace E] [TopologicalSpace B]

/-- Evaluation on the section space of a pointed contractible source
induces a singular homology isomorphism. -/
theorem sectionEval_homology_isIso [LocallyCompactSpace A]
    (M : C) (q : ℕ) {p : C(E, B)} (hp : HasFullHLP p)
    (σ : C(A, B)) (a₀ : A)
    (h : (ContinuousMap.id A).Homotopy (ContinuousMap.const A a₀))
    (hfix : ∀ t, h (t, a₀) = a₀) :
    IsIso (((AlgebraicTopology.singularHomologyFunctor C q).obj M).map
      (TopCat.ofHom (sectionEval p σ a₀))) :=
  singularHomology_isIso_of_homotopyEquiv M q (sectionEvalHomotopyEquiv hp σ a₀ h hfix)

/-- The section-space comparison for a finite topological simplex, at any
chosen vertex or point. -/
theorem simplex_sectionEval_homology_isIso {J : Type} [Finite J]
    (M : C) (q : ℕ) {p : C(E, B)} (hp : HasFullHLP p)
    (σ : C(Convexity.StdSimplex ℝ J, B)) (a₀ : Convexity.StdSimplex ℝ J) :
    IsIso (((AlgebraicTopology.singularHomologyFunctor C q).obj M).map
      (TopCat.ofHom (sectionEval p σ a₀))) :=
  sectionEval_homology_isIso M q hp σ a₀ (simplexContraction a₀)
    (simplexContraction_fixed a₀)

/-- Normalized comparison with a fixed base fiber is a homology
isomorphism; the choice of transport may be any continuous lifting function. -/
theorem normalizedSection_homology_isIso [LocallyCompactSpace A]
    (M : C) (q : ℕ) {p : C(E, B)} (hp : HasFullHLP p) (P : PathLifting p)
    (σ : C(A, B)) (a₀ : A)
    (h : (ContinuousMap.id A).Homotopy (ContinuousMap.const A a₀))
    (hfix : ∀ t, h (t, a₀) = a₀) {b : B} (α : Path (σ a₀) b) :
    IsIso (((AlgebraicTopology.singularHomologyFunctor C q).obj M).map
      (TopCat.ofHom (P.normalizedSectionMap σ a₀ α))) := by
  let F := (AlgebraicTopology.singularHomologyFunctor C q).obj M
  have : IsIso (F.map (TopCat.ofHom (sectionEval p σ a₀))) :=
    sectionEval_homology_isIso M q hp σ a₀ h hfix
  have : IsIso (F.map (TopCat.ofHom (P.fiberTransport α))) :=
    singularHomology_isIso_of_homotopyEquiv M q (P.fiberHomotopyEquiv α)
  change IsIso (F.map (TopCat.ofHom (sectionEval p σ a₀) ≫
    TopCat.ofHom (P.fiberTransport α)))
  rw [F.map_comp]
  infer_instance

/-- Strict naturality after passing to homology: every source restriction
agrees with the comparison to one fixed fiber. -/
theorem normalizedSection_homology_naturality [LocallyCompactSpace A] [PathConnectedSpace A]
    [SimplyConnectedSpace B] (M : C) (q : ℕ) {p : C(E, B)} (P : PathLifting p)
    (σ : C(A, B)) (f : C(A', A)) (a₀' : A') (a₀ : A) {b : B}
    (α : Path ((σ.comp f) a₀') b) (β : Path (σ a₀) b) :
    ((AlgebraicTopology.singularHomologyFunctor C q).obj M).map
        (TopCat.ofHom (sectionPrecomp p σ f)) ≫
      ((AlgebraicTopology.singularHomologyFunctor C q).obj M).map
        (TopCat.ofHom (P.normalizedSectionMap (σ.comp f) a₀' α)) =
      ((AlgebraicTopology.singularHomologyFunctor C q).obj M).map
        (TopCat.ofHom (P.normalizedSectionMap σ a₀ β)) := by
  rw [← CategoryTheory.Functor.map_comp]
  exact singularHomology_map_eq_of_homotopic M q
    ⟨P.sectionPrecompNormalizationHomotopy σ f a₀' a₀ α β⟩

end

end Submission.Obl.hs304_relative_dress_lower_e2_rows
