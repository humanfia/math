import Mathlib
import ChallengeDeps
import Submission.Lib.FiniteCWContinuity
set_option linter.unusedVariables false

/-!
# `Submission.dsol_m_finite_cw_approximation`

The finite-subcomplex diagram and its compact-map and free light condensed
abelian colimits come from `Submission.Lib.FiniteCWContinuity`. Lifting its
inclusion cocone to `CWTopCat` gives the required cocone with vertex exactly `X`.
-/

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.FiniteCWContinuity
open scoped Submission.Lib.FiniteCWContinuity

theorem Submission.dsol_m_finite_cw_approximation : ∀ X : LightCondensed.Solid.CWTopCat, ∃ (I : Type) (_ : CategoryTheory.SmallCategory I) (_ : CategoryTheory.IsFiltered I) (K : CategoryTheory.Functor I LightCondensed.Solid.CWTopCat) (c : CategoryTheory.Limits.Cocone K), c.pt = X ∧ (∀ i : I, ∃ ci : Topology.CWComplex (Set.univ : Set (K.obj i).obj), Topology.CWComplex.Finite (Set.univ : Set (K.obj i).obj)) ∧ (∀ (T : TopCat) [CompactSpace T], Nonempty (CategoryTheory.Limits.IsColimit ((CategoryTheory.coyoneda.obj (Opposite.op T)).mapCocone (LightCondensed.Solid.CWTopCat.toTopCat.mapCocone c)))) ∧ Nonempty (CategoryTheory.Limits.IsColimit ((CategoryTheory.Functor.comp LightCondensed.Solid.CWTopCat.toTopCat LightCondensed.Solid.freeLightCondAbOfTopFunctor).mapCocone c)) := by
  intro X
  let : T2Space X.obj := X.property.1
  let : Topology.CWComplex (Set.univ : Set X.obj) := X.property.2.some
  let K := finiteSubcomplexCWDiagram (Set.univ : Set X.obj)
  let c : Cocone K :=
    { pt := X
      ι :=
        { app E := ObjectProperty.homMk
            ((finiteSubcomplexCocone (Set.univ : Set X.obj)).ι.app E)
          naturality _ _ _ := rfl } }
  refine ⟨FiniteSubcomplex (Set.univ : Set X.obj), inferInstance, inferInstance,
    K, c, rfl, ?_, ?_, ?_⟩
  · exact fun E => finiteSubcomplexCWDiagram_finite E
  · intro T _
    exact ⟨finiteSubcomplexMapCoconeIsColimit T⟩
  · exact ⟨finiteSubcomplexFreeCoconeIsColimit⟩
