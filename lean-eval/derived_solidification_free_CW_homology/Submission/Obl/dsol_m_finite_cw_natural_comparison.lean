import Mathlib
import ChallengeDeps
import Submission.Obl.dsol_m_finite_cw_natural_comparison.GlueHelpers
import Submission.Obl.dsol_m_condensed_cell_attachment_exact
import Submission.Obl.dsol_m_functorial_excisive_complex_model
import Submission.Obl.dsol_m_acyclic_models_chain_comparison
import Submission.Obl.dsol_m_singular_cell_attachment_excision
import Submission.Obl.dsol_m_finite_cw_chain_comparison_principle
set_option linter.unusedVariables false

open scoped CategoryTheory

/-!
# `Submission.dsol_m_finite_cw_natural_comparison`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.dsol_m_finite_cw_natural_comparison`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/dsol_m_finite_cw_natural_comparison/`
belong to this obligation.
-/

theorem Submission.dsol_m_finite_cw_natural_comparison : ∀ (D : CategoryTheory.Functor LightCondensed.Solid.DLightCondAb LightCondensed.Solid.DSolid) (_adjD : CategoryTheory.Adjunction D LightCondensed.Solid.derivedInclusion), (∀ n : ℕ, CategoryTheory.IsIso ((CategoryTheory.Functor.comp LightCondensed.Solid.freeLightCondAbOfTopFunctor (CategoryTheory.Functor.comp (DerivedCategory.singleFunctor LightCondAb 0) D)).map (TopCat.ofHom (ContinuousMap.const (Fin n → Set.Icc (0 : ℝ) 1) (PUnit.unit : PUnit.{1}))))) → ∃ a : CategoryTheory.NatTrans LightCondensed.Solid.singularChainsLightCondAbCWDerivedFunctor (CategoryTheory.Functor.comp LightCondensed.Solid.CWTopCat.toTopCat (CategoryTheory.Functor.comp LightCondensed.Solid.freeLightCondAbOfTopFunctor (CategoryTheory.Functor.comp (DerivedCategory.singleFunctor LightCondAb 0) (CategoryTheory.Functor.comp D LightCondensed.Solid.derivedInclusion)))), (∀ (X : LightCondensed.Solid.CWTopCat) [c : Topology.CWComplex (Set.univ : Set X.obj)] [Topology.CWComplex.Finite (Set.univ : Set X.obj)], CategoryTheory.IsIso (a.app X)) := by
  intro D adjD hcubes
  obtain ⟨K, ⟨e⟩, hK, hEmpty⟩ :=
    Submission.dsol_m_functorial_excisive_complex_model D adjD
      Submission.dsol_m_condensed_cell_attachment_exact
  have hCubeK : Submission.Lib.CellAttachment.CubeInvariant K :=
    Submission.Obl.dsol_m_finite_cw_natural_comparison.cubeInvariant_of_model D K e hcubes
  obtain ⟨b, hPoint⟩ := Submission.dsol_m_acyclic_models_chain_comparison K hCubeK
    ⟨Submission.Obl.dsol_m_finite_cw_natural_comparison.modelPointIso D adjD K e⟩
  refine ⟨CategoryTheory.Functor.whiskerLeft LightCondensed.Solid.CWTopCat.toTopCat
    (CategoryTheory.Functor.whiskerRight b DerivedCategory.Q ≫ e.hom), ?_⟩
  intro X c hFinite
  have : QuasiIso (b.app X.obj) :=
    Submission.dsol_m_finite_cw_chain_comparison_principle K b
      Submission.dsol_m_singular_cell_attachment_excision hK hCubeK hEmpty hPoint X
  change CategoryTheory.IsIso (DerivedCategory.Q.map (b.app X.obj) ≫ e.hom.app X.obj)
  infer_instance
