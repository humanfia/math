import Mathlib
import ChallengeDeps
import Submission.Lib.CellAttachment
import Submission.Obl.dsol_m_acyclic_models_chain_comparison.ChainComparison

theorem Submission.dsol_m_acyclic_models_chain_comparison :
    ∀ K : CategoryTheory.Functor TopCat (CochainComplex LightCondAb ℤ),
      Submission.Lib.CellAttachment.CubeInvariant K →
      Nonempty (CategoryTheory.Iso
        (DerivedCategory.Q.obj (K.obj Submission.Lib.CellAttachment.point))
        ((DerivedCategory.singleFunctor LightCondAb 0).obj
          (LightCondensed.Solid.freeLightCondAbOfTop Submission.Lib.CellAttachment.point))) →
      ∃ b : CategoryTheory.NatTrans LightCondensed.Solid.singularChainsLightCondAbComplexFunctor K,
        QuasiIso (b.app Submission.Lib.CellAttachment.point) := by
  intro K hc ⟨e⟩
  exact Submission.Obl.dsol_m_acyclic_models_chain_comparison.acyclic_models_chain_comparison K hc e
