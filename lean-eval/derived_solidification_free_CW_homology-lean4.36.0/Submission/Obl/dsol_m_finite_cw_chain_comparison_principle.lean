import Mathlib
import ChallengeDeps
import Submission.Lib.CellAttachment
import Submission.Obl.dsol_m_finite_cw_chain_comparison_principle.BoundaryComparison
set_option linter.unusedVariables false

/-!
# `Submission.dsol_m_finite_cw_chain_comparison_principle`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.dsol_m_finite_cw_chain_comparison_principle`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/dsol_m_finite_cw_chain_comparison_principle/`
belong to this obligation.
-/

theorem Submission.dsol_m_finite_cw_chain_comparison_principle : ∀ (K : CategoryTheory.Functor TopCat (CochainComplex LightCondAb ℤ)) (b : CategoryTheory.NatTrans LightCondensed.Solid.singularChainsLightCondAbComplexFunctor K), Submission.Lib.CellAttachment.Excisive LightCondensed.Solid.singularChainsLightCondAbComplexFunctor → Submission.Lib.CellAttachment.Excisive K → Submission.Lib.CellAttachment.CubeInvariant K → CategoryTheory.Limits.IsZero (DerivedCategory.Q.obj (K.obj Submission.Lib.CellAttachment.empty)) → QuasiIso (b.app Submission.Lib.CellAttachment.point) → ∀ (X : LightCondensed.Solid.CWTopCat) [c : Topology.CWComplex (Set.univ : Set X.obj)] [Topology.CWComplex.Finite (Set.univ : Set X.obj)], QuasiIso (b.app X.obj) := by
  intro K b hS hK hc h₀ hp X c hf
  letI : T2Space X.obj := X.property.1
  apply Submission.Lib.CWCellInduction.finiteCW_induction (fun Y => QuasiIso (b.app Y))
    (Submission.Obl.dsol_m_finite_cw_chain_comparison_principle.quasiIso_empty K b h₀)
    (fun e h => Submission.Obl.dsol_m_finite_cw_chain_comparison_principle.quasiIso_app_of_iso
      b e h)
    (fun s hb => Submission.Obl.dsol_m_finite_cw_chain_comparison_principle.quasiIso_attachment
      b hS hK s
      (Submission.Obl.dsol_m_finite_cw_chain_comparison_principle.quasiIso_boundary
        K b hS hK hc h₀ hp s.dim)
      hb
      (Submission.Obl.dsol_m_finite_cw_chain_comparison_principle.quasiIso_disk K b hc hp s.dim))
    X.obj
