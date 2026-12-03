-- HS port (seed package oai_304_hilbert_smith, 2026-10-19). Source: our own LOT tree
-- hilbert_smith_padic_dimension_three, lib 73afa41051ce, obligation o001 `hs_newman` (accepted at 7a6a378dc46f),
-- file Submission/Obl/hs_newman/RelativeChains.lean. Proved there under the same toolchain and pins (Lean v4.35.0-rc3,
-- Mathlib 5e0c4e5, lean-pool e9d53e9c). Changes: names and module paths renamed
-- Submission.Obl.* -> Submission.Seed.HSPort.*, Submission.Seed.HilbertSmith ->
-- Submission.Seed.HSPort.HilbertSmith, Submission.<obligation> ->
-- Submission.Seed.HSPort.<obligation>; nothing else. Authors: the LOT sessions of that
-- tree (<team>); license: ours.
module

/- Adapted from this tree’s o008/x0017 commit d9de6c9e23f4.
   Only the owned namespace and module path have been changed. -/

public import Submission.Seed.HSPort.hs_newman.Relative
import all LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris

/-!
# Representatives of relative singular chains

The categorical relative complex is identified, degree by degree, with the
ordinary quotient of chains by chains supported in the subspace. This gives
representatives and the exact criterion for a relative chain to vanish.
-/

public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits Mathoverflow1973
open Set Function

noncomputable section

namespace Submission.Seed.HSPort.hs_newman.Relative

variable {X : Type} [TopologicalSpace X]

/-- Chains supported in a subspace, expressed as the range of its inclusion. -/
@[expose] def chainSupport (U : Set X) (n : ℕ) : Submodule ℤ ((chains X).X n) :=
  LinearMap.range ((inclusion U).f n).hom

local instance chainQuotientModule (U : Set X) (n : ℕ) :
    Module ℤ ((chains X).X n ⧸ chainSupport U n) :=
  Submodule.Quotient.module _

/-- The quotient chain module with its quotient module structure. -/
@[expose] def chainQuotient (U : Set X) (n : ℕ) : ModuleCat ℤ :=
  ModuleCat.of ℤ ((chains X).X n ⧸ chainSupport U n)

/-- Evaluation of the relative chain cokernel is the quotient module. -/
def chainQuotientEquiv (U : Set X) (n : ℕ) :
    (complex U).X n ≃ₗ[ℤ] chainQuotient U n :=
  ((asIso (cokernelComparison (inclusion U)
      (HomologicalComplex.eval (ModuleCat ℤ) (ComplexShape.down ℕ) n))).symm ≪≫
    ModuleCat.cokernelIsoRangeQuotient ((inclusion U).f n)).toLinearEquiv

theorem chainQuotientEquiv_projection (U : Set X) (n : ℕ) (c : (chains X).X n) :
    chainQuotientEquiv U n (((projection U).f n).hom c) =
      (chainSupport U n).mkQ c := by
  let F := HomologicalComplex.eval (ModuleCat ℤ) (ComplexShape.down ℕ) n
  have h : F.map (cokernel.π (inclusion U)) ≫
      inv (cokernelComparison (inclusion U) F) ≫
        (ModuleCat.cokernelIsoRangeQuotient ((inclusion U).f n)).hom =
      ModuleCat.ofHom (chainSupport U n).mkQ := by
    rw [← π_comp_cokernelComparison, Category.assoc, IsIso.hom_inv_id_assoc]
    exact ModuleCat.cokernel_π_cokernelIsoRangeQuotient_hom ((inclusion U).f n)
  exact congrArg (fun f => f.hom c) h

/-- Every relative chain has an absolute chain representative. -/
theorem projection_surjective (U : Set X) (n : ℕ) :
    Surjective ((projection U).f n).hom := by
  intro a
  obtain ⟨c, hc⟩ := (chainSupport U n).mkQ_surjective (chainQuotientEquiv U n a)
  refine ⟨c, (chainQuotientEquiv U n).injective ?_⟩
  rw [chainQuotientEquiv_projection, hc]

/-- A chain vanishes in the relative quotient exactly when it is supported in
its subspace. -/
theorem projection_eq_zero_iff (U : Set X) (n : ℕ) (c : (chains X).X n) :
    ((projection U).f n).hom c = 0 ↔ c ∈ chainSupport U n := by
  rw [← (chainQuotientEquiv U n).map_eq_zero_iff, chainQuotientEquiv_projection]
  exact Submodule.Quotient.mk_eq_zero _

private theorem chainSupport_eq (U : Set X) (n : ℕ) :
    chainSupport U n = SingularMayerVietoris.supportedChainSubmodule U n :=
  SingularMayerVietoris.subtypeInclusion_chain_range U n

/-- Support is monotone in the subspace. -/
theorem chainSupport_mono {U V : Set X} (hUV : U ⊆ V) (n : ℕ) :
    chainSupport U n ≤ chainSupport V n := by
  rw [chainSupport_eq, chainSupport_eq]
  apply Submodule.span_mono
  rintro c ⟨σ, hσ, rfl⟩
  exact ⟨σ, hσ.trans hUV, rfl⟩

/-- A chain supported in two subspaces is supported in their intersection. -/
theorem chainSupport_inter (U V : Set X) (n : ℕ) :
    chainSupport (U ∩ V) n = chainSupport U n ⊓ chainSupport V n := by
  simp only [chainSupport_eq]
  exact (SingularMayerVietoris.supportedChainSubmodule_inf U V n).symm

end Submission.Seed.HSPort.hs_newman.Relative
