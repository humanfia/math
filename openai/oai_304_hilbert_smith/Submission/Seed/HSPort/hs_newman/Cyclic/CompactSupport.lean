-- HS port (seed package oai_304_hilbert_smith, 2026-10-19). Source: our own LOT tree
-- hilbert_smith_padic_dimension_three, lib 73afa41051ce, obligation o001 `hs_newman` (accepted at 7a6a378dc46f),
-- file Submission/Obl/hs_newman/Cyclic/CompactSupport.lean. Proved there under the same toolchain and pins (Lean v4.35.0-rc3,
-- Mathlib 5e0c4e5, lean-pool e9d53e9c). Changes: names and module paths renamed
-- Submission.Obl.* -> Submission.Seed.HSPort.*, Submission.Seed.HilbertSmith ->
-- Submission.Seed.HSPort.HilbertSmith, Submission.<obligation> ->
-- Submission.Seed.HSPort.<obligation>; nothing else. Authors: the LOT sessions of that
-- tree (<team>); license: ours.
module

/- Adapted from this tree’s root branch, commit b89cee2, CompactSupport.lean.
   Namespace/import paths are changed; legacy files use public module exports. -/

public import Submission.Seed.HSPort.hs_newman.Cyclic.Restrict
public import Submission.Seed.HSPort.hs_newman.Cyclic.Chains
import all LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris

/-!
# Compact support of relative classes

A class of `H_n(X, U)` is represented by a chain whose boundary is a finite combination of
singular simplices in `U`; the union of their images is a compact subset `T ⊆ U`, and the class
comes from `H_n(X, U')` for every `U'` with `T ⊆ U' ⊆ U`.

(Root session x0003, for o008.)
-/

public section

set_option autoImplicit false

open CategoryTheory Set Function

noncomputable section

namespace Submission.Seed.HSPort.hs_newman.Cyclic.Relative

variable {X : Type} [TopologicalSpace X]

open Mathoverflow1973 in
private theorem chainSupport_eq_supportedChains (U : Set X) (n : ℕ) :
    chainSupport U n = SingularMayerVietoris.supportedChainSubmodule U n :=
  SingularMayerVietoris.subtypeInclusion_chain_range U n

open Mathoverflow1973 in
/-- A chain supported in `U` is a finite combination of simplices in `U`; it is supported in
every subspace containing the union of their images, a compact subset of `U`. -/
private theorem exists_compact_of_mem_chainSupport (U : Set X) (m : ℕ) (b : (chains X).X m)
    (hb : b ∈ chainSupport U m) :
    ∃ T : Set X, IsCompact T ∧ T ⊆ U ∧ ∀ U' : Set X, T ⊆ U' → b ∈ chainSupport U' m := by
  classical
  rw [chainSupport_eq_supportedChains, SingularMayerVietoris.supportedChainSubmodule,
    FirstHurewicz.mem_simplex_span_iff] at hb
  refine ⟨⋃ σ ∈ (FirstHurewicz.chainsEquivFinsupp X m b).support, range σ, ?_, ?_, ?_⟩
  · exact Finset.isCompact_biUnion _ fun σ _ => isCompact_range σ.continuous
  · exact iUnion₂_subset fun σ hσ => hb hσ
  · intro U' hT
    rw [chainSupport_eq_supportedChains, SingularMayerVietoris.supportedChainSubmodule,
      FirstHurewicz.mem_simplex_span_iff]
    intro σ hσ x hx
    exact hT (mem_iUnion₂.mpr ⟨σ, hσ, hx⟩)

/-- **Compact support.** Every relative class of `(X, U)` lifts to `(X, U')` for every `U' ⊆ U`
containing a fixed compact subset `T` of `U`. -/
theorem exists_compact_support (U : Set X) (n : ℕ) (a : homology U n) :
    ∃ T : Set X, IsCompact T ∧ T ⊆ U ∧
      ∀ (U' : Set X) (h : U' ⊆ U), T ⊆ U' → ∃ a' : homology U' n, res h n a' = a := by
  -- `a` is the class of a relative cycle `z`, represented by an absolute chain `c`
  obtain ⟨z, rfl⟩ :=
    Mathoverflow1973.SingularMayerVietoris.ModuleHomology.cycleClass_surjective (complex U) n a
  obtain ⟨c, hc⟩ := projection_surjective U n z.1
  -- the boundary of `c` is supported in `U`
  have hb : ((chains X).d n (n - 1)).hom c ∈ chainSupport U (n - 1) := by
    rw [← projection_eq_zero_iff]
    have := congrArg (fun g => g.hom c) ((projection U).comm n (n - 1))
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at this
    rw [← this, hc]
    exact Mathoverflow1973.SingularMayerVietoris.ModuleHomology.cycle_condition (complex U) n z
  obtain ⟨T, hTc, hTU, hT⟩ := exists_compact_of_mem_chainSupport U (n - 1) _ hb
  refine ⟨T, hTc, hTU, fun U' h hTU' => ?_⟩
  -- so `c` is a relative cycle of `(X, U')` too
  have hcyc : ((complex U').d n (n - 1)).hom (((projection U').f n).hom c) = 0 := by
    have := congrArg (fun g => g.hom c) ((projection U').comm n (n - 1))
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at this
    rw [this, projection_eq_zero_iff]
    exact hT U' hTU'
  refine ⟨Mathoverflow1973.SingularMayerVietoris.ModuleHomology.cycleClass (complex U') n
    (Mathoverflow1973.SingularMayerVietoris.ModuleHomology.mkCycle (complex U') n _ hcyc), ?_⟩
  -- and its class restricts to the class of `z`
  change (HomologicalComplex.homologyMap (map (ContinuousMap.id X) U' U _) n).hom _ = _
  rw [Mathoverflow1973.SingularMayerVietoris.ModuleHomology.homologyMap_cycleClass]
  congr 1
  apply Subtype.ext
  rw [Mathoverflow1973.SingularMayerVietoris.ModuleHomology.mapCycles_val]
  change ((map (ContinuousMap.id X) U' U _).f n).hom (((projection U').f n).hom c) = z.1
  have := congrArg (fun g => (g.f n).hom c)
    (projection_map (ContinuousMap.id X) U' U (fun _ hx => h hx))
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply] at this
  rw [this, chainMap_id]
  simpa using hc

end Submission.Seed.HSPort.hs_newman.Cyclic.Relative
