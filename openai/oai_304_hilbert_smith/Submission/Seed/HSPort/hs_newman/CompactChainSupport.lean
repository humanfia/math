-- HS port (seed package oai_304_hilbert_smith, 2026-10-19). Source: our own LOT tree
-- hilbert_smith_padic_dimension_three, lib 73afa41051ce, obligation o001 `hs_newman` (accepted at 7a6a378dc46f),
-- file Submission/Obl/hs_newman/CompactChainSupport.lean. Proved there under the same toolchain and pins (Lean v4.35.0-rc3,
-- Mathlib 5e0c4e5, lean-pool e9d53e9c). Changes: names and module paths renamed
-- Submission.Obl.* -> Submission.Seed.HSPort.*, Submission.Seed.HilbertSmith ->
-- Submission.Seed.HSPort.HilbertSmith, Submission.<obligation> ->
-- Submission.Seed.HSPort.<obligation>; nothing else. Authors: the LOT sessions of that
-- tree (<team>); license: ours.
module

public import Submission.Seed.HSPort.hs_newman.RelativeChains
import all LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris

/-!
# Compact supports of singular chains
-/

public section

open Set Function Mathoverflow1973

namespace Submission.Seed.HSPort.hs_newman.Relative

variable {X : Type} [TopologicalSpace X]

/-- A finite singular chain supported in a subspace is already supported
in a compact subset of that subspace. -/
theorem chainSupport_exists_compact (U : Set X) (n : ℕ) (c : (chains X).X n)
    (hc : c ∈ chainSupport U n) :
    ∃ K : Set X, IsCompact K ∧ K ⊆ U ∧ c ∈ chainSupport K n := by
  have heq : ∀ V : Set X, chainSupport V n = SingularMayerVietoris.supportedChainSubmodule V n :=
    fun V => SingularMayerVietoris.subtypeInclusion_chain_range V n
  rw [heq, SingularMayerVietoris.supportedChainSubmodule] at hc
  induction hc using Submodule.span_induction with
  | mem c hc =>
    obtain ⟨σ, hσ, rfl⟩ := hc
    refine ⟨range σ, isCompact_range σ.continuous, hσ, ?_⟩
    rw [heq]
    exact SingularMayerVietoris.simplexChain_mem_supported _ n σ Subset.rfl
  | zero => exact ⟨∅, isCompact_empty, empty_subset U, (chainSupport ∅ n).zero_mem⟩
  | add c d hc hd ihc ihd =>
    obtain ⟨K, hK, hKU, hcK⟩ := ihc
    obtain ⟨L, hL, hLU, hdL⟩ := ihd
    exact ⟨K ∪ L, hK.union hL, union_subset hKU hLU,
      (chainSupport (K ∪ L) n).add_mem
        (chainSupport_mono subset_union_left n hcK) (chainSupport_mono subset_union_right n hdL)⟩
  | smul r c hc ih =>
    obtain ⟨K, hK, hKU, hcK⟩ := ih
    exact ⟨K, hK, hKU, (chainSupport K n).smul_mem r hcK⟩

/-- A chain supported away from a point vanishes on some neighborhood of
that point. -/
theorem chainSupport_avoids_neighborhood [T2Space X] (x : X) (n : ℕ)
    (c : (chains X).X n) (hc : c ∈ chainSupport ({x}ᶜ : Set X) n) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ c ∈ chainSupport Vᶜ n := by
  obtain ⟨K, hK, hKx, hcK⟩ := chainSupport_exists_compact ({x}ᶜ) n c hc
  refine ⟨Kᶜ, hK.isClosed.isOpen_compl, ?_, ?_⟩
  · intro hx
    exact hKx hx rfl
  · simpa only [compl_compl] using hcK

end Submission.Seed.HSPort.hs_newman.Relative
