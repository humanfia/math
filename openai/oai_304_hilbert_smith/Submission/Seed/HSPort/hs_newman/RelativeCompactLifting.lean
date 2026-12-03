-- HS port (seed package oai_304_hilbert_smith, 2026-10-19). Source: our own LOT tree
-- hilbert_smith_padic_dimension_three, lib 73afa41051ce, obligation o001 `hs_newman` (accepted at 7a6a378dc46f),
-- file Submission/Obl/hs_newman/RelativeCompactLifting.lean. Proved there under the same toolchain and pins (Lean v4.35.0-rc3,
-- Mathlib 5e0c4e5, lean-pool e9d53e9c). Changes: names and module paths renamed
-- Submission.Obl.* -> Submission.Seed.HSPort.*, Submission.Seed.HilbertSmith ->
-- Submission.Seed.HSPort.HilbertSmith, Submission.<obligation> ->
-- Submission.Seed.HSPort.<obligation>; nothing else. Authors: the LOT sessions of that
-- tree (<team>); license: ours.
module

public import Submission.Seed.HSPort.hs_newman.RelativeLocalVanishing
import all LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris

/-!
# Compact witnesses for lifting relative classes

A representative's boundary is a finite chain in the relative subspace.
Its compact support is enough to lift the class through any smaller relative
subspace containing that support.
-/

public section

set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory Set Function Mathoverflow1973 SingularMayerVietoris

namespace Submission.Seed.HSPort.hs_newman.Relative

variable {X : Type} [TopologicalSpace X]

lemma projection_d_apply (U : Set X) (i j : ℕ) (c : (chains X).X i) :
    ((projection U).f j).hom (((chains X).d i j).hom c) =
      ((complex U).d i j).hom (((projection U).f i).hom c) :=
  (congrArg (fun F : (chains X).X i ⟶ (complex U).X j => F.hom c)
    ((projection U).comm i j)).symm

/-- Every relative class lifts through every smaller relative subspace
containing one fixed compact subset. -/
theorem exists_compact_relative_lifting (U : Set X) (n : ℕ) (a : homology U n) :
    ∃ T : Set X, IsCompact T ∧ T ⊆ U ∧
      ∀ (U' : Set X) (h : U' ⊆ U), T ⊆ U' → ∃ a' : homology U' n,
        homologyMap (ContinuousMap.id X) U' U h n a' = a := by
  obtain ⟨c, rfl⟩ := ModuleHomology.cycleClass_surjective (complex U) n a
  obtain ⟨c₀, hc₀⟩ := projection_surjective U n c.val
  have hdc : ((chains X).d n (n - 1)).hom c₀ ∈ chainSupport U (n - 1) := by
    apply (projection_eq_zero_iff U (n - 1) _).mp
    rw [projection_d_apply, hc₀]
    exact ModuleHomology.cycle_condition (complex U) n c
  obtain ⟨T, hT, hTU, hdcT⟩ := chainSupport_exists_compact U (n - 1) _ hdc
  refine ⟨T, hT, hTU, ?_⟩
  intro U' hU' hTU'
  have hcycle : ((complex U').d n (n - 1)).hom (((projection U').f n).hom c₀) = 0 := by
    rw [← projection_d_apply]
    exact (projection_eq_zero_iff U' (n - 1) _).mpr (chainSupport_mono hTU' (n - 1) hdcT)
  let c' := ModuleHomology.mkCycle (complex U') n (((projection U').f n).hom c₀) hcycle
  refine ⟨ModuleHomology.cycleClass (complex U') n c', ?_⟩
  change (HomologicalComplex.homologyMap (map (ContinuousMap.id X) U' U hU') n).hom _ = _
  rw [ModuleHomology.homologyMap_cycleClass]
  congr 1
  apply Subtype.ext
  rw [ModuleHomology.mapCycles_val]
  change ((map (ContinuousMap.id X) U' U hU').f n).hom (((projection U').f n).hom c₀) = c.val
  rw [map_projection_id_apply, hc₀]

lemma chainSupport_univ (n : ℕ) : chainSupport (univ : Set X) n = ⊤ := by
  rw [show chainSupport (univ : Set X) n = supportedChainSubmodule (univ : Set X) n from
    subtypeInclusion_chain_range univ n]
  unfold supportedChainSubmodule
  simpa only [subset_univ, setOf_true, image_univ] using FirstHurewicz.simplexChain_span X n

/-- The relative chain complex of a space relative to itself is zero. -/
theorem relative_chain_univ_eq_zero (n : ℕ) (c : (complex (univ : Set X)).X n) : c = 0 := by
  obtain ⟨c₀, rfl⟩ := projection_surjective (univ : Set X) n c
  apply (projection_eq_zero_iff univ n c₀).mpr
  rw [chainSupport_univ]
  trivial

/-- A space relative to itself has zero homology in every degree. -/
theorem homology_univ_subsingleton (n : ℕ) : Subsingleton (homology (univ : Set X) n) := by
  have hzero : ∀ a : homology (univ : Set X) n, a = 0 := by
    intro a
    obtain ⟨c, rfl⟩ := ModuleHomology.cycleClass_surjective (complex (univ : Set X)) n a
    have hc : c = 0 := Subtype.ext (relative_chain_univ_eq_zero n c.val)
    rw [hc, map_zero]
  exact ⟨fun a b => (hzero a).trans (hzero b).symm⟩

end Submission.Seed.HSPort.hs_newman.Relative
