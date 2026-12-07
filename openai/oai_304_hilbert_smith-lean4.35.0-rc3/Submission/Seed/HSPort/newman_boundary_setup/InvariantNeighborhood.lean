-- HS port (seed package oai_304_hilbert_smith, 2026-10-19). Source: our own LOT tree
-- hilbert_smith_padic_dimension_three, lib 73afa41051ce, obligation o009 `newman_boundary_setup` (accepted at 7765fbf302ed),
-- file Submission/Obl/newman_boundary_setup/InvariantNeighborhood.lean. Proved there under the same toolchain and pins (Lean v4.35.0-rc3,
-- Mathlib 5e0c4e5, lean-pool e9d53e9c). Changes: names and module paths renamed
-- Submission.Obl.* -> Submission.Seed.HSPort.*, Submission.Seed.HilbertSmith ->
-- Submission.Seed.HSPort.HilbertSmith, Submission.<obligation> ->
-- Submission.Seed.HSPort.<obligation>; nothing else. Authors: the LOT sessions of that
-- tree (<team>); license: ours.
import Mathlib

open Set Topology

namespace Submission.Seed.HSPort.newman_boundary_setup

theorem homeomorph_pow_apply {X : Type*} [TopologicalSpace X]
    (g : X ≃ₜ X) (i : ℕ) (x : X) : (g ^ i) x = (g : X → X)^[i] x := by
  induction i with
  | zero => rfl
  | succ i hi =>
    rw [pow_succ', Homeomorph.mul_apply, hi, Function.iterate_succ_apply']

/-- A finite-order homeomorphism has an invariant, relatively compact connected
open neighborhood of any fixed point in a locally connected locally compact space. -/
theorem invariant_neighborhood {X : Type*} [TopologicalSpace X] [T2Space X]
    [WeaklyLocallyCompactSpace X] [LocallyConnectedSpace X]
    (g : X ≃ₜ X) (n : ℕ) (hn : 0 < n) (hperiod : (g : X → X)^[n] = id)
    (b : X) (hb : g b = b) :
    ∃ W : Set X, IsOpen W ∧ IsConnected W ∧ IsCompact (closure W) ∧
      g '' W = W ∧ b ∈ W := by
  classical
  obtain ⟨K, hK, hbK⟩ := exists_compact_mem_nhds b
  obtain ⟨B, ⟨hB, hbB, hBc⟩, hBK⟩ :=
    (LocallyConnectedSpace.open_connected_basis b).mem_iff.mp hbK
  let W : Set X := ⋃ i : Fin n, (g ^ (i : ℕ)) '' B
  have hbase : B ⊆ W := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨0, hn⟩, x, hx, by simp⟩
  have hbW : b ∈ W := hbase hbB
  have hopen : IsOpen W := isOpen_iUnion fun i => (g ^ (i : ℕ)).isOpenMap _ hB
  have hconn : IsConnected W := by
    refine ⟨⟨b, hbW⟩, isPreconnected_iUnion ⟨b, ?_⟩ ?_⟩
    · apply mem_iInter.mpr
      intro i
      exact ⟨b, hbB, by rw [homeomorph_pow_apply, Function.iterate_fixed hb]⟩
    · intro i
      exact (hBc.image _ (g ^ (i : ℕ)).continuous.continuousOn).isPreconnected
  have hcompact : IsCompact (closure W) := by
    have hbig : IsCompact (⋃ i : Fin n, (g ^ (i : ℕ)) '' K) :=
      isCompact_iUnion fun i => hK.image (g ^ (i : ℕ)).continuous
    apply hbig.of_isClosed_subset isClosed_closure
    apply closure_minimal _ hbig.isClosed
    exact iUnion_mono fun _ => image_mono hBK
  have hmaps : MapsTo g W W := by
    rintro x hx
    obtain ⟨i, u, hu, rfl⟩ := mem_iUnion.mp hx
    by_cases hi : (i : ℕ) + 1 < n
    · apply mem_iUnion.mpr
      refine ⟨⟨i + 1, hi⟩, u, hu, ?_⟩
      simp only [pow_succ', Homeomorph.mul_apply]
    · have hin : (i : ℕ) + 1 = n := by omega
      have heq : g ((g ^ (i : ℕ)) u) = u := by
        rw [homeomorph_pow_apply,
          ← Function.iterate_succ_apply' (g : X → X), Nat.succ_eq_add_one, hin, hperiod]
        rfl
      rw [heq]
      exact hbase hu
  have hinv : g '' W = W := by
    apply subset_antisymm hmaps.image_subset
    intro x hx
    have hit : ∀ i : ℕ, (g : X → X)^[i] x ∈ W := by
      intro i
      induction i with
      | zero => exact hx
      | succ i hi =>
        rw [Function.iterate_succ_apply']
        exact hmaps hi
    refine ⟨(g : X → X)^[n - 1] x, hit _, ?_⟩
    rw [← Function.iterate_succ_apply' (g : X → X), Nat.succ_eq_add_one,
      Nat.sub_add_cancel hn, hperiod]
    rfl
  exact ⟨W, hopen, hconn, hcompact, hinv, hbW⟩

end Submission.Seed.HSPort.newman_boundary_setup
