import Mathlib
import ChallengeDeps
import Submission.Lib.MonopoleVortices
import Submission.Obl.Weinstein__invariantConcentrationSet.Packing

/-! # The invariant concentration set -/

open Filter Set
open scoped Topology

namespace Submission.Obl.Weinstein__invariantConcentrationSet

/-- Short-time invariance at every point of a closed set gives invariance for
all real times by connectedness of each trajectory's time domain. -/
theorem invariant_of_local {M : Type*} [TopologicalSpace M] {φ : Flow ℝ M} {Z : Set M}
    (hZ : IsClosed Z) (hloc : ∀ y ∈ Z, ∀ᶠ u in 𝓝 (0 : ℝ), φ u y ∈ Z) :
    ∀ t x, x ∈ Z → φ t x ∈ Z := by
  intro t x hx
  let T := {s : ℝ | φ s x ∈ Z}
  have hT : IsClopen T := by
    constructor
    · exact hZ.preimage (φ.continuous continuous_id continuous_const)
    · apply isOpen_iff_mem_nhds.mpr
      intro s hs
      have hsub : Tendsto (fun u : ℝ => u - s) (𝓝 s) (𝓝 0) := by
        have hcts : Continuous (fun u : ℝ => u - s) := by fun_prop
        simpa using (hcts.continuousAt (x := s)).tendsto
      filter_upwards [hsub.eventually (hloc (φ s x) hs)] with u hu
      change φ u x ∈ Z
      simpa only [← φ.map_add, sub_add_cancel] using hu
  have hne : T.Nonempty := ⟨0, by simpa [T] using hx⟩
  exact (hT.eq_univ hne).superset (mem_univ t)

end Submission.Obl.Weinstein__invariantConcentrationSet

open Submission.Obl.Weinstein__invariantConcentrationSet

theorem Submission.Weinstein.invariantConcentrationSet : ∀ (M : Type*) [TopologicalSpace M] [TopologicalSpace.MetrizableSpace M] [CompactSpace M] (φ : Flow ℝ M) (m : ℕ → M → ℝ), (∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ, ∃ x : M, m n x ≤ 1 - δ) → (∀ x : M, ∃ (τ : ℝ) (f : ℕ → Submission.Lib.MonopoleVortices.BoxSpace → ℂ), 0 < τ ∧ Submission.Lib.MonopoleVortices.Represents φ m x τ f ∧ Submission.Lib.MonopoleVortices.TimeControl f ∧ Submission.Lib.MonopoleVortices.DiskControl (fun n z => f n (0, z))) → ∃ Z : Set M, Z.Nonempty ∧ IsCompact Z ∧ (∀ (t : ℝ) (x : M), x ∈ Z → φ t x ∈ Z) ∧ ∀ y ∈ Z, ∃ U ∈ nhds y, ∃ L : ℝ, ∀ p ∈ U, p ∈ Z → ∃ s ∈ Set.Icc (-L) L, φ s y = p := by
  classical
  intro M _ _ _ φ m hdeficit hcharts
  have boxes (x : M) : Nonempty (FlowBox φ m x) := by
    obtain ⟨τ, f, hτ, ⟨e, hsrc, hcenter, hflow, hmod⟩, ht, hd⟩ := hcharts x
    exact ⟨⟨τ, hτ, f, e, hsrc, hcenter, hflow, hmod, ht, hd⟩⟩
  obtain ⟨δ, hδ, hp⟩ := hdeficit
  choose p hp using hp
  obtain ⟨x₀, k, hk, hlim⟩ := CompactSpace.tendsto_subseq p
  let l : Filter ℕ := map k atTop
  have hl : l ≤ atTop := hk.tendsto_atTop
  have hinit : x₀ ∈ concentrationSet l m (1 - δ) := by
    intro U hU
    apply eventually_map.mpr
    filter_upwards [hlim hU] with j hj
    exact ⟨p (k j), hj, hp (k j)⟩
  have hx₀ := ((boxes x₀).some.propagate hl (sub_lt_self 1 hδ) hinit).self_of_nhds
  have hclosed := isClosed_concentrationSet l m 0
  have hinv := invariant_of_local hclosed
    (fun x hx => (boxes x).some.propagate hl (by norm_num) hx)
  exact ⟨concentrationSet l m 0, ⟨x₀, by simpa only [Flow.map_zero_apply] using hx₀⟩,
    hclosed.isCompact, hinv, fun y _ => (boxes y).some.bounded_segment hl hinv⟩
