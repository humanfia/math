-- HS port (seed package oai_304_hilbert_smith, 2026-10-19). Source: our own LOT tree
-- hilbert_smith_padic_dimension_three, lib 73afa41051ce, that tree's own seed library (Submission.Seed.HilbertSmith, written 2026-10-14),
-- file Submission/Seed/HilbertSmith/Padic.lean. Proved there under the same toolchain and pins (Lean v4.35.0-rc3,
-- Mathlib 5e0c4e5, lean-pool e9d53e9c). Changes: names and module paths renamed
-- Submission.Obl.* -> Submission.Seed.HSPort.*, Submission.Seed.HilbertSmith ->
-- Submission.Seed.HSPort.HilbertSmith, Submission.<obligation> ->
-- Submission.Seed.HSPort.<obligation>; nothing else. Authors: the LOT sessions of that
-- tree (<team>); license: ours.
import Mathlib

/-!
# `p^k ℤ_p`: small subgroups of the p-adic integers and the action near `0`

Seed library for `hilbert_smith_padic_dimension_three` (written 2026-10-14 for this package).
The preset children C2 (`hs_wandering_point`) and C3 (`hs_localize`) speak about the elements
`(p : ℤ_[p]) ^ k * a`, i.e. about the open subgroups `p^k ℤ_p = Ideal.span {p ^ k}`. This file
collects the facts those proofs use over and over:

* `mem_span_pow_iff`: `x ∈ span {p^k} ↔ ∃ a, p^k * a = x`;
* `span_pow_mem_nhds_zero`, `exists_pow_forall_of_eventually`: the `p^k ℤ_p` form a basis of
  neighbourhoods of `0`, in the form "a property true near `0` holds on some `p^k ℤ_p`";
* `exists_pow_vadd_ne`: a faithful action moves some point by an element of `p^k ℤ_p`, for
  every `k`;
* `exists_pow_forall_vadd_mem`, `exists_pow_forall_dist_lt`: uniformity on compact sets of a
  continuous action -- for `k` large every element of `p^k ℤ_p` keeps a compact set inside a
  given open set, and moves it by less than `ε` in a metric space.
-/

namespace Submission.Seed.HSPort.HilbertSmith

open Filter Topology

variable {p : ℕ} [Fact p.Prime]

/-- `p^k ℤ_p` as a set of multiples. -/
theorem mem_span_pow_iff (k : ℕ) (x : ℤ_[p]) :
    x ∈ (Ideal.span {(p : ℤ_[p]) ^ k} : Ideal ℤ_[p]) ↔ ∃ a : ℤ_[p], (p : ℤ_[p]) ^ k * a = x := by
  rw [Ideal.mem_span_singleton']
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, mul_comm _ _⟩
  · rintro ⟨a, rfl⟩
    exact ⟨a, mul_comm _ _⟩

/-- The norm of an element of `p^k ℤ_p` is at most `p^(-k)`. -/
theorem norm_pow_mul_le (k : ℕ) (a : ℤ_[p]) :
    ‖(p : ℤ_[p]) ^ k * a‖ ≤ (p : ℝ) ^ (-(k : ℤ)) := by
  rw [norm_mul, PadicInt.norm_p_pow]
  have h0 : (0 : ℝ) ≤ (p : ℝ) ^ (-(k : ℤ)) := by positivity
  calc (p : ℝ) ^ (-(k : ℤ)) * ‖a‖ ≤ (p : ℝ) ^ (-(k : ℤ)) * 1 :=
        mul_le_mul_of_nonneg_left (PadicInt.norm_le_one a) h0
    _ = (p : ℝ) ^ (-(k : ℤ)) := mul_one _

/-- `p^k ℤ_p` is a neighbourhood of `0`. -/
theorem span_pow_mem_nhds_zero (k : ℕ) :
    ((Ideal.span {(p : ℤ_[p]) ^ k} : Ideal ℤ_[p]) : Set ℤ_[p]) ∈ 𝓝 (0 : ℤ_[p]) := by
  have hpos : (0 : ℝ) < (p : ℝ) ^ (-(k : ℤ)) := by
    have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    positivity
  refine Filter.mem_of_superset (Metric.closedBall_mem_nhds (0 : ℤ_[p]) hpos) ?_
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  exact (PadicInt.norm_le_pow_iff_mem_span_pow x k).1 hx

/-- The subgroups `p^k ℤ_p` are arbitrarily small: whatever holds near `0` holds on one of
them. -/
theorem exists_pow_forall_of_eventually {Q : ℤ_[p] → Prop} (h : ∀ᶠ a in 𝓝 (0 : ℤ_[p]), Q a) :
    ∃ k : ℕ, ∀ a : ℤ_[p], Q ((p : ℤ_[p]) ^ k * a) := by
  obtain ⟨ε, hε, hQ⟩ := Metric.eventually_nhds_iff.1 h
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have hlt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε hlt
  refine ⟨k, fun a => hQ ?_⟩
  rw [dist_zero_right]
  calc ‖(p : ℤ_[p]) ^ k * a‖ ≤ (p : ℝ) ^ (-(k : ℤ)) := norm_pow_mul_le k a
    _ = (p : ℝ)⁻¹ ^ k := by rw [zpow_neg, zpow_natCast, inv_pow]
    _ < ε := hk

/-- A faithful additive action of `ℤ_p` moves some point by an element of `p^k ℤ_p`, for every
`k` (already by `p^k` itself). -/
theorem exists_pow_vadd_ne {M : Type*} [AddAction ℤ_[p] M] [FaithfulVAdd ℤ_[p] M] (k : ℕ) :
    ∃ x : M, ∃ a : ℤ_[p], ((p : ℤ_[p]) ^ k * a) +ᵥ x ≠ x := by
  by_contra hne
  simp only [not_exists, ne_eq, not_not] at hne
  have hpk : (p : ℤ_[p]) ^ k ≠ 0 :=
    pow_ne_zero k (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  apply hpk
  apply FaithfulVAdd.eq_of_vadd_eq_vadd (P := M)
  intro x
  have := hne x 1
  rw [mul_one] at this
  rw [this, zero_vadd]

/-- Uniformity on compact sets: for `k` large, every element of `p^k ℤ_p` maps the compact set
`K` into the open set `U ⊇ K`. -/
theorem exists_pow_forall_vadd_mem {M : Type*} [TopologicalSpace M] [AddAction ℤ_[p] M]
    [ContinuousVAdd ℤ_[p] M] {K U : Set M} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ k : ℕ, ∀ a : ℤ_[p], ∀ x ∈ K, ((p : ℤ_[p]) ^ k * a) +ᵥ x ∈ U := by
  have h : ∀ᶠ a in 𝓝 (0 : ℤ_[p]), ∀ x ∈ K, a +ᵥ x ∈ U := by
    refine hK.eventually_forall_of_forall_eventually fun y hy => ?_
    have hc : Continuous fun z : ℤ_[p] × M => z.1 +ᵥ z.2 := continuous_vadd
    have hmem : (0 : ℤ_[p]) +ᵥ y ∈ U := by rw [zero_vadd]; exact hKU hy
    exact hc.continuousAt.preimage_mem_nhds (hU.mem_nhds hmem)
  exact exists_pow_forall_of_eventually h

/-- Uniformity on compact sets, metric form: for `k` large, every element of `p^k ℤ_p` moves
each point of the compact set `K` by less than `ε`. -/
theorem exists_pow_forall_dist_lt {M : Type*} [PseudoMetricSpace M] [AddAction ℤ_[p] M]
    [ContinuousVAdd ℤ_[p] M] {K : Set M} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, ∀ a : ℤ_[p], ∀ x ∈ K, dist (((p : ℤ_[p]) ^ k * a) +ᵥ x) x < ε := by
  have h : ∀ᶠ a in 𝓝 (0 : ℤ_[p]), ∀ x ∈ K, dist (a +ᵥ x) x < ε := by
    refine hK.eventually_forall_of_forall_eventually fun y _ => ?_
    have hc : Continuous fun z : ℤ_[p] × M => dist (z.1 +ᵥ z.2) z.2 :=
      continuous_dist.comp ((continuous_vadd).prodMk continuous_snd)
    have h0 : (fun z : ℤ_[p] × M => dist (z.1 +ᵥ z.2) z.2) ((0 : ℤ_[p]), y) < ε := by
      simp only [zero_vadd, dist_self]
      exact hε
    exact hc.continuousAt.eventually_lt continuousAt_const h0
  exact exists_pow_forall_of_eventually h

end Submission.Seed.HSPort.HilbertSmith
