-- Adapted from this LOT tree, obligation o150, session x0544, commit bae7eebb882e23c386e57fcf6615d29e5c91a9c4
-- Source: Submission/Obl/br3_critical_packet_forced_root_reduction/FiniteCut/MeshBins.lean
-- Earlier attributions retained. Existing owned modules are imported unchanged.

import Mathlib

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut

noncomputable def boundedMeshTag (H ξ x : ℝ) : Fin (⌈H / ξ⌉₊ + 1) :=
  ⟨min ⌈x / ξ⌉₊ ⌈H / ξ⌉₊, by omega⟩

/-- The same numerical value always receives the same mesh tag. -/
theorem boundedMeshTag_spec {x H ξ : ℝ} (hξ : 0 < ξ)
    (hx : 0 ≤ x) (hxH : x ≤ H) :
    ((boundedMeshTag H ξ x).val : ℝ) * ξ - ξ < x ∧
      x ≤ ((boundedMeshTag H ξ x).val : ℝ) * ξ := by
  have hj : ⌈x / ξ⌉₊ ≤ ⌈H / ξ⌉₊ :=
    Nat.ceil_mono (div_le_div_of_nonneg_right hxH hξ.le)
  change ((min ⌈x / ξ⌉₊ ⌈H / ξ⌉₊ : ℕ) : ℝ) * ξ - ξ < x ∧
    x ≤ ((min ⌈x / ξ⌉₊ ⌈H / ξ⌉₊ : ℕ) : ℝ) * ξ
  rw [min_eq_left hj]
  constructor
  · have h := Nat.ceil_lt_add_one (div_nonneg hx hξ.le)
    have hmul := mul_lt_mul_of_pos_right h hξ
    rw [add_mul, div_mul_cancel₀ _ hξ.ne', one_mul] at hmul
    linarith
  · exact (div_le_iff₀ hξ).mp (Nat.le_ceil (x / ξ))

/-- Round a bounded nonnegative quantity upward on a fixed mesh. -/
theorem exists_ceiling_mesh_bin {x H ξ : ℝ} (hξ : 0 < ξ)
    (hx : 0 ≤ x) (hxH : x ≤ H) :
    ∃ j : Fin (⌈H / ξ⌉₊ + 1), (j.val : ℝ) * ξ - ξ < x ∧
      x ≤ (j.val : ℝ) * ξ := by
  have hj : ⌈x / ξ⌉₊ ≤ ⌈H / ξ⌉₊ :=
    Nat.ceil_mono (div_le_div_of_nonneg_right hxH hξ.le)
  refine ⟨⟨⌈x / ξ⌉₊, by omega⟩, ?_, ?_⟩
  · have h := Nat.ceil_lt_add_one (div_nonneg hx hξ.le)
    have hmul := mul_lt_mul_of_pos_right h hξ
    rw [add_mul, div_mul_cancel₀ _ hξ.ne', one_mul] at hmul
    linarith
  · exact (div_le_iff₀ hξ).mp (Nat.le_ceil (x / ξ))

/-- The mass alphabet is fixed by logarithmic depth bounds, independently
of the number of coefficients and of their common energy scale. -/
theorem exists_log_mass_bins {I : Type*} (pop : Finset I) (mass : I → ℝ)
    {E ℓ ξ L U : ℝ} (hE : 0 < E) (hℓ : 0 < ℓ) (hξ : 0 < ξ)
    (hm : ∀ i ∈ pop, 0 < mass i)
    (hlo : ∀ i ∈ pop, Real.log E - L * ℓ ≤ Real.log (mass i))
    (hhi : ∀ i ∈ pop, Real.log (mass i) ≤ Real.log E + U * ℓ) :
    ∃ (tag : I → Fin (⌈(L + U) / ξ⌉₊ + 1))
      (bin : Fin (⌈(L + U) / ξ⌉₊ + 1) → ℝ),
      (∀ j, 0 < bin j) ∧ ∀ i ∈ pop,
        bin (tag i) * Real.exp (-(ξ * ℓ)) < mass i ∧ mass i ≤ bin (tag i) := by
  classical
  let bin : Fin (⌈(L + U) / ξ⌉₊ + 1) → ℝ :=
    fun j => E * Real.exp (((j.val : ℝ) * ξ - L) * ℓ)
  have hex (i : I) : ∃ j : Fin (⌈(L + U) / ξ⌉₊ + 1), i ∈ pop →
      bin j * Real.exp (-(ξ * ℓ)) < mass i ∧ mass i ≤ bin j := by
    by_cases hi : i ∈ pop
    · have hx : 0 ≤ (Real.log (mass i) - Real.log E) / ℓ + L := by
        have hh := hlo i hi
        have := (le_div_iff₀ hℓ).mpr (show -L * ℓ ≤ Real.log (mass i) - Real.log E by linarith)
        linarith
      have hxH : (Real.log (mass i) - Real.log E) / ℓ + L ≤ L + U := by
        have hh := hhi i hi
        have := (div_le_iff₀ hℓ).mpr (show Real.log (mass i) - Real.log E ≤ U * ℓ by linarith)
        linarith
      obtain ⟨j, hjlo, hjhi⟩ := exists_ceiling_mesh_bin hξ hx hxH
      refine ⟨j, fun _ => ⟨?_, ?_⟩⟩
      · have hmul := mul_lt_mul_of_pos_right hjlo hℓ
        have hlog : Real.log E + (((j.val : ℝ) * ξ - L) * ℓ) - ξ * ℓ <
            Real.log (mass i) := by
          rw [add_mul, div_mul_cancel₀ _ hℓ.ne'] at hmul
          linarith
        rw [show bin j * Real.exp (-(ξ * ℓ)) =
          Real.exp (Real.log E + (((j.val : ℝ) * ξ - L) * ℓ) - ξ * ℓ) by
            dsimp [bin]
            rw [Real.exp_sub, Real.exp_add, Real.exp_log hE, Real.exp_neg]
            ring]
        exact (Real.exp_lt_exp.mpr hlog).trans_eq (Real.exp_log (hm i hi))
      · have hmul := mul_le_mul_of_nonneg_right hjhi hℓ.le
        have hlog : Real.log (mass i) ≤
            Real.log E + (((j.val : ℝ) * ξ - L) * ℓ) := by
          rw [add_mul, div_mul_cancel₀ _ hℓ.ne'] at hmul
          linarith
        calc
          _ = Real.exp (Real.log (mass i)) := (Real.exp_log (hm i hi)).symm
          _ ≤ Real.exp (Real.log E + (((j.val : ℝ) * ξ - L) * ℓ)) := Real.exp_le_exp.mpr hlog
          _ = bin j := by rw [Real.exp_add, Real.exp_log hE]
    · exact ⟨⟨0, by omega⟩, fun h => (hi h).elim⟩
  choose tag htag using hex
  exact ⟨tag, bin, fun j => mul_pos hE (Real.exp_pos _), htag⟩

end Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut
