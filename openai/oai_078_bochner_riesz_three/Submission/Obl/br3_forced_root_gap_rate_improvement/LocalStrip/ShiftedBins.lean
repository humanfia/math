/-
Adapted to one coordinate from this LOT tree, obligation o150, session x0547,
commit 54d5076, file
Submission/Obl/br3_critical_packet_forced_root_reduction/Cell/PreparedCellMass.lean.
That file attributes its original candidate-mass structure to our PreparedMass.lean.
-/
import Mathlib

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.LocalStrip

open scoped BigOperators Classical

/-- The unshifted index belongs to the literal two-element list given by
the shifted index. The translation need not be an integer mesh. -/
theorem floor_mem_of_shift {ρ x o : ℝ} (hρ : 0 < ρ) :
    ⌊x / ρ⌋ ∈ ({⌊(x + o) / ρ⌋ - ⌊o / ρ⌋ - 1, ⌊(x + o) / ρ⌋ - ⌊o / ρ⌋} : Finset ℤ) := by
  have h1 := Int.floor_le ((x + o) / ρ)
  have h2 := Int.lt_floor_add_one ((x + o) / ρ)
  have h3 := Int.floor_le (o / ρ)
  have h4 := Int.lt_floor_add_one (o / ρ)
  have h5 := Int.floor_le (x / ρ)
  have h6 := Int.lt_floor_add_one (x / ρ)
  have hsum : (x + o) / ρ = x / ρ + o / ρ := by rw [add_div]
  have hlo : ⌊(x + o) / ρ⌋ - ⌊o / ρ⌋ - 1 ≤ ⌊x / ρ⌋ := by
    have : ((⌊(x + o) / ρ⌋ - ⌊o / ρ⌋ - 1 : ℤ) : ℝ) < ((⌊x / ρ⌋ + 1 : ℤ) : ℝ) := by
      push_cast; linarith
    have := Int.cast_lt.mp this
    omega
  have hhi : ⌊x / ρ⌋ ≤ ⌊(x + o) / ρ⌋ - ⌊o / ρ⌋ := by
    have : ((⌊x / ρ⌋ : ℤ) : ℝ) < ((⌊(x + o) / ρ⌋ - ⌊o / ρ⌋ + 1 : ℤ) : ℝ) := by
      push_cast; linarith
    have := Int.cast_lt.mp this
    omega
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

/-- Translating the fine velocity grid changes its number of occupied
unshifted bins by at most a fixed factor two. -/
theorem card_image_unshifted_le {ι : Type*} (F : Finset ι) (x : ι → ℝ)
    (o ρ : ℝ) (hρ : 0 < ρ) :
    (F.image fun i => ⌊x i / ρ⌋).card ≤
      2 * (F.image fun i => ⌊(x i + o) / ρ⌋).card := by
  let B := F.image fun i => ⌊(x i + o) / ρ⌋
  let around : ℤ → Finset ℤ := fun b => {b - ⌊o / ρ⌋ - 1, b - ⌊o / ρ⌋}
  have hsub : (F.image fun i => ⌊x i / ρ⌋) ⊆ B.biUnion around := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_biUnion.mpr ⟨_, Finset.mem_image_of_mem _ hi, floor_mem_of_shift hρ⟩
  calc
    _ ≤ (B.biUnion around).card := Finset.card_le_card hsub
    _ ≤ ∑ b ∈ B, (around b).card := Finset.card_biUnion_le
    _ ≤ ∑ _b ∈ B, 2 := Finset.sum_le_sum fun b _ => Finset.card_le_two
    _ = 2 * B.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

end Submission.Obl.br3_forced_root_gap_rate_improvement.LocalStrip
