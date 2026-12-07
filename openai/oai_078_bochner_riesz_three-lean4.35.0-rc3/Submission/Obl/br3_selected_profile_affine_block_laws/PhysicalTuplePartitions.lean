/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/PhysicalTuplePartitions.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, current commit b8e8179.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/PhysicalTuplePartitions.lean. Written in this workspace by x0559 and the authors attributed below.
Original attributions retained below; relocated to o134 by x0483.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit 50d9ef21321ffbd83252e32dedb364ddc289bf54.
Source: Submission/Obl/br3_transport_of_cap_bounds/PhysicalTuplePartitions.lean.
Relocated into o080; all previous provenance comments retained.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalAlphabetLimits

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open Finset Filter Topology
open Submission.Lib.BR3Homogenization.CountablePartitions
open scoped Classical

abbrev PhysicalTupleAlphabet {Ω : Type*} [Fintype Ω] {n : ℕ}
    (ρ m : ℝ) (k : ℕ) (v : Fin k → ℝ) (L : Fin k → Fin 4 → ℝ)
    (time normal : Ω → ℝ) (particle : Ω → Fin n) (V A : Fin n → ℂ) :=
  (j : Fin k) → PhysicalGridAlphabet ρ m (v j) (L j) time normal particle V A

noncomputable def physicalTupleObservation {Ω : Type*} [Fintype Ω] {n : ℕ}
    (ρ m : ℝ) (k : ℕ) (v : Fin k → ℝ) (L : Fin k → Fin 4 → ℝ)
    (time normal : Ω → ℝ) (particle : Ω → Fin n) (V A : Fin n → ℂ) (ω : Ω) :
    PhysicalTupleAlphabet ρ m k v L time normal particle V A :=
  fun j => physicalGridObservation ρ m (v j) (L j) time normal particle V A ω

variable {Ω : ℕ → Type*} {Parent : ℕ → ℕ → Type*}
  [∀ l, Fintype (Ω l)] [∀ l, Nonempty (Ω l)] [∀ l j, Fintype (Parent l j)] {n : ℕ → ℕ}

/-- The countable homogeneous partition is constructed from the ACTUAL
physical observations, including arbitrary finite tuples at arbitrary
fixed real depths. Parents may include the original particle and any
other finite observation; their sizes are unrestricted. -/
theorem exists_physical_tuple_partition {ρ : ℕ → ℝ} {m : ℝ}
    (hρ : ∀ l, 0 < ρ l) (hρ1 : ∀ l, ρ l < 1) (hlim : Tendsto ρ atTop (𝓝 0))
    (p : ∀ l, Ω l → ℝ) (hp : ∀ l ω, 0 ≤ p l ω) (hp1 : ∀ l, ∑ ω, p l ω = 1)
    (time normal : ∀ l, Ω l → ℝ) (particle : ∀ l, Ω l → Fin (n l)) (V A : ∀ l, Fin (n l) → ℂ)
    (hnorm : ∀ l j, ‖V l j‖ ≤ 2 ∧ ‖A l j‖ ≤ 2)
    (htime : ∀ l ω, |time l ω| ≤ 1) (hnormal : ∀ l ω, |normal l ω| ≤ 1)
    (k : ℕ → ℕ) (v : ∀ j, Fin (k j) → ℝ) (L : ∀ j, Fin (k j) → Fin 4 → ℝ)
    (B : ℕ → ℝ) (hB : ∀ j, 0 ≤ B j)
    (hL : ∀ j i c, L j i c ≤ B j) (hv : ∀ j i, v j i ≤ B j) (hmv : ∀ j i, m * v j i ≤ B j)
    (X : ∀ l j, Ω l → Parent l j) :
    Nonempty (Partition (fun j => (k j : ℝ) * (6 * B j + 1)) ρ p X
      (fun l j => physicalTupleObservation (ρ l) m (k j) (v j) (L j)
        (time l) (normal l) (particle l) (V l) (A l))) := by
  have hcard (j : ℕ) : ∀ᶠ l in atTop,
      (Fintype.card (PhysicalTupleAlphabet (ρ l) m (k j) (v j) (L j)
        (time l) (normal l) (particle l) (V l) (A l)) : ℝ) ≤
      (ρ l) ^ (-((k j : ℝ) * (6 * B j + 1))) := by
    have h := finite_tuple_eventually_power_card_bound hρ (fun _ : Fin (k j) => 6 * B j + 1)
      (fun i => physicalGridAlphabet_eventually_power_bound hρ hρ1 hlim (hB j) (L j i)
        (hL j i) (hv j i) (hmv j i) time normal particle V A hnorm htime hnormal)
    simpa only [PhysicalTupleAlphabet, Fintype.card_pi, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul] using h
  exact exists_partition (fun j => (k j : ℝ) * (6 * B j + 1)) ρ
    (fun j => mul_nonneg (Nat.cast_nonneg _) (by linarith only [hB j]))
    p hp hp1 X
    (fun l j => physicalTupleObservation (ρ l) m (k j) (v j) (L j)
      (time l) (normal l) (particle l) (V l) (A l))
    hρ hρ1 hlim (Submission.Lib.BR3DepthProfiles.log_precision_tendsto hρ hlim) hcard

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
