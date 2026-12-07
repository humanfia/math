/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/PhysicalAlphabetLimits.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, current commit b8e8179.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/PhysicalAlphabetLimits.lean. Written in this workspace by x0559 and the authors attributed below.
Original attributions retained below; relocated to o134 by x0483.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit 50d9ef21321ffbd83252e32dedb364ddc289bf54.
Source: Submission/Obl/br3_transport_of_cap_bounds/PhysicalAlphabetLimits.lean.
Relocated into o080; all previous provenance comments retained.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalObservationAlphabet
import Submission.Lib.BR3Homogenization.CountableHomogenization
import Submission.Lib.BR3DepthProfiles.PrecisionDiagonal

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open Finset Filter Topology
open scoped Classical

variable {Ω : ℕ → Type*} [∀ l, Fintype (Ω l)] [∀ l, Nonempty (Ω l)] {n : ℕ → ℕ}

/-- A fixed real-depth physical observation has power-bounded alphabet
at all sufficiently small precisions. The constant is independent of
the original particle and sample sizes. -/
theorem physicalGridAlphabet_eventually_power_bound {ρ : ℕ → ℝ} {m v B : ℝ}
    (hρ : ∀ l, 0 < ρ l) (hρ1 : ∀ l, ρ l < 1) (hlim : Tendsto ρ atTop (𝓝 0))
    (hB : 0 ≤ B) (L : Fin 4 → ℝ) (hL : ∀ k, L k ≤ B) (hv : v ≤ B) (hmv : m * v ≤ B)
    (time normal : ∀ l, Ω l → ℝ) (particle : ∀ l, Ω l → Fin (n l)) (V A : ∀ l, Fin (n l) → ℂ)
    (hnorm : ∀ l j, ‖V l j‖ ≤ 2 ∧ ‖A l j‖ ≤ 2)
    (htime : ∀ l ω, |time l ω| ≤ 1) (hnormal : ∀ l ω, |normal l ω| ≤ 1) :
    ∀ᶠ l in atTop,
      (Fintype.card (PhysicalGridAlphabet (ρ l) m v L (time l) (normal l) (particle l) (V l) (A l)) : ℝ) ≤
        (ρ l) ^ (-(6 * B + 1)) := by
  have he := (Submission.Lib.BR3DepthProfiles.log_precision_tendsto hρ hlim).eventually
    (eventually_ge_atTop (6 * Real.log 2 + 4 * Real.log 17 + 2 * Real.log 3))
  filter_upwards [he] with l hl
  have hcap := physicalGridAlphabet_log_card_bound (hρ l) (hρ1 l) hB L hL hv hmv
    (time l) (normal l) (particle l) (V l) (A l) (hnorm l) (htime l) (hnormal l)
  haveI : Nonempty (PhysicalGridAlphabet (ρ l) m v L (time l) (normal l) (particle l) (V l) (A l)) :=
    ⟨physicalGridObservation (ρ l) m v L (time l) (normal l) (particle l) (V l) (A l)
      (Classical.choice inferInstance)⟩
  have hcard : (0 : ℝ) < Fintype.card (PhysicalGridAlphabet (ρ l) m v L (time l) (normal l)
      (particle l) (V l) (A l)) := Nat.cast_pos.mpr Fintype.card_pos
  apply (Real.log_le_log_iff hcard (Real.rpow_pos_of_pos (hρ l) _)).mp
  have hlog : Real.log ((ρ l) ^ (-(6 * B + 1))) = (6 * B + 1) * Real.log (1 / ρ l) := by
    rw [Real.log_rpow (hρ l), one_div, Real.log_inv]
    ring
  rw [hlog]
  linarith only [hcap, hl]

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open Finset Filter Topology
open scoped Classical

/-- Arbitrary finite tuples inherit their components' actual alphabet
capacity. Conditional versions can use any finite parent alphabet. -/
theorem finite_tuple_eventually_power_card_bound {I : Type*} [Fintype I]
    {Child : ℕ → I → Type*} [∀ l j, Fintype (Child l j)] {ρ : ℕ → ℝ}
    (hρ : ∀ l, 0 < ρ l) (A : I → ℝ)
    (hcard : ∀ j, ∀ᶠ l in atTop, (Fintype.card (Child l j) : ℝ) ≤ (ρ l) ^ (-A j)) :
    ∀ᶠ l in atTop, (Fintype.card ((j : I) → Child l j) : ℝ) ≤ (ρ l) ^ (-(∑ j, A j)) := by
  classical
  filter_upwards [eventually_all.mpr hcard] with l hl
  rw [Fintype.card_pi, Nat.cast_prod]
  calc
    _ ≤ ∏ j, (ρ l) ^ (-A j) := Finset.prod_le_prod₀ (fun j _ => Nat.cast_nonneg _) (fun j _ => hl j)
    _ = _ := by simpa only [sum_neg_distrib] using (Real.rpow_sum_of_pos (hρ l) (fun j => -A j) univ).symm

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
