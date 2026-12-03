/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/DensePhysicalApprox.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.DensePhysicalTests
import Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalTupleRecovery

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open Finset Filter Topology
open scoped Classical

noncomputable def denseApproxWidth (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)

theorem denseApproxWidth_pos (k : ℕ) : 0 < denseApproxWidth k := by
  unfold denseApproxWidth
  positivity

theorem denseApproxWidth_tendsto : Tendsto denseApproxWidth atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

variable {m : ℝ} (D : ℕ → {z : Fin 5 → ℝ // z ∈ matchedProfileDomain m}) (hD : DenseRange D)

/-- Fix the dense approximation independently of every probability law. -/
noncomputable def densePointApprox (q : {z : Fin 5 → ℝ // z ∈ matchedProfileDomain m}) (k : ℕ) : ℕ :=
  Classical.choose (hD.exists_dist_lt q (denseApproxWidth_pos k))

theorem densePointApprox_dist (q : {z : Fin 5 → ℝ // z ∈ matchedProfileDomain m}) (k : ℕ) :
    dist q.val (D (densePointApprox D hD q k)).val < denseApproxWidth k :=
  Classical.choose_spec (hD.exists_dist_lt q (denseApproxWidth_pos k))

noncomputable def denseTupleApprox {k : ℕ}
    (Q : Fin k → {z : Fin 5 → ℝ // z ∈ matchedProfileDomain m}) (l : ℕ) : Fin k → ℕ :=
  fun j => densePointApprox D hD (Q j) l

theorem denseTupleApprox_sum_dist {k : ℕ}
    (Q : Fin k → {z : Fin 5 → ℝ // z ∈ matchedProfileDomain m}) (l : ℕ) :
    (∑ j, dist (Q j).val (D (denseTupleApprox D hD Q l j)).val) ≤ (k : ℝ) * denseApproxWidth l := by
  calc
    _ ≤ ∑ _j : Fin k, denseApproxWidth l := sum_le_sum fun j _ => (densePointApprox_dist D hD (Q j) l).le
    _ = _ := by simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

noncomputable def denseApproxTest {kp kc : ℕ} (flag : Bool)
    (Qp : Fin kp → {z : Fin 5 → ℝ // z ∈ matchedProfileDomain m})
    (Qc : Fin kc → {z : Fin 5 → ℝ // z ∈ matchedProfileDomain m}) (l : ℕ) : DensePhysicalTest :=
  ⟨kp, kc, denseTupleApprox D hD Qp l, denseTupleApprox D hD Qc l, flag⟩

variable {Ω : Type*} [Fintype Ω] {n : ℕ}

abbrev PhysicalParentAtAlphabet {k : ℕ} (ρ m : ℝ) (Q : Fin k → Fin 5 → ℝ)
    (time normal : Ω → ℝ) (particle : Ω → Fin n) (V A : Fin n → ℂ) :=
  Option (Fin n) × PhysicalTupleAtAlphabet ρ m Q time normal particle V A

noncomputable abbrev physicalParentAt {k : ℕ} (ρ m : ℝ) (flag : Bool) (Q : Fin k → Fin 5 → ℝ)
    (time normal : Ω → ℝ) (particle : Ω → Fin n) (V A : Fin n → ℂ) (ω : Ω) :
    PhysicalParentAtAlphabet ρ m Q time normal particle V A :=
  (if flag then some (particle ω) else none, physicalTupleAt ρ m Q time normal particle V A ω)

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
