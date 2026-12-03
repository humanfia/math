/-
Adapted from this LOT tree, obligation o139, session x0504, branch x0504,
commit bb4ed41dae14dc461623b104317f3f4c1eecbcc8, file Submission/Obl/br3_critical_rate_exclusion_of_moving_coherence/NearIsotropicRoot.lean.
Earlier source attribution, where present, is preserved below.
-/

/-
Adapted from this LOT tree, obligation o111, session x0400, branch x0400
at 681a76dccef51c90264f9c2c0e1edfd7169cc3b9, file Submission/Obl/br3_critical_packet_repayment_chains/NearIsotropicRoot.lean.
The earlier provenance in the source is preserved below.
-/

import Submission.Obl.br3_critical_packet_forced_root_reduction.RootBounds
import Submission.Obl.br3_critical_packet_forced_root_reduction.RootPacking
import Submission.Obl.br3_critical_packet_forced_root_reduction.RootScale

namespace Submission.Obl.br3_critical_packet_forced_root_reduction

open scoped BigOperators

/-- The almost-natural root score bound derived from actual separation and
rectangle membership. No cap-count or entropy comparison is assumed. -/
theorem rootScoreNat_near_isotropic_of_separation
    {n k J : ℕ} (q : Fin n → Fin k → ℝ) (co : Fin n → ℂ)
    (V X : Fin n → E2) (col : Fin n → Fin J)
    (U : Fin k → E2 →ₗᵢ[ℝ] E2) (z w : Fin k → E2)
    (γ e v α : ℝ) (b a : Fin k → ℝ) (N m : ℝ)
    (hq : ∀ i j, 0 ≤ q i j) (hprob : (∑ i, ∑ j, q i j) = 1)
    (he : 0 < e) (he1 : e < 1) (hγ : 0 ≤ γ) (hα : 0 ≤ α)
    (hJ : 0 < J) (hN : 0 < N) (hm : 0 < m)
    (hrows : ((Finset.univ.filter (fun i => 0 < ∑ j, q i j)).card : ℝ) ≤ N)
    (hco : ∀ i, 0 < ∑ j, q i j → ‖co i‖ ^ 2 ≤ m)
    (hshape : ∀ j, v - α ≤ b j ∧ b j ≤ a j ∧ a j ≤ v)
    (hsep : ∀ i l, i ≠ l → col i = col l →
      e ^ v ≤ ‖V i - V l‖ ∨ e ^ v ≤ ‖X i - X l‖)
    (hsupport : ∀ i j, 0 < q i j → co i ≠ 0 ∧
      InRect (U j) (z j) (e ^ b j) (e ^ a j) (V i) ∧
      InRect (U j) (w j) (e ^ b j) (e ^ a j) (X i)) :
    rootScoreNat q co γ (Real.log (1 / e)) b a ≤
      Real.log N + (3 / 2 : ℝ) * Real.log m +
        v * Real.log (1 / e) + 2 * α * Real.log (1 / e) +
          (1 / 2 : ℝ) * Real.log (18 ^ 4 * (J : ℝ)) := by
  classical
  apply rootScoreNat_near_isotropic q co γ e v α b a N (18 ^ 4 * (J : ℝ)) m
    hq hprob he he1 hγ hN (by positivity) hm hrows
  · intro j hj
    refine near_isotropic_root_count
      (Finset.univ.filter (fun i => 0 < q i j)) V X col he he1 hα
      (hshape j).1 (hshape j).2.1 ?_ (U j) (z j) (w j) ?_ ?_
    · intro i hi l hl hil hcol
      exact hsep i l hil hcol
    · intro i hi
      exact (hsupport i j (Finset.mem_filter.mp hi).2).2.1
    · intro i hi
      exact (hsupport i j (Finset.mem_filter.mp hi).2).2.2
  · intro i hi
    obtain ⟨j, hj, hpos⟩ :=
      (Finset.sum_pos_iff_of_nonneg (fun j _ => hq i j)).mp hi
    have hnonzero := (hsupport i j hpos).1
    exact ⟨sq_pos_of_pos (norm_pos_iff.mpr hnonzero), hco i hi⟩
  · intro j
    exact (hshape j).2

/-- The near-isotropic coefficient-root bound for the actual frozen packet
systems. The count is deduced from their given natural-scale separation. -/
theorem rootScoreNat_near_isotropic_of_inClass
    {S : PacketSystem} {B : ClassBounds} {γ α N m : ℝ} {k : ℕ}
    (hB : B.Valid) (hS : S.InClass B) (hγ : 0 ≤ γ) (hα : 0 ≤ α)
    (hN : 0 < N) (hm : 0 < m)
    (q : Fin S.n → Fin k → ℝ) (U : Fin k → E2 →ₗᵢ[ℝ] E2)
    (z w : Fin k → E2) (b a : Fin k → ℝ)
    (hq : ∀ i j, 0 ≤ q i j) (hprob : (∑ i, ∑ j, q i j) = 1)
    (hrows : ((Finset.univ.filter (fun i => 0 < ∑ j, q i j)).card : ℝ) ≤ N)
    (hco : ∀ i, 0 < ∑ j, q i j → ‖S.co i‖ ^ 2 ≤ m)
    (hshape : ∀ j, S.HP / 2 - α ≤ b j ∧ b j ≤ a j ∧ a j ≤ S.HP / 2)
    (hsupport : ∀ i j, 0 < q i j → S.co i ≠ 0 ∧
      InRect (U j) (z j) (S.ε ^ b j) (S.ε ^ a j) (S.V i) ∧
      InRect (U j) (w j) (S.ε ^ b j) (S.ε ^ a j) (S.X i)) :
    rootScoreNat q S.co γ S.ℓ b a ≤
      Real.log N + (3 / 2 : ℝ) * Real.log m +
        (S.HP / 2) * S.ℓ + 2 * α * S.ℓ +
          (1 / 2 : ℝ) * Real.log (18 ^ 4 * (B.J : ℝ)) := by
  rcases hS with ⟨he, he1, hlam, hlo, hhi, htlo, htHP, hphase,
    hcol, hsep, hwin, hscol, hssep, hswin⟩
  let col : Fin S.n → Fin B.J := fun i => ⟨S.col i, hcol i⟩
  have hsep' (i l : Fin S.n) (hil : i ≠ l) (hcol' : col i = col l) :
      S.ε ^ (S.HP / 2) ≤ ‖S.V i - S.V l‖ ∨
        S.ε ^ (S.HP / 2) ≤ ‖S.X i - S.X l‖ := by
    have hcolval : S.col i = S.col l := congrArg Fin.val hcol'
    simpa only [(PacketSystem.ρ0_eq_rpow_HP_half S) he he1 (zero_lt_one.trans hlam)] using
      hsep i l hil hcolval
  exact rootScoreNat_near_isotropic_of_separation q S.co S.V S.X col U z w
    γ S.ε (S.HP / 2) α b a N m hq hprob he he1 hγ hα
    hB.2.2.2.2.2.1 hN hm hrows hco hshape hsep' hsupport

end Submission.Obl.br3_critical_packet_forced_root_reduction
