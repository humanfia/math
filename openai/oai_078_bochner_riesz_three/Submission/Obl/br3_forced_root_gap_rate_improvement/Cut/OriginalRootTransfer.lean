/-
Adapted from this LOT tree, obligation o139, session x0595, branch x0595 at
6d23a5f, file Submission/Obl/br3_critical_rate_exclusion_of_moving_coherence/Cut/OriginalRootTransfer.lean
(the session's own notes there credit x0504/x0506/x0476 for inherited parts).
Only the namespace and the module paths were changed (Systems/Interface -> Model).
-/

import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.RootCoarseMass
import Submission.Obl.br3_forced_root_gap_rate_improvement.Global.CoefficientTransfer
import Submission.Obl.br3_packet_preliminary_rate.ContribCover
import Submission.Obl.br3_packet_preliminary_rate.Counting

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

open scoped BigOperators
open Submission.Obl.br3_packet_preliminary_rate

namespace PacketSystem

/-- Every high-floor physical endpoint law admits a stochastic root test
of its ORIGINAL coefficients. The candidate energies, prediction lists
and aperture cover are constructed, with all their logarithmic costs
shown. At duration zero the time-box cost vanishes. -/
theorem exists_original_root_score_transfer (B : ClassBounds) (hR : 0 ≤ B.R)
    (ha₀ : 0 < B.a₀)
    (hA : ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∀ k,
      B.A k ≤ A₀ ^ (k + 1) * (Nat.factorial k : ℝ) ^ 3) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ S : PacketSystem, S.InClass B → 0 ≤ S.t →
      ∀ (T θ : ℝ), 1 ≤ T → 0 < θ → C / T ^ (2 * (N + 1)) ≤ θ / 2 →
      ∀ (γ bmin : ℝ) (k : ℕ) (p : Fin S.m → Fin k → ℝ) (D : Fin k → Aperture),
      S.EndpointLaw p D →
      (∀ O j, 0 < p O j → θ * (∑ i, ‖S.co i‖ ^ 2) ≤ S.mass O) →
      (∀ O j, 0 < p O j → bmin ≤ (D j).b) →
      let r := T + 2 * B.R + 2
      ∃ Q : RootTest S, Q.Valid ∧ Q.WidthsGe bmin ∧
        S.scoreNat γ p D ≤ Q.score γ + Real.log (2 ^ S.nt : ℕ) +
          (3 / 2 : ℝ) * Real.log (⌈(2 * r + 1) ^ 2 * (2 * (r + 2) + 1) ^ 2⌉₊ : ℕ) +
          (1 / 2 : ℝ) * Real.log ((2 * ⌈2 * r + 7⌉₊ + 1) ^ 4 : ℕ) +
          (3 / 2 : ℝ) * Real.log (2 * C) := by
  classical
  obtain ⟨C, hC, hcoarse⟩ := exists_root_coarse_mass_bound B hR ha₀ hA N
  refine ⟨C, hC, ?_⟩
  intro S hS ht T θ hT hθ htail γ bmin k p D hp hfloor hwidth
  dsimp only
  let r := T + 2 * B.R + 2
  have hr : 0 ≤ r := by dsimp [r]; linarith
  let s := Finset.univ.filter (fun O => θ * (∑ i, ‖S.co i‖ ^ 2) ≤ S.mass O)
  have hs : ∀ O j, 0 < p O j → O ∈ s := fun O j hOj =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfloor O j hOj⟩
  have hcm := hcoarse S hS ht T θ hT hθ htail s
    (fun O hO => (Finset.mem_filter.mp hO).2)
  let L := ⌈(2 * r + 1) ^ 2 * (2 * (r + 2) + 1) ^ 2⌉₊
  have hLpos : 0 < L := by
    have h1 : 1 ≤ (2 * r + 1) ^ 2 := by nlinarith
    have h2 : 1 ≤ (2 * (r + 2) + 1) ^ 2 := by nlinarith
    have hprod : 1 ≤ (2 * r + 1) ^ 2 * (2 * (r + 2) + 1) ^ 2 :=
      one_le_mul_of_one_le_of_one_le h1 h2
    have hceil : (1 : ℝ) ≤ L := hprod.trans (Nat.le_ceil _)
    exact_mod_cast lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hceil
  obtain ⟨tag, zr, wr, hcover⟩ :=
    Submission.Obl.br3_packet_preliminary_rate.PacketSystem.exists_contrib_cover hS ht hr D
  apply exists_rootTest_of_candidates (γ := γ) (ht.trans hS.2.2.2.2.2.2.1) ht
    p D hp hwidth s hs S.coarse (S.contrib r) Prod.fst
    (fun O j hOj => (hp.2.2 O j hOj).2.1.1) (by positivity : 0 < 2 * C)
    ?_ (NB := 2 ^ S.nt) (L := L) (by positivity) hLpos
    (Submission.Obl.br3_packet_preliminary_rate.PacketSystem.card_boxes_le hS s)
    ?_ tag zr wr ?_
  · intro O j hOj
    have ho := hs O j hOj
    have hle := hcm O ho
    have hpositive : 0 < S.mass O := (hp.2.2 O j hOj).2.2
    have hself : S.mass O ≤ ∑ O' ∈ s.filter (fun O' => S.coarse O' = S.coarse O),
        S.mass O' := Finset.single_le_sum (f := S.mass) (fun _ _ => sq_nonneg _)
      (Finset.mem_filter.mpr ⟨ho, rfl⟩)
    have henergy : 0 < ∑ i ∈ S.contrib r (S.coarse O), ‖S.co i‖ ^ 2 := by
      have hm : 0 < 2 * C * ∑ i ∈ S.contrib r (S.coarse O), ‖S.co i‖ ^ 2 :=
        hpositive.trans_le (hself.trans hle)
      exact (mul_pos_iff_of_pos_left (by positivity : 0 < 2 * C)).mp hm
    exact ⟨henergy, hle⟩
  · intro i c
    have hcard := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.card_cells_le s hr i c
    have hbound := hcard.trans (Nat.le_ceil _)
    exact_mod_cast hbound
  · intro O j i hOj hi
    exact hcover O j i (hp.2.2 O j hOj).1 (hp.2.2 O j hOj).2.1 hi

end PacketSystem

end Submission.Obl.br3_forced_root_gap_rate_improvement
