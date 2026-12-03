-- Adapted from this LOT tree, obligation o139, session x0595, commit 5879264545b2fa3c1ddb6e481bcb056deb17112d
-- Source: Submission/Obl/br3_critical_rate_exclusion_of_moving_coherence/Cut/SubclassTruncation.lean
-- Earlier attributions retained; general tail absorption imported from accepted lib.

import Submission.Obl.br3_forced_root_gap_rate_improvement.SourceTail.SubclassEntry
import Submission.Obl.br3_forced_root_gap_rate_improvement.SourceTail.TransportPrecision
import Submission.Obl.br3_packet_preliminary_rate.Cells

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

open scoped BigOperators
open Submission.Obl.br3_packet_preliminary_rate

namespace PacketSystem

/-- Uniform candidate truncation of EVERY original-coefficient subclass.
The tail order is fixed before its analytic constant and precision, and
the actual source count is absorbed. Windows may have the full class
radius and the frequency may be any value greater than one. The geometric
input is the literal far-or-disjoint condition on omitted atoms. -/
theorem exists_uniform_subclass_truncation (B : ClassBounds) (hB : B.Valid)
    {δ A : ℝ} (hδ : 0 < δ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ S : PacketSystem, S.InClass B → S.ε < ε₀ →
      ∀ (F cand : Finset (Fin S.n)) (O : Fin S.m), cand ⊆ F →
      (∀ i ∈ F, i ∉ cand → S.co i ≠ 0 →
        S.ε ^ (-δ) * S.ρ0 ≤ ‖S.Y O - S.X i - (S.c O - (1 / 2 : ℝ)) • S.V i‖ ∨
          B.R * (S.ρ0 + S.ρt) < ‖S.W O - S.V i‖) →
      S.ε ^ A * (∑ i, ‖S.co i‖ ^ 2) ≤ ‖S.pairing O (S.superpos F S.co)‖ ^ 2 →
      ‖S.pairing O (S.superpos F S.co)‖ ^ 2 ≤
        4 * ‖S.pairing O (S.superpos cand S.co)‖ ^ 2 := by
  classical
  obtain ⟨N, hN⟩ := exists_transport_tail_order B hB (A := A) hδ
  obtain ⟨Cd, hCd, hentry⟩ := exists_source_displacement_entry_bound B hB N
  obtain ⟨ε₀, hε₀, htail⟩ := hN (Cd ^ 2) (sq_nonneg _)
  refine ⟨ε₀, hε₀, ?_⟩
  intro S hS hε F cand O hsub hfar hfloor
  let T := S.ε ^ (-δ)
  let e := Cd / T ^ (N + 3)
  have hT : 1 ≤ T := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hS.1 hS.2.1.le (by linarith)
  have he : 0 ≤ e := by dsimp [e]; positivity
  have htail' : e ^ 2 * S.n ≤ S.ε ^ A / 4 := by
    have heq : e ^ 2 = Cd ^ 2 / T ^ (2 * (N + 3)) := by
      dsimp [e]
      rw [div_pow, ← pow_mul]
      congr 2
      omega
    rw [heq]
    exact htail S hS hε
  let S' : PacketSystem := { S with co := extCo F S.co }
  have hS' : S'.InClass B := hS
  have hinput : S'.input = S.superpos F S.co := by
    rw [Submission.Obl.br3_packet_preliminary_rate.PacketSystem.input_eq_superpos]
    change S.superpos Finset.univ (extCo F S.co) = S.superpos F S.co
    funext v
    simp only [Submission.Obl.br3_packet_preliminary_rate.PacketSystem.superpos, extCo, ite_mul, zero_mul]
    simpa only [Finset.univ_inter] using Finset.sum_ite_mem Finset.univ F (fun i => S.co i * S.atom i v)
  have hretained : S'.superpos cand S'.co = S.superpos cand S.co := by
    funext v
    apply Finset.sum_congr rfl
    intro i hi
    simp only [S', extCo, ite_eq_left (hsub hi)]
    rfl
  have hatom (i : Fin S.n) (hi : i ∉ cand) (hco : S'.co i ≠ 0) :
      ‖S'.pairing O (S'.atom i)‖ ≤ e := by
    have hiF : i ∈ F := by
      by_contra hn
      apply hco
      simp only [S', extCo, ite_eq_right hn]
    have hco' : S.co i ≠ 0 := by
      simpa only [S', extCo, ite_eq_left hiF] using hco
    change ‖S.pairing O (S.atom i)‖ ≤ e
    rcases hfar i hiF hi hco' with hd | hv
    · exact hentry S hS O i T hT hd
    · rw [Submission.Obl.br3_packet_preliminary_rate.PacketSystem.pairing_atom_eq_zero O i
        (Submission.Obl.br3_packet_preliminary_rate.PacketSystem.rho0_pos hS)
        (Submission.Obl.br3_packet_preliminary_rate.PacketSystem.rhot_pos hS)
        (inClass_siteWindow hS O).2.2.2.2.1 (inClass_atomWindow hS i).2.2.2.1 hv, norm_zero]
      exact he
  have herr := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.norm_pairing_input_sub_le
    hS' O cand he hatom
  have hsum : (∑ i, ‖S'.co i‖) ≤ ∑ i, ‖S.co i‖ := by
    apply Finset.sum_le_sum
    intro i _
    dsimp only [S', extCo]
    split_ifs
    · exact le_rfl
    · simpa only [norm_zero] using norm_nonneg (S.co i)
  have herr' : ‖S.pairing O (S.superpos F S.co) - S.pairing O (S.superpos cand S.co)‖ ≤
      e * ∑ i, ‖S.co i‖ := by
    rw [hinput, hretained] at herr
    exact herr.trans (mul_le_mul_of_nonneg_left hsum he)
  have herrsq : ‖S.pairing O (S.superpos F S.co) - S.pairing O (S.superpos cand S.co)‖ ^ 2 ≤
      ‖S.pairing O (S.superpos F S.co)‖ ^ 2 / 4 := by
    calc
      _ ≤ (e * ∑ i, ‖S.co i‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) herr' 2
      _ = e ^ 2 * (∑ i, ‖S.co i‖) ^ 2 := mul_pow _ _ _
      _ ≤ e ^ 2 * (S.n * ∑ i, ‖S.co i‖ ^ 2) :=
        mul_le_mul_of_nonneg_left
          (Submission.Obl.br3_packet_preliminary_rate.PacketSystem.sq_sum_norm_le S) (sq_nonneg _)
      _ = (e ^ 2 * S.n) * (∑ i, ‖S.co i‖ ^ 2) := by ring
      _ ≤ (S.ε ^ A / 4) * (∑ i, ‖S.co i‖ ^ 2) :=
        mul_le_mul_of_nonneg_right htail' (Finset.sum_nonneg fun i _ => sq_nonneg _)
      _ ≤ _ := by linarith
  have htriangle := norm_add_le (S.pairing O (S.superpos cand S.co))
    (S.pairing O (S.superpos F S.co) - S.pairing O (S.superpos cand S.co))
  rw [add_sub_cancel] at htriangle
  nlinarith [norm_nonneg (S.pairing O (S.superpos F S.co)),
    norm_nonneg (S.pairing O (S.superpos cand S.co)),
    norm_nonneg (S.pairing O (S.superpos F S.co) - S.pairing O (S.superpos cand S.co)),
    sq_nonneg (‖S.pairing O (S.superpos cand S.co)‖ -
      ‖S.pairing O (S.superpos F S.co) - S.pairing O (S.superpos cand S.co)‖)]

end PacketSystem

end Submission.Obl.br3_forced_root_gap_rate_improvement
