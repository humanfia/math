-- Adapted from this LOT tree, obligation o139, session x0595, commit 62cabbdd9b2df2f99bae2d7e1cbc25cb18166936
-- Source: Submission/Obl/br3_critical_rate_exclusion_of_moving_coherence/Cut/TransportMass.lean
-- Earlier attributions retained; native o110 model unchanged.

import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.TransportTail
import Submission.Obl.br3_packet_preliminary_rate.BoxBessel

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

open scoped BigOperators
open Submission.Obl.br3_packet_preliminary_rate

namespace PacketSystem

/-- Coarse physical energy for the finer, transported-position cells.
All coefficients remain those of the original source. The sole explicit
smallness condition is the actual squared entry tail times the source count. -/
theorem exists_transport_mass_bound (B : ClassBounds) (hB : B.Valid) (N : ℕ) :
    ∃ C Ctail : ℝ, 0 < C ∧ 0 ≤ Ctail ∧
      ∀ S : PacketSystem, S.InClass B →
      ∀ T θ : ℝ, 1 ≤ T →
      Ctail / T ^ (2 * (N + 3)) * S.n ≤ θ / 4 →
      ∀ s : Finset (Fin S.m), (∀ O ∈ s, θ * (∑ i, ‖S.co i‖ ^ 2) ≤ S.mass O) →
      ∀ O ∈ s,
        (∑ O' ∈ s.filter (fun O' => transportCell S O' = transportCell S O), S.mass O') ≤
          C * ∑ i ∈ transportContrib S (2 * B.R + 1) (T + 4 * B.R + 4)
            (transportCell S O), ‖S.co i‖ ^ 2 := by
  classical
  obtain ⟨CB, hCB, hBessel⟩ := boxBessel_of_valid B hB
  obtain ⟨Cd, hCd, hentry⟩ := exists_transport_entry_bound B hB N
  refine ⟨4 * (CB + 1), Cd ^ 2, by positivity, sq_nonneg _, ?_⟩
  intro S hS T θ hT htail s hfloor O hO
  let z := transportCell S O
  let cand := transportContrib S (2 * B.R + 1) (T + 4 * B.R + 4) z
  let δ := Cd / T ^ (N + 3)
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have ht : 0 ≤ S.t := hB.2.1.le.trans hS.2.2.2.2.2.1
  have hδtail : δ ^ 2 * S.n ≤ θ / 4 := by
    have heq : δ ^ 2 = Cd ^ 2 / T ^ (2 * (N + 3)) := by
      dsimp [δ]
      rw [div_pow, ← pow_mul]
      congr 2
      omega
    rwa [heq]
  have hsite (O' : Fin S.m) (hO' : O' ∈ s.filter (fun O' => transportCell S O' = z)) :
      S.mass O' ≤ 4 * ‖S.pairing O' (S.superpos cand S.co)‖ ^ 2 := by
    obtain ⟨hmem, hz⟩ := Finset.mem_filter.mp hO'
    have hfar (i : Fin S.n) (hi : i ∉ cand) (hco : S.co i ≠ 0) :
        ‖S.pairing O' (S.atom i)‖ ≤ δ := by
      apply hentry S hS O' i T hT
      apply transportContrib_far hS ht
      intro hn
      apply hi
      apply mem_transportContrib.mpr
      rw [← hz]
      exact ⟨hco, hn⟩
    have herr := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.norm_pairing_input_sub_le
      hS O' cand hδ hfar
    have herrsq : ‖S.pairing O' S.input - S.pairing O' (S.superpos cand S.co)‖ ^ 2 ≤
        S.mass O' / 4 := by
      calc
        _ ≤ (δ * ∑ i, ‖S.co i‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) herr 2
        _ = δ ^ 2 * (∑ i, ‖S.co i‖) ^ 2 := mul_pow _ _ _
        _ ≤ δ ^ 2 * (S.n * ∑ i, ‖S.co i‖ ^ 2) :=
          mul_le_mul_of_nonneg_left
            (Submission.Obl.br3_packet_preliminary_rate.PacketSystem.sq_sum_norm_le S) (sq_nonneg _)
        _ = (δ ^ 2 * S.n) * (∑ i, ‖S.co i‖ ^ 2) := by ring
        _ ≤ (θ / 4) * (∑ i, ‖S.co i‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hδtail (Finset.sum_nonneg fun i _ => sq_nonneg _)
        _ ≤ S.mass O' / 4 := by linarith [hfloor O' hmem]
    have htriangle := norm_add_le (S.pairing O' (S.superpos cand S.co))
      (S.pairing O' S.input - S.pairing O' (S.superpos cand S.co))
    rw [add_sub_cancel] at htriangle
    have hnorm := norm_nonneg (S.pairing O' S.input)
    have hnear := norm_nonneg (S.pairing O' (S.superpos cand S.co))
    have he := norm_nonneg (S.pairing O' S.input - S.pairing O' (S.superpos cand S.co))
    change ‖S.pairing O' S.input‖ ^ 2 ≤ 4 * ‖S.pairing O' (S.superpos cand S.co)‖ ^ 2
    change _ ≤ ‖S.pairing O' S.input‖ ^ 2 / 4 at herrsq
    nlinarith [sq_nonneg (‖S.pairing O' (S.superpos cand S.co)‖ -
      ‖S.pairing O' S.input - S.pairing O' (S.superpos cand S.co)‖)]
  have hbox (O' : Fin S.m) (hO' : O' ∈ s.filter (fun O' => transportCell S O' = z)) :
      S.box (S.c O') = z.1 := congrArg Prod.fst (Finset.mem_filter.mp hO').2
  have henergy := hBessel S hS z.1 _ hbox cand S.co
  have hnn : 0 ≤ ∑ i ∈ cand, ‖S.co i‖ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  calc
    _ ≤ ∑ O' ∈ s.filter (fun O' => transportCell S O' = z),
        4 * ‖S.pairing O' (S.superpos cand S.co)‖ ^ 2 := Finset.sum_le_sum hsite
    _ = 4 * ∑ O' ∈ s.filter (fun O' => transportCell S O' = z),
        ‖S.pairing O' (S.superpos cand S.co)‖ ^ 2 := by rw [Finset.mul_sum]
    _ ≤ 4 * (CB * ∑ i ∈ cand, ‖S.co i‖ ^ 2) := mul_le_mul_of_nonneg_left henergy (by norm_num)
    _ ≤ 4 * (CB + 1) * ∑ i ∈ cand, ‖S.co i‖ ^ 2 := by nlinarith

end PacketSystem

end Submission.Obl.br3_forced_root_gap_rate_improvement
