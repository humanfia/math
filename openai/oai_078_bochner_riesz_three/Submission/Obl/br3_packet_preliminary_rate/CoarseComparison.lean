import Submission.Obl.br3_packet_preliminary_rate.CandidateComparison
import Submission.Obl.br3_packet_preliminary_rate.ContribCover

/-! The high-mass score comparison in terms of coarse masses and counts. -/

namespace Submission.Obl.br3_packet_preliminary_rate

open scoped BigOperators Classical

namespace PacketSystem

/-- The coarse mass inequality and two cardinality bounds suffice for the actual
endpoint score comparison. All contributor geometry and finite root-label choices are
included in this statement. -/
theorem endpoint_score_le_of_coarse_bound {S : PacketSystem} {B : ClassBounds}
    (hS : S.InClass B) (ht : 0 ≤ S.t) {γ K : ℝ} (hroot : S.RootBoundedS γ K)
    {k : ℕ} (p : Fin S.m → Fin k → ℝ) (D : Fin k → Aperture)
    (hp : S.EndpointLaw p D) (s : Finset (Fin S.m))
    (hs : ∀ O j, 0 < p O j → O ∈ s) {r C : ℝ} (hr : 0 ≤ r) (hC : 0 < C)
    (hmass : ∀ O ∈ s,
      (∑ O' ∈ s.filter (fun O' => S.coarse O' = S.coarse O), S.mass O') ≤
        C * ∑ i ∈ S.contrib r (S.coarse O), ‖S.co i‖ ^ 2)
    {NB L : ℕ} (hNBpos : 0 < NB) (hLpos : 0 < L)
    (hNB : (s.image (fun O => S.box (S.c O))).card ≤ NB)
    (hL : ∀ i c, ((s.image S.coarse).filter
      (fun z => z.1 = c ∧ i ∈ S.contrib r z)).card ≤ L) :
    S.scoreNat γ p D ≤ K * S.ℓ + Real.log NB + (3 / 2 : ℝ) * Real.log L +
      (1 / 2 : ℝ) * Real.log ((2 * ⌈2 * r + 7⌉₊ + 1) ^ 4 : ℕ) +
      (3 / 2 : ℝ) * Real.log C := by
  classical
  obtain ⟨tag, zr, wr, hcover⟩ := exists_contrib_cover hS ht hr D
  refine endpoint_score_le_of_candidates hroot (ht.trans hS.2.2.2.2.2.2.1) ht
    p D hp s hs S.coarse (S.contrib r) Prod.fst (fun _ _ => rfl) hC
    ?_ hNBpos hLpos hNB hL tag zr wr ?_
  · intro O j hOj
    have hOm : 0 < S.mass O := (hp.2.2 O j hOj).2.2
    have hself : S.mass O ≤
        ∑ O' ∈ s.filter (fun O' => S.coarse O' = S.coarse O), S.mass O' :=
      Finset.single_le_sum (f := S.mass)
        (fun O' _ => (sq_nonneg _ : 0 ≤ S.mass O'))
        (Finset.mem_filter.mpr ⟨hs O j hOj, rfl⟩)
    have hprod := hOm.trans_le (hself.trans (hmass O (hs O j hOj)))
    exact ⟨(mul_pos_iff_of_pos_left hC).mp hprod, hmass O (hs O j hOj)⟩
  · intro O j i hOj hi
    exact hcover O j i (hp.2.2 O j hOj).1 (hp.2.2 O j hOj).2.1 hi

end PacketSystem

end Submission.Obl.br3_packet_preliminary_rate
