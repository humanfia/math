import Submission.Obl.br3_packet_preliminary_rate.RootSystem
import Submission.Obl.br3_packet_preliminary_rate.RootTransfer

namespace Submission.Obl.br3_packet_preliminary_rate

open scoped BigOperators Classical

/-- The actual packet-system score is bounded by its coefficient-root bound
once physical candidate energies, time/cell counts and a finite cap cover are
available. The candidate relation may be stated only on retained observations. -/
theorem endpoint_score_le_of_candidates {S : PacketSystem} {γ K : ℝ}
    (hroot : S.RootBoundedS γ K) (hHP : 0 ≤ S.HP) (ht : 0 ≤ S.t)
    {k : ℕ} (p : Fin S.m → Fin k → ℝ) (D : Fin k → Aperture)
    (hp : S.EndpointLaw p D)
    (s : Finset (Fin S.m)) (hs : ∀ o j, 0 < p o j → o ∈ s)
    {β : Type*} [DecidableEq β] (Z : Fin S.m → β) (cand : β → Finset (Fin S.n))
    (κ : β → ℤ) (hκ : ∀ o ∈ s, κ (Z o) = S.box (S.c o))
    {B : ℝ} (hB : 0 < B)
    (hmass : ∀ o j, 0 < p o j →
      0 < ∑ i ∈ cand (Z o), ‖S.co i‖ ^ 2 ∧
      (∑ o' ∈ s.filter (fun o' => Z o' = Z o), S.mass o') ≤
        B * ∑ i ∈ cand (Z o), ‖S.co i‖ ^ 2)
    {NB L L' : ℕ} (hNBpos : 0 < NB) (hLpos : 0 < L)
    (hNB : (s.image (fun o => κ (Z o))).card ≤ NB)
    (hL : ∀ i c, ((s.image Z).filter (fun z => κ z = c ∧ i ∈ cand z)).card ≤ L)
    (tag : Fin S.n → Fin k → Fin L') (zr wr : Fin k × Fin L' → E2)
    (hcover : ∀ o j i, 0 < p o j → i ∈ cand (Z o) →
      InRect (D j).U (zr (j, tag i j)) (S.ε ^ (D j).b) (S.ε ^ (D j).a) (S.V i) ∧
      InRect (D j).U (wr (j, tag i j)) (S.ε ^ (D j).b) (S.ε ^ (D j).a) (S.X i)) :
    S.scoreNat γ p D ≤ K * S.ℓ + Real.log NB + (3 / 2 : ℝ) * Real.log L +
      (1 / 2 : ℝ) * Real.log L' + (3 / 2 : ℝ) * Real.log B := by
  obtain ⟨q, hq, hqsum, hqsupp, hscore⟩ := exists_root_score_transfer p hp.1 hp.2.1
    S.mass (fun _ => sq_nonneg _) (fun o j ho => (hp.2.2 o j ho).2.2)
    (fun i => ‖S.co i‖ ^ 2) (fun _ => sq_nonneg _)
    (fun j => apWeight γ (D j).b (D j).a) S.ℓ s hs Z cand κ (fun j => (D j).k)
    (fun o j ho => (hκ o (hs o j ho)).trans (hp.2.2 o j ho).2.1.1)
    hB hmass hNBpos hLpos hNB hL tag
  have hbound : frozenScore q (fun i => ‖S.co i‖ ^ 2)
      (fun j => apWeight γ (D j.1).b (D j.1).a) S.ℓ ≤ K * S.ℓ := by
    apply hroot.frozenScore_le hHP q hq hqsum
      (fun j => (D j.1).U) zr wr (fun j => (D j.1).b) (fun j => (D j.1).a)
    · intro i j hij
      obtain ⟨-, o, d, hod, -, rfl⟩ := hqsupp i j hij
      obtain ⟨hb, hba, ha⟩ := (hp.2.2 o d hod).1
      exact ⟨hb, hba, by linarith⟩
    · intro i j hij
      obtain ⟨hei, o, d, hod, hic, rfl⟩ := hqsupp i j hij
      have hco : S.co i ≠ 0 := by intro hz; simp [hz] at hei
      exact ⟨hco, hcover o d i hod hic⟩
  rw [PacketSystem.scoreNat_eq_frozenScore]
  linarith

end Submission.Obl.br3_packet_preliminary_rate
