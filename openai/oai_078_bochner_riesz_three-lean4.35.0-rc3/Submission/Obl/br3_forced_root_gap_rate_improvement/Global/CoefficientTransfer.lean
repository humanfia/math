/-
Adapted from this LOT tree, obligation o139, session x0595, branch x0595 at
6d23a5f, file Submission/Obl/br3_critical_rate_exclusion_of_moving_coherence/Global/CoefficientTransfer.lean
(the session's own notes there credit x0504/x0506/x0476 for inherited parts).
Only the namespace and the module paths were changed (Systems/Interface -> Model).
-/

import Submission.Obl.br3_forced_root_gap_rate_improvement.Global.Basic
import Submission.Obl.br3_packet_preliminary_rate.RootTransfer
import Submission.Obl.br3_packet_preliminary_rate.ScoreOperations

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

open scoped BigOperators
open Submission.Obl.br3_packet_preliminary_rate

/-- A finite coefficient table with admissibility on its positive support is
an actual root test. Filling unused columns and encoding the finite alphabet
preserve its score and every occupied-column lower depth bound. -/
theorem exists_rootTest_of_supported_table {S : PacketSystem} {D : Type*} [Fintype D]
    (hHP : 0 ≤ S.HP) (γ bmin : ℝ) (q : Fin S.n → D → ℝ)
    (hq : ∀ i j, 0 ≤ q i j) (hprob : (∑ i, ∑ j, q i j) = 1)
    (U : D → E2 →ₗᵢ[ℝ] E2) (z w : D → E2) (b a : D → ℝ)
    (hdepth : ∀ i j, 0 < q i j → 0 ≤ b j ∧ b j ≤ a j ∧ a j ≤ S.HP / 2)
    (hsupport : ∀ i j, 0 < q i j → S.co i ≠ 0 ∧
      InRect (U j) (z j) (S.ε ^ b j) (S.ε ^ a j) (S.V i) ∧
      InRect (U j) (w j) (S.ε ^ b j) (S.ε ^ a j) (S.X i))
    (hwidth : ∀ i j, 0 < q i j → bmin ≤ b j) :
    ∃ Q : RootTest S, Q.Valid ∧ Q.WidthsGe bmin ∧
      Q.score γ = frozenScore q (fun i => ‖S.co i‖ ^ 2)
        (fun j => apWeight γ (b j) (a j)) S.ℓ := by
  classical
  let active := fun j => ∃ i, 0 < q i j
  let b₀ := fun j => if active j then b j else 0
  let a₀ := fun j => if active j then a j else 0
  let enc : Fin (Fintype.card D) ≃ D := (Fintype.equivFin D).symm
  let Q : RootTest S := ⟨Fintype.card D, fun i j => q i (enc j),
    fun j => U (enc j), fun j => z (enc j), fun j => w (enc j),
    fun j => b₀ (enc j), fun j => a₀ (enc j)⟩
  refine ⟨Q, ⟨fun i j => hq i (enc j), ?_, ?_, ?_⟩, ?_, ?_⟩
  · change (∑ i, ∑ j, q i (enc j)) = 1
    simp_rw [enc.sum_comp]
    exact hprob
  · intro j
    change 0 ≤ b₀ (enc j) ∧ b₀ (enc j) ≤ a₀ (enc j) ∧ a₀ (enc j) ≤ S.HP / 2
    by_cases hj : active (enc j)
    · obtain ⟨i, hi⟩ := hj
      simpa only [b₀, a₀, ite_eq_left (show active (enc j) from ⟨i, hi⟩)]
        using hdepth i (enc j) hi
    · simp only [b₀, a₀, ite_eq_right hj]
      exact ⟨le_rfl, le_rfl, by linarith⟩
  · intro i j hij
    change 0 < q i (enc j) at hij
    have hj : active (enc j) := ⟨i, hij⟩
    simpa only [Q, b₀, a₀, ite_eq_left hj] using hsupport i (enc j) hij
  · intro i j hij
    change 0 < q i (enc j) at hij
    have hj : active (enc j) := ⟨i, hij⟩
    simpa only [Q, b₀, ite_eq_left hj] using hwidth i (enc j) hij
  · change frozenScore (fun i j => q i (enc j)) (fun i => ‖S.co i‖ ^ 2)
      (fun j => apWeight γ (b₀ (enc j)) (a₀ (enc j))) S.ℓ = _
    rw [frozenScore_reindex_right enc q (fun i => ‖S.co i‖ ^ 2)
      (fun j => apWeight γ (b₀ j) (a₀ j)) S.ℓ]
    apply frozenScore_congr_on_support q hq _ _ _ _ _ (fun _ _ _ => rfl)
    intro i j hij
    have hj : active j := ⟨i, hij⟩
    simp only [b₀, a₀, ite_eq_left hj]

/-- The accepted weighted contributor comparison produces a test of the
ORIGINAL coefficients, retaining the incoming occupied depth bound. This
is the finite step needed to pass from a root analysis law to the literal
coefficient-root gap; its physical energy and cover inputs remain explicit. -/
theorem exists_rootTest_of_candidates {S : PacketSystem} {γ bmin : ℝ}
    (hHP : 0 ≤ S.HP) (ht : 0 ≤ S.t)
    {k : ℕ} (p : Fin S.m → Fin k → ℝ) (D : Fin k → Aperture)
    (hp : S.EndpointLaw p D)
    (hwidth : ∀ O j, 0 < p O j → bmin ≤ (D j).b)
    (s : Finset (Fin S.m)) (hs : ∀ O j, 0 < p O j → O ∈ s)
    {Z : Type*} [DecidableEq Z] (query : Fin S.m → Z)
    (cand : Z → Finset (Fin S.n)) (time : Z → ℤ)
    (htime : ∀ O j, 0 < p O j → time (query O) = (D j).k)
    {B : ℝ} (hB : 0 < B)
    (hmass : ∀ O j, 0 < p O j →
      0 < ∑ i ∈ cand (query O), ‖S.co i‖ ^ 2 ∧
      (∑ O' ∈ s.filter (fun O' => query O' = query O), S.mass O') ≤
        B * ∑ i ∈ cand (query O), ‖S.co i‖ ^ 2)
    {NB L L' : ℕ} (hNBpos : 0 < NB) (hLpos : 0 < L)
    (hNB : (s.image (fun O => time (query O))).card ≤ NB)
    (hL : ∀ i c, ((s.image query).filter (fun z => time z = c ∧ i ∈ cand z)).card ≤ L)
    (tag : Fin S.n → Fin k → Fin L') (zr wr : Fin k × Fin L' → E2)
    (hcover : ∀ O j i, 0 < p O j → i ∈ cand (query O) →
      InRect (D j).U (zr (j, tag i j)) (S.ε ^ (D j).b) (S.ε ^ (D j).a) (S.V i) ∧
      InRect (D j).U (wr (j, tag i j)) (S.ε ^ (D j).b) (S.ε ^ (D j).a) (S.X i)) :
    ∃ Q : RootTest S, Q.Valid ∧ Q.WidthsGe bmin ∧
      S.scoreNat γ p D ≤ Q.score γ + Real.log NB + (3 / 2 : ℝ) * Real.log L +
        (1 / 2 : ℝ) * Real.log L' + (3 / 2 : ℝ) * Real.log B := by
  obtain ⟨q, hq, hqsum, hqsupp, hscore⟩ := exists_root_score_transfer p hp.1 hp.2.1
    S.mass (fun _ => sq_nonneg _) (fun O j hOj => (hp.2.2 O j hOj).2.2)
    (fun i => ‖S.co i‖ ^ 2) (fun _ => sq_nonneg _)
    (fun j => apWeight γ (D j).b (D j).a) S.ℓ s hs query cand time (fun j => (D j).k)
    htime hB hmass hNBpos hLpos hNB hL tag
  obtain ⟨Q, hQ, hQwidth, hQscore⟩ := exists_rootTest_of_supported_table hHP γ bmin q
    hq hqsum (fun j => (D j.1).U) zr wr (fun j => (D j.1).b) (fun j => (D j.1).a)
    (by
      intro i j hij
      obtain ⟨-, O, d, hOd, -, rfl⟩ := hqsupp i j hij
      obtain ⟨hb, hba, ha⟩ := (hp.2.2 O d hOd).1
      exact ⟨hb, hba, by linarith⟩)
    (by
      intro i j hij
      obtain ⟨hei, O, d, hOd, hic, rfl⟩ := hqsupp i j hij
      have hco : S.co i ≠ 0 := by intro hz; simp [hz] at hei
      exact ⟨hco, hcover O d i hOd hic⟩)
    (by
      intro i j hij
      obtain ⟨-, O, d, hOd, -, rfl⟩ := hqsupp i j hij
      exact hwidth O d hOd)
  refine ⟨Q, hQ, hQwidth, ?_⟩
  rw [hQscore]
  exact hscore

end Submission.Obl.br3_forced_root_gap_rate_improvement
