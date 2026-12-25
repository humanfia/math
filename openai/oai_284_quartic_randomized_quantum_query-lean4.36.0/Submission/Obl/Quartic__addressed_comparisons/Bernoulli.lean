import Submission.Obl.Quartic__addressed_comparisons.Probability
import Submission.Obl.Quartic__addressed_comparisons.Bounds

set_option autoImplicit false

noncomputable section

namespace Submission.Obl.Quartic__addressed_comparisons

open Submission.Obl.Quartic__randomized_totalization
open Submission.Lib.QuarticCertificate

/-- The output law of one Boolean measurement with acceptance probability p. -/
def bitLaw (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : Law Bool where
  weight := fun b => if b then p else 1 - p
  nonneg := by intro b; cases b <;> simp [hp0, hp1]
  total := by simp

theorem bitLaw_error (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool) :
    (bitLaw p hp0 hp1).expect (fun a => indicator (a ≠ b)) =
      if b then 1 - p else p := by
  cases b <;> simp [Law.expect, indicator, bitLaw]

/-- Union bound in the explicit Bernoulli product distribution of address bits. -/
theorem address_product_correct {r : ℕ} (p : Fin r → ℝ)
    (hp0 : ∀ h, 0 ≤ p h) (hp1 : ∀ h, p h ≤ 1)
    (s : Fin r → Bool) (ε : ℝ)
    (hε : ∀ h, (if s h then 1 - p h else p h) ≤ ε) :
    1 - (r : ℝ) * ε ≤ ∏ h, if s h then p h else 1 - p h := by
  have h := independent_outputs_correct
    (fun h => bitLaw (p h) (hp0 h) (hp1 h)) (fun _ a => a) s ε
    (fun h => by simpa only [bitLaw_error] using hε h)
  simpa [outputLaw, Law.expect, indicator, Law.pi, bitLaw] using h

/-- Semantics of comparisons when each address bit is an independent decoder output. -/
theorem bernoulli_comparison_guarantees {t N S : ℕ}
    (P : (Fin N → Bool) → Option Bool) (E : (Fin N → Bool) → Fin S → Bool)
    (decode : (Fin (2 * t) → Bool) ≃ Fin (4 ^ t))
    (x : Fin (Fintype.card (BitIndex (4 ^ t) (40 * (t + 1)) (2 * t) N S)) → Bool)
    (p : Fin (4 ^ t) → Fin (40 * (t + 1)) → ℝ)
    (hp0 : ∀ i h, 0 ≤ p i h) (hp1 : ∀ i h, p i h ≤ 1)
    (herror : ∀ i h b, P (columnInput (readInput x) i h) = some b →
      (if b then 1 - p i h else p i h) ≤ (1 / 4 : ℝ) ^ (20 * (t + 1))) :
    let pr := fun i s => ∏ h, if s h then p i h else 1 - p i h
    (∀ i, comparisonProbability decode (readInput x) pr i i = 0) ∧
    (∀ i j, i ≠ j → comparisonProbability decode (readInput x) pr i j +
      comparisonProbability decode (readInput x) pr j i = 1) ∧
    (∀ i s, WinsAt P E decode (readInput x) i s → ∀ j, j ≠ i →
      1 - 1 / (1000 * (rounds t : ℝ)) ≤
        comparisonProbability decode (readInput x) pr i j) := by
  dsimp only
  let μ := fun i => Law.pi (fun h => bitLaw (p i h) (hp0 i h) (hp1 i h))
  have hm : ∀ i s, (μ i).weight s = ∏ h, if s h then p i h else 1 - p i h :=
    fun i s => rfl
  have hn : ∀ i (s : Fin (40 * (t + 1)) → Bool), 0 ≤ ∏ h, if s h then p i h else 1 - p i h :=
    fun i s => (μ i).nonneg s
  have ht : ∀ i, (∑ s : Fin (40 * (t + 1)) → Bool, ∏ h, if s h then p i h else 1 - p i h) = 1 :=
    fun i => (μ i).total
  refine ⟨fun i => comparisonProbability_self _ _ _ _,
    fun i j hij => comparisonProbability_complement _ _ _ ht i j hij, ?_⟩
  intro i s hs j hji
  have ha := address_product_correct (p i) (hp0 i) (hp1 i) s
    ((1 / 4 : ℝ) ^ (20 * (t + 1)))
    (fun h => herror i h (s h) (hs.2.1 h).1)
  have hb := precision_error_le t
  have hc := comparisonProbability_dominant
    (fun i (s : Fin (40 * (t + 1)) → Bool) => ∏ h, if s h then p i h else 1 - p i h) hn ht hs j hji
  push_cast at ha
  linarith

end Submission.Obl.Quartic__addressed_comparisons
