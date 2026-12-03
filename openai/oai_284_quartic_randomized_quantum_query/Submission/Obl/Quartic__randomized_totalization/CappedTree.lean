import Submission.Obl.Quartic__randomized_totalization.Tree
import Submission.Obl.Quartic__randomized_totalization.FiniteLaw

set_option autoImplicit false

namespace Submission.Obl.Quartic__randomized_totalization

open Finset

/-- The literal capped direct-product premise of the frozen theorem. -/
def CappedProduct : Prop := ∀ (n r L : ℕ) (P : (Fin n → Bool) → Option Bool) (mu : (Fin n → Bool) → ℝ) (beta : ℝ), (∀ a, 0 ≤ mu a) → (∑ a, mu a) = 1 → 0 ≤ beta → beta ≤ 1 → (∀ T : QueryComplexity.DecisionTree n, T.depth ≤ L → (∑ a, if P a = some (T.eval a) then mu a else 0) ≤ beta) → ∀ (next : List Bool → Option (Fin r × Fin n)) (guess : List Bool → Fin r → Bool), ((fun (step : (Fin r → Fin n → Bool) → List Bool → List Bool) => (∀ (U : Fin r → Fin n → Bool) (h : Fin r), (∑ q ∈ Finset.range (r * L), if (next ((step U)^[q] [])).map Prod.fst = some h then 1 else 0) ≤ L) → (∑ U : Fin r → Fin n → Bool, (∏ h : Fin r, mu (U h)) * (if ∀ h : Fin r, P (U h) = some (guess ((step U)^[r * L] []) h) then (1 : ℝ) else 0)) ≤ beta ^ r) (fun U hist => match next hist with | none => hist | some (h, j) => hist ++ [U h j]))

theorem Tree.count_next_le_depth {r n : ℕ}
    (T : Tree (Fin r × Fin n) (Fin r → Bool))
    (U : Fin r → Fin n → Bool) (h : Fin r) (K : ℕ) :
    (∑ q ∈ Finset.range K,
      if (T.next ((T.step (fun p => U p.1 p.2))^[q] [])).map Prod.fst = some h
      then 1 else 0) ≤ T.depth := by
  classical
  calc
    _ ≤ ∑ q ∈ Finset.range K, if q < T.depth then 1 else 0 := by
      apply Finset.sum_le_sum
      intro q hq
      by_cases hd : q < T.depth
      · simp only [hd, if_true]
        split_ifs <;> omega
      · rw [T.next_iterate_eq_none _ (Nat.le_of_not_gt hd)]
        simp [hd]
    _ = ((Finset.range K).filter (fun q => q < T.depth)).card := by simp
    _ ≤ (Finset.range T.depth).card := by
      apply Finset.card_le_card
      intro q hq
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hq).2
    _ = T.depth := Finset.card_range _

/-- A tree with at most L target queries is an allowed capped-product algorithm. -/
theorem capped_tree (hc : CappedProduct) {n r L : ℕ} (hr : 1 ≤ r)
    (P : (Fin n → Bool) → Option Bool) (mu : (Fin n → Bool) → ℝ) (beta : ℝ)
    (hmu : ∀ a, 0 ≤ mu a) (hsum : ∑ a, mu a = 1)
    (hb0 : 0 ≤ beta) (hb1 : beta ≤ 1)
    (hhard : ∀ T : QueryComplexity.DecisionTree n, T.depth ≤ L →
      (∑ a, if P a = some (T.eval a) then mu a else 0) ≤ beta)
    (T : Tree (Fin r × Fin n) (Fin r → Bool)) (hT : T.depth ≤ L) :
    (∑ U : Fin r → Fin n → Bool, (∏ h, mu (U h)) *
      indicator (∀ h, P (U h) = some (T.eval (fun p => U p.1 p.2) h))) ≤ beta ^ r := by
  classical
  have hcap := hc n r L P mu beta hmu hsum hb0 hb1 hhard T.next
    (T.output (fun _ => false))
  have hs : (fun (U : Fin r → Fin n → Bool) (hist : List Bool) =>
      match T.next hist with
      | none => hist
      | some (h, j) => hist ++ [U h j]) =
      (fun U => T.step (fun p => U p.1 p.2)) := by
    funext U hist
    unfold Tree.step
    cases T.next hist with
    | none => rfl
    | some p => cases p; rfl
  rw [hs] at hcap
  change (∀ (U : Fin r → Fin n → Bool) (h : Fin r),
    (∑ q ∈ Finset.range (r * L),
      if (T.next ((T.step (fun p => U p.1 p.2))^[q] [])).map Prod.fst = some h
      then 1 else 0) ≤ L) → _ at hcap
  have hc' := hcap (fun U h => (T.count_next_le_depth U h (r * L)).trans hT)
  have hlength : T.depth ≤ r * L := hT.trans (by simpa using Nat.mul_le_mul_right L hr)
  simpa only [Tree.output_iterate T _ _ hlength, ← indicator_eq_ite] using hc'

end Submission.Obl.Quartic__randomized_totalization
