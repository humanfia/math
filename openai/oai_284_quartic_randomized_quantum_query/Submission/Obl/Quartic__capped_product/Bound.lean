import Submission.Obl.Quartic__capped_product.Protocol

set_option autoImplicit false

namespace Submission.Obl.Quartic__capped_product

variable {n r : ℕ}

lemma cap_after_query (next : List Bool → Option (Fin r × Fin n))
    (q : ℕ) (hist : List Bool) (w : Weights n r) (k : Fin r → ℕ)
    (h : Fin r) (j : Fin n) (hn : next hist = some (h, j))
    (hc : ∀ U : Fin r → Input n, (∀ i, w i (U i) ≠ 0) →
      ∀ i, count next U (q + 1) hist i ≤ k i) (b : Bool) :
    ∀ U : Fin r → Input n, (∀ i, weightAt w h j b i (U i) ≠ 0) →
      ∀ i, count next U q (hist ++ [b]) i ≤ Function.update k h (k h - 1) i := by
  intro U hs i
  obtain ⟨hs₀, hb⟩ := weightAt_support w h j b U hs
  have hh := hc U hs₀ i
  rw [count_succ] at hh
  simp only [step, hn, hb, Option.map_some, Prod.fst] at hh
  by_cases hi : i = h
  · subst i
    simp only [if_true, Function.update_self] at hh ⊢
    omega
  · simpa [hi, Ne.symm hi] using hh

lemma adaptive_bound (P : Input n → Option Bool)
    (next : List Bool → Option (Fin r × Fin n)) (guess : List Bool → Fin r → Bool) :
    ∀ (q : ℕ) (hist : List Bool) (w : Weights n r) (k : Fin r → ℕ),
      (∀ i a, 0 ≤ w i a) →
      (∀ U : Fin r → Input n, (∀ i, w i (U i) ≠ 0) →
        ∀ i, count next U q hist i ≤ k i) →
      expectation P next guess q hist w ≤ ∏ i, value P (k i) (w i) := by
  classical
  intro q
  induction q with
  | zero =>
    intro hist w k hw hc
    rw [expectation_zero]
    apply Finset.prod_le_prod₀
    · intro i _
      exact score_nonneg P (w i) (hw i) _
    · intro i _
      exact score_le_value P (w i) (hw i) (k i) _ (Nat.zero_le _)
  | succ q ih =>
    intro hist w k hw hc
    cases hn : next hist with
    | none =>
      rw [expectation_none P next guess q hist w hn]
      apply ih hist w k hw
      intro U hs i
      have hh := hc U hs i
      rw [count_succ] at hh
      simpa [step, hn] using hh
    | some hj =>
      obtain ⟨h, j⟩ := hj
      by_cases hk : k h = 0
      · have hz : expectation P next guess (q + 1) hist w = 0 := by
          unfold expectation
          apply Finset.sum_eq_zero
          intro U _
          have hp : (∏ i, w i (U i)) = 0 := by
            by_cases hs : ∀ i, w i (U i) ≠ 0
            · have hh := hc U hs h
              rw [count_succ] at hh
              simp only [hn, Option.map_some, Prod.fst, if_true, hk] at hh
              omega
            · push Not at hs
              obtain ⟨i, hi⟩ := hs
              exact Finset.prod_eq_zero (Finset.mem_univ i) hi
          rw [hp, zero_mul]
        rw [hz]
        exact Finset.prod_nonneg fun i _ => value_nonneg P (w i) (hw i) _
      · rw [expectation_query P next guess q hist w h j hn]
        apply (add_le_add
          (ih (hist ++ [false]) (weightAt w h j false)
            (Function.update k h (k h - 1))
            (weightAt_nonneg w hw h j false)
            (cap_after_query next q hist w k h j hn hc false))
          (ih (hist ++ [true]) (weightAt w h j true)
            (Function.update k h (k h - 1))
            (weightAt_nonneg w hw h j true)
            (cap_after_query next q hist w k h j hn hc true))).trans
        exact potential_query P w hw k h j (Nat.pos_of_ne_zero hk)

end Submission.Obl.Quartic__capped_product
