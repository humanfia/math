import Submission.Obl.Quartic__capped_product.Bellman

set_option autoImplicit false

namespace Submission.Obl.Quartic__capped_product

variable {n r : ℕ}

abbrev Input (n : ℕ) := Fin n → Bool
abbrev Weights (n r : ℕ) := Fin r → Input n → ℝ

def step (next : List Bool → Option (Fin r × Fin n)) (U : Fin r → Input n)
    (hist : List Bool) : List Bool :=
  match next hist with
  | none => hist
  | some (h, j) => hist ++ [U h j]

def count (next : List Bool → Option (Fin r × Fin n)) (U : Fin r → Input n)
    (q : ℕ) (hist : List Bool) (h : Fin r) : ℕ :=
  ∑ i ∈ Finset.range q, if (next ((step next U)^[i] hist)).map Prod.fst = some h then 1 else 0

lemma count_succ (next : List Bool → Option (Fin r × Fin n)) (U : Fin r → Input n)
    (q : ℕ) (hist : List Bool) (h : Fin r) :
    count next U (q + 1) hist h =
      (if (next hist).map Prod.fst = some h then 1 else 0) +
        count next U q (step next U hist) h := by
  unfold count
  rw [Finset.sum_range_succ']
  simp only [Function.iterate_zero_apply, Function.iterate_succ_apply]
  exact Nat.add_comm _ _

noncomputable def weightAt (w : Weights n r) (h : Fin r) (j : Fin n) (b : Bool) :
    Weights n r := Function.update w h (restrict (w h) j b)

lemma weightAt_nonneg (w : Weights n r) (hw : ∀ i a, 0 ≤ w i a)
    (h : Fin r) (j : Fin n) (b : Bool) : ∀ i a, 0 ≤ weightAt w h j b i a := by
  intro i a
  by_cases hi : i = h
  · subst i
    simpa only [weightAt, Function.update_self] using restrict_nonneg (w h) (hw h) j b a
  · simpa [weightAt, hi] using hw i a

lemma weightAt_support (w : Weights n r) (h : Fin r) (j : Fin n) (b : Bool)
    (U : Fin r → Input n) (hs : ∀ i, weightAt w h j b i (U i) ≠ 0) :
    (∀ i, w i (U i) ≠ 0) ∧ U h j = b := by
  have hh := hs h
  simp only [weightAt, Function.update_self, restrict] at hh
  have hb : U h j = b := by
    by_contra hn
    simp [hn] at hh
  refine ⟨?_, hb⟩
  intro i
  by_cases hi : i = h
  · subst i
    simpa [hb] using hh
  · simpa [weightAt, hi] using hs i

lemma prod_weightAt (w : Weights n r) (h : Fin r) (j : Fin n) (b : Bool)
    (U : Fin r → Input n) :
    (∏ i, weightAt w h j b i (U i)) = if U h j = b then ∏ i, w i (U i) else 0 := by
  classical
  by_cases hb : U h j = b
  · rw [if_pos hb]
    apply Finset.prod_congr rfl
    intro i _
    by_cases hi : i = h
    · subst i
      simp [weightAt, restrict, hb]
    · simp [weightAt, hi]
  · rw [if_neg hb]
    apply Finset.prod_eq_zero (Finset.mem_univ h)
    simp [weightAt, restrict, hb]

noncomputable def reward (P : Input n → Option Bool) (g : Fin r → Bool)
    (U : Fin r → Input n) : ℝ := if ∀ h, P (U h) = some (g h) then 1 else 0

noncomputable def expectation (P : Input n → Option Bool)
    (next : List Bool → Option (Fin r × Fin n)) (guess : List Bool → Fin r → Bool)
    (q : ℕ) (hist : List Bool) (w : Weights n r) : ℝ :=
  ∑ U : Fin r → Input n, (∏ h, w h (U h)) *
    reward P (guess ((step next U)^[q] hist)) U

lemma expectation_zero (P : Input n → Option Bool)
    (next : List Bool → Option (Fin r × Fin n)) (guess : List Bool → Fin r → Bool)
    (hist : List Bool) (w : Weights n r) :
    expectation P next guess 0 hist w =
      ∏ h, score P (w h) (.leaf (guess hist h)) := by
  classical
  unfold expectation score
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro U _
  change ((∏ h, w h (U h)) *
      (if ∀ h, P (U h) = some (guess hist h) then (1 : ℝ) else 0)) =
    ∏ i, if P (U i) = some (guess hist i) then w i (U i) else 0
  rw [Fintype.prod_ite_zero]
  split_ifs <;> simp_all

lemma expectation_none (P : Input n → Option Bool)
    (next : List Bool → Option (Fin r × Fin n)) (guess : List Bool → Fin r → Bool)
    (q : ℕ) (hist : List Bool) (w : Weights n r) (hn : next hist = none) :
    expectation P next guess (q + 1) hist w = expectation P next guess q hist w := by
  unfold expectation
  simp only [Function.iterate_succ_apply, step, hn]

lemma expectation_query (P : Input n → Option Bool)
    (next : List Bool → Option (Fin r × Fin n)) (guess : List Bool → Fin r → Bool)
    (q : ℕ) (hist : List Bool) (w : Weights n r)
    (h : Fin r) (j : Fin n) (hn : next hist = some (h, j)) :
    expectation P next guess (q + 1) hist w =
      expectation P next guess q (hist ++ [false]) (weightAt w h j false) +
      expectation P next guess q (hist ++ [true]) (weightAt w h j true) := by
  classical
  unfold expectation
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro U _
  rw [prod_weightAt, prod_weightAt]
  cases hb : U h j <;>
    simp [Function.iterate_succ_apply, step, hn, hb]

lemma prod_update_add_le (v : Fin r → ℝ) (hv : ∀ i, 0 ≤ v i)
    (h : Fin r) (a b : ℝ) (hab : a + b ≤ v h) :
    (∏ i, Function.update v h a i) + (∏ i, Function.update v h b i) ≤ ∏ i, v i := by
  classical
  rw [Finset.prod_update_of_mem (Finset.mem_univ h),
    Finset.prod_update_of_mem (Finset.mem_univ h), ← add_mul,
    Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ h) v]
  exact mul_le_mul_of_nonneg_right hab (Finset.prod_nonneg fun i _ => hv i)

lemma potential_query (P : Input n → Option Bool) (w : Weights n r)
    (hw : ∀ i a, 0 ≤ w i a) (k : Fin r → ℕ) (h : Fin r) (j : Fin n) (hk : 0 < k h) :
    (∏ i, value P (Function.update k h (k h - 1) i) (weightAt w h j false i)) +
      (∏ i, value P (Function.update k h (k h - 1) i) (weightAt w h j true i)) ≤
        ∏ i, value P (k i) (w i) := by
  classical
  have heq (b : Bool) :
      (fun i => value P (Function.update k h (k h - 1) i) (weightAt w h j b i)) =
        Function.update (fun i => value P (k i) (w i)) h
          (value P (k h - 1) (restrict (w h) j b)) := by
    funext i
    by_cases hi : i = h
    · subst i
      simp [weightAt]
    · simp [weightAt, hi]
  simp_rw [heq]
  apply prod_update_add_le _ (fun i => value_nonneg P (w i) (hw i) _) h
  have hd : k h - 1 + 1 = k h := by omega
  simpa only [hd] using value_query P (w h) (hw h) (k h - 1) j

end Submission.Obl.Quartic__capped_product
