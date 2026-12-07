import Submission.Obl.Forrelation__gaussian_chain_signal.Chain

namespace Submission.Obl.Forrelation__gaussian_chain_signal

open MeasureTheory ProbabilityTheory
open scoped BigOperators

noncomputable def pathStatistic {n : ℕ} (k : ℕ) (H : Fin n → Fin n → ℝ)
    (z : Fin (k + 2) × Fin n → ℝ) : ℝ :=
  (∑ p : Fin (k + 2) → Fin n,
    (∏ h : Fin (k + 2), z (h, p h)) *
      (∏ h : Fin (k + 1), H (p h.castSucc) (p h.succ))) / (n : ℝ)

lemma measurable_linkIntegrand {n : ℕ} (H : Fin n → Fin n → ℝ) (g : ℝ → ℝ)
    (hg : Measurable g) (i j : Fin n) : Measurable (linkIntegrand H g i j) := by
  unfold linkIntegrand
  fun_prop

lemma abs_linkIntegrand_le_one {n : ℕ} (H : Fin n → Fin n → ℝ) (g : ℝ → ℝ)
    (hb : ∀ x, |g x| ≤ 1) (i j : Fin n) (X : Fin n → ℝ) :
    |linkIntegrand H g i j X| ≤ 1 := by
  rw [linkIntegrand, abs_mul]
  exact (mul_le_mul (hb _) (hb _) (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)

lemma integrable_chainMeans_prod {n : ℕ} (k : ℕ) (H : Fin n → Fin n → ℝ)
    (g : ℝ → ℝ) (hg : Measurable g) (hb : ∀ x, |g x| ≤ 1)
    (p : Fin (k + 2) → Fin n) :
    Integrable (fun G => ∏ h : Fin (k + 2), chainMeans k H g G (h, p h))
      (gaussian (Fin (k + 1) × Fin n)) := by
  simp_rw [chainMeans_prod]
  apply Integrable.of_bound (C := 1)
  · apply Measurable.aestronglyMeasurable
    apply Finset.measurable_prod
    intro h _
    exact (measurable_linkIntegrand H g hg _ _).comp (by fun_prop)
  · apply Filter.Eventually.of_forall
    intro G
    rw [Real.norm_eq_abs, Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _)
      (fun _ _ => abs_linkIntegrand_le_one H g hb _ _ _)

lemma integral_pathStatistic {n : ℕ} (k : ℕ) (H : Fin n → Fin n → ℝ)
    (g : ℝ → ℝ) (hg : Measurable g) (hb : ∀ x, |g x| ≤ 1) :
    (∫ G, pathStatistic k H (chainMeans k H g G)
      ∂gaussian (Fin (k + 1) × Fin n)) =
    (∑ p : Fin (k + 2) → Fin n,
      ∏ h : Fin (k + 1), H (p h.castSucc) (p h.succ) *
        linkMoment H g (p h.castSucc) (p h.succ)) / (n : ℝ) := by
  classical
  unfold pathStatistic
  rw [integral_div, integral_finsetSum]
  · congr 1
    apply Finset.sum_congr rfl
    intro p _
    rw [integral_mul_const, integral_chainMeans_prod, Finset.prod_mul_distrib]
    ring
  · intro p _
    exact (integrable_chainMeans_prod k H g hg hb p).mul_const _

lemma pathStatistic_signal_lower {n : ℕ} (hn : 0 < n) (k : ℕ)
    (H : Fin n → Fin n → ℝ) (g : ℝ → ℝ) (hg : Measurable g)
    (hb : ∀ x, |g x| ≤ 1) (c : ℝ) (hc : 0 ≤ c)
    (hlink : ∀ i j, c ≤ H i j * linkMoment H g i j) :
    (n : ℝ) ^ (k + 1) * c ^ (k + 1) ≤
      ∫ G, pathStatistic k H (chainMeans k H g G)
        ∂gaussian (Fin (k + 1) × Fin n) := by
  classical
  rw [integral_pathStatistic k H g hg hb]
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  apply (le_div_iff₀ hnR).mpr
  have hp : ∀ p : Fin (k + 2) → Fin n,
      c ^ (k + 1) ≤ ∏ h : Fin (k + 1),
        H (p h.castSucc) (p h.succ) * linkMoment H g (p h.castSucc) (p h.succ) := by
    intro p
    simpa using (Finset.prod_le_prod₀ (s := (Finset.univ : Finset (Fin (k + 1))))
      (f := fun _ => c) (fun _ _ => hc) (fun h _ => hlink (p h.castSucc) (p h.succ)))
  calc
    (n : ℝ) ^ (k + 1) * c ^ (k + 1) * n =
        (∑ _p : Fin (k + 2) → Fin n, c ^ (k + 1)) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
      rw [show k + 2 = (k + 1) + 1 by omega, pow_succ]
      ring
    _ ≤ _ := Finset.sum_le_sum (fun p _ => hp p)

end Submission.Obl.Forrelation__gaussian_chain_signal
