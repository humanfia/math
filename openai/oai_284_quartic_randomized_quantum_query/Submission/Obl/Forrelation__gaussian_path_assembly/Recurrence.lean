import Submission.Obl.Forrelation__gaussian_path_assembly.Paths

namespace Submission.Obl.Forrelation__gaussian_path_assembly

open MeasureTheory ProbabilityTheory
open Submission.Lib.GaussianStein
open Submission.Lib.ForrelationSupport

/-- The local identity, with the explicit formulas packaged in their library names. -/
def Transfer (k t : ℕ) (f : (Coord k t → Bool) → ℝ) : Prop :=
  ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ∀ (h : Fin (k + 1)) (j : Fin (4 ^ t))
    (S : Finset (Coord k t)), finProdFinEquiv (h.castSucc, j) ∈ S →
    ∀ A : Noise k t → ℝ, Continuous A → (∃ M : ℝ, ∀ G, |A G| ≤ M) →
      (∀ G x, A (Function.update G (h, j) x) = A G) →
      (∫ G, A G * gaussianCDF (G (h,j)) * extensionDerivative f (point k t s G) S ∂γ k t) =
        ∑ b ∈ (Finset.univ : Finset (Fin (4 ^ t))).filter
          (fun b => finProdFinEquiv (h.succ, b) ∉ S),
          walsh t j b * ∫ G, A G * cdfSteinKernel (G (h,j)) *
            gaussianPDFReal 0 1 (chainRow (walsh t) G h b) *
            (if h.val = k then 1 else gaussianCDF (G (Fin.ofNat (k + 1) (h.val + 1), b))) *
            extensionDerivative f (point k t s G) (insert (finProdFinEquiv (h.succ,b)) S) ∂γ k t

noncomputable def pathTerm (k t : ℕ) (f : (Coord k t → Bool) → ℝ) (s : ℝ)
    (n : ℕ) (p : Fin (n + 1) → Fin (4 ^ t)) : ℝ :=
  ∫ G, prefixCoeff k t n p G * unmatched k t n (p (Fin.last n)) G *
    extensionDerivative f (point k t s G) (prefixSet k t n p) ∂γ k t

 theorem pathTerm_step (k t : ℕ) (f : (Coord k t → Bool) → ℝ) (hT : Transfer k t f)
    {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (n : ℕ) (hn : n ≤ k)
    (p : Fin (n + 1) → Fin (4 ^ t)) :
    pathTerm k t f s n p = ∑ b, pathTerm k t f s (n + 1) (Fin.snoc p b) := by
  classical
  have hval : (Fin.ofNat (k + 1) n).val = n := Nat.mod_eq_of_lt (by omega)
  have ht := hT s hs hs' (Fin.ofNat (k + 1) n) (p (Fin.last n))
    (prefixSet k t n p) (prefixSet_last k t n hn p) (prefixCoeff k t n p)
    (continuous_prefixCoeff k t n p) ⟨coeffBound t ^ n, abs_prefixCoeff_le k t n p⟩
    (prefixCoeff_invariant k t n hn p)
  have hfilt : (Finset.univ : Finset (Fin (4 ^ t))).filter
      (fun b => finProdFinEquiv ((Fin.ofNat (k + 1) n).succ,b) ∉ prefixSet k t n p) =
      Finset.univ := by
    apply Finset.filter_eq_self.mpr
    intro b _
    exact prefixSet_next_not_mem k t n hn p b
  rw [hfilt] at ht
  have hn' : n ≠ k + 1 := by omega
  change (∫ G, prefixCoeff k t n p G * unmatched k t n (p (Fin.last n)) G *
    extensionDerivative f (point k t s G) (prefixSet k t n p) ∂γ k t) = _
  simp only [unmatched, if_neg hn']
  rw [ht]
  apply Finset.sum_congr rfl
  intro b _
  rw [← integral_const_mul]
  unfold pathTerm
  apply integral_congr_ae
  filter_upwards [] with G
  rw [prefixCoeff_snoc, prefixSet_snoc k t n hn, Fin.snoc_last]
  simp only [unmatched, link, hval]
  have hh : n + 1 = k + 1 ↔ n = k := by omega
  simp only [hh]
  ring

 theorem pathTerm_full (k t : ℕ) (f : (Coord k t → Bool) → ℝ)
    (s : ℝ) (p : Fin (k + 2) → Fin (4 ^ t)) :
    pathTerm k t f s (k + 1) p =
      ∫ G, prefixCoeff k t (k + 1) p G *
        extensionDerivative f (point k t s G) (Submission.Lib.ForrelationSupport.pathSet p) ∂γ k t := by
  simp [pathTerm, unmatched, prefixSet_full]

 theorem pathTerm_zero (k t : ℕ) (f : (Coord k t → Bool) → ℝ)
    (s : ℝ) (p : Fin 1 → Fin (4 ^ t)) :
    pathTerm k t f s 0 p =
      ∫ G, gaussianCDF (G (0,p 0)) *
        extensionDerivative f (point k t s G) {finProdFinEquiv (0,p 0)} ∂γ k t := by
  simp [pathTerm, prefixCoeff, unmatched, prefixSet_zero]

 theorem integral_path_expansion (k t : ℕ) (f : (Coord k t → Bool) → ℝ)
    (hT : Transfer k t f) {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) :
    (∑ j : Fin (4 ^ t), ∫ G, gaussianCDF (G (0,j)) *
      extensionDerivative f (point k t s G) {finProdFinEquiv (0,j)} ∂γ k t) =
    ∑ p : Fin (k + 2) → Fin (4 ^ t), ∫ G, prefixCoeff k t (k + 1) p G *
      extensionDerivative f (point k t s G) (Submission.Lib.ForrelationSupport.pathSet p) ∂γ k t := by
  have hr := sum_paths_from_recurrence (pathTerm k t f s) (k + 1)
    (fun n hn p => pathTerm_step k t f hT hs hs' n (by omega) p)
  simp_rw [pathTerm_full, pathTerm_zero] at hr
  rw [← hr]
  exact (Equiv.sum_comp (Equiv.funUnique (Fin 1) (Fin (4 ^ t))) _).symm

 theorem abs_derivative_expectation_le (k t : ℕ) (f : (Coord k t → Bool) → ℝ)
    (hT : Transfer k t f) {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1)
    (B : ℝ) (hB : 0 ≤ B) (hlevel : ∀ y : Coord k t → ℝ,
      (∀ i, |y i| ≤ 1 / 2) → derivativeLevel (k + 2) f y ≤ B) :
    |∑ j : Fin (4 ^ t), ∫ G, gaussianCDF (G (0,j)) *
      extensionDerivative f (point k t s G) {finProdFinEquiv (0,j)} ∂γ k t| ≤
      coeffBound t ^ (k + 1) * B := by
  classical
  rw [integral_path_expansion k t f hT hs hs']
  have hi (p : Fin (k + 2) → Fin (4 ^ t)) := integrable_weighted_extension k t f hs hs'
    (Submission.Lib.ForrelationSupport.pathSet p) (prefixCoeff k t (k + 1) p)
    (continuous_prefixCoeff k t (k + 1) p) ⟨_, abs_prefixCoeff_le k t (k + 1) p⟩
  rw [← integral_finsetSum _ (fun p _ => hi p)]
  have hc : 0 ≤ coeffBound t ^ (k + 1) := by unfold coeffBound; positivity
  have hpoint (G : Noise k t) :
      |∑ p : Fin (k + 2) → Fin (4 ^ t), prefixCoeff k t (k + 1) p G *
        extensionDerivative f (point k t s G) (Submission.Lib.ForrelationSupport.pathSet p)| ≤
          coeffBound t ^ (k + 1) * B := by
    calc
      _ ≤ ∑ p : Fin (k + 2) → Fin (4 ^ t), |prefixCoeff k t (k + 1) p G *
        extensionDerivative f (point k t s G) (Submission.Lib.ForrelationSupport.pathSet p)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p : Fin (k + 2) → Fin (4 ^ t), coeffBound t ^ (k + 1) *
        |extensionDerivative f (point k t s G) (Submission.Lib.ForrelationSupport.pathSet p)| := by
        apply Finset.sum_le_sum
        intro p _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (abs_prefixCoeff_le k t (k + 1) p G) (abs_nonneg _)
      _ = coeffBound t ^ (k + 1) *
          ∑ p : Fin (k + 2) → Fin (4 ^ t),
            |extensionDerivative f (point k t s G) (Submission.Lib.ForrelationSupport.pathSet p)| :=
        (Finset.mul_sum _ _ _).symm
      _ ≤ coeffBound t ^ (k + 1) * derivativeLevel (k + 2) f (point k t s G) :=
        mul_le_mul_of_nonneg_left (sum_path_derivatives_le_level f (point k t s G)) hc
      _ ≤ _ := mul_le_mul_of_nonneg_left (hlevel _ (point_half k t hs hs' G)) hc
  calc
    _ ≤ ∫ G, |∑ p : Fin (k + 2) → Fin (4 ^ t), prefixCoeff k t (k + 1) p G *
        extensionDerivative f (point k t s G) (Submission.Lib.ForrelationSupport.pathSet p)| ∂γ k t :=
      abs_integral_le_integral_abs
    _ ≤ ∫ _G : Noise k t, coeffBound t ^ (k + 1) * B ∂γ k t := by
      apply integral_mono ((integrable_finsetSum _ (fun p _ => hi p)).abs) (integrable_const _)
      exact hpoint
    _ = _ := by simp

end Submission.Obl.Forrelation__gaussian_path_assembly
