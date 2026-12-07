import Submission.Port.RealIrreducible
import Submission.Obl.localized_attachment_neutral_data.ComplexIntervals
import Submission.Obl.localized_attachment_neutral_data.AntiPolynomial

-- v4.36 port: noncomputable section
noncomputable section


open Polynomial
open scoped BigOperators ComplexConjugate

namespace Submission.Obl.localized_attachment_neutral_data
namespace ExactIntervals

def Rectangle.subsetCheck (a b : Rectangle) : Bool :=
  b.re.lo ≤ a.re.lo && a.re.hi ≤ b.re.hi && b.im.lo ≤ a.im.lo && a.im.hi ≤ b.im.hi

lemma Rectangle.mem_of_subsetCheck {a b : Rectangle} {z : ℂ}
    (h : a.subsetCheck b = true) (hz : a.Mem z) : b.Mem z := by
  simp only [Rectangle.subsetCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [Rectangle.Mem, Interval.mem_iff_scaled, Interval.mem_iff_scaled] at hz ⊢
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have h1r : (b.re.lo : ℝ) ≤ a.re.lo := by exact_mod_cast h1
  have h2r : (a.re.hi : ℝ) ≤ b.re.hi := by exact_mod_cast h2
  have h3r : (b.im.lo : ℝ) ≤ a.im.lo := by exact_mod_cast h3
  have h4r : (a.im.hi : ℝ) ≤ b.im.hi := by exact_mod_cast h4
  exact ⟨⟨h1r.trans hz.1.1, hz.1.2.trans h2r⟩, ⟨h3r.trans hz.2.1, hz.2.2.trans h4r⟩⟩

def rectangleSum (f : ℕ → Rectangle) : ℕ → Rectangle
  | 0 => .int 0
  | n + 1 => (rectangleSum f n).add (f n)

lemma rectangleSum_mem {f : ℕ → Rectangle} {g : ℕ → ℂ} (n : ℕ)
    (h : ∀ j < n, (f j).Mem (g j)) :
    (rectangleSum f n).Mem (∑ j ∈ Finset.range n, g j) := by
  induction n with
  | zero => simpa [rectangleSum] using Rectangle.mem_int 0
  | succ n ih =>
    rw [rectangleSum, Finset.sum_range_succ]
    exact Rectangle.mem_add (ih (fun j hj => h j (by omega))) (h n (by omega))

def polynomialCoefficientStep (C : Rectangle) (A : List Rectangle) (k : ℕ) : Rectangle :=
  (rectangleSum (fun j => ((A.getD j (.int 0)).conj).mul
    ((A.getD (k - j) (.int 0)).conj)) (k + 1)).add (if k = 0 then C else .int 0)

def polynomialCoefficientStepCheck (C : Rectangle) (A B : List Rectangle) : Bool :=
  (List.range B.length).all (fun k =>
    (polynomialCoefficientStep C A k).subsetCheck (B.getD k (.int 0)))

def CoefficientsEnclosed (A : List Rectangle) (P : ℂ[X]) : Prop :=
  ∀ k : ℕ, (A.getD k (.int 0)).Mem (P.coeff k)

lemma polynomialCoefficientStep_mem {C : Rectangle} {A : List Rectangle}
    {c : ℂ} {P : ℂ[X]} (hc : C.Mem c) (hA : CoefficientsEnclosed A P) (k : ℕ) :
    (polynomialCoefficientStep C A k).Mem (((P.map (starRingEnd ℂ)) ^ 2 + Polynomial.C c).coeff k) := by
  simp only [polynomialCoefficientStep, pow_two, coeff_add, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, coeff_map, coeff_C]
  apply Rectangle.mem_add
  · apply rectangleSum_mem
    intro j hj
    exact Rectangle.mem_mul (Rectangle.mem_conj (hA j)) (Rectangle.mem_conj (hA (k - j)))
  · split_ifs with hk
    · exact hc
    · simpa using Rectangle.mem_int 0

lemma polynomialCoefficientStepCheck_sound {C : Rectangle} {A B : List Rectangle}
    {c : ℂ} {n : ℕ} (hc : C.Mem c)
    (hA : CoefficientsEnclosed A (antiIteratePolynomial c n))
    (hlen : 2 ^ (n + 1) < B.length) (hcheck : polynomialCoefficientStepCheck C A B = true) :
    CoefficientsEnclosed B (antiIteratePolynomial c (n + 1)) := by
  intro k
  by_cases hk : k < B.length
  · exact Rectangle.mem_of_subsetCheck
      (List.all_eq_true.mp hcheck k (List.mem_range.mpr hk))
      (polynomialCoefficientStep_mem hc hA k)
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt hk),
      coeff_eq_zero_of_natDegree_lt ((antiIteratePolynomial_natDegree_le c (n + 1)).trans_lt
        (hlen.trans_le (Nat.le_of_not_gt hk)))]
    simpa using Rectangle.mem_int 0

lemma initial_coefficients_enclosed (c : ℂ) :
    CoefficientsEnclosed [.int 0, .int 1] (antiIteratePolynomial c 0) := by
  intro k
  rcases k with _ | k
  · simpa [antiIteratePolynomial] using Rectangle.mem_int 0
  rcases k with _ | k
  · simpa [antiIteratePolynomial] using Rectangle.mem_int 1
  · simpa [antiIteratePolynomial, List.getD_eq_default, coeff_X] using Rectangle.mem_int 0

/-- A rational norm upper bound, tested with integer arithmetic. -/
def Rectangle.normUpperCheck (A : Rectangle) (u : ℤ) : Bool :=
  0 ≤ u && A.normSq.hi * 1000000 ≤ u ^ 2 * scale

lemma Rectangle.norm_le_of_normUpperCheck {A : Rectangle} {z : ℂ} {u : ℤ}
    (hz : A.Mem z) (hu : A.normUpperCheck u = true) : ‖z‖ ≤ (u : ℝ) / 1000 := by
  simp only [Rectangle.normUpperCheck, Bool.and_eq_true, decide_eq_true_eq] at hu
  have h1 := (Rectangle.mem_normSq hz).2
  have hu0 : (0 : ℝ) ≤ u := by exact_mod_cast hu.1
  have hu1 : (A.normSq.hi : ℝ) * 1000000 ≤ (u : ℝ) ^ 2 * (scale : ℝ) := by
    exact_mod_cast hu.2
  rw [real, le_div_iff₀ scale_pos] at h1
  norm_num only [scale] at h1 hu1
  have hh : ‖z‖ ^ 2 ≤ ((u : ℝ) / 1000) ^ 2 := by nlinarith [scale_pos]
  nlinarith [norm_nonneg z]

def Rectangle.normLowerCheck (A : Rectangle) (u : ℤ) : Bool :=
  0 ≤ u && u ^ 2 * scale ≤ A.normSq.lo * 1000000

lemma Rectangle.le_norm_of_normLowerCheck {A : Rectangle} {z : ℂ} {u : ℤ}
    (hz : A.Mem z) (hu : A.normLowerCheck u = true) : (u : ℝ) / 1000 ≤ ‖z‖ := by
  simp only [Rectangle.normLowerCheck, Bool.and_eq_true, decide_eq_true_eq] at hu
  have h1 := (Rectangle.mem_normSq hz).1
  have hu0 : (0 : ℝ) ≤ u := by exact_mod_cast hu.1
  have hu1 : (u : ℝ) ^ 2 * (scale : ℝ) ≤ (A.normSq.lo : ℝ) * 1000000 := by
    exact_mod_cast hu.2
  rw [real, div_le_iff₀ scale_pos] at h1
  norm_num only [scale] at h1 hu1
  have hh : ((u : ℝ) / 1000) ^ 2 ≤ ‖z‖ ^ 2 := by nlinarith [scale_pos]
  nlinarith [norm_nonneg z]

end ExactIntervals
end Submission.Obl.localized_attachment_neutral_data
