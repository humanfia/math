import Submission.Lib.HS304SphereWittInputs

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Submission.Obl.hs304_semialgebraic_unit_push

open Submission.Lib.HS304SphereWittInputs
open MvPolynomial

noncomputable section

variable {ι κ : Type}

/-- A nonstrict inequality is a Boolean combination of strict inequalities. -/
theorem polynomialSet_nonnegative (p : MvPolynomial ι ℝ) :
    PolynomialSet ι {x | 0 ≤ eval x p} := by
  convert (PolynomialSet.positive (-p)).compl using 1
  ext x
  simp

/-- Polynomial sets are preserved by selecting or repeating coordinates. -/
theorem polynomialSet_coordinate_preimage (e : ι → κ) {s : Set (ι → ℝ)}
    (hs : PolynomialSet ι s) :
    PolynomialSet κ {x | (fun i => x (e i)) ∈ s} := by
  induction hs with
  | positive p =>
      convert PolynomialSet.positive (rename e p) using 1
      ext x
      change (0 < eval (x ∘ e) p) ↔ (0 < eval x (rename e p))
      rw [eval_rename]
  | compl hs ih => exact ih.compl
  | inter hs ht ihs iht => exact ihs.inter iht
  | union hs ht ihs iht => exact ihs.union iht

private theorem add_sqrt_pos_iff (q a b : ℝ) (hq : 0 < q) :
    0 < a + Real.sqrt q * b ↔
      (0 < a ∧ 0 ≤ b) ∨
      (0 < b ∧ (0 ≤ a ∨ a ^ 2 < q * b ^ 2)) ∨
      (0 < a ∧ q * b ^ 2 < a ^ 2) := by
  let c := Real.sqrt q * b
  have hr : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq
  have hc : c ^ 2 = q * b ^ 2 := by
    dsimp [c]
    rw [mul_pow, Real.sq_sqrt hq.le]
  have hb0 : 0 ≤ c ↔ 0 ≤ b := mul_nonneg_iff_of_pos_left hr
  have hbp : 0 < c ↔ 0 < b := mul_pos_iff_of_pos_left hr
  change 0 < a + c ↔ _
  rw [← hc, ← hb0, ← hbp]
  constructor
  · intro h
    by_cases ha : 0 < a
    · by_cases hc0 : 0 ≤ c
      · exact Or.inl ⟨ha, hc0⟩
      · right; right
        refine ⟨ha, ?_⟩
        have hca : -c < a := by linarith
        have hs := (sq_lt_sq₀ (by linarith : 0 ≤ -c) ha.le).mpr hca
        simpa only [neg_sq] using hs
    · right; left
      have hcp : 0 < c := by linarith
      refine ⟨hcp, Or.inr ?_⟩
      have hac : -a < c := by linarith
      have hs := (sq_lt_sq₀ (by linarith : 0 ≤ -a) hcp.le).mpr hac
      simpa only [neg_sq] using hs
  · rintro (⟨ha, hc0⟩ | ⟨hcp, ha | hs⟩ | ⟨ha, hs⟩)
    · linarith
    · linarith
    · by_cases ha : 0 ≤ a
      · linarith
      · have hac : -a < c := by
          apply (sq_lt_sq₀ (by linarith : 0 ≤ -a) hcp.le).mp
          simpa only [neg_sq] using hs
        linarith
    · by_cases hc0 : 0 ≤ c
      · linarith
      · have hca : -c < a := by
          apply (sq_lt_sq₀ (by linarith : 0 ≤ -c) ha.le).mp
          simpa only [neg_sq] using hs
        linarith

/-- Positivity of a linear expression in one positive square root requires
only polynomial sign tests. -/
theorem polynomialSet_add_sqrt_positive (q a b : MvPolynomial ι ℝ) :
    PolynomialSet ι {x | 0 < eval x q ∧
      0 < eval x a + Real.sqrt (eval x q) * eval x b} := by
  let P := (PolynomialSet.positive a).inter (polynomialSet_nonnegative b)
  let Q := (PolynomialSet.positive b).inter
    ((polynomialSet_nonnegative a).union (PolynomialSet.positive (q * b ^ 2 - a ^ 2)))
  let R := (PolynomialSet.positive a).inter
    (PolynomialSet.positive (a ^ 2 - q * b ^ 2))
  convert (PolynomialSet.positive q).inter (P.union (Q.union R)) using 1
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_union, eval_sub,
    eval_mul, eval_pow, sub_pos]
  by_cases hq : 0 < eval x q
  · exact and_congr_right fun _ => add_sqrt_pos_iff _ _ _ hq
  · simp [hq]

/-- A function represented by a rational expression in one square root,
with polynomial numerator coefficients and a positive polynomial denominator. -/
def SqrtRational (q : MvPolynomial ι ℝ) (f : (ι → ℝ) → ℝ) : Prop :=
  ∃ a b c : MvPolynomial ι ℝ,
    (∀ x, 0 < eval x q → 0 < eval x c) ∧
    ∀ x, 0 < eval x q →
      f x * eval x c = eval x a + Real.sqrt (eval x q) * eval x b

namespace SqrtRational

variable {q : MvPolynomial ι ℝ} {f g : (ι → ℝ) → ℝ}

theorem constant (q : MvPolynomial ι ℝ) (r : ℝ) :
    SqrtRational q (fun _ => r) := by
  refine ⟨C r, 0, 1, ?_, ?_⟩ <;> simp

theorem polynomial (q p : MvPolynomial ι ℝ) :
    SqrtRational q (fun x => eval x p) := by
  refine ⟨p, 0, 1, ?_, ?_⟩ <;> simp

theorem add (hf : SqrtRational q f) (hg : SqrtRational q g) :
    SqrtRational q (fun x => f x + g x) := by
  obtain ⟨a, b, c, hc, hf⟩ := hf
  obtain ⟨a', b', c', hc', hg⟩ := hg
  refine ⟨a * c' + a' * c, b * c' + b' * c, c * c', ?_, ?_⟩
  · intro x hx
    simpa only [eval_mul] using mul_pos (hc x hx) (hc' x hx)
  · intro x hx
    calc
      (f x + g x) * eval x (c * c') =
          (f x * eval x c) * eval x c' + (g x * eval x c') * eval x c := by
        simp only [eval_mul]; ring
      _ = _ := by rw [hf x hx, hg x hx]; simp only [eval_add, eval_mul]; ring

theorem mul (hf : SqrtRational q f) (hg : SqrtRational q g) :
    SqrtRational q (fun x => f x * g x) := by
  obtain ⟨a, b, c, hc, hf⟩ := hf
  obtain ⟨a', b', c', hc', hg⟩ := hg
  refine ⟨a * a' + q * b * b', a * b' + b * a', c * c', ?_, ?_⟩
  · intro x hx
    simpa only [eval_mul] using mul_pos (hc x hx) (hc' x hx)
  · intro x hx
    calc
      (f x * g x) * eval x (c * c') =
          (f x * eval x c) * (g x * eval x c') := by simp only [eval_mul]; ring
      _ = _ := by
        rw [hf x hx, hg x hx]
        simp only [eval_add, eval_mul]
        linear_combination eval x b * eval x b' * Real.sq_sqrt hx.le

/-- Polynomial evaluation preserves the same quadratic rational extension. -/
theorem polynomial_eval (u : (ι → ℝ) → (κ → ℝ))
    (hu : ∀ k, SqrtRational q (fun x => u x k)) (p : MvPolynomial κ ℝ) :
    SqrtRational q (fun x => MvPolynomial.eval (u x) p) := by
  induction p using MvPolynomial.induction_on with
  | C r => simpa only [eval_C] using constant q r
  | add p r hp hr => simpa only [eval_add] using hp.add hr
  | mul_X p k hp => simpa only [eval_mul, eval_X] using hp.mul (hu k)

/-- Strict positivity of a quadratic rational function is polynomial on the
positive square-root domain. -/
theorem positive (hf : SqrtRational q f) :
    PolynomialSet ι {x | 0 < eval x q ∧ 0 < f x} := by
  obtain ⟨a, b, c, hc, hf⟩ := hf
  convert polynomialSet_add_sqrt_positive q a b using 1
  ext x
  by_cases hx : 0 < eval x q
  · simp only [Set.mem_ofPred_eq, hx, true_and]
    rw [← hf x hx]
    exact (mul_pos_iff_of_pos_right (hc x hx)).symm
  · simp [hx]

end SqrtRational

/-- Pullback along a quadratic rational map preserves polynomial sets after
restricting to the positive square-root domain. -/
theorem polynomialSet_sqrt_preimage (q : MvPolynomial ι ℝ)
    (u : (ι → ℝ) → (κ → ℝ))
    (hu : ∀ k, SqrtRational q (fun x => u x k))
    {s : Set (κ → ℝ)} (hs : PolynomialSet κ s) :
    PolynomialSet ι {x | 0 < eval x q ∧ u x ∈ s} := by
  induction hs with
  | positive p => exact (SqrtRational.polynomial_eval u hu p).positive
  | compl hs ih =>
      convert (PolynomialSet.positive q).inter ih.compl using 1
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_inter_iff]
      tauto
  | inter hs ht ihs iht =>
      convert ihs.inter iht using 1
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
      tauto
  | union hs ht ihs iht =>
      convert ihs.union iht using 1
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_union]
      tauto

/-- Squared source norm, expressed in the ambient graph coordinates. -/
def sourceSquareNorm (n m : ℕ) : MvPolynomial (Fin n ⊕ Fin m) ℝ :=
  ∑ i : Fin n, X (Sum.inl i) ^ 2

theorem eval_sourceSquareNorm (n m : ℕ) (x : (Fin n ⊕ Fin m) → ℝ) :
    eval x (sourceSquareNorm n m) = ∑ i : Fin n, x (Sum.inl i) ^ 2 := by
  simp [sourceSquareNorm]

/-- Radial normalization on the source coordinates, leaving the target
coordinates available to test the original graph. -/
def radialCoordinates (n m : ℕ) (x : (Fin n ⊕ Fin m) → ℝ) :
    (Fin n ⊕ Fin m) → ℝ :=
  Sum.elim (fun i => x (Sum.inl i) / Real.sqrt (∑ k : Fin n, x (Sum.inl k) ^ 2))
    (fun i => x (Sum.inr i))

theorem sqrtRational_radialCoordinates (n m : ℕ) (i : Fin n ⊕ Fin m) :
    SqrtRational (sourceSquareNorm n m) (fun x => radialCoordinates n m x i) := by
  cases i with
  | inl i =>
      refine ⟨0, X (Sum.inl i), sourceSquareNorm n m, ?_, ?_⟩
      · exact fun x hx => hx
      · intro x hx
        simp only [eval_sourceSquareNorm] at hx ⊢
        simp only [radialCoordinates, Sum.elim_inl, map_zero, eval_X, zero_add]
        have hr : Real.sqrt (∑ k : Fin n, x (Sum.inl k) ^ 2) ≠ 0 :=
          ne_of_gt (Real.sqrt_pos.mpr hx)
        calc
          x (Sum.inl i) / Real.sqrt (∑ k : Fin n, x (Sum.inl k) ^ 2) *
              (∑ k : Fin n, x (Sum.inl k) ^ 2) =
            x (Sum.inl i) / Real.sqrt (∑ k : Fin n, x (Sum.inl k) ^ 2) *
              Real.sqrt (∑ k : Fin n, x (Sum.inl k) ^ 2) ^ 2 := by
                rw [Real.sq_sqrt hx.le]
          _ = _ := by field_simp
  | inr i =>
      simpa only [radialCoordinates, Sum.elim_inr, eval_X] using
        SqrtRational.polynomial (sourceSquareNorm n m) (X (Sum.inr i))

/-- The radial pullback of a polynomial set is polynomial away from the
zero source vector. -/
theorem polynomialSet_radial_preimage (n m : ℕ)
    {s : Set ((Fin n ⊕ Fin m) → ℝ)} (hs : PolynomialSet (Fin n ⊕ Fin m) s) :
    PolynomialSet (Fin n ⊕ Fin m)
      {x | 0 < ∑ k : Fin n, x (Sum.inl k) ^ 2 ∧ radialCoordinates n m x ∈ s} := by
  simpa only [eval_sourceSquareNorm] using
    polynomialSet_sqrt_preimage (sourceSquareNorm n m) (radialCoordinates n m)
      (sqrtRational_radialCoordinates n m) hs

end

end Submission.Obl.hs304_semialgebraic_unit_push
