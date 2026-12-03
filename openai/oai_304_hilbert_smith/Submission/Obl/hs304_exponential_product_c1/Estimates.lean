import Mathlib

/-!
Quantitative estimates for multiplication in a chart.  In particular, a finite
product of small factors differs from their sum by a bound depending only on the
sum of the norms, not on the number of factors.
-/

namespace Submission.Obl.hs304_exponential_product_c1

section NormEstimates

variable {E : Type*} [NormedAddCommGroup E]

lemma norm_le_add_error (x y z : E) :
    ‖z‖ ≤ ‖x‖ + ‖y‖ + ‖z - (x + y)‖ := by
  calc
    ‖z‖ = ‖(x + y) + (z - (x + y))‖ := by congr 1; abel
    _ ≤ ‖x + y‖ + ‖z - (x + y)‖ := norm_add_le _ _
    _ ≤ ‖x‖ + ‖y‖ + ‖z - (x + y)‖ := by gcongr; exact norm_add_le _ _

lemma norm_of_quadratic_error {B : ℝ} {a b z : E}
    (herr : ‖b - (a + z)‖ ≤ B * ‖a‖ * ‖z‖)
    (ha : B * ‖a‖ ≤ 1 / 2) : ‖z‖ ≤ 2 * ‖b - a‖ := by
  have h : ‖z‖ ≤ ‖b - a‖ + B * ‖a‖ * ‖z‖ := by
    calc
      ‖z‖ = ‖(b - a) - (b - (a + z))‖ := by congr 1; abel
      _ ≤ ‖b - a‖ + ‖b - (a + z)‖ := norm_sub_le _ _
      _ ≤ ‖b - a‖ + B * ‖a‖ * ‖z‖ := by gcongr
  have hmul := mul_le_mul_of_nonneg_right ha (norm_nonneg z)
  nlinarith

lemma error_of_quadratic_error {B : ℝ} {a b z : E} (hB : 0 ≤ B)
    (herr : ‖b - (a + z)‖ ≤ B * ‖a‖ * ‖z‖)
    (ha : B * ‖a‖ ≤ 1 / 2) :
    ‖z - (b - a)‖ ≤ 2 * B * ‖a‖ * ‖b - a‖ := by
  calc
    ‖z - (b - a)‖ = ‖b - (a + z)‖ := by
      rw [← norm_neg]; congr 1; abel
    _ ≤ B * ‖a‖ * ‖z‖ := herr
    _ ≤ B * ‖a‖ * (2 * ‖b - a‖) := by
      gcongr
      exact norm_of_quadratic_error herr ha
    _ = 2 * B * ‖a‖ * ‖b - a‖ := by ring

end NormEstimates

section FiniteProducts

variable {E : Type*} [NormedAddCommGroup E]

lemma list_sum_map_range {F : Type*} [AddCommMonoid F] (f : ℕ → F) (n : ℕ) :
    ((List.range n).map f).sum = ∑ j ∈ Finset.range n, f j := by
  have hrange : (List.range n).toFinset = Finset.range n := by ext j; simp
  simpa only [hrange] using (List.sum_toFinset f (List.nodup_range (n := n))).symm

/-- Ordered multiplication in coordinates, with `0` as the empty product. -/
def coordinateProd (m : E → E → E) : List E → E
  | [] => 0
  | x :: xs => m x (coordinateProd m xs)

/-- The total size of a list of increments. -/
def normSum (xs : List E) : ℝ := (xs.map (fun x => ‖x‖)).sum

lemma normSum_nil : normSum ([] : List E) = 0 := rfl

lemma normSum_cons (x : E) (xs : List E) :
    normSum (x :: xs) = ‖x‖ + normSum xs := rfl

lemma normSum_nonneg (xs : List E) : 0 ≤ normSum xs := by
  exact List.sum_nonneg (by intro x hx; obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx; positivity)

lemma norm_le_normSum_of_mem {xs : List E} {x : E} (hx : x ∈ xs) :
    ‖x‖ ≤ normSum xs := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · simp only [normSum_cons]
      exact le_add_of_nonneg_right (normSum_nonneg ys)
    · exact (ih hx).trans (by
        rw [normSum_cons]
        exact le_add_of_nonneg_left (norm_nonneg y))

lemma normSum_map_le {ι : Type*} (xs : List ι) (f : ι → E) (C : ℝ)
    (h : ∀ x ∈ xs, ‖f x‖ ≤ C) : normSum (xs.map f) ≤ (xs.length : ℝ) * C := by
  induction xs with
  | nil => simp [normSum]
  | cons x xs ih =>
    have hx := h x (by simp)
    have htail := ih (fun y hy => h y (by simp [hy]))
    simp only [List.map_cons, normSum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    nlinarith

lemma norm_sum_map_sub_le {ι : Type*} (xs : List ι) (f g : ι → E) (C : ℝ)
    (h : ∀ x ∈ xs, ‖f x - g x‖ ≤ C) :
    ‖(xs.map f).sum - (xs.map g).sum‖ ≤ (xs.length : ℝ) * C := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have htail := ih (fun y hy => h y (by simp [hy]))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    calc
      ‖f x + (xs.map f).sum - (g x + (xs.map g).sum)‖ =
          ‖(f x - g x) + ((xs.map f).sum - (xs.map g).sum)‖ := by congr 1; abel
      _ ≤ ‖f x - g x‖ + ‖(xs.map f).sum - (xs.map g).sum‖ := norm_add_le _ _
      _ ≤ C + (xs.length : ℝ) * C := add_le_add hx htail
      _ = ((xs.length : ℝ) + 1) * C := by ring

lemma norm_sum_le_normSum (xs : List E) : ‖xs.sum‖ ≤ normSum xs := by
  induction xs with
  | nil => simp [normSum]
  | cons x xs ih =>
    simpa only [List.sum_cons, normSum_cons] using (norm_add_le x xs.sum).trans
      (add_le_add le_rfl ih)

/-- Accumulated quadratic error for any number of small factors. -/
lemma coordinateProd_error
    (m : E → E → E) (r B : ℝ) (hr : 0 < r) (hB : 0 ≤ B)
    (hm : ∀ x y : E, ‖x‖ < r → ‖y‖ < r →
      ‖m x y - (x + y)‖ ≤ B * ‖x‖ * ‖y‖)
    (xs : List E) (hsize : 2 * normSum xs < r) (hsmall : B * normSum xs ≤ 1) :
    ‖coordinateProd m xs - xs.sum‖ ≤ B * (normSum xs) ^ 2 ∧
      ‖coordinateProd m xs‖ ≤ 2 * normSum xs := by
  induction xs with
  | nil => simp [coordinateProd, normSum]
  | cons x xs ih =>
    have hS := normSum_nonneg xs
    have hx := norm_nonneg x
    have htail : 2 * normSum xs < r := by simp only [normSum_cons] at hsize; linarith
    have hBtail : B * normSum xs ≤ 1 := by
      have := mul_nonneg hB hx
      simp only [normSum_cons, mul_add] at hsmall
      linarith
    obtain ⟨herr, hnorm⟩ := ih htail hBtail
    have hxr : ‖x‖ < r := by simp only [normSum_cons] at hsize; linarith
    have hpr : ‖coordinateProd m xs‖ < r := hnorm.trans_lt htail
    have he := hm x (coordinateProd m xs) hxr hpr
    have herror :
        ‖coordinateProd m (x :: xs) - (x :: xs).sum‖ ≤
          B * (normSum (x :: xs)) ^ 2 := by
      calc
        ‖coordinateProd m (x :: xs) - (x :: xs).sum‖ =
            ‖(m x (coordinateProd m xs) - (x + coordinateProd m xs)) +
              (coordinateProd m xs - xs.sum)‖ := by
                simp only [coordinateProd, List.sum_cons]
                congr 1
                abel
        _ ≤ ‖m x (coordinateProd m xs) - (x + coordinateProd m xs)‖ +
              ‖coordinateProd m xs - xs.sum‖ := norm_add_le _ _
        _ ≤ B * ‖x‖ * ‖coordinateProd m xs‖ + B * (normSum xs) ^ 2 := by gcongr
        _ ≤ B * ‖x‖ * (2 * normSum xs) + B * (normSum xs) ^ 2 := by gcongr
        _ ≤ B * (normSum (x :: xs)) ^ 2 := by
          rw [normSum_cons]
          nlinarith [mul_nonneg hB (sq_nonneg ‖x‖)]
    refine ⟨herror, ?_⟩
    have hSt := normSum_nonneg (x :: xs)
    have hquad : B * (normSum (x :: xs)) ^ 2 ≤ normSum (x :: xs) := by
      nlinarith [mul_le_mul_of_nonneg_right hsmall hSt]
    calc
      ‖coordinateProd m (x :: xs)‖ ≤ ‖(x :: xs).sum‖ +
          ‖coordinateProd m (x :: xs) - (x :: xs).sum‖ := by
        simpa only [add_sub_cancel] using
          norm_add_le (x :: xs).sum (coordinateProd m (x :: xs) - (x :: xs).sum)
      _ ≤ normSum (x :: xs) + B * (normSum (x :: xs)) ^ 2 :=
        add_le_add (norm_sum_le_normSum _) herror
      _ ≤ 2 * normSum (x :: xs) := by linarith

end FiniteProducts

end Submission.Obl.hs304_exponential_product_c1
