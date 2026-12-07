import Mathlib

/--
Let $x^{(n)} = x(x-1)\cdots(x-n+1)$ for $n$ a positive integer and let $x^{(0)} = 1.$ Prove that \[ (x+y)^{(n)} = \sum_{k=0}^n {n \choose k} x^{(k)} y^{(n-k)}. \]
-/
theorem putnam_1962_b1
(p : ℕ → ℝ → ℝ)
(x y : ℝ)
(n : ℕ)
(h0 : p 0 = fun x : ℝ => 1)
(hp : ∀ n > 0, p n = fun x : ℝ => ∏ i ∈ Finset.range n, (x - i))
: p n (x+y) = ∑ k ∈ Finset.range (n+1), Nat.choose n k * (p k x) * (p (n - k) y) :=
by
  classical
  have hp_eq : ∀ m z, p m z = (descPochhammer Real m).eval z := by
    intro m z
    cases m with
    | zero =>
        simpa using congr_fun h0 z
    | succ m =>
        simpa [descPochhammer_eval_eq_prod_range] using congr_fun (hp (m + 1) (by omega)) z
  have hsmeval : ∀ m z, (descPochhammer Int m).smeval z = (descPochhammer Real m).eval z := by
    intro m z
    calc
      (descPochhammer Int m).smeval z = (ascPochhammer Nat m).smeval (z - m + 1) := by
        exact Polynomial.descPochhammer_smeval_eq_ascPochhammer z m
      _ = (ascPochhammer Real m).eval (z - m + 1) := by
        exact Polynomial.ascPochhammer_smeval_eq_eval (z - m + 1) m
      _ = (descPochhammer Real m).eval z := by
        exact (descPochhammer_eval_eq_ascPochhammer Real z m).symm
  calc
    p n (x + y) = (descPochhammer Real n).eval (x + y) := hp_eq n (x + y)
    _ = (descPochhammer Int n).smeval (x + y) := (hsmeval n (x + y)).symm
    _ = ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
        Nat.choose n ij.1 *
          ((descPochhammer Int ij.1).smeval x * (descPochhammer Int ij.2).smeval y) := by
        exact Ring.descPochhammer_smeval_add n (Commute.all x y)
    _ = ∑ k ∈ Finset.range (n + 1),
        Nat.choose n k *
          ((descPochhammer Int k).smeval x * (descPochhammer Int (n - k)).smeval y) := by
        simpa [Nat.succ_eq_add_one] using
          (Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun i j => (Nat.choose n i : Real) *
              ((descPochhammer Int i).smeval x * (descPochhammer Int j).smeval y)) n)
    _ = ∑ k ∈ Finset.range (n + 1), Nat.choose n k * (p k x) * (p (n - k) y) := by
        refine Finset.sum_congr rfl ?_
        intro k _hk
        rw [hsmeval k x, hsmeval (n - k) y, (hp_eq k x).symm, (hp_eq (n - k) y).symm]
        ring
