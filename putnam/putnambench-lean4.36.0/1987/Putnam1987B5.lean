import Mathlib

open MvPolynomial Real Nat Filter Topology

/--
Let $O_n$ be the $n$-dimensional vector $(0,0,\cdots, 0)$. Let $M$ be a $2n \times n$ matrix of complex numbers such that whenever $(z_1, z_2, \dots, z_{2n})M = O_n$, with complex $z_i$, not all zero, then at least one of the $z_i$ is not real. Prove that for arbitrary real numbers $r_1, r_2, \dots, r_{2n}$, there are complex numbers $w_1, w_2, \dots, w_n$ such that
\[
\mathrm{re}\left[ M \left( \begin{array}{c} w_1 \\ \vdots \\ w_n \end{array} \right) \right] = \left( \begin{array}{c} r_1 \\ \vdots \\ r_{2n} \end{array} \right).
\]
(Note: if $C$ is a matrix of complex numbers, $\mathrm{re}(C)$ is the matrix whose entries are the real parts of the entries of $C$.)
-/
theorem putnam_1987_b5
(n : ℕ)
(npos : n > 0)
(M : Matrix (Fin (2 * n)) (Fin n) ℂ)
(hM : ∀ z : Matrix (Fin 1) (Fin (2 * n)) ℂ, z * M = 0 → (¬∀ i : Fin (2 * n), z 0 i = 0) → ∃ i : Fin (2 * n), (z 0 i).im ≠ 0)
: (∀ r : Matrix (Fin (2 * n)) (Fin 1) ℝ, ∃ w : Matrix (Fin n) (Fin 1) ℂ, ∀ i : (Fin (2 * n)), ((M * w) i 0).re = r i 0) :=
by
  classical
  have _ : n > 0 := npos
  let e : Fin (2 * n) ≃ Fin n ⊕ Fin n :=
    (finCongr (by omega : 2 * n = n + n)).trans finSumFinEquiv.symm
  let A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ := fun i k =>
    match e k with
    | Sum.inl j => (M i j).re
    | Sum.inr j => -(M i j).im
  have hleft : ∀ y : Fin (2 * n) → ℝ, Matrix.vecMul y A = 0 → y = 0 := by
    intro y hy
    let z : Matrix (Fin 1) (Fin (2 * n)) ℂ := fun _ i => (y i : ℂ)
    have hzM : z * M = 0 := by
      ext _ j
      have hre : ∑ i : Fin (2 * n), y i * (M i j).re = 0 := by
        have hcomp := congrFun hy (e.symm (Sum.inl j))
        simpa [A, Matrix.vecMul, dotProduct] using hcomp
      have him_neg : ∑ i : Fin (2 * n), y i * (-(M i j).im) = 0 := by
        have hcomp := congrFun hy (e.symm (Sum.inr j))
        simpa [A, Matrix.vecMul, dotProduct] using hcomp
      have him : ∑ i : Fin (2 * n), y i * (M i j).im = 0 := by
        have him_neg' : -(∑ i : Fin (2 * n), y i * (M i j).im) = 0 := by
          simpa [mul_neg] using him_neg
        exact neg_eq_zero.mp him_neg'
      apply Complex.ext
      · rw [Matrix.mul_apply]; simp [z, Complex.mul_re, hre]
      · rw [Matrix.mul_apply]; simp [z, Complex.mul_im, him]
    have hzall : ∀ i : Fin (2 * n), z 0 i = 0 := by
      by_contra hznot
      rcases hM z hzM hznot with ⟨i, hi⟩
      simp [z] at hi
    ext i
    have hi := congrArg Complex.re (hzall i)
    simpa [z] using hi
  have hAinjLinear : Function.Injective A.vecMulLinear := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro y hy
    exact hleft y (by simpa [Matrix.vecMulLinear_apply] using hy)
  have hAinj : Function.Injective (fun y : Fin (2 * n) → ℝ => Matrix.vecMul y A) := by
    simpa [Matrix.coe_vecMulLinear] using hAinjLinear
  have hAunit : IsUnit A := (Matrix.vecMul_injective_iff_isUnit (A := A)).1 hAinj
  have hAsurj : Function.Surjective A.mulVec :=
    (Matrix.mulVec_surjective_iff_isUnit (A := A)).2 hAunit
  intro r
  obtain ⟨x, hx⟩ := hAsurj (fun i : Fin (2 * n) => r i 0)
  let w : Matrix (Fin n) (Fin 1) ℂ := fun j _ =>
    Complex.mk (x (e.symm (Sum.inl j))) (x (e.symm (Sum.inr j)))
  refine ⟨w, ?_⟩
  intro i
  have hleft_expr :
      ((M * w) i 0).re =
        ∑ j : Fin n,
          ((M i j).re * x (e.symm (Sum.inl j)) -
            (M i j).im * x (e.symm (Sum.inr j))) := by
    rw [Matrix.mul_apply]; simp [w, Complex.mul_re]
  have hright_expr :
      A.mulVec x i =
        ∑ j : Fin n,
          ((M i j).re * x (e.symm (Sum.inl j)) -
            (M i j).im * x (e.symm (Sum.inr j))) := by
    calc
      A.mulVec x i = ∑ k : Fin (2 * n), A i k * x k := by
        rfl
      _ = ∑ s : Fin n ⊕ Fin n, A i (e.symm s) * x (e.symm s) := by
        refine Fintype.sum_equiv e (fun k : Fin (2 * n) => A i k * x k)
          (fun s : Fin n ⊕ Fin n => A i (e.symm s) * x (e.symm s)) ?_
        intro k
        simp
      _ =
          (∑ j : Fin n, (M i j).re * x (e.symm (Sum.inl j))) +
            ∑ j : Fin n, (-(M i j).im) * x (e.symm (Sum.inr j)) := by
        rw [Fintype.sum_sum_type]
        simp [A]
      _ = ∑ j : Fin n,
          ((M i j).re * x (e.symm (Sum.inl j)) -
            (M i j).im * x (e.symm (Sum.inr j))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl ?_
        intro j hj
        simp [sub_eq_add_neg]
  calc
    ((M * w) i 0).re =
        ∑ j : Fin n,
          ((M i j).re * x (e.symm (Sum.inl j)) -
            (M i j).im * x (e.symm (Sum.inr j))) := hleft_expr
    _ = A.mulVec x i := hright_expr.symm
    _ = r i 0 := congrFun hx i
