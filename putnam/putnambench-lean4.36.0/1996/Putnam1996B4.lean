import Mathlib

open Nat

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

private lemma putnam_1996_b4_odd_injective :
    Function.Injective (fun n : ℕ => 2 * n + 1) := by
  intro a b h
  nlinarith

private lemma putnam_1996_b4_sin_series_summable
    (A : Matrix (Fin 2) (Fin 2) ℝ) :
    Summable fun n : ℕ =>
      ((-(1 : ℝ)) ^ n / ((2 * n + 1).factorial : ℝ)) • A ^ (2 * n + 1) := by
  have hnorm : Summable fun n : ℕ =>
      ‖((((2 * n + 1).factorial : ℝ)⁻¹) • A ^ (2 * n + 1))‖ := by
    have h := (NormedSpace.norm_expSeries_summable'
      (𝕂 := ℝ) (𝔸 := Matrix (Fin 2) (Fin 2) ℝ) A).comp_injective
        (i := fun n : ℕ => 2 * n + 1) putnam_1996_b4_odd_injective
    simpa [Function.comp_def] using h
  refine Summable.of_norm_bounded hnorm ?_
  intro n
  have hcoeff :
      ‖(-(1 : ℝ)) ^ n / ((2 * n + 1).factorial : ℝ)‖ =
        ‖(((2 * n + 1).factorial : ℝ)⁻¹)‖ := by
    rw [div_eq_mul_inv, norm_mul, norm_inv]
    simp
  rw [norm_smul, norm_smul, hcoeff]

private lemma putnam_1996_b4_sin_series_commute
    (A : Matrix (Fin 2) (Fin 2) ℝ) :
    A * (∑' n : ℕ,
        ((-(1 : ℝ)) ^ n / ((2 * n + 1).factorial : ℝ)) • A ^ (2 * n + 1)) =
      (∑' n : ℕ,
        ((-(1 : ℝ)) ^ n / ((2 * n + 1).factorial : ℝ)) • A ^ (2 * n + 1)) * A := by
  let f : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun n =>
    ((-(1 : ℝ)) ^ n / ((2 * n + 1).factorial : ℝ)) • A ^ (2 * n + 1)
  have hf : Summable f := by
    simpa [f] using putnam_1996_b4_sin_series_summable A
  let L : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
    LinearMap.toContinuousLinearMap (LinearMap.mulLeft ℝ A)
  let R : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
    LinearMap.toContinuousLinearMap (LinearMap.mulRight ℝ A)
  calc
    A * (∑' n : ℕ,
        ((-(1 : ℝ)) ^ n / ((2 * n + 1).factorial : ℝ)) • A ^ (2 * n + 1))
        = L (∑' n : ℕ, f n) := by rfl
    _ = ∑' n : ℕ, L (f n) := by
      rw [ContinuousLinearMap.map_tsum L hf]
    _ = ∑' n : ℕ, R (f n) := by
      apply tsum_congr
      intro n
      simp [L, R, f, LinearMap.mulLeft, LinearMap.mulRight]
      rw [← pow_succ' A (2 * n + 1), ← pow_succ A (2 * n + 1)]
    _ = R (∑' n : ℕ, f n) := by
      rw [ContinuousLinearMap.map_tsum R hf]
    _ = (∑' n : ℕ,
        ((-(1 : ℝ)) ^ n / ((2 * n + 1).factorial : ℝ)) • A ^ (2 * n + 1)) * A := by
      rfl

private def putnam_1996_b4_tri (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![a, b; 0, a]

private lemma putnam_1996_b4_tri_pow_succ (a b : ℝ) : ∀ n : ℕ,
    (putnam_1996_b4_tri a b) ^ (n + 1) =
      !![a ^ (n + 1), ((n + 1 : ℕ) : ℝ) * a ^ n * b; 0, a ^ (n + 1)] := by
  intro n
  induction n with
  | zero =>
      ext i j
      fin_cases i <;> fin_cases j <;> simp [putnam_1996_b4_tri]
  | succ n ih =>
      rw [pow_succ]
      rw [ih]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [putnam_1996_b4_tri, Matrix.mul_apply]
      all_goals ring_nf

private lemma putnam_1996_b4_odd_factorial_cancel (a b : ℝ) (n : ℕ) :
    ((-(1 : ℝ)) ^ n / ((2 * n + 1).factorial : ℝ)) *
        ((2 * (n : ℝ) + 1) * a ^ (2 * n) * b) =
      b * ((-(1 : ℝ)) ^ n * a ^ (2 * n) / ((2 * n).factorial : ℝ)) := by
  have hk : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
  have hf : (((2 * n).factorial : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * n))
  have hfact :
      (((2 * n + 1).factorial : ℕ) : ℝ) =
        (2 * (n : ℝ) + 1) * (((2 * n).factorial : ℕ) : ℝ) := by
    norm_num [show (2 * n + 1).factorial = (2 * n + 1) * (2 * n).factorial by
      simpa [Nat.succ_eq_add_one] using Nat.factorial_succ (2 * n)]
  rw [hfact]
  field_simp [hk, hf]

private lemma putnam_1996_b4_tri_sin_00 (a b : ℝ) :
    (∑' n : ℕ, ((-(1 : ℝ)) ^ n / ((2 * n + 1).factorial : ℝ)) •
        (putnam_1996_b4_tri a b) ^ (2 * n + 1)) 0 0 = Real.sin a := by
  let f : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun n =>
    ((-(1 : ℝ)) ^ n / ((2 * n + 1).factorial : ℝ)) •
      (putnam_1996_b4_tri a b) ^ (2 * n + 1)
  have hf : Summable f := by
    simpa [f] using putnam_1996_b4_sin_series_summable (putnam_1996_b4_tri a b)
  change (∑' n : ℕ, f n) 0 0 = Real.sin a
  have happly : (∑' n : ℕ, f n) 0 0 = ∑' n : ℕ, f n 0 0 := by
    refine (congrFun (Pi.tsum_apply (f := fun n => (f n : Fin 2 → Fin 2 → ℝ)) hf (x := 0)) 0).trans ?_
    exact Pi.tsum_apply ((Pi.summable.mp hf) 0)
  rw [happly]
  rw [Real.sin_eq_tsum]
  apply tsum_congr
  intro n
  dsimp [f]
  rw [putnam_1996_b4_tri_pow_succ a b (2 * n)]
  simp
  ring

private lemma putnam_1996_b4_tri_sin_01 (a b : ℝ) :
    (∑' n : ℕ, ((-(1 : ℝ)) ^ n / ((2 * n + 1).factorial : ℝ)) •
        (putnam_1996_b4_tri a b) ^ (2 * n + 1)) 0 1 = b * Real.cos a := by
  let f : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun n =>
    ((-(1 : ℝ)) ^ n / ((2 * n + 1).factorial : ℝ)) •
      (putnam_1996_b4_tri a b) ^ (2 * n + 1)
  have hf : Summable f := by
    simpa [f] using putnam_1996_b4_sin_series_summable (putnam_1996_b4_tri a b)
  change (∑' n : ℕ, f n) 0 1 = b * Real.cos a
  have happly : (∑' n : ℕ, f n) 0 1 = ∑' n : ℕ, f n 0 1 := by
    refine (congrFun (Pi.tsum_apply (f := fun n => (f n : Fin 2 → Fin 2 → ℝ)) hf (x := 0)) 1).trans ?_
    exact Pi.tsum_apply ((Pi.summable.mp hf) 0)
  rw [happly]
  rw [Real.cos_eq_tsum]
  rw [← tsum_mul_left]
  apply tsum_congr
  intro n
  dsimp [f]
  rw [putnam_1996_b4_tri_pow_succ a b (2 * n)]
  simp
  exact putnam_1996_b4_odd_factorial_cancel a b n

abbrev putnam_1996_b4_solution : Prop := False
-- False
/--
For any square matrix $A$, we can define $\sin A$ by the usual power series: $\sin A=\sum_{n=0}^\infty \frac{(-1)^n}{(2n+1)!}A^{2n+1}$. Prove or disprove: there exists a $2 \times 2$ matrix $A$ with real entries such that $\sin A=\begin{pmatrix} 1 & 1996 \\ 0 & 1 \end{pmatrix}$.
-/
theorem putnam_1996_b4
(matsin : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ)
(mat1996 : Matrix (Fin 2) (Fin 2) ℝ)
(hmatsin : ∀ A, matsin A = ∑' n : ℕ, ((-(1 : ℝ)) ^ n / (2 * n + 1)!) • A ^ (2 * n + 1))
(hmat1996 : mat1996 0 0 = 1 ∧ mat1996 0 1 = 1996 ∧ mat1996 1 0 = 0 ∧ mat1996 1 1 = 1)
: (∃ A, matsin A = mat1996) ↔ putnam_1996_b4_solution :=
by
  rw [putnam_1996_b4_solution]
  constructor
  · rintro ⟨A, hA⟩
    rcases hmat1996 with ⟨h00, h01, h10, h11⟩
    have hcomm : A * mat1996 = mat1996 * A := by
      calc
        A * mat1996 = A * matsin A := by rw [hA]
        _ = matsin A * A := by
          rw [hmatsin A]
          exact putnam_1996_b4_sin_series_commute A
        _ = mat1996 * A := by rw [hA]
    have h00comm := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) hcomm
    simp [Matrix.mul_apply, h00, h01, h10] at h00comm
    have hA10 : A 1 0 = 0 := by nlinarith
    have h01comm := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) hcomm
    simp [Matrix.mul_apply, h00, h01, h11] at h01comm
    have hA11 : A 1 1 = A 0 0 := by nlinarith
    have hAtri : A = putnam_1996_b4_tri (A 0 0) (A 0 1) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [putnam_1996_b4_tri, hA10, hA11]
    have hsin_entry : (matsin A) 0 0 = Real.sin (A 0 0) := by
      rw [hmatsin A, hAtri]
      exact putnam_1996_b4_tri_sin_00 (A 0 0) (A 0 1)
    have hsin_one : Real.sin (A 0 0) = 1 := by
      have hentry : (matsin A) 0 0 = 1 := by rw [hA, h00]
      rwa [hsin_entry] at hentry
    have hcos_zero : Real.cos (A 0 0) = 0 := by
      have htrig := Real.sin_sq_add_cos_sq (A 0 0)
      rw [hsin_one] at htrig
      nlinarith
    have hoff_entry : (matsin A) 0 1 = (A 0 1) * Real.cos (A 0 0) := by
      rw [hmatsin A, hAtri]
      exact putnam_1996_b4_tri_sin_01 (A 0 0) (A 0 1)
    have hentry01 : (matsin A) 0 1 = 1996 := by rw [hA, h01]
    rw [hoff_entry, hcos_zero] at hentry01
    norm_num at hentry01
  · exact False.elim
