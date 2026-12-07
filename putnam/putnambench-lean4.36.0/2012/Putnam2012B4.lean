import Mathlib

open Matrix Function Real Topology Filter

noncomputable abbrev putnam_2012_b4_solution : Prop := True
-- True

private lemma putnam_2012_b4_exp_step
    (a : ℕ → ℝ)
    (han : ∀ n : ℕ, a (n + 1) = a n + exp (-a n))
    (n : ℕ) :
    exp (a n) + 1 ≤ exp (a (n + 1)) := by
  have hrec :
      exp (a (n + 1)) =
        exp (a n) * exp ((exp (a n))⁻¹) := by
    rw [han n, Real.exp_add, Real.exp_neg]
  rw [hrec]
  have hbpos : 0 < exp (a n) := Real.exp_pos _
  have hle := Real.add_one_le_exp ((exp (a n))⁻¹)
  calc
    exp (a n) + 1 = exp (a n) * ((exp (a n))⁻¹ + 1) := by
      field_simp [hbpos.ne']
      ring
    _ ≤ exp (a n) * exp ((exp (a n))⁻¹) := by
      exact mul_le_mul_of_nonneg_left hle hbpos.le

private lemma putnam_2012_b4_nat_le_exp
    (a : ℕ → ℝ)
    (han : ∀ n : ℕ, a (n + 1) = a n + exp (-a n)) :
    ∀ n : ℕ, (n : ℝ) ≤ exp (a n) := by
  intro n
  induction n with
  | zero =>
      simpa using (Real.exp_pos (a 0)).le
  | succ n ih =>
      have hstep := putnam_2012_b4_exp_step a han n
      have h : (n : ℝ) + 1 ≤ exp (a (n + 1)) := by
        linarith
      simpa [Nat.cast_succ] using h

private lemma putnam_2012_b4_exp_atTop
    (a : ℕ → ℝ)
    (han : ∀ n : ℕ, a (n + 1) = a n + exp (-a n)) :
    Tendsto (fun n : ℕ => exp (a n)) atTop atTop :=
  tendsto_atTop_mono (putnam_2012_b4_nat_le_exp a han) tendsto_natCast_atTop_atTop

private lemma putnam_2012_b4_exp_slope :
    Tendsto (fun x : ℝ => (exp x - 1) / x) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have h := (Real.hasDerivAt_exp 0).tendsto_slope_zero_right
  simpa [Real.exp_zero, div_eq_mul_inv, mul_comm, sub_eq_add_neg] using h

private lemma putnam_2012_b4_increment_tendsto
    (a : ℕ → ℝ)
    (han : ∀ n : ℕ, a (n + 1) = a n + exp (-a n)) :
    Tendsto (fun n : ℕ => exp (a (n + 1)) - exp (a n)) atTop (𝓝 1) := by
  have hbtop := putnam_2012_b4_exp_atTop a han
  have hx : Tendsto (fun n : ℕ => (exp (a n))⁻¹) atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_inv_atTop_nhdsGT_zero.comp hbtop
  have hcomp := putnam_2012_b4_exp_slope.comp hx
  refine hcomp.congr' ?_
  filter_upwards with n
  have hbne : exp (a n) ≠ 0 := (Real.exp_pos _).ne'
  have hrec :
      exp (a (n + 1)) =
        exp (a n) * exp ((exp (a n))⁻¹) := by
    rw [han n, Real.exp_add, Real.exp_neg]
  change (exp ((exp (a n))⁻¹) - 1) / (exp (a n))⁻¹ =
    exp (a (n + 1)) - exp (a n)
  rw [hrec]
  field_simp [hbne]

private lemma putnam_2012_b4_exp_div_tendsto_one
    (a : ℕ → ℝ)
    (han : ∀ n : ℕ, a (n + 1) = a n + exp (-a n)) :
    Tendsto (fun n : ℕ => exp (a n) / (n : ℝ)) atTop (𝓝 1) := by
  let b : ℕ → ℝ := fun n => exp (a n)
  let d : ℕ → ℝ := fun n => b (n + 1) - b n
  have hd : Tendsto d atTop (𝓝 1) := by
    simpa [d, b] using putnam_2012_b4_increment_tendsto a han
  have hces := hd.cesaro
  have hdiff : Tendsto (fun n : ℕ => (b n - b 0) / (n : ℝ)) atTop (𝓝 1) := by
    refine hces.congr' ?_
    filter_upwards with n
    rw [show (∑ i ∈ Finset.range n, d i) = b n - b 0 by
      simpa [d] using Finset.sum_range_sub b n]
    rw [div_eq_mul_inv, mul_comm]
  have hconst : Tendsto (fun n : ℕ => b 0 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat (b 0)
  have hsum :
      Tendsto (fun n : ℕ => (b n - b 0) / (n : ℝ) + b 0 / (n : ℝ)) atTop (𝓝 1) := by
    simpa using hdiff.add hconst
  refine hsum.congr' ?_
  filter_upwards [eventually_ne_atTop (0 : ℕ)] with n hn
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  simp [b]
  field_simp [hn']
  ring

private lemma putnam_2012_b4_tendsto_zero
    (a : ℕ → ℝ)
    (han : ∀ n : ℕ, a (n + 1) = a n + exp (-a n)) :
    Tendsto (fun n : ℕ => a n - Real.log n) atTop (𝓝 0) := by
  have hbdiv := putnam_2012_b4_exp_div_tendsto_one a han
  have hlogratio :
      Tendsto (fun n : ℕ => Real.log (exp (a n) / (n : ℝ))) atTop (𝓝 0) := by
    have h := (Real.continuousAt_log one_ne_zero).tendsto.comp hbdiv
    simpa [Real.log_one, Function.comp_def] using h
  refine hlogratio.congr' ?_
  filter_upwards [eventually_ne_atTop (0 : ℕ)] with n hn
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [Real.log_div (Real.exp_ne_zero _) hn', Real.log_exp]

/--
Suppose that $a_0 = 1$ and that $a_{n+1} = a_n + e^{-a_n}$ for $n=0,1,2,\dots$. Does $a_n - \log n$
have a finite limit as $n \to \infty$? (Here $\log n = \log_e n = \ln n$.)
-/
theorem putnam_2012_b4
(a : ℕ → ℝ)
(ha0 : a 0 = 1)
(han : ∀ n : ℕ, a (n + 1) = a n + exp (-a n))
: ((∃ L : ℝ, Tendsto (fun n ↦ a n - Real.log n) atTop (𝓝 L)) ↔ putnam_2012_b4_solution) :=
by
  have _ha0 : a 0 = 1 := ha0
  constructor
  · intro _
    trivial
  · intro _
    exact ⟨0, putnam_2012_b4_tendsto_zero a han⟩
