import Mathlib

open Set Filter Topology Real

private noncomputable def putnam_1985_a5_modeSum : List ℤ → ℝ → ℝ
  | [], _ => 0
  | z :: zs, x => Real.cos ((z : ℝ) * x) + putnam_1985_a5_modeSum zs x

private def putnam_1985_a5_zeroCount : List ℤ → ℕ
  | [] => 0
  | z :: zs => (if z = 0 then 1 else 0) + putnam_1985_a5_zeroCount zs

private def putnam_1985_a5_signedFreqs : ℕ → List ℤ
  | 0 => [0]
  | m + 1 =>
      List.flatMap (fun z => [z - (m + 1 : ℤ), z + (m + 1 : ℤ)])
        (putnam_1985_a5_signedFreqs m)

private lemma putnam_1985_a5_modeSum_step (l : List ℤ) (k : ℤ) (x : ℝ) :
    putnam_1985_a5_modeSum (List.flatMap (fun z => [z - k, z + k]) l) x =
      2 * putnam_1985_a5_modeSum l x * Real.cos ((k : ℝ) * x) := by
  induction l with
  | nil => simp [putnam_1985_a5_modeSum]
  | cons z zs ih =>
      simp [putnam_1985_a5_modeSum, List.flatMap_cons, ih]
      ring_nf
      rw [← Real.two_mul_cos_mul_cos ((z : ℝ) * x) ((k : ℝ) * x)]
      ring

private lemma putnam_1985_a5_product_expansion (m : ℕ) (x : ℝ) :
    ((2 : ℝ) ^ m) * (∏ k ∈ Finset.Icc 1 m, Real.cos ((k : ℝ) * x)) =
      putnam_1985_a5_modeSum (putnam_1985_a5_signedFreqs m) x := by
  induction m with
  | zero => simp [putnam_1985_a5_signedFreqs, putnam_1985_a5_modeSum]
  | succ m ih =>
      rw [putnam_1985_a5_signedFreqs]
      rw [putnam_1985_a5_modeSum_step (l := putnam_1985_a5_signedFreqs m)
        (k := (m + 1 : ℤ)) (x := x)]
      rw [Finset.prod_Icc_succ_top (show 1 ≤ m + 1 by omega)
        (fun k : ℕ => Real.cos ((k : ℝ) * x))]
      rw [pow_succ]
      calc
        (2 : ℝ) ^ m * 2 *
            ((∏ k ∈ Finset.Icc 1 m, Real.cos ((k : ℝ) * x)) *
              Real.cos (((m + 1 : ℕ) : ℝ) * x))
            = 2 * (((2 : ℝ) ^ m) *
              (∏ k ∈ Finset.Icc 1 m, Real.cos ((k : ℝ) * x))) *
                Real.cos (((m + 1 : ℕ) : ℝ) * x) := by
              ring
        _ = 2 * putnam_1985_a5_modeSum (putnam_1985_a5_signedFreqs m) x *
              Real.cos (((m + 1 : ℕ) : ℝ) * x) := by
              rw [ih]
        _ = 2 * putnam_1985_a5_modeSum (putnam_1985_a5_signedFreqs m) x *
              Real.cos (((m + 1 : ℤ) : ℝ) * x) := by
              norm_num

private lemma putnam_1985_a5_intervalIntegrable_modeSum (l : List ℤ) :
    IntervalIntegrable (fun x : ℝ => putnam_1985_a5_modeSum l x) MeasureTheory.volume
      (0 : ℝ) (2 * Real.pi) := by
  induction l with
  | nil => simp [putnam_1985_a5_modeSum]
  | cons z zs ih =>
      change IntervalIntegrable
        (fun x : ℝ => Real.cos ((z : ℝ) * x) + putnam_1985_a5_modeSum zs x)
        MeasureTheory.volume (0 : ℝ) (2 * Real.pi)
      exact ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable
        _ _).add ih

private lemma putnam_1985_a5_integral_cos_int_mul (z : ℤ) :
    (∫ x in (0 : ℝ)..(2 * Real.pi), Real.cos ((z : ℝ) * x)) =
      if z = 0 then 2 * Real.pi else 0 := by
  by_cases hz : z = 0
  · subst z
    simp
  · have hzR : (z : ℝ) ≠ 0 := by exact_mod_cast hz
    rw [if_neg hz]
    rw [intervalIntegral.integral_comp_mul_left (fun y : ℝ => Real.cos y) (a := (0 : ℝ))
      (b := 2 * Real.pi) hzR]
    have hsin : Real.sin (Real.pi * ((z : ℝ) * 2)) = 0 := by
      convert Real.sin_int_mul_pi (2 * z) using 2
      norm_num [Int.cast_mul]
      ring
    simp [integral_cos, hsin, mul_left_comm, mul_comm]

private lemma putnam_1985_a5_integral_modeSum (l : List ℤ) :
    (∫ x in (0 : ℝ)..(2 * Real.pi), putnam_1985_a5_modeSum l x) =
      (putnam_1985_a5_zeroCount l : ℝ) * (2 * Real.pi) := by
  induction l with
  | nil => simp [putnam_1985_a5_modeSum, putnam_1985_a5_zeroCount]
  | cons z zs ih =>
      change (∫ x in (0 : ℝ)..(2 * Real.pi),
          Real.cos ((z : ℝ) * x) + putnam_1985_a5_modeSum zs x) =
        (putnam_1985_a5_zeroCount (z :: zs) : ℝ) * (2 * Real.pi)
      rw [intervalIntegral.integral_add]
      · rw [putnam_1985_a5_integral_cos_int_mul z, ih]
        by_cases hz : z = 0 <;> simp [putnam_1985_a5_zeroCount, hz]
        ring
      · exact (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable
          _ _
      · exact putnam_1985_a5_intervalIntegrable_modeSum zs

private lemma putnam_1985_a5_integral_cosProd (m : ℕ) :
    (∫ x in (0 : ℝ)..(2 * Real.pi),
        ∏ k ∈ Finset.Icc 1 m, Real.cos ((k : ℝ) * x)) =
      (putnam_1985_a5_zeroCount (putnam_1985_a5_signedFreqs m) : ℝ) *
        (2 * Real.pi) / ((2 : ℝ) ^ m) := by
  have hpow : ((2 : ℝ) ^ m) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hint :
      (∫ x in (0 : ℝ)..(2 * Real.pi), ((2 : ℝ) ^ m) *
        (∏ k ∈ Finset.Icc 1 m, Real.cos ((k : ℝ) * x))) =
        ∫ x in (0 : ℝ)..(2 * Real.pi),
          putnam_1985_a5_modeSum (putnam_1985_a5_signedFreqs m) x := by
    congr with x
    exact putnam_1985_a5_product_expansion m x
  rw [intervalIntegral.integral_const_mul, putnam_1985_a5_integral_modeSum] at hint
  rw [eq_div_iff hpow]
  rw [← hint]
  ring

set_option maxRecDepth 20000 in
private lemma putnam_1985_a5_integral_ne_zero_small (m : ℕ) (hm : m ∈ Finset.Icc 1 10) :
    ((∫ x in (0 : ℝ)..(2 * Real.pi),
        ∏ k ∈ Finset.Icc 1 m, Real.cos ((k : ℝ) * x)) ≠ 0) ↔
      m = 3 ∨ m = 4 ∨ m = 7 ∨ m = 8 := by
  have hm' : 1 ≤ m ∧ m ≤ 10 := by simpa [Finset.mem_Icc] using hm
  have h1 : 1 ≤ m := hm'.1
  have h2 : m ≤ 10 := hm'.2
  interval_cases m <;>
    norm_num [putnam_1985_a5_integral_cosProd, putnam_1985_a5_signedFreqs,
      putnam_1985_a5_zeroCount, Real.pi_ne_zero]

abbrev putnam_1985_a5_solution : Set ℕ := ({3, 4, 7, 8} : Set ℕ)
-- {3, 4, 7, 8}
/--
Let $I_m = \int_0^{2\pi} \cos(x)\cos(2x)\cdots \cos(mx)\,dx$. For which integers $m$, $1 \leq m \leq 10$ is $I_m \neq 0$?
-/
theorem putnam_1985_a5
    (I : ℕ → ℝ)
    (hI : I = fun (m : ℕ) ↦ ∫ x in (0)..(2 * Real.pi), ∏ k ∈ Finset.Icc 1 m, cos (k * x)) :
    {m ∈ Finset.Icc 1 10 | I m ≠ 0} = putnam_1985_a5_solution :=
  by
  ext m
  rw [hI]
  simp only [putnam_1985_a5_solution, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  by_cases hm : 1 ≤ m ∧ m ≤ 10
  · have hmfin : m ∈ Finset.Icc 1 10 := by simpa [Finset.mem_Icc] using hm
    rw [putnam_1985_a5_integral_ne_zero_small m hmfin]
    omega
  · simp [hm]
    omega
