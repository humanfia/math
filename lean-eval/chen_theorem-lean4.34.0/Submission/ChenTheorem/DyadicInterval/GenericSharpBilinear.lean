import Submission.ChenTheorem.Lemma9.BombieriVinogradov.AsymptoticAssembly
import Submission.ChenTheorem.Lemma9.BombieriVinogradov.SmallConductorPerron

set_option autoImplicit false

open Filter Real Finset
open scoped Classical

namespace Chen.DyadicInterval

open Chen.BombieriVinogradov

/-!
# A coefficient-generic sharp bilinear estimate

The Bombieri--Vinogradov development already contains the adjacent-endpoint
Perron kernel and the primitive-character large sieve.  The Type-II wrapper
specializes those tools to Vaughan coefficients.  Switching the dyadic Chen
triple instead needs the same argument for two arbitrary finite coefficient
sequences.  This file records that coefficient-generic wrapper.
-/

/-- A coefficient after multiplication by the Dirichlet-series phase. -/
noncomputable def sharpBilinearSpectralCoefficient
    (a : ℕ → ℂ) (s : ℂ) (n : ℕ) : ℂ :=
  a n / (n : ℂ) ^ s

/-- The Dirichlet-series phase gains one reciprocal lower-endpoint factor on
the line `re s ≥ 1`. -/
theorem norm_sharpBilinearSpectralCoefficient_le_div
    (a : ℕ → ℂ) (M n : ℕ) (s : ℂ)
    (hM : 1 ≤ M) (hn : M < n) (hs : 1 ≤ s.re) :
    ‖sharpBilinearSpectralCoefficient a s n‖ ≤
      ‖a n‖ / (M : ℝ) := by
  unfold sharpBilinearSpectralCoefficient
  rw [norm_div, ← Complex.ofReal_natCast,
    Complex.norm_cpow_eq_rpow_re_of_pos
      (by exact_mod_cast (show 0 < n by omega))]
  have hnbase : (1 : ℝ) ≤ n := by
    exact_mod_cast (show 1 ≤ n by omega)
  have hpow : (n : ℝ) ≤ (n : ℝ) ^ s.re := by
    calc
      (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (n : ℝ) ^ s.re :=
        Real.rpow_le_rpow_of_exponent_le hnbase hs
  have hMn : (M : ℝ) ≤ n := by
    exact_mod_cast (show M ≤ n by omega)
  exact div_le_div_of_nonneg_left (norm_nonneg _)
    (by exact_mod_cast (show 0 < M by omega)) (hMn.trans hpow)

/-- Square-mean contraction of a general coefficient sequence on one
positive interval. -/
theorem sharpBilinearSpectralCoefficient_sq_sum_le_div
    (a : ℕ → ℂ) (M N : ℕ) (s : ℂ)
    (hM : 1 ≤ M) (hs : 1 ≤ s.re) :
    (∑ n ∈ Ioc M (M + N),
        ‖sharpBilinearSpectralCoefficient a s n‖ ^ 2) ≤
      (∑ n ∈ Ioc M (M + N), ‖a n‖ ^ 2) / (M : ℝ) ^ 2 := by
  calc
    (∑ n ∈ Ioc M (M + N),
        ‖sharpBilinearSpectralCoefficient a s n‖ ^ 2) ≤
        ∑ n ∈ Ioc M (M + N), ‖a n‖ ^ 2 / (M : ℝ) ^ 2 := by
      apply Finset.sum_le_sum
      intro n hn
      rw [← div_pow]
      exact pow_le_pow_left₀ (norm_nonneg _)
        (norm_sharpBilinearSpectralCoefficient_le_div a M n s hM
          (Finset.mem_Ioc.mp hn).1 hs) 2
    _ = (∑ n ∈ Ioc M (M + N), ‖a n‖ ^ 2) / (M : ℝ) ^ 2 := by
      rw [Finset.sum_div]

/-- Separated spectral polynomial for two arbitrary coefficients. -/
noncomputable def sharpBilinearSpectralRectangle {q : ℕ}
    (M N K L : ℕ) (a b : ℕ → ℂ) (s : ℂ)
    (χ : DirichletCharacter ℂ q) : ℂ :=
  characterIntervalSum M N (sharpBilinearSpectralCoefficient a s) χ *
    characterIntervalSum K L (sharpBilinearSpectralCoefficient b s) χ

/-- Height-independent large-sieve majorant for the generic spectral
rectangle. -/
noncomputable def sharpBilinearSpectralMajorant
    (C : ℝ) (D Q M N K L : ℕ) (a b : ℕ → ℂ) : ℝ :=
  (C * ((Q : ℝ) + (N : ℝ) / (D : ℝ)) *
      ((∑ m ∈ Ioc M (M + N), ‖a m‖ ^ 2) / (M : ℝ) ^ 2)) *
    (C * ((Q : ℝ) + (L : ℝ) / (D : ℝ)) *
      ((∑ n ∈ Ioc K (K + L), ‖b n‖ ^ 2) / (K : ℝ) ^ 2))

theorem sharpBilinearSpectralMajorant_nonneg
    {C : ℝ} {D Q M N K L : ℕ} {a b : ℕ → ℂ}
    (hC : 0 ≤ C) (hD : 1 ≤ D) (hM : 1 ≤ M) (hK : 1 ≤ K) :
    0 ≤ sharpBilinearSpectralMajorant C D Q M N K L a b := by
  unfold sharpBilinearSpectralMajorant
  positivity

/-- The dyadic primitive-character large sieve, with both general
coefficient norms left visible for later specialization. -/
theorem sharpBilinearSpectralRectangleMean_sq_le :
    ∃ C : ℝ, 0 < C ∧
      ∀ (D Q M N K L : ℕ) (a b : ℕ → ℂ) (s : ℂ),
        1 ≤ s.re → 1 ≤ D → D ≤ Q → 1 ≤ M → 1 ≤ K →
          (∑ i ∈ characterIndicesIoc D Q,
              primitiveDyadicWeight i *
                ‖sharpBilinearSpectralRectangle M N K L a b s i.2‖) ^ 2 ≤
            sharpBilinearSpectralMajorant C D Q M N K L a b := by
  rcases bilinearCharacterMean_dyadic_sq_le with ⟨C, hC, hbilinear⟩
  refine ⟨C, hC, ?_⟩
  intro D Q M N K L a b s hs hD hDQ hM hK
  have ha := sharpBilinearSpectralCoefficient_sq_sum_le_div
    a M N s hM hs
  have hb := sharpBilinearSpectralCoefficient_sq_sum_le_div
    b K L s hK hs
  have hbase := hbilinear D Q M N K L
    (sharpBilinearSpectralCoefficient a s)
    (sharpBilinearSpectralCoefficient b s) hD hDQ
  have haNonneg : 0 ≤
      (∑ m ∈ Ioc M (M + N), ‖a m‖ ^ 2) / (M : ℝ) ^ 2 := by
    positivity
  have hbound := hbase.trans (by
    apply mul_le_mul
    · exact mul_le_mul_of_nonneg_left ha
        (mul_nonneg hC.le (by positivity))
    · exact mul_le_mul_of_nonneg_left hb
        (mul_nonneg hC.le (by positivity))
    · positivity
    · exact mul_nonneg (mul_nonneg hC.le (by positivity)) haNonneg)
  simpa only [sharpBilinearSpectralRectangle,
    sharpBilinearSpectralMajorant, norm_mul, mul_assoc] using hbound

/-- Unsquared version of the generic spectral mean estimate. -/
theorem sharpBilinearSpectralRectangleMean_le :
    ∃ C : ℝ, 0 < C ∧
      ∀ (D Q M N K L : ℕ) (a b : ℕ → ℂ) (s : ℂ),
        1 ≤ s.re → 1 ≤ D → D ≤ Q → 1 ≤ M → 1 ≤ K →
          (∑ i ∈ characterIndicesIoc D Q,
              primitiveDyadicWeight i *
                ‖sharpBilinearSpectralRectangle M N K L a b s i.2‖) ≤
            Real.sqrt
              (sharpBilinearSpectralMajorant C D Q M N K L a b) := by
  rcases sharpBilinearSpectralRectangleMean_sq_le with ⟨C, hC, hsquare⟩
  refine ⟨C, hC, ?_⟩
  intro D Q M N K L a b s hs hD hDQ hM hK
  let S : ℝ := ∑ i ∈ characterIndicesIoc D Q,
    primitiveDyadicWeight i *
      ‖sharpBilinearSpectralRectangle M N K L a b s i.2‖
  let R : ℝ := sharpBilinearSpectralMajorant C D Q M N K L a b
  have hS : 0 ≤ S := by
    dsimp only [S]
    exact Finset.sum_nonneg fun i _ =>
      mul_nonneg (primitiveDyadicWeight_nonneg i) (norm_nonneg _)
  have hR : 0 ≤ R := by
    dsimp only [R]
    exact sharpBilinearSpectralMajorant_nonneg hC.le hD hM hK
  apply (sq_le_sq₀ hS (Real.sqrt_nonneg R)).1
  rw [Real.sq_sqrt hR]
  simpa only [S, R] using
    hsquare D Q M N K L a b s hs hD hDQ hM hK

/-- A finite bilinear rectangle cut off by the sharp product condition. -/
noncomputable def sharpBilinearRectangle {q : ℕ}
    (x M N K L : ℕ) (a b : ℕ → ℂ)
    (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ m ∈ Ioc M (M + N),
    ∑ n ∈ Ioc K (K + L),
      if m * n ≤ x then a m * b n * χ (m * n) else 0

/-- The finite Perron integrand before algebraic separation. -/
noncomputable def sharpBilinearPerronIntegrand {q : ℕ}
    (x M N K L : ℕ) (a b : ℕ → ℂ)
    (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  ∑ m ∈ Ioc M (M + N),
    ∑ n ∈ Ioc K (K + L),
      a m * b n * χ (m * n) * perronSharpScalarSummand x (m * n) s

/-- Algebraic separation of the generic finite Perron polynomial. -/
theorem sharpBilinearPerronIntegrand_eq_kernel_mul_spectral
    {q : ℕ} (x M N K L : ℕ) (a b : ℕ → ℂ)
    (χ : DirichletCharacter ℂ q) (s : ℂ)
    (hM : 1 ≤ M) (hK : 1 ≤ K) :
    sharpBilinearPerronIntegrand x M N K L a b χ s =
      perronSharpKernel x s *
        sharpBilinearSpectralRectangle M N K L a b s χ := by
  rw [sharpBilinearPerronIntegrand, sharpBilinearSpectralRectangle,
    characterIntervalSum, characterIntervalSum]
  simp only [Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m hm
  apply Finset.sum_congr rfl
  intro n hn
  have hmpos : 0 < m := by
    have := (Finset.mem_Ioc.mp hm).1
    omega
  have hnpos : 0 < n := by
    have := (Finset.mem_Ioc.mp hn).1
    omega
  have hmne : (m : ℂ) ^ s ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (by exact_mod_cast hmpos.ne'))
  have hnne : (n : ℂ) ^ s ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (by exact_mod_cast hnpos.ne'))
  have hmul : ((m : ℂ) * (n : ℂ)) ^ (-s) =
      (m : ℂ) ^ (-s) * (n : ℂ) ^ (-s) := by
    simpa only [Complex.ofReal_natCast] using
      (Complex.mul_cpow_ofReal_nonneg
        (Nat.cast_nonneg m) (Nat.cast_nonneg n) (-s))
  unfold sharpBilinearSpectralCoefficient perronSharpScalarSummand
  rw [map_mul,
    show ((m * n : ℕ) : ℂ) = (m : ℂ) * (n : ℂ) by push_cast; rfl,
    hmul, Complex.cpow_neg, Complex.cpow_neg]
  field_simp [hmne, hnne]

private theorem integrable_const_mul_perronSharpScalarSummand
    (c : ℂ) (x n : ℕ) (hx : 1 ≤ x) (hn : 1 ≤ n)
    (σ : ℝ) (hσ : 0 < σ) :
    MeasureTheory.Integrable (fun t : ℝ =>
      c * perronSharpScalarSummand x n
        ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
  have hσ0 : σ ≠ 0 := hσ.ne'
  have hσ1 : σ ≠ -1 := by linarith
  have hnR : (0 : ℝ) < n := by
    exact_mod_cast (show 0 < n by omega)
  have hupper := (Perron.isIntegrable
    (div_pos (perronUpperPoint_pos x) hnR) hσ0 hσ1).const_mul
      (c * (perronUpperPoint x : ℂ))
  have hlower := (Perron.isIntegrable
    (div_pos (perronLowerPoint_pos hx) hnR) hσ0 hσ1).const_mul
      (c * (perronLowerPoint x : ℂ))
  apply (hupper.sub hlower).congr
  filter_upwards with t
  calc
    c * (perronUpperPoint x : ℂ) *
          Perron.f (perronUpperPoint x / n)
            ((σ : ℂ) + (t : ℂ) * Complex.I) -
        c * (perronLowerPoint x : ℂ) *
          Perron.f (perronLowerPoint x / n)
            ((σ : ℂ) + (t : ℂ) * Complex.I) =
        c * ((perronUpperPoint x : ℂ) *
            Perron.f (perronUpperPoint x / n)
              ((σ : ℂ) + (t : ℂ) * Complex.I) -
          (perronLowerPoint x : ℂ) *
            Perron.f (perronLowerPoint x / n)
              ((σ : ℂ) + (t : ℂ) * Complex.I)) := by ring
    _ = c * perronSharpScalarSummand x n
          ((σ : ℂ) + (t : ℂ) * Complex.I) := by
      rw [perronSharpScalarSummand_eq x n hx hn]

theorem integrable_sharpBilinearPerronIntegrand
    {q : ℕ} (x M N K L : ℕ) (a b : ℕ → ℂ)
    (χ : DirichletCharacter ℂ q) (hx : 1 ≤ x)
    (hM : 1 ≤ M) (hK : 1 ≤ K) (σ : ℝ) (hσ : 0 < σ) :
    MeasureTheory.Integrable (fun t : ℝ =>
      sharpBilinearPerronIntegrand x M N K L a b χ
        ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
  unfold sharpBilinearPerronIntegrand
  apply MeasureTheory.integrable_finsetSum
  intro m hm
  apply MeasureTheory.integrable_finsetSum
  intro n hn
  have hmn : 1 ≤ m * n := by
    apply Nat.mul_pos
    · have := (Finset.mem_Ioc.mp hm).1
      omega
    · have := (Finset.mem_Ioc.mp hn).1
      omega
  exact integrable_const_mul_perronSharpScalarSummand
    (a m * b n * χ (m * n)) x (m * n) hx hmn σ hσ

/-- Exact adjacent-endpoint Perron representation of the generic sharp
product cutoff. -/
theorem sharpBilinearRectangle_eq_verticalIntegral
    {q : ℕ} (x M N K L : ℕ) (a b : ℕ → ℂ)
    (χ : DirichletCharacter ℂ q) (hx : 1 ≤ x)
    (hM : 1 ≤ M) (hK : 1 ≤ K) :
    sharpBilinearRectangle x M N K L a b χ =
      VerticalIntegral'
        (sharpBilinearPerronIntegrand x M N K L a b χ) 1 := by
  have hterm (m : ℕ) (hm : m ∈ Ioc M (M + N))
      (n : ℕ) (hn : n ∈ Ioc K (K + L)) :
      (if m * n ≤ x then a m * b n * χ (m * n) else 0) =
        VerticalIntegral' (fun s : ℂ =>
          a m * b n * χ (m * n) *
            perronSharpScalarSummand x (m * n) s) 1 := by
    have hmn : 1 ≤ m * n := by
      apply Nat.mul_pos
      · have := (Finset.mem_Ioc.mp hm).1
        omega
      · have := (Finset.mem_Ioc.mp hn).1
        omega
    have hind := sharpIndicator_eq_perronSharpScalarVerticalIntegral
      x (m * n) hx hmn 1 (by norm_num)
    let B : ℂ := a m * b n * χ (m * n)
    have hleft :
        (if m * n ≤ x then B else 0) =
          B * (((if m * n ≤ x then (1 : ℝ) else 0 : ℝ) : ℂ)) := by
      split_ifs <;> simp
    change (if m * n ≤ x then B else 0) = _
    rw [hleft, hind]
    unfold VerticalIntegral' VerticalIntegral
    simp only [smul_eq_mul, Complex.ofReal_one]
    rw [MeasureTheory.integral_const_mul]
    ring
  rw [sharpBilinearRectangle]
  calc
    (∑ m ∈ Ioc M (M + N),
      ∑ n ∈ Ioc K (K + L),
        if m * n ≤ x then a m * b n * χ (m * n) else 0) =
        ∑ m ∈ Ioc M (M + N),
          ∑ n ∈ Ioc K (K + L),
            VerticalIntegral' (fun s : ℂ =>
              a m * b n * χ (m * n) *
                perronSharpScalarSummand x (m * n) s) 1 := by
      apply Finset.sum_congr rfl
      intro m hm
      apply Finset.sum_congr rfl
      intro n hn
      exact hterm m hm n hn
    _ = VerticalIntegral'
        (sharpBilinearPerronIntegrand x M N K L a b χ) 1 := by
      let F : ℕ → ℕ → ℝ → ℂ := fun m n t =>
        a m * b n * χ (m * n) *
          perronSharpScalarSummand x (m * n)
            ((1 : ℂ) + (t : ℂ) * Complex.I)
      have hFint (m : ℕ) (hm : m ∈ Ioc M (M + N))
          (n : ℕ) (hn : n ∈ Ioc K (K + L)) :
          MeasureTheory.Integrable (F m n) := by
        have hmn : 1 ≤ m * n := by
          apply Nat.mul_pos
          · have := (Finset.mem_Ioc.mp hm).1
            omega
          · have := (Finset.mem_Ioc.mp hn).1
            omega
        exact integrable_const_mul_perronSharpScalarSummand
          (a m * b n * χ (m * n)) x (m * n) hx hmn 1 (by norm_num)
      have hsumIntegral :
          (∑ m ∈ Ioc M (M + N),
            ∑ n ∈ Ioc K (K + L), ∫ t : ℝ, F m n t) =
            ∫ t : ℝ, ∑ m ∈ Ioc M (M + N),
              ∑ n ∈ Ioc K (K + L), F m n t := by
        rw [MeasureTheory.integral_finsetSum (Ioc M (M + N))]
        · apply Finset.sum_congr rfl
          intro m hm
          exact (MeasureTheory.integral_finsetSum
            (Ioc K (K + L)) (hFint m hm)).symm
        · intro m hm
          exact MeasureTheory.integrable_finsetSum
            (Ioc K (K + L)) (hFint m hm)
      unfold VerticalIntegral' VerticalIntegral sharpBilinearPerronIntegrand
      simp only [smul_eq_mul, Complex.ofReal_one]
      change (∑ m ∈ Ioc M (M + N),
          ∑ n ∈ Ioc K (K + L),
            (1 / (2 * ↑Real.pi * Complex.I)) *
              (Complex.I * ∫ t : ℝ, F m n t)) = _
      simp_rw [← mul_assoc, ← Finset.mul_sum]
      rw [hsumIntegral]

/-- Taking the norm of a vertical integral costs the usual `1/(2π)` times
the integral of the pointwise norm. -/
private theorem norm_verticalIntegral_one_le_integral_norm
    (f : ℂ → ℂ) :
    ‖VerticalIntegral' f 1‖ ≤
      (1 / (2 * Real.pi)) *
        ∫ t : ℝ, ‖f ((1 : ℂ) + (t : ℂ) * Complex.I)‖ := by
  unfold VerticalIntegral' VerticalIntegral
  simp only [smul_eq_mul, Complex.ofReal_one]
  calc
    ‖(1 / ((2 : ℂ) * Real.pi * Complex.I)) *
        (Complex.I *
          ∫ t : ℝ, f ((1 : ℂ) + (t : ℂ) * Complex.I))‖ =
        (1 / (2 * Real.pi)) *
          ‖∫ t : ℝ, f ((1 : ℂ) + (t : ℂ) * Complex.I)‖ := by
      rw [norm_mul, norm_mul, norm_div, norm_one, norm_mul, norm_mul,
        Complex.norm_I]
      rw [show ‖(2 : ℂ)‖ = 2 by norm_num,
        show ‖(Real.pi : ℂ)‖ = Real.pi by
          rw [Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos Real.pi_pos]]
      ring
    _ ≤ (1 / (2 * Real.pi)) *
        ∫ t : ℝ, ‖f ((1 : ℂ) + (t : ℂ) * Complex.I)‖ := by
      exact mul_le_mul_of_nonneg_left
        (MeasureTheory.norm_integral_le_integral_norm _) (by positivity)

/-- At each height, the primitive-character mean of the generic Perron
integrand is the sharp scalar kernel times the spectral large-sieve
majorant. -/
theorem sharpBilinearPerronIntegrandMean_le :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x D Q M N K L : ℕ) (a b : ℕ → ℂ) (t : ℝ),
        1 ≤ D → D ≤ Q → 1 ≤ M → 1 ≤ K →
          (∑ i ∈ characterIndicesIoc D Q,
              primitiveDyadicWeight i *
                ‖sharpBilinearPerronIntegrand x M N K L a b i.2
                  ((1 : ℂ) + (t : ℂ) * Complex.I)‖) ≤
            ‖perronSharpKernel x
                ((1 : ℂ) + (t : ℂ) * Complex.I)‖ *
              Real.sqrt
                (sharpBilinearSpectralMajorant C D Q M N K L a b) := by
  rcases sharpBilinearSpectralRectangleMean_le with ⟨C, hC, hspectral⟩
  refine ⟨C, hC, ?_⟩
  intro x D Q M N K L a b t hD hDQ hM hK
  let s : ℂ := (1 : ℂ) + (t : ℂ) * Complex.I
  have hsre : 1 ≤ s.re := by
    dsimp only [s]
    simp
  have hspec := hspectral D Q M N K L a b s hsre hD hDQ hM hK
  calc
    (∑ i ∈ characterIndicesIoc D Q,
        primitiveDyadicWeight i *
          ‖sharpBilinearPerronIntegrand x M N K L a b i.2 s‖) =
        ‖perronSharpKernel x s‖ *
          ∑ i ∈ characterIndicesIoc D Q,
            primitiveDyadicWeight i *
              ‖sharpBilinearSpectralRectangle M N K L a b s i.2‖ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [sharpBilinearPerronIntegrand_eq_kernel_mul_spectral
        x M N K L a b i.2 s hM hK, norm_mul]
      ring
    _ ≤ ‖perronSharpKernel x s‖ *
        Real.sqrt
          (sharpBilinearSpectralMajorant C D Q M N K L a b) :=
      mul_le_mul_of_nonneg_left hspec (norm_nonneg _)

/-- Primitive-character mean bound for a generic sharp bilinear rectangle.
The only analytic cost outside the large-sieve square root is the common
adjacent-endpoint Perron kernel mass. -/
theorem sharpBilinearRectangleMean_le :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x D Q M N K L : ℕ) (a b : ℕ → ℂ),
        1 ≤ x → 1 ≤ D → D ≤ Q → 1 ≤ M → 1 ≤ K →
          (∑ i ∈ characterIndicesIoc D Q,
              primitiveDyadicWeight i *
                ‖sharpBilinearRectangle x M N K L a b i.2‖) ≤
            (1 / (2 * Real.pi)) *
              Real.sqrt
                (sharpBilinearSpectralMajorant C D Q M N K L a b) *
              ∫ t : ℝ,
                ‖perronSharpKernel x
                  ((1 : ℂ) + (t : ℂ) * Complex.I)‖ := by
  rcases sharpBilinearPerronIntegrandMean_le with ⟨C, hC, hpoint⟩
  refine ⟨C, hC, ?_⟩
  intro x D Q M N K L a b hx hD hDQ hM hK
  let I := characterIndicesIoc D Q
  let G : (i : (q : ℕ) × DirichletCharacter ℂ q) → ℝ → ℝ :=
    fun i t => primitiveDyadicWeight i *
      ‖sharpBilinearPerronIntegrand x M N K L a b i.2
        ((1 : ℂ) + (t : ℂ) * Complex.I)‖
  let H : ℝ → ℝ := fun t =>
    ‖perronSharpKernel x ((1 : ℂ) + (t : ℂ) * Complex.I)‖ *
      Real.sqrt
        (sharpBilinearSpectralMajorant C D Q M N K L a b)
  have hGint (i : (q : ℕ) × DirichletCharacter ℂ q) (hi : i ∈ I) :
      MeasureTheory.Integrable (G i) := by
    dsimp only [G]
    exact (integrable_sharpBilinearPerronIntegrand
      x M N K L a b i.2 hx hM hK 1 (by norm_num)).norm.const_mul
        (primitiveDyadicWeight i)
  have hsumInt : MeasureTheory.Integrable (fun t : ℝ => ∑ i ∈ I, G i t) :=
    MeasureTheory.integrable_finsetSum I hGint
  have hHint : MeasureTheory.Integrable H := by
    dsimp only [H]
    exact (integrable_perronSharpKernel x hx 1
      (by norm_num) (by norm_num)).norm.mul_const _
  have hmeanIntegral :
      (∫ t : ℝ, ∑ i ∈ I, G i t) ≤ ∫ t : ℝ, H t := by
    apply MeasureTheory.integral_mono hsumInt hHint
    intro t
    simpa only [I, G, H] using
      hpoint x D Q M N K L a b t hD hDQ hM hK
  have hsumIntegral :
      (∑ i ∈ I, primitiveDyadicWeight i *
          ∫ t : ℝ,
            ‖sharpBilinearPerronIntegrand x M N K L a b i.2
              ((1 : ℂ) + (t : ℂ) * Complex.I)‖) =
        ∫ t : ℝ, ∑ i ∈ I, G i t := by
    rw [MeasureTheory.integral_finsetSum I hGint]
    apply Finset.sum_congr rfl
    intro i hi
    dsimp only [G]
    rw [MeasureTheory.integral_const_mul]
  have hHIntegral :
      (∫ t : ℝ, H t) =
        Real.sqrt
            (sharpBilinearSpectralMajorant C D Q M N K L a b) *
          ∫ t : ℝ,
            ‖perronSharpKernel x
              ((1 : ℂ) + (t : ℂ) * Complex.I)‖ := by
    rw [← MeasureTheory.integral_const_mul]
    apply MeasureTheory.integral_congr_ae
    filter_upwards with t
    dsimp only [H]
    ring
  calc
    (∑ i ∈ characterIndicesIoc D Q,
        primitiveDyadicWeight i *
          ‖sharpBilinearRectangle x M N K L a b i.2‖) =
        ∑ i ∈ I, primitiveDyadicWeight i *
          ‖VerticalIntegral'
            (sharpBilinearPerronIntegrand x M N K L a b i.2) 1‖ := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [sharpBilinearRectangle_eq_verticalIntegral
        x M N K L a b i.2 hx hM hK]
    _ ≤ ∑ i ∈ I, primitiveDyadicWeight i *
        ((1 / (2 * Real.pi)) *
          ∫ t : ℝ,
            ‖sharpBilinearPerronIntegrand x M N K L a b i.2
              ((1 : ℂ) + (t : ℂ) * Complex.I)‖) := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_left
        (norm_verticalIntegral_one_le_integral_norm
          (sharpBilinearPerronIntegrand x M N K L a b i.2))
        (primitiveDyadicWeight_nonneg i)
    _ = (1 / (2 * Real.pi)) *
        ∑ i ∈ I, primitiveDyadicWeight i *
          ∫ t : ℝ,
            ‖sharpBilinearPerronIntegrand x M N K L a b i.2
              ((1 : ℂ) + (t : ℂ) * Complex.I)‖ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ = (1 / (2 * Real.pi)) *
        ∫ t : ℝ, ∑ i ∈ I, G i t := by
      rw [hsumIntegral]
    _ ≤ (1 / (2 * Real.pi)) * ∫ t : ℝ, H t := by
      exact mul_le_mul_of_nonneg_left hmeanIntegral (by positivity)
    _ = (1 / (2 * Real.pi)) *
        Real.sqrt
          (sharpBilinearSpectralMajorant C D Q M N K L a b) *
        ∫ t : ℝ,
          ‖perronSharpKernel x
            ((1 : ℂ) + (t : ℂ) * Complex.I)‖ := by
      rw [hHIntegral]
      ring

/-- Natural-height explicit form used by the switched triple blocks. -/
theorem sharpBilinearRectangleMean_at_nat_le :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x D Q M N K L : ℕ) (a b : ℕ → ℂ),
        2 ≤ x → 1 ≤ D → D ≤ Q → 1 ≤ M → 1 ≤ K →
          (∑ i ∈ characterIndicesIoc D Q,
              primitiveDyadicWeight i *
                ‖sharpBilinearRectangle x M N K L a b i.2‖) ≤
            (1 / (2 * Real.pi)) *
              Real.sqrt
                (sharpBilinearSpectralMajorant C D Q M N K L a b) *
              (20 * (x : ℝ) * Real.log (2 * (x : ℝ))) := by
  rcases sharpBilinearRectangleMean_le with ⟨C, hC, hmean⟩
  refine ⟨C, hC, ?_⟩
  intro x D Q M N K L a b hx hD hDQ hM hK
  have hxpos : (0 : ℝ) < x := by positivity
  calc
    (∑ i ∈ characterIndicesIoc D Q,
        primitiveDyadicWeight i *
          ‖sharpBilinearRectangle x M N K L a b i.2‖) ≤
        (1 / (2 * Real.pi)) *
          Real.sqrt
            (sharpBilinearSpectralMajorant C D Q M N K L a b) *
          ∫ t : ℝ,
            ‖perronSharpKernel x
              ((1 : ℂ) + (t : ℂ) * Complex.I)‖ :=
      hmean x D Q M N K L a b (by omega) hD hDQ hM hK
    _ ≤ (1 / (2 * Real.pi)) *
          Real.sqrt
            (sharpBilinearSpectralMajorant C D Q M N K L a b) *
          (4 * perronUpperPoint x * Real.log (1 + (x : ℝ)) +
            2 * (perronUpperPoint x ^ 2 + perronLowerPoint x ^ 2) /
              (x : ℝ)) := by
      exact mul_le_mul_of_nonneg_left
        (integral_norm_perronSharpKernel_le x (by omega) x hxpos)
        (mul_nonneg (by positivity) (Real.sqrt_nonneg _))
    _ ≤ (1 / (2 * Real.pi)) *
          Real.sqrt
            (sharpBilinearSpectralMajorant C D Q M N K L a b) *
          (20 * (x : ℝ) * Real.log (2 * (x : ℝ))) := by
      exact mul_le_mul_of_nonneg_left
        (perronSharpKernelMass_at_nat_le x hx)
        (mul_nonneg (by positivity) (Real.sqrt_nonneg _))

end Chen.DyadicInterval
