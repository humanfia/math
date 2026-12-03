import Mathlib

open Function Set MeasureTheory ProbabilityTheory
open scoped MeasureTheory ProbabilityTheory

private lemma putnam_2013_b4_integrable_of_continuous
    {F : Icc (0 : ℝ) 1 → ℝ} (hF : Continuous F) :
    Integrable F volume := by
  exact hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace F)

private lemma putnam_2013_b4_M_nonneg
    (M : C(Icc (0 : ℝ) 1, ℝ) → ℝ)
    (hM : ∀ f : C(Icc (0 : ℝ) 1, ℝ), IsGreatest (range <| abs ∘ f) (M f))
    (f : C(Icc (0 : ℝ) 1, ℝ)) :
    0 ≤ M f := by
  rcases (hM f).1 with ⟨x, hx⟩
  rw [← hx]
  exact abs_nonneg (f x)

private lemma putnam_2013_b4_abs_le_M
    (M : C(Icc (0 : ℝ) 1, ℝ) → ℝ)
    (hM : ∀ f : C(Icc (0 : ℝ) 1, ℝ), IsGreatest (range <| abs ∘ f) (M f))
    (f : C(Icc (0 : ℝ) 1, ℝ)) (x : Icc (0 : ℝ) 1) :
    |f x| ≤ M f := by
  exact (hM f).2 ⟨x, rfl⟩

private lemma putnam_2013_b4_sq_le_sq_of_abs_le {a b : ℝ}
    (hab : |a| ≤ b) (hb : 0 ≤ b) :
    a ^ 2 ≤ b ^ 2 := by
  have hsq : |a| ^ 2 ≤ b ^ 2 := by nlinarith [abs_nonneg a]
  rwa [sq_abs] at hsq

private lemma putnam_2013_b4_sq_le_M_sq
    (M : C(Icc (0 : ℝ) 1, ℝ) → ℝ)
    (hM : ∀ f : C(Icc (0 : ℝ) 1, ℝ), IsGreatest (range <| abs ∘ f) (M f))
    (f : C(Icc (0 : ℝ) 1, ℝ)) (x : Icc (0 : ℝ) 1) :
    (f x) ^ 2 ≤ (M f) ^ 2 := by
  exact putnam_2013_b4_sq_le_sq_of_abs_le
    (putnam_2013_b4_abs_le_M M hM f x)
    (putnam_2013_b4_M_nonneg M hM f)

private lemma putnam_2013_b4_abs_mean_le_M
    (μ M : C(Icc (0 : ℝ) 1, ℝ) → ℝ)
    (hμ : ∀ f, μ f = ∫ x, f x)
    (hM : ∀ f : C(Icc (0 : ℝ) 1, ℝ), IsGreatest (range <| abs ∘ f) (M f))
    (f : C(Icc (0 : ℝ) 1, ℝ)) :
    |μ f| ≤ M f := by
  rw [hμ f]
  calc
    |∫ x, f x| ≤ ∫ x, |f x| := abs_integral_le_integral_abs
    _ ≤ ∫ _x : Icc (0 : ℝ) 1, M f := by
      refine integral_mono (putnam_2013_b4_integrable_of_continuous f.continuous).abs
        (integrable_const (M f)) ?_
      intro x
      exact putnam_2013_b4_abs_le_M M hM f x
    _ = M f := by simp

private lemma putnam_2013_b4_mean_sq_le_M_sq
    (μ M : C(Icc (0 : ℝ) 1, ℝ) → ℝ)
    (hμ : ∀ f, μ f = ∫ x, f x)
    (hM : ∀ f : C(Icc (0 : ℝ) 1, ℝ), IsGreatest (range <| abs ∘ f) (M f))
    (f : C(Icc (0 : ℝ) 1, ℝ)) :
    (μ f) ^ 2 ≤ (M f) ^ 2 := by
  exact putnam_2013_b4_sq_le_sq_of_abs_le
    (putnam_2013_b4_abs_mean_le_M μ M hμ hM f)
    (putnam_2013_b4_M_nonneg M hM f)

private lemma putnam_2013_b4_var_eq_probability_variance
    (μ V : C(Icc (0 : ℝ) 1, ℝ) → ℝ)
    (hμ : ∀ f, μ f = ∫ x, f x)
    (hV : ∀ f, V f = ∫ x, (f x - μ f) ^ 2)
    (f : C(Icc (0 : ℝ) 1, ℝ)) :
    V f = ProbabilityTheory.variance (fun x => f x) volume := by
  rw [hV f, ProbabilityTheory.variance_eq_integral]
  · rw [hμ f]
  · fun_prop

private lemma putnam_2013_b4_pointwise_bound
    (μ M : C(Icc (0 : ℝ) 1, ℝ) → ℝ)
    (hμ : ∀ f, μ f = ∫ x, f x)
    (hM : ∀ f : C(Icc (0 : ℝ) 1, ℝ), IsGreatest (range <| abs ∘ f) (M f))
    (f g : C(Icc (0 : ℝ) 1, ℝ)) (x : Icc (0 : ℝ) 1) :
    (f x * g x - μ f * μ g) ^ 2 ≤
      2 * (f x - μ f) ^ 2 * (M g) ^ 2 +
        2 * (M f) ^ 2 * (g x - μ g) ^ 2 := by
  have hg_sq : (g x) ^ 2 ≤ (M g) ^ 2 := putnam_2013_b4_sq_le_M_sq M hM g x
  have hμf_sq : (μ f) ^ 2 ≤ (M f) ^ 2 := putnam_2013_b4_mean_sq_le_M_sq μ M hμ hM f
  have h_nonneg_f : 0 ≤ (f x - μ f) ^ 2 := sq_nonneg _
  have h_nonneg_g : 0 ≤ (g x - μ g) ^ 2 := sq_nonneg _
  have hsum :
      (f x * g x - μ f * μ g) ^ 2 ≤
        2 * ((f x - μ f) * g x) ^ 2 + 2 * (μ f * (g x - μ g)) ^ 2 := by
    have hsq_nonneg : 0 ≤ ((f x - μ f) * g x - μ f * (g x - μ g)) ^ 2 :=
      sq_nonneg _
    nlinarith
  nlinarith

private lemma putnam_2013_b4_integral_bound
    (μ V M : C(Icc (0 : ℝ) 1, ℝ) → ℝ)
    (hμ : ∀ f, μ f = ∫ x, f x)
    (hV : ∀ f, V f = ∫ x, (f x - μ f) ^ 2)
    (hM : ∀ f : C(Icc (0 : ℝ) 1, ℝ), IsGreatest (range <| abs ∘ f) (M f))
    (f g : C(Icc (0 : ℝ) 1, ℝ)) :
    (∫ x : Icc (0 : ℝ) 1, (f x * g x - μ f * μ g) ^ 2) ≤
      2 * V f * (M g) ^ 2 + 2 * V g * (M f) ^ 2 := by
  have hmono :
      (∫ x : Icc (0 : ℝ) 1, (f x * g x - μ f * μ g) ^ 2) ≤
        ∫ x : Icc (0 : ℝ) 1,
          2 * (f x - μ f) ^ 2 * (M g) ^ 2 +
            2 * (M f) ^ 2 * (g x - μ g) ^ 2 := by
    refine integral_mono
      (putnam_2013_b4_integrable_of_continuous (by fun_prop))
      (putnam_2013_b4_integrable_of_continuous (by fun_prop)) ?_
    intro x
    exact putnam_2013_b4_pointwise_bound μ M hμ hM f g x
  have hleft :
      (∫ x : Icc (0 : ℝ) 1, 2 * (f x - μ f) ^ 2 * (M g) ^ 2) =
        2 * (M g) ^ 2 * ∫ x : Icc (0 : ℝ) 1, (f x - μ f) ^ 2 := by
    rw [← integral_const_mul]
    congr 1
    ext x
    ring
  have hright :
      (∫ x : Icc (0 : ℝ) 1, 2 * (M f) ^ 2 * (g x - μ g) ^ 2) =
        2 * (M f) ^ 2 * ∫ x : Icc (0 : ℝ) 1, (g x - μ g) ^ 2 := by
    rw [← integral_const_mul]
  have hsum_eval :
      (∫ x : Icc (0 : ℝ) 1,
          2 * (f x - μ f) ^ 2 * (M g) ^ 2 +
            2 * (M f) ^ 2 * (g x - μ g) ^ 2) =
        2 * V f * (M g) ^ 2 + 2 * V g * (M f) ^ 2 := by
    rw [integral_add]
    · rw [hleft, hright, hV f, hV g]
      ring
    · exact putnam_2013_b4_integrable_of_continuous (by fun_prop)
    · exact putnam_2013_b4_integrable_of_continuous (by fun_prop)
  exact hmono.trans_eq hsum_eval

/--
For any continuous real-valued function $f$ defined on the interval $[0,1]$, let $\mu(f)=\int_0^1 f(x)\,dx,\text{Var}(f)=\int_0^1 (f(x)-\mu(f))^2\,dx,M(f)=\max_{0 \leq x \leq 1} |f(x)|$. Show that if $f$ and $g$ are continuous real-valued functions defined on the interval $[0,1]$, then $\text{Var}(fg) \leq 2\text{Var}(f)M(g)^2+2\text{Var}(g)M(f)^2$.
-/
theorem putnam_2013_b4
    (μ Var M : C(Icc (0 : ℝ) 1, ℝ) → ℝ)
    (hμ : ∀ f, μ f = ∫ x, f x)
    (hVar : ∀ f, Var f = ∫ x, (f x - μ f) ^ 2)
    (hM : ∀ f : C(Icc (0 : ℝ) 1, ℝ), IsGreatest (range <| abs ∘ f) (M f))
    (f g : C(Icc (0 : ℝ) 1, ℝ)) :
    Var (f * g) ≤ 2 * Var f * (M g) ^ 2 + 2 * Var g * (M f) ^ 2 :=
by
  have hprob_eq :
      Var (f * g) =
        ProbabilityTheory.variance (fun x : Icc (0 : ℝ) 1 => f x * g x) volume := by
    simpa using putnam_2013_b4_var_eq_probability_variance μ Var hμ hVar (f * g)
  have hshift :
      ProbabilityTheory.variance (fun x : Icc (0 : ℝ) 1 => f x * g x) volume =
        ProbabilityTheory.variance
          (fun x : Icc (0 : ℝ) 1 => f x * g x - μ f * μ g) volume := by
    rw [← ProbabilityTheory.variance_sub_const]
    fun_prop
  have hvariance_le :
      ProbabilityTheory.variance (fun x : Icc (0 : ℝ) 1 => f x * g x) volume ≤
        ∫ x : Icc (0 : ℝ) 1, (f x * g x - μ f * μ g) ^ 2 := by
    rw [hshift]
    simpa using
      (ProbabilityTheory.variance_le_expectation_sq
        (μ := volume)
        (X := fun x : Icc (0 : ℝ) 1 => f x * g x - μ f * μ g)
        (by fun_prop))
  have hint_bound := putnam_2013_b4_integral_bound μ Var M hμ hVar hM f g
  calc
    Var (f * g)
        = ProbabilityTheory.variance (fun x : Icc (0 : ℝ) 1 => f x * g x) volume := hprob_eq
    _ ≤ ∫ x : Icc (0 : ℝ) 1, (f x * g x - μ f * μ g) ^ 2 := hvariance_le
    _ ≤ 2 * Var f * (M g) ^ 2 + 2 * Var g * (M f) ^ 2 := hint_bound
