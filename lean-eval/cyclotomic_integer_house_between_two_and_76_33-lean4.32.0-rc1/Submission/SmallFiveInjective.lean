import Submission.SmallFiveInjectiveAverage
import Submission.SmallFiveLog

namespace Submission.SmallFiveInjective

open NumberField
open scoped ZMod

set_option maxHeartbeats 1000000

lemma five_integer_root_graph_shape
    (a b c d e f : ℤ)
    (hc : 1 ≤ c) (hd : 1 ≤ d) (he : 1 ≤ e) (hf : 1 ≤ f)
    (hbudget : 2 * a + 2 * b + c + d + 2 * e + 2 * f ≤ 14)
    (hK4₀ : 2 ≤ c ∨ 2 ≤ d ∨ 2 ≤ e ∨ 2 ≤ f)
    (hK23a : 2 ≤ a ∨ 2 ≤ e ∨ 2 ≤ f)
    (hK23b : 2 ≤ b ∨ 2 ≤ e ∨ 2 ≤ f)
    (hK23e : 2 ≤ a ∨ 2 ≤ b ∨ 2 ≤ c ∨ 2 ≤ d ∨ 2 ≤ f)
    (hK23f : 2 ≤ a ∨ 2 ≤ b ∨ 2 ≤ c ∨ 2 ≤ d ∨ 2 ≤ e) :
    (2 ≤ e ∧ (2 ≤ a ∨ 2 ≤ b ∨ 2 ≤ c ∨ 2 ≤ d ∨ 2 ≤ f)) ∨
      (2 ≤ f ∧ (2 ≤ a ∨ 2 ≤ b ∨ 2 ≤ c ∨ 2 ≤ d ∨ 2 ≤ e)) := by
  have hef : 2 ≤ e ∨ 2 ≤ f := by
    by_contra h
    push Not at h
    have ha' : 2 ≤ a := by
      rcases hK23a with ha' | he' | hf' <;> omega
    have hb' : 2 ≤ b := by
      rcases hK23b with hb' | he' | hf' <;> omega
    rcases hK4₀ with hc' | hd' | he' | hf' <;> omega
  rcases hef with he' | hf'
  · exact Or.inl ⟨he', hK23e⟩
  · exact Or.inr ⟨hf', hK23f⟩

private lemma no_three_points_on_two_unit_circles
    (A z₀ z₁ z₂ : ℂ) (hA : A ≠ 0)
    (hz₀ : Complex.normSq z₀ = 1)
    (hz₁ : Complex.normSq z₁ = 1)
    (hz₂ : Complex.normSq z₂ = 1)
    (hA₀ : Complex.normSq (z₀ - A) = 1)
    (hA₁ : Complex.normSq (z₁ - A) = 1)
    (hA₂ : Complex.normSq (z₂ - A) = 1)
    (h₀₁ : z₀ ≠ z₁) (h₀₂ : z₀ ≠ z₂) (h₁₂ : z₁ ≠ z₂) :
    False := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im] at hz₀ hz₁ hz₂ hA₀ hA₁ hA₂
  have hl₀ :
      A.re * z₀.re + A.im * z₀.im =
        (A.re ^ 2 + A.im ^ 2) / 2 := by
    nlinarith
  have hl₁ :
      A.re * z₁.re + A.im * z₁.im =
        (A.re ^ 2 + A.im ^ 2) / 2 := by
    nlinarith
  have hl₂ :
      A.re * z₂.re + A.im * z₂.im =
        (A.re ^ 2 + A.im ^ 2) / 2 := by
    nlinarith
  have hAcoords : A.re ≠ 0 ∨ A.im ≠ 0 := by
    by_contra h
    push Not at h
    apply hA
    apply Complex.ext
    · simpa using h.1
    · simpa using h.2
  rcases hAcoords with hAre | hAim
  · have him₀₁ : z₀.im ≠ z₁.im := by
      intro him
      apply h₀₁
      apply Complex.ext
      · have hmul : A.re * (z₀.re - z₁.re) = 0 := by
          calc
            A.re * (z₀.re - z₁.re) =
                (A.re * z₀.re + A.im * z₀.im) -
                  (A.re * z₁.re + A.im * z₁.im) := by
                    rw [him]
                    ring
            _ = 0 := by rw [hl₀, hl₁]; ring
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hAre)
      · exact him
    have him₀₂ : z₀.im ≠ z₂.im := by
      intro him
      apply h₀₂
      apply Complex.ext
      · have hmul : A.re * (z₀.re - z₂.re) = 0 := by
          calc
            A.re * (z₀.re - z₂.re) =
                (A.re * z₀.re + A.im * z₀.im) -
                  (A.re * z₂.re + A.im * z₂.im) := by
                    rw [him]
                    ring
            _ = 0 := by rw [hl₀, hl₂]; ring
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hAre)
      · exact him
    have hcircle₀₁ :
        (z₀.re - z₁.re) * (z₀.re + z₁.re) +
          (z₀.im - z₁.im) * (z₀.im + z₁.im) = 0 := by
      nlinarith [hz₀, hz₁]
    have hcircle₀₂ :
        (z₀.re - z₂.re) * (z₀.re + z₂.re) +
          (z₀.im - z₂.im) * (z₀.im + z₂.im) = 0 := by
      nlinarith [hz₀, hz₂]
    have hline₀₁ :
        A.re * (z₀.re - z₁.re) +
          A.im * (z₀.im - z₁.im) = 0 := by
      nlinarith [hl₀, hl₁]
    have hline₀₂ :
        A.re * (z₀.re - z₂.re) +
          A.im * (z₀.im - z₂.im) = 0 := by
      nlinarith [hl₀, hl₂]
    have hfac₀₁ :
        (z₀.im - z₁.im) *
          (A.re * (z₀.im + z₁.im) -
            A.im * (z₀.re + z₁.re)) = 0 := by
      linear_combination
        A.re * hcircle₀₁ - (z₀.re + z₁.re) * hline₀₁
    have hfac₀₂ :
        (z₀.im - z₂.im) *
          (A.re * (z₀.im + z₂.im) -
            A.im * (z₀.re + z₂.re)) = 0 := by
      linear_combination
        A.re * hcircle₀₂ - (z₀.re + z₂.re) * hline₀₂
    have hsum₀₁ :
        A.re * (z₀.im + z₁.im) -
          A.im * (z₀.re + z₁.re) = 0 :=
      (mul_eq_zero.mp hfac₀₁).resolve_left (sub_ne_zero.mpr him₀₁)
    have hsum₀₂ :
        A.re * (z₀.im + z₂.im) -
          A.im * (z₀.re + z₂.re) = 0 :=
      (mul_eq_zero.mp hfac₀₂).resolve_left (sub_ne_zero.mpr him₀₂)
    have hline₁₂ :
        A.re * (z₁.re - z₂.re) +
          A.im * (z₁.im - z₂.im) = 0 := by
      nlinarith [hl₁, hl₂]
    have hperp₁₂ :
        A.re * (z₁.im - z₂.im) -
          A.im * (z₁.re - z₂.re) = 0 := by
      nlinarith [hsum₀₁, hsum₀₂]
    have hnorm_ne : A.re ^ 2 + A.im ^ 2 ≠ 0 := by
      intro hzero
      have hre0 : A.re = 0 := by
        nlinarith [sq_nonneg A.re, sq_nonneg A.im]
      exact hAre hre0
    have hdx :
        (A.re ^ 2 + A.im ^ 2) * (z₁.re - z₂.re) = 0 := by
      linear_combination A.re * hline₁₂ - A.im * hperp₁₂
    have hre : z₁.re = z₂.re :=
      sub_eq_zero.mp ((mul_eq_zero.mp hdx).resolve_left hnorm_ne)
    have him : z₁.im = z₂.im := by
      have hmul : A.re * (z₁.im - z₂.im) = 0 := by
        rw [hre] at hperp₁₂
        simpa only [sub_self, mul_zero, sub_zero] using hperp₁₂
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hAre)
    exact h₁₂ (Complex.ext hre him)
  · have hre₀₁ : z₀.re ≠ z₁.re := by
      intro hre
      apply h₀₁
      apply Complex.ext
      · exact hre
      · have hmul : A.im * (z₀.im - z₁.im) = 0 := by
          calc
            A.im * (z₀.im - z₁.im) =
                (A.re * z₀.re + A.im * z₀.im) -
                  (A.re * z₁.re + A.im * z₁.im) := by
                    rw [hre]
                    ring
            _ = 0 := by rw [hl₀, hl₁]; ring
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hAim)
    have hre₀₂ : z₀.re ≠ z₂.re := by
      intro hre
      apply h₀₂
      apply Complex.ext
      · exact hre
      · have hmul : A.im * (z₀.im - z₂.im) = 0 := by
          calc
            A.im * (z₀.im - z₂.im) =
                (A.re * z₀.re + A.im * z₀.im) -
                  (A.re * z₂.re + A.im * z₂.im) := by
                    rw [hre]
                    ring
            _ = 0 := by rw [hl₀, hl₂]; ring
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hAim)
    have hcircle₀₁ :
        (z₀.re - z₁.re) * (z₀.re + z₁.re) +
          (z₀.im - z₁.im) * (z₀.im + z₁.im) = 0 := by
      nlinarith [hz₀, hz₁]
    have hcircle₀₂ :
        (z₀.re - z₂.re) * (z₀.re + z₂.re) +
          (z₀.im - z₂.im) * (z₀.im + z₂.im) = 0 := by
      nlinarith [hz₀, hz₂]
    have hline₀₁ :
        A.re * (z₀.re - z₁.re) +
          A.im * (z₀.im - z₁.im) = 0 := by
      nlinarith [hl₀, hl₁]
    have hline₀₂ :
        A.re * (z₀.re - z₂.re) +
          A.im * (z₀.im - z₂.im) = 0 := by
      nlinarith [hl₀, hl₂]
    have hfac₀₁ :
        (z₀.re - z₁.re) *
          (A.im * (z₀.re + z₁.re) -
            A.re * (z₀.im + z₁.im)) = 0 := by
      linear_combination
        A.im * hcircle₀₁ - (z₀.im + z₁.im) * hline₀₁
    have hfac₀₂ :
        (z₀.re - z₂.re) *
          (A.im * (z₀.re + z₂.re) -
            A.re * (z₀.im + z₂.im)) = 0 := by
      linear_combination
        A.im * hcircle₀₂ - (z₀.im + z₂.im) * hline₀₂
    have hsum₀₁ :
        A.im * (z₀.re + z₁.re) -
          A.re * (z₀.im + z₁.im) = 0 :=
      (mul_eq_zero.mp hfac₀₁).resolve_left (sub_ne_zero.mpr hre₀₁)
    have hsum₀₂ :
        A.im * (z₀.re + z₂.re) -
          A.re * (z₀.im + z₂.im) = 0 :=
      (mul_eq_zero.mp hfac₀₂).resolve_left (sub_ne_zero.mpr hre₀₂)
    have hline₁₂ :
        A.re * (z₁.re - z₂.re) +
          A.im * (z₁.im - z₂.im) = 0 := by
      nlinarith [hl₁, hl₂]
    have hperp₁₂ :
        A.im * (z₁.re - z₂.re) -
          A.re * (z₁.im - z₂.im) = 0 := by
      nlinarith [hsum₀₁, hsum₀₂]
    have hnorm_ne : A.re ^ 2 + A.im ^ 2 ≠ 0 := by
      intro hzero
      have him0 : A.im = 0 := by
        nlinarith [sq_nonneg A.re, sq_nonneg A.im]
      exact hAim him0
    have hdy :
        (A.re ^ 2 + A.im ^ 2) * (z₁.im - z₂.im) = 0 := by
      linear_combination A.im * hline₁₂ - A.re * hperp₁₂
    have him : z₁.im = z₂.im :=
      sub_eq_zero.mp ((mul_eq_zero.mp hdy).resolve_left hnorm_ne)
    have hre : z₁.re = z₂.re := by
      have hmul : A.im * (z₁.re - z₂.re) = 0 := by
        rw [him] at hperp₁₂
        simpa only [sub_self, mul_zero, sub_zero] using hperp₁₂
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hAim)
    exact h₁₂ (Complex.ext hre him)

theorem no_two_points_with_three_common_root_distances
    {K : Type*} [Field K] [NumberField K]
    (x₀ x₁ y₀ y₁ y₂ : K)
    (hx : x₀ ≠ x₁)
    (hy₀₁ : y₀ ≠ y₁) (hy₀₂ : y₀ ≠ y₂) (hy₁₂ : y₁ ≠ y₂)
    (h₀₀ : IsOfFinOrder (y₀ - x₀))
    (h₁₀ : IsOfFinOrder (y₁ - x₀))
    (h₂₀ : IsOfFinOrder (y₂ - x₀))
    (h₀₁ : IsOfFinOrder (y₀ - x₁))
    (h₁₁ : IsOfFinOrder (y₁ - x₁))
    (h₂₁ : IsOfFinOrder (y₂ - x₁)) :
    False := by
  let ι : K →+* ℂ := Classical.choice (inferInstance : Nonempty (K →+* ℂ))
  let A : ℂ := ι (x₁ - x₀)
  let z₀ : ℂ := ι (y₀ - x₀)
  let z₁ : ℂ := ι (y₁ - x₀)
  let z₂ : ℂ := ι (y₂ - x₀)
  have hA : A ≠ 0 := by
    intro hzero
    apply hx
    have hsub : x₁ - x₀ = 0 := by
      apply ι.injective
      simpa only [A, map_zero] using hzero
    exact (sub_eq_zero.mp hsub).symm
  have hnormSq {z : K} (hz : IsOfFinOrder z) :
      Complex.normSq (ι z) = 1 := by
    rw [Complex.normSq_eq_norm_sq,
      RootGeometry.embedding_norm_eq_one_of_isOfFinOrder ι hz]
    norm_num
  have hz₀ : Complex.normSq z₀ = 1 := hnormSq h₀₀
  have hz₁ : Complex.normSq z₁ = 1 := hnormSq h₁₀
  have hz₂ : Complex.normSq z₂ = 1 := hnormSq h₂₀
  have hdiff (y : K) :
      ι (y - x₀) - A = ι (y - x₁) := by
    dsimp only [A]
    simp only [map_sub]
    ring
  have hA₀ : Complex.normSq (z₀ - A) = 1 := by
    rw [show z₀ - A = ι (y₀ - x₁) by
      simpa only [z₀] using hdiff y₀]
    exact hnormSq h₀₁
  have hA₁ : Complex.normSq (z₁ - A) = 1 := by
    rw [show z₁ - A = ι (y₁ - x₁) by
      simpa only [z₁] using hdiff y₁]
    exact hnormSq h₁₁
  have hA₂ : Complex.normSq (z₂ - A) = 1 := by
    rw [show z₂ - A = ι (y₂ - x₁) by
      simpa only [z₂] using hdiff y₂]
    exact hnormSq h₂₁
  have hz_ne {y y' : K} (hyy : y ≠ y') :
      ι (y - x₀) ≠ ι (y' - x₀) := by
    intro heq
    apply hyy
    have := ι.injective heq
    calc
      y = (y - x₀) + x₀ := by ring
      _ = (y' - x₀) + x₀ := by rw [this]
      _ = y' := by ring
  exact no_three_points_on_two_unit_circles
    A z₀ z₁ z₂ hA hz₀ hz₁ hz₂ hA₀ hA₁ hA₂
      (hz_ne hy₀₁) (hz_ne hy₀₂) (hz_ne hy₁₂)

end Submission.SmallFiveInjective
