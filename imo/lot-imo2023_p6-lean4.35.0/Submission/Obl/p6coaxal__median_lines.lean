import Mathlib
import ChallengeDeps
import Submission.Obl.p6coaxal__angle
set_option linter.unusedVariables false

/-!
# `Submission.p6coaxal.median_lines`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.p6coaxal__median_lines`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/p6coaxal__median_lines/`
belong to this obligation.

The mathematical content: the model triangle `(1, ω, ω²)` with `ω = exp(2πi/3)` has the
property that the perpendicular bisector of `ω` and `ω²` is the real axis, that of `ω²` and
`1` is the line `ℝω`, and that of `1` and `ω` is the line `ℝω²`. The three distance
hypotheses, transported by the similarity `f`, put `f A₁`, `f B₁`, `f C₁` on those three
perpendicular bisectors.
-/

namespace Submission.Obl.p6coaxal__median_lines

open Submission.Obl.p6coaxal__angle (W W_re W_im W_sq_re W_sq_im)

/-- The set of points equidistant from `ω` and `ω²` is the real axis. -/
lemma exists_real_of_dist_W (z : ℂ) (h : dist z W = dist z (W ^ 2)) :
    ∃ p : ℝ, z = (p : ℂ) := by
  have h2 : dist z W ^ 2 = dist z (W ^ 2) ^ 2 := by rw [h]
  rw [Complex.dist_eq_re_im, Complex.dist_eq_re_im, W_re, W_im, W_sq_re, W_sq_im] at h2
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at h2
  have hs : (0 : ℝ) < Real.sqrt 3 / 2 := by positivity
  have hz : z.im = 0 := by nlinarith
  exact ⟨z.re, by apply Complex.ext <;> simp [hz]⟩

/-- The set of points equidistant from `ω²` and `1` is the line `ℝω`. -/
lemma exists_mul_W_of_dist (z : ℂ) (h : dist z (W ^ 2) = dist z 1) :
    ∃ q : ℝ, z = (q : ℂ) * W := by
  have h2 : dist z (W ^ 2) ^ 2 = dist z 1 ^ 2 := by rw [h]
  rw [Complex.dist_eq_re_im, Complex.dist_eq_re_im, W_sq_re, W_sq_im] at h2
  simp only [Complex.one_re, Complex.one_im] at h2
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at h2
  have hs : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hlin : 3 * z.re + 2 * z.im * (Real.sqrt 3 / 2) = 0 := by nlinarith
  have him : z.im = -(2 * (Real.sqrt 3 / 2)) * z.re := by
    linear_combination ((2 / 3) * (Real.sqrt 3 / 2)) * hlin - ((4 / 3) * z.im) * hs
  refine ⟨-2 * z.re, ?_⟩
  apply Complex.ext
  · simp [Complex.mul_re, W_re, W_im]
    ring
  · simp [Complex.mul_re, Complex.mul_im, W_re, W_im]
    rw [him]
    ring

/-- The set of points equidistant from `1` and `ω` is the line `ℝω²`. -/
lemma exists_mul_W_sq_of_dist (z : ℂ) (h : dist z 1 = dist z W) :
    ∃ r : ℝ, z = (r : ℂ) * W ^ 2 := by
  have h2 : dist z 1 ^ 2 = dist z W ^ 2 := by rw [h]
  rw [Complex.dist_eq_re_im, Complex.dist_eq_re_im, W_re, W_im] at h2
  simp only [Complex.one_re, Complex.one_im] at h2
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at h2
  have hs : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hlin : 3 * z.re - 2 * z.im * (Real.sqrt 3 / 2) = 0 := by nlinarith
  have him : z.im = 2 * (Real.sqrt 3 / 2) * z.re := by
    linear_combination (-(2 / 3) * (Real.sqrt 3 / 2)) * hlin - ((4 / 3) * z.im) * hs
  refine ⟨-2 * z.re, ?_⟩
  apply Complex.ext
  · simp [Complex.mul_re, W_sq_re, W_sq_im]
    ring
  · simp [Complex.mul_re, Complex.mul_im, W_sq_re, W_sq_im]
    rw [him]
    ring

end Submission.Obl.p6coaxal__median_lines

theorem Submission.p6coaxal.median_lines : ∀ {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P] (A B C A₁ B₁ C₁ : P) (hBA : dist B A₁ = dist A₁ C) (hCB : dist C B₁ = dist B₁ A) (hAC : dist A C₁ = dist C₁ B) (f : P →ᵃ[ℝ] Complex) (c : ℝ) (hf : ∀ x y : P, dist (f x) (f y) = c * dist x y) (hfA : f A = 1) (hfB : f B = Complex.exp ((2 * Real.pi / 3) * Complex.I)) (hfC : f C = (Complex.exp ((2 * Real.pi / 3) * Complex.I)) ^ 2), ∃ p q r : ℝ, f A₁ = (p : ℂ) ∧ f B₁ = (q : ℂ) * Complex.exp ((2 * Real.pi / 3) * Complex.I) ∧ f C₁ = (r : ℂ) * (Complex.exp ((2 * Real.pi / 3) * Complex.I)) ^ 2 := by
  intro V P hVadd hVip hPmet hPtors A B C A₁ B₁ C₁ hBA hCB hAC f c hf hfA hfB hfC
  -- The three distance hypotheses, transported by the similarity, are equidistance
  -- statements for the pairs `(ω, ω²)`, `(ω², 1)` and `(1, ω)`.
  have h1 : dist (f A₁) Submission.Obl.p6coaxal__angle.W =
      dist (f A₁) (Submission.Obl.p6coaxal__angle.W ^ 2) := by
    have e : dist (f B) (f A₁) = dist (f A₁) (f C) := by
      rw [hf B A₁, hf A₁ C, hBA]
    have e' : dist (f A₁) (f B) = dist (f A₁) (f C) := by
      rw [dist_comm (f A₁) (f B)]
      exact e
    simpa [Submission.Obl.p6coaxal__angle.W, hfB, hfC] using e'
  have h2 : dist (f B₁) (Submission.Obl.p6coaxal__angle.W ^ 2) =
      dist (f B₁) 1 := by
    have e : dist (f C) (f B₁) = dist (f B₁) (f A) := by
      rw [hf C B₁, hf B₁ A, hCB]
    have e' : dist (f B₁) (f C) = dist (f B₁) (f A) := by
      rw [dist_comm (f B₁) (f C)]
      exact e
    simpa [Submission.Obl.p6coaxal__angle.W, hfA, hfB, hfC] using e'
  have h3 : dist (f C₁) 1 = dist (f C₁) Submission.Obl.p6coaxal__angle.W := by
    have e : dist (f A) (f C₁) = dist (f C₁) (f B) := by
      rw [hf A C₁, hf C₁ B, hAC]
    have e' : dist (f C₁) (f A) = dist (f C₁) (f B) := by
      rw [dist_comm (f C₁) (f A)]
      exact e
    simpa [Submission.Obl.p6coaxal__angle.W, hfA, hfB] using e'
  obtain ⟨p, hp⟩ := Submission.Obl.p6coaxal__median_lines.exists_real_of_dist_W (f A₁) h1
  obtain ⟨q, hq⟩ := Submission.Obl.p6coaxal__median_lines.exists_mul_W_of_dist (f B₁) h2
  obtain ⟨r, hr⟩ := Submission.Obl.p6coaxal__median_lines.exists_mul_W_sq_of_dist (f C₁) h3
  exact ⟨p, q, r, hp, hq, hr⟩
