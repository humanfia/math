import Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound.TurningIntegral

open Set MeasureTheory
open scoped Topology

namespace Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound

theorem integral_logDerivative_straight_homotopy {f f' g g' : ℝ → ℂ}
    (hf : ∀ t, HasDerivAt f (f' t) t) (hg : ∀ t, HasDerivAt g (g' t) t)
    (hf' : Continuous f') (hg' : Continuous g') {a b : ℝ}
    (hfe : f b = f a) (hge : g b = g a)
    (hne : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, (1 - u) • f t + u • g t ≠ 0) :
    (∫ t in a..b, f' t / f t) = ∫ t in a..b, g' t / g t := by
  let P := Icc (0 : ℝ) 1
  let H : P → ℝ → ℂ := fun u t => (1 - u.1) • f t + u.1 • g t
  let H' : P → ℝ → ℂ := fun u t => (1 - u.1) • f' t + u.1 • g' t
  have hfc : Continuous f := continuous_iff_continuousAt.mpr (fun t => (hf t).continuousAt)
  have hgc : Continuous g := continuous_iff_continuousAt.mpr (fun t => (hg t).continuousAt)
  have hHd (u : P) (t : ℝ) : HasDerivAt (H u) (H' u t) t :=
    ((hf t).const_smul (1 - u.1)).add ((hg t).const_smul u.1)
  have hHc : Continuous (Function.uncurry H) := by dsimp [H, Function.uncurry]; fun_prop
  have hH'c : Continuous (Function.uncurry H') := by dsimp [H', Function.uncurry]; fun_prop
  have hHne (u : P) (t : ℝ) : H u t ≠ 0 := hne u.1 u.2 t
  have hHe (u : P) : H u b = H u a := by dsimp only [H]; rw [hfe, hge]
  let p : P := ⟨0, by norm_num [P]⟩
  let q : P := ⟨1, by norm_num [P]⟩
  have h := integral_logDerivative_constant hHd hHc hH'c hHne hHe p q
  simpa only [H, H', p, q, sub_zero, sub_self, zero_smul, one_smul, zero_add, add_zero] using h

lemma triangular_straight_homotopy_ne_zero {z w : ℂ} (hz : z ≠ 0)
    {A B C u : ℝ} (hA : 0 < A) (hC : 0 < C) (hu : u ∈ Icc (0 : ℝ) 1)
    (hw : w = ((A * z.re + B * z.im : ℝ) : ℂ) + (C * z.im : ℝ) * Complex.I) :
    (1 - u) • z + u • w ≠ 0 := by
  have hcoef {d : ℝ} (hd : 0 < d) : 0 < (1 - u) + u * d := by
    by_cases he : u = 1
    · simpa only [he, sub_self, zero_add, one_mul] using hd
    exact add_pos_of_pos_of_nonneg (sub_pos.mpr (lt_of_le_of_ne hu.2 he))
      (mul_nonneg hu.1 hd.le)
  intro he
  have hi := congrArg Complex.im he
  have hr := congrArg Complex.re he
  rw [hw] at hi hr
  simp only [Complex.add_im, Complex.add_re, Complex.smul_im, Complex.smul_re,
    Complex.ofReal_im, Complex.ofReal_re, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.zero_im, Complex.zero_re,
    mul_zero, zero_mul, sub_zero, add_zero, zero_add, mul_one, smul_eq_mul] at hi hr
  have hzi : z.im = 0 := by
    apply (mul_eq_zero.mp (show ((1 - u) + u * C) * z.im = 0 by nlinarith [hi])).resolve_left
    exact (hcoef hC).ne'
  have hzr : z.re = 0 := by
    rw [hzi] at hr
    apply (mul_eq_zero.mp (show ((1 - u) + u * A) * z.re = 0 by nlinarith [hr])).resolve_left
    exact (hcoef hA).ne'
  exact hz (Complex.ext hzr hzi)

/-- A varying upper-triangular coframe with positive diagonal preserves the
turning integral of every nonvanishing closed vector loop. -/
theorem integral_logDerivative_triangular {f f' g g' : ℝ → ℂ}
    (hf : ∀ t, HasDerivAt f (f' t) t) (hg : ∀ t, HasDerivAt g (g' t) t)
    (hf' : Continuous f') (hg' : Continuous g') {a b : ℝ}
    (hfe : f b = f a) (hge : g b = g a) (hne : ∀ t, f t ≠ 0)
    (htri : ∀ t, ∃ A B C : ℝ, 0 < A ∧ 0 < C ∧
      g t = ((A * (f t).re + B * (f t).im : ℝ) : ℂ) + (C * (f t).im : ℝ) * Complex.I) :
    (∫ t in a..b, f' t / f t) = ∫ t in a..b, g' t / g t := by
  apply integral_logDerivative_straight_homotopy hf hg hf' hg' hfe hge
  intro u hu t
  obtain ⟨A, B, C, hA, hC, he⟩ := htri t
  exact triangular_straight_homotopy_ne_zero (hne t) hA hC hu he

end Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound
