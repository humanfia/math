import Mathlib

/-!
# Scalar maximum bounds on a finite cylinder

These estimates require a time-derivative inequality only at spatial maxima.
They can be applied after a geometric evolution equation has been derived.
-/

open Set Filter Topology

namespace Submission.Obl.SphereFlow__SurfaceParabolic__bounded_continuation

/-- A continuous function cannot cross a constant upper barrier when its time
derivative at every spatial maximum above that barrier is nonpositive. -/
theorem upper_bound_of_spatial_max_derivative
    {M : Type*} [TopologicalSpace M] [CompactSpace M]
    {w : ℝ → M → ℝ} {T C : ℝ}
    (hc : ContinuousOn (fun p : ℝ × M => w p.1 p.2) (Ico 0 T ×ˢ univ))
    (hi : ∀ x : M, w 0 x ≤ C)
    (hd : ∀ t : ℝ, 0 < t → t < T → ∀ x : M,
      (∀ y : M, w t y ≤ w t x) → C < w t x →
      ∃ d : ℝ, HasDerivAt (fun s => w s x) d t ∧ d ≤ 0) :
    ∀ t : ℝ, 0 ≤ t → t < T → ∀ x : M, w t x ≤ C := by
  intro t ht htT x
  by_contra hn
  have hpos : 0 < w t x - C := sub_pos.mpr (lt_of_not_ge hn)
  let eps : ℝ := (w t x - C) / (2 * (t + 1))
  have hden : 0 < 2 * (t + 1) := by positivity
  have heps : 0 < eps := div_pos hpos hden
  have heps_eq : eps * (2 * (t + 1)) = w t x - C := by
    dsimp only [eps]
    exact div_mul_cancel₀ _ hden.ne'
  let f : ℝ × M → ℝ := fun p => w p.1 p.2 - eps * p.1
  have hft : C < f (t, x) := by dsimp [f]; nlinarith
  have hsub : Icc 0 t ×ˢ (univ : Set M) ⊆ Ico 0 T ×ˢ univ := by
    intro p hp
    exact ⟨⟨hp.1.1, hp.1.2.trans_lt htT⟩, hp.2⟩
  have hfc : ContinuousOn f (Icc 0 t ×ˢ univ) :=
    (hc.mono hsub).sub (continuous_const.mul continuous_fst).continuousOn
  obtain ⟨⟨s, y⟩, hsy, hmax⟩ := (isCompact_Icc.prod isCompact_univ).exists_isMaxOn
    ⟨(t, x), ⟨ht, le_rfl⟩, mem_univ _⟩ hfc
  have hmax' : ∀ r ∈ Icc 0 t, ∀ z : M, f (r, z) ≤ f (s, y) :=
    fun r hr z => isMaxOn_iff.mp hmax (r, z) ⟨hr, mem_univ _⟩
  have hfy : C < f (s, y) := hft.trans_le (hmax' t ⟨ht, le_rfl⟩ x)
  have hs : 0 < s := by
    rcases hsy.1.1.eq_or_lt with heq | hlt
    · have h0 := hi y
      change 0 = s at heq
      rw [← heq] at hfy
      simp only [f, mul_zero, sub_zero] at hfy
      linarith
    · exact hlt
  have hsT : s < T := hsy.1.2.trans_lt htT
  have hspatial : ∀ z : M, w s z ≤ w s y := by
    intro z
    have h := hmax' s hsy.1 z
    dsimp only [f] at h
    linarith
  have hwy : C < w s y := by
    have hnonneg : 0 ≤ eps * s := mul_nonneg heps.le hs.le
    dsimp only [f] at hfy
    linarith
  obtain ⟨d, hder, hd0⟩ := hd s hs hsT y hspatial hwy
  have hdf : HasDerivAt (fun r => f (r, y)) (d - eps) s := by
    convert! hder.sub ((hasDerivAt_id' s).const_mul eps) using 1
    simp
  have hlm : IsLocalMaxOn (fun r => f (r, y)) (Icc 0 t) s :=
    (isMaxOn_iff.mpr (fun r hr => hmax' r hr y)).isLocalMaxOn
  have hcone : (0 : ℝ) - s ∈ posTangentConeAt (Icc 0 t) s :=
    sub_mem_posTangentConeAt_of_segment_subset
      ((convex_Icc 0 t).segment_subset hsy.1 ⟨le_rfl, ht⟩)
  have hsign := hlm.hasFDerivWithinAt_nonpos hdf.hasDerivWithinAt hcone
  simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, zero_sub] at hsign
  have hmul : 0 < (d - eps) * (-s) := mul_pos_of_neg_of_neg (by linarith) (neg_neg_of_pos hs)
  linarith

/-- Linear growth of a nonnegative scalar at spatial maxima gives a uniform
bound on every finite cylinder. -/
theorem upper_bound_of_linear_spatial_max_derivative
    {M : Type*} [TopologicalSpace M] [CompactSpace M]
    {q : ℝ → M → ℝ} {T A B C : ℝ} (_hT : 0 < T) (hC : 0 ≤ C)
    (hc : ContinuousOn (fun p : ℝ × M => q p.1 p.2) (Ico 0 T ×ˢ univ))
    (hq : ∀ t : ℝ, 0 ≤ t → t < T → ∀ x : M, 0 ≤ q t x)
    (hi : ∀ x : M, q 0 x ≤ C)
    (hd : ∀ t : ℝ, 0 < t → t < T → ∀ x : M,
      (∀ y : M, q t y ≤ q t x) →
      ∃ d : ℝ, HasDerivAt (fun s => q s x) d t ∧ d ≤ A * q t x + B) :
    ∀ t : ℝ, 0 ≤ t → t < T → ∀ x : M,
      q t x ≤ (C + 1) * Real.exp ((|A| + |B| + 1) * T) := by
  let L : ℝ := |A| + |B| + 1
  have hL : 0 < L := by dsimp [L]; positivity
  have hAL : A ≤ L := by dsimp [L]; linarith [le_abs_self A, abs_nonneg B]
  have hBL : B ≤ L := by dsimp [L]; linarith [le_abs_self B, abs_nonneg A]
  let r : ℝ → M → ℝ := fun t x => Real.exp (-L * t) * (q t x + 1)
  have hrc : ContinuousOn (fun p : ℝ × M => r p.1 p.2) (Ico 0 T ×ˢ univ) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_fst)).continuousOn.mul
      (hc.add continuousOn_const)
  have hri : ∀ x : M, r 0 x ≤ C + 1 := by
    intro x
    simp only [r, mul_zero, Real.exp_zero, one_mul]
    linarith [hi x]
  have hrd : ∀ t : ℝ, 0 < t → t < T → ∀ x : M,
      (∀ y : M, r t y ≤ r t x) → C + 1 < r t x →
      ∃ d : ℝ, HasDerivAt (fun s => r s x) d t ∧ d ≤ 0 := by
    intro t ht htT x hm _
    have hmax : ∀ y : M, q t y ≤ q t x := by
      intro y
      have h := (mul_le_mul_iff_right₀ (Real.exp_pos (-L * t))).mp (hm y)
      linarith
    obtain ⟨d, hder, hdb⟩ := hd t ht htT x hmax
    refine ⟨Real.exp (-L * t) * (d - L * (q t x + 1)), ?_, ?_⟩
    · have he := ((hasDerivAt_id' t).const_mul (-L)).exp
      exact (he.mul (hder.add_const 1)).congr_deriv (by ring)
    · have hq0 := hq t ht.le htT x
      have hAd : A * q t x ≤ L * q t x := mul_le_mul_of_nonneg_right hAL hq0
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
  have hrb := upper_bound_of_spatial_max_derivative hrc hri hrd
  intro t ht htT x
  have hr := hrb t ht htT x
  have he : Real.exp (L * t) * Real.exp (-L * t) = 1 := by
    rw [← Real.exp_add, show L * t + -L * t = 0 by ring, Real.exp_zero]
  have hq' : q t x + 1 ≤ (C + 1) * Real.exp (L * t) := by
    have hh := mul_le_mul_of_nonneg_left hr (Real.exp_pos (L * t)).le
    dsimp only [r] at hh
    rw [← mul_assoc, he, one_mul] at hh
    simpa only [mul_comm] using hh
  have hexp : (C + 1) * Real.exp (L * t) ≤ (C + 1) * Real.exp (L * T) := by
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htT.le hL.le)
  exact (by linarith : q t x ≤ (C + 1) * Real.exp (L * t)).trans hexp

/-- A negative quadratic reaction at spatial maxima controls a scalar that
is bounded above by the reacting quantity plus a fixed constant. -/
theorem upper_bound_of_quadratic_spatial_max_derivative
    {M : Type*} [TopologicalSpace M] [CompactSpace M]
    {w r : ℝ → M → ℝ} {T C L D : ℝ}
    (hc : ContinuousOn (fun p : ℝ × M => w p.1 p.2) (Ico 0 T ×ˢ univ))
    (hi : ∀ x : M, w 0 x ≤ C)
    (hr : ∀ t : ℝ, 0 ≤ t → t < T → ∀ x : M, w t x ≤ r t x + L)
    (hd : ∀ t : ℝ, 0 < t → t < T → ∀ x : M,
      (∀ y : M, w t y ≤ w t x) →
      ∃ d : ℝ, HasDerivAt (fun s => w s x) d t ∧ d ≤ D - (r t x) ^ 2 / 2) :
    ∀ t : ℝ, 0 ≤ t → t < T → ∀ x : M, w t x ≤ max C (L + |D| + 1) := by
  apply upper_bound_of_spatial_max_derivative hc
    (fun x => (hi x).trans (le_max_left _ _))
  intro t ht htT x hm hw
  obtain ⟨d, hder, hdb⟩ := hd t ht htT x hm
  refine ⟨d, hder, ?_⟩
  have hrel := hr t ht.le htT x
  have hlarge : |D| + 1 < r t x := by
    have := le_max_right C (L + |D| + 1)
    linarith
  nlinarith [sq_nonneg (r t x - 1), le_abs_self D]

end Submission.Obl.SphereFlow__SurfaceParabolic__bounded_continuation
