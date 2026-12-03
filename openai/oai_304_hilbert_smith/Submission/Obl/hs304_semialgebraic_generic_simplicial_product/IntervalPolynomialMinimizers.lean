import Submission.Obl.hs304_semialgebraic_generic_simplicial_product.ContinuousMinimizers
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Rolle

set_option autoImplicit false

namespace Submission.Obl.hs304_semialgebraic_generic_simplicial_product

open Set Topology

noncomputable section

namespace IntervalPolynomialMinimizers

theorem eval_injOn_of_derivative_nonzero (p : Polynomial ℝ) (a b : ℝ)
    (hd : ∀ t ∈ Ioo a b, p.derivative.eval t ≠ 0) :
    Set.InjOn p.eval (Icc a b) := by
  have hnot (x y : ℝ) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b)
      (hxy : x < y) (heq : p.eval x = p.eval y) : False := by
    obtain ⟨c, hc, hzero⟩ := exists_hasDerivAt_eq_zero hxy
      p.continuous.continuousOn heq (fun t _ => p.hasDerivAt t)
    exact hd c ⟨lt_of_le_of_lt hx.1 hc.1, lt_of_lt_of_le hc.2 hy.2⟩ hzero
  intro x hx y hy heq
  by_contra hxy
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · exact hnot x y hx hy hlt heq
  · exact hnot y x hy hx hgt heq.symm

theorem squared_minimizer_unique (p : Polynomial ℝ) (a b : ℝ)
    (hd : ∀ t ∈ Ioo a b, p.derivative.eval t ≠ 0)
    (x y : ℝ) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b)
    (hminx : ∀ s ∈ Icc a b, (p.eval x) ^ 2 ≤ (p.eval s) ^ 2)
    (hminy : ∀ s ∈ Icc a b, (p.eval y) ^ 2 ≤ (p.eval s) ^ 2) : x = y := by
  have hnot (x y : ℝ) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b)
      (hxy : x < y)
      (hminx : ∀ s ∈ Icc a b, (p.eval x) ^ 2 ≤ (p.eval s) ^ 2)
      (hminy : ∀ s ∈ Icc a b, (p.eval y) ^ 2 ≤ (p.eval s) ^ 2) : False := by
    have heq : (p.eval x) ^ 2 = (p.eval y) ^ 2 :=
      le_antisymm (hminx y hy) (hminy x hx)
    obtain ⟨c, hc, hzero⟩ := exists_hasDerivAt_eq_zero hxy
      (p.continuous.pow 2).continuousOn heq (fun t _ => (p.hasDerivAt t).pow 2)
    have hdc : p.derivative.eval c ≠ 0 :=
      hd c ⟨lt_of_le_of_lt hx.1 hc.1, lt_of_lt_of_le hc.2 hy.2⟩
    have hmul : (2 * p.eval c) * p.derivative.eval c = 0 := by
      simpa only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] using hzero
    have hpc : p.eval c = 0 := by
      have htwo := (mul_eq_zero.mp hmul).resolve_right hdc
      linarith
    have hpx : p.eval x = 0 := by
      have h := hminx c ⟨le_trans hx.1 hc.1.le, le_trans hc.2.le hy.2⟩
      rw [hpc, zero_pow (by decide : 2 ≠ 0)] at h
      nlinarith [sq_nonneg (p.eval x)]
    have hpy : p.eval y = 0 := by
      have h := hminy c ⟨le_trans hx.1 hc.1.le, le_trans hc.2.le hy.2⟩
      rw [hpc, zero_pow (by decide : 2 ≠ 0)] at h
      nlinarith [sq_nonneg (p.eval y)]
    exact (ne_of_lt hxy)
      (eval_injOn_of_derivative_nonzero p a b hd hx hy (hpx.trans hpy.symm))
  by_contra hxy
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · exact hnot x y hx hy hlt hminx hminy
  · exact hnot y x hy hx hgt hminy hminx

theorem squared_minimizer_boundary_or_root (p : Polynomial ℝ) (a b r : ℝ)
    (hd : ∀ t ∈ Ioo a b, p.derivative.eval t ≠ 0)
    (hr : r ∈ Icc a b)
    (hmin : ∀ s ∈ Icc a b, (p.eval r) ^ 2 ≤ (p.eval s) ^ 2) :
    r = a ∨ r = b ∨ p.eval r = 0 := by
  by_cases ha : r = a
  · exact Or.inl ha
  by_cases hb : r = b
  · exact Or.inr (Or.inl hb)
  have hleft : a < r := lt_of_le_of_ne hr.1 (Ne.symm ha)
  have hright : r < b := lt_of_le_of_ne hr.2 hb
  have hm : IsMinOn (fun s => (p.eval s) ^ 2) (Icc a b) r := hmin
  have hlocal : IsLocalMin (fun s => (p.eval s) ^ 2) r :=
    hm.isLocalMinOn.isLocalMin (Icc_mem_nhds hleft hright)
  have hzero := hlocal.hasDerivAt_eq_zero ((p.hasDerivAt r).pow 2)
  have hmul : (2 * p.eval r) * p.derivative.eval r = 0 := by
    simpa only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] using hzero
  have htwo := (mul_eq_zero.mp hmul).resolve_right (hd r ⟨hleft, hright⟩)
  exact Or.inr (Or.inr (by linarith))

/-- A polynomial family has a continuous clipped root between any two
continuous levels containing no derivative root in their open gap. -/
theorem exists_continuous_clipped_root {B : Type*} [TopologicalSpace B]
    (P : B → Polynomial ℝ) (hP : Continuous (fun z : B × ℝ => (P z.1).eval z.2))
    (l u : C(B, ℝ)) (hlu : ∀ b, l b ≤ u b)
    (hd : ∀ b t, l b < t → t < u b → (P b).derivative.eval t ≠ 0) :
    ∃ r : C(B, ℝ), ∀ b,
      r b ∈ Icc (l b) (u b) ∧
      (r b = l b ∨ r b = u b ∨ (P b).eval (r b) = 0) ∧
      ∀ t ∈ Icc (l b) (u b), (P b).eval t = 0 → r b = t := by
  obtain ⟨r, hr⟩ := ContinuousMinimizers.exists_continuous_interval_minimizer
    l u hlu ⟨fun z => ((P z.1).eval z.2) ^ 2, hP.pow 2⟩ (by
      intro b x y hx hy hminx hminy
      exact squared_minimizer_unique (P b) (l b) (u b)
        (fun t ht => hd b t ht.1 ht.2) x y hx hy hminx hminy)
  refine ⟨r, fun b => ⟨(hr b).1, ?_, ?_⟩⟩
  · exact squared_minimizer_boundary_or_root (P b) (l b) (u b) (r b)
      (fun t ht => hd b t ht.1 ht.2) (hr b).1 (hr b).2
  · intro t ht hroot
    apply squared_minimizer_unique (P b) (l b) (u b)
      (fun t ht => hd b t ht.1 ht.2) (r b) t (hr b).1 ht (hr b).2
    intro s hs
    rw [hroot, zero_pow (by decide : 2 ≠ 0)]
    exact sq_nonneg _

end IntervalPolynomialMinimizers

end

end Submission.Obl.hs304_semialgebraic_generic_simplicial_product
