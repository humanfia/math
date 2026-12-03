import Mathlib

/-! Convex fibers of firmly nonexpansive maps and injectivity away from
critical points. -/

open Set
open scoped Topology

namespace Submission.Obl.Root.FirmFibers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Fibers of a firmly nonexpansive map are convex. -/
theorem convex_fibers {F : E → E}
    (hF : ∀ x y, ‖F x-F y‖^2 ≤ inner ℝ (F x-F y) (x-y)) (v : E) :
    Convex ℝ (F ⁻¹' {v}) := by
  intro x hx y hy a b ha hb hab
  change F x = v at hx
  change F y = v at hy
  let z := a•x+b•y
  have h1 := hF z x
  have h2 := hF z y
  rw [hx] at h1
  rw [hy] at h2
  have hz : a•(z-x)+b•(z-y) = 0 := by
    calc
      _ = (a+b)•z-(a•x+b•y) := by module
      _ = 0 := by rw [hab,one_smul]; exact sub_self z
  have hsum : a*inner ℝ (F z-v) (z-x)+b*inner ℝ (F z-v) (z-y) = 0 := by
    rw [← inner_smul_right, ← inner_smul_right, ← inner_add_right, hz, inner_zero_right]
  have hn : ‖F z-v‖^2 = 0 := by
    have hh1 := mul_le_mul_of_nonneg_left h1 ha
    have hh2 := mul_le_mul_of_nonneg_left h2 hb
    have hh : (a+b)*‖F z-v‖^2 ≤ 0 := by nlinarith only [hh1,hh2,hsum]
    rw [hab,one_mul] at hh
    exact le_antisymm hh (sq_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hn))

/-- At a differentiability point with injective derivative, a map with convex
fibers has a singleton fiber. -/
theorem fiber_unique_of_injective_derivative {F : E → E} (hc : ∀ v, Convex ℝ (F ⁻¹' {v}))
    {x y : E} {D : E →L[ℝ] E} (hd : HasFDerivAt F D x) (hD : Function.Injective D)
    (hxy : F x = F y) : x = y := by
  have hline (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : F (x+t•(y-x)) = F x := by
    have hx : x ∈ F ⁻¹' {F x} := rfl
    have hy : y ∈ F ⁻¹' {F x} := hxy.symm
    have hh := hc (F x) hx hy (sub_nonneg.mpr ht.2) ht.1
      (by ring : 1-t+t=1)
    have he : (1-t)•x+t•y = x+t•(y-x) := by module
    rwa [he] at hh
  have hp : HasDerivAt (fun t : ℝ => x+t•(y-x)) (y-x) 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const (y-x)).const_add x
  have hd' : HasFDerivAt F D (x+(0:ℝ)•(y-x)) := by simpa using hd
  have hcomp := hd'.comp_hasDerivAt 0 hp
  have hconst : HasDerivWithinAt (fun t : ℝ => F (x+t•(y-x))) 0 (Icc (0:ℝ) 1) 0 :=
    ((hasDerivAt_const (0:ℝ) (F x)).hasDerivWithinAt).congr_of_mem hline (by simp)
  have hzero : D (y-x) = 0 :=
    (uniqueDiffOn_Icc_zero_one 0 (by simp)).eq_deriv _ hcomp.hasDerivWithinAt hconst
  have he : y-x=0 := hD (by simpa using hzero : D (y-x)=D 0)
  exact (sub_eq_zero.mp he).symm

/-- A map with convex fibers is injective on its noncritical differentiability set. -/
theorem injOn_noncritical [FiniteDimensional ℝ E] {F : E → E}
    (hc : ∀ v, Convex ℝ (F ⁻¹' {v})) :
    InjOn F {x | DifferentiableAt ℝ F x ∧ (fderiv ℝ F x).det ≠ 0} := by
  intro x hx y _ hxy
  have hker : LinearMap.ker (fderiv ℝ F x).toLinearMap = ⊥ := by
    by_contra h
    exact hx.2 (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr h)
  exact fiber_unique_of_injective_derivative hc hx.1.hasFDerivAt
    (LinearMap.ker_eq_bot.mp hker) hxy

end Submission.Obl.Root.FirmFibers
