-- Adapted from this LOT tree, o060/x0157 at 85118ab, CylinderBarrier.lean.
-- Adapted from this LOT tree, o058/x0142 at 5003591, CylinderBarrier.lean.
import Mathlib

/-! # A quadratic growth barrier on the entire cylinder -/

noncomputable section
namespace Submission.Obl.Weinstein__forcedCrossingSlabBudget.CylinderBarrier

open Set Filter Metric
open scoped Topology

private theorem second_deriv_nonpos {f : ℝ → ℝ} {s : ℝ} (hc : ContinuousAt f s)
    (hm : IsLocalMax f s) : deriv (deriv f) s ≤ 0 := by
  by_contra! h
  have lo := isLocalMin_of_deriv_deriv_pos h hm.deriv_eq_zero hc
  have near : f =ᶠ[𝓝 s] fun _ => f s := (hm.and lo).mono fun _ he => he.1.antisymm he.2
  exact h.ne' (by simpa only [deriv_const'] using near.deriv.deriv_eq)

/-- At a positive weighted maximum, the scalar second derivative contributes
at most a multiple of the value divided by the square of the weight. -/
private theorem weighted_max {f : ℝ → ℝ} (df : Differentiable ℝ f) {R t s : ℝ}
    (hF : 0 < R^2-(s-t)^2) (pos : 0 < deriv (deriv f) s)
    (hm : IsLocalMax (fun x => (R^2-(x-t)^2)^2*f x) s) :
    (R^2-(s-t)^2)^2*deriv (deriv f) s ≤ (24*(s-t)^2+4*(R^2-(s-t)^2))*f s := by
  let F (x : ℝ) := R^2-(x-t)^2
  let G (x : ℝ) := -2*(x-t)
  have dF (x : ℝ) : HasDerivAt F (G x) x := by
    apply ((((hasDerivAt_id x).sub_const t).pow 2).const_sub (R^2)).congr_deriv
    dsimp [G]
    ring
  have dG (x : ℝ) : HasDerivAt G (-2) x := by
    simpa [G] using (((hasDerivAt_id x).sub_const t).const_mul (-2))
  let W (x : ℝ) := F x^2*f x
  have dW (x : ℝ) : HasDerivAt W (2*F x*G x*f x+F x^2*deriv f x) x := by
    apply (((dF x).pow 2).mul (df x).hasDerivAt).congr_deriv
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, Pi.pow_apply]
  have first := (dW s).deriv.symm.trans hm.deriv_eq_zero
  have first' : F s*deriv f s = -2*G s*f s := by
    apply mul_left_cancel₀ hF.ne'
    nlinarith only [first]
  have formula : deriv W = fun x => 2*F x*G x*f x+F x^2*deriv f x := funext fun x => (dW x).deriv
  have ddf := (differentiableAt_of_deriv_ne_zero pos.ne').hasDerivAt
  have second := ((((dF s).const_mul 2).mul (dG s)).mul (df s).hasDerivAt).add
    (((dF s).pow 2).mul ddf)
  have nonpos := second_deriv_nonpos (dW s).continuousAt hm
  change deriv (deriv W) s ≤ 0 at nonpos
  rw [formula] at nonpos
  change deriv ((fun y => 2*F y)*G*f+F^2*deriv f) s ≤ 0 at nonpos
  rw [second.deriv] at nonpos
  simp only [Pi.mul_apply, Pi.pow_apply] at nonpos
  change F s^2*deriv (deriv f) s ≤ (24*(s-t)^2+4*F s)*f s
  have rel := congrArg (fun a : ℝ => 4*G s*a) first'
  dsimp only [G] at nonpos rel
  norm_num at nonpos
  nlinarith only [nonpos,rel]

/-- A positive spatial maximum of a function on an entire cylinder cannot
have temporal second derivative at least its square. Compactness is required
only in space, and the function may grow arbitrarily on the time tails. -/
theorem nonpos_of_square {M : Type*} [TopologicalSpace M] [CompactSpace M] (f : ℝ → M → ℝ)
    (continuous : Continuous (Function.uncurry f)) (dt : ∀ x, Differentiable ℝ (fun t => f t x))
    (inequality : ∀ t x, 0 < f t x → IsLocalMax (f t) x →
      (f t x)^2 ≤ deriv (deriv (fun s => f s x)) t) (t : ℝ) (x : M) : f t x ≤ 0 := by
  by_contra! hx
  let R := Real.sqrt (29/f t x)
  have hR : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have size : R^2*f t x = 29 := by
    rw [show R^2 = 29/f t x from Real.sq_sqrt (by positivity),div_mul_cancel₀ _ hx.ne']
  let F (s : ℝ) := R^2-(s-t)^2
  let w (s : ℝ) (y : M) := F s^2*f s y
  have cw : Continuous (Function.uncurry w) :=
    ((continuous_const.sub ((continuous_fst.sub continuous_const).pow 2)).pow 2).mul continuous
  let K := Icc (t-R) (t+R) ×ˢ (univ : Set M)
  have mem : (t,x) ∈ K := ⟨⟨by linarith, by linarith⟩,mem_univ _⟩
  obtain ⟨⟨s,y⟩,hmem,hm⟩ := (isCompact_Icc.prod isCompact_univ).exists_isMaxOn ⟨_,mem⟩ cw.continuousOn
  change ∀ ⦃p : ℝ × M⦄, p ∈ K → w p.1 p.2 ≤ w s y at hm
  have cmp := hm mem
  change F t^2*f t x ≤ F s^2*f s y at cmp
  rw [show F t = R^2 by simp [F]] at cmp
  have wp : 0 < F s^2*f s y := (mul_pos (by positivity) hx).trans_le cmp
  obtain ⟨hl,hr⟩ : s ∈ Icc (t-R) (t+R) := hmem.1
  have hs : (s-t)^2 ≤ R^2 := sq_le_sq' (by linarith) (by linarith)
  have hf : 0 < F s := lt_of_le_of_ne (sub_nonneg.mpr hs) (by intro h; rw [← h] at wp; norm_num at wp)
  have hy : 0 < f s y := pos_of_mul_pos_right wp (sq_nonneg _)
  have inside : t-R < s ∧ s < t+R := by
    change 0 < R^2-(s-t)^2 at hf
    constructor
    · apply lt_of_le_of_ne hl
      rintro rfl
      nlinarith only [hf]
    · apply lt_of_le_of_ne hr
      rintro rfl
      nlinarith only [hf]
  have spaceMax : IsLocalMax (f s) y := .of_forall fun y' =>
    le_of_mul_le_mul_left (hm (p := (s,y')) ⟨⟨hl,hr⟩,mem_univ _⟩) (sq_pos_of_pos hf)
  have timeMax : IsLocalMax (fun u => F u^2*f u y) s := by
    filter_upwards [Icc_mem_nhds inside.1 inside.2] with u hu
    exact hm (p := (u,y)) ⟨hu,mem_univ _⟩
  have low := inequality s y hy spaceMax
  have upper := weighted_max (dt y) hf ((sq_pos_of_pos hy).trans_le low) timeMax
  have cap : F s^2*f s y ≤ 24*(s-t)^2+4*F s := by
    apply le_of_mul_le_mul_right _ hy
    exact (by simpa only [mul_assoc,← sq] using
      (mul_le_mul_of_nonneg_left low (sq_nonneg (F s))).trans upper)
  have big : R^2*(R^2*f t x) ≤ 28*R^2 := by
    rw [← mul_assoc,← sq]
    apply (cmp.trans cap).trans
    dsimp only [F]
    nlinarith only [hs]
  rw [size] at big
  nlinarith only [big,sq_pos_of_pos hR]

end Submission.Obl.Weinstein__forcedCrossingSlabBudget.CylinderBarrier
