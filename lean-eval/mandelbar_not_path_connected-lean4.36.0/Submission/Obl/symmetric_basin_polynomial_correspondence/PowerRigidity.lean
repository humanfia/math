import Submission.Port.RealIrreducible
import Submission.Obl.symmetric_basin_polynomial_correspondence.HalfPlaneRigidity
import Submission.Obl.basin_graph_saturation_local_equations.HalfPlane

namespace Submission.Obl.symmetric_basin_polynomial_correspondence

open Set Metric Complex
open Submission.Obl.basin_graph_saturation_local_equations

private lemma mul_mem_horodisc_iff (r : ℝ) (Z : ℂ) :
    (1024 : ℂ) * Z ∈ ball (r : ℂ) r ↔
      Z ∈ ball ((r / 1024 : ℝ) : ℂ) (r / 1024) := by
  rw [mem_ball_iff_norm, mem_ball_iff_norm]
  have he : (1024 : ℂ) * Z - r = (1024 : ℂ) * (Z - ((r / 1024 : ℝ) : ℂ)) := by
    push_cast
    ring
  rw [he, norm_mul, show ‖(1024 : ℂ)‖ = (1024 : ℝ) by norm_num]
  constructor <;> intro h <;> linarith

/-- Positivity of a holomorphic logarithm, together with the return-power identity,
forces an exact power law at the access. -/
theorem exp_eq_power_of_positive_log {W : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hW : DifferentiableOn ℂ W (ball (r : ℂ) r))
    (hpos : ∀ Z ∈ ball (r : ℂ) r, 0 < (W Z).re)
    (hhom : ∀ Z ∈ ball (r : ℂ) r, (1024 : ℂ) * Z ∈ ball (r : ℂ) r →
      exp (W ((1024 : ℂ) * Z)) = exp (W Z) ^ 1024) :
    ∃ l : ℝ, 0 < l ∧ ∃ κ : ℂ, κ.re = 0 ∧ ∀ Z ∈ ball (r : ℂ) r,
      exp (W Z) = exp ((l : ℂ) * Z + κ) := by
  let S : Set ℂ := ball ((r / 1024 : ℝ) : ℂ) (r / 1024)
  have hS : ∀ Z ∈ S, Z ∈ ball (r : ℂ) r ∧ (1024 : ℂ) * Z ∈ ball (r : ℂ) r := by
    intro Z hZ
    have hDZ := (mul_mem_horodisc_iff r Z).mpr hZ
    refine ⟨?_, hDZ⟩
    have := horodisc_div_mem (D := 1024) (by norm_num) hr hDZ
    simpa only [show (1024 : ℂ) * Z / ((1024 : ℝ) : ℂ) = Z by norm_num] using this
  let H : ℂ → ℂ := fun Z => W (1024 * Z) - 1024 * W Z
  have hHd : DifferentiableOn ℂ H S := by
    intro Z hZ
    obtain ⟨hZb, hDZ⟩ := hS Z hZ
    exact (((hW.differentiableAt (isOpen_ball.mem_nhds hDZ)).comp Z
      (differentiableAt_id.const_mul 1024)).sub
      ((hW.differentiableAt (isOpen_ball.mem_nhds hZb)).const_mul 1024)).differentiableWithinAt
  have hHex : ∀ Z ∈ S, exp (H Z) = 1 := by
    intro Z hZ
    obtain ⟨hZb, hDZ⟩ := hS Z hZ
    dsimp [H]
    rw [exp_sub, hhom Z hZb hDZ]
    have he : exp (1024 * W Z) = exp (W Z) ^ 1024 := by
      rw [← exp_nat_mul]
      norm_num
    rw [he]
    exact div_self (pow_ne_zero _ (exp_ne_zero _))
  have hHderiv : Set.EqOn (deriv H) 0 S := by
    intro Z hZ
    have h1 := (hHd.differentiableAt (isOpen_ball.mem_nhds hZ)).hasDerivAt.cexp
    have h2 : HasDerivAt (fun Y => exp (H Y)) 0 Z :=
      (hasDerivAt_const Z (1 : ℂ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_ball.mem_nhds hZ) hHex)
    have he := h1.unique h2
    simpa only [hHex Z hZ, one_mul, Pi.zero_apply] using he
  let C : ℂ := H ((r / 1024 : ℝ) : ℂ)
  have hC : ∀ Z ∈ S, H Z = C := by
    intro Z hZ
    exact isOpen_ball.is_const_of_deriv_eq_zero (convex_ball _ _).isPreconnected hHd hHderiv hZ
      (mem_ball_self (by positivity : 0 < r / 1024))
  have hCre : C.re = 0 := by
    have he := congrArg norm (hHex _ (mem_ball_self (by positivity : 0 < r / 1024)))
    change ‖exp C‖ = ‖(1 : ℂ)‖ at he
    rw [norm_exp, norm_one] at he
    exact (Real.exp_eq_one_iff _).mp he
  let V : ℂ → ℂ := fun Z => W Z + C / 1023
  have hVd : DifferentiableOn ℂ V (ball (r : ℂ) r) := hW.add_const _
  have hVre : ∀ Z : ℂ, (V Z).re = (W Z).re := by
    intro Z
    simp [V, Complex.div_ofNat_re, hCre]
  have hVpos : ∀ Z ∈ ball (r : ℂ) r, 0 < (V Z).re := fun Z hZ => by
    rw [hVre]
    exact hpos Z hZ
  have hVhom : ∀ Z ∈ ball (r : ℂ) r, ((1024 : ℝ) : ℂ) * Z ∈ ball (r : ℂ) r →
      V (((1024 : ℝ) : ℂ) * Z) = ((1024 : ℝ) : ℂ) * V Z := by
    intro Z hZ hDZ
    have he := hC Z ((mul_mem_horodisc_iff r Z).mp hDZ)
    dsimp [H] at he
    dsimp [V]
    norm_num at *
    linear_combination he
  obtain ⟨l, hl, heq⟩ := eq_pos_real_mul_of_local_halfPlane_homogeneous (D := 1024)
    (by norm_num) isOpen_ball (fun Z hZ => horodisc_re_pos hZ)
    (fun Z hZ => horodisc_div_mem (by norm_num) hr hZ)
    (fun Z hZ => horodisc_absorbs (by norm_num) hr hZ) hVd hVpos hVhom
  refine ⟨l, hl, -(C / 1023), ?_, fun Z hZ => ?_⟩
  · simp [Complex.div_ofNat_re, hCre]
  · congr 1
    have he := heq Z hZ
    dsimp [V] at he
    linear_combination he

end Submission.Obl.symmetric_basin_polynomial_correspondence
