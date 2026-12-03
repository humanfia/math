import Mathlib

open Nat Set

noncomputable abbrev putnam_2005_b3_solution : Set (ℝ → ℝ) :=
  {f : ℝ → ℝ | ∃ c : ℝ, 0 < c ∧ ∃ d : ℝ, 0 < d ∧ (d = 1 → c = 1) ∧
    (Ioi 0).EqOn f (fun x : ℝ => c * x ^ d)}
-- {f : ℝ → ℝ | ∃ᵉ (c > 0) (d > (0 : ℝ)), (d = 1 → c = 1) ∧ (Ioi 0).EqOn f (fun x ↦ c * x ^ d)}
/--
Find all differentiable functions $f:(0,\infty) \to (0,\infty)$ for which there is a positive real number $a$ such that $f'(\frac{a}{x})=\frac{x}{f(x)}$ for all $x>0$.
-/
theorem putnam_2005_b3
    (f : ℝ → ℝ)
    (hf : ∀ x > 0, 0 < f x)
    (hf' : DifferentiableOn ℝ f (Ioi 0)) :
    (∃ a > 0, ∀ x > 0, deriv f (a / x) = x / f x) ↔ f ∈ putnam_2005_b3_solution :=
by
  constructor
  · intro hmain
    rcases hmain with ⟨a, ha, hfeq⟩
    have hderiv_eval : ∀ x > 0, deriv f x = (a / x) / f (a / x) := by
      intro x hxpos
      have haxpos : 0 < a / x := div_pos ha hxpos
      have harg : a / (a / x) = x := by
        field_simp [ha.ne', hxpos.ne']
      simpa [harg] using hfeq (a / x) haxpos
    have hPderiv : (Ioi (0 : ℝ)).EqOn (deriv (f * (fun x : ℝ => f (a / x)))) 0 := by
      intro x hx
      change deriv (f * (fun y : ℝ => f (a / y))) x = (0 : ℝ)
      have hxpos : 0 < x := hx
      have haxpos : 0 < a / x := div_pos ha hxpos
      have hf_at : DifferentiableAt ℝ f x :=
        hf'.differentiableAt (isOpen_Ioi.mem_nhds hxpos)
      have hf_at_ax : DifferentiableAt ℝ f (a / x) :=
        hf'.differentiableAt (isOpen_Ioi.mem_nhds haxpos)
      have hdiv_at : DifferentiableAt ℝ (fun y : ℝ => a / y) x := by
        simpa using (differentiableAt_const (c := a)).div differentiableAt_id
          (ne_of_gt hxpos)
      have hcomp_at : DifferentiableAt ℝ (fun y : ℝ => f (a / y)) x := by
        simpa [Function.comp_def] using hf_at_ax.comp x hdiv_at
      have hderiv_comp :
          deriv (fun y : ℝ => f (a / y)) x = (x / f x) * (-(a / x ^ 2)) := by
        calc
          deriv (fun y : ℝ => f (a / y)) x
              = deriv f (a / x) * deriv (fun y : ℝ => a / y) x := by
                rw [show (fun y : ℝ => f (a / y)) =
                  f ∘ (fun y : ℝ => a / y) by rfl]
                exact deriv_comp x hf_at_ax hdiv_at
          _ = (x / f x) * (-(a / x ^ 2)) := by
                rw [hfeq x hxpos]
                simp [div_eq_mul_inv, deriv_const_mul_field, deriv_inv]
      rw [deriv_mul hf_at hcomp_at]
      rw [hderiv_eval x hxpos, hderiv_comp]
      have hfx_ne : f x ≠ 0 := (hf x hxpos).ne'
      have hfax_ne : f (a / x) ≠ 0 := (hf (a / x) haxpos).ne'
      field_simp [hfx_ne, hfax_ne, hxpos.ne']
      ring
    have hcomp_diff : DifferentiableOn ℝ (fun x : ℝ => f (a / x)) (Ioi 0) := by
      simpa [Function.comp_def] using hf'.comp
        ((differentiableOn_const (c := a)).div differentiableOn_id
          (by intro x hx; exact ne_of_gt hx))
        (by intro x hx; exact div_pos ha hx)
    have hPdiff : DifferentiableOn ℝ (f * (fun x : ℝ => f (a / x))) (Ioi 0) :=
      hf'.mul hcomp_diff
    let K : ℝ := f 1 * f a
    have hprod : ∀ x > 0, f x * f (a / x) = K := by
      intro x hx
      have hconst := isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
        hPdiff hPderiv (x := x) (y := 1) hx (by norm_num : (1 : ℝ) ∈ Ioi 0)
      simpa [K] using hconst
    have hKpos : 0 < K := by
      dsimp [K]
      exact mul_pos (hf 1 (by norm_num)) (hf a ha)
    let c : ℝ := f 1
    let d : ℝ := a / K
    have hcpos : 0 < c := by
      dsimp [c]
      exact hf 1 (by norm_num)
    have hdpos : 0 < d := by
      dsimp [d]
      exact div_pos ha hKpos
    have hlogf_diff : DifferentiableOn ℝ (fun x : ℝ => Real.log (f x)) (Ioi 0) := by
      intro x hx
      exact (hf' x hx).log ((hf x hx).ne')
    have hmodel_diff :
        DifferentiableOn ℝ (fun x : ℝ => Real.log c + d * Real.log x) (Ioi 0) := by
      intro x hx
      exact (differentiableWithinAt_const (c := Real.log c)).add
        ((differentiableWithinAt_const (c := d)).mul
          ((differentiableWithinAt_id :
            DifferentiableWithinAt ℝ (fun x : ℝ => x) (Ioi 0) x).log (ne_of_gt hx)))
    have hlog_deriv : (Ioi (0 : ℝ)).EqOn
        (deriv (fun x : ℝ => Real.log (f x)))
        (deriv (fun x : ℝ => Real.log c + d * Real.log x)) := by
      intro x hx
      have hxpos : 0 < x := hx
      have haxpos : 0 < a / x := div_pos ha hxpos
      have hf_at : DifferentiableAt ℝ f x :=
        hf'.differentiableAt (isOpen_Ioi.mem_nhds hxpos)
      have hfx_ne : f x ≠ 0 := (hf x hxpos).ne'
      have hfax_ne : f (a / x) ≠ 0 := (hf (a / x) haxpos).ne'
      have hK_ne : K ≠ 0 := hKpos.ne'
      have hlogf : deriv (fun y : ℝ => Real.log (f y)) x = deriv f x / f x :=
        deriv.log hf_at hfx_ne
      have hdf : deriv f x / f x = d / x := by
        have hprod_x := hprod x hxpos
        rw [hderiv_eval x hxpos]
        dsimp [d]
        field_simp [hfx_ne, hfax_ne, hxpos.ne', hK_ne]
        nlinarith [hprod_x]
      have hmodel : deriv (fun y : ℝ => Real.log c + d * Real.log y) x = d / x := by
        simp [hxpos.ne']
        ring
      rw [hlogf, hdf, hmodel]
    have hpoint : Real.log (f 1) = Real.log c + d * Real.log 1 := by
      simp [c]
    have hlogEq : (Ioi (0 : ℝ)).EqOn
        (fun x : ℝ => Real.log (f x)) (fun x : ℝ => Real.log c + d * Real.log x) := by
      exact isOpen_Ioi.eqOn_of_deriv_eq isPreconnected_Ioi hlogf_diff hmodel_diff
        hlog_deriv (x := 1) (by norm_num : (1 : ℝ) ∈ Ioi 0) hpoint
    have hEq : (Ioi (0 : ℝ)).EqOn f (fun x : ℝ => c * x ^ d) := by
      intro x hx
      have hxpos : 0 < x := hx
      have htarget_pos : 0 < c * x ^ d :=
        mul_pos hcpos (Real.rpow_pos_of_pos hxpos d)
      apply Real.log_injOn_pos (hf x hxpos) htarget_pos
      calc
        Real.log (f x) = Real.log c + d * Real.log x := hlogEq hx
        _ = Real.log (c * x ^ d) := by
          rw [Real.log_mul hcpos.ne' (Real.rpow_pos_of_pos hxpos d).ne']
          rw [Real.log_rpow hxpos d]
    have hside : d = 1 → c = 1 := by
      intro hd1
      have hK_ne : K ≠ 0 := hKpos.ne'
      have hK_eq_a : K = a := by
        have htmp : a / K = 1 := by simpa [d] using hd1
        field_simp [hK_ne] at htmp
        linarith
      have hfa_eq : f a = c * a := by
        have := hEq ha
        simpa [hd1, Real.rpow_one] using this
      have hK_eq : K = c * f a := by simp [K, c]
      rw [hfa_eq] at hK_eq
      have hcsq : c ^ 2 = 1 := by
        have hca : c ^ 2 * a = 1 * a := by
          nlinarith [hK_eq, hK_eq_a]
        exact mul_right_cancel₀ ha.ne' hca
      rcases sq_eq_one_iff.mp hcsq with hc1 | hcneg
      · exact hc1
      · nlinarith
    exact ⟨c, hcpos, d, hdpos, hside, hEq⟩
  · intro hfsol
    rcases hfsol with ⟨c, hc, d, hd, hside, hEq⟩
    by_cases hd1 : d = 1
    · have hc1 : c = 1 := hside hd1
      refine ⟨1, by norm_num, ?_⟩
      intro x hx
      have hy : 0 < (1 : ℝ) / x := by positivity
      have hderiv_eq := (hEq.deriv isOpen_Ioi) hy
      calc
        deriv f (1 / x) = deriv (fun y : ℝ => c * y ^ d) (1 / x) := hderiv_eq
        _ = x / f x := by
          rw [hEq hx]
          simp [hc1, hd1, hx.ne']
    · let a : ℝ := (1 / (c ^ 2 * d)) ^ ((d - 1)⁻¹)
      have hbasepos : 0 < 1 / (c ^ 2 * d) := by positivity
      have ha : 0 < a := by
        dsimp [a]
        exact Real.rpow_pos_of_pos hbasepos _
      have hdsub_ne : d - 1 ≠ 0 := sub_ne_zero.mpr hd1
      have ha_pow : a ^ (d - 1) = 1 / (c ^ 2 * d) := by
        dsimp [a]
        simpa using Real.rpow_inv_rpow hbasepos.le hdsub_ne
      have hcoeff : c ^ 2 * d * a ^ (d - 1) = 1 := by
        rw [ha_pow]
        field_simp [hc.ne', hd.ne']
      refine ⟨a, ha, ?_⟩
      intro x hx
      have hy : 0 < a / x := div_pos ha hx
      have hderiv_eq := (hEq.deriv isOpen_Ioi) hy
      calc
        deriv f (a / x) = deriv (fun y : ℝ => c * y ^ d) (a / x) := hderiv_eq
        _ = c * (d * (a / x) ^ (d - 1)) := by
          rw [deriv_const_mul_field, Real.deriv_rpow_const]
        _ = x / (c * x ^ d) := by
          have hxd_pos : 0 < x ^ d := Real.rpow_pos_of_pos hx d
          rw [Real.div_rpow ha.le hx.le]
          have hxpow : x ^ (d - 1) = x ^ d / x := by
            simpa [Real.rpow_one] using (Real.rpow_sub hx d 1)
          rw [hxpow]
          field_simp [hc.ne', hx.ne', hxd_pos.ne']
          nlinarith [hcoeff]
        _ = x / f x := by
          rw [hEq hx]
