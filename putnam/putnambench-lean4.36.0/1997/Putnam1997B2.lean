import Mathlib

open Bornology Set

/--
Let $f$ be a twice-differentiable real-valued function satisfying \[f(x)+f''(x)=-xg(x)f'(x),\] where $g(x)\geq 0$ for all real $x$.  Prove that $|f(x)|$ is bounded.
-/
theorem putnam_1997_b2
(f g : ℝ → ℝ)
(hg : ∀ x : ℝ, g x ≥ 0)
(hfderiv1 : ContDiff ℝ 1 f)
(hfderiv2 : Differentiable ℝ (deriv f))
(hfg : ∀ x : ℝ, f x + iteratedDeriv 2 f x = -x * g x * deriv f x)
: IsBounded (range (fun x => |f x|)) :=
by
  let energy : ℝ → ℝ := fun x => f x ^ 2 + deriv f x ^ 2
  have hfderiv : Differentiable ℝ f := hfderiv1.differentiable_one
  have henergy_diff : Differentiable ℝ energy := by
    dsimp [energy]
    exact (hfderiv.fun_pow 2).add (hfderiv2.fun_pow 2)
  have hiter_two : iteratedDeriv 2 f = deriv (deriv f) := by
    rw [show (2 : ℕ) = 1 + 1 by norm_num, iteratedDeriv_succ, iteratedDeriv_one]
  have henergy_deriv :
      ∀ x : ℝ, deriv energy x = -2 * x * g x * deriv f x ^ 2 := by
    intro x
    have hode : f x + deriv (deriv f) x = -x * g x * deriv f x := by
      simpa [hiter_two] using hfg x
    have hf_sq :
        HasDerivAt (fun y : ℝ => f y ^ 2) (2 * f x * deriv f x) x := by
      simpa [pow_two] using ((hfderiv x).hasDerivAt.fun_pow 2)
    have hdf_sq :
        HasDerivAt (fun y : ℝ => deriv f y ^ 2)
          (2 * deriv f x * deriv (deriv f) x) x := by
      simpa [pow_two] using ((hfderiv2 x).hasDerivAt.fun_pow 2)
    have henergy_at :
        HasDerivAt energy
          (2 * f x * deriv f x + 2 * deriv f x * deriv (deriv f) x) x := by
      simpa [energy] using hf_sq.fun_add hdf_sq
    rw [henergy_at.deriv]
    calc
      2 * f x * deriv f x + 2 * deriv f x * deriv (deriv f) x
          = 2 * deriv f x * (f x + deriv (deriv f) x) := by ring
      _ = 2 * deriv f x * (-x * g x * deriv f x) := by rw [hode]
      _ = -2 * x * g x * deriv f x ^ 2 := by ring
  have hanti_nonneg : AntitoneOn energy (Ici (0 : ℝ)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici (0 : ℝ))
      henergy_diff.continuous.continuousOn henergy_diff.differentiableOn ?_
    intro x hx
    rw [henergy_deriv x]
    have hx_mem : x ∈ Ici (0 : ℝ) := interior_subset hx
    have hx_nonneg : 0 ≤ x := by simpa using hx_mem
    have hprod : 0 ≤ x * g x * deriv f x ^ 2 :=
      mul_nonneg (mul_nonneg hx_nonneg (hg x)) (sq_nonneg (deriv f x))
    nlinarith
  have hmono_nonpos : MonotoneOn energy (Iic (0 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Iic (0 : ℝ))
      henergy_diff.continuous.continuousOn henergy_diff.differentiableOn ?_
    intro x hx
    rw [henergy_deriv x]
    have hx_mem : x ∈ Iic (0 : ℝ) := interior_subset hx
    have hx_nonpos : x ≤ 0 := by simpa using hx_mem
    have hprod : x * g x * deriv f x ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg hx_nonpos (hg x))
        (sq_nonneg (deriv f x))
    nlinarith
  have henergy_le_zero : ∀ x : ℝ, energy x ≤ energy 0 := by
    intro x
    by_cases hx : 0 ≤ x
    · exact hanti_nonneg (by simp) (by simpa using hx) hx
    · have hx_nonpos : x ≤ 0 := le_of_not_ge hx
      exact hmono_nonpos (by simpa using hx_nonpos) (by simp) hx_nonpos
  have h_abs_bound : ∀ x : ℝ, |f x| ≤ Real.sqrt (energy 0) := by
    intro x
    have hsq_le_energy : f x ^ 2 ≤ energy x := by
      dsimp [energy]
      nlinarith [sq_nonneg (deriv f x)]
    exact Real.abs_le_sqrt (hsq_le_energy.trans (henergy_le_zero x))
  have hbddBelow : BddBelow (range (fun x => |f x|)) := by
    refine ⟨0, ?_⟩
    rintro y ⟨x, rfl⟩
    exact abs_nonneg (f x)
  have hbddAbove : BddAbove (range (fun x => |f x|)) := by
    refine ⟨Real.sqrt (energy 0), ?_⟩
    rintro y ⟨x, rfl⟩
    exact h_abs_bound x
  exact (isBounded_iff_bddBelow_bddAbove).2 ⟨hbddBelow, hbddAbove⟩
