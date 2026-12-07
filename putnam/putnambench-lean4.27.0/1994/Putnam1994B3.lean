import Mathlib

open Filter Topology

set_option linter.unusedVariables false

noncomputable section

abbrev putnam_1994_b3_solution : Set ℝ := Set.Iio 1
-- Set.Iio 1

private abbrev putnam_1994_b3_bad (x : ℝ) : ℝ :=
  Real.exp x * ((Real.pi / 2 + Real.arctan x) / Real.pi)

private lemma putnam_1994_b3_arctan_factor_pos (x : ℝ) :
    0 < (Real.pi / 2 + Real.arctan x) / Real.pi := by
  have hatan : -(Real.pi / 2) < Real.arctan x := Real.neg_pi_div_two_lt_arctan x
  have hnum : 0 < Real.pi / 2 + Real.arctan x := by linarith
  exact div_pos hnum Real.pi_pos

private lemma putnam_1994_b3_arctan_factor_lt_one (x : ℝ) :
    (Real.pi / 2 + Real.arctan x) / Real.pi < 1 := by
  have hatan : Real.arctan x < Real.pi / 2 := Real.arctan_lt_pi_div_two x
  have hnum : Real.pi / 2 + Real.arctan x < Real.pi := by linarith
  rw [div_lt_one Real.pi_pos]
  exact hnum

private lemma putnam_1994_b3_bad_differentiable :
    Differentiable ℝ putnam_1994_b3_bad := by
  intro x
  unfold putnam_1994_b3_bad
  apply DifferentiableAt.mul
  · exact Real.differentiableAt_exp
  · apply DifferentiableAt.div_const
    apply DifferentiableAt.const_add
    exact (Real.hasDerivAt_arctan x).differentiableAt

private lemma putnam_1994_b3_bad_deriv (x : ℝ) :
    deriv putnam_1994_b3_bad x =
      putnam_1994_b3_bad x +
        Real.exp x * ((1 / (1 + x ^ 2)) / Real.pi) := by
  unfold putnam_1994_b3_bad
  rw [deriv_fun_mul]
  · rw [Real.deriv_exp]
    rw [show deriv (fun y : ℝ => (Real.pi / 2 + Real.arctan y) / Real.pi) x =
        (1 / (1 + x ^ 2)) / Real.pi by
      rw [deriv_div_const]
      rw [deriv_const_add]
      rw [congrFun Real.deriv_arctan x]]
  · exact Real.differentiableAt_exp
  · apply DifferentiableAt.div_const
    apply DifferentiableAt.const_add
    exact (Real.hasDerivAt_arctan x).differentiableAt

private lemma putnam_1994_b3_bad_pos_deriv (x : ℝ) :
    0 < putnam_1994_b3_bad x ∧ putnam_1994_b3_bad x < deriv putnam_1994_b3_bad x := by
  constructor
  · exact mul_pos (Real.exp_pos x) (putnam_1994_b3_arctan_factor_pos x)
  · rw [putnam_1994_b3_bad_deriv]
    have hden : 0 < 1 + x ^ 2 := by positivity
    have hfrac : 0 < 1 / (1 + x ^ 2) := one_div_pos.mpr hden
    have hpos : 0 < Real.exp x * ((1 / (1 + x ^ 2)) / Real.pi) :=
      mul_pos (Real.exp_pos x) (div_pos hfrac Real.pi_pos)
    linarith

private lemma putnam_1994_b3_weighted_deriv (f : ℝ → ℝ) (hf : Differentiable ℝ f)
    (x : ℝ) :
    deriv (fun y : ℝ => Real.exp (-y) * f y) x = Real.exp (-x) * (deriv f x - f x) := by
  have hneg : HasDerivAt (fun y : ℝ => -y) (-1) x := by
    simpa using (hasDerivAt_id x).neg
  have hexp : HasDerivAt (fun y : ℝ => Real.exp (-y)) (-Real.exp (-x)) x := by
    simpa using (Real.hasDerivAt_exp (-x)).comp x hneg
  have hfder : HasDerivAt f (deriv f x) x := (hf x).hasDerivAt
  calc
    deriv (fun y : ℝ => Real.exp (-y) * f y) x
        = (-Real.exp (-x)) * f x + Real.exp (-x) * deriv f x := by
          simpa only [Pi.mul_apply] using (hexp.mul hfder).deriv
    _ = Real.exp (-x) * (deriv f x - f x) := by ring

private lemma putnam_1994_b3_eventual_lower_bound (f : ℝ → ℝ)
    (hf : (∀ x, 0 < f x ∧ f x < deriv f x) ∧ Differentiable ℝ f)
    {x : ℝ} (hx : 0 < x) :
    f 0 * Real.exp x < f x := by
  have hg : StrictMono (fun x : ℝ => Real.exp (-x) * f x) := by
    refine strictMono_of_deriv_pos ?_
    intro x
    rw [putnam_1994_b3_weighted_deriv f hf.2 x]
    exact mul_pos (Real.exp_pos _) (sub_pos.mpr (hf.1 x).2)
  have hmono : Real.exp (-0) * f 0 < Real.exp (-x) * f x := hg hx
  have hmul := mul_lt_mul_of_pos_left hmono (Real.exp_pos x)
  calc
    f 0 * Real.exp x = Real.exp x * (Real.exp (-0) * f 0) := by
      simp [mul_comm]
    _ < Real.exp x * (Real.exp (-x) * f x) := hmul
    _ = f x := by
      calc
        Real.exp x * (Real.exp (-x) * f x) = (Real.exp x * Real.exp (-x)) * f x := by
          ring
        _ = Real.exp (x + -x) * f x := by rw [Real.exp_add]
        _ = f x := by simp

/--
Find the set of all real numbers $k$ with the following property: For any positive, differentiable function $f$ that satisfies $f'(x)>f(x)$ for all $x$, there is some number $N$ such that $f(x)>e^{kx}$ for all $x>N$.
-/
theorem putnam_1994_b3 :
    {k | ∀ f (hf : (∀ x, 0 < f x ∧ f x < deriv f x) ∧ Differentiable ℝ f),
      ∃ N, ∀ x > N, Real.exp (k * x) < f x} = putnam_1994_b3_solution := by
  ext k
  constructor
  · intro hk
    show k < 1
    by_contra hnot
    have hkge : 1 ≤ k := le_of_not_gt hnot
    have hbad : (∀ x, 0 < putnam_1994_b3_bad x ∧
        putnam_1994_b3_bad x < deriv putnam_1994_b3_bad x) ∧
        Differentiable ℝ putnam_1994_b3_bad :=
      ⟨putnam_1994_b3_bad_pos_deriv, putnam_1994_b3_bad_differentiable⟩
    rcases hk putnam_1994_b3_bad hbad with ⟨N, hN⟩
    let x : ℝ := max N 0 + 1
    have hxN : N < x := by
      dsimp [x]
      nlinarith [le_max_left N 0]
    have hx0 : 0 < x := by
      dsimp [x]
      nlinarith [le_max_right N 0]
    have hprop : Real.exp (k * x) < putnam_1994_b3_bad x := hN x hxN
    have hfactor : (Real.pi / 2 + Real.arctan x) / Real.pi < 1 :=
      putnam_1994_b3_arctan_factor_lt_one x
    have hbad_lt : putnam_1994_b3_bad x < Real.exp x := by
      unfold putnam_1994_b3_bad
      calc
        Real.exp x * ((Real.pi / 2 + Real.arctan x) / Real.pi) < Real.exp x * 1 :=
          mul_lt_mul_of_pos_left hfactor (Real.exp_pos x)
        _ = Real.exp x := by ring
    have hxle : x ≤ k * x := by
      calc
        x = 1 * x := by ring
        _ ≤ k * x := mul_le_mul_of_nonneg_right hkge hx0.le
    have hexple : Real.exp x ≤ Real.exp (k * x) := Real.exp_le_exp.mpr hxle
    linarith
  · intro hklt f hf
    have hklt' : k < 1 := by simpa [putnam_1994_b3_solution] using hklt
    have hf0 : 0 < f 0 := (hf.1 0).1
    have htend : Tendsto (fun x : ℝ => f 0 * Real.exp ((1 - k) * x)) atTop atTop := by
      exact (Real.tendsto_exp_atTop.comp
        (tendsto_id.const_mul_atTop (sub_pos.mpr hklt'))).const_mul_atTop hf0
    rcases (htend.eventually_gt_atTop 1).exists_forall_of_atTop with ⟨N₁, hN₁⟩
    refine ⟨max 0 N₁, ?_⟩
    intro x hx
    have hx0 : 0 < x := lt_of_le_of_lt (le_max_left 0 N₁) hx
    have hxN₁ : N₁ ≤ x := le_trans (le_max_right 0 N₁) (le_of_lt hx)
    have hgrowth : 1 < f 0 * Real.exp ((1 - k) * x) := hN₁ x hxN₁
    have hexp_lt : Real.exp (k * x) < f 0 * Real.exp x := by
      have hmul := mul_lt_mul_of_pos_left hgrowth (Real.exp_pos (k * x))
      calc
        Real.exp (k * x) = Real.exp (k * x) * 1 := by ring
        _ < Real.exp (k * x) * (f 0 * Real.exp ((1 - k) * x)) := hmul
        _ = f 0 * Real.exp x := by
          calc
            Real.exp (k * x) * (f 0 * Real.exp ((1 - k) * x)) =
                f 0 * (Real.exp (k * x) * Real.exp ((1 - k) * x)) := by ring
            _ = f 0 * Real.exp (k * x + (1 - k) * x) := by rw [Real.exp_add]
            _ = f 0 * Real.exp x := by
              congr 1
              ring_nf
    exact lt_trans hexp_lt (putnam_1994_b3_eventual_lower_bound f hf hx0)
