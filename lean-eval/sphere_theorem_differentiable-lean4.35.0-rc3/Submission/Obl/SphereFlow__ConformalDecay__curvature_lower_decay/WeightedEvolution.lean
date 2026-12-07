import Submission.Obl.SphereFlow__ConformalDecay__curvature_lower_decay.GradientWeight

open Set Filter Topology
open scoped ContDiff

namespace Submission.Obl.SphereFlow__ConformalDecay__curvature_lower_decay

open Submission.Obl.SphereFlow__SurfaceParabolic__bounded_continuation

/-- A common coefficient for the lower-order errors. -/
def gradientErrorConst (A : ℝ) : ℝ := 6 * A + 6 * A ^ 2 + 8 * A ^ 3 + 1

lemma gradientErrorConst_nonneg {A : ℝ} (hA : 0 ≤ A) : 0 ≤ gradientErrorConst A := by
  unfold gradientErrorConst
  positivity

lemma le_gradientErrorConst {A : ℝ} (hA : 0 ≤ A) : A ≤ gradientErrorConst A := by
  unfold gradientErrorConst
  nlinarith [sq_nonneg A, pow_nonneg hA 3]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {b : Module.Basis (Fin 2) ℝ E} {P : Fin 2 → Fin 2 → E → ℝ}
    {Γ : Fin 2 → Fin 2 → Fin 2 → E → ℝ} {Ω : Set E}
    {κ : E → ℝ} {k a T : ℝ} {w : ℝ → E → ℝ}

/-- The unweighted gradient equation with the dependence on `exp (-w)` retained. -/
theorem chart_reciprocal_gradient_inequality (hc : CoeffHyp b P Γ Ω)
    (hκ : ContDiffOn ℝ ∞ κ Ω) (hw : ChartSol b P Γ κ k Ω a T w)
    {A : ℝ} (hA : 0 ≤ A) {t : ℝ} (ht : t ∈ Ioo a T) {z : E} (hz : z ∈ Ω)
    (hm : Glo_m b P Γ κ z ≤ A) :
    ∃ d : ℝ,
      HasDerivAt (fun s => Real.exp (-2 * w s z) * gradSq b P (w s) z) d t ∧
      d ≤ Real.exp (-w t z) ^ 2 *
          lapOp b P Γ (fun y => Real.exp (-2 * w t y) * gradSq b P (w t) y) z -
        2 * k * (Real.exp (-2 * w t z) * gradSq b P (w t) z) +
        gradientErrorConst A * (Real.exp (-w t z) ^ 4 + Real.exp (-w t z) ^ 2 *
          (Real.exp (-2 * w t z) * gradSq b P (w t) z)) := by
  have hwt := Boch.slice_smooth hw.1 ht
  obtain ⟨hPb, hdκ, hRb, hκb, hpos⟩ := Glo_m_bounds hc hz hm
  have he2 : Real.exp (-2 * w t z) = Real.exp (-w t z) ^ 2 := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  have he4 : Real.exp (-4 * w t z) = Real.exp (-w t z) ^ 4 := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hp := Glo_quad_nonneg (fun i j => P i j z) (hc.P_pos z hz)
    (fun i => dd (w t) (b i) z)
  have hS := sqTerm_nonneg (fun i j => P i j z) (fun i j => hc.P_symm i j z hz)
    (hc.P_pos z hz) (hess b Γ (w t) z)
    (fun i j => Glo_hess_symm hc.isOpen hc.Γ_symm hwt hz i j)
    (fun i => dd (w t) (b i) z)
  have hG := Glo_G_bound (fun i j => P i j z) (fun i => dd (w t) (b i) z)
    (fun i => dd κ (b i) z) hA hPb hdκ (hpos (fun i => dd (w t) (b i) z))
  have hR := Glo_R_bound (fun i j => bochnerR b P Γ z i j)
    (fun i => dd (w t) (b i) z) hA hRb (hpos (fun i => dd (w t) (b i) z))
  have herr := reciprocal_gradient_error hA (Real.exp_pos (-w t z)).le hS hp hκb hG hR
    (show Real.exp (-2 * w t z) * gradSq b P (w t) z =
      Real.exp (-w t z) ^ 2 * gradSq b P (w t) z by rw [he2])
  refine ⟨_, qfun_evolution hc hκ hw ht hz, ?_⟩
  rw [he2, he4]
  rw [he2] at herr
  change _ ≤ _
  dsimp only [gradientErrorConst, gradSq] at herr ⊢
  nlinarith only [herr]

/-- Weighting the gradient by `exp (c exp (-w))` yields a negative derivative
at a sufficiently large spatial maximum, using only a lower bound on `w`. -/
theorem chart_weighted_gradient_step (hc : CoeffHyp b P Γ Ω)
    (hκ : ContDiffOn ℝ ∞ κ Ω) (hw : ChartSol b P Γ κ k Ω a T w)
    {A H c Q : ℝ} (hA : 0 ≤ A)
    (habs : ∀ h q κ' : ℝ, 0 < h → h ≤ H → Q < q → κ' ≤ gradientErrorConst A →
      -2 * k * q + gradientErrorConst A * (h ^ 4 + h ^ 2 * q) +
        c * q * (-k * h + κ' * h ^ 3 - h * q) + c ^ 2 * h ^ 2 * q ^ 2 < 0)
    {t : ℝ} (ht : t ∈ Ioo a T) {z : E} (hz : z ∈ Ω)
    (hm : Glo_m b P Γ κ z ≤ A) (hbound : Real.exp (-w t z) ≤ H)
    (hlarge : Q < Real.exp (-2 * w t z) * gradSq b P (w t) z)
    (hmax : IsLocalMax (fun y => Real.exp (c * Real.exp (-w t y)) *
      (Real.exp (-2 * w t y) * gradSq b P (w t) y)) z) :
    ∃ d : ℝ, HasDerivAt (fun s => Real.exp (c * Real.exp (-w s z)) *
      (Real.exp (-2 * w s z) * gradSq b P (w s) z)) d t ∧ d < 0 := by
  let h : E → ℝ := fun y => Real.exp (-w t y)
  let q : E → ℝ := fun y => Real.exp (-2 * w t y) * gradSq b P (w t) y
  have hwt := Boch.slice_smooth hw.1 ht
  have hs : ContDiffOn ℝ ∞ h Ω := by dsimp [h]; fun_prop
  have qs : ContDiffOn ℝ ∞ q Ω :=
    (Real.contDiff_exp.comp_contDiffOn (contDiffOn_const.mul hwt)).mul
      (Boch.gradSq_smooth hc hwt)
  have hgrad : gradSq b P h z = q z := gradSq_exp_neg hc hwt hz
  have hlap := weighted_laplacian_at_max hc hs qs hz c hmax
  rw [hgrad] at hlap
  have he2 : Real.exp (-2 * w t z) = h z ^ 2 := by
    dsimp [h]
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  obtain ⟨dq, hdq, hdqb⟩ := chart_reciprocal_gradient_inequality hc hκ hw hA ht hz hm
  change dq ≤ h z ^ 2 * lapOp b P Γ q z - 2 * k * q z +
    gradientErrorConst A * (h z ^ 4 + h z ^ 2 * q z) at hdqb
  have hdh := hasDerivAt_reciprocal hc hw ht hz
  change HasDerivAt (fun s => Real.exp (-w s z))
    (h z ^ 2 * lapOp b P Γ h z - k * h z + κ z * h z ^ 3 - h z * q z) t at hdh
  have hd := (hdh.const_mul c).exp.mul hdq
  refine ⟨_, hd, ?_⟩
  have hkC : κ z ≤ gradientErrorConst A :=
    ((le_abs_self _).trans (Glo_m_bounds hc hz hm).2.2.2.1).trans (le_gradientErrorConst hA)
  have hneg := habs (h z) (q z) (κ z) (Real.exp_pos _) hbound hlarge hkC
  have hmul := mul_le_mul_of_nonneg_left hlap (sq_nonneg (h z))
  have hsum : dq + c * q z *
      (h z ^ 2 * lapOp b P Γ h z - k * h z + κ z * h z ^ 3 - h z * q z) < 0 := by
    nlinarith only [hdqb, hmul, hneg]
  have he := mul_neg_of_pos_of_neg (Real.exp_pos (c * h z)) hsum
  dsimp only [h, q] at he
  convert he using 1 <;> ring

end Submission.Obl.SphereFlow__ConformalDecay__curvature_lower_decay
