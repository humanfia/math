import Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds.Directional

/-! Expanding the lower-order commutators in smooth frame coefficients. -/

open Set Filter Topology
open scoped ContDiff

namespace Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem fieldD_linearCombination_at (X Y W : V → V) (f : V → ℝ) (x : V) (c d : ℝ)
    (hW : W x = c • X x + d • Y x) :
    fieldD W f x = c * fieldD X f x + d * fieldD Y f x := by
  simp only [fieldD, hW, map_add, map_smul, smul_eq_mul]

/-- The commutator with the sum-of-squares operator contains no third derivatives. -/
theorem fieldD_comm_frameL {Ω : Set V} (hΩ : IsOpen Ω)
    {X Y Z : V → V} {f : V → ℝ}
    (hX : ContDiffOn ℝ ∞ X Ω) (hY : ContDiffOn ℝ ∞ Y Ω)
    (hZ : ContDiffOn ℝ ∞ Z Ω) (hf : ContDiffOn ℝ ∞ f Ω) {x : V} (hx : x ∈ Ω) :
    fieldD X (frameL X Y Z f) x - frameL X Y Z (fieldD X f) x =
      fieldD (VectorField.lieBracket ℝ X Y) (fieldD Y f) x +
      fieldD Y (fieldD (VectorField.lieBracket ℝ X Y) f) x +
      fieldD (VectorField.lieBracket ℝ X Z) f x := by
  have hxx := contDiffOn_fieldD hΩ hX (contDiffOn_fieldD hΩ hX hf)
  have hyy := contDiffOn_fieldD hΩ hY (contDiffOn_fieldD hΩ hY hf)
  have hz := contDiffOn_fieldD hΩ hZ hf
  have hxx' := (hxx.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)
  have hyy' := (hyy.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)
  have hz' := (hz.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)
  have hsquare := fieldD_comm_square hΩ hX hY hf hx
  have hbracket := fieldD_comm ((hX.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp))
    ((hZ.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp))
    (hf.contDiffAt (hΩ.mem_nhds hx))
  unfold frameL
  rw [fieldD_add X (hxx'.fun_add hyy') hz', fieldD_add X hxx' hyy']
  linarith only [hsquare, hbracket]

/-- Frame coordinates combine the two mixed Hessian entries symmetrically. -/
theorem fieldD_comm_frameL_coefficients {Ω : Set V} (hΩ : IsOpen Ω)
    {X Y Z : V → V} {f c d : V → ℝ}
    (hX : ContDiffOn ℝ ∞ X Ω) (hY : ContDiffOn ℝ ∞ Y Ω)
    (hZ : ContDiffOn ℝ ∞ Z Ω) (hf : ContDiffOn ℝ ∞ f Ω)
    (hc : ContDiffOn ℝ ∞ c Ω) (hd : ContDiffOn ℝ ∞ d Ω)
    (hbracket : ∀ z ∈ Ω, VectorField.lieBracket ℝ X Y z = c z • X z + d z • Y z)
    {x : V} (hx : x ∈ Ω) (e₀ e₁ : ℝ)
    (hXZ : VectorField.lieBracket ℝ X Z x = e₀ • X x + e₁ • Y x) :
    fieldD X (frameL X Y Z f) x - frameL X Y Z (fieldD X f) x =
      c x * (fieldD X (fieldD Y f) x + fieldD Y (fieldD X f) x) +
      2 * d x * fieldD Y (fieldD Y f) x +
      (fieldD Y c x + e₀) * fieldD X f x + (fieldD Y d x + e₁) * fieldD Y f x := by
  have hp := contDiffOn_fieldD hΩ hX hf
  have hq := contDiffOn_fieldD hΩ hY hf
  have hp' := (hp.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)
  have hq' := (hq.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)
  have hc' := (hc.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)
  have hd' := (hd.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)
  have he : fieldD (VectorField.lieBracket ℝ X Y) f =ᶠ[𝓝 x]
      fun y => c y * fieldD X f y + d y * fieldD Y f y := by
    filter_upwards [hΩ.mem_nhds hx] with y hy
    exact fieldD_linearCombination_at X Y _ f y _ _ (hbracket y hy)
  rw [fieldD_comm_frameL hΩ hX hY hZ hf hx,
    fieldD_linearCombination_at X Y _ (fieldD Y f) x _ _ (hbracket x hx),
    fieldD_linearCombination_at X Y _ f x _ _ hXZ, fieldD_congr he,
    fieldD_add Y (hc'.fun_mul hp') (hd'.fun_mul hq'),
    fieldD_mul Y hc' hp', fieldD_mul Y hd' hq']
  ring

end Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds
