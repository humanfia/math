import Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds.WeightedDrift
import Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds.Evolution
import Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds.FrameError
import Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds.GradientErrors

/-! The weighted first-derivative evolution inequality. -/

open Set Filter Topology
open scoped ContDiff

namespace Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

noncomputable def weightedFrameQ (A : ℝ) (X Y : V → V) (f : V → ℝ) (x : V) : ℝ :=
  bernsteinWeight A (f x) * frameQ X Y f x

theorem contDiffOn_frameQ {Ω : Set V} (hΩ : IsOpen Ω) {X Y : V → V} {f : V → ℝ}
    (hX : ContDiffOn ℝ ∞ X Ω) (hY : ContDiffOn ℝ ∞ Y Ω) (hf : ContDiffOn ℝ ∞ f Ω) :
    ContDiffOn ℝ ∞ (frameQ X Y f) Ω := by
  exact ((contDiffOn_fieldD hΩ hX hf).pow 2).add ((contDiffOn_fieldD hΩ hY hf).pow 2)

/-- Negative quadratic reaction for the weighted gradient, retaining a
first-order drift. The hypotheses on lower-order errors are supplied by
compactness of the fixed smooth frame coefficients. -/
theorem conformal_gradient_drift_bound {Ω : Set V} (hΩ : IsOpen Ω)
    (T : V → V) {X Y Z : V → V} {f K : V → ℝ}
    (hX : ContDiffOn ℝ ∞ X Ω) (hY : ContDiffOn ℝ ∞ Y Ω)
    (hZ : ContDiffOn ℝ ∞ Z Ω) (hf : ContDiffOn ℝ ∞ f Ω) (hK : ContDiffOn ℝ ∞ K Ω)
    (k : ℝ) {C₀ C : ℝ} (hC₀ : 0 ≤ C₀) (hC : 0 ≤ C)
    (hbound : ∀ x ∈ Ω, |f x| ≤ C₀)
    (hflow : ∀ x ∈ Ω, fieldD T f x = k + Real.exp (-2 * f x) * (frameL X Y Z f x - K x))
    (hTX : ∀ x ∈ Ω, fieldD T (fieldD X f) x = fieldD X (fieldD T f) x)
    (hTY : ∀ x ∈ Ω, fieldD T (fieldD Y f) x = fieldD Y (fieldD T f) x)
    (herr : ∀ x ∈ Ω,
      |fieldD X (frameL X Y Z f) x - frameL X Y Z (fieldD X f) x| ≤
        C * (Real.sqrt (frameH X Y f x) + Real.sqrt (frameQ X Y f x)) ∧
      |fieldD Y (frameL X Y Z f) x - frameL X Y Z (fieldD Y f) x| ≤
        C * (Real.sqrt (frameH X Y f x) + Real.sqrt (frameQ X Y f x)) ∧
      |fieldD Z f x| ≤ C * Real.sqrt (frameQ X Y f x) ∧
      |K x| ≤ C ∧ |fieldD X K x| ≤ C ∧ |fieldD Y K x| ≤ C) :
    ∃ B d D : ℝ, 0 ≤ B ∧ 0 < d ∧ 0 ≤ D ∧ ∀ x ∈ Ω,
      fieldD T (weightedFrameQ (C₀ + 1) X Y f) x - Real.exp (-2 * f x) *
        frameL X Y Z (weightedFrameQ (C₀ + 1) X Y f) x ≤
      B - d * weightedFrameQ (C₀ + 1) X Y f x ^ 2 +
        D * |frameG X Y f (weightedFrameQ (C₀ + 1) X Y f) x| := by
  let E := Real.exp (2 * C₀)
  let e₀ := Real.exp (-2 * C₀)
  let p₀ := e₀ / (2 * C₀ + 1)
  let v₀ := (2 * C₀ + 1)⁻¹
  have hE : 0 < E := Real.exp_pos _
  have he₀ : 0 < e₀ := Real.exp_pos _
  have hp₀ : 0 < p₀ := by dsimp [p₀]; positivity
  have hv₀ : 0 < v₀ := by dsimp [v₀]; positivity
  obtain ⟨J, hJ, hJbound⟩ := gradient_lower_error_bound hE.le hE.le hC k
  obtain ⟨B, d, D, hB, hd, hD, hdamp⟩ :=
    gradient_damping_from_rough_evolution he₀ hp₀ hE.le hE hJ hv₀
  refine ⟨B, d, D, hB, hd, hD, ?_⟩
  intro x hx
  let a := Real.exp (-2 * f x)
  let p := bernsteinWeight (C₀ + 1) (f x)
  let v := (C₀ + 1 - f x)⁻¹
  let l := bernsteinLogDeriv (C₀ + 1) (f x)
  let q := frameQ X Y f x
  let H := frameH X Y f x
  let g := frameG X Y f (weightedFrameQ (C₀ + 1) X Y f) x
  let ev := fieldD T (weightedFrameQ (C₀ + 1) X Y f) x -
    a * frameL X Y Z (weightedFrameQ (C₀ + 1) X Y f) x
  have hgap : ∀ y ∈ Ω, f y < C₀ + 1 := by
    intro y hy
    have h := (abs_le.mp (hbound y hy)).2
    linarith
  have hp : 0 < p := bernsteinWeight_pos (hgap x hx)
  have ha : 0 < a := Real.exp_pos _
  have hw := bernsteinWeight_bounds hC₀ (hbound x hx)
  have ha₀ : e₀ ≤ a := Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hbound x hx)).2])
  have haE : a ≤ E := Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hbound x hx)).1])
  have hl : |l| ≤ 2 := by
    have hvpos : 0 ≤ v := hv₀.le.trans hw.2.2.1
    have hv1 : v ≤ 1 := hw.2.2.2
    dsimp [l, bernsteinLogDeriv]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hgrad := weighted_gradient_residual hΩ hX hY hf hx
    (hasDerivAt_bernsteinWeight (hgap x hx).ne)
  have hg : g = 2 * p *
      (fieldD X f x * (fieldD X (fieldD X f) x * fieldD X f x +
        ((fieldD X (fieldD Y f) x + fieldD Y (fieldD X f) x) / 2) * fieldD Y f x +
        ((v - 2) / 2) * q * fieldD X f x) +
       fieldD Y f x * (((fieldD X (fieldD Y f) x + fieldD Y (fieldD X f) x) / 2) * fieldD X f x +
        fieldD Y (fieldD Y f) x * fieldD Y f x + ((v - 2) / 2) * q * fieldD Y f x)) := by
    convert! hgrad using 1 <;> dsimp [g, p, q, v, weightedFrameQ, frameQ, bernsteinLogDeriv] <;> ring
  have hqsm := contDiffOn_frameQ hΩ hX hY hf
  have hwgt := conformal_weighted_evolution_with_drift hΩ T hX hY hf hqsm (C₀ + 1)
    hgap hx k (K x) (hflow x hx)
  have hevol := frame_gradient_evolution hΩ T hX hY hZ hf hK hx k
    (Filter.eventuallyEq_of_mem (hΩ.mem_nhds hx) (fun y hy => hflow y hy)) (hTX x hx) (hTY x hx)
  obtain ⟨hcX, hcY, hcZ, hcK, hcKX, hcKY⟩ := herr x hx
  have herrors := hJbound a p l (fieldD X f x) (fieldD Y f x) H
    (fieldD X (frameL X Y Z f) x - frameL X Y Z (fieldD X f) x)
    (fieldD Y (frameL X Y Z f) x - frameL X Y Z (fieldD Y f) x)
    (fieldD Z f x) (K x) (fieldD X K x) (fieldD Y K x)
    ha.le haE hp.le hw.2.1 hl (by dsimp [H, frameH]; positivity)
    hcX hcY hcZ hcK hcKX hcKY
  have hflux : -2 * a * l * g ≤ 4 * a * |g| := by
    calc
      -2 * a * l * g ≤ |-2 * a * l * g| := le_abs_self _
      _ = 2 * a * |l| * |g| := by simp only [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos ha]
      _ ≤ 4 * a * |g| := by nlinarith only [mul_le_mul_of_nonneg_right hl (show 0 ≤ 2 * a * |g| by positivity)]
  apply hdamp (fieldD X f x) (fieldD Y f x)
    (fieldD X (fieldD X f) x) (fieldD X (fieldD Y f) x)
    (fieldD Y (fieldD X f) x) (fieldD Y (fieldD Y f) x)
    v a p g ev ha₀ haE hw.1 hw.2.1 hw.2.2.1 hw.2.2.2 hg
  have hidentity : ev = a * p *
      (-2 * (fieldD X (fieldD X f) x ^ 2 + fieldD X (fieldD Y f) x ^ 2 +
        fieldD Y (fieldD X f) x ^ 2 + fieldD Y (fieldD Y f) x ^ 2) -
        4 * q * (fieldD X (fieldD X f) x + fieldD Y (fieldD Y f) x) + (4 - 4 * v) * q ^ 2) +
      (2 * a * p *
        (fieldD X f x * (fieldD X (frameL X Y Z f) x - frameL X Y Z (fieldD X f) x) +
         fieldD Y f x * (fieldD Y (frameL X Y Z f) x - frameL X Y Z (fieldD Y f) x)) -
       4 * a * p * q * (fieldD Z f x - K x) -
       2 * a * p * (fieldD X f x * fieldD X K x + fieldD Y f x * fieldD Y K x) +
       p * l * q * (k - a * K x)) - 2 * a * l * g := by
    apply (mul_left_cancel₀ hp.ne')
    change p * ev = p * _
    change p * ev = _ at hwgt
    change fieldD T (frameQ X Y f) x - Real.exp (-2 * f x) * frameL X Y Z (frameQ X Y f) x = _ at hevol
    rw [hevol] at hwgt
    rw [show frameG X Y f f x = q by dsimp [q, frameQ, frameG]; ring] at hwgt
    change p * ev = _ - 2 * a * p * l * g at hwgt
    convert! hwgt using 1 <;> dsimp [p, a, v, l, q, frameQ, frameL] <;> ring
  rw [hidentity]
  change _ ≤ _ + J * (1 + q + q * Real.sqrt q + Real.sqrt q * Real.sqrt H) + 4 * a * |g|
  dsimp only [q, H, frameQ, frameH] at herrors ⊢
  linarith only [herrors, hflux]

end Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds
