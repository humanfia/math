import Submission.Obl.k4_scalar_initial_true_horizon.Padding

/-! Project padded full-trace plank mass back to the scalar original law. -/

namespace Submission.Obl.k4_scalar_initial_true_horizon

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace
open Submission.Lib.K4ContinuousPlanks (InFullTracePlank)

/-- Scalar strip fit tested at the two block endpoints. -/
def scalarEndpointFit {α : Type*} (b v : α → ℝ) (c w H : ℝ) : Set α :=
  {l | |b l - c| ≤ H ∧ |b l + v l - c - w| ≤ H}

def paddedTraceFit {α : Type*} (b v : α → ℝ) (c w e₁ e₂ : Plane) (a β : ℝ) : Set (α × ℝ) :=
  {p | InFullTracePlank (paddedPoint (b p.1) p.2) (paddedPoint (v p.1) 0) c w e₁ e₂ a β}

theorem scalarEndpointFit_measurable {α : Type*} [MeasurableSpace α]
    (b v : α → ℝ) (hb : Measurable b) (hv : Measurable v) (c w H : ℝ) :
    MeasurableSet (scalarEndpointFit b v c w H) := by
  exact (measurableSet_le (hb.sub_const c).abs measurable_const).inter
    (measurableSet_le (((hb.add hv).sub_const c).sub_const w).abs measurable_const)

theorem paddedTraceFit_measurable {α : Type*} [MeasurableSpace α]
    (b v : α → ℝ) (hb : Measurable b) (hv : Measurable v)
    (c w e₁ e₂ : Plane) (a β : ℝ) : MeasurableSet (paddedTraceFit b v c w e₁ e₂ a β) := by
  apply Submission.Lib.K4FinitePlankAtlases.measurableSet_fullTracePlank
  · unfold paddedPoint
    fun_prop
  · unfold paddedPoint
    fun_prop

/-- Projection only uses the two endpoint tests, so the static dummy
coordinate can be forgotten without changing the original scalar trace. -/
theorem paddedTraceFit_projects {α : Type*} (b v : α → ℝ) (c w e₁ e₂ : Plane)
    (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1) (ho : inner ℝ e₁ e₂ = 0) {a β : ℝ}
    (p : α × ℝ) (hp : p ∈ paddedTraceFit b v c w e₁ e₂ a β) :
    p.1 ∈ scalarEndpointFit b v (c 0) (w 0) (projectedWidth e₁ e₂ a β) := by
  have h0 := hp 0 (by norm_num)
  have h1 := hp 1 (by norm_num)
  have h0' := scalar_projection_of_plank e₁ e₂
    (paddedPoint (b p.1) p.2 + (0 : ℝ) • paddedPoint (v p.1) 0 - c - (0 : ℝ) • w)
    h₁ h₂ ho h0.1 h0.2
  have h1' := scalar_projection_of_plank e₁ e₂
    (paddedPoint (b p.1) p.2 + (1 : ℝ) • paddedPoint (v p.1) 0 - c - (1 : ℝ) • w)
    h₁ h₂ ho h1.1 h1.2
  constructor
  · simpa [paddedPoint, PiLp.sub_apply] using h0'
  · simpa [paddedPoint, PiLp.sub_apply, PiLp.add_apply] using h1'

private theorem padded_axis_bound {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (b v : α → ℝ)
    (hb : Measurable b) (hv : Measurable v) (c w e₁ e₂ : Plane)
    (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1) (ho : inner ℝ e₁ e₂ = 0)
    {a β r : ℝ} (e : Plane) (hr : 0 ≤ r) (he : e 1 ≠ 0)
    (haxis : ∀ p ∈ paddedTraceFit b v c w e₁ e₂ a β,
      |inner ℝ (paddedPoint (b p.1) p.2 - c) e| ≤ r) :
    (μ.prod volume) (paddedTraceFit b v c w e₁ e₂ a β) ≤
      ENNReal.ofReal (2 * r / |e 1|) *
        μ (scalarEndpointFit b v (c 0) (w 0) (projectedWidth e₁ e₂ a β)) := by
  let P := paddedTraceFit b v c w e₁ e₂ a β
  let S := scalarEndpointFit b v (c 0) (w 0) (projectedWidth e₁ e₂ a β)
  have hP : MeasurableSet P := paddedTraceFit_measurable b v hb hv c w e₁ e₂ a β
  have hS : MeasurableSet S := scalarEndpointFit_measurable b v hb hv _ _ _
  rw [Measure.prod_apply hP]
  calc
    _ ≤ ∫⁻ l, S.indicator (fun _ => ENNReal.ofReal (2 * r / |e 1|)) l ∂μ := by
      apply lintegral_mono
      intro l
      by_cases hl : l ∈ S
      · rw [indicator_of_mem hl]
        apply le_trans (measure_mono ?_) (volume_vertical_strip (b l - c 0) (c 1) e hr he)
        intro s hs
        have h := haxis (l, s) hs
        change |(b l - c 0) * e 0 + (s - c 1) * e 1| ≤ r
        simpa [paddedPoint, PiLp.inner_apply, Fin.sum_univ_two, PiLp.sub_apply, mul_comm] using h
      · have hempty : Prod.mk l ⁻¹' P = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro s hs
          exact hl (paddedTraceFit_projects b v c w e₁ e₂ h₁ h₂ ho (l, s) hs)
        change volume (Prod.mk l ⁻¹' P) ≤ _
        rw [hempty, measure_empty, indicator_of_notMem hl]
    _ = _ := lintegral_indicator_const hS _

/-- Padding by an independent static Lebesgue coordinate preserves the
mass/width density, up to a universal factor. This is the scalar reduction
needed to apply the accepted two-dimensional plank estimate. -/
theorem padded_plank_mass_projection {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (b v : α → ℝ)
    (hb : Measurable b) (hv : Measurable v) (c w e₁ e₂ : Plane)
    (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1) (ho : inner ℝ e₁ e₂ = 0)
    {a β : ℝ} (ha : 0 < a) (hab : a ≤ β) :
    (μ.prod volume) (paddedTraceFit b v c w e₁ e₂ a β) ≤
      ENNReal.ofReal (4 * a * β / projectedWidth e₁ e₂ a β) *
        μ (scalarEndpointFit b v (c 0) (w 0) (projectedWidth e₁ e₂ a β)) := by
  have hH : 0 < projectedWidth e₁ e₂ a β :=
    ha.trans_le (projectedWidth_bounds e₁ e₂ h₁ h₂ ho ha.le hab).1
  have hvertical := vertical_chord_alternative ha hab (abs_nonneg (e₂ 1)) (abs_nonneg (e₁ 1))
    (axes_vertical_sum_ge_one e₁ e₂ h₁ h₂ ho)
  rcases hvertical with h | h
  · have he : e₁ 1 ≠ 0 := (abs_pos.mp h.1)
    have haxis : ∀ p ∈ paddedTraceFit b v c w e₁ e₂ a β,
        |inner ℝ (paddedPoint (b p.1) p.2 - c) e₁| ≤ a := by
      intro p hp
      simpa using (hp 0 (by norm_num)).1
    apply (padded_axis_bound μ b v hb hv c w e₁ e₂ h₁ h₂ ho e₁ ha.le he haxis).trans
    apply mul_le_mul_of_nonneg_right _ zero_le
    apply ENNReal.ofReal_le_ofReal
    exact (le_div_iff₀ hH).mpr h.2
  · have he : e₂ 1 ≠ 0 := (abs_pos.mp h.1)
    have haxis : ∀ p ∈ paddedTraceFit b v c w e₁ e₂ a β,
        |inner ℝ (paddedPoint (b p.1) p.2 - c) e₂| ≤ β := by
      intro p hp
      simpa using (hp 0 (by norm_num)).2
    apply (padded_axis_bound μ b v hb hv c w e₁ e₂ h₁ h₂ ho e₂ (ha.le.trans hab) he haxis).trans
    apply mul_le_mul_of_nonneg_right _ zero_le
    apply ENNReal.ofReal_le_ofReal
    exact (le_div_iff₀ hH).mpr h.2

/-- Any scalar strip cap gives the corresponding area cap for independently
padded planks, with a universal loss of four. -/
theorem padded_plank_cap {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (b v : α → ℝ)
    (hb : Measurable b) (hv : Measurable v) (c w e₁ e₂ : Plane)
    (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1) (ho : inner ℝ e₁ e₂ = 0)
    {a β A : ℝ} (ha : 0 < a) (hab : a ≤ β)
    (hcap : μ (scalarEndpointFit b v (c 0) (w 0) (projectedWidth e₁ e₂ a β)) ≤
      ENNReal.ofReal (A * projectedWidth e₁ e₂ a β)) :
    (μ.prod volume) (paddedTraceFit b v c w e₁ e₂ a β) ≤
      ENNReal.ofReal (4 * A * a * β) := by
  have hβ : 0 < β := ha.trans_le hab
  have hH : 0 < projectedWidth e₁ e₂ a β :=
    ha.trans_le (projectedWidth_bounds e₁ e₂ h₁ h₂ ho ha.le hab).1
  calc
    _ ≤ ENNReal.ofReal (4 * a * β / projectedWidth e₁ e₂ a β) *
        μ (scalarEndpointFit b v (c 0) (w 0) (projectedWidth e₁ e₂ a β)) :=
      padded_plank_mass_projection μ b v hb hv c w e₁ e₂ h₁ h₂ ho ha hab
    _ ≤ ENNReal.ofReal (4 * a * β / projectedWidth e₁ e₂ a β) *
        ENNReal.ofReal (A * projectedWidth e₁ e₂ a β) :=
      mul_le_mul_of_nonneg_left hcap zero_le
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp

/-- A heavy padded plank forces a heavy original scalar strip at its projected
width. No conditioning or change of the scalar measure is involved. -/
theorem scalar_strip_of_heavy_padded_plank {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (b v : α → ℝ)
    (hb : Measurable b) (hv : Measurable v) (c w e₁ e₂ : Plane)
    (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1) (ho : inner ℝ e₁ e₂ = 0)
    {a β ρ : ℝ} (ha : 0 < a) (hab : a ≤ β)
    (hheavy : ENNReal.ofReal (ρ * a * β) <
      (μ.prod volume) (paddedTraceFit b v c w e₁ e₂ a β)) :
    ENNReal.ofReal (ρ * projectedWidth e₁ e₂ a β / 4) <
      μ (scalarEndpointFit b v (c 0) (w 0) (projectedWidth e₁ e₂ a β)) := by
  by_contra! hsmall
  have hcap : μ (scalarEndpointFit b v (c 0) (w 0) (projectedWidth e₁ e₂ a β)) ≤
      ENNReal.ofReal ((ρ / 4) * projectedWidth e₁ e₂ a β) := by
    have heq : (ρ / 4) * projectedWidth e₁ e₂ a β =
        ρ * projectedWidth e₁ e₂ a β / 4 := by ring
    simpa only [heq] using hsmall
  have h := padded_plank_cap μ b v hb hv c w e₁ e₂ h₁ h₂ ho ha hab hcap
  have heq : 4 * (ρ / 4) * a * β = ρ * a * β := by ring
  rw [heq] at h
  exact (not_lt_of_ge h) hheavy

end Submission.Obl.k4_scalar_initial_true_horizon
