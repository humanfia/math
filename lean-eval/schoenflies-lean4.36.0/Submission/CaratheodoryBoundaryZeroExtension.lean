import Mathlib.Analysis.Complex.HasPrimitives
import Submission.CaratheodoryBoundaryExponentialChart

open Set Metric Function Filter MeasureTheory Complex
open scoped ENNReal NNReal Topology Real Interval

namespace Submission

noncomputable section

noncomputable def upperHalfZeroExtension (f : ℂ → ℂ) (point : ℂ) : ℂ :=
  if 0 < point.im then f point else 0

@[simp]
theorem upperHalfZeroExtension_eq_of_im_pos {f : ℂ → ℂ} {point : ℂ}
    (point_im_pos : 0 < point.im) :
    upperHalfZeroExtension f point = f point := by
  simp [upperHalfZeroExtension, point_im_pos]

@[simp]
theorem upperHalfZeroExtension_eq_zero_of_im_nonpos {f : ℂ → ℂ} {point : ℂ}
    (point_im_nonpos : point.im ≤ 0) :
    upperHalfZeroExtension f point = 0 := by
  simp [upperHalfZeroExtension, not_lt.mpr point_im_nonpos]

theorem upperHalfZeroExtension_continuousOn_ball
    {f : ℂ → ℂ} {center : ℂ} {radius : ℝ}
    (f_continuous : ContinuousOn f
      (Metric.ball center radius ∩ {point : ℂ | 0 ≤ point.im}))
    (f_zero : ∀ point ∈ Metric.ball center radius, point.im = 0 → f point = 0) :
    ContinuousOn (upperHalfZeroExtension f) (Metric.ball center radius) := by
  let upperClosed : Set ℂ := {point | 0 ≤ point.im}
  have upperClosed_isClosed : IsClosed upperClosed :=
    isClosed_le continuous_const Complex.continuous_im
  have frontier_im_zero {point : ℂ} (point_frontier : point ∈ frontier upperClosed) :
      point.im = 0 := by
    have point_nonneg : 0 ≤ point.im := by
      change point ∈ upperClosed
      rw [← upperClosed_isClosed.closure_eq]
      exact frontier_subset_closure point_frontier
    apply le_antisymm ?_ point_nonneg
    by_contra point_not_nonpos
    have point_pos : 0 < point.im := lt_of_not_ge point_not_nonpos
    have upperOpen : IsOpen {value : ℂ | 0 < value.im} :=
      isOpen_lt continuous_const Complex.continuous_im
    have point_interior : point ∈ interior upperClosed := by
      rw [mem_interior_iff_mem_nhds]
      exact Filter.mem_of_superset (upperOpen.mem_nhds point_pos)
        (fun value value_pos ↦ by
          change 0 ≤ value.im
          exact value_pos.le)
    exact Set.disjoint_left.mp disjoint_interior_frontier point_interior point_frontier
  let closedExtension : ℂ → ℂ := upperClosed.piecewise f 0
  have closedExtension_continuous : ContinuousOn closedExtension (Metric.ball center radius) := by
    apply ContinuousOn.piecewise
    · intro point point_mem
      have point_zero := frontier_im_zero point_mem.2
      exact f_zero point point_mem.1 point_zero
    · rw [upperClosed_isClosed.closure_eq]
      exact f_continuous
    · exact continuousOn_const
  apply closedExtension_continuous.congr
  intro point point_mem
  by_cases point_pos : 0 < point.im
  · simp [closedExtension, upperClosed, upperHalfZeroExtension, point_pos, point_pos.le]
  · have point_nonpos : point.im ≤ 0 := le_of_not_gt point_pos
    rcases point_nonpos.eq_or_lt with point_zero | point_neg
    · have f_point_zero : f point = 0 := f_zero point point_mem point_zero
      simp [closedExtension, upperClosed, upperHalfZeroExtension, point_zero,
        f_point_zero]
    · simp [closedExtension, upperClosed, upperHalfZeroExtension, point_pos,
        not_le.mpr point_neg]

theorem upperHalfZeroExtension_differentiableOn_upper
    {f : ℂ → ℂ} {center : ℂ} {radius : ℝ}
    (f_differentiable : DifferentiableOn ℂ f
      (Metric.ball center radius ∩ {point : ℂ | 0 < point.im})) :
    DifferentiableOn ℂ (upperHalfZeroExtension f)
      (Metric.ball center radius ∩ {point : ℂ | 0 < point.im}) := by
  exact f_differentiable.congr fun _ point_mem ↦
    upperHalfZeroExtension_eq_of_im_pos point_mem.2

theorem upperHalfZeroExtension_differentiableOn_lower (f : ℂ → ℂ) :
    DifferentiableOn ℂ (upperHalfZeroExtension f) {point : ℂ | point.im < 0} := by
  exact (differentiableOn_const 0).congr fun _ point_mem ↦
    upperHalfZeroExtension_eq_zero_of_im_nonpos point_mem.le

theorem upperHalfZeroExtension_isConservativeOn_ball
    {f : ℂ → ℂ} {center : ℂ} {radius : ℝ}
    (f_continuous : ContinuousOn f
      (Metric.ball center radius ∩ {point : ℂ | 0 ≤ point.im}))
    (f_differentiable : DifferentiableOn ℂ f
      (Metric.ball center radius ∩ {point : ℂ | 0 < point.im}))
    (f_zero : ∀ point ∈ Metric.ball center radius, point.im = 0 → f point = 0) :
    Complex.IsConservativeOn (upperHalfZeroExtension f) (Metric.ball center radius) := by
  have extension_continuous :=
    upperHalfZeroExtension_continuousOn_ball f_continuous f_zero
  have extension_upper :=
    upperHalfZeroExtension_differentiableOn_upper f_differentiable
  have extension_lower := upperHalfZeroExtension_differentiableOn_lower f
  have ordered (z w : ℂ) (imaginary_order : z.im ≤ w.im)
      (rectangle_subset : Complex.Rectangle z w ⊆ Metric.ball center radius) :
      Complex.wedgeIntegral z w (upperHalfZeroExtension f) =
        -Complex.wedgeIntegral w z (upperHalfZeroExtension f) := by
    rw [← add_eq_zero_iff_eq_neg, Complex.wedgeIntegral_add_wedgeIntegral_eq]
    by_cases rectangle_below : w.im ≤ 0
    · apply Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn
      · exact extension_continuous.mono rectangle_subset
      · apply extension_lower.mono
        intro point point_mem
        rw [mem_reProdIm] at point_mem
        have point_im_lt : point.im < w.im := by
          simpa [min_eq_left imaginary_order, max_eq_right imaginary_order] using point_mem.2.2
        exact point_im_lt.trans_le rectangle_below
    · have zero_lt_top : 0 < w.im := lt_of_not_ge rectangle_below
      by_cases rectangle_above : 0 ≤ z.im
      · apply Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn
        · exact extension_continuous.mono rectangle_subset
        · apply extension_upper.mono
          intro point point_mem
          rw [mem_reProdIm] at point_mem
          have point_rectangle : point ∈ Complex.Rectangle z w := by
            rw [Complex.Rectangle, mem_reProdIm]
            constructor
            · simpa [Set.uIcc] using Ioo_subset_Icc_self point_mem.1
            · simpa [Set.uIcc] using Ioo_subset_Icc_self point_mem.2
          refine ⟨rectangle_subset point_rectangle, ?_⟩
          have point_im_gt : z.im < point.im := by
            simpa [min_eq_left imaginary_order, max_eq_right imaginary_order] using point_mem.2.1
          exact lt_of_le_of_lt rectangle_above point_im_gt
      · have bottom_lt_zero : z.im < 0 := lt_of_not_ge rectangle_above
        let lowerTop : ℂ := w.re
        let upperBottom : ℂ := z.re
        have lower_rectangle_subset : Complex.Rectangle z lowerTop ⊆
            Complex.Rectangle z w := by
          intro point point_mem
          rw [Complex.Rectangle, mem_reProdIm] at point_mem ⊢
          constructor
          · simpa [lowerTop] using point_mem.1
          · dsimp only [lowerTop, Complex.ofReal_im] at point_mem
            rw [Set.uIcc_of_le imaginary_order]
            rw [Set.uIcc_of_le bottom_lt_zero.le] at point_mem
            exact ⟨point_mem.2.1, point_mem.2.2.trans zero_lt_top.le⟩
        have upper_rectangle_subset : Complex.Rectangle upperBottom w ⊆
            Complex.Rectangle z w := by
          intro point point_mem
          rw [Complex.Rectangle, mem_reProdIm] at point_mem ⊢
          constructor
          · simpa [upperBottom] using point_mem.1
          · dsimp only [upperBottom, Complex.ofReal_im] at point_mem
            rw [Set.uIcc_of_le imaginary_order]
            rw [Set.uIcc_of_le zero_lt_top.le] at point_mem
            exact ⟨bottom_lt_zero.le.trans point_mem.2.1, point_mem.2.2⟩
        have lower_zero :=
          Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn
            (upperHalfZeroExtension f) z lowerTop
            (extension_continuous.mono (lower_rectangle_subset.trans rectangle_subset))
            (extension_lower.mono (by
              intro point point_mem
              rw [mem_reProdIm] at point_mem
              have point_im_lt : point.im < 0 := by
                simpa [lowerTop, min_eq_left bottom_lt_zero.le,
                  max_eq_right bottom_lt_zero.le] using point_mem.2.2
              exact point_im_lt))
        have upper_zero :=
          Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn
            (upperHalfZeroExtension f) upperBottom w
            (extension_continuous.mono (upper_rectangle_subset.trans rectangle_subset))
            (extension_upper.mono (by
              intro point point_mem
              rw [mem_reProdIm] at point_mem
              have point_rectangle : point ∈ Complex.Rectangle upperBottom w := by
                rw [Complex.Rectangle, mem_reProdIm]
                constructor
                · simpa [Set.uIcc] using Ioo_subset_Icc_self point_mem.1
                · simpa [Set.uIcc] using Ioo_subset_Icc_self point_mem.2
              refine ⟨rectangle_subset (upper_rectangle_subset point_rectangle), ?_⟩
              have point_im_pos : 0 < point.im := by
                simpa [upperBottom, min_eq_left zero_lt_top.le,
                  max_eq_right zero_lt_top.le] using point_mem.2.1
              exact point_im_pos))
        have zero_mem_vertical : (0 : ℝ) ∈ Set.uIcc z.im w.im := by
          rw [Set.uIcc_of_le imaginary_order]
          exact ⟨bottom_lt_zero.le, zero_lt_top.le⟩
        have lower_vertical_subset : Set.uIcc z.im 0 ⊆ Set.uIcc z.im w.im :=
          Set.uIcc_subset_uIcc Set.left_mem_uIcc zero_mem_vertical
        have upper_vertical_subset : Set.uIcc 0 w.im ⊆ Set.uIcc z.im w.im :=
          Set.uIcc_subset_uIcc zero_mem_vertical Set.right_mem_uIcc
        have vertical_continuous (x : ℝ) (x_mem : x ∈ Set.uIcc z.re w.re)
            (a b : ℝ) (interval_subset : Set.uIcc a b ⊆ Set.uIcc z.im w.im) :
            ContinuousOn
              (fun y : ℝ ↦ upperHalfZeroExtension f (x + y * Complex.I))
              (Set.uIcc a b) := by
          have line_continuous : Continuous (fun y : ℝ ↦ (x : ℂ) + y * Complex.I) := by
            fun_prop
          have composed := extension_continuous.comp line_continuous.continuousOn
            (fun y y_mem ↦ rectangle_subset (by
              rw [Complex.Rectangle, mem_reProdIm]
              simpa using And.intro x_mem (interval_subset y_mem)))
          change ContinuousOn
            (upperHalfZeroExtension f ∘ fun y : ℝ ↦ (x : ℂ) + y * Complex.I)
            (Set.uIcc a b)
          exact composed
        have right_lower_integrable : IntervalIntegrable
            (fun y : ℝ ↦ upperHalfZeroExtension f (w.re + y * Complex.I))
            volume z.im 0 :=
          (vertical_continuous w.re Set.right_mem_uIcc z.im 0
            lower_vertical_subset).intervalIntegrable
        have right_upper_integrable : IntervalIntegrable
            (fun y : ℝ ↦ upperHalfZeroExtension f (w.re + y * Complex.I))
            volume 0 w.im :=
          (vertical_continuous w.re Set.right_mem_uIcc 0 w.im
            upper_vertical_subset).intervalIntegrable
        have left_lower_integrable : IntervalIntegrable
            (fun y : ℝ ↦ upperHalfZeroExtension f (z.re + y * Complex.I))
            volume z.im 0 :=
          (vertical_continuous z.re Set.left_mem_uIcc z.im 0
            lower_vertical_subset).intervalIntegrable
        have left_upper_integrable : IntervalIntegrable
            (fun y : ℝ ↦ upperHalfZeroExtension f (z.re + y * Complex.I))
            volume 0 w.im :=
          (vertical_continuous z.re Set.left_mem_uIcc 0 w.im
            upper_vertical_subset).intervalIntegrable
        have right_split := intervalIntegral.integral_add_adjacent_intervals
          right_lower_integrable right_upper_integrable
        have left_split := intervalIntegral.integral_add_adjacent_intervals
          left_lower_integrable left_upper_integrable
        dsimp only [lowerTop, upperBottom] at lower_zero upper_zero
        simp only [Complex.ofReal_re, Complex.ofReal_im] at lower_zero upper_zero
        rw [← right_split, ← left_split]
        linear_combination lower_zero + upper_zero
  intro z w rectangle_subset
  by_cases imaginary_order : z.im ≤ w.im
  · exact ordered z w imaginary_order rectangle_subset
  · have reverse_order : w.im ≤ z.im := le_of_not_ge imaginary_order
    have reverse_subset : Complex.Rectangle w z ⊆ Metric.ball center radius := by
      simpa [Complex.Rectangle, Set.uIcc_comm] using rectangle_subset
    have reverse := ordered w z reverse_order reverse_subset
    simp only [reverse, neg_neg]

theorem upperHalfZeroExtension_differentiableOn_ball
    {f : ℂ → ℂ} {center : ℂ} {radius : ℝ}
    (f_continuous : ContinuousOn f
      (Metric.ball center radius ∩ {point : ℂ | 0 ≤ point.im}))
    (f_differentiable : DifferentiableOn ℂ f
      (Metric.ball center radius ∩ {point : ℂ | 0 < point.im}))
    (f_zero : ∀ point ∈ Metric.ball center radius, point.im = 0 → f point = 0) :
    DifferentiableOn ℂ (upperHalfZeroExtension f) (Metric.ball center radius) := by
  apply (Complex.isConservativeOn_and_continuousOn_iff_isDifferentiableOn isOpen_ball).mp
  exact ⟨upperHalfZeroExtension_isConservativeOn_ball f_continuous f_differentiable f_zero,
    upperHalfZeroExtension_continuousOn_ball f_continuous f_zero⟩

end

end Submission
