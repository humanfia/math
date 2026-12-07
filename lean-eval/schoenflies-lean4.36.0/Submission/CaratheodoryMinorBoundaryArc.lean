import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Submission.CaratheodoryCrosscutSaturation

open Set Metric Function Filter MeasureTheory
open scoped ENNReal NNReal Topology Real unitInterval

namespace Submission

noncomputable section

namespace Circle

theorem dist_exp_le_abs_sub (a b : ℝ) :
    dist (Circle.exp a) (Circle.exp b) ≤ |a - b| := by
  rw [show dist (Circle.exp a) (Circle.exp b) =
      dist ((Circle.exp a : Circle) : ℂ) ((Circle.exp b : Circle) : ℂ) from rfl,
    Complex.dist_eq, Circle.coe_exp, Circle.coe_exp]
  calc
    _ = ‖Complex.exp ((b : ℂ) * Complex.I) *
        (Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) - 1)‖ := by
      congr 1
      rw [mul_sub, mul_one, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    _ = ‖Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) - 1‖ := by
      rw [norm_mul, Complex.norm_exp]
      simp
    _ ≤ ‖a - b‖ := Real.norm_exp_I_mul_ofReal_sub_one_le
    _ = |a - b| := Real.norm_eq_abs _

theorem diam_range_path_le_angleDiff (x y : Circle) :
    Metric.diam (Set.range (Circle.path x y)) ≤ Circle.angleDiff x y := by
  apply Metric.diam_le_of_forall_dist_le (Circle.angleDiff_nonneg x y)
  rintro _ first_mem _ second_mem
  rw [Circle.range_path] at first_mem second_mem
  obtain ⟨firstAngle, first_mem, rfl⟩ := first_mem
  obtain ⟨secondAngle, second_mem, rfl⟩ := second_mem
  calc
    dist (Circle.exp firstAngle) (Circle.exp secondAngle) ≤
        |firstAngle - secondAngle| := Circle.dist_exp_le_abs_sub _ _
    _ ≤ Circle.angleDiff x y := by
      rw [abs_le]
      constructor <;> linarith [first_mem.1, first_mem.2, second_mem.1, second_mem.2]

theorem angleDiff_le_pi_div_two_mul_dist_of_le_reverse {x y : Circle}
    (hshort : Circle.angleDiff x y ≤ Circle.angleDiff y x) :
    Circle.angleDiff x y ≤ Real.pi / 2 * dist x y := by
  rcases eq_or_ne x y with rfl | hxy
  · simp [Circle.angleDiff]
  have angle_le_pi : Circle.angleDiff x y ≤ Real.pi := by
    nlinarith [Circle.angleDiff_add_angleDiff hxy]
  have half_mem : Circle.angleDiff x y / 2 ∈ Set.Icc (0 : ℝ) (Real.pi / 2) :=
    ⟨div_nonneg (Circle.angleDiff_nonneg x y) (by norm_num), by linarith⟩
  have jordan := Real.mul_le_sin half_mem.1 half_mem.2
  have jordan' : Circle.angleDiff x y / Real.pi ≤
      Real.sin (Circle.angleDiff x y / 2) := by
    convert jordan using 1
    ring
  have angle_le : Circle.angleDiff x y ≤
      Real.sin (Circle.angleDiff x y / 2) * Real.pi :=
    (div_le_iff₀ Real.pi_pos).mp jordan'
  have endpoint_eq :
      ((Circle.exp (Circle.angleDiff x y) * x : Circle) : ℂ) = (y : ℂ) :=
    congrArg Subtype.val (Circle.exp_angleDiff_mul (x := x) (y := y))
  have dist_eq : dist x y = 2 * Real.sin (Circle.angleDiff x y / 2) := by
    rw [show dist x y = dist (x : ℂ) (y : ℂ) from rfl, Complex.dist_eq, ← endpoint_eq]
    calc
      ‖(x : ℂ) - ((Circle.exp (Circle.angleDiff x y) * x : Circle) : ℂ)‖ =
          ‖(x : ℂ) * (1 - (Circle.exp (Circle.angleDiff x y) : ℂ))‖ := by
        congr 1
        push_cast
        ring
      _ = ‖1 - (Circle.exp (Circle.angleDiff x y) : ℂ)‖ := by
        rw [norm_mul, Circle.norm_coe, one_mul]
      _ = ‖(Circle.exp (Circle.angleDiff x y) : ℂ) - 1‖ := by
        rw [← norm_neg]
        congr 1
        ring
      _ = ‖Complex.exp (Complex.I * ((Circle.angleDiff x y : ℝ) : ℂ)) - 1‖ := by
        rw [Circle.coe_exp]
        congr 3
        ring
      _ = ‖2 * Real.sin (Circle.angleDiff x y / 2)‖ :=
        Complex.norm_exp_I_mul_ofReal_sub_one _
      _ = 2 * Real.sin (Circle.angleDiff x y / 2) := by
        rw [Real.norm_of_nonneg]
        exact mul_nonneg (by norm_num) (Real.sin_nonneg_of_nonneg_of_le_pi
          half_mem.1 (half_mem.2.trans (by linarith [Real.pi_pos])))
  rw [dist_eq]
  calc
    Circle.angleDiff x y ≤ Real.sin (Circle.angleDiff x y / 2) * Real.pi := angle_le
    _ = Real.pi / 2 * (2 * Real.sin (Circle.angleDiff x y / 2)) := by ring

noncomputable def minorPath (x y : Circle) : Path x y :=
  if Circle.angleDiff x y ≤ Circle.angleDiff y x then
    Circle.path x y
  else
    (Circle.path y x).symm

noncomputable def minorArcLength (x y : Circle) : ℝ :=
  min (Circle.angleDiff x y) (Circle.angleDiff y x)

theorem minorPath_eq_cases (x y : Circle) :
    Circle.minorPath x y = Circle.path x y ∨
      Circle.minorPath x y = (Circle.path y x).symm := by
  by_cases hshort : Circle.angleDiff x y ≤ Circle.angleDiff y x
  · exact Or.inl (if_pos hshort)
  · exact Or.inr (if_neg hshort)

theorem minorArcLength_nonneg (x y : Circle) : 0 ≤ Circle.minorArcLength x y :=
  le_min (Circle.angleDiff_nonneg x y) (Circle.angleDiff_nonneg y x)

theorem minorArcLength_le_pi_div_two_mul_dist (x y : Circle) :
    Circle.minorArcLength x y ≤ Real.pi / 2 * dist x y := by
  by_cases hshort : Circle.angleDiff x y ≤ Circle.angleDiff y x
  · rw [minorArcLength, min_eq_left hshort]
    exact Circle.angleDiff_le_pi_div_two_mul_dist_of_le_reverse hshort
  · rw [minorArcLength, min_eq_right (le_of_not_ge hshort)]
    rw [dist_comm]
    exact Circle.angleDiff_le_pi_div_two_mul_dist_of_le_reverse (le_of_not_ge hshort)

theorem diam_range_minorPath_le (x y : Circle) :
    Metric.diam (Set.range (Circle.minorPath x y)) ≤ Circle.minorArcLength x y := by
  by_cases hshort : Circle.angleDiff x y ≤ Circle.angleDiff y x
  · rw [minorPath, if_pos hshort, minorArcLength, min_eq_left hshort]
    exact Circle.diam_range_path_le_angleDiff x y
  · rw [minorPath, if_neg hshort, Path.symm_range, minorArcLength,
      min_eq_right (le_of_not_ge hshort)]
    exact Circle.diam_range_path_le_angleDiff y x

theorem diam_range_minorPath_le_pi_div_two_mul_dist (x y : Circle) :
    Metric.diam (Set.range (Circle.minorPath x y)) ≤ Real.pi / 2 * dist x y :=
  (Circle.diam_range_minorPath_le x y).trans
    (Circle.minorArcLength_le_pi_div_two_mul_dist x y)

end Circle

theorem sphereEquiv_isometry : Isometry JordanCurveExt.Transport.sphereEquiv := by
  apply Isometry.of_dist_eq
  intro x y
  change dist (JordanCurveExt.Transport.planeEquiv (x : Plane))
      (JordanCurveExt.Transport.planeEquiv (y : Plane)) = dist (x : Plane) (y : Plane)
  exact (LinearIsometryEquiv.isometry JordanCurveExt.Transport.planeEquiv).dist_eq x y

theorem sphereEquiv_symm_isometry : Isometry JordanCurveExt.Transport.sphereEquiv.symm := by
  apply Isometry.of_dist_eq
  intro x y
  change dist (JordanCurveExt.Transport.planeEquiv.symm (x : ℂ))
      (JordanCurveExt.Transport.planeEquiv.symm (y : ℂ)) = dist (x : ℂ) (y : ℂ)
  exact (LinearIsometryEquiv.isometry JordanCurveExt.Transport.planeEquiv.symm).dist_eq x y

noncomputable def minorUnitSpherePath (left right : UnitSphere) : Path left right :=
  if Circle.angleDiff (JordanCurveExt.Transport.sphereEquiv left)
      (JordanCurveExt.Transport.sphereEquiv right) ≤
      Circle.angleDiff (JordanCurveExt.Transport.sphereEquiv right)
        (JordanCurveExt.Transport.sphereEquiv left) then
    unitSpherePath left right
  else
    (unitSpherePath right left).symm

theorem minorUnitSpherePath_eq_cases (left right : UnitSphere) :
    minorUnitSpherePath left right = unitSpherePath left right ∨
      minorUnitSpherePath left right = (unitSpherePath right left).symm := by
  by_cases hshort : Circle.angleDiff (JordanCurveExt.Transport.sphereEquiv left)
      (JordanCurveExt.Transport.sphereEquiv right) ≤
      Circle.angleDiff (JordanCurveExt.Transport.sphereEquiv right)
        (JordanCurveExt.Transport.sphereEquiv left)
  · exact Or.inl (if_pos hshort)
  · exact Or.inr (if_neg hshort)

theorem diam_range_minorUnitSpherePath_le_pi_div_two_mul_dist
    (left right : UnitSphere) :
    Metric.diam (Set.range (minorUnitSpherePath left right)) ≤
      Real.pi / 2 * dist left right := by
  by_cases hshort : Circle.angleDiff (JordanCurveExt.Transport.sphereEquiv left)
      (JordanCurveExt.Transport.sphereEquiv right) ≤
      Circle.angleDiff (JordanCurveExt.Transport.sphereEquiv right)
        (JordanCurveExt.Transport.sphereEquiv left)
  · rw [minorUnitSpherePath, if_pos hshort, range_unitSpherePath,
      sphereEquiv_symm_isometry.diam_image]
    calc
      Metric.diam (Set.range (Circle.path (JordanCurveExt.Transport.sphereEquiv left)
          (JordanCurveExt.Transport.sphereEquiv right))) ≤
          Circle.angleDiff (JordanCurveExt.Transport.sphereEquiv left)
            (JordanCurveExt.Transport.sphereEquiv right) :=
        Circle.diam_range_path_le_angleDiff _ _
      _ ≤ Real.pi / 2 * dist (JordanCurveExt.Transport.sphereEquiv left)
          (JordanCurveExt.Transport.sphereEquiv right) :=
        Circle.angleDiff_le_pi_div_two_mul_dist_of_le_reverse hshort
      _ = Real.pi / 2 * dist left right := by
        rw [sphereEquiv_isometry.dist_eq]
  · rw [minorUnitSpherePath, if_neg hshort, Path.symm_range, range_unitSpherePath,
      sphereEquiv_symm_isometry.diam_image]
    calc
      Metric.diam (Set.range (Circle.path (JordanCurveExt.Transport.sphereEquiv right)
          (JordanCurveExt.Transport.sphereEquiv left))) ≤
          Circle.angleDiff (JordanCurveExt.Transport.sphereEquiv right)
            (JordanCurveExt.Transport.sphereEquiv left) :=
        Circle.diam_range_path_le_angleDiff _ _
      _ ≤ Real.pi / 2 * dist (JordanCurveExt.Transport.sphereEquiv right)
          (JordanCurveExt.Transport.sphereEquiv left) :=
        Circle.angleDiff_le_pi_div_two_mul_dist_of_le_reverse (le_of_not_ge hshort)
      _ = Real.pi / 2 * dist left right := by
        rw [sphereEquiv_isometry.dist_eq, dist_comm]

theorem diam_range_minorUnitSpherePath_tendsto_zero
    (left right : ℕ → UnitSphere)
    (endpoints_dist_tendsto : Tendsto (fun n ↦ dist (left n) (right n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ Metric.diam (Set.range (minorUnitSpherePath (left n) (right n))))
      atTop (𝓝 0) := by
  have bound_tendsto : Tendsto (fun n ↦ Real.pi / 2 * dist (left n) (right n))
      atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul endpoints_dist_tendsto
  apply squeeze_zero' (Eventually.of_forall fun n ↦ Metric.diam_nonneg)
    (Eventually.of_forall fun n ↦
      diam_range_minorUnitSpherePath_le_pi_div_two_mul_dist (left n) (right n))
    bound_tendsto

theorem tendsto_diam_image_zero_of_uniformContinuous
    {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]
    (f : α → β) (f_uniform : UniformContinuous f) (sets : ℕ → Set α)
    (sets_bounded : ∀ n, Bornology.IsBounded (sets n))
    (diam_tendsto : Tendsto (fun n ↦ Metric.diam (sets n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ Metric.diam (f '' sets n)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop] at diam_tendsto ⊢
  intro epsilon epsilon_pos
  obtain ⟨delta, delta_pos, image_dist_lt⟩ :=
    Metric.uniformContinuous_iff.mp f_uniform (epsilon / 2) (half_pos epsilon_pos)
  obtain ⟨index, diam_lt⟩ := diam_tendsto delta delta_pos
  refine ⟨index, fun n index_le ↦ ?_⟩
  have set_diam_lt : Metric.diam (sets n) < delta := by
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg Metric.diam_nonneg] using
      diam_lt n index_le
  have image_diam_le : Metric.diam (f '' sets n) ≤ epsilon / 2 := by
    apply Metric.diam_le_of_forall_dist_le (half_pos epsilon_pos).le
    rintro _ ⟨first, first_mem, rfl⟩ _ ⟨second, second_mem, rfl⟩
    apply (image_dist_lt ?_).le
    exact (Metric.dist_le_diam_of_mem (sets_bounded n) first_mem second_mem).trans_lt
      set_diam_lt
  simpa only [Real.dist_eq, sub_zero, abs_of_nonneg Metric.diam_nonneg] using
    image_diam_le.trans_lt (half_lt_self epsilon_pos)

namespace JordanDomainData

noncomputable def minorCurveBoundaryPath {r : UnitSphere → Plane}
    (domains : JordanDomainData r) (left right : UnitSphere) : Path (r left) (r right) :=
  (minorUnitSpherePath left right).map domains.embedding.continuous

theorem range_minorCurveBoundaryPath {r : UnitSphere → Plane}
    (domains : JordanDomainData r) (left right : UnitSphere) :
    Set.range (domains.minorCurveBoundaryPath left right) =
      r '' Set.range (minorUnitSpherePath left right) := by
  apply Set.Subset.antisymm
  · rintro point ⟨parameter, rfl⟩
    exact ⟨minorUnitSpherePath left right parameter, ⟨parameter, rfl⟩, rfl⟩
  · rintro point ⟨spherePoint, ⟨parameter, rfl⟩, rfl⟩
    exact ⟨parameter, rfl⟩

theorem minorCurveBoundaryPath_range_eq_cases {r : UnitSphere → Plane}
    (domains : JordanDomainData r) (left right : UnitSphere) :
    Set.range (domains.minorCurveBoundaryPath left right) =
        Set.range (domains.curveBoundaryPath left right) ∨
      Set.range (domains.minorCurveBoundaryPath left right) =
        Set.range (domains.curveBoundaryPath right left) := by
  rw [domains.range_minorCurveBoundaryPath, domains.range_curveBoundaryPath,
    domains.range_curveBoundaryPath]
  rcases minorUnitSpherePath_eq_cases left right with forward | reverse
  · left
    rw [forward]
  · right
    rw [reverse, Path.symm_range]

theorem diam_range_minorCurveBoundaryPath_tendsto_zero
    {r : UnitSphere → Plane} (domains : JordanDomainData r)
    (left right : ℕ → UnitSphere)
    (endpoints_dist_tendsto : Tendsto (fun n ↦ dist (left n) (right n)) atTop (𝓝 0)) :
    Tendsto
      (fun n ↦ Metric.diam (Set.range (domains.minorCurveBoundaryPath (left n) (right n))))
      atTop (𝓝 0) := by
  letI : CompactSpace UnitSphere :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Plane) 1)
  rw [show (fun n ↦ Metric.diam
      (Set.range (domains.minorCurveBoundaryPath (left n) (right n)))) =
      (fun n ↦ Metric.diam (r '' Set.range (minorUnitSpherePath (left n) (right n)))) by
        funext n
        rw [domains.range_minorCurveBoundaryPath]]
  apply tendsto_diam_image_zero_of_uniformContinuous r
    (CompactSpace.uniformContinuous_of_continuous domains.embedding.continuous)
  · intro n
    exact (isCompact_range (minorUnitSpherePath (left n) (right n)).continuous).isBounded
  · exact diam_range_minorUnitSpherePath_tendsto_zero left right endpoints_dist_tendsto

end JordanDomainData

end

end Submission
