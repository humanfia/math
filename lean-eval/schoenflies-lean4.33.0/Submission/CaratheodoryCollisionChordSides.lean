import Submission.CaratheodoryCollisionChordLoop

open Set Metric Function Filter MeasureTheory Complex
open scoped ENNReal NNReal Topology Real unitInterval

namespace Submission

noncomputable section

noncomputable def complexChordLinearValue (left right point : ℂ) : ℝ :=
  (point / (right - left)).im

noncomputable def complexChordSideValue (left right point : ℂ) : ℝ :=
  complexChordLinearValue left right point - complexChordLinearValue left right left

noncomputable def complexChordPositiveHalfDisk (left right : ℂ) : Set ℂ :=
  Metric.ball (0 : ℂ) 1 ∩ {point | 0 < complexChordSideValue left right point}

noncomputable def complexChordNegativeHalfDisk (left right : ℂ) : Set ℂ :=
  Metric.ball (0 : ℂ) 1 ∩ {point | complexChordSideValue left right point < 0}

theorem complexChordSideValue_eq_coordinate_im (left right point : ℂ) :
    complexChordSideValue left right point = ((point - left) / (right - left)).im := by
  rw [complexChordSideValue, complexChordLinearValue, complexChordLinearValue, ← sub_im]
  congr 1
  ring

theorem complexChordLinearValue_isLinearMap (left right : ℂ) :
    IsLinearMap ℝ (complexChordLinearValue left right) := by
  constructor
  · intro first second
    simp only [complexChordLinearValue, add_div, add_im]
  · intro scalar point
    simp only [complexChordLinearValue, Complex.real_smul, mul_div_assoc, ofReal_re,
      ofReal_im, mul_im, zero_mul, add_zero]
    rfl

theorem complexChordPositiveHalfDisk_isConvex (left right : ℂ) :
    Convex ℝ (complexChordPositiveHalfDisk left right) := by
  simpa only [complexChordPositiveHalfDisk, complexChordSideValue, sub_pos] using
    (convex_ball (0 : ℂ) 1).inter
    (convex_halfSpace_gt (complexChordLinearValue_isLinearMap left right)
      (complexChordLinearValue left right left))

theorem complexChordNegativeHalfDisk_isConvex (left right : ℂ) :
    Convex ℝ (complexChordNegativeHalfDisk left right) := by
  simpa only [complexChordNegativeHalfDisk, complexChordSideValue, sub_neg] using
    (convex_ball (0 : ℂ) 1).inter
    (convex_halfSpace_lt (complexChordLinearValue_isLinearMap left right)
      (complexChordLinearValue left right left))

theorem complexChordSideValue_lineMap
    {left right : ℂ} (left_ne_right : left ≠ right) (parameter : ℝ) :
    complexChordSideValue left right (AffineMap.lineMap left right parameter) = 0 := by
  have difference_ne : right - left ≠ 0 := sub_ne_zero.mpr left_ne_right.symm
  rw [complexChordSideValue, complexChordLinearValue, complexChordLinearValue,
    ← sub_im, AffineMap.lineMap_apply_module]
  have quotient_eq :
      (((1 - parameter : ℝ) • left + parameter • right) / (right - left) -
        left / (right - left)) = (parameter : ℂ) := by
    field_simp
    simp only [Complex.real_smul]
    rw [show ((1 - parameter : ℝ) : ℂ) = 1 - (parameter : ℂ) by norm_num]
    ring
  rw [quotient_eq]
  simp

theorem lineMap_parameter_mem_Ioo_of_mem_unitBall
    {left right : ℂ} (left_norm : ‖left‖ = 1) (right_norm : ‖right‖ = 1)
    (left_ne_right : left ≠ right) {parameter : ℝ}
    (point_mem : AffineMap.lineMap left right parameter ∈ Metric.ball (0 : ℂ) 1) :
    parameter ∈ Set.Ioo (0 : ℝ) 1 := by
  have left_sq : left.re ^ 2 + left.im ^ 2 = 1 := by
    calc
      left.re ^ 2 + left.im ^ 2 = Complex.normSq left := by
        simp [Complex.normSq_apply, pow_two]
      _ = ‖left‖ ^ 2 := (Complex.sq_norm left).symm
      _ = 1 := by rw [left_norm]; norm_num
  have right_sq : right.re ^ 2 + right.im ^ 2 = 1 := by
    calc
      right.re ^ 2 + right.im ^ 2 = Complex.normSq right := by
        simp [Complex.normSq_apply, pow_two]
      _ = ‖right‖ ^ 2 := (Complex.sq_norm right).symm
      _ = 1 := by rw [right_norm]; norm_num
  have difference_sq_pos :
      0 < (right.re - left.re) ^ 2 + (right.im - left.im) ^ 2 := by
    have difference_ne : right - left ≠ 0 := sub_ne_zero.mpr left_ne_right.symm
    have norm_pos : 0 < ‖right - left‖ := norm_pos_iff.mpr difference_ne
    have norm_sq_pos : 0 < ‖right - left‖ ^ 2 := sq_pos_of_pos norm_pos
    rw [Complex.sq_norm, Complex.normSq_apply] at norm_sq_pos
    simpa only [Complex.sub_re, Complex.sub_im, pow_two] using norm_sq_pos
  have point_sq_lt :
      (AffineMap.lineMap left right parameter).re ^ 2 +
          (AffineMap.lineMap left right parameter).im ^ 2 < 1 := by
    rw [Metric.mem_ball, dist_zero_right] at point_mem
    calc
      (AffineMap.lineMap left right parameter).re ^ 2 +
          (AffineMap.lineMap left right parameter).im ^ 2 =
          Complex.normSq (AffineMap.lineMap left right parameter) := by
        simp [Complex.normSq_apply, pow_two]
      _ = ‖AffineMap.lineMap left right parameter‖ ^ 2 :=
        (Complex.sq_norm _).symm
      _ < 1 := by nlinarith [norm_nonneg (AffineMap.lineMap left right parameter)]
  simp only [AffineMap.lineMap_apply_module, Complex.add_re, Complex.add_im,
    Complex.smul_re, Complex.smul_im, smul_eq_mul] at point_sq_lt
  have point_formula :
      ((1 - parameter) * left.re + parameter * right.re) ^ 2 +
          ((1 - parameter) * left.im + parameter * right.im) ^ 2 =
        1 + parameter * (parameter - 1) *
          ((right.re - left.re) ^ 2 + (right.im - left.im) ^ 2) := by
    have difference_formula :
        (right.re - left.re) ^ 2 + (right.im - left.im) ^ 2 =
          2 - 2 * (left.re * right.re + left.im * right.im) := by
      nlinarith [left_sq, right_sq]
    calc
      ((1 - parameter) * left.re + parameter * right.re) ^ 2 +
          ((1 - parameter) * left.im + parameter * right.im) ^ 2 =
          (1 - parameter) ^ 2 * (left.re ^ 2 + left.im ^ 2) +
            parameter ^ 2 * (right.re ^ 2 + right.im ^ 2) +
            2 * parameter * (1 - parameter) *
              (left.re * right.re + left.im * right.im) := by ring
      _ = (1 - parameter) ^ 2 + parameter ^ 2 +
            2 * parameter * (1 - parameter) *
              (left.re * right.re + left.im * right.im) := by
        rw [left_sq, right_sq]
        ring
      _ = 1 + parameter * (parameter - 1) *
          ((right.re - left.re) ^ 2 + (right.im - left.im) ^ 2) := by
        rw [difference_formula]
        ring
  rw [point_formula] at point_sq_lt
  constructor
  · by_contra parameter_not_pos
    have parameter_nonpos : parameter ≤ 0 := le_of_not_gt parameter_not_pos
    have product_nonneg : 0 ≤ parameter * (parameter - 1) :=
      mul_nonneg_of_nonpos_of_nonpos parameter_nonpos (by linarith)
    nlinarith
  · by_contra parameter_not_lt
    have one_le_parameter : 1 ≤ parameter := le_of_not_gt parameter_not_lt
    have product_nonneg : 0 ≤ parameter * (parameter - 1) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith

theorem eq_lineMap_of_complexChordSideValue_eq_zero
    {left right point : ℂ} (left_ne_right : left ≠ right)
    (side_eq : complexChordSideValue left right point = 0) :
    ∃ parameter : ℝ, point = AffineMap.lineMap left right parameter := by
  let difference := right - left
  have difference_ne : difference ≠ 0 := sub_ne_zero.mpr left_ne_right.symm
  let coordinate := (point - left) / difference
  have coordinate_im : coordinate.im = 0 := by
    dsimp [coordinate, difference]
    rw [complexChordSideValue, complexChordLinearValue, complexChordLinearValue] at side_eq
    have quotient_sub : point / (right - left) - left / (right - left) =
        (point - left) / (right - left) := by ring
    have := congrArg Complex.im quotient_sub
    simp only [sub_im] at this
    linarith
  have coordinate_eq : coordinate = (coordinate.re : ℂ) := by
    apply Complex.ext
    · simp
    · simp [coordinate_im]
  refine ⟨coordinate.re, ?_⟩
  rw [AffineMap.lineMap_apply_module]
  have recover : point = left + coordinate * difference := by
    dsimp [coordinate]
    rw [div_mul_cancel₀ _ difference_ne]
    ring
  rw [recover, coordinate_eq]
  dsimp [difference]
  push_cast
  ring

theorem mem_openSegment_of_mem_unitBall_of_complexChordSideValue_eq_zero
    {left right point : ℂ} (left_norm : ‖left‖ = 1) (right_norm : ‖right‖ = 1)
    (left_ne_right : left ≠ right) (point_mem : point ∈ Metric.ball (0 : ℂ) 1)
    (side_eq : complexChordSideValue left right point = 0) :
    point ∈ openSegment ℝ left right := by
  obtain ⟨parameter, rfl⟩ :=
    eq_lineMap_of_complexChordSideValue_eq_zero left_ne_right side_eq
  exact lineMap_mem_openSegment (𝕜 := ℝ) left right
    (lineMap_parameter_mem_Ioo_of_mem_unitBall left_norm right_norm left_ne_right point_mem)

theorem unitBall_eq_positiveHalfDisk_union_openSegment_union_negativeHalfDisk
    {left right : ℂ} (left_norm : ‖left‖ = 1) (right_norm : ‖right‖ = 1)
    (left_ne_right : left ≠ right) :
    Metric.ball (0 : ℂ) 1 = complexChordPositiveHalfDisk left right ∪
      openSegment ℝ left right ∪ complexChordNegativeHalfDisk left right := by
  apply Set.Subset.antisymm
  · intro point point_mem
    rcases lt_trichotomy 0 (complexChordSideValue left right point) with
      side_pos | side_eq | side_neg
    · exact Or.inl (Or.inl ⟨point_mem, side_pos⟩)
    · exact Or.inl (Or.inr
        (mem_openSegment_of_mem_unitBall_of_complexChordSideValue_eq_zero
          left_norm right_norm left_ne_right point_mem side_eq.symm))
    · exact Or.inr ⟨point_mem, side_neg⟩
  · rintro point ((point_pos | point_chord) | point_neg)
    · exact point_pos.1
    · exact openSegment_subset_ball_of_ne
        (by simp [mem_closedBall, dist_zero_right, left_norm])
        (by simp [mem_closedBall, dist_zero_right, right_norm]) left_ne_right point_chord
    · exact point_neg.1

theorem complexChordPositiveHalfDisk_disjoint_openSegment
    {left right : ℂ} (left_ne_right : left ≠ right) :
    Disjoint (complexChordPositiveHalfDisk left right) (openSegment ℝ left right) := by
  apply Set.disjoint_left.mpr
  intro point point_positive point_segment
  rw [openSegment_eq_image_lineMap] at point_segment
  obtain ⟨parameter, _, rfl⟩ := point_segment
  have side_zero := complexChordSideValue_lineMap left_ne_right parameter
  exact (ne_of_gt point_positive.2) side_zero

theorem complexChordNegativeHalfDisk_disjoint_openSegment
    {left right : ℂ} (left_ne_right : left ≠ right) :
    Disjoint (complexChordNegativeHalfDisk left right) (openSegment ℝ left right) := by
  apply Set.disjoint_left.mpr
  intro point point_negative point_segment
  rw [openSegment_eq_image_lineMap] at point_segment
  obtain ⟨parameter, _, rfl⟩ := point_segment
  have side_zero := complexChordSideValue_lineMap left_ne_right parameter
  exact (ne_of_lt point_negative.2) side_zero

theorem complexChordPositiveHalfDisk_disjoint_negativeHalfDisk (left right : ℂ) :
    Disjoint (complexChordPositiveHalfDisk left right)
      (complexChordNegativeHalfDisk left right) := by
  apply Set.disjoint_left.mpr
  intro point point_positive point_negative
  rcases point_positive with ⟨_, point_positive⟩
  rcases point_negative with ⟨_, point_negative⟩
  change 0 < complexChordSideValue left right point at point_positive
  change complexChordSideValue left right point < 0 at point_negative
  linarith

theorem complexChordHalfDisks_nonempty
    {left right : ℂ} (left_norm : ‖left‖ = 1) (right_norm : ‖right‖ = 1)
    (left_ne_right : left ≠ right) :
    (complexChordPositiveHalfDisk left right).Nonempty ∧
      (complexChordNegativeHalfDisk left right).Nonempty := by
  let midpoint := AffineMap.lineMap left right (1 / 2 : ℝ)
  have midpoint_mem : midpoint ∈ Metric.ball (0 : ℂ) 1 := by
    apply openSegment_subset_ball_of_ne
      (by simp [mem_closedBall, dist_zero_right, left_norm])
      (by simp [mem_closedBall, dist_zero_right, right_norm]) left_ne_right
    exact lineMap_mem_openSegment (𝕜 := ℝ) left right (by constructor <;> norm_num)
  obtain ⟨ε, ε_pos, ε_ball⟩ := (Metric.isOpen_iff.mp isOpen_ball) midpoint midpoint_mem
  let difference := right - left
  have difference_ne : difference ≠ 0 := sub_ne_zero.mpr left_ne_right.symm
  have difference_norm_pos : 0 < ‖difference‖ := norm_pos_iff.mpr difference_ne
  let scale : ℝ := ε / (2 * ‖difference‖)
  have scale_pos : 0 < scale := by
    dsimp [scale]
    positivity
  let positivePoint : ℂ := midpoint + (scale : ℂ) * (Complex.I * difference)
  let negativePoint : ℂ := midpoint - (scale : ℂ) * (Complex.I * difference)
  have positive_close : positivePoint ∈ Metric.ball midpoint ε := by
    rw [mem_ball, dist_eq_norm]
    dsimp [positivePoint]
    rw [add_sub_cancel_left, norm_mul, norm_mul, norm_I, one_mul,
      norm_real, Real.norm_eq_abs, abs_of_pos scale_pos]
    dsimp [scale]
    field_simp
    linarith
  have negative_close : negativePoint ∈ Metric.ball midpoint ε := by
    rw [mem_ball, dist_eq_norm]
    dsimp [negativePoint]
    rw [sub_sub_cancel_left, norm_neg, norm_mul, norm_mul, norm_I, one_mul,
      norm_real, Real.norm_eq_abs, abs_of_pos scale_pos]
    dsimp [scale]
    field_simp
    linarith
  have midpoint_sub_left : midpoint - left = (1 / 2 : ℝ) • difference := by
    dsimp [midpoint, difference]
    rw [AffineMap.lineMap_apply_module]
    norm_num [Complex.real_smul]
    ring
  have positive_coordinate :
      (positivePoint - left) / difference =
        ((1 / 2 : ℝ) : ℂ) + (scale : ℂ) * Complex.I := by
    dsimp [positivePoint]
    rw [show midpoint + (scale : ℂ) * (Complex.I * difference) - left =
        (midpoint - left) + (scale : ℂ) * (Complex.I * difference) by ring,
      midpoint_sub_left]
    field_simp
    simp only [Complex.real_smul]
    ring
  have negative_coordinate :
      (negativePoint - left) / difference =
        ((1 / 2 : ℝ) : ℂ) - (scale : ℂ) * Complex.I := by
    dsimp [negativePoint]
    rw [show midpoint - (scale : ℂ) * (Complex.I * difference) - left =
        (midpoint - left) - (scale : ℂ) * (Complex.I * difference) by ring,
      midpoint_sub_left]
    field_simp
    simp only [Complex.real_smul]
    ring
  constructor
  · refine ⟨positivePoint, ε_ball positive_close, ?_⟩
    change 0 < complexChordSideValue left right positivePoint
    rw [complexChordSideValue_eq_coordinate_im, positive_coordinate]
    simpa using scale_pos
  · refine ⟨negativePoint, ε_ball negative_close, ?_⟩
    change complexChordSideValue left right negativePoint < 0
    rw [complexChordSideValue_eq_coordinate_im, negative_coordinate]
    simpa using scale_pos

theorem complexChordPositiveHalfDisk_isConnected
    {left right : ℂ} (left_norm : ‖left‖ = 1) (right_norm : ‖right‖ = 1)
    (left_ne_right : left ≠ right) :
    IsConnected (complexChordPositiveHalfDisk left right) :=
  (complexChordPositiveHalfDisk_isConvex left right).isConnected
    (complexChordHalfDisks_nonempty left_norm right_norm left_ne_right).1

theorem complexChordNegativeHalfDisk_isConnected
    {left right : ℂ} (left_norm : ‖left‖ = 1) (right_norm : ‖right‖ = 1)
    (left_ne_right : left ≠ right) :
    IsConnected (complexChordNegativeHalfDisk left right) :=
  (complexChordNegativeHalfDisk_isConvex left right).isConnected
    (complexChordHalfDisks_nonempty left_norm right_norm left_ne_right).2

noncomputable def complexChordPositiveHalfDiskInUnitDisk (left right : ℂ) :
    Set (Metric.ball (0 : ℂ) 1) :=
  ((↑) : Metric.ball (0 : ℂ) 1 → ℂ) ⁻¹' complexChordPositiveHalfDisk left right

noncomputable def complexChordNegativeHalfDiskInUnitDisk (left right : ℂ) :
    Set (Metric.ball (0 : ℂ) 1) :=
  ((↑) : Metric.ball (0 : ℂ) 1 → ℂ) ⁻¹' complexChordNegativeHalfDisk left right

theorem complexChordSideValue_continuous (left right : ℂ) :
    Continuous (complexChordSideValue left right) := by
  unfold complexChordSideValue complexChordLinearValue
  fun_prop

theorem complexChordPositiveHalfDisk_isOpen (left right : ℂ) :
    IsOpen (complexChordPositiveHalfDisk left right) :=
  isOpen_ball.inter (isOpen_lt continuous_const (complexChordSideValue_continuous left right))

theorem complexChordNegativeHalfDisk_isOpen (left right : ℂ) :
    IsOpen (complexChordNegativeHalfDisk left right) :=
  isOpen_ball.inter (isOpen_lt (complexChordSideValue_continuous left right) continuous_const)

theorem complexChordPositiveHalfDiskInUnitDisk_isOpen (left right : ℂ) :
    IsOpen (complexChordPositiveHalfDiskInUnitDisk left right) :=
  (complexChordPositiveHalfDisk_isOpen left right).preimage continuous_subtype_val

theorem complexChordNegativeHalfDiskInUnitDisk_isOpen (left right : ℂ) :
    IsOpen (complexChordNegativeHalfDiskInUnitDisk left right) :=
  (complexChordNegativeHalfDisk_isOpen left right).preimage continuous_subtype_val

theorem complexChordPositiveHalfDiskInUnitDisk_isConnected
    {left right : ℂ} (left_norm : ‖left‖ = 1) (right_norm : ‖right‖ = 1)
    (left_ne_right : left ≠ right) :
    IsConnected (complexChordPositiveHalfDiskInUnitDisk left right) := by
  exact (complexChordPositiveHalfDisk_isConnected left_norm right_norm left_ne_right)
    |>.preimage_of_isOpenMap Subtype.val_injective isOpen_ball.isOpenMap_subtype_val (by
      intro point point_mem
      exact ⟨⟨point, point_mem.1⟩, rfl⟩)

theorem complexChordNegativeHalfDiskInUnitDisk_isConnected
    {left right : ℂ} (left_norm : ‖left‖ = 1) (right_norm : ‖right‖ = 1)
    (left_ne_right : left ≠ right) :
    IsConnected (complexChordNegativeHalfDiskInUnitDisk left right) := by
  exact (complexChordNegativeHalfDisk_isConnected left_norm right_norm left_ne_right)
    |>.preimage_of_isOpenMap Subtype.val_injective isOpen_ball.isOpenMap_subtype_val (by
      intro point point_mem
      exact ⟨⟨point, point_mem.1⟩, rfl⟩)

namespace JordanInsideRiemannData

noncomputable def originalInsideComplexDiskHomeomorph
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) :
    domains.inside ≃ₜ Metric.ball (0 : ℂ) 1 :=
  (planeComplexHomeomorph.image domains.inside).trans data.complexInsideDiskHomeomorph

theorem originalInsideComplexDiskHomeomorph_symm_coe
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) (point : Metric.ball (0 : ℂ) 1) :
    (data.originalInsideComplexDiskHomeomorph.symm point : Plane) =
      data.normalizedInversePlaneValue point := by
  apply planeComplexHomeomorph.injective
  rw [normalizedInversePlaneValue, planeComplexHomeomorph.apply_symm_apply]
  change planeComplexHomeomorph
      ((planeComplexHomeomorph.image domains.inside).symm
        (data.complexInsideDiskHomeomorph.symm point)) =
    data.complexInverseMap point
  calc
    _ = planeComplexHomeomorph
        (planeComplexHomeomorph.symm
          (data.complexInsideDiskHomeomorph.symm point : ℂ)) := by
      apply congrArg planeComplexHomeomorph
      exact Homeomorph.image_symm_apply_coe _ _ _
    _ = data.complexInverseMap point := by
      rw [planeComplexHomeomorph.apply_symm_apply]
      exact data.complexInsideDiskHomeomorph_symm_coe point

noncomputable def normalizedInverseChordPositiveSideInOriginalInside
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) (left right : ℂ) : Set domains.inside :=
  data.originalInsideComplexDiskHomeomorph.symm ''
    complexChordPositiveHalfDiskInUnitDisk left right

noncomputable def normalizedInverseChordNegativeSideInOriginalInside
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) (left right : ℂ) : Set domains.inside :=
  data.originalInsideComplexDiskHomeomorph.symm ''
    complexChordNegativeHalfDiskInUnitDisk left right

noncomputable def normalizedInversePlaneChordPositiveSide
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) (left right : ℂ) : Set Plane :=
  ((↑) : domains.inside → Plane) ''
    data.normalizedInverseChordPositiveSideInOriginalInside left right

noncomputable def normalizedInversePlaneChordNegativeSide
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) (left right : ℂ) : Set Plane :=
  ((↑) : domains.inside → Plane) ''
    data.normalizedInverseChordNegativeSideInOriginalInside left right

theorem normalizedInversePlaneChordPositiveSide_eq_image
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) (left right : ℂ) :
    data.normalizedInversePlaneChordPositiveSide left right =
      data.normalizedInversePlaneValue '' complexChordPositiveHalfDisk left right := by
  apply Set.Subset.antisymm
  · rintro point ⟨insidePoint, ⟨diskPoint, diskPoint_mem, insidePoint_eq⟩, rfl⟩
    refine ⟨diskPoint, diskPoint_mem, ?_⟩
    rw [← data.originalInsideComplexDiskHomeomorph_symm_coe diskPoint]
    exact congrArg Subtype.val insidePoint_eq
  · rintro point ⟨diskPoint, diskPoint_mem, rfl⟩
    let diskPointSubtype : Metric.ball (0 : ℂ) 1 := ⟨diskPoint, diskPoint_mem.1⟩
    let insidePoint := data.originalInsideComplexDiskHomeomorph.symm diskPointSubtype
    refine ⟨insidePoint, ⟨diskPointSubtype, diskPoint_mem, rfl⟩, ?_⟩
    exact data.originalInsideComplexDiskHomeomorph_symm_coe diskPointSubtype

theorem normalizedInversePlaneChordNegativeSide_eq_image
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) (left right : ℂ) :
    data.normalizedInversePlaneChordNegativeSide left right =
      data.normalizedInversePlaneValue '' complexChordNegativeHalfDisk left right := by
  apply Set.Subset.antisymm
  · rintro point ⟨insidePoint, ⟨diskPoint, diskPoint_mem, insidePoint_eq⟩, rfl⟩
    refine ⟨diskPoint, diskPoint_mem, ?_⟩
    rw [← data.originalInsideComplexDiskHomeomorph_symm_coe diskPoint]
    exact congrArg Subtype.val insidePoint_eq
  · rintro point ⟨diskPoint, diskPoint_mem, rfl⟩
    let diskPointSubtype : Metric.ball (0 : ℂ) 1 := ⟨diskPoint, diskPoint_mem.1⟩
    let insidePoint := data.originalInsideComplexDiskHomeomorph.symm diskPointSubtype
    refine ⟨insidePoint, ⟨diskPointSubtype, diskPoint_mem, rfl⟩, ?_⟩
    exact data.originalInsideComplexDiskHomeomorph_symm_coe diskPointSubtype

theorem normalizedInversePlaneChordPositiveSide_isOpen
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) (left right : ℂ) :
    IsOpen (data.normalizedInversePlaneChordPositiveSide left right) := by
  apply domains.inside_isOpen.isOpenMap_subtype_val
  exact data.originalInsideComplexDiskHomeomorph.symm.isOpen_image.mpr
    (complexChordPositiveHalfDiskInUnitDisk_isOpen left right)

theorem normalizedInversePlaneChordNegativeSide_isOpen
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) (left right : ℂ) :
    IsOpen (data.normalizedInversePlaneChordNegativeSide left right) := by
  apply domains.inside_isOpen.isOpenMap_subtype_val
  exact data.originalInsideComplexDiskHomeomorph.symm.isOpen_image.mpr
    (complexChordNegativeHalfDiskInUnitDisk_isOpen left right)

theorem normalizedInversePlaneChordPositiveSide_isConnected
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains)
    {left right : Metric.sphere (0 : ℂ) 1} (left_ne_right : left ≠ right) :
    IsConnected (data.normalizedInversePlaneChordPositiveSide left right) := by
  apply IsConnected.image
  · rw [normalizedInverseChordPositiveSideInOriginalInside,
      data.originalInsideComplexDiskHomeomorph.symm.isConnected_image]
    exact complexChordPositiveHalfDiskInUnitDisk_isConnected
      (complexUnitSphere_norm left) (complexUnitSphere_norm right)
      (fun values_eq ↦ left_ne_right (Subtype.ext values_eq))
  · exact continuous_subtype_val.continuousOn

theorem normalizedInversePlaneChordNegativeSide_isConnected
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains)
    {left right : Metric.sphere (0 : ℂ) 1} (left_ne_right : left ≠ right) :
    IsConnected (data.normalizedInversePlaneChordNegativeSide left right) := by
  apply IsConnected.image
  · rw [normalizedInverseChordNegativeSideInOriginalInside,
      data.originalInsideComplexDiskHomeomorph.symm.isConnected_image]
    exact complexChordNegativeHalfDiskInUnitDisk_isConnected
      (complexUnitSphere_norm left) (complexUnitSphere_norm right)
      (fun values_eq ↦ left_ne_right (Subtype.ext values_eq))
  · exact continuous_subtype_val.continuousOn

theorem normalizedInversePlaneChordPositiveSide_subset_originalInside
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) (left right : ℂ) :
    data.normalizedInversePlaneChordPositiveSide left right ⊆ domains.inside := by
  rintro point ⟨insidePoint, _, rfl⟩
  exact insidePoint.property

theorem normalizedInversePlaneChordNegativeSide_subset_originalInside
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) (left right : ℂ) :
    data.normalizedInversePlaneChordNegativeSide left right ⊆ domains.inside := by
  rintro point ⟨insidePoint, _, rfl⟩
  exact insidePoint.property

theorem normalizedInversePlaneValue_image_disjoint_chordPath
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains)
    {left right : Metric.sphere (0 : ℂ) 1} (left_ne_right : left ≠ right)
    {source : Set ℂ} (source_subset_ball : source ⊆ Metric.ball (0 : ℂ) 1)
    (source_disjoint_chord : Disjoint source (openSegment ℝ (left : ℂ) (right : ℂ))) :
    Disjoint (data.normalizedInversePlaneValue '' source)
      (Set.range (data.normalizedInversePlaneChordPath left right)) := by
  apply Set.disjoint_left.mpr
  rintro point ⟨sourcePoint, sourcePoint_mem, rfl⟩ ⟨parameter, path_eq⟩
  have sourcePoint_mem_ball := source_subset_ball sourcePoint_mem
  rcases eq_or_ne parameter 0 with parameter_eq | parameter_ne_zero
  · have endpoint_eq : (data.normalizedInversePlaneBoundaryMap left : Plane) =
        data.normalizedInversePlaneValue sourcePoint := by
      calc
        (data.normalizedInversePlaneBoundaryMap left : Plane) =
            data.normalizedInversePlaneChordPath left right 0 :=
          (data.normalizedInversePlaneChordPath left right).source.symm
        _ = data.normalizedInversePlaneValue sourcePoint := by
          simpa only [parameter_eq] using path_eq
    exact Set.disjoint_left.mp domains.curve_disjoint_inside
      (data.normalizedInversePlaneBoundaryValue_mem_curve (complexUnitSphere_norm left))
      (endpoint_eq ▸ data.normalizedInversePlaneValue_mem_originalInside sourcePoint_mem_ball)
  · rcases eq_or_ne parameter 1 with parameter_eq | parameter_ne_one
    · have endpoint_eq : (data.normalizedInversePlaneBoundaryMap right : Plane) =
          data.normalizedInversePlaneValue sourcePoint := by
        calc
          (data.normalizedInversePlaneBoundaryMap right : Plane) =
              data.normalizedInversePlaneChordPath left right 1 :=
            (data.normalizedInversePlaneChordPath left right).target.symm
          _ = data.normalizedInversePlaneValue sourcePoint := by
            simpa only [parameter_eq] using path_eq
      exact Set.disjoint_left.mp domains.curve_disjoint_inside
        (data.normalizedInversePlaneBoundaryValue_mem_curve (complexUnitSphere_norm right))
        (endpoint_eq ▸ data.normalizedInversePlaneValue_mem_originalInside sourcePoint_mem_ball)
    · rw [data.normalizedInversePlaneChordPath_apply_of_interior left_ne_right parameter
        parameter_ne_zero parameter_ne_one] at path_eq
      have inverse_eq :
          data.complexInverseMap (complexClosedUnitDiskChord left right parameter : ℂ) =
            data.complexInverseMap sourcePoint :=
        planeComplexHomeomorph.symm.injective path_eq
      have source_eq : (complexClosedUnitDiskChord left right parameter : ℂ) = sourcePoint :=
        data.complexInverseMap_injOn_unitBall
          (complexClosedUnitDiskChord_mem_ball left_ne_right parameter
            parameter_ne_zero parameter_ne_one)
          sourcePoint_mem_ball inverse_eq
      have sourcePoint_mem_chord : sourcePoint ∈ openSegment ℝ (left : ℂ) (right : ℂ) := by
        rw [← source_eq]
        exact complexClosedUnitDiskChord_mem_openSegment left right parameter
          parameter_ne_zero parameter_ne_one
      exact Set.disjoint_left.mp source_disjoint_chord sourcePoint_mem sourcePoint_mem_chord

theorem normalizedInversePlaneChordPositiveSide_disjoint_chordPath
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains)
    {left right : Metric.sphere (0 : ℂ) 1} (left_ne_right : left ≠ right) :
    Disjoint (data.normalizedInversePlaneChordPositiveSide left right)
      (Set.range (data.normalizedInversePlaneChordPath left right)) := by
  rw [data.normalizedInversePlaneChordPositiveSide_eq_image]
  apply data.normalizedInversePlaneValue_image_disjoint_chordPath left_ne_right
  · exact fun _ point_mem ↦ point_mem.1
  · exact complexChordPositiveHalfDisk_disjoint_openSegment
      (fun values_eq ↦ left_ne_right (Subtype.ext values_eq))

theorem normalizedInversePlaneChordNegativeSide_disjoint_chordPath
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains)
    {left right : Metric.sphere (0 : ℂ) 1} (left_ne_right : left ≠ right) :
    Disjoint (data.normalizedInversePlaneChordNegativeSide left right)
      (Set.range (data.normalizedInversePlaneChordPath left right)) := by
  rw [data.normalizedInversePlaneChordNegativeSide_eq_image]
  apply data.normalizedInversePlaneValue_image_disjoint_chordPath left_ne_right
  · exact fun _ point_mem ↦ point_mem.1
  · exact complexChordNegativeHalfDisk_disjoint_openSegment
      (fun values_eq ↦ left_ne_right (Subtype.ext values_eq))

theorem normalizedInversePlaneChordSides_disjoint
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) (left right : ℂ) :
    Disjoint (data.normalizedInversePlaneChordPositiveSide left right)
      (data.normalizedInversePlaneChordNegativeSide left right) := by
  rw [data.normalizedInversePlaneChordPositiveSide_eq_image,
    data.normalizedInversePlaneChordNegativeSide_eq_image]
  apply Set.disjoint_left.mpr
  rintro point ⟨positivePoint, positive_mem, rfl⟩ ⟨negativePoint, negative_mem, values_eq⟩
  have inverse_eq : data.complexInverseMap positivePoint =
      data.complexInverseMap negativePoint :=
    planeComplexHomeomorph.symm.injective values_eq.symm
  have points_eq : positivePoint = negativePoint :=
    data.complexInverseMap_injOn_unitBall positive_mem.1 negative_mem.1 inverse_eq
  apply Set.disjoint_left.mp (complexChordPositiveHalfDisk_disjoint_negativeHalfDisk left right)
    positive_mem
  rw [points_eq]
  exact negative_mem

theorem normalizedInversePlaneChordPositiveSide_nonempty
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains)
    {left right : Metric.sphere (0 : ℂ) 1} (left_ne_right : left ≠ right) :
    (data.normalizedInversePlaneChordPositiveSide left right).Nonempty :=
  (data.normalizedInversePlaneChordPositiveSide_isConnected left_ne_right).nonempty

theorem normalizedInversePlaneChordNegativeSide_nonempty
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains)
    {left right : Metric.sphere (0 : ℂ) 1} (left_ne_right : left ≠ right) :
    (data.normalizedInversePlaneChordNegativeSide left right).Nonempty :=
  (data.normalizedInversePlaneChordNegativeSide_isConnected left_ne_right).nonempty

theorem normalizedInversePlaneCollisionChordLoopMap_range_subset_originalInsideClosure
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains)
    (left right : Metric.sphere (0 : ℂ) 1) (left_ne_right : left ≠ right)
    (endpoints_eq : data.normalizedInversePlaneBoundaryMap left =
      data.normalizedInversePlaneBoundaryMap right) :
    Set.range (data.normalizedInversePlaneCollisionChordLoopMap left right left_ne_right
      endpoints_eq) ⊆ closure domains.inside := by
  rw [data.range_normalizedInversePlaneCollisionChordLoopMap left right left_ne_right
    endpoints_eq]
  rintro point ⟨parameter, rfl⟩
  exact (data.normalizedInversePlaneClosedDiskMap
    (complexClosedUnitDiskChord left right parameter)).property

theorem originalOutside_disjoint_normalizedInversePlaneCollisionChordLoopMap
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains)
    (left right : Metric.sphere (0 : ℂ) 1) (left_ne_right : left ≠ right)
    (endpoints_eq : data.normalizedInversePlaneBoundaryMap left =
      data.normalizedInversePlaneBoundaryMap right) :
    Disjoint domains.outside
      (Set.range (data.normalizedInversePlaneCollisionChordLoopMap left right left_ne_right
        endpoints_eq)) := by
  apply Set.disjoint_left.mpr
  intro point point_outside point_loop
  have point_closure :=
    data.normalizedInversePlaneCollisionChordLoopMap_range_subset_originalInsideClosure
      left right left_ne_right endpoints_eq point_loop
  rw [domains.closure_inside_eq] at point_closure
  rcases point_closure with point_inside | point_curve
  · exact Set.disjoint_left.mp domains.inside_outside_disjoint point_inside point_outside
  · exact domains.outside_subset_complement point_outside point_curve

theorem originalOutside_subset_normalizedInversePlaneCollisionChordLoopOutside
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains)
    (left right : Metric.sphere (0 : ℂ) 1) (left_ne_right : left ≠ right)
    (endpoints_eq : data.normalizedInversePlaneBoundaryMap left =
      data.normalizedInversePlaneBoundaryMap right) :
    let loopDomains := data.normalizedInversePlaneCollisionChordJordanDomainData left right
      left_ne_right endpoints_eq
    domains.outside ⊆ loopDomains.outside := by
  let loopMap := data.normalizedInversePlaneCollisionChordLoopMap left right left_ne_right
    endpoints_eq
  let loopDomains := data.normalizedInversePlaneCollisionChordJordanDomainData left right
    left_ne_right endpoints_eq
  change domains.outside ⊆ loopDomains.outside
  have outside_subset_complement : domains.outside ⊆ (Set.range loopMap)ᶜ := by
    intro point point_mem point_loop
    exact Set.disjoint_left.mp
      (data.originalOutside_disjoint_normalizedInversePlaneCollisionChordLoopMap left right
        left_ne_right endpoints_eq) point_mem point_loop
  have outside_cover : domains.outside ⊆ loopDomains.inside ∪ loopDomains.outside := by
    rw [← loopDomains.complement_eq]
    exact outside_subset_complement
  rcases IsPreconnected.subset_or_subset loopDomains.inside_isOpen loopDomains.outside_isOpen
      loopDomains.inside_outside_disjoint outside_cover domains.outside_isConnected.isPreconnected with
    outside_inside | outside_outside
  · exact (domains.outside_not_isBounded
      (loopDomains.inside_isBounded.subset outside_inside)).elim
  · exact outside_outside

theorem originalCurve_diff_collisionChordLoop_subset_loopOutside
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains)
    (left right : Metric.sphere (0 : ℂ) 1) (left_ne_right : left ≠ right)
    (endpoints_eq : data.normalizedInversePlaneBoundaryMap left =
      data.normalizedInversePlaneBoundaryMap right) :
    Set.range r \ Set.range
        (data.normalizedInversePlaneCollisionChordLoopMap left right left_ne_right endpoints_eq) ⊆
      (data.normalizedInversePlaneCollisionChordJordanDomainData left right left_ne_right
        endpoints_eq).outside := by
  let loopDomains := data.normalizedInversePlaneCollisionChordJordanDomainData left right
    left_ne_right endpoints_eq
  intro point point_mem
  have point_originalOutsideClosure : point ∈ closure domains.outside := by
    apply frontier_subset_closure
    rw [domains.frontier_outside]
    exact point_mem.1
  have point_loopOutsideClosure : point ∈ closure loopDomains.outside :=
    closure_mono
      (data.originalOutside_subset_normalizedInversePlaneCollisionChordLoopOutside left right
        left_ne_right endpoints_eq)
      point_originalOutsideClosure
  rw [loopDomains.closure_outside_eq] at point_loopOutsideClosure
  exact point_loopOutsideClosure.resolve_right point_mem.2

theorem normalizedInversePlaneCollisionChordLoopInside_subset_originalInside
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains)
    (left right : Metric.sphere (0 : ℂ) 1) (left_ne_right : left ≠ right)
    (endpoints_eq : data.normalizedInversePlaneBoundaryMap left =
      data.normalizedInversePlaneBoundaryMap right) :
    let loopDomains := data.normalizedInversePlaneCollisionChordJordanDomainData left right
      left_ne_right endpoints_eq
    loopDomains.inside ⊆ domains.inside := by
  let loopMap := data.normalizedInversePlaneCollisionChordLoopMap left right left_ne_right
    endpoints_eq
  let loopDomains := data.normalizedInversePlaneCollisionChordJordanDomainData left right
    left_ne_right endpoints_eq
  change loopDomains.inside ⊆ domains.inside
  intro point point_loopInside
  have point_not_loop : point ∉ Set.range loopMap :=
    loopDomains.inside_subset_complement point_loopInside
  have point_not_originalOutside : point ∉ domains.outside := by
    intro point_originalOutside
    have point_loopOutside :=
      data.originalOutside_subset_normalizedInversePlaneCollisionChordLoopOutside left right
        left_ne_right endpoints_eq point_originalOutside
    exact Set.disjoint_left.mp loopDomains.inside_outside_disjoint point_loopInside point_loopOutside
  have point_not_originalCurve : point ∉ Set.range r := by
    intro point_originalCurve
    have point_loopOutside :=
      data.originalCurve_diff_collisionChordLoop_subset_loopOutside left right left_ne_right
        endpoints_eq ⟨point_originalCurve, point_not_loop⟩
    exact Set.disjoint_left.mp loopDomains.inside_outside_disjoint point_loopInside point_loopOutside
  have point_originalComplement : point ∈ (Set.range r)ᶜ := point_not_originalCurve
  rw [domains.complement_eq] at point_originalComplement
  exact point_originalComplement.resolve_right point_not_originalOutside

theorem originalInside_subset_collisionChordSides_union_loop
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains)
    (left right : Metric.sphere (0 : ℂ) 1) (left_ne_right : left ≠ right)
    (endpoints_eq : data.normalizedInversePlaneBoundaryMap left =
      data.normalizedInversePlaneBoundaryMap right) :
    domains.inside ⊆ data.normalizedInversePlaneChordPositiveSide left right ∪
      Set.range (data.normalizedInversePlaneCollisionChordLoopMap left right left_ne_right
        endpoints_eq) ∪ data.normalizedInversePlaneChordNegativeSide left right := by
  intro point point_inside
  let insidePoint : domains.inside := ⟨point, point_inside⟩
  let diskPointSubtype := data.originalInsideComplexDiskHomeomorph insidePoint
  let diskPoint : ℂ := diskPointSubtype
  have diskPoint_mem : diskPoint ∈ Metric.ball (0 : ℂ) 1 := diskPointSubtype.property
  have inverse_eq : data.normalizedInversePlaneValue diskPoint = point := by
    calc
      data.normalizedInversePlaneValue diskPoint =
          (data.originalInsideComplexDiskHomeomorph.symm diskPointSubtype : Plane) :=
        (data.originalInsideComplexDiskHomeomorph_symm_coe diskPointSubtype).symm
      _ = insidePoint := congrArg Subtype.val
        (data.originalInsideComplexDiskHomeomorph.symm_apply_apply insidePoint)
      _ = point := rfl
  have diskPoint_decomposition : diskPoint ∈ complexChordPositiveHalfDisk left right ∪
      openSegment ℝ (left : ℂ) (right : ℂ) ∪
        complexChordNegativeHalfDisk left right := by
    rw [← unitBall_eq_positiveHalfDisk_union_openSegment_union_negativeHalfDisk
      (complexUnitSphere_norm left) (complexUnitSphere_norm right)
      (fun values_eq ↦ left_ne_right (Subtype.ext values_eq))]
    exact diskPoint_mem
  rcases diskPoint_decomposition with ((point_positive | point_chord) | point_negative)
  · left
    left
    rw [data.normalizedInversePlaneChordPositiveSide_eq_image]
    exact ⟨diskPoint, point_positive, inverse_eq⟩
  · left
    right
    rw [data.range_normalizedInversePlaneCollisionChordLoopMap left right left_ne_right
      endpoints_eq]
    rw [openSegment_eq_image_lineMap] at point_chord
    obtain ⟨parameterValue, parameter_mem, line_eq⟩ := point_chord
    let parameter : unitInterval := ⟨parameterValue, parameter_mem.1.le, parameter_mem.2.le⟩
    have parameter_ne_zero : parameter ≠ 0 := by
      rw [← unitInterval.pos_iff_ne_zero]
      exact parameter_mem.1
    have parameter_ne_one : parameter ≠ 1 := by
      rw [← unitInterval.lt_one_iff_ne_one]
      exact parameter_mem.2
    refine ⟨parameter, ?_⟩
    rw [data.normalizedInversePlaneChordPath_apply_of_interior left_ne_right parameter
      parameter_ne_zero parameter_ne_one]
    have chord_eq : (complexClosedUnitDiskChord left right parameter : ℂ) = diskPoint := by
      rw [coe_complexClosedUnitDiskChord]
      exact line_eq
    rw [chord_eq]
    exact inverse_eq
  · right
    rw [data.normalizedInversePlaneChordNegativeSide_eq_image]
    exact ⟨diskPoint, point_negative, inverse_eq⟩

theorem normalizedInversePlaneChordPositiveSide_loopSide_dichotomy
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains)
    (left right : Metric.sphere (0 : ℂ) 1) (left_ne_right : left ≠ right)
    (endpoints_eq : data.normalizedInversePlaneBoundaryMap left =
      data.normalizedInversePlaneBoundaryMap right) :
    let loopDomains := data.normalizedInversePlaneCollisionChordJordanDomainData left right
      left_ne_right endpoints_eq
    data.normalizedInversePlaneChordPositiveSide left right ⊆ loopDomains.inside ∨
      data.normalizedInversePlaneChordPositiveSide left right ⊆ loopDomains.outside := by
  let loopDomains := data.normalizedInversePlaneCollisionChordJordanDomainData left right
    left_ne_right endpoints_eq
  have side_disjoint_loop : Disjoint (data.normalizedInversePlaneChordPositiveSide left right)
      (Set.range (data.normalizedInversePlaneCollisionChordLoopMap left right left_ne_right
        endpoints_eq)) := by
    rw [data.range_normalizedInversePlaneCollisionChordLoopMap left right left_ne_right
      endpoints_eq]
    exact data.normalizedInversePlaneChordPositiveSide_disjoint_chordPath left_ne_right
  have side_cover : data.normalizedInversePlaneChordPositiveSide left right ⊆
      loopDomains.inside ∪ loopDomains.outside := by
    rw [← loopDomains.complement_eq]
    intro point point_mem point_loop
    exact Set.disjoint_left.mp side_disjoint_loop point_mem point_loop
  exact IsPreconnected.subset_or_subset loopDomains.inside_isOpen loopDomains.outside_isOpen
    loopDomains.inside_outside_disjoint side_cover
    (data.normalizedInversePlaneChordPositiveSide_isConnected left_ne_right).isPreconnected

theorem normalizedInversePlaneChordNegativeSide_loopSide_dichotomy
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains)
    (left right : Metric.sphere (0 : ℂ) 1) (left_ne_right : left ≠ right)
    (endpoints_eq : data.normalizedInversePlaneBoundaryMap left =
      data.normalizedInversePlaneBoundaryMap right) :
    let loopDomains := data.normalizedInversePlaneCollisionChordJordanDomainData left right
      left_ne_right endpoints_eq
    data.normalizedInversePlaneChordNegativeSide left right ⊆ loopDomains.inside ∨
      data.normalizedInversePlaneChordNegativeSide left right ⊆ loopDomains.outside := by
  let loopDomains := data.normalizedInversePlaneCollisionChordJordanDomainData left right
    left_ne_right endpoints_eq
  have side_disjoint_loop : Disjoint (data.normalizedInversePlaneChordNegativeSide left right)
      (Set.range (data.normalizedInversePlaneCollisionChordLoopMap left right left_ne_right
        endpoints_eq)) := by
    rw [data.range_normalizedInversePlaneCollisionChordLoopMap left right left_ne_right
      endpoints_eq]
    exact data.normalizedInversePlaneChordNegativeSide_disjoint_chordPath left_ne_right
  have side_cover : data.normalizedInversePlaneChordNegativeSide left right ⊆
      loopDomains.inside ∪ loopDomains.outside := by
    rw [← loopDomains.complement_eq]
    intro point point_mem point_loop
    exact Set.disjoint_left.mp side_disjoint_loop point_mem point_loop
  exact IsPreconnected.subset_or_subset loopDomains.inside_isOpen loopDomains.outside_isOpen
    loopDomains.inside_outside_disjoint side_cover
    (data.normalizedInversePlaneChordNegativeSide_isConnected left_ne_right).isPreconnected

theorem collisionChordSide_eq_loopInside_of_subset
    {loopMap : UnitSphere → Plane} (loopDomains : JordanDomainData loopMap)
    {side other : Set Plane} (side_isOpen : IsOpen side) (other_isOpen : IsOpen other)
    (sides_disjoint : Disjoint side other)
    (inside_cover : loopDomains.inside ⊆ side ∪ other)
    (side_nonempty : side.Nonempty) (side_subset : side ⊆ loopDomains.inside) :
    side = loopDomains.inside := by
  apply Set.Subset.antisymm side_subset
  exact loopDomains.inside_isConnected.isPreconnected.subset_left_of_subset_union
    side_isOpen other_isOpen sides_disjoint inside_cover
    ⟨Classical.choose side_nonempty, side_subset side_nonempty.choose_spec,
      side_nonempty.choose_spec⟩

theorem normalizedInversePlaneChordSides_loopInside_alternative
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains)
    (left right : Metric.sphere (0 : ℂ) 1) (left_ne_right : left ≠ right)
    (endpoints_eq : data.normalizedInversePlaneBoundaryMap left =
      data.normalizedInversePlaneBoundaryMap right) :
    let loopDomains := data.normalizedInversePlaneCollisionChordJordanDomainData left right
      left_ne_right endpoints_eq
    (data.normalizedInversePlaneChordPositiveSide left right = loopDomains.inside ∧
        data.normalizedInversePlaneChordNegativeSide left right ⊆ loopDomains.outside) ∨
      (data.normalizedInversePlaneChordNegativeSide left right = loopDomains.inside ∧
        data.normalizedInversePlaneChordPositiveSide left right ⊆ loopDomains.outside) := by
  let loopMap := data.normalizedInversePlaneCollisionChordLoopMap left right left_ne_right
    endpoints_eq
  let loopDomains := data.normalizedInversePlaneCollisionChordJordanDomainData left right
    left_ne_right endpoints_eq
  let positiveSide := data.normalizedInversePlaneChordPositiveSide left right
  let negativeSide := data.normalizedInversePlaneChordNegativeSide left right
  have inside_cover : loopDomains.inside ⊆ positiveSide ∪ negativeSide := by
    intro point point_inside
    have point_originalInside :=
      data.normalizedInversePlaneCollisionChordLoopInside_subset_originalInside left right
        left_ne_right endpoints_eq point_inside
    have point_cover := data.originalInside_subset_collisionChordSides_union_loop left right
      left_ne_right endpoints_eq point_originalInside
    rcases point_cover with ((point_positive | point_loop) | point_negative)
    · exact Or.inl point_positive
    · exact (loopDomains.inside_subset_complement point_inside point_loop).elim
    · exact Or.inr point_negative
  have sides_disjoint : Disjoint positiveSide negativeSide :=
    data.normalizedInversePlaneChordSides_disjoint left right
  rcases data.normalizedInversePlaneChordPositiveSide_loopSide_dichotomy left right
      left_ne_right endpoints_eq with positive_inside | positive_outside
  · have positive_eq_inside : positiveSide = loopDomains.inside :=
      collisionChordSide_eq_loopInside_of_subset loopDomains
        (data.normalizedInversePlaneChordPositiveSide_isOpen left right)
        (data.normalizedInversePlaneChordNegativeSide_isOpen left right)
        sides_disjoint inside_cover
        (data.normalizedInversePlaneChordPositiveSide_nonempty left_ne_right) positive_inside
    have negative_outside : negativeSide ⊆ loopDomains.outside := by
      rcases data.normalizedInversePlaneChordNegativeSide_loopSide_dichotomy left right
          left_ne_right endpoints_eq with negative_inside | negative_outside
      · obtain ⟨point, point_negative⟩ :=
          data.normalizedInversePlaneChordNegativeSide_nonempty left_ne_right
        have point_positive : point ∈ positiveSide := positive_eq_inside.symm ▸
          negative_inside point_negative
        exact (Set.disjoint_left.mp sides_disjoint point_positive point_negative).elim
      · exact negative_outside
    exact Or.inl ⟨positive_eq_inside, negative_outside⟩
  · rcases data.normalizedInversePlaneChordNegativeSide_loopSide_dichotomy left right
        left_ne_right endpoints_eq with negative_inside | negative_outside
    · have negative_eq_inside : negativeSide = loopDomains.inside :=
        collisionChordSide_eq_loopInside_of_subset loopDomains
          (data.normalizedInversePlaneChordNegativeSide_isOpen left right)
          (data.normalizedInversePlaneChordPositiveSide_isOpen left right)
          sides_disjoint.symm (by simpa only [union_comm] using inside_cover)
          (data.normalizedInversePlaneChordNegativeSide_nonempty left_ne_right) negative_inside
      exact Or.inr ⟨negative_eq_inside, positive_outside⟩
    · obtain ⟨point, point_inside⟩ := loopDomains.inside_nonempty
      rcases inside_cover point_inside with point_positive | point_negative
      · exact (Set.disjoint_left.mp loopDomains.inside_outside_disjoint point_inside
          (positive_outside point_positive)).elim
      · exact (Set.disjoint_left.mp loopDomains.inside_outside_disjoint point_inside
          (negative_outside point_negative)).elim

end JordanInsideRiemannData

end

end Submission
