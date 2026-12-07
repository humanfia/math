import Submission.ProductionMorseDefiniteFrameClass

/-!
# The center limit of the Gram–Schmidt frame around a saddle chart circle

`ProductionMorseDefiniteFrameClass` computes, for a *definite* production
Morse event, the limiting frame along the chart circle of radius `r → 0` and
shows that it is a full positive turn of the standard `SO(2)` block, hence
of odd winding and stable class `1`.  This file performs the same
computation at a **saddle**.

## The reflected chart circle

Write `u ↦ M.param u` for the event chart and `(u₀, u₁)` for its Morse
coordinates, so that the ambient time is `tcoord center + morseQuadratic
M.index (u₀, u₁)`.  Along the chart circle `u = (r cos θ, r sin θ)`:

* at a **minimum** the level curve through the chart point is the circle
  itself, its tangent direction is `(-sin θ, cos θ)` — the parameter
  `definiteCircleTangentParam 1 θ` — and the in-surface normal direction is
  the radial one, `(cos θ, sin θ) = definiteCircleParam 1 θ`;

* at a **saddle** the level curve through the chart point is the hyperbola
  `u₀² - u₁² = r² cos 2θ`, whose tangent direction at the chart point is
  `(sin θ, cos θ) = definiteCircleTangentParam 1 (-θ)` and whose in-surface
  normal direction is `(cos θ, -sin θ) = definiteCircleParam 1 (-θ)`.

So the entire saddle center calculation is the *reflected* definite one:
every tangent and radial direction is read at `-θ`, while the normal row —
which is the Hessian applied to the chart position — is still read at `θ`.
That the two fit together is `morseHessianPairing_saddle_reflected_radial`
and `morseHessianPairing_saddle_reflected_tangent`:

  `⟪Hess_saddle (cos θ, sin θ), (cos θ, -sin θ)⟫ = 2`,
  `⟪Hess_saddle (cos θ, sin θ), (sin θ, cos θ)⟫ = 0`,

*independently of `θ`* — exactly the two identities
`inner_centerNormalRow_radial_minimum` and
`inner_centerNormalRow_unitTangent_minimum` supply in the definite case, and
with the same pairing scalar `-(2 · centerTimeNormalCoefficient)`.  (Reading
the radial direction at `+θ` instead would give `2 cos 2θ`, which vanishes on
the asymptotes: the reflection is what makes the saddle test vector
nondegenerate.)

## The reflected rotation

Consequently `saddleCenterActualNormalRadialMatrix 1 θ` is literally the
definite signed radial matrix `centerSignedRadialMatrix σ (-θ)`, and
`centerSignedRadialMatrix_rotation` turns it into

  `twistMat a (σ · (-θ)) = twistMat a ((-σ) · θ)`.

The saddle chart circle therefore rotates the limiting frame by `-σ` full
turns instead of `+σ`, which is the block-angle sign of
`modelFrameUnit_saddle_circle` (formula (13) at a saddle is `(cos θ, -sin θ)`)
and of `modelFrameUnit_saddle_circle_eq_rotBlock`.  Since `-σ ∈ {1, -1}` is
again odd, `loopClassZ2_saddleCenterActualNormalized_eq_one` gives stable
class `1`, as at a definite event.

Everything index-free in `ProductionMorseDefiniteFrameClass` and
`ProductionMorseDefiniteCenterClass` is reused verbatim: the transverse
normals, the cokernel unit, the normal row and its polar Hadamard extension,
`centerRowsWith`, `tangentOrthogonalRadial`, `twistMat`,
`signedCenterPlaneLoop` and its class.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000

noncomputable section

open Set Function Metric Filter InnerProductSpace Matrix
open scoped RealInnerProductSpace ContDiff Topology unitInterval

namespace Submission

/-! ## The two constant saddle Hessian pairings -/

/-- **The saddle Hessian pairs the chart position with the reflected radial
direction to the constant `2`.**  At the chart point of angle `θ` the
in-surface normal direction of a saddle is `(cos θ, -sin θ)`, and the Hessian
`diag (2, -2)` applied to the chart position `(cos θ, sin θ)` pairs with it to
`2 (cos²θ + sin²θ) = 2`.

Pairing with the *unreflected* radial direction would give `2 cos 2θ`, which
vanishes on the asymptotes; this is precisely why the saddle test vector must
be read at `-θ`. -/
theorem morseHessianPairing_saddle_reflected_radial (theta : ℝ) :
    morseHessianPairing .saddle (definiteCircleParam 1 theta)
        (definiteCircleParam 1 (-theta)) = 2 := by
  have hpy : Real.sin theta ^ 2 + Real.cos theta ^ 2 = 1 :=
    Real.sin_sq_add_cos_sq theta
  simp only [morseHessianPairing, definiteCircleParam,
    pairToMorseParam_apply_zero, pairToMorseParam_apply_one,
    Real.cos_neg, Real.sin_neg]
  nlinarith [hpy]

/-- **The saddle Hessian annihilates the reflected tangent direction.**  The
level curve of a saddle through the chart point of angle `θ` has tangent
direction `(sin θ, cos θ)`, which is orthogonal to the Hessian image of the
chart position. -/
theorem morseHessianPairing_saddle_reflected_tangent (theta : ℝ) :
    morseHessianPairing .saddle (definiteCircleParam 1 theta)
        (definiteCircleTangentParam 1 (-theta)) = 0 := by
  simp only [morseHessianPairing, definiteCircleParam,
    definiteCircleTangentParam, pairToMorseParam_apply_zero,
    pairToMorseParam_apply_one, Real.cos_neg, Real.sin_neg]
  ring

namespace StandardMorseEventAt

open ExactFiniteMorseJetInstallation

variable {a : ℕ}
variable {C : FramedLevelCobordism (a + 2)}
variable {center : EuclideanSpace ℝ (Fin (a + 4))}
variable {M : StandardMorseEventAt C center}

/-! ## The two saddle center pairings -/

/-- The center normal row of a saddle annihilates the reflected tangent
direction: the level curve of the saddle through the chart point. -/
theorem inner_centerNormalRow_saddleTangent
    (T : M.CenterImmersion) (hindex : M.index = .saddle) (theta : ℝ) :
    ⟪M.centerNormalRow 0 theta, M.centerUnitTangent (-theta)⟫_ℝ = 0 := by
  rw [M.centerNormalRow_zero]
  unfold centerUnitTangent
  rw [inner_centerNormalLinearization_centerSpatialTangent_zero T, hindex,
    morseHessianPairing_saddle_reflected_tangent]
  simp

/-- The center normal row of a saddle pairs with the reflected radial
direction to the *same* constant scalar as at a minimum. -/
theorem inner_centerNormalRow_saddleRadial
    (T : M.CenterImmersion) (hindex : M.index = .saddle) (theta : ℝ) :
    ⟪M.centerNormalRow 0 theta, M.centerRadialTangent (-theta)⟫_ℝ =
      M.centerMinimumPairingScalar := by
  rw [M.centerNormalRow_zero]
  unfold centerRadialTangent
  rw [inner_centerNormalLinearization_centerSpatialTangent_zero T, hindex,
    morseHessianPairing_saddle_reflected_radial]
  rfl

/-! ## The saddle radial test vector -/

/-- The saddle test vector at chart angle `theta`: the reflected radial
direction, made orthogonal to the reflected tangent. -/
def saddleCenterRadialTest (M : StandardMorseEventAt C center) (theta : ℝ) :
    EuclideanSpace ℝ (Fin (a + 3)) :=
  tangentOrthogonalRadial (M.centerUnitTangent (-theta))
    (M.centerRadialTangent (-theta))

theorem saddleCenterRadialTest_eq (M : StandardMorseEventAt C center)
    (theta : ℝ) :
    M.saddleCenterRadialTest theta = M.centerMinimumRadialTest (-theta) := rfl

theorem inner_centerTransverseNormal_saddleRadialTest
    (T : M.CenterImmersion) (i : Fin (a + 1)) (theta : ℝ) :
    ⟪M.centerTransverseNormal i, M.saddleCenterRadialTest theta⟫_ℝ = 0 := by
  rw [saddleCenterRadialTest_eq]
  exact inner_centerTransverseNormal_minimumRadialTest T i (-theta)

theorem inner_saddleTangent_saddleRadialTest
    (T : M.CenterImmersion) (theta : ℝ) :
    ⟪M.centerUnitTangent (-theta), M.saddleCenterRadialTest theta⟫_ℝ = 0 := by
  rw [saddleCenterRadialTest_eq]
  exact inner_centerUnitTangent_minimumRadialTest T (-theta)

theorem inner_centerNormalRow_saddleRadialTest
    (T : M.CenterImmersion) (hindex : M.index = .saddle) (theta : ℝ) :
    ⟪M.centerNormalRow 0 theta, M.saddleCenterRadialTest theta⟫_ℝ =
      M.centerMinimumPairingScalar := by
  rw [saddleCenterRadialTest,
    inner_left_tangentOrthogonalRadial_eq _ _ _
      (inner_centerNormalRow_saddleTangent T hindex theta)]
  exact inner_centerNormalRow_saddleRadial T hindex theta

theorem saddleCenterRadialTest_ne_zero
    (T : M.CenterImmersion) (hindex : M.index = .saddle) (theta : ℝ) :
    M.saddleCenterRadialTest theta ≠ 0 := by
  intro hzero
  have hpair := inner_centerNormalRow_saddleRadialTest T hindex theta
  rw [hzero, inner_zero_right] at hpair
  exact M.centerMinimumPairingScalar_ne_zero hpair.symm

theorem inner_saddleRadial_saddleRadialTest_pos
    (T : M.CenterImmersion) (hindex : M.index = .saddle) (theta : ℝ) :
    0 < ⟪M.centerRadialTangent (-theta),
      M.saddleCenterRadialTest theta⟫_ℝ := by
  rw [saddleCenterRadialTest,
    inner_radial_tangentOrthogonalRadial_eq_self _ _
      (centerUnitTangent_ne_zero T (-theta))]
  exact real_inner_self_pos.mpr (saddleCenterRadialTest_ne_zero T hindex theta)

/-! ## The saddle limiting rows -/

/-- The unsigned limiting rows of a saddle chart circle: the reflected
tangent, the transverse normals, and the oriented unit normal row.  Only the
first row differs from the definite case — it is read at `-θ`. -/
def saddleCenterUnsignedUnitRows (M : StandardMorseEventAt C center)
    (theta : ℝ) : Fin (a + 3) → EuclideanSpace ℝ (Fin (a + 3)) :=
  centerRowsWith M.centerTransverseNormal (M.centerUnitTangent (-theta))
    (M.centerMinimumUnitNormalLast theta)

theorem linearIndependent_saddleCenterUnsignedUnitRows
    (T : M.CenterImmersion) (hindex : M.index = .saddle) (theta : ℝ) :
    LinearIndependent ℝ (M.saddleCenterUnsignedUnitRows theta) := by
  apply linearIndependent_centerRowsWith_test
    (test := M.saddleCenterRadialTest theta)
  · exact M.linearIndependent_centerTransverseNormal
  · exact centerUnitTangent_ne_zero T (-theta)
  · exact fun i => inner_centerTransverseNormal_unitTangent_zero T i (-theta)
  · exact fun i => inner_centerTransverseNormal_saddleRadialTest T i theta
  · exact inner_saddleTangent_saddleRadialTest T theta
  · rw [centerMinimumUnitNormalLast, real_inner_smul_left, real_inner_smul_left,
      inner_centerNormalRow_saddleRadialTest T hindex theta]
    refine mul_ne_zero
      (inv_ne_zero (norm_ne_zero_iff.mpr M.centerCokernelVector_ne_zero)) ?_
    exact ne_of_gt (nonzeroOrientationSign_mul_pos
      M.centerMinimumPairingScalar_ne_zero)

def saddleCenterUnsignedUnitMatrix (M : StandardMorseEventAt C center)
    (theta : ℝ) : Matrix (Fin (a + 3)) (Fin (a + 3)) ℝ :=
  rowsMatrix (M.saddleCenterUnsignedUnitRows theta)

theorem det_saddleCenterUnsignedUnitMatrix_ne_zero
    (T : M.CenterImmersion) (hindex : M.index = .saddle) (theta : ℝ) :
    (M.saddleCenterUnsignedUnitMatrix theta).det ≠ 0 := by
  have hrows : LinearIndependent ℝ
      (M.saddleCenterUnsignedUnitMatrix theta).row :=
    (linearIndependent_rowsMatrix_iff
      (M.saddleCenterUnsignedUnitRows theta)).mpr
      (linearIndependent_saddleCenterUnsignedUnitRows T hindex theta)
  rw [Matrix.linearIndependent_rows_iff_isUnit,
    Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero] at hrows
  exact hrows

/-- The unique sign which makes the saddle limiting frame positive at angle
zero. -/
def saddleCenterActualOrientationSign (M : StandardMorseEventAt C center) :
    ℝ :=
  nonzeroOrientationSign (M.saddleCenterUnsignedUnitMatrix 0).det

theorem saddleCenterActualOrientationSign_ne_zero
    (M : StandardMorseEventAt C center) :
    M.saddleCenterActualOrientationSign ≠ 0 :=
  nonzeroOrientationSign_ne_zero _

theorem saddleCenterActualOrientationSign_eq_one_or_neg_one
    (M : StandardMorseEventAt C center) :
    M.saddleCenterActualOrientationSign = 1 ∨
      M.saddleCenterActualOrientationSign = -1 :=
  nonzeroOrientationSign_eq_one_or_neg_one _

theorem neg_saddleCenterActualOrientationSign_eq_one_or_neg_one
    (M : StandardMorseEventAt C center) :
    -M.saddleCenterActualOrientationSign = 1 ∨
      -M.saddleCenterActualOrientationSign = -1 := by
  rcases M.saddleCenterActualOrientationSign_eq_one_or_neg_one with h | h
  · exact Or.inr (by rw [h])
  · exact Or.inl (by rw [h]; norm_num)

def saddleCenterActualLimitRows (M : StandardMorseEventAt C center)
    (theta : ℝ) : Fin (a + 3) → EuclideanSpace ℝ (Fin (a + 3)) :=
  centerRowsWith M.centerTransverseNormal
    (M.saddleCenterActualOrientationSign • M.centerUnitTangent (-theta))
    (M.centerMinimumUnitNormalLast theta)

def saddleCenterActualLimitMatrix (M : StandardMorseEventAt C center)
    (theta : ℝ) : Matrix (Fin (a + 3)) (Fin (a + 3)) ℝ :=
  rowsMatrix (M.saddleCenterActualLimitRows theta)

theorem saddleCenterActualLimitMatrix_eq_updateRow
    (M : StandardMorseEventAt C center) (theta : ℝ) :
    M.saddleCenterActualLimitMatrix theta =
      (M.saddleCenterUnsignedUnitMatrix theta).updateRow 0
        (M.saddleCenterActualOrientationSign •
          (M.saddleCenterUnsignedUnitMatrix theta) 0) := by
  ext i j
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
  · simp [saddleCenterActualLimitMatrix, saddleCenterActualLimitRows,
      saddleCenterUnsignedUnitMatrix, saddleCenterUnsignedUnitRows,
      rowsMatrix, centerRowsWith]
  · simp [saddleCenterActualLimitMatrix, saddleCenterActualLimitRows,
      saddleCenterUnsignedUnitMatrix, saddleCenterUnsignedUnitRows,
      rowsMatrix, centerRowsWith]

theorem det_saddleCenterActualLimitMatrix_zero_pos
    (T : M.CenterImmersion) (hindex : M.index = .saddle) :
    0 < (M.saddleCenterActualLimitMatrix 0).det := by
  rw [M.saddleCenterActualLimitMatrix_eq_updateRow,
    Matrix.det_updateRow_smul, Matrix.updateRow_eq_self]
  exact nonzeroOrientationSign_mul_pos
    (det_saddleCenterUnsignedUnitMatrix_ne_zero T hindex 0)

theorem det_saddleCenterActualLimitMatrix_ne_zero
    (T : M.CenterImmersion) (hindex : M.index = .saddle) (theta : ℝ) :
    (M.saddleCenterActualLimitMatrix theta).det ≠ 0 := by
  rw [M.saddleCenterActualLimitMatrix_eq_updateRow,
    Matrix.det_updateRow_smul, Matrix.updateRow_eq_self]
  exact mul_ne_zero M.saddleCenterActualOrientationSign_ne_zero
    (det_saddleCenterUnsignedUnitMatrix_ne_zero T hindex theta)

theorem continuous_saddleCenterActualLimitMatrix
    (M : StandardMorseEventAt C center) :
    Continuous M.saddleCenterActualLimitMatrix := by
  apply continuous_matrix
  intro i j
  have hrow : Continuous fun theta => M.saddleCenterActualLimitRows theta i := by
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
    · have ht : Continuous fun theta : ℝ =>
          M.saddleCenterActualOrientationSign • M.centerUnitTangent (-theta) := by
        exact (continuous_const : Continuous fun _ : ℝ =>
          M.saddleCenterActualOrientationSign).smul
            (M.continuous_centerUnitTangent.comp continuous_neg)
      simpa [saddleCenterActualLimitRows, centerRowsWith] using ht
    · induction i using Fin.lastCases with
      | last =>
          have hn : Continuous M.centerMinimumUnitNormalLast := by
            unfold centerMinimumUnitNormalLast
            exact (continuous_const : Continuous fun _ : ℝ =>
              ‖M.centerCokernelVector‖⁻¹).smul
                ((continuous_const : Continuous fun _ : ℝ =>
                  nonzeroOrientationSign M.centerMinimumPairingScalar).smul
                    M.continuous_centerNormalRow_zero)
          simpa [saddleCenterActualLimitRows, centerRowsWith] using hn
      | cast i =>
          simpa [saddleCenterActualLimitRows, centerRowsWith] using
            (continuous_const : Continuous fun _ : ℝ =>
              M.centerTransverseNormal i)
  exact (EuclideanSpace.proj j).continuous.comp hrow

theorem det_saddleCenterActualLimitMatrix_pos
    (T : M.CenterImmersion) (hindex : M.index = .saddle) (theta : ℝ) :
    0 < (M.saddleCenterActualLimitMatrix theta).det := by
  let d : I → ℝ := fun u =>
    (M.saddleCenterActualLimitMatrix ((u : ℝ) * theta)).det
  have hd : Continuous d :=
    (M.continuous_saddleCenterActualLimitMatrix.comp
      (continuous_subtype_val.mul continuous_const)).matrix_det
  have hd0 : 0 < d 0 := by
    simpa [d] using det_saddleCenterActualLimitMatrix_zero_pos T hindex
  have hd1ne : d 1 ≠ 0 := by
    simpa [d] using det_saddleCenterActualLimitMatrix_ne_zero T hindex theta
  by_contra hpos
  have hpos' : ¬ 0 < d 1 := by simpa [d] using hpos
  have hd1neg : d 1 < 0 := lt_of_le_of_ne (le_of_not_gt hpos') hd1ne
  have hmem : (0 : ℝ) ∈ Set.Icc (d 1) (d 0) := ⟨hd1neg.le, hd0.le⟩
  obtain ⟨u, hu⟩ := intermediate_value_univ (1 : I) 0 hd hmem
  exact det_saddleCenterActualLimitMatrix_ne_zero T hindex ((u : ℝ) * theta) hu

/-! ## The positive homotopy to the reflected radial endpoint -/

def saddleCenterActualNormalRadialLast (M : StandardMorseEventAt C center)
    (s : I) (theta : ℝ) : EuclideanSpace ℝ (Fin (a + 3)) :=
  (1 - (s : ℝ)) • M.centerMinimumUnitNormalLast theta +
    (s : ℝ) • M.centerRadialTangent (-theta)

def saddleCenterActualNormalRadialRows (M : StandardMorseEventAt C center)
    (s : I) (theta : ℝ) : Fin (a + 3) → EuclideanSpace ℝ (Fin (a + 3)) :=
  centerRowsWith M.centerTransverseNormal
    (M.saddleCenterActualOrientationSign • M.centerUnitTangent (-theta))
    (M.saddleCenterActualNormalRadialLast s theta)

def saddleCenterActualNormalRadialMatrix (M : StandardMorseEventAt C center)
    (s : I) (theta : ℝ) : Matrix (Fin (a + 3)) (Fin (a + 3)) ℝ :=
  rowsMatrix (M.saddleCenterActualNormalRadialRows s theta)

@[simp] theorem saddleCenterActualNormalRadialMatrix_zero
    (M : StandardMorseEventAt C center) (theta : ℝ) :
    M.saddleCenterActualNormalRadialMatrix 0 theta =
      M.saddleCenterActualLimitMatrix theta := by
  simp [saddleCenterActualNormalRadialMatrix,
    saddleCenterActualNormalRadialRows, saddleCenterActualNormalRadialLast,
    saddleCenterActualLimitMatrix, saddleCenterActualLimitRows]

theorem inner_saddleCenterActualNormalRadialLast_test_pos
    (T : M.CenterImmersion) (hindex : M.index = .saddle)
    (s : I) (theta : ℝ) :
    0 < ⟪M.saddleCenterActualNormalRadialLast s theta,
      M.saddleCenterRadialTest theta⟫_ℝ := by
  have hcpos : 0 < ‖M.centerCokernelVector‖⁻¹ :=
    inv_pos.mpr (norm_pos_iff.mpr M.centerCokernelVector_ne_zero)
  have hunit : 0 < ⟪M.centerMinimumUnitNormalLast theta,
      M.saddleCenterRadialTest theta⟫_ℝ := by
    rw [centerMinimumUnitNormalLast, real_inner_smul_left,
      real_inner_smul_left, inner_centerNormalRow_saddleRadialTest T hindex theta]
    exact mul_pos hcpos (nonzeroOrientationSign_mul_pos
      M.centerMinimumPairingScalar_ne_zero)
  have hradial : 0 < ⟪M.centerRadialTangent (-theta),
      M.saddleCenterRadialTest theta⟫_ℝ :=
    inner_saddleRadial_saddleRadialTest_pos T hindex theta
  rw [saddleCenterActualNormalRadialLast, inner_add_left,
    real_inner_smul_left, real_inner_smul_left]
  have hs0 : 0 ≤ (s : ℝ) := s.property.1
  have hs1 : (s : ℝ) ≤ 1 := s.property.2
  by_cases hsone : (s : ℝ) = 1
  · simpa [hsone] using hradial
  exact add_pos_of_pos_of_nonneg
    (mul_pos (sub_pos.mpr (lt_of_le_of_ne hs1 hsone)) hunit)
    (mul_nonneg hs0 hradial.le)

theorem linearIndependent_saddleCenterActualNormalRadialRows
    (T : M.CenterImmersion) (hindex : M.index = .saddle)
    (s : I) (theta : ℝ) :
    LinearIndependent ℝ (M.saddleCenterActualNormalRadialRows s theta) := by
  apply linearIndependent_centerRowsWith_test
    (test := M.saddleCenterRadialTest theta)
  · exact M.linearIndependent_centerTransverseNormal
  · exact smul_ne_zero M.saddleCenterActualOrientationSign_ne_zero
      (centerUnitTangent_ne_zero T (-theta))
  · intro i
    rw [real_inner_smul_right,
      inner_centerTransverseNormal_unitTangent_zero T i (-theta), mul_zero]
  · exact fun i => inner_centerTransverseNormal_saddleRadialTest T i theta
  · rw [real_inner_smul_left, inner_saddleTangent_saddleRadialTest T theta,
      mul_zero]
  · exact ne_of_gt
      (inner_saddleCenterActualNormalRadialLast_test_pos T hindex s theta)

theorem det_saddleCenterActualNormalRadialMatrix_ne_zero
    (T : M.CenterImmersion) (hindex : M.index = .saddle)
    (s : I) (theta : ℝ) :
    (M.saddleCenterActualNormalRadialMatrix s theta).det ≠ 0 := by
  have hrows : LinearIndependent ℝ
      (M.saddleCenterActualNormalRadialMatrix s theta).row :=
    (linearIndependent_rowsMatrix_iff
      (M.saddleCenterActualNormalRadialRows s theta)).mpr
      (linearIndependent_saddleCenterActualNormalRadialRows T hindex s theta)
  rw [Matrix.linearIndependent_rows_iff_isUnit,
    Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero] at hrows
  exact hrows

theorem continuous_saddleCenterActualNormalRadialMatrix
    (M : StandardMorseEventAt C center) :
    Continuous fun q : I × ℝ =>
      M.saddleCenterActualNormalRadialMatrix q.1 q.2 := by
  have ht : Continuous fun q : I × ℝ =>
      M.saddleCenterActualOrientationSign • M.centerUnitTangent (-q.2) :=
    (continuous_const : Continuous fun _ : I × ℝ =>
      M.saddleCenterActualOrientationSign).smul
      (M.continuous_centerUnitTangent.comp (continuous_neg.comp continuous_snd))
  have hl : Continuous fun q : I × ℝ =>
      M.saddleCenterActualNormalRadialLast q.1 q.2 := by
    have hs : Continuous fun q : I × ℝ => (q.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    unfold saddleCenterActualNormalRadialLast centerMinimumUnitNormalLast
    exact ((continuous_const.sub hs).smul
      ((continuous_const : Continuous fun _ : I × ℝ =>
        ‖M.centerCokernelVector‖⁻¹).smul
        ((continuous_const : Continuous fun _ : I × ℝ =>
          nonzeroOrientationSign M.centerMinimumPairingScalar).smul
          (M.continuous_centerNormalRow_zero.comp continuous_snd)))).add
      ((continuous_subtype_val.comp continuous_fst).smul
        (M.continuous_centerRadialTangent.comp
          (continuous_neg.comp continuous_snd)))
  apply continuous_matrix
  intro i j
  have hrow : Continuous fun q : I × ℝ =>
      M.saddleCenterActualNormalRadialRows q.1 q.2 i := by
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
    · simpa [saddleCenterActualNormalRadialRows, centerRowsWith] using ht
    · induction i using Fin.lastCases with
      | last =>
          simpa [saddleCenterActualNormalRadialRows, centerRowsWith] using hl
      | cast i =>
          simpa [saddleCenterActualNormalRadialRows, centerRowsWith] using
            (continuous_const : Continuous fun _ : I × ℝ =>
              M.centerTransverseNormal i)
  exact (EuclideanSpace.proj j).continuous.comp hrow

theorem det_saddleCenterActualNormalRadialMatrix_pos
    (T : M.CenterImmersion) (hindex : M.index = .saddle)
    (s : I) (theta : ℝ) :
    0 < (M.saddleCenterActualNormalRadialMatrix s theta).det := by
  let d : I → ℝ := fun u =>
    (M.saddleCenterActualNormalRadialMatrix u theta).det
  have hd : Continuous d :=
    (M.continuous_saddleCenterActualNormalRadialMatrix.comp
      (continuous_id.prodMk continuous_const)).matrix_det
  have hd0 : 0 < d 0 := by
    simpa [d] using det_saddleCenterActualLimitMatrix_pos T hindex theta
  have hdne : ∀ u, d u ≠ 0 := fun u =>
    det_saddleCenterActualNormalRadialMatrix_ne_zero T hindex u theta
  by_contra hpos
  have hsneg : d s < 0 := lt_of_le_of_ne (le_of_not_gt hpos) (hdne s)
  have hmem : (0 : ℝ) ∈ Set.Icc (d s) (d 0) := ⟨hsneg.le, hd0.le⟩
  obtain ⟨u, hu⟩ := intermediate_value_univ s 0 hd hmem
  exact hdne u hu

/-! ## The reflected rotation of the radial endpoint -/

/-- **The radial endpoint of the saddle center family is the definite signed
radial matrix read at `-θ`.**  This single identity is the whole geometric
content of the saddle: the chart circle drags the limiting frame *backwards*
through the plane. -/
theorem saddleCenterActualNormalRadialMatrix_one
    (M : StandardMorseEventAt C center) (theta : ℝ) :
    M.saddleCenterActualNormalRadialMatrix 1 theta =
      M.centerSignedRadialMatrix M.saddleCenterActualOrientationSign
        (-theta) := by
  simp [saddleCenterActualNormalRadialMatrix,
    saddleCenterActualNormalRadialRows, saddleCenterActualNormalRadialLast,
    centerSignedRadialMatrix, centerSignedRadialRows]

theorem saddleCenterActualNormalRadialMatrix_one_zero
    (M : StandardMorseEventAt C center) :
    M.saddleCenterActualNormalRadialMatrix 1 0 =
      M.centerSignedRadialMatrix M.saddleCenterActualOrientationSign 0 := by
  have h := M.saddleCenterActualNormalRadialMatrix_one 0
  rwa [neg_zero] at h

/-! ## Normalized positive saddle center loops -/

def saddleCenterActualRadialBaseUnit
    (T : M.CenterImmersion) (hindex : M.index = .saddle) :
    (Matrix (Fin (a + 3)) (Fin (a + 3)) ℝ)ˣ :=
  ((Matrix.isUnit_iff_isUnit_det
      (M.saddleCenterActualNormalRadialMatrix 1 0)).mpr
    (isUnit_iff_ne_zero.mpr
      (det_saddleCenterActualNormalRadialMatrix_ne_zero T hindex 1 0))).unit

@[simp] theorem coe_saddleCenterActualRadialBaseUnit
    (T : M.CenterImmersion) (hindex : M.index = .saddle) :
    (saddleCenterActualRadialBaseUnit T hindex :
      Matrix (Fin (a + 3)) (Fin (a + 3)) ℝ) =
      M.saddleCenterActualNormalRadialMatrix 1 0 :=
  ((Matrix.isUnit_iff_isUnit_det
      (M.saddleCenterActualNormalRadialMatrix 1 0)).mpr
    (isUnit_iff_ne_zero.mpr
      (det_saddleCenterActualNormalRadialMatrix_ne_zero T hindex 1 0))).unit_spec

def saddleCenterActualNormalizedMatrix
    (T : M.CenterImmersion) (hindex : M.index = .saddle)
    (s : I) (theta : ℝ) : Matrix (Fin (a + 3)) (Fin (a + 3)) ℝ :=
  M.saddleCenterActualNormalRadialMatrix s theta *
    (↑(saddleCenterActualRadialBaseUnit T hindex)⁻¹ :
      Matrix (Fin (a + 3)) (Fin (a + 3)) ℝ)

/-- **The reflected full turn.**  The radial endpoint of the normalized saddle
center family is the block rotation by `(-σ) θ`: one full turn in the
*opposite* sense to a definite event. -/
theorem saddleCenterActualNormalizedMatrix_one
    (T : M.CenterImmersion) (hindex : M.index = .saddle) (theta : ℝ) :
    saddleCenterActualNormalizedMatrix T hindex 1 theta =
      twistMat a (-M.saddleCenterActualOrientationSign * theta) := by
  rw [saddleCenterActualNormalizedMatrix,
    M.saddleCenterActualNormalRadialMatrix_one,
    M.centerSignedRadialMatrix_rotation _ _
      M.saddleCenterActualOrientationSign_eq_one_or_neg_one,
    show M.saddleCenterActualOrientationSign * -theta =
      -M.saddleCenterActualOrientationSign * theta from by ring,
    ← M.saddleCenterActualNormalRadialMatrix_one_zero,
    ← coe_saddleCenterActualRadialBaseUnit T hindex]
  rw [mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]

theorem continuous_saddleCenterActualNormalizedMatrix
    (T : M.CenterImmersion) (hindex : M.index = .saddle) :
    Continuous fun q : I × ℝ =>
      saddleCenterActualNormalizedMatrix T hindex q.1 q.2 :=
  M.continuous_saddleCenterActualNormalRadialMatrix.matrix_mul continuous_const

theorem det_saddleCenterActualNormalizedMatrix_ne_zero
    (T : M.CenterImmersion) (hindex : M.index = .saddle)
    (s : I) (theta : ℝ) :
    (saddleCenterActualNormalizedMatrix T hindex s theta).det ≠ 0 := by
  rw [saddleCenterActualNormalizedMatrix, Matrix.det_mul]
  apply mul_ne_zero
  · exact det_saddleCenterActualNormalRadialMatrix_ne_zero T hindex s theta
  · have hu : IsUnit
        (↑(saddleCenterActualRadialBaseUnit T hindex)⁻¹ :
          Matrix (Fin (a + 3)) (Fin (a + 3)) ℝ) := Units.isUnit _
    exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hu)

theorem det_saddleCenterActualNormalizedMatrix_pos
    (T : M.CenterImmersion) (hindex : M.index = .saddle)
    (s : I) (theta : ℝ) :
    0 < (saddleCenterActualNormalizedMatrix T hindex s theta).det := by
  let d : I → ℝ := fun u =>
    (saddleCenterActualNormalizedMatrix T hindex u theta).det
  have hd : Continuous d :=
    ((continuous_saddleCenterActualNormalizedMatrix T hindex).comp
      (continuous_id.prodMk continuous_const)).matrix_det
  have hdne : ∀ u, d u ≠ 0 := fun u =>
    det_saddleCenterActualNormalizedMatrix_ne_zero T hindex u theta
  have hd1 : d 1 = 1 := by
    dsimp [d]
    rw [saddleCenterActualNormalizedMatrix_one, StandardBirth.det_twistMat]
  by_contra hpos
  have hsneg : d s < 0 := lt_of_le_of_ne (le_of_not_gt hpos) (hdne s)
  have hmem : (0 : ℝ) ∈ Set.Icc (d s) (d 1) := by
    rw [hd1]
    exact ⟨hsneg.le, by norm_num⟩
  obtain ⟨u, hu⟩ := intermediate_value_univ s 1 hd hmem
  exact hdne u hu

/-! ## Periodicity of the reflected family -/

theorem centerUnitTangent_neg_two_pi (M : StandardMorseEventAt C center) :
    M.centerUnitTangent (-(2 * Real.pi)) = M.centerUnitTangent (-0) := by
  rw [M.centerUnitTangent_rotation, M.centerUnitTangent_rotation]
  simp [Real.cos_two_pi, Real.sin_two_pi]

theorem centerRadialTangent_neg_two_pi (M : StandardMorseEventAt C center) :
    M.centerRadialTangent (-(2 * Real.pi)) = M.centerRadialTangent (-0) := by
  rw [M.centerRadialTangent_rotation, M.centerRadialTangent_rotation]
  simp [Real.cos_two_pi, Real.sin_two_pi]

theorem saddleCenterActualNormalizedMatrix_two_pi
    (T : M.CenterImmersion) (hindex : M.index = .saddle) (s : I) :
    saddleCenterActualNormalizedMatrix T hindex s (2 * Real.pi) =
      saddleCenterActualNormalizedMatrix T hindex s 0 := by
  unfold saddleCenterActualNormalizedMatrix
    saddleCenterActualNormalRadialMatrix
    saddleCenterActualNormalRadialRows
    saddleCenterActualNormalRadialLast centerMinimumUnitNormalLast
  rw [M.centerUnitTangent_neg_two_pi, M.centerNormalRow_zero_two_pi,
    M.centerRadialTangent_neg_two_pi]

/-! ## The saddle center loop and its class -/

def saddleCenterActualNormalizedMatrixMap
    (T : M.CenterImmersion) (hindex : M.index = .saddle) :
    C(I × ℝ, Matrix (Fin (a + 3)) (Fin (a + 3)) ℝ) where
  toFun q := saddleCenterActualNormalizedMatrix T hindex q.1 q.2
  continuous_toFun := continuous_saddleCenterActualNormalizedMatrix T hindex

def saddleCenterActualNormalizedLoop
    (T : M.CenterImmersion) (hindex : M.index = .saddle) :
    C(I, Matrix (Fin (a + 3)) (Fin (a + 3)) ℝ) :=
  (saddleCenterActualNormalizedMatrixMap T hindex).comp definiteCenterLoopParam

theorem saddleCenterActualNormalizedLoop_closed
    (T : M.CenterImmersion) (hindex : M.index = .saddle) :
    saddleCenterActualNormalizedLoop T hindex 0 =
      saddleCenterActualNormalizedLoop T hindex 1 := by
  simpa [saddleCenterActualNormalizedLoop,
    saddleCenterActualNormalizedMatrixMap, definiteCenterLoopParam] using
      (saddleCenterActualNormalizedMatrix_two_pi T hindex 0).symm

theorem saddleCenterActualNormalizedLoop_det_pos
    (T : M.CenterImmersion) (hindex : M.index = .saddle) (u : I) :
    0 < (saddleCenterActualNormalizedLoop T hindex u).det :=
  det_saddleCenterActualNormalizedMatrix_pos T hindex 0
    (2 * Real.pi * (u : ℝ))

theorem saddleCenterActualNormalizedMatrix_one_eq_signedPlane
    (T : M.CenterImmersion) (hindex : M.index = .saddle) (u : I) :
    saddleCenterActualNormalizedMatrix T hindex 1 (2 * Real.pi * (u : ℝ)) =
      signedCenterPlaneMatrixLoop (a := a)
        (-M.saddleCenterActualOrientationSign)
        M.neg_saddleCenterActualOrientationSign_eq_one_or_neg_one u := by
  rw [saddleCenterActualNormalizedMatrix_one]
  rw [show signedCenterPlaneMatrixLoop (a := a)
      (-M.saddleCenterActualOrientationSign)
      M.neg_saddleCenterActualOrientationSign_eq_one_or_neg_one u =
      (signedCenterPlaneLoop (a := a)
        (-M.saddleCenterActualOrientationSign)
        M.neg_saddleCenterActualOrientationSign_eq_one_or_neg_one u :
          Matrix (Fin (a + 3)) (Fin (a + 3)) ℝ) from rfl]
  rw [signedCenterPlaneLoop_coe]
  rfl

def saddleCenterActualMatrixHomotopy
    (T : M.CenterImmersion) (hindex : M.index = .saddle) :
    ContinuousMap.Homotopy
      (saddleCenterActualNormalizedLoop T hindex)
      (signedCenterPlaneMatrixLoop (a := a)
        (-M.saddleCenterActualOrientationSign)
        M.neg_saddleCenterActualOrientationSign_eq_one_or_neg_one) where
  toContinuousMap :=
    (saddleCenterActualNormalizedMatrixMap T hindex).comp
      definiteCenterHomotopyParam
  map_zero_left _u := rfl
  map_one_left u :=
    saddleCenterActualNormalizedMatrix_one_eq_signedPlane T hindex u

@[simp] theorem saddleCenterActualMatrixHomotopy_apply
    (T : M.CenterImmersion) (hindex : M.index = .saddle) (q : I × I) :
    saddleCenterActualMatrixHomotopy T hindex q =
      saddleCenterActualNormalizedMatrix T hindex q.1
        (2 * Real.pi * (q.2 : ℝ)) :=
  rfl

theorem saddleCenterActualMatrixHomotopy_det_pos
    (T : M.CenterImmersion) (hindex : M.index = .saddle) (q : I × I) :
    0 < (saddleCenterActualMatrixHomotopy T hindex q).det :=
  det_saddleCenterActualNormalizedMatrix_pos T hindex q.1
    (2 * Real.pi * (q.2 : ℝ))

theorem saddleCenterActualMatrixHomotopy_closed
    (T : M.CenterImmersion) (hindex : M.index = .saddle) (s : I) :
    saddleCenterActualMatrixHomotopy T hindex (s, 0) =
      saddleCenterActualMatrixHomotopy T hindex (s, 1) := by
  simpa using (saddleCenterActualNormalizedMatrix_two_pi T hindex s).symm

/-- **The saddle center frame loop has the nontrivial stable class.**  The
normalized limiting frame around a saddle chart circle is homotopic, through
positive matrices, to the plane block loop of angle `(-σ)θ`, whose winding
`-σ` is odd. -/
theorem loopClassZ2_saddleCenterActualNormalized_eq_one
    (T : M.CenterImmersion) (hindex : M.index = .saddle) :
    loopClassZ2
        (positiveMatrixSOMap
          (saddleCenterActualNormalizedLoop T hindex)
          (saddleCenterActualNormalizedLoop_det_pos T hindex))
        (positiveMatrixSOMap_closed
          (saddleCenterActualNormalizedLoop T hindex)
          (saddleCenterActualNormalizedLoop_det_pos T hindex)
          (saddleCenterActualNormalizedLoop_closed T hindex)) = 1 := by
  have hclass := loopClassZ2_positiveMatrixHomotopy_congr
    (saddleCenterActualMatrixHomotopy T hindex)
    (saddleCenterActualNormalizedLoop_det_pos T hindex)
    (signedCenterPlaneMatrixLoop_det_pos
      (-M.saddleCenterActualOrientationSign)
      M.neg_saddleCenterActualOrientationSign_eq_one_or_neg_one)
    (saddleCenterActualMatrixHomotopy_det_pos T hindex)
    (saddleCenterActualNormalizedLoop_closed T hindex)
    (signedCenterPlaneMatrixLoop_closed
      (-M.saddleCenterActualOrientationSign)
      M.neg_saddleCenterActualOrientationSign_eq_one_or_neg_one)
    (saddleCenterActualMatrixHomotopy_closed T hindex)
  exact hclass.trans
    (loopClassZ2_positiveMatrixSOMap_signedCenterPlaneMatrixLoop
      (-M.saddleCenterActualOrientationSign)
      M.neg_saddleCenterActualOrientationSign_eq_one_or_neg_one)

end StandardMorseEventAt

end Submission
