import Submission.ProductionMorseSaddleCenterFrameClass
import Submission.ProductionMorseSaddleChartCircleBand

/-!
# The Gram–Schmidt frame around a saddle chart circle has stable class one

`ProductionMorseSaddleCenterFrameClass` computed the `r → 0` limit of the
frame along a saddle chart circle and found the reflected full turn
`twistMat a ((-σ) θ)`.  This file transports that computation to an actual
positive radius and identifies the result with the canonical ambient
Gram–Schmidt frame `regularZeroFrame`, i.e. with
`EmbeddedShrink.chartCircleFrameClass` of
`ProductionMorseSaddleChartCircleBand`.  The conclusion,
`ProductionMorseSaddleChartCircleFrameClassOne a`, is the **local `SO(2)`
ledger of the saddle band**.

The route is the one of `ProductionMorseDefiniteFrameClass`, and every step
of it which does not mention the Morse index is reused verbatim:

* the desingularized ambient frame `signedCenterRescaledActedRows` — the raw
  slice frame acted on by the adapted output block, with its last normal row
  divided by the radius — together with `signedCenterRescaledActedLoop`,
  `definiteCircleRawLoop` and the three `loopClassZ2` congruences for left
  `SO` multiplication, right constant multiplication and last-row scaling;

* the continuity inputs `continuous_centerParamCircle`,
  `continuous_centerTransverseNormalAt_radius`,
  `continuous_centerNormalRow_radius` and the local `C¹` ball
  `exists_param_contDiffOn_ball_one`;

* the compactness lemma `eventually_uniform_det_pos_of_continuousAt` and the
  straight-segment criterion `matrixSegment_det_pos_of_succ_rows_eq`;

* the radius invariance `EmbeddedShrink.loopClassZ2_definiteCircle_radius_congr`,
  whose annulus homotopy `EmbeddedShrink.definiteCircleRadiusHomotopy` never
  mentions the index either.

Only the *tangent row* is saddle-specific.  `saddleUnitTangent r θ` is the
chart differential applied to `definiteCircleTangentParam 1 (-θ)`, the
direction `(sin θ, cos θ)` of the hyperbola through the chart point, in place
of the definite `(-sin θ, cos θ)`.  Since the succ-rows of the rescaled
family agree with the acted ambient frame either way
(`saddleRescaledRadiusRows_succ_eq_signedActed`), the segment criterion
transports the class across the tangent row, and the answer is the reflected
turn of the center limit — odd, hence stable class `1`.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000

noncomputable section

open Set Function Metric Filter InnerProductSpace Matrix
open scoped RealInnerProductSpace ContDiff Topology unitInterval

namespace Submission

namespace StandardMorseEventAt

open ExactFiniteMorseJetInstallation

variable {a : ℕ}
variable {C : FramedLevelCobordism (a + 2)}
variable {center : EuclideanSpace ℝ (Fin (a + 4))}
variable {M : StandardMorseEventAt C center}

/-! ## The reflected transported unit tangent -/

/-- The chart differential in the direction of the *hyperbola* through the
chart point of angle `theta`, namely `(sin θ, cos θ)`.  This is the definite
`definiteUnitTangent` with the angle reflected. -/
def saddleUnitTangent (M : StandardMorseEventAt C center) (r theta : ℝ) :
    EuclideanSpace ℝ (Fin (a + 3)) :=
  M.centerSpatialTangent (definiteCircleParam r theta)
    (definiteCircleTangentParam 1 (-theta))

@[simp] theorem saddleUnitTangent_zero
    (M : StandardMorseEventAt C center) (theta : ℝ) :
    M.saddleUnitTangent 0 theta = M.centerUnitTangent (-theta) := by
  simp [saddleUnitTangent, centerUnitTangent, definiteCircleParam,
    pairToMorseParam]

theorem continuousAt_saddleUnitTangent_zero
    (M : StandardMorseEventAt C center) (theta₀ : ℝ) :
    ContinuousAt (fun q : ℝ × ℝ => M.saddleUnitTangent q.1 q.2)
      (0, theta₀) := by
  have hparam : Continuous (fun q : ℝ × ℝ =>
      definiteCircleParam q.1 q.2) := by
    unfold definiteCircleParam pairToMorseParam
    fun_prop
  have htangent : Continuous (fun q : ℝ × ℝ =>
      definiteCircleTangentParam 1 (-q.2)) := by
    unfold definiteCircleTangentParam pairToMorseParam
    fun_prop
  have hparam0 : definiteCircleParam (0 : ℝ) theta₀ = 0 := by
    ext i
    fin_cases i <;> simp [definiteCircleParam, pairToMorseParam]
  have hD : ContinuousAt (fun q : ℝ × ℝ =>
      fderiv ℝ M.param (definiteCircleParam q.1 q.2)) (0, theta₀) :=
    M.param_smooth.continuousAt_fderiv (by simp) |>.comp_of_eq
      hparam.continuousAt hparam0
  exact continuous_spacePart.continuousAt.comp
    (hD.clm_apply htangent.continuousAt)

theorem saddleUnitTangent_two_pi
    (M : StandardMorseEventAt C center) (r : ℝ) :
    M.saddleUnitTangent r (2 * Real.pi) = M.saddleUnitTangent r 0 := by
  have hp : definiteCircleParam r (2 * Real.pi) =
      definiteCircleParam r 0 := by
    ext i
    fin_cases i <;>
      simp [definiteCircleParam, pairToMorseParam,
        Real.cos_two_pi, Real.sin_two_pi]
  have ht : definiteCircleTangentParam 1 (-(2 * Real.pi)) =
      definiteCircleTangentParam 1 (-0) := by
    ext i
    fin_cases i <;>
      simp [definiteCircleTangentParam, pairToMorseParam,
        Real.cos_two_pi, Real.sin_two_pi]
  simp only [saddleUnitTangent]
  rw [hp, ht]

theorem continuous_saddleUnitTangent_radius_of_contDiffOn
    (M : StandardMorseEventAt C center) {rho r : ℝ}
    (hC1 : ContDiffOn ℝ 1 M.param (ball (0 : EuclideanSpace ℝ (Fin 2)) rho))
    (hr : 0 ≤ r) (hrrho : r < rho) :
    Continuous fun theta : ℝ => M.saddleUnitTangent r theta := by
  have hp : Continuous fun theta : ℝ => definiteCircleParam r theta := by
    unfold definiteCircleParam pairToMorseParam
    fun_prop
  have hpmem : ∀ theta : ℝ,
      definiteCircleParam r theta ∈
        ball (0 : EuclideanSpace ℝ (Fin 2)) rho := by
    intro theta
    rw [mem_ball, dist_zero_right, norm_definiteCircleParam hr]
    exact hrrho
  have hD : Continuous fun theta : ℝ =>
      fderiv ℝ M.param (definiteCircleParam r theta) :=
    ContinuousOn.comp_continuous
      (hC1.continuousOn_fderiv_of_isOpen isOpen_ball (by simp))
      hp hpmem
  have ht : Continuous fun theta : ℝ =>
      definiteCircleTangentParam 1 (-theta) := by
    unfold definiteCircleTangentParam pairToMorseParam
    fun_prop
  exact continuous_spacePart.comp (hD.clm_apply ht)

/-! ## The rescaled positive-radius saddle family -/

def saddleRescaledRadiusRows (M : StandardMorseEventAt C center)
    (r theta : ℝ) : Fin (a + 3) → EuclideanSpace ℝ (Fin (a + 3)) :=
  centerRowsWith (M.centerTransverseNormalAt r theta)
    (M.saddleCenterActualOrientationSign • M.saddleUnitTangent r theta)
    (‖M.centerCokernelVector‖⁻¹ •
      (nonzeroOrientationSign M.centerMinimumPairingScalar •
        M.centerNormalRow r theta))

def saddleRescaledRadiusMatrix (M : StandardMorseEventAt C center)
    (r theta : ℝ) : Matrix (Fin (a + 3)) (Fin (a + 3)) ℝ :=
  rowsMatrix (M.saddleRescaledRadiusRows r theta)

@[simp] theorem saddleRescaledRadiusMatrix_zero
    (M : StandardMorseEventAt C center) (theta : ℝ) :
    M.saddleRescaledRadiusMatrix 0 theta =
      M.saddleCenterActualLimitMatrix theta := by
  have htrans : M.centerTransverseNormalAt 0 theta =
      M.centerTransverseNormal := by
    funext i
    exact M.centerTransverseNormalAt_zero theta i
  rw [saddleRescaledRadiusMatrix, saddleRescaledRadiusRows, htrans]
  simp [saddleCenterActualLimitMatrix, saddleCenterActualLimitRows,
    centerMinimumUnitNormalLast]

def saddleRescaledNormalizedMatrix
    (T : M.CenterImmersion) (hindex : M.index = .saddle)
    (r theta : ℝ) : Matrix (Fin (a + 3)) (Fin (a + 3)) ℝ :=
  M.saddleRescaledRadiusMatrix r theta *
    (↑(saddleCenterActualRadialBaseUnit T hindex)⁻¹ :
      Matrix (Fin (a + 3)) (Fin (a + 3)) ℝ)

@[simp] theorem saddleRescaledNormalizedMatrix_zero
    (T : M.CenterImmersion) (hindex : M.index = .saddle) (theta : ℝ) :
    saddleRescaledNormalizedMatrix T hindex 0 theta =
      saddleCenterActualNormalizedMatrix T hindex 0 theta := by
  simp [saddleRescaledNormalizedMatrix, saddleCenterActualNormalizedMatrix]

theorem continuousAt_saddleRescaledNormalizedMatrix_zero
    (T : M.CenterImmersion) (hindex : M.index = .saddle) (theta₀ : ℝ) :
    ContinuousAt (fun q : ℝ × ℝ =>
      saddleRescaledNormalizedMatrix T hindex q.1 q.2) (0, theta₀) := by
  apply ContinuousAt.mul
  · let f : (ℝ × ℝ) → Fin (a + 3) → Fin (a + 3) → ℝ :=
      fun q i j => WithLp.ofLp (M.saddleRescaledRadiusRows q.1 q.2 i) j
    have hf : ContinuousAt f (0, theta₀) := by
      apply continuousAt_pi.mpr
      intro i
      apply continuousAt_pi.mpr
      intro j
      have hrow : ContinuousAt (fun q : ℝ × ℝ =>
          M.saddleRescaledRadiusRows q.1 q.2 i) (0, theta₀) := by
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
        · exact ((continuous_const : Continuous fun _ : ℝ × ℝ =>
            M.saddleCenterActualOrientationSign).continuousAt.smul
              (M.continuousAt_saddleUnitTangent_zero theta₀))
        · induction i using Fin.lastCases with
          | last =>
              have hn : ContinuousAt (fun q : ℝ × ℝ =>
                  (‖M.centerCokernelVector‖⁻¹ *
                    nonzeroOrientationSign M.centerMinimumPairingScalar) •
                      M.centerNormalRow q.1 q.2) (0, theta₀) :=
                (M.continuousAt_centerNormalRow_zero theta₀).const_smul
                  (‖M.centerCokernelVector‖⁻¹ *
                    nonzeroOrientationSign M.centerMinimumPairingScalar)
              simpa [saddleRescaledRadiusRows, centerRowsWith,
                smul_smul] using hn
          | cast i =>
              simpa [saddleRescaledRadiusRows, centerRowsWith] using
                M.continuousAt_centerTransverseNormalAt_zero theta₀ i
      exact (EuclideanSpace.proj j).continuous.continuousAt.comp hrow
    have hOf : Continuous
        (Matrix.of : (Fin (a + 3) → Fin (a + 3) → ℝ) →
          Matrix (Fin (a + 3)) (Fin (a + 3)) ℝ) := by
      rw [continuous_matrixOf]
      exact continuous_id
    simpa [saddleRescaledRadiusMatrix, rowsMatrix, f,
      Function.comp_def] using hOf.continuousAt.comp hf
  · exact continuousAt_const

theorem saddleRescaledNormalizedMatrix_two_pi
    (T : M.CenterImmersion) (hindex : M.index = .saddle) (r : ℝ) :
    saddleRescaledNormalizedMatrix T hindex r (2 * Real.pi) =
      saddleRescaledNormalizedMatrix T hindex r 0 := by
  have htrans : M.centerTransverseNormalAt r (2 * Real.pi) =
      M.centerTransverseNormalAt r 0 := by
    funext i
    exact M.centerTransverseNormalAt_two_pi r i
  unfold saddleRescaledNormalizedMatrix saddleRescaledRadiusMatrix
    saddleRescaledRadiusRows
  rw [htrans, M.saddleUnitTangent_two_pi, M.centerNormalRow_two_pi]

theorem continuous_saddleRescaledNormalizedMatrix_radius
    (T : M.CenterImmersion) (hindex : M.index = .saddle)
    {rho r : ℝ}
    (hC1 : ContDiffOn ℝ 1 M.param (ball (0 : EuclideanSpace ℝ (Fin 2)) rho))
    (hr : 0 < r) (hrrho : r < rho) (hrradius : r < T.radius) :
    Continuous fun theta : ℝ =>
      saddleRescaledNormalizedMatrix T hindex r theta := by
  apply Continuous.mul
  · apply continuous_matrix
    intro i j
    have hrow : Continuous fun theta : ℝ =>
        M.saddleRescaledRadiusRows r theta i := by
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
      · have ht : Continuous fun theta : ℝ =>
            M.saddleCenterActualOrientationSign •
              M.saddleUnitTangent r theta :=
          (continuous_const_smul M.saddleCenterActualOrientationSign).comp
            (M.continuous_saddleUnitTangent_radius_of_contDiffOn
              hC1 hr.le hrrho)
        simpa [saddleRescaledRadiusRows, centerRowsWith] using ht
      · induction i using Fin.lastCases with
        | last =>
            have hn : Continuous fun theta : ℝ =>
                (‖M.centerCokernelVector‖⁻¹ *
                  nonzeroOrientationSign M.centerMinimumPairingScalar) •
                    M.centerNormalRow r theta :=
              (continuous_const_smul
                (‖M.centerCokernelVector‖⁻¹ *
                  nonzeroOrientationSign M.centerMinimumPairingScalar)).comp
                (continuous_centerNormalRow_radius T hr hrradius)
            simpa [saddleRescaledRadiusRows, centerRowsWith,
              smul_smul] using hn
        | cast i =>
            simpa [saddleRescaledRadiusRows, centerRowsWith] using
              continuous_centerTransverseNormalAt_radius T hr.le hrradius i
    exact (EuclideanSpace.proj j).continuous.comp hrow
  · exact continuous_const

def saddleRescaledNormalizedLoopAt
    (T : M.CenterImmersion) (hindex : M.index = .saddle)
    {rho r : ℝ}
    (hC1 : ContDiffOn ℝ 1 M.param (ball (0 : EuclideanSpace ℝ (Fin 2)) rho))
    (hr : 0 < r) (hrrho : r < rho) (hrradius : r < T.radius) :
    C(I, Matrix (Fin (a + 3)) (Fin (a + 3)) ℝ) where
  toFun u := saddleRescaledNormalizedMatrix T hindex r
    (2 * Real.pi * (u : ℝ))
  continuous_toFun :=
    (continuous_saddleRescaledNormalizedMatrix_radius
      T hindex hC1 hr hrrho hrradius).comp
        (continuous_const.mul continuous_subtype_val)

theorem saddleRescaledNormalizedLoopAt_closed
    (T : M.CenterImmersion) (hindex : M.index = .saddle)
    {rho r : ℝ}
    (hC1 : ContDiffOn ℝ 1 M.param (ball (0 : EuclideanSpace ℝ (Fin 2)) rho))
    (hr : 0 < r) (hrrho : r < rho) (hrradius : r < T.radius) :
    saddleRescaledNormalizedLoopAt T hindex hC1 hr hrrho hrradius 0 =
      saddleRescaledNormalizedLoopAt T hindex hC1 hr hrrho hrradius 1 := by
  simpa [saddleRescaledNormalizedLoopAt] using
    (saddleRescaledNormalizedMatrix_two_pi T hindex r).symm

/-! ## A uniformly positive small-radius segment -/

theorem eventually_saddleRescaledNormalized_segment_det_pos
    (T : M.CenterImmersion) (hindex : M.index = .saddle) :
    ∀ᶠ r in nhds (0 : ℝ), ∀ q : I × I,
      0 < (matrixSegment
        (saddleRescaledNormalizedMatrix T hindex r
          (2 * Real.pi * (q.2 : ℝ)))
        (saddleCenterActualNormalizedLoop T hindex q.2) q.1).det := by
  let L : ℝ → I × I → Matrix (Fin (a + 3)) (Fin (a + 3)) ℝ :=
    fun r q => matrixSegment
      (saddleRescaledNormalizedMatrix T hindex r
        (2 * Real.pi * (q.2 : ℝ)))
      (saddleCenterActualNormalizedLoop T hindex q.2) q.1
  have hL : ∀ q ∈ (Set.univ : Set (I × I)),
      ContinuousAt (fun z : ℝ × (I × I) => L z.1 z.2) (0, q) := by
    intro q _
    have hparam : Continuous fun z : ℝ × (I × I) =>
        (z.1, 2 * Real.pi * (z.2.2 : ℝ)) := by
      fun_prop
    have hA0 :=
      continuousAt_saddleRescaledNormalizedMatrix_zero T hindex
        (2 * Real.pi * (q.2 : ℝ))
    have hA : ContinuousAt (fun z : ℝ × (I × I) =>
        saddleRescaledNormalizedMatrix T hindex z.1
          (2 * Real.pi * (z.2.2 : ℝ))) (0, q) := by
      have hmap_eq :
          (fun z : ℝ × (I × I) =>
            (z.1, 2 * Real.pi * (z.2.2 : ℝ))) (0, q) =
            (0, 2 * Real.pi * (q.2 : ℝ)) := rfl
      have hcomp := ContinuousAt.comp_of_eq
        (f := fun z : ℝ × (I × I) =>
          (z.1, 2 * Real.pi * (z.2.2 : ℝ)))
        (g := fun p : ℝ × ℝ =>
          saddleRescaledNormalizedMatrix T hindex p.1 p.2)
        hA0 hparam.continuousAt hmap_eq
      simpa only [Function.comp_def] using hcomp
    have hS : ContinuousAt (fun z : ℝ × (I × I) =>
        saddleCenterActualNormalizedLoop T hindex z.2.2) (0, q) :=
      (saddleCenterActualNormalizedLoop T hindex).continuous.continuousAt.comp
        (continuous_snd.comp continuous_snd).continuousAt
    have hs : ContinuousAt (fun z : ℝ × (I × I) =>
        (z.2.1 : ℝ)) (0, q) :=
      (continuous_subtype_val.comp
        (continuous_fst.comp continuous_snd)).continuousAt
    have hone : ContinuousAt (fun _ : ℝ × (I × I) => (1 : ℝ)) (0, q) :=
      continuousAt_const
    dsimp only [L]
    unfold matrixSegment
    exact ((hone.sub hs).smul hA).add (hs.smul hS)
  have hpos : ∀ q ∈ (Set.univ : Set (I × I)),
      0 < (L 0 q).det := by
    intro q _
    have heq : saddleRescaledNormalizedMatrix T hindex 0
        (2 * Real.pi * (q.2 : ℝ)) =
        saddleCenterActualNormalizedLoop T hindex q.2 := by
      rw [saddleRescaledNormalizedMatrix_zero]
      rfl
    dsimp only [L]
    rw [heq]
    have hseg : matrixSegment
        (saddleCenterActualNormalizedLoop T hindex q.2)
        (saddleCenterActualNormalizedLoop T hindex q.2) q.1 =
        saddleCenterActualNormalizedLoop T hindex q.2 := by
      unfold matrixSegment
      module
    rw [hseg]
    exact saddleCenterActualNormalizedLoop_det_pos T hindex q.2
  change ∀ᶠ r in nhds (0 : ℝ), ∀ q : I × I, 0 < (L r q).det
  simpa only [Set.mem_univ, forall_const] using
    (eventually_uniform_det_pos_of_continuousAt
      isCompact_univ L hL hpos)

theorem exists_pos_radius_saddleRescaledNormalized_segment_det_pos
    (T : M.CenterImmersion) (hindex : M.index = .saddle)
    {rho : ℝ} (hrho : 0 < rho) :
    ∃ r, 0 < r ∧ r < rho ∧ ∀ q : I × I,
      0 < (matrixSegment
        (saddleRescaledNormalizedMatrix T hindex r
          (2 * Real.pi * (q.2 : ℝ)))
        (saddleCenterActualNormalizedLoop T hindex q.2) q.1).det := by
  have hevent := eventually_saddleRescaledNormalized_segment_det_pos T hindex
  obtain ⟨eps, heps, heps_sub⟩ := Metric.mem_nhds_iff.mp hevent
  let r := min (rho / 2) (eps / 2)
  have hr : 0 < r := lt_min (half_pos hrho) (half_pos heps)
  have hrrho : r < rho :=
    (min_le_left (rho / 2) (eps / 2)).trans_lt (half_lt_self hrho)
  have hreps : r < eps :=
    (min_le_right (rho / 2) (eps / 2)).trans_lt (half_lt_self heps)
  refine ⟨r, hr, hrrho, ?_⟩
  apply heps_sub
  simpa [mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hr]
    using hreps

theorem exists_saddleRescaledNormalizedLoop_class_one
    (T : M.EmbeddedShrink) (hindex : M.index = .saddle) :
    ∃ rho : ℝ, ∃ hrho : 0 < rho,
      ∃ hC1 : ContDiffOn ℝ 1 M.param
        (ball (0 : EuclideanSpace ℝ (Fin 2)) rho),
      ∃ r : ℝ, ∃ hr : 0 < r, ∃ hrrho : r < rho,
      ∃ hrradius : r < T.radius,
      ∃ hpos : ∀ u,
        0 < (saddleRescaledNormalizedLoopAt T.toCenterImmersion hindex
          hC1 hr hrrho hrradius u).det,
      loopClassZ2
          (positiveMatrixSOMap
            (saddleRescaledNormalizedLoopAt T.toCenterImmersion hindex
              hC1 hr hrrho hrradius) hpos)
          (positiveMatrixSOMap_closed
            (saddleRescaledNormalizedLoopAt T.toCenterImmersion hindex
              hC1 hr hrrho hrradius) hpos
            (saddleRescaledNormalizedLoopAt_closed T.toCenterImmersion hindex
              hC1 hr hrrho hrradius)) = 1 := by
  obtain ⟨rho, hrho, hC1⟩ := exists_param_contDiffOn_ball_one M
  let T₀ := T.toCenterImmersion
  have hbound : 0 < min T.radius rho := lt_min T.radius_pos hrho
  obtain ⟨r, hr, hrbound, hsegment⟩ :=
    exists_pos_radius_saddleRescaledNormalized_segment_det_pos T₀ hindex hbound
  have hrradius : r < T.radius := hrbound.trans_le (min_le_left _ _)
  have hrrho : r < rho := hrbound.trans_le (min_le_right _ _)
  let A := saddleRescaledNormalizedLoopAt T₀ hindex hC1 hr hrrho hrradius
  have hpos : ∀ u, 0 < (A u).det := by
    intro u
    have h := hsegment (0, u)
    simpa [A, saddleRescaledNormalizedLoopAt] using h
  have hclosed : A 0 = A 1 :=
    saddleRescaledNormalizedLoopAt_closed T₀ hindex hC1 hr hrrho hrradius
  have hsegA : ∀ q : I × I,
      0 < (matrixSegment (A q.2)
        (saddleCenterActualNormalizedLoop T₀ hindex q.2) q.1).det := by
    simpa [A, saddleRescaledNormalizedLoopAt] using hsegment
  refine ⟨rho, hrho, hC1, r, hr, hrrho, hrradius, hpos, ?_⟩
  exact loopClassZ2_positiveMatrixSOMap_eq_one_of_segment_pos
    A (saddleCenterActualNormalizedLoop T₀ hindex)
    hpos (saddleCenterActualNormalizedLoop_det_pos T₀ hindex)
    hclosed (saddleCenterActualNormalizedLoop_closed T₀ hindex)
    (loopClassZ2_saddleCenterActualNormalized_eq_one T₀ hindex) hsegA

/-! ## Comparison with the canonical regular-zero frame -/

/-- Away from the tangent row the rescaled saddle family *is* the acted
ambient frame: exactly as in the definite case, since these rows do not
involve the tangent direction at all. -/
theorem saddleRescaledRadiusRows_succ_eq_signedActed
    (M : StandardMorseEventAt C center) {r : ℝ} (hr : 0 < r)
    (theta : ℝ) (i : Fin (a + 2)) :
    M.saddleRescaledRadiusRows r theta i.succ =
      M.signedCenterRescaledActedRows
        (nonzeroOrientationSign M.centerMinimumPairingScalar)
        (nonzeroOrientationSign_eq_one_or_neg_one _)
        r theta i.succ := by
  induction i using Fin.lastCases with
  | last =>
      have hlast : (Fin.last (a + 1)).succ =
          (Fin.last (a + 2) : Fin (a + 3)) := by
        apply Fin.ext
        simp
      rw [hlast]
      rw [M.signedCenterRescaledActedRows_last
        (nonzeroOrientationSign M.centerMinimumPairingScalar)
        (nonzeroOrientationSign_eq_one_or_neg_one _) hr.ne' theta]
      simp [saddleRescaledRadiusRows, centerRowsWith]
  | cast i =>
      rw [M.signedCenterRescaledActedRows_transverse
        (nonzeroOrientationSign M.centerMinimumPairingScalar)
        (nonzeroOrientationSign_eq_one_or_neg_one _) r theta i]
      simp [saddleRescaledRadiusRows, centerRowsWith]

def saddleRescaledRadiusLoopAt
    (T : M.CenterImmersion) (hindex : M.index = .saddle)
    {rho r : ℝ}
    (hC1 : ContDiffOn ℝ 1 M.param (ball (0 : EuclideanSpace ℝ (Fin 2)) rho))
    (hr : 0 < r) (hrrho : r < rho) (hrradius : r < T.radius) :
    C(I, Matrix (Fin (a + 3)) (Fin (a + 3)) ℝ) :=
  matrixMulRightConst
    (saddleRescaledNormalizedLoopAt T hindex hC1 hr hrrho hrradius)
    (saddleCenterActualRadialBaseUnit T hindex :
      Matrix (Fin (a + 3)) (Fin (a + 3)) ℝ)

@[simp] theorem saddleRescaledRadiusLoopAt_apply
    (T : M.CenterImmersion) (hindex : M.index = .saddle)
    {rho r : ℝ}
    (hC1 : ContDiffOn ℝ 1 M.param (ball (0 : EuclideanSpace ℝ (Fin 2)) rho))
    (hr : 0 < r) (hrrho : r < rho) (hrradius : r < T.radius) (u : I) :
    saddleRescaledRadiusLoopAt T hindex hC1 hr hrrho hrradius u =
      M.saddleRescaledRadiusMatrix r (2 * Real.pi * (u : ℝ)) := by
  let U := saddleCenterActualRadialBaseUnit T hindex
  change
    (M.saddleRescaledRadiusMatrix r (2 * Real.pi * (u : ℝ)) *
        (↑U⁻¹ : Matrix (Fin (a + 3)) (Fin (a + 3)) ℝ)) *
      (↑U : Matrix (Fin (a + 3)) (Fin (a + 3)) ℝ) =
    M.saddleRescaledRadiusMatrix r (2 * Real.pi * (u : ℝ))
  rw [Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel,
    Units.val_one, mul_one]

theorem saddleCenterActualRadialBaseUnit_det_pos
    (T : M.CenterImmersion) (hindex : M.index = .saddle) :
    0 < ((saddleCenterActualRadialBaseUnit T hindex :
      Matrix (Fin (a + 3)) (Fin (a + 3)) ℝ)).det := by
  rw [coe_saddleCenterActualRadialBaseUnit]
  exact det_saddleCenterActualNormalRadialMatrix_pos T hindex 1 0

theorem exists_saddleCircleRawLoop_class_one
    (T : M.EmbeddedShrink) (hindex : M.index = .saddle) :
    ∃ r : ℝ, ∃ hr : 0 < r, ∃ hrradius : r < T.radius,
      loopClassZ2
          (positiveMatrixSOMap (definiteCircleRawLoop T r hr hrradius)
            (definiteCircleRawLoop_det_pos T r hr hrradius))
          (positiveMatrixSOMap_closed (definiteCircleRawLoop T r hr hrradius)
            (definiteCircleRawLoop_det_pos T r hr hrradius)
            (definiteCircleRawLoop_closed T r hr hrradius)) = 1 := by
  obtain ⟨rho, hrho, hC1, r, hr, hrrho, hrradius, hNpos, hNclass⟩ :=
    exists_saddleRescaledNormalizedLoop_class_one T hindex
  let T₀ := T.toCenterImmersion
  let N := saddleRescaledNormalizedLoopAt T₀ hindex hC1 hr hrrho hrradius
  let U := saddleCenterActualRadialBaseUnit T₀ hindex
  let R := saddleRescaledRadiusLoopAt T₀ hindex hC1 hr hrrho hrradius
  let sigma := nonzeroOrientationSign M.centerMinimumPairingScalar
  let hsigma : sigma = 1 ∨ sigma = -1 :=
    nonzeroOrientationSign_eq_one_or_neg_one _
  let A := signedCenterRescaledActedLoop T sigma hsigma r hr hrradius
  let Z := definiteCircleRawLoop T r hr hrradius
  have hNclosed : N 0 = N 1 :=
    saddleRescaledNormalizedLoopAt_closed T₀ hindex hC1 hr hrrho hrradius
  have hUpos : 0 < ((U : Matrix (Fin (a + 3)) (Fin (a + 3)) ℝ)).det :=
    saddleCenterActualRadialBaseUnit_det_pos T₀ hindex
  have hRpos : ∀ u, 0 < (R u).det :=
    matrixMulRightConst_det_pos N hUpos hNpos
  have hRclosed : R 0 = R 1 :=
    matrixMulRightConst_closed N (U :
      Matrix (Fin (a + 3)) (Fin (a + 3)) ℝ) hNclosed
  have hRclass : loopClassZ2 (positiveMatrixSOMap R hRpos)
      (positiveMatrixSOMap_closed R hRpos hRclosed) = 1 := by
    have hcongr := loopClassZ2_positiveMatrixSOMap_mulRightConst_congr
      N (U : Matrix (Fin (a + 3)) (Fin (a + 3)) ℝ) hUpos hNpos hNclosed
    exact hcongr.trans hNclass
  have hApos : ∀ u, 0 < (A u).det :=
    signedCenterRescaledActedLoop_det_pos T sigma hsigma r hr hrradius
  have hAclosed : A 0 = A 1 :=
    signedCenterRescaledActedLoop_closed T sigma hsigma r hr hrradius
  have hsegment : ∀ p : I × I,
      0 < (matrixSegment (A p.2) (R p.2) p.1).det := by
    intro p
    apply matrixSegment_det_pos_of_succ_rows_eq
      (A p.2) (R p.2) (hApos p.2) (hRpos p.2) _ p.1
    intro i
    change
      (signedCenterRescaledActedLoop T sigma hsigma r hr hrradius p.2) i.succ =
        (saddleRescaledRadiusLoopAt T₀ hindex hC1 hr hrrho hrradius p.2) i.succ
    calc
      _ = (M.signedCenterRescaledActedMatrix sigma hsigma r
          (2 * Real.pi * (p.2 : ℝ))) i.succ :=
        congrFun (signedCenterRescaledActedLoop_apply
          T sigma hsigma r hr hrradius p.2) i.succ
      _ = (M.saddleRescaledRadiusMatrix r
          (2 * Real.pi * (p.2 : ℝ))) i.succ := by
        ext j
        exact congrArg
          (fun v : EuclideanSpace ℝ (Fin (a + 3)) => WithLp.ofLp v j)
          (M.saddleRescaledRadiusRows_succ_eq_signedActed
            hr (2 * Real.pi * (p.2 : ℝ)) i).symm
      _ = _ := congrFun (saddleRescaledRadiusLoopAt_apply
        T₀ hindex hC1 hr hrrho hrradius p.2).symm i.succ
  have hAclass : loopClassZ2 (positiveMatrixSOMap A hApos)
      (positiveMatrixSOMap_closed A hApos hAclosed) = 1 :=
    loopClassZ2_positiveMatrixSOMap_eq_one_of_segment_pos
      A R hApos hRpos hAclosed hRclosed hRclass hsegment
  have hZpos : ∀ u, 0 < (Z u).det :=
    definiteCircleRawLoop_det_pos T r hr hrradius
  have hZclosed : Z 0 = Z 1 :=
    definiteCircleRawLoop_closed T r hr hrradius
  let O := M.signedCenterOrientationBlock sigma hsigma
  have hleftpos : ∀ u, 0 < (matrixMulLeftSO O Z u).det :=
    matrixMulLeftSO_det_pos O Z hZpos
  have hleftclosed : matrixMulLeftSO O Z 0 = matrixMulLeftSO O Z 1 :=
    matrixMulLeftSO_closed O Z hZclosed
  have hscale := loopClassZ2_positiveMatrixSOMap_scaleLastRow_congr
    (inv_pos.mpr hr) (matrixMulLeftSO O Z) hleftpos hleftclosed
  have hleft := loopClassZ2_positiveMatrixSOMap_mulLeftSO_congr
    O Z hZpos hZclosed
  have hAZ : loopClassZ2 (positiveMatrixSOMap A hApos)
        (positiveMatrixSOMap_closed A hApos hAclosed) =
      loopClassZ2 (positiveMatrixSOMap Z hZpos)
        (positiveMatrixSOMap_closed Z hZpos hZclosed) := by
    simpa [A, Z, O, signedCenterRescaledActedLoop] using hscale.trans hleft
  refine ⟨r, hr, hrradius, ?_⟩
  exact hAZ.symm.trans hAclass

/-! ## The chart circle frame class of a saddle -/

theorem exists_saddleCircleRegularZeroFrame_class_one
    (T : M.EmbeddedShrink) (hindex : M.index = .saddle) :
    ∃ r : ℝ, ∃ hr : 0 < r, ∃ hrradius : r < T.radius,
      let z := T.definiteCircleCurve r hr hrradius
      let hreg : ∀ u, Surjective (spatialDeriv C.G (z u)) := fun _ =>
        M.definiteCircle_spatialDeriv_surjective hr
          (hrradius.trans_le T.radius_le)
      loopClassZ2 (regularZeroFrame C.smooth z hreg)
        (regularZeroFrame_closed C.smooth z hreg
          (T.definiteCircleCurve_closed r hr hrradius)) = 1 := by
  obtain ⟨r, hr, hrradius, hclass⟩ := exists_saddleCircleRawLoop_class_one T hindex
  refine ⟨r, hr, hrradius, ?_⟩
  dsimp only
  let z := T.definiteCircleCurve r hr hrradius
  let hreg : ∀ u, Surjective (spatialDeriv C.G (z u)) := fun _ =>
    M.definiteCircle_spatialDeriv_surjective hr
      (hrradius.trans_le T.radius_le)
  have hzclosed : z 0 = z 1 := T.definiteCircleCurve_closed r hr hrradius
  have hframe := regularZeroFrame_eq_positiveMatrixSOMap_raw C.smooth z hreg
  have hrawclosed := regularZeroRawFrame_closed C.smooth z hreg hzclosed
  have hcongr := loopClassZ2_congr_fun
    (regularZeroFrame_closed C.smooth z hreg hzclosed)
    (positiveMatrixSOMap_closed (regularZeroRawFrame C.smooth z hreg)
      (regularZeroRawFrame_det_pos C.smooth z hreg) hrawclosed)
    hframe
  exact hcongr.trans (by
    simpa [z, hreg, definiteCircleRawLoop] using hclass)

/-- **The local `SO(2)` ledger of a saddle chart.**  The ambient Gram–Schmidt
frame around the circle of *any* positive radius of an embedded saddle chart
has the nontrivial stable class.  The radius is irrelevant by the annulus
homotopy `EmbeddedShrink.definiteCircleRadiusHomotopy`, which stays in the
spatially regular zero surface. -/
theorem EmbeddedShrink.saddleChartCircleFrameClass_eq_one
    (T : M.EmbeddedShrink) (hindex : M.index = .saddle)
    {r : ℝ} (hr : 0 < r) (hrrad : r < T.radius) :
    T.chartCircleFrameClass hr hrrad = 1 := by
  obtain ⟨r₀, hr₀, hrad₀, hsmall⟩ :=
    exists_saddleCircleRegularZeroFrame_class_one T hindex
  have hcongr := T.loopClassZ2_definiteCircle_radius_congr r₀ r hr₀ hr hrad₀ hrrad
  dsimp only at hcongr hsmall
  exact hcongr.symm.trans hsmall

end StandardMorseEventAt

/-- **The saddle chart circle ledger, at family level.**  This discharges the
`SO(2)` half of the saddle band residual: the chart circle input of
`ProductionMorseSaddleChartCircleBand` is a theorem, not a hypothesis. -/
theorem productionMorseSaddleChartCircleFrameClassOne (a : ℕ) :
    ProductionMorseSaddleChartCircleFrameClassOne a := by
  intro C center M T hindex ρ hρ hρrad
  exact T.saddleChartCircleFrameClass_eq_one hindex hρ hρrad

/-- **The saddle band residual, with the ledger discharged.**  Only the
chart-circle *localization* of the band boundary remains. -/
theorem productionMorseSaddleChartSafeFlowConjugateBandInputs_of_chartBandCircle'
    {a : ℕ} (KB : ProductionMorseSaddleChartBandCircleInputs a) :
    ProductionMorseSaddleChartSafeFlowConjugateBandInputs a :=
  productionMorseSaddleChartSafeFlowConjugateBandInputs_of_chartBandCircle
    (productionMorseSaddleChartCircleFrameClassOne a) KB

/-- **Final capstone.**  A pairing family together with the chart-circle
localization of the saddle band supplies the complete production saddle
frontier.  The local `SO(2)` angle ledger is no longer an input. -/
theorem productionMorseSaddleSupplies_of_chartBandCircle
    {a : ℕ} (KA : ProductionMorseSaddlePairingFamily a)
    (KB : ProductionMorseSaddleChartBandCircleInputs a) :
    ProductionMorseSaddleSupplies a :=
  productionMorseSaddleSupplies_of_chartCircleFrameClassOne_of_chartBandCircle
    KA (productionMorseSaddleChartCircleFrameClassOne a) KB

end Submission
