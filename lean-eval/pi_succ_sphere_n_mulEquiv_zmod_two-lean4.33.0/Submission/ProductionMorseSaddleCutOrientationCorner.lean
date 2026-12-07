import Submission.ProductionMorseSaddleCutOrientationTools

/-!
# Corner paths and chart kernel pairings

The boundary-circle corner parametrization joining the two hyperbola ends
over one marked critical end, the chart kernel pairing whose sign encodes
the coorientation of the fiber against the chart diagonal, and the explicit
derivative of the lower hyperbola branch.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000

noncomputable section

open Set Function Metric Filter
open scoped RealInnerProductSpace ContDiff Topology unitInterval

namespace Submission

variable {n : ℕ}

/-! ## The corner parametrization -/

/-- The point of the chart boundary circle of radius `ρ` in the quadrant of
the critical label `p`, at quadratic level `ξ`. -/
def saddleCornerParam (p : SaddleBranch × SaddleBranch) (ρ ξ : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  pairToMorseParam (signedBranch p.1 (Real.sqrt ((ρ ^ 2 + ξ) / 2)),
    signedBranch p.2 (Real.sqrt ((ρ ^ 2 - ξ) / 2)))

@[simp] theorem saddleCornerParam_apply_zero
    (p : SaddleBranch × SaddleBranch) (ρ ξ : ℝ) :
    saddleCornerParam p ρ ξ 0 =
      signedBranch p.1 (Real.sqrt ((ρ ^ 2 + ξ) / 2)) := by
  rw [saddleCornerParam, pairToMorseParam_apply_zero]

@[simp] theorem saddleCornerParam_apply_one
    (p : SaddleBranch × SaddleBranch) (ρ ξ : ℝ) :
    saddleCornerParam p ρ ξ 1 =
      signedBranch p.2 (Real.sqrt ((ρ ^ 2 - ξ) / 2)) := by
  rw [saddleCornerParam, pairToMorseParam_apply_one]

theorem saddleCornerParam_quad (p : SaddleBranch × SaddleBranch)
    {ρ ξ : ℝ} (h1 : -(ρ ^ 2) ≤ ξ) (h2 : ξ ≤ ρ ^ 2) :
    morseQuadratic .saddle
      (saddleCornerParam p ρ ξ 0, saddleCornerParam p ρ ξ 1) = ξ := by
  rw [saddleCornerParam_apply_zero, saddleCornerParam_apply_one]
  simp only [morseQuadratic, signedBranch_sq]
  rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
  ring

theorem saddleCornerParam_norm (p : SaddleBranch × SaddleBranch)
    {ρ ξ : ℝ} (hρ : 0 ≤ ρ) (h1 : -(ρ ^ 2) ≤ ξ) (h2 : ξ ≤ ρ ^ 2) :
    ‖saddleCornerParam p ρ ξ‖ = ρ := by
  have hsq : ‖saddleCornerParam p ρ ξ‖ ^ 2 = ρ ^ 2 := by
    rw [saddleCornerParam, norm_pairToMorseParam_sq]
    simp only [signedBranch_sq]
    rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
    ring
  have hn : 0 ≤ ‖saddleCornerParam p ρ ξ‖ := norm_nonneg _
  nlinarith

theorem continuous_signedBranch (b : SaddleBranch) :
    Continuous (signedBranch b) := by
  cases b
  · exact continuous_id
  · exact continuous_neg

theorem continuous_saddleCornerParam (p : SaddleBranch × SaddleBranch)
    (ρ : ℝ) : Continuous (saddleCornerParam p ρ) := by
  unfold saddleCornerParam pairToMorseParam
  apply Continuous.add
  · exact Continuous.smul ((continuous_signedBranch p.1).comp
      (Real.continuous_sqrt.comp (by fun_prop))) continuous_const
  · exact Continuous.smul ((continuous_signedBranch p.2).comp
      (Real.continuous_sqrt.comp (by fun_prop))) continuous_const

theorem saddleCornerParam_first_sign (p : SaddleBranch × SaddleBranch)
    {ρ ξ : ℝ} (h1 : -(ρ ^ 2) < ξ) :
    0 < signedBranch p.1 (saddleCornerParam p ρ ξ 0) := by
  rw [saddleCornerParam_apply_zero]
  have h : 0 < Real.sqrt ((ρ ^ 2 + ξ) / 2) := by
    apply Real.sqrt_pos.mpr
    linarith
  cases hp : p.1 <;> simp [signedBranch] <;> linarith

theorem saddleCornerParam_second_sign (p : SaddleBranch × SaddleBranch)
    {ρ ξ : ℝ} (h2 : ξ < ρ ^ 2) :
    0 < signedBranch p.2 (saddleCornerParam p ρ ξ 1) := by
  rw [saddleCornerParam_apply_one]
  have h : 0 < Real.sqrt ((ρ ^ 2 - ξ) / 2) := by
    apply Real.sqrt_pos.mpr
    linarith
  cases hp : p.2 <;> simp [signedBranch] <;> linarith

theorem saddleCornerParam_ne_zero (p : SaddleBranch × SaddleBranch)
    {ρ ξ : ℝ} (hρ : 0 < ρ) (h1 : -(ρ ^ 2) ≤ ξ) (h2 : ξ ≤ ρ ^ 2) :
    saddleCornerParam p ρ ξ ≠ 0 := by
  intro h
  have hn := saddleCornerParam_norm p hρ.le h1 h2
  rw [h, norm_zero] at hn
  linarith

/-- At the top level the corner parametrization reaches the labelled
positive-slice boundary end. -/
theorem saddleCornerParam_pos_eq (p : SaddleBranch × SaddleBranch)
    {ρ a : ℝ} (ha : a ^ 2 ≤ ρ ^ 2) :
    saddleCornerParam p ρ (a ^ 2) =
      saddlePositiveBoundaryEndParam p.1 p.2 ρ a := by
  rw [saddleCornerParam, saddlePositiveBoundaryEndParam]
  congr 1
  have hbp : signedBranch p.2 (saddleBoundaryParameter ρ a) ^ 2 =
      (ρ ^ 2 - a ^ 2) / 2 := by
    rw [signedBranch_sq]
    exact saddleBoundaryParameter_sq ha
  apply Prod.ext
  · show signedBranch p.1 (Real.sqrt ((ρ ^ 2 + a ^ 2) / 2)) =
      (saddlePositiveArc p.1 a
        (signedBranch p.2 (saddleBoundaryParameter ρ a))).1
    show signedBranch p.1 (Real.sqrt ((ρ ^ 2 + a ^ 2) / 2)) =
      signedBranch p.1 (Real.sqrt (a ^ 2 +
        signedBranch p.2 (saddleBoundaryParameter ρ a) ^ 2))
    rw [hbp]
    congr 2
    ring
  · show signedBranch p.2 (Real.sqrt ((ρ ^ 2 - a ^ 2) / 2)) =
      (saddlePositiveArc p.1 a
        (signedBranch p.2 (saddleBoundaryParameter ρ a))).2
    show signedBranch p.2 (Real.sqrt ((ρ ^ 2 - a ^ 2) / 2)) =
      signedBranch p.2 (saddleBoundaryParameter ρ a)
    rfl

/-- At the bottom level the corner parametrization reaches the transposed
negative-slice boundary end. -/
theorem saddleCornerParam_neg_eq (p : SaddleBranch × SaddleBranch)
    {ρ a : ℝ} (ha : a ^ 2 ≤ ρ ^ 2) :
    saddleCornerParam p ρ (-(a ^ 2)) =
      saddleNegativeBoundaryEndParam p.2 p.1 ρ a := by
  rw [saddleCornerParam, saddleNegativeBoundaryEndParam]
  congr 1
  have hbp : signedBranch p.1 (saddleBoundaryParameter ρ a) ^ 2 =
      (ρ ^ 2 - a ^ 2) / 2 := by
    rw [signedBranch_sq]
    exact saddleBoundaryParameter_sq ha
  apply Prod.ext
  · show signedBranch p.1 (Real.sqrt ((ρ ^ 2 + -(a ^ 2)) / 2)) =
      (saddleNegativeArc p.2 a
        (signedBranch p.1 (saddleBoundaryParameter ρ a))).1
    show signedBranch p.1 (Real.sqrt ((ρ ^ 2 + -(a ^ 2)) / 2)) =
      signedBranch p.1 (saddleBoundaryParameter ρ a)
    rw [saddleBoundaryParameter,
      show (ρ ^ 2 + -(a ^ 2)) / 2 = (ρ ^ 2 - a ^ 2) / 2 by ring]
  · show signedBranch p.2 (Real.sqrt ((ρ ^ 2 - -(a ^ 2)) / 2)) =
      (saddleNegativeArc p.2 a
        (signedBranch p.1 (saddleBoundaryParameter ρ a))).2
    show signedBranch p.2 (Real.sqrt ((ρ ^ 2 - -(a ^ 2)) / 2)) =
      signedBranch p.2 (Real.sqrt (a ^ 2 +
        signedBranch p.1 (saddleBoundaryParameter ρ a) ^ 2))
    rw [hbp]
    congr 2
    ring

/-- At the critical level the corner parametrization is the marked critical
end. -/
theorem saddleCornerParam_zero_eq (p : SaddleBranch × SaddleBranch)
    (ρ : ℝ) :
    saddleCornerParam p ρ 0 = saddleCriticalBoundaryEndParam p ρ := by
  have h := saddleCornerParam_pos_eq p (ρ := ρ) (a := 0)
    (by nlinarith [sq_nonneg ρ])
  rw [saddleCriticalBoundaryEndParam]
  simpa using h

/-! ## The explicit lower-branch derivative -/

/-- Signed branches commute with scalar multiplication. -/
theorem signedBranch_mul (b : SaddleBranch) (x y : ℝ) :
    signedBranch b (x * y) = signedBranch b x * y := by
  cases b <;> simp [signedBranch] <;> ring

/-- The lower hyperbola branch curve, with its derivative expressed through
the chart diagonal tangent. -/
theorem hasDerivAt_saddleNegativeCurve (β : SaddleBranch) {s : ℝ}
    (hs : 0 < s) (y₀ : ℝ) :
    HasDerivAt (fun y => pairToMorseParam (saddleNegativeArc β s y))
      (signedBranch β ((Real.sqrt (s ^ 2 + y₀ ^ 2))⁻¹) •
        saddleChartTangent (pairToMorseParam (saddleNegativeArc β s y₀)))
      y₀ := by
  have hpos : 0 < s ^ 2 + y₀ ^ 2 := by positivity
  have hsq : Real.sqrt (s ^ 2 + y₀ ^ 2) ≠ 0 := by
    apply ne_of_gt
    exact Real.sqrt_pos.mpr hpos
  -- inner curve for the square root
  have hinner : HasDerivAt (fun y : ℝ => s ^ 2 + y ^ 2) (2 * y₀) y₀ := by
    have h := ((hasDerivAt_pow 2 y₀).const_add (s ^ 2))
    simpa using h
  have hsqrt : HasDerivAt (fun y : ℝ => Real.sqrt (s ^ 2 + y ^ 2))
      (1 / (2 * Real.sqrt (s ^ 2 + y₀ ^ 2)) * (2 * y₀)) y₀ := by
    exact (Real.hasDerivAt_sqrt (ne_of_gt hpos)).comp y₀ hinner
  -- the two coordinate curves
  have hfirst : HasDerivAt (fun y : ℝ =>
      y • (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)))
      ((1 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) y₀ :=
    (hasDerivAt_id y₀).smul_const _
  have hsecond : HasDerivAt (fun y : ℝ =>
      signedBranch β (Real.sqrt (s ^ 2 + y ^ 2)) •
        EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
      (signedBranch β (1 / (2 * Real.sqrt (s ^ 2 + y₀ ^ 2)) * (2 * y₀)) •
        EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) y₀ := by
    cases β
    · exact hsqrt.smul_const _
    · have h := (hsqrt.neg).smul_const
        (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
      simpa [signedBranch] using h
  have hsum := hfirst.add hsecond
  have hcurve : ((fun y : ℝ =>
      y • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
        fun y : ℝ => signedBranch β (Real.sqrt (s ^ 2 + y ^ 2)) •
          EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) =
      fun y => pairToMorseParam (saddleNegativeArc β s y) := by
    funext y
    rw [Pi.add_apply, pairToMorseParam]
    rfl
  rw [hcurve] at hsum
  have hDeq : ((1 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      signedBranch β (1 / (2 * Real.sqrt (s ^ 2 + y₀ ^ 2)) * (2 * y₀)) •
        EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) =
      signedBranch β ((Real.sqrt (s ^ 2 + y₀ ^ 2))⁻¹) •
        saddleChartTangent (pairToMorseParam (saddleNegativeArc β s y₀)) := by
    apply euclideanFinTwo_ext
    · have hleft : ((1 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          signedBranch β (1 / (2 * Real.sqrt (s ^ 2 + y₀ ^ 2)) * (2 * y₀)) •
            EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0 = 1 := by
        rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply]
        simp
      have hright : (signedBranch β ((Real.sqrt (s ^ 2 + y₀ ^ 2))⁻¹) •
          saddleChartTangent (pairToMorseParam (saddleNegativeArc β s y₀)))
            0 = signedBranch β ((Real.sqrt (s ^ 2 + y₀ ^ 2))⁻¹) *
              signedBranch β (Real.sqrt (s ^ 2 + y₀ ^ 2)) := by
        rw [PiLp.smul_apply, saddleChartTangent_apply_zero, smul_eq_mul]
        congr 1
        rw [pairToMorseParam_apply_one]
        rfl
      rw [hleft, hright]
      cases β <;> simp [signedBranch] <;> field_simp
    · have hleft : ((1 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          signedBranch β (1 / (2 * Real.sqrt (s ^ 2 + y₀ ^ 2)) * (2 * y₀)) •
            EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1 =
          signedBranch β (1 / (2 * Real.sqrt (s ^ 2 + y₀ ^ 2)) *
            (2 * y₀)) := by
        rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply]
        simp
      have hright : (signedBranch β ((Real.sqrt (s ^ 2 + y₀ ^ 2))⁻¹) •
          saddleChartTangent (pairToMorseParam (saddleNegativeArc β s y₀)))
            1 = signedBranch β ((Real.sqrt (s ^ 2 + y₀ ^ 2))⁻¹) * y₀ := by
        rw [PiLp.smul_apply, saddleChartTangent_apply_one, smul_eq_mul]
        congr 1
        rw [pairToMorseParam_apply_zero]
        rfl
      rw [hleft, hright]
      cases β <;> simp [signedBranch] <;> field_simp <;> try ring
  rw [← hDeq]
  exact hsum

/-! ## Chart-level derivative facts -/

namespace StandardMorseEventAt

variable {C : FramedLevelCobordism n}
variable {center : EuclideanSpace ℝ (Fin (n + 2))}

/-- The full cobordism map annihilates every chart-parameter derivative. -/
theorem fderiv_G_fderiv_param_eq_zero
    (M : StandardMorseEventAt (n := n) C center)
    {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ < M.radius)
    (hCD : ContDiffAt ℝ 1 M.param u) (v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ C.G (M.param u) (fderiv ℝ M.param u v) = 0 := by
  have hPdiff : DifferentiableAt ℝ M.param u :=
    hCD.differentiableAt (by simp)
  have hball : Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) M.radius ∈
      𝓝 u := by
    apply Metric.isOpen_ball.mem_nhds
    simpa [Metric.mem_ball, dist_zero_right] using hu
  have hev : (C.G ∘ M.param) =ᶠ[𝓝 u]
      (fun _ => (0 : EuclideanSpace ℝ (Fin n))) := by
    filter_upwards [hball] with w hw
    exact M.param_fiber w (by
      simpa [Metric.mem_ball, dist_zero_right] using hw)
  have hGdiff : DifferentiableAt ℝ C.G (M.param u) :=
    (C.smooth.differentiable (by simp)).differentiableAt
  have hcomp := fderiv_comp u hGdiff hPdiff
  have hzero : fderiv ℝ (C.G ∘ M.param) u = 0 :=
    (Filter.EventuallyEq.fderiv_eq hev).trans (fderiv_const_apply _)
  have happ : (fderiv ℝ C.G (M.param u)).comp (fderiv ℝ M.param u) = 0 := by
    rw [← hcomp, hzero]
  have h := congrArg (fun L => L v) happ
  simpa using h

/-- The time coordinate of a chart-parameter derivative along a direction
annihilating the local quadratic. -/
theorem tcoord_fderiv_param_eq_zero
    (M : StandardMorseEventAt (n := n) C center)
    (hindex : M.index = .saddle)
    {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ < M.radius)
    (hCD : ContDiffAt ℝ 1 M.param u) {v : EuclideanSpace ℝ (Fin 2)}
    (hv : fderiv ℝ (fun w : EuclideanSpace ℝ (Fin 2) =>
      morseQuadratic .saddle (w 0, w 1)) u v = 0) :
    tcoord (fderiv ℝ M.param u v) = 0 := by
  have hPdiff : DifferentiableAt ℝ M.param u :=
    hCD.differentiableAt (by simp)
  have hball : Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) M.radius ∈
      𝓝 u := by
    apply Metric.isOpen_ball.mem_nhds
    simpa [Metric.mem_ball, dist_zero_right] using hu
  have hev : (fun w => tcoord (M.param w)) =ᶠ[𝓝 u]
      (fun w => tcoord center + morseQuadratic .saddle (w 0, w 1)) := by
    filter_upwards [hball] with w hw
    have h := M.time_model w (by
      simpa [Metric.mem_ball, dist_zero_right] using hw)
    rw [hindex] at h
    exact h
  have hproj : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin (n + 2)) =>
      tcoord z) (EuclideanSpace.proj (Fin.last (n + 1)) (𝕜 := ℝ))
      (M.param u) := by
    have hfun : (fun z : EuclideanSpace ℝ (Fin (n + 2)) => tcoord z) =
        ⇑(EuclideanSpace.proj (Fin.last (n + 1)) (𝕜 := ℝ)) := rfl
    rw [hfun]
    exact (EuclideanSpace.proj (Fin.last (n + 1)) (𝕜 := ℝ)).hasFDerivAt
  have hcompD : HasFDerivAt (fun w => tcoord (M.param w))
      ((EuclideanSpace.proj (Fin.last (n + 1)) (𝕜 := ℝ)).comp
        (fderiv ℝ M.param u)) u :=
    hproj.comp u hPdiff.hasFDerivAt
  have hfd1 : fderiv ℝ (fun w => tcoord (M.param w)) u =
      (EuclideanSpace.proj (Fin.last (n + 1)) (𝕜 := ℝ)).comp
        (fderiv ℝ M.param u) := hcompD.fderiv
  have hfd2 : fderiv ℝ (fun w => tcoord (M.param w)) u =
      fderiv ℝ (fun w : EuclideanSpace ℝ (Fin 2) =>
        tcoord center + morseQuadratic .saddle (w 0, w 1)) u :=
    Filter.EventuallyEq.fderiv_eq hev
  have hfd3 : fderiv ℝ (fun w : EuclideanSpace ℝ (Fin 2) =>
      tcoord center + morseQuadratic .saddle (w 0, w 1)) u =
      fderiv ℝ (fun w : EuclideanSpace ℝ (Fin 2) =>
        morseQuadratic .saddle (w 0, w 1)) u := by
    have h := fderiv_const_add (𝕜 := ℝ)
      (f := fun w : EuclideanSpace ℝ (Fin 2) =>
        morseQuadratic .saddle (w 0, w 1)) (c := tcoord center) (x := u)
    exact h
  have hchain : (EuclideanSpace.proj (Fin.last (n + 1)) (𝕜 := ℝ)).comp
      (fderiv ℝ M.param u) v = 0 := by
    rw [← hfd1, hfd2, hfd3]
    exact hv
  exact hchain

/-- Spatial-kernel membership of the spatial part of a quadratic-isotropic
chart derivative. -/
theorem spatialDeriv_spacePart_fderiv_param_eq_zero
    (M : StandardMorseEventAt (n := n) C center)
    (hindex : M.index = .saddle)
    {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ < M.radius)
    (hCD : ContDiffAt ℝ 1 M.param u) {v : EuclideanSpace ℝ (Fin 2)}
    (hv : fderiv ℝ (fun w : EuclideanSpace ℝ (Fin 2) =>
      morseQuadratic .saddle (w 0, w 1)) u v = 0) :
    spatialDeriv C.G (M.param u)
      (spacePart (fderiv ℝ M.param u v)) = 0 := by
  have htc := M.tcoord_fderiv_param_eq_zero hindex hu hCD hv
  have hincl : spaceInclL (spacePart (fderiv ℝ M.param u v)) =
      fderiv ℝ M.param u v := spaceInclL_spacePart htc
  have hG := M.fderiv_G_fderiv_param_eq_zero hu hCD v
  rw [spatialDeriv_apply, hincl]
  exact hG

end StandardMorseEventAt

namespace StandardMorseEventAt.EmbeddedShrink

variable {C : FramedLevelCobordism n}
variable {center : EuclideanSpace ℝ (Fin (n + 2))}
variable {M : StandardMorseEventAt (n := n) C center}

/-- Nonvanishing spatial part of an embedded chart derivative in a nonzero
quadratic-isotropic direction. -/
theorem spacePart_fderiv_param_ne_zero
    (T : M.EmbeddedShrink) (hindex : M.index = .saddle)
    {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ < T.radius)
    (hCD : ContDiffAt ℝ 1 M.param u) {v : EuclideanSpace ℝ (Fin 2)}
    (hv : fderiv ℝ (fun w : EuclideanSpace ℝ (Fin 2) =>
      morseQuadratic .saddle (w 0, w 1)) u v = 0)
    (hv0 : v ≠ 0) :
    spacePart (fderiv ℝ M.param u v) ≠ 0 := by
  intro h0
  have htc := M.tcoord_fderiv_param_eq_zero hindex (hu.trans_le T.radius_le)
    hCD hv
  have hzero : fderiv ℝ M.param u v = 0 :=
    eq_zero_of_spacePart_tcoord_eq_zero h0 htc
  have hinj := T.fderiv_param_injective u hu
  apply hv0
  apply hinj
  rw [hzero, map_zero]

/-! ## The chart kernel pairing -/

/-- The chart kernel pairing: the slice kernel field against the image of
the chart diagonal tangent. -/
def chartKernelPairing (M : StandardMorseEventAt (n := n) C center)
    (u : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ⟪kerCross (sliceMap C.G (tcoord (M.param u))) (spacePart (M.param u)),
    spacePart (fderiv ℝ M.param u (saddleChartTangent u))⟫

/-- Continuity of the chart kernel pairing where the chart is `C¹`. -/
theorem continuousOn_chartKernelPairing
    (T : M.EmbeddedShrink)
    (hCD : ∀ u : EuclideanSpace ℝ (Fin 2), ‖u‖ < M.radius →
      ContDiffAt ℝ 1 M.param u)
    {U : Set (EuclideanSpace ℝ (Fin 2))}
    (hU : ∀ u ∈ U, ‖u‖ < T.radius) :
    ContinuousOn (chartKernelPairing M) U := by
  have hparam : ContinuousOn M.param U := by
    intro u hu
    exact ((hCD u ((hU u hu).trans_le T.radius_le)).differentiableAt
      (by simp)).continuousAt.continuousWithinAt
  have hpair : ContinuousOn
      (fun u => ((tcoord (M.param u), spacePart (M.param u)) :
        ℝ × EuclideanSpace ℝ (Fin (n + 1)))) U :=
    (continuous_tcoord.comp_continuousOn hparam).prodMk
      (continuous_spacePart.comp_continuousOn hparam)
  have hker : ContinuousOn
      (fun u => kerCross (sliceMap C.G (tcoord (M.param u)))
        (spacePart (M.param u))) U := by
    have hcomp : (fun u => kerCross (sliceMap C.G (tcoord (M.param u)))
        (spacePart (M.param u))) =
        (fun q : ℝ × EuclideanSpace ℝ (Fin (n + 1)) =>
          kerCross (sliceMap C.G q.1) q.2) ∘
          (fun u => ((tcoord (M.param u), spacePart (M.param u)) :
            ℝ × EuclideanSpace ℝ (Fin (n + 1)))) := rfl
    rw [hcomp]
    exact (contDiff_sliceKerCross C.smooth).continuous.comp_continuousOn
      hpair
  have hfder : ContinuousOn (fun u => fderiv ℝ M.param u) U := by
    intro u hu
    exact ((hCD u ((hU u hu).trans_le T.radius_le)).continuousAt_fderiv
      (by simp)).continuousWithinAt
  have htangent : ContinuousOn
      (fun u : EuclideanSpace ℝ (Fin 2) => saddleChartTangent u) U := by
    apply Continuous.continuousOn
    unfold saddleChartTangent pairToMorseParam
    apply Continuous.add
    · exact ((EuclideanSpace.proj (1 : Fin 2) (𝕜 := ℝ)).continuous).smul
        continuous_const
    · exact ((EuclideanSpace.proj (0 : Fin 2) (𝕜 := ℝ)).continuous).smul
        continuous_const
  have happly : ContinuousOn
      (fun u => fderiv ℝ M.param u (saddleChartTangent u)) U :=
    hfder.clm_apply htangent
  have hspace : ContinuousOn
      (fun u => spacePart (fderiv ℝ M.param u (saddleChartTangent u))) U :=
    continuous_spacePart.comp_continuousOn happly
  exact hker.inner hspace

/-- Nonvanishing of the chart kernel pairing at spatially regular chart
points away from the origin. -/
theorem chartKernelPairing_ne_zero
    (T : M.EmbeddedShrink) (hindex : M.index = .saddle)
    {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ < T.radius) (hu0 : u ≠ 0)
    (hCD : ContDiffAt ℝ 1 M.param u)
    (hreg : Surjective (spatialDeriv C.G (M.param u))) :
    chartKernelPairing M u ≠ 0 := by
  have hz : cobSpaceTime (spacePart (M.param u)) (tcoord (M.param u)) =
      M.param u := spaceTime_spacePart _
  apply inner_sliceKerCross_ne_zero C.smooth
  · rw [hz]
    exact hreg
  · rw [hz]
    exact M.spatialDeriv_spacePart_fderiv_param_eq_zero hindex
      (hu.trans_le T.radius_le) hCD
      (saddleQuadratic_fderiv_saddleChartTangent u)
  · exact T.spacePart_fderiv_param_ne_zero hindex hu hCD
      (saddleQuadratic_fderiv_saddleChartTangent u)
      (saddleChartTangent_ne_zero hu0)

end StandardMorseEventAt.EmbeddedShrink

end Submission
