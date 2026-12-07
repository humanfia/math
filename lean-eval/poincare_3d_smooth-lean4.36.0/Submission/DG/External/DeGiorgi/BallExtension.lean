-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/External/DeGiorgi/BallExtension/SmoothCore.lean, DifferentialGeometry/External/DeGiorgi/BallExtension/ApproximationControl.lean, DifferentialGeometry/External/DeGiorgi/BallExtension/SmoothApproximation.lean, DifferentialGeometry/External/DeGiorgi/BallExtension.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.External.DeGiorgi.BallExtension.RoughInput

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/External/DeGiorgi/BallExtension/SmoothCore.lean ======
section


/-!
# Ball Extension Smooth Core

This file contains the basic smooth approximants for the explicit unit-ball
extension and their local geometric identities.
-/

noncomputable section

open MeasureTheory Metric Topology
open scoped NNReal

namespace DeGiorgi

variable {d : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace SmoothApproximationInternal

/-- Transition profile used to smooth the explicit unit-ball extension across
the sphere interfaces `‖x‖ = 1` and `‖x‖ = 2`. -/
def sphereOneBlend (ε : ℝ) : E → ℝ :=
  fun x => 1 - myCutoff (0 : E) (1 - ε) (1 + ε) x

def sphereTwoBlend (ε : ℝ) : E → ℝ :=
  fun x => myCutoff (0 : E) (2 - ε) (2 + ε) x

def smoothUnitBallExtensionApprox (ε : ℝ) (ψ : E → ℝ) : E → ℝ :=
  fun x =>
    (1 - sphereOneBlend (d := d) ε x) * ψ x +
      sphereOneBlend (d := d) ε x * sphereTwoBlend (d := d) ε x *
        unitBallShellFormula (d := d) ψ x

def unitBallBadAnnulusOne (ε : ℝ) : Set E :=
  {x : E | 1 - ε < ‖x‖ ∧ ‖x‖ < 1 + ε}

def unitBallBadAnnulusTwo (ε : ℝ) : Set E :=
  {x : E | 2 - ε < ‖x‖ ∧ ‖x‖ < 2 + ε}

omit [NeZero d] in
lemma sphereOneBlend_eq_zero_of_mem_ball {ε : ℝ} (hε : 0 < ε) {x : E}
    (hx : x ∈ Metric.ball (0 : E) (1 - ε)) :
    sphereOneBlend (d := d) ε x = 0 := by
  unfold sphereOneBlend
  rw [myCutoff_eq_one (x₀ := (0 : E)) (r := 1 - ε) (R := 1 + ε)]
  · ring
  · linarith
  · exact hx

omit [NeZero d] in
lemma sphereOneBlend_eq_one_of_norm_ge {ε : ℝ} (hε : 0 < ε) {x : E}
    (hx : 1 + ε ≤ ‖x‖) :
    sphereOneBlend (d := d) ε x = 1 := by
  unfold sphereOneBlend
  unfold myCutoff
  have hnonpos : ((1 + ε) - ‖x‖) / ((1 + ε) - (1 - ε)) ≤ 0 := by
    have hden : 0 < (1 + ε) - (1 - ε) := by linarith
    have hnum : (1 + ε) - ‖x‖ ≤ 0 := sub_nonpos.mpr hx
    exact div_nonpos_of_nonpos_of_nonneg hnum hden.le
  simpa using Real.smoothTransition.zero_of_nonpos hnonpos

omit [NeZero d] in
lemma sphereOneBlend_eq_zero_of_norm_le {ε : ℝ} (hε : 0 < ε) {x : E}
    (hx : ‖x‖ ≤ 1 - ε) :
    sphereOneBlend (d := d) ε x = 0 := by
  unfold sphereOneBlend myCutoff
  have hden : 0 < (1 + ε) - (1 - ε) := by linarith
  have hx' : ‖x - 0‖ ≤ 1 - ε := by simpa using hx
  have hone : 1 ≤ ((1 + ε) - ‖x - 0‖) / ((1 + ε) - (1 - ε)) := by
    rw [le_div_iff₀ hden, one_mul]
    linarith
  have hst : ((1 + ε - ‖x - 0‖) / ((1 + ε) - (1 - ε))).smoothTransition = 1 :=
    Real.smoothTransition.one_of_one_le hone
  have hst' : ((1 + ε - ‖x‖) / (ε + ε)).smoothTransition = 1 := by
    simpa using hst
  simp [hst']

omit [NeZero d] in
lemma sphereTwoBlend_eq_one_of_mem_ball {ε : ℝ} (hε : 0 < ε) {x : E}
    (hx : x ∈ Metric.ball (0 : E) (2 - ε)) :
    sphereTwoBlend (d := d) ε x = 1 := by
  unfold sphereTwoBlend
  rw [myCutoff_eq_one (x₀ := (0 : E)) (r := 2 - ε) (R := 2 + ε) (by linarith) hx]

omit [NeZero d] in
lemma sphereTwoBlend_eq_one_of_norm_le {ε : ℝ} (hε : 0 < ε) {x : E}
    (hx : ‖x‖ ≤ 2 - ε) :
    sphereTwoBlend (d := d) ε x = 1 := by
  unfold sphereTwoBlend myCutoff
  have hden : 0 < (2 + ε) - (2 - ε) := by linarith
  have hx' : ‖x - 0‖ ≤ 2 - ε := by simpa using hx
  have hone : 1 ≤ ((2 + ε) - ‖x - 0‖) / ((2 + ε) - (2 - ε)) := by
    rw [le_div_iff₀ hden, one_mul]
    linarith
  simpa using Real.smoothTransition.one_of_one_le hone

omit [NeZero d] in
lemma sphereTwoBlend_eq_zero_of_norm_ge {ε : ℝ} (hε : 0 < ε) {x : E}
    (hx : 2 + ε ≤ ‖x‖) :
    sphereTwoBlend (d := d) ε x = 0 := by
  unfold sphereTwoBlend
  unfold myCutoff
  have hnonpos : ((2 + ε) - ‖x‖) / ((2 + ε) - (2 - ε)) ≤ 0 := by
    have hden : 0 < (2 + ε) - (2 - ε) := by linarith
    have hnum : (2 + ε) - ‖x‖ ≤ 0 := sub_nonpos.mpr hx
    exact div_nonpos_of_nonpos_of_nonneg hnum hden.le
  simpa using Real.smoothTransition.zero_of_nonpos hnonpos

omit [NeZero d] in
lemma sphereOneBlend_nonneg {ε : ℝ} {x : E} :
    0 ≤ sphereOneBlend (d := d) ε x := by
  unfold sphereOneBlend
  linarith [myCutoff_nonneg (x₀ := (0 : E)) (r := 1 - ε) (R := 1 + ε) x,
    myCutoff_le_one (x₀ := (0 : E)) (r := 1 - ε) (R := 1 + ε) x]

omit [NeZero d] in
lemma sphereOneBlend_le_one {ε : ℝ} {x : E} :
    sphereOneBlend (d := d) ε x ≤ 1 := by
  unfold sphereOneBlend
  linarith [myCutoff_nonneg (x₀ := (0 : E)) (r := 1 - ε) (R := 1 + ε) x]

omit [NeZero d] in
lemma sphereTwoBlend_nonneg {ε : ℝ} {x : E} :
    0 ≤ sphereTwoBlend (d := d) ε x := by
  unfold sphereTwoBlend
  exact myCutoff_nonneg (x₀ := (0 : E)) (r := 2 - ε) (R := 2 + ε) x

omit [NeZero d] in
lemma sphereTwoBlend_le_one {ε : ℝ} {x : E} :
    sphereTwoBlend (d := d) ε x ≤ 1 := by
  unfold sphereTwoBlend
  exact myCutoff_le_one (x₀ := (0 : E)) (r := 2 - ε) (R := 2 + ε) x

omit [NeZero d] in
lemma sphereOneBlend_fderiv_bound {ε : ℝ} (hε : 0 < ε) (x : E) :
    ‖fderiv ℝ (sphereOneBlend (d := d) ε) x‖ ≤ ↑Mst * (ε + ε)⁻¹ := by
  have hcut :
      ‖fderiv ℝ (myCutoff (0 : E) (1 - ε) (1 + ε)) x‖ ≤ ↑Mst * ((1 + ε) - (1 - ε))⁻¹ :=
    myCutoff_fderiv_bound (d := d) (x₀ := (0 : E)) (r := 1 - ε) (R := 1 + ε) (by linarith) x
  have hEq :
      fderiv ℝ (sphereOneBlend (d := d) ε) x =
        -(fderiv ℝ (myCutoff (0 : E) (1 - ε) (1 + ε)) x) := by
    unfold sphereOneBlend
    exact
      fderiv_const_sub (𝕜 := ℝ) (f := myCutoff (0 : E) (1 - ε) (1 + ε))
        (c := (1 : ℝ)) (x := x)
  calc
    ‖fderiv ℝ (sphereOneBlend (d := d) ε) x‖
        = ‖fderiv ℝ (myCutoff (0 : E) (1 - ε) (1 + ε)) x‖ := by
            rw [hEq, norm_neg]
  _ ≤ ↑Mst * ((1 + ε) - (1 - ε))⁻¹ := hcut
  _ = ↑Mst * (ε + ε)⁻¹ := by ring_nf

omit [NeZero d] in
lemma sphereTwoBlend_fderiv_bound {ε : ℝ} (hε : 0 < ε) (x : E) :
    ‖fderiv ℝ (sphereTwoBlend (d := d) ε) x‖ ≤ ↑Mst * (ε + ε)⁻¹ := by
  have hcut :
      ‖fderiv ℝ (myCutoff (0 : E) (2 - ε) (2 + ε)) x‖ ≤ ↑Mst * ((2 + ε) - (2 - ε))⁻¹ :=
    myCutoff_fderiv_bound (d := d) (x₀ := (0 : E)) (r := 2 - ε) (R := 2 + ε) (by linarith) x
  have hden : ((2 + ε) - (2 - ε))⁻¹ = (ε + ε)⁻¹ := by ring_nf
  unfold sphereTwoBlend
  simpa only [hden] using hcut

omit [NeZero d] in
lemma norm_fderiv_mul_le
    {f g : E → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    ‖fderiv ℝ (fun y => f y * g y) x‖ ≤
      |f x| * ‖fderiv ℝ g x‖ + |g x| * ‖fderiv ℝ f x‖ := by
  have hfg :
      fderiv ℝ (fun y => f y * g y) x =
        f x • fderiv ℝ g x + g x • fderiv ℝ f x := by
    have hfun : (fun y => f y * g y) = f * g := by
      funext y
      change f y * g y = f y * g y
      rfl
    rw [hfun]
    exact (hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv
  calc
    ‖fderiv ℝ (fun y => f y * g y) x‖
        = ‖f x • fderiv ℝ g x + g x • fderiv ℝ f x‖ := by rw [hfg]
    _ ≤ ‖f x • fderiv ℝ g x‖ + ‖g x • fderiv ℝ f x‖ := norm_add_le _ _
    _ = |f x| * ‖fderiv ℝ g x‖ + |g x| * ‖fderiv ℝ f x‖ := by
          simp [norm_smul]

omit [NeZero d] in
lemma smoothUnitBallExtensionApprox_eq_of_mem_innerCore {ε : ℝ}
    (hε : 0 < ε) {ψ : E → ℝ} {x : E}
    (hx : x ∈ Metric.ball (0 : E) (1 - ε)) :
    smoothUnitBallExtensionApprox (d := d) ε ψ x = unitBallExtension (d := d) ψ x := by
  rw [unitBallExtension_eq_of_mem_ball (d := d)]
  · unfold smoothUnitBallExtensionApprox
    rw [sphereOneBlend_eq_zero_of_mem_ball (d := d) hε hx]
    ring
  · rw [Metric.mem_ball, dist_zero_right] at hx ⊢
    linarith

omit [NeZero d] in
lemma smoothUnitBallExtensionApprox_eq_of_norm_le_innerCore {ε : ℝ}
    (hε : 0 < ε) {ψ : E → ℝ} {x : E}
    (hx : ‖x‖ ≤ 1 - ε) :
    smoothUnitBallExtensionApprox (d := d) ε ψ x = unitBallExtension (d := d) ψ x := by
  have hxball : x ∈ Metric.ball (0 : E) 1 := by
    rw [Metric.mem_ball, dist_zero_right]
    linarith
  unfold smoothUnitBallExtensionApprox
  rw [sphereOneBlend_eq_zero_of_norm_le (d := d) hε hx]
  rw [unitBallExtension_eq_of_mem_ball (d := d) hxball]
  ring

omit [NeZero d] in
lemma smoothUnitBallExtensionApprox_eq_of_mem_shellCore {ε : ℝ}
    (hε : 0 < ε) {ψ : E → ℝ} {x : E}
    (hxl : 1 + ε < ‖x‖) (hxr : ‖x‖ < 2 - ε) :
    smoothUnitBallExtensionApprox (d := d) ε ψ x = unitBallExtension (d := d) ψ x := by
  have hx_outer : x ∈ unitBallOuterShell (d := d) := by
    constructor <;> linarith
  unfold smoothUnitBallExtensionApprox
  rw [sphereOneBlend_eq_one_of_norm_ge (d := d) hε (le_of_lt hxl)]
  rw [sphereTwoBlend_eq_one_of_mem_ball (d := d) hε]
  · rw [unitBallExtension, unitBallCutoff_eq_two_sub_norm_of_mem_outerShell (d := d) hx_outer,
      unitBallRetraction_eq_inversion_of_mem_outerShell (d := d) hx_outer]
    simp [unitBallShellFormula]
  · rw [Metric.mem_ball, dist_zero_right]
    linarith

omit [NeZero d] in
lemma smoothUnitBallExtensionApprox_eq_of_shellCore_closed {ε : ℝ}
    (hε : 0 < ε) {ψ : E → ℝ} {x : E}
    (hxl : 1 + ε ≤ ‖x‖) (hxr : ‖x‖ ≤ 2 - ε) :
    smoothUnitBallExtensionApprox (d := d) ε ψ x = unitBallExtension (d := d) ψ x := by
  have hx_outer : x ∈ unitBallOuterShell (d := d) := by
    constructor <;> linarith
  unfold smoothUnitBallExtensionApprox
  rw [sphereOneBlend_eq_one_of_norm_ge (d := d) hε hxl]
  rw [sphereTwoBlend_eq_one_of_norm_le (d := d) hε hxr]
  rw [unitBallExtension, unitBallCutoff_eq_two_sub_norm_of_mem_outerShell (d := d) hx_outer,
    unitBallRetraction_eq_inversion_of_mem_outerShell (d := d) hx_outer]
  simp [unitBallShellFormula]

omit [NeZero d] in
lemma smoothUnitBallExtensionApprox_eq_of_norm_ge {ε : ℝ}
    (hε : 0 < ε) {ψ : E → ℝ} {x : E}
    (hx : 2 + ε ≤ ‖x‖) :
    smoothUnitBallExtensionApprox (d := d) ε ψ x = unitBallExtension (d := d) ψ x := by
  unfold smoothUnitBallExtensionApprox
  rw [sphereTwoBlend_eq_zero_of_norm_ge (d := d) hε hx]
  rw [sphereOneBlend_eq_one_of_norm_ge (d := d) hε (by linarith [hx])]
  have h2 : 2 ≤ ‖x‖ := by linarith
  unfold unitBallExtension unitBallCutoff
  rw [max_eq_right (by linarith), min_eq_right (by positivity)]
  simp

omit [NeZero d] in
lemma contDiff_sphereOneBlend {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ContDiff ℝ (⊤ : ℕ∞) (sphereOneBlend (d := d) ε) := by
  unfold sphereOneBlend
  simpa using
    (contDiff_const.sub (myCutoff_contDiff (d := d) (x₀ := (0 : E))
      (r := 1 - ε) (R := 1 + ε) (by linarith) (by linarith)))

omit [NeZero d] in
lemma contDiff_sphereTwoBlend {ε : ℝ} (hε : 0 < ε) (hε2 : ε < 2) :
    ContDiff ℝ (⊤ : ℕ∞) (sphereTwoBlend (d := d) ε) := by
  unfold sphereTwoBlend
  simpa using
    (myCutoff_contDiff (d := d) (x₀ := (0 : E))
      (r := 2 - ε) (R := 2 + ε) (by linarith) (by linarith))

omit [NeZero d] in
lemma contDiffAt_unitBallShellFormula
    {ψ : E → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) {x : E} (hx0 : x ≠ (0 : E)) :
    ContDiffAt ℝ (⊤ : ℕ∞) (unitBallShellFormula (d := d) ψ) x := by
  unfold unitBallShellFormula
  have hnorm : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : E => ‖y‖) x :=
    contDiffAt_norm ℝ hx0
  have hinv : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun y : E => EuclideanGeometry.inversion (0 : E) 1 y) x := by
    simpa using
      (contDiffAt_const.inversion contDiffAt_const contDiffAt_id hx0)
  exact (contDiffAt_const.sub hnorm).mul (hψ.contDiffAt.comp x hinv)

omit [NeZero d] in
lemma smoothUnitBallExtensionApprox_contDiff
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    {ψ : E → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) :
    ContDiff ℝ (⊤ : ℕ∞) (smoothUnitBallExtensionApprox (d := d) ε ψ) := by
  let β1 := sphereOneBlend (d := d) ε
  let β2 := sphereTwoBlend (d := d) ε
  have hβ1 : ContDiff ℝ (⊤ : ℕ∞) β1 := contDiff_sphereOneBlend (d := d) hε hε1
  have hβ2 : ContDiff ℝ (⊤ : ℕ∞) β2 := contDiff_sphereTwoBlend (d := d) hε (by linarith)
  have hsmooth1 : ContDiff ℝ (⊤ : ℕ∞) (fun x => (1 - β1 x) * ψ x) :=
    (contDiff_const.sub hβ1).mul hψ
  have hsmooth2 : ContDiff ℝ (⊤ : ℕ∞)
      (fun x => β1 x * β2 x * unitBallShellFormula (d := d) ψ x) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ Metric.ball (0 : E) (1 - ε)
    · have hβ1_zero :
          β1 =ᶠ[𝓝 x] fun _ : E => (0 : ℝ) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
        simp [β1, sphereOneBlend_eq_zero_of_mem_ball (d := d) hε hy]
      have hzero :
          (fun y => β1 y * β2 y * unitBallShellFormula (d := d) ψ y)
            =ᶠ[𝓝 x] fun _ : E => (0 : ℝ) := by
        filter_upwards [hβ1_zero] with y hy
        simp [hy]
      exact contDiffAt_const.congr_of_eventuallyEq hzero
    · have hxnorm : 1 - ε ≤ ‖x‖ := by
        rw [Metric.mem_ball, dist_zero_right] at hx
        exact le_of_not_gt hx
      have hx0 : x ≠ (0 : E) := by
        intro hx0
        simp [hx0] at hxnorm
        linarith [hε1]
      exact ((hβ1.mul hβ2).contDiffAt.mul
        (contDiffAt_unitBallShellFormula (d := d) hψ hx0))
  unfold smoothUnitBallExtensionApprox
  exact hsmooth1.add hsmooth2

omit [NeZero d] in
lemma smoothUnitBallExtensionApprox_eq_zero_of_norm_ge
    {ε : ℝ} (hε : 0 < ε) {ψ : E → ℝ} {x : E} (hx : 2 + ε ≤ ‖x‖) :
    smoothUnitBallExtensionApprox (d := d) ε ψ x = 0 := by
  unfold smoothUnitBallExtensionApprox
  have hβ1 : sphereOneBlend (d := d) ε x = 1 :=
    sphereOneBlend_eq_one_of_norm_ge (d := d) hε (by linarith)
  rw [sphereTwoBlend_eq_zero_of_norm_ge (d := d) hε hx]
  simp [hβ1]

omit [NeZero d] in
lemma smoothUnitBallExtensionApprox_hasCompactSupport
    {ε : ℝ} (hε : 0 < ε) {ψ : E → ℝ} :
    HasCompactSupport (smoothUnitBallExtensionApprox (d := d) ε ψ) := by
  apply HasCompactSupport.intro' (isCompact_closedBall (0 : E) (2 + ε))
    isClosed_closedBall
  intro x hx
  have hnorm : 2 + ε ≤ ‖x‖ := by
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    linarith
  exact smoothUnitBallExtensionApprox_eq_zero_of_norm_ge (d := d) hε hnorm

omit [NeZero d] in
lemma fderiv_unitBallExtension_eq_shellFormula_of_mem_outerShell
    {ψ : E → ℝ} {x : E} (hx : x ∈ unitBallOuterShell (d := d)) :
    fderiv ℝ (unitBallExtension (d := d) ψ) x =
      fderiv ℝ (unitBallShellFormula (d := d) ψ) x := by
  apply Filter.EventuallyEq.fderiv_eq
  filter_upwards [isOpen_unitBallOuterShell (d := d) |>.mem_nhds hx] with y hy
  exact unitBallExtension_eq_shellFormula_of_mem_outerShell (d := d) hy

end SmoothApproximationInternal

end DeGiorgi
end
end
-- ====== end DifferentialGeometry/External/DeGiorgi/BallExtension/SmoothCore.lean ======

-- ====== begin DifferentialGeometry/External/DeGiorgi/BallExtension/ApproximationControl.lean ======
section


/-!
# Ball Extension Approximation Control

This file develops the shrinking-annulus control, exact gradient model, and
quantitative error bounds for the smooth approximants.
-/

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace DeGiorgi

variable {d : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace SmoothApproximationInternal

def unitBallApproxEps (n : ℕ) : ℝ :=
  ((n : ℝ) + 5)⁻¹

lemma unitBallApproxEps_pos (n : ℕ) :
    0 < unitBallApproxEps n := by
  unfold unitBallApproxEps
  exact inv_pos.mpr (by positivity : 0 < (n : ℝ) + 5)

lemma unitBallApproxEps_lt_one (n : ℕ) :
    unitBallApproxEps n < 1 := by
  unfold unitBallApproxEps
  have hpos : 0 < (n : ℝ) + 5 := by positivity
  field_simp [hpos.ne']
  linarith

omit [NeZero d] in
lemma measurableSet_unitBallBadAnnulusOne (ε : ℝ) :
    MeasurableSet (unitBallBadAnnulusOne (d := d) ε) := by
  unfold unitBallBadAnnulusOne
  exact measurableSet_lt measurable_const measurable_norm
    |>.inter (measurableSet_lt measurable_norm measurable_const)

omit [NeZero d] in
lemma measurableSet_unitBallBadAnnulusTwo (ε : ℝ) :
    MeasurableSet (unitBallBadAnnulusTwo (d := d) ε) := by
  unfold unitBallBadAnnulusTwo
  exact measurableSet_lt measurable_const measurable_norm
    |>.inter (measurableSet_lt measurable_norm measurable_const)

lemma tendsto_unitBallApproxEps :
    Tendsto (fun n => unitBallApproxEps n) atTop (nhds 0) := by
  unfold unitBallApproxEps
  have hbase : Tendsto (fun n : ℕ => n + 5) atTop atTop := tendsto_add_atTop_nat 5
  have h :=
    ((tendsto_inv_atTop_nhds_zero_nat : Tendsto (fun n : ℕ => ((n : ℝ))⁻¹) atTop (nhds 0)).comp
      hbase)
  refine h.congr' ?_
  exact Filter.Eventually.of_forall fun n => by
    change ((((n + 5 : ℕ) : ℝ))⁻¹) = (((n : ℝ) + 5)⁻¹)
    norm_num [Nat.cast_add]

lemma unitBallApproxEps_antitone : Antitone (unitBallApproxEps) := by
  intro m n hmn
  unfold unitBallApproxEps
  have hm : 0 < (((m + 5 : ℕ) : ℝ)) := by positivity
  have hle : (((m + 5 : ℕ) : ℝ)) ≤ (((n + 5 : ℕ) : ℝ)) := by
    exact_mod_cast Nat.add_le_add_right hmn 5
  simpa [Nat.cast_add, one_div, add_comm, add_left_comm, add_assoc] using
    (one_div_le_one_div_of_le hm hle)

omit [NeZero d] in
lemma unitBallBadAnnulusOne_antitone :
    Antitone (fun n : ℕ => unitBallBadAnnulusOne (d := d) (unitBallApproxEps n)) := by
  intro m n hmn x hx
  rcases hx with ⟨hx1, hx2⟩
  refine ⟨?_, ?_⟩
  · have hle := unitBallApproxEps_antitone hmn
    linarith
  · have hle := unitBallApproxEps_antitone hmn
    linarith

omit [NeZero d] in
lemma unitBallBadAnnulusTwo_antitone :
    Antitone (fun n : ℕ => unitBallBadAnnulusTwo (d := d) (unitBallApproxEps n)) := by
  intro m n hmn x hx
  rcases hx with ⟨hx1, hx2⟩
  refine ⟨?_, ?_⟩
  · have hle := unitBallApproxEps_antitone hmn
    linarith
  · have hle := unitBallApproxEps_antitone hmn
    linarith

def sphereOneControl : Set E :=
  {x : E | (3 / 4 : ℝ) ≤ ‖x‖ ∧ ‖x‖ ≤ 5 / 4}

def sphereTwoControl : Set E :=
  {x : E | (7 / 4 : ℝ) ≤ ‖x‖ ∧ ‖x‖ ≤ 9 / 4}

lemma unitBallApproxEps_le_one_fifth (n : ℕ) :
    unitBallApproxEps n ≤ (1 / 5 : ℝ) := by
  unfold unitBallApproxEps
  have hpos : 0 < (n : ℝ) + 5 := by positivity
  field_simp [hpos.ne']
  nlinarith

omit [NeZero d] in
lemma badAnnulusOne_subset_sphereOneControl (n : ℕ) :
    unitBallBadAnnulusOne (d := d) (unitBallApproxEps n) ⊆ sphereOneControl (d := d) := by
  intro x hx
  have hε : unitBallApproxEps n ≤ (1 / 5 : ℝ) := unitBallApproxEps_le_one_fifth n
  constructor
  · linarith [hx.1, hε]
  · linarith [hx.2, hε]

omit [NeZero d] in
lemma badAnnulusTwo_subset_sphereTwoControl (n : ℕ) :
    unitBallBadAnnulusTwo (d := d) (unitBallApproxEps n) ⊆ sphereTwoControl (d := d) := by
  intro x hx
  have hε : unitBallApproxEps n ≤ (1 / 5 : ℝ) := unitBallApproxEps_le_one_fifth n
  constructor
  · linarith [hx.1, hε]
  · linarith [hx.2, hε]

omit [NeZero d] in
lemma sphereOneControl_subset_closedBall :
    sphereOneControl (d := d) ⊆ Metric.closedBall (0 : E) (5 / 4 : ℝ) := by
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  exact hx.2

omit [NeZero d] in
lemma sphereTwoControl_subset_closedBall :
    sphereTwoControl (d := d) ⊆ Metric.closedBall (0 : E) (9 / 4 : ℝ) := by
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  exact hx.2

omit [NeZero d] in
lemma measure_unitBallBadAnnulusOne_lt_top (n : ℕ) :
    volume (unitBallBadAnnulusOne (d := d) (unitBallApproxEps n)) < ⊤ := by
  refine lt_of_le_of_lt
    (measure_mono (badAnnulusOne_subset_sphereOneControl (d := d) n |>.trans
      sphereOneControl_subset_closedBall)) ?_
  simpa using
    (measure_closedBall_lt_top (μ := (volume : Measure E)) (x := (0 : E)) (r := (5 / 4 : ℝ)))

omit [NeZero d] in
lemma measure_unitBallBadAnnulusTwo_lt_top (n : ℕ) :
    volume (unitBallBadAnnulusTwo (d := d) (unitBallApproxEps n)) < ⊤ := by
  refine lt_of_le_of_lt
    (measure_mono (badAnnulusTwo_subset_sphereTwoControl (d := d) n |>.trans
      sphereTwoControl_subset_closedBall)) ?_
  simpa using
    (measure_closedBall_lt_top (μ := (volume : Measure E)) (x := (0 : E)) (r := (9 / 4 : ℝ)))

omit [NeZero d] in
lemma iInter_unitBallBadAnnulusOne_eq_sphere :
    (⋂ n : ℕ, unitBallBadAnnulusOne (d := d) (unitBallApproxEps n)) =
      Metric.sphere (0 : E) 1 := by
  ext x
  constructor
  · intro hx
    rw [Metric.mem_sphere, dist_zero_right]
    by_cases hEq : ‖x‖ = 1
    · exact hEq
    · have hgap : 0 < |‖x‖ - 1| := abs_pos.mpr (sub_ne_zero.mpr hEq)
      have hev : ∀ᶠ n in atTop, unitBallApproxEps n < |‖x‖ - 1| :=
        tendsto_unitBallApproxEps (Iio_mem_nhds hgap)
      rcases (eventually_atTop.1 hev) with ⟨N, hN⟩
      have hxN := mem_iInter.1 hx N
      have hlt : unitBallApproxEps N < |‖x‖ - 1| := hN N le_rfl
      rcases hxN with ⟨hx1, hx2⟩
      have habs : |‖x‖ - 1| < unitBallApproxEps N := by
        rw [abs_sub_lt_iff]
        constructor <;> linarith
      linarith
  · intro hx
    rw [Metric.mem_sphere, dist_zero_right] at hx
    refine mem_iInter.2 ?_
    intro n
    constructor <;> simp [hx, unitBallApproxEps_pos n]

omit [NeZero d] in
lemma iInter_unitBallBadAnnulusTwo_eq_sphere :
    (⋂ n : ℕ, unitBallBadAnnulusTwo (d := d) (unitBallApproxEps n)) =
      Metric.sphere (0 : E) 2 := by
  ext x
  constructor
  · intro hx
    rw [Metric.mem_sphere, dist_zero_right]
    by_cases hEq : ‖x‖ = 2
    · exact hEq
    · have hgap : 0 < |‖x‖ - 2| := abs_pos.mpr (sub_ne_zero.mpr hEq)
      have hev : ∀ᶠ n in atTop, unitBallApproxEps n < |‖x‖ - 2| :=
        tendsto_unitBallApproxEps (Iio_mem_nhds hgap)
      rcases (eventually_atTop.1 hev) with ⟨N, hN⟩
      have hxN := mem_iInter.1 hx N
      have hlt : unitBallApproxEps N < |‖x‖ - 2| := hN N le_rfl
      rcases hxN with ⟨hx1, hx2⟩
      have habs : |‖x‖ - 2| < unitBallApproxEps N := by
        rw [abs_sub_lt_iff]
        constructor <;> linarith
      linarith
  · intro hx
    rw [Metric.mem_sphere, dist_zero_right] at hx
    refine mem_iInter.2 ?_
    intro n
    constructor <;> simp [hx, unitBallApproxEps_pos n]

lemma tendsto_measure_unitBallBadAnnulusOne :
    Tendsto (fun n => volume (unitBallBadAnnulusOne (d := d) (unitBallApproxEps n)))
      atTop (nhds 0) := by
  have h :=
    tendsto_measure_iInter_atTop
      (μ := volume)
      (s := fun n : ℕ => unitBallBadAnnulusOne (d := d) (unitBallApproxEps n))
      (fun n => (measurableSet_unitBallBadAnnulusOne (d := d) _).nullMeasurableSet)
      unitBallBadAnnulusOne_antitone
      ⟨0, (measure_unitBallBadAnnulusOne_lt_top (d := d) 0).ne⟩
  have hsphere_zero : volume (Metric.sphere (0 : E) 1) = 0 := by
    simpa using (Measure.addHaar_sphere (μ := (volume : Measure E)) (x := (0 : E)) 1)
  rw [iInter_unitBallBadAnnulusOne_eq_sphere (d := d), hsphere_zero] at h
  let h' : Tendsto
      (fun n => volume (unitBallBadAnnulusOne (d := d) (unitBallApproxEps n)))
      atTop (nhds 0) := h
  exact h'

lemma tendsto_measure_unitBallBadAnnulusTwo :
    Tendsto (fun n => volume (unitBallBadAnnulusTwo (d := d) (unitBallApproxEps n)))
      atTop (nhds 0) := by
  have h :=
    tendsto_measure_iInter_atTop
      (μ := volume)
      (s := fun n : ℕ => unitBallBadAnnulusTwo (d := d) (unitBallApproxEps n))
      (fun n => (measurableSet_unitBallBadAnnulusTwo (d := d) _).nullMeasurableSet)
      unitBallBadAnnulusTwo_antitone
      ⟨0, (measure_unitBallBadAnnulusTwo_lt_top (d := d) 0).ne⟩
  have hsphere_zero : volume (Metric.sphere (0 : E) 2) = 0 := by
    simpa using (Measure.addHaar_sphere (μ := (volume : Measure E)) (x := (0 : E)) 2)
  rw [iInter_unitBallBadAnnulusTwo_eq_sphere (d := d), hsphere_zero] at h
  let h' : Tendsto
      (fun n => volume (unitBallBadAnnulusTwo (d := d) (unitBallApproxEps n)))
      atTop (nhds 0) := h
  exact h'

omit [NeZero d] in
lemma tendsto_smoothUnitBallExtensionApprox_pointwise
    {ψ : E → ℝ} {x : E}
    (hx1 : ‖x‖ ≠ 1) (hx2 : ‖x‖ ≠ 2) :
    Tendsto
      (fun n => smoothUnitBallExtensionApprox (d := d) (unitBallApproxEps n) ψ x)
      atTop (nhds (unitBallExtension (d := d) ψ x)) := by
  have hε := tendsto_unitBallApproxEps
  by_cases hlt1 : ‖x‖ < 1
  · have hgap : 0 < 1 - ‖x‖ := by linarith
    have hev :
        ∀ᶠ n in atTop, unitBallApproxEps n < 1 - ‖x‖ := hε (Iio_mem_nhds hgap)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev] with n hn
    have hxball : x ∈ Metric.ball (0 : E) (1 - unitBallApproxEps n) := by
      rw [Metric.mem_ball, dist_zero_right]
      linarith
    exact (smoothUnitBallExtensionApprox_eq_of_mem_innerCore (d := d)
      (unitBallApproxEps_pos n) hxball).symm
  · have hge1 : 1 ≤ ‖x‖ := by linarith
    by_cases hlt2 : ‖x‖ < 2
    · have hgt1 : 1 < ‖x‖ := by
        have hx1' : (1 : ℝ) ≠ ‖x‖ := by simpa [eq_comm] using hx1
        exact lt_of_le_of_ne hge1 hx1'
      let δ : ℝ := min (‖x‖ - 1) (2 - ‖x‖)
      have hδ : 0 < δ := by
        dsimp [δ]
        exact lt_min (by linarith) (by linarith)
      have hev : ∀ᶠ n in atTop, unitBallApproxEps n < δ := hε (Iio_mem_nhds hδ)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev] with n hn
      have hxl : 1 + unitBallApproxEps n < ‖x‖ := by
        dsimp [δ] at hn
        have : unitBallApproxEps n < ‖x‖ - 1 := lt_of_lt_of_le hn (min_le_left _ _)
        linarith
      have hxr : ‖x‖ < 2 - unitBallApproxEps n := by
        dsimp [δ] at hn
        have : unitBallApproxEps n < 2 - ‖x‖ := lt_of_lt_of_le hn (min_le_right _ _)
        linarith
      exact (smoothUnitBallExtensionApprox_eq_of_mem_shellCore (d := d)
        (unitBallApproxEps_pos n) hxl hxr).symm
    · have hge2 : 2 ≤ ‖x‖ := by linarith
      have hgt2 : 2 < ‖x‖ := by
        have hx2' : (2 : ℝ) ≠ ‖x‖ := by simpa [eq_comm] using hx2
        exact lt_of_le_of_ne hge2 hx2'
      have hgap : 0 < ‖x‖ - 2 := by linarith
      have hev : ∀ᶠ n in atTop, unitBallApproxEps n < ‖x‖ - 2 := hε (Iio_mem_nhds hgap)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev] with n hn
      have hxge : 2 + unitBallApproxEps n ≤ ‖x‖ := by linarith
      exact (smoothUnitBallExtensionApprox_eq_of_norm_ge (d := d)
        (unitBallApproxEps_pos n) hxge).symm

omit [NeZero d] in
lemma tendsto_fderiv_smoothUnitBallExtensionApprox_pointwise
    {ψ : E → ℝ} {x : E}
    (hx1 : ‖x‖ ≠ 1) (hx2 : ‖x‖ ≠ 2) :
    Tendsto
      (fun n => fderiv ℝ (smoothUnitBallExtensionApprox (d := d) (unitBallApproxEps n) ψ) x)
      atTop (nhds (fderiv ℝ (unitBallExtension (d := d) ψ) x)) := by
  have hε := tendsto_unitBallApproxEps
  by_cases hlt1 : ‖x‖ < 1
  · have hgap : 0 < 1 - ‖x‖ := by linarith
    have hev :
        ∀ᶠ n in atTop, unitBallApproxEps n < 1 - ‖x‖ := hε (Iio_mem_nhds hgap)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev] with n hn
    have hxball : x ∈ Metric.ball (0 : E) (1 - unitBallApproxEps n) := by
      rw [Metric.mem_ball, dist_zero_right]
      linarith
    have hEq :
        smoothUnitBallExtensionApprox (d := d) (unitBallApproxEps n) ψ =ᶠ[𝓝 x]
          unitBallExtension (d := d) ψ := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hxball] with y hy
      exact smoothUnitBallExtensionApprox_eq_of_mem_innerCore (d := d)
        (unitBallApproxEps_pos n) hy
    exact (Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) hEq).symm
  · have hge1 : 1 ≤ ‖x‖ := by linarith
    by_cases hlt2 : ‖x‖ < 2
    · have hgt1 : 1 < ‖x‖ := lt_of_le_of_ne hge1 hx1.symm
      let δ : ℝ := min (‖x‖ - 1) (2 - ‖x‖)
      have hδ : 0 < δ := by
        dsimp [δ]
        exact lt_min (by linarith) (by linarith)
      have hev : ∀ᶠ n in atTop, unitBallApproxEps n < δ := hε (Iio_mem_nhds hδ)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev] with n hn
      have hxl : 1 + unitBallApproxEps n < ‖x‖ := by
        dsimp [δ] at hn
        have : unitBallApproxEps n < ‖x‖ - 1 := lt_of_lt_of_le hn (min_le_left _ _)
        linarith
      have hxr : ‖x‖ < 2 - unitBallApproxEps n := by
        dsimp [δ] at hn
        have : unitBallApproxEps n < 2 - ‖x‖ := lt_of_lt_of_le hn (min_le_right _ _)
        linarith
      have hxOuter : x ∈ unitBallOuterShell (d := d) := by constructor <;> linarith
      have hEq :
          smoothUnitBallExtensionApprox (d := d) (unitBallApproxEps n) ψ =ᶠ[𝓝 x]
            unitBallExtension (d := d) ψ := by
        have hLeft :
            {y : E | 1 + unitBallApproxEps n < ‖y‖} ∈ 𝓝 x :=
          (isOpen_lt continuous_const continuous_norm).mem_nhds hxl
        have hRight :
            {y : E | ‖y‖ < 2 - unitBallApproxEps n} ∈ 𝓝 x :=
          (isOpen_lt continuous_norm continuous_const).mem_nhds hxr
        filter_upwards [hLeft, hRight] with y hyL hyR
        exact smoothUnitBallExtensionApprox_eq_of_mem_shellCore (d := d)
          (unitBallApproxEps_pos n) hyL hyR
      have hShell :
          fderiv ℝ (unitBallExtension (d := d) ψ) x =
            fderiv ℝ (unitBallShellFormula (d := d) ψ) x :=
        fderiv_unitBallExtension_eq_shellFormula_of_mem_outerShell (d := d) hxOuter
      rw [hShell]
      have hEqShell :
          smoothUnitBallExtensionApprox (d := d) (unitBallApproxEps n) ψ =ᶠ[𝓝 x]
            unitBallShellFormula (d := d) ψ := by
        filter_upwards [hEq, isOpen_unitBallOuterShell (d := d) |>.mem_nhds hxOuter] with y hyEq
          hyOuter
        simpa [unitBallExtension_eq_shellFormula_of_mem_outerShell (d := d) hyOuter] using hyEq
      exact (Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) hEqShell).symm
    · have hge2 : 2 ≤ ‖x‖ := by linarith
      have hgt2 : 2 < ‖x‖ := lt_of_le_of_ne hge2 hx2.symm
      have hgap : 0 < ‖x‖ - 2 := by linarith
      have hev : ∀ᶠ n in atTop, unitBallApproxEps n < ‖x‖ - 2 := hε (Iio_mem_nhds hgap)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev] with n hn
      have hxgt : 2 + unitBallApproxEps n < ‖x‖ := by linarith
      have hZeroEq :
          smoothUnitBallExtensionApprox (d := d) (unitBallApproxEps n) ψ =ᶠ[𝓝 x]
            unitBallExtension (d := d) ψ := by
        have hNhds :
            {y : E | 2 + unitBallApproxEps n < ‖y‖} ∈ 𝓝 x :=
          (isOpen_lt continuous_const continuous_norm).mem_nhds hxgt
        filter_upwards [hNhds] with y hy
        have hy1 : smoothUnitBallExtensionApprox (d := d) (unitBallApproxEps n) ψ y = 0 := by
          exact smoothUnitBallExtensionApprox_eq_zero_of_norm_ge (d := d)
            (unitBallApproxEps_pos n) (le_of_lt hy)
        have hy2 : unitBallExtension (d := d) ψ y = 0 := by
          have hy2' : 2 ≤ ‖y‖ := by
            have hεpos : 0 < unitBallApproxEps n := unitBallApproxEps_pos n
            linarith
          exact unitBallExtension_eq_zero_of_two_le_norm (d := d) hy2'
        simp [hy1, hy2]
      exact (Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) hZeroEq).symm

def unitBallBadSet (ε : ℝ) : Set E :=
  unitBallBadAnnulusOne (d := d) ε ∪ unitBallBadAnnulusTwo (d := d) ε

noncomputable def smoothUnitBallExtensionFDerivCandidate (ψ : E → ℝ) (x : E) :
    E →L[ℝ] ℝ := by
  classical
  exact
    if ‖x‖ < 1 then
      fderiv ℝ ψ x
    else if x ∈ unitBallOuterShell (d := d) then
      fderiv ℝ (unitBallShellFormula (d := d) ψ) x
    else
      0

noncomputable def smoothUnitBallExtensionGradCandidate (ψ : E → ℝ) : E → E := by
  classical
  exact fun x =>
    WithLp.toLp 2 fun i =>
      smoothUnitBallExtensionFDerivCandidate (d := d) ψ x (EuclideanSpace.single i 1)

omit [NeZero d] in
lemma fderiv_unitBallExtension_eq_zero_of_norm_gt_two
    {ψ : E → ℝ} {x : E} (hx : 2 < ‖x‖) :
    fderiv ℝ (unitBallExtension (d := d) ψ) x = 0 := by
  have hNhds : {y : E | 2 < ‖y‖} ∈ 𝓝 x :=
    (isOpen_lt continuous_const continuous_norm).mem_nhds hx
  have hEq : unitBallExtension (d := d) ψ =ᶠ[𝓝 x] fun _ : E => (0 : ℝ) := by
    filter_upwards [hNhds] with y hy
    exact unitBallExtension_eq_zero_of_two_le_norm (d := d) (le_of_lt hy)
  simpa using (hEq.symm.fderiv_eq).symm

omit [NeZero d] in
lemma smoothUnitBallExtensionGradCandidate_eq_grad_of_not_mem_spheres
    {ψ : E → ℝ} {x : E}
    (hx1 : x ∉ Metric.sphere (0 : E) 1)
    (hx2 : x ∉ Metric.sphere (0 : E) 2) :
    smoothUnitBallExtensionGradCandidate (d := d) ψ x =
      smoothUnitBallExtensionGrad (d := d) ψ x := by
  classical
  unfold smoothUnitBallExtensionGradCandidate smoothUnitBallExtensionGrad
  ext i
  by_cases hlt1 : ‖x‖ < 1
  · have hxball : x ∈ Metric.ball (0 : E) 1 := by
      rwa [Metric.mem_ball, dist_zero_right]
    simpa [smoothUnitBallExtensionFDerivCandidate, hlt1, PiLp.toLp_apply] using
      (congrArg (fun T : E →L[ℝ] ℝ => T (EuclideanSpace.single i 1))
        (fderiv_unitBallExtension_eq_of_mem_ball (d := d) hxball)).symm
  · have hge1 : 1 ≤ ‖x‖ := by linarith
    by_cases hlt2 : ‖x‖ < 2
    · have hgt1 : 1 < ‖x‖ := by
        rw [Metric.mem_sphere, dist_zero_right] at hx1
        have hx1' : (1 : ℝ) ≠ ‖x‖ := by simpa [eq_comm] using hx1
        exact lt_of_le_of_ne hge1 hx1'
      have hxShell : x ∈ unitBallOuterShell (d := d) := by
        constructor <;> linarith
      simpa [smoothUnitBallExtensionFDerivCandidate, hlt1, hxShell, PiLp.toLp_apply] using
        (congrArg (fun T : E →L[ℝ] ℝ => T (EuclideanSpace.single i 1))
          (fderiv_unitBallExtension_eq_shellFormula_of_mem_outerShell (d := d) hxShell)).symm
    · have hge2 : 2 ≤ ‖x‖ := by linarith
      have hgt2 : 2 < ‖x‖ := by
        rw [Metric.mem_sphere, dist_zero_right] at hx2
        have hx2' : (2 : ℝ) ≠ ‖x‖ := by simpa [eq_comm] using hx2
        exact lt_of_le_of_ne hge2 hx2'
      have hnotOuter : x ∉ unitBallOuterShell (d := d) := by
        intro hxOuter
        linarith [hxOuter.2, hge2]
      simpa [smoothUnitBallExtensionFDerivCandidate, hlt1, hnotOuter, PiLp.toLp_apply] using
        (congrArg (fun T : E →L[ℝ] ℝ => T (EuclideanSpace.single i 1))
          (fderiv_unitBallExtension_eq_zero_of_norm_gt_two (d := d) hgt2)).symm

lemma ae_eq_smoothUnitBallExtensionGradCandidate
    {ψ : E → ℝ} :
    smoothUnitBallExtensionGradCandidate (d := d) ψ =ᵐ[volume]
      smoothUnitBallExtensionGrad (d := d) ψ := by
  have hs1 : volume (Metric.sphere (0 : E) 1) = 0 := by
    simpa using (Measure.addHaar_sphere (μ := (volume : Measure E)) (x := (0 : E)) 1)
  have hs2 : volume (Metric.sphere (0 : E) 2) = 0 := by
    simpa using (Measure.addHaar_sphere (μ := (volume : Measure E)) (x := (0 : E)) 2)
  have hs1' : ∀ᵐ x ∂volume, x ∉ Metric.sphere (0 : E) 1 := by
    rw [ae_iff]
    simpa [Metric.sphere, dist_zero_right] using hs1
  have hs2' : ∀ᵐ x ∂volume, x ∉ Metric.sphere (0 : E) 2 := by
    rw [ae_iff]
    simpa [Metric.sphere, dist_zero_right] using hs2
  filter_upwards [hs1', hs2'] with x hx1 hx2
  exact smoothUnitBallExtensionGradCandidate_eq_grad_of_not_mem_spheres (d := d) hx1 hx2

noncomputable def exactUnitBallShellOrZero (ψ : E → ℝ) : E → ℝ := by
  classical
  exact (unitBallOuterShell (d := d)).piecewise (unitBallShellFormula (d := d) ψ) 0

noncomputable def exactUnitBallExtensionModel (ψ : E → ℝ) : E → ℝ := by
  classical
  exact (Metric.closedBall (0 : E) 1).piecewise ψ (exactUnitBallShellOrZero (d := d) ψ)

noncomputable def exactUnitBallShellGradApply (ψ : E → ℝ) (i : Fin d) : E → ℝ := by
  classical
  exact (unitBallOuterShell (d := d)).piecewise
    (fun x => (fderiv ℝ (unitBallShellFormula (d := d) ψ) x) (EuclideanSpace.single i 1))
    0

noncomputable def exactUnitBallExtensionGradApply (ψ : E → ℝ) (i : Fin d) : E → ℝ := by
  classical
  exact (Metric.ball (0 : E) 1).piecewise
    (fun x => (fderiv ℝ ψ x) (EuclideanSpace.single i 1))
    (exactUnitBallShellGradApply (d := d) ψ i)

noncomputable def exactUnitBallExtensionGrad (ψ : E → ℝ) : E → E := by
  classical
  exact fun x => WithLp.toLp 2 fun i => exactUnitBallExtensionGradApply (d := d) ψ i x

omit [NeZero d] in
lemma exactUnitBallShellOrZero_eq_unitBallExtension
    {ψ : E → ℝ} {x : E} (hx : x ∉ Metric.closedBall (0 : E) 1) :
    exactUnitBallShellOrZero (d := d) ψ x = unitBallExtension (d := d) ψ x := by
  classical
  by_cases hOuter : x ∈ unitBallOuterShell (d := d)
  · unfold exactUnitBallShellOrZero
    simp [hOuter, unitBallExtension_eq_shellFormula_of_mem_outerShell (d := d) hOuter]
  · unfold exactUnitBallShellOrZero
    simp [hOuter]
    have hgt1 : 1 < ‖x‖ := by
      rw [Metric.mem_closedBall, dist_zero_right] at hx
      linarith
    have hnorm : 2 ≤ ‖x‖ := by
      by_cases hlt2 : ‖x‖ < 2
      · exact False.elim (hOuter ⟨hgt1, hlt2⟩)
      · exact le_of_not_gt hlt2
    simpa using (unitBallExtension_eq_zero_of_two_le_norm (d := d) (u := ψ) hnorm).symm

omit [NeZero d] in
lemma exactUnitBallExtensionModel_eq_unitBallExtension
    {ψ : E → ℝ} :
    exactUnitBallExtensionModel (d := d) ψ = unitBallExtension (d := d) ψ := by
  classical
  funext x
  by_cases hx : x ∈ Metric.closedBall (0 : E) 1
  · have hnorm : ‖x‖ ≤ 1 := by
      rw [Metric.mem_closedBall, dist_zero_right] at hx
      exact hx
    have hret : unitBallRetraction (d := d) x = x :=
      unitBallRetraction_eq_self_of_norm_le_one (d := d) hnorm
    have hcut : unitBallCutoff (d := d) x = 1 := by
      unfold unitBallCutoff
      rw [max_eq_left (by linarith), min_eq_left (by linarith)]
    unfold exactUnitBallExtensionModel
    simp [hx, unitBallExtension, hret, hcut]
  · unfold exactUnitBallExtensionModel
    simp [hx, exactUnitBallShellOrZero_eq_unitBallExtension (d := d) hx]

omit [NeZero d] in
lemma continuousOn_unitBallShellFormula_outerShell
    {ψ : E → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) :
    ContinuousOn (unitBallShellFormula (d := d) ψ) (unitBallOuterShell (d := d)) := by
  intro x hx
  have hx0 : x ≠ (0 : E) := by
    have : 0 < ‖x‖ := by linarith [hx.1]
    intro hx0
    simpa [hx0] using this.ne'
  exact (contDiffAt_unitBallShellFormula (d := d) hψ hx0).continuousAt.continuousWithinAt

omit [NeZero d] in
lemma measurable_exactUnitBallShellOrZero
    {ψ : E → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) :
    Measurable (exactUnitBallShellOrZero (d := d) ψ) := by
  classical
  unfold exactUnitBallShellOrZero
  refine ContinuousOn.measurable_piecewise
    (hf := continuousOn_unitBallShellFormula_outerShell (d := d) hψ)
    (hg := continuousOn_const)
    measurableSet_unitBallOuterShell

omit [NeZero d] in
lemma measurable_exactUnitBallExtensionModel
    {ψ : E → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) :
    Measurable (exactUnitBallExtensionModel (d := d) ψ) := by
  classical
  unfold exactUnitBallExtensionModel
  exact Measurable.piecewise Metric.isClosed_closedBall.measurableSet
    hψ.continuous.measurable (measurable_exactUnitBallShellOrZero (d := d) hψ)

omit [NeZero d] in
lemma continuousOn_exactUnitBallShellGradApply
    {ψ : E → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (i : Fin d) :
    ContinuousOn
      (fun x => (fderiv ℝ (unitBallShellFormula (d := d) ψ) x) (EuclideanSpace.single i 1))
      (unitBallOuterShell (d := d)) := by
  intro x hx
  have hx0 : x ≠ (0 : E) := by
    have : 0 < ‖x‖ := by linarith [hx.1]
    intro hx0
    simpa [hx0] using this.ne'
  exact ((contDiffAt_unitBallShellFormula (d := d) hψ hx0).continuousAt_fderiv
      (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0)).clm_apply continuousAt_const |>.continuousWithinAt

omit [NeZero d] in
lemma measurable_exactUnitBallShellGradApply
    {ψ : E → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (i : Fin d) :
    Measurable (exactUnitBallShellGradApply (d := d) ψ i) := by
  classical
  unfold exactUnitBallShellGradApply
  refine ContinuousOn.measurable_piecewise
    (hf := continuousOn_exactUnitBallShellGradApply (d := d) hψ i)
    (hg := continuousOn_const)
    measurableSet_unitBallOuterShell

omit [NeZero d] in
lemma measurable_exactUnitBallExtensionGradApply
    {ψ : E → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (i : Fin d) :
    Measurable (exactUnitBallExtensionGradApply (d := d) ψ i) := by
  classical
  unfold exactUnitBallExtensionGradApply
  have hball :
      Measurable (fun x => (fderiv ℝ ψ x) (EuclideanSpace.single i 1)) := by
    exact ((hψ.continuous_fderiv (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0)).clm_apply
      continuous_const).measurable
  exact Measurable.piecewise Metric.isOpen_ball.measurableSet
    hball (measurable_exactUnitBallShellGradApply (d := d) hψ i)

omit [NeZero d] in
lemma exactUnitBallExtensionGradApply_eq_smoothUnitBallExtensionGradCandidate
    {ψ : E → ℝ} (i : Fin d) :
    exactUnitBallExtensionGradApply (d := d) ψ i =
      fun x => smoothUnitBallExtensionGradCandidate (d := d) ψ x i := by
  classical
  funext x
  by_cases hxball : x ∈ Metric.ball (0 : E) 1
  · have hlt : ‖x‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hxball
    simp [exactUnitBallExtensionGradApply, smoothUnitBallExtensionGradCandidate,
      smoothUnitBallExtensionFDerivCandidate, hxball, hlt, PiLp.toLp_apply]
  · by_cases hOuter : x ∈ unitBallOuterShell (d := d)
    · have hnotlt : ¬ ‖x‖ < 1 := by
        intro hlt
        exact hxball (by simpa [Metric.mem_ball, dist_zero_right] using hlt)
      simp [exactUnitBallExtensionGradApply, exactUnitBallShellGradApply,
        smoothUnitBallExtensionGradCandidate, smoothUnitBallExtensionFDerivCandidate,
        hxball, hOuter, hnotlt, PiLp.toLp_apply]
    · have hnotlt : ¬ ‖x‖ < 1 := by
        intro hlt
        exact hxball (by simpa [Metric.mem_ball, dist_zero_right] using hlt)
      simp [exactUnitBallExtensionGradApply, exactUnitBallShellGradApply,
        smoothUnitBallExtensionGradCandidate, smoothUnitBallExtensionFDerivCandidate,
        hxball, hOuter, hnotlt, PiLp.toLp_apply]

lemma ae_eq_exactUnitBallExtensionGrad
    {ψ : E → ℝ} :
    exactUnitBallExtensionGrad (d := d) ψ =ᵐ[volume]
      smoothUnitBallExtensionGrad (d := d) ψ := by
  classical
  have hcomp : exactUnitBallExtensionGrad (d := d) ψ =ᵐ[volume]
      smoothUnitBallExtensionGradCandidate (d := d) ψ :=
    Filter.Eventually.of_forall fun x => by
      ext i
      simpa [exactUnitBallExtensionGrad] using
        congrFun
          (exactUnitBallExtensionGradApply_eq_smoothUnitBallExtensionGradCandidate
            (d := d) (ψ := ψ) i) x
  exact hcomp.trans (ae_eq_smoothUnitBallExtensionGradCandidate (d := d) (ψ := ψ))

omit [NeZero d] in
lemma measurableSet_unitBallBadSet (ε : ℝ) :
    MeasurableSet (unitBallBadSet (d := d) ε) := by
  unfold unitBallBadSet
  exact (measurableSet_unitBallBadAnnulusOne (d := d) ε).union
    (measurableSet_unitBallBadAnnulusTwo (d := d) ε)

omit [NeZero d] in
lemma eventually_not_mem_unitBallBadSet {x : E}
    (hx1 : ‖x‖ ≠ 1) (hx2 : ‖x‖ ≠ 2) :
    ∀ᶠ n in atTop, x ∉ unitBallBadSet (d := d) (unitBallApproxEps n) := by
  by_cases hlt1 : ‖x‖ < 1
  · have hgap : 0 < 1 - ‖x‖ := by linarith
    have hev : ∀ᶠ n in atTop, unitBallApproxEps n < 1 - ‖x‖ :=
      tendsto_unitBallApproxEps (Iio_mem_nhds hgap)
    filter_upwards [hev] with n hn
    intro hxbad
    rcases hxbad with hxbad | hxbad
    · linarith [hxbad.1]
    · linarith [hxbad.1]
  · have hge1 : 1 ≤ ‖x‖ := by linarith
    by_cases hlt2 : ‖x‖ < 2
    · have hgt1 : 1 < ‖x‖ := by
        have hne1 : 1 ≠ ‖x‖ := by
          intro hEq
          exact hx1 (by simpa [Metric.mem_sphere, dist_zero_right, eq_comm] using hEq)
        exact lt_of_le_of_ne hge1 hne1
      let δ : ℝ := min (‖x‖ - 1) (2 - ‖x‖)
      have hδ : 0 < δ := by
        dsimp [δ]
        exact lt_min (sub_pos.mpr hgt1) (sub_pos.mpr hlt2)
      have hev : ∀ᶠ n in atTop, unitBallApproxEps n < δ :=
        tendsto_unitBallApproxEps (Iio_mem_nhds hδ)
      filter_upwards [hev] with n hn
      intro hxbad
      rcases hxbad with hxbad | hxbad
      · dsimp [δ] at hn
        have h1 : unitBallApproxEps n < ‖x‖ - 1 := lt_of_lt_of_le hn (min_le_left _ _)
        have h2 : unitBallApproxEps n < 2 - ‖x‖ := lt_of_lt_of_le hn (min_le_right _ _)
        linarith [hxbad.1, hxbad.2, h1, h2]
      · dsimp [δ] at hn
        have h2 : unitBallApproxEps n < 2 - ‖x‖ := lt_of_lt_of_le hn (min_le_right _ _)
        linarith [hxbad.1, h2]
    · have hge2 : 2 ≤ ‖x‖ := by linarith
      have hgt2 : 2 < ‖x‖ := by
        have hne2 : 2 ≠ ‖x‖ := by
          intro hEq
          exact hx2 (by simpa [Metric.mem_sphere, dist_zero_right, eq_comm] using hEq)
        exact lt_of_le_of_ne hge2 hne2
      have hgap : 0 < ‖x‖ - 2 := by linarith
      have hev : ∀ᶠ n in atTop, unitBallApproxEps n < ‖x‖ - 2 :=
        tendsto_unitBallApproxEps (Iio_mem_nhds hgap)
      filter_upwards [hev] with n hn
      intro hxbad
      rcases hxbad with hxbad | hxbad
      · linarith [hxbad.2, hn]
      · linarith [hxbad.2, hn]

lemma tendsto_measure_unitBallBadSet :
    Tendsto (fun n => volume (unitBallBadSet (d := d) (unitBallApproxEps n)))
      atTop (nhds 0) := by
  have hle :
      (fun n => volume (unitBallBadSet (d := d) (unitBallApproxEps n))) ≤
        fun n =>
          volume (unitBallBadAnnulusOne (d := d) (unitBallApproxEps n)) +
            volume (unitBallBadAnnulusTwo (d := d) (unitBallApproxEps n)) := by
    intro n
    exact measure_union_le _ _
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (g := fun _ : ℕ => (0 : ℝ≥0∞))
    (h := fun n =>
      volume (unitBallBadAnnulusOne (d := d) (unitBallApproxEps n)) +
        volume (unitBallBadAnnulusTwo (d := d) (unitBallApproxEps n)))
    tendsto_const_nhds
    ?_
    (fun _ => bot_le)
    hle
  simpa [unitBallBadSet] using
    (tendsto_measure_unitBallBadAnnulusOne (d := d)).add
      (tendsto_measure_unitBallBadAnnulusTwo (d := d))

omit [NeZero d] in
lemma smoothUnitBallExtensionApprox_eq_unitBallExtension_of_not_mem_badSet
    {ψ : E → ℝ} {n : ℕ} {x : E}
    (hx : x ∉ unitBallBadSet (d := d) (unitBallApproxEps n)) :
    smoothUnitBallExtensionApprox (d := d) (unitBallApproxEps n) ψ x =
      unitBallExtension (d := d) ψ x := by
  let ε := unitBallApproxEps n
  have hε : 0 < unitBallApproxEps n := unitBallApproxEps_pos n
  have hx1 : x ∉ unitBallBadAnnulusOne (d := d) (unitBallApproxEps n) := by
    intro hx1
    exact hx (Or.inl hx1)
  have hx2 : x ∉ unitBallBadAnnulusTwo (d := d) (unitBallApproxEps n) := by
    intro hx2
    exact hx (Or.inr hx2)
  by_cases hinner : ‖x‖ ≤ 1 - ε
  · exact smoothUnitBallExtensionApprox_eq_of_norm_le_innerCore (d := d) hε hinner
  · by_cases hshell : 1 + ε ≤ ‖x‖ ∧ ‖x‖ ≤ 2 - ε
    · exact smoothUnitBallExtensionApprox_eq_of_shellCore_closed (d := d) hε hshell.1 hshell.2
    · have hnotInner : 1 - ε < ‖x‖ := lt_of_not_ge hinner
      have hnorm_ge : 2 + ε ≤ ‖x‖ := by
        by_contra hfar
        have hfar' : ‖x‖ < 2 + ε := by linarith
        by_cases hlt : ‖x‖ < 1 + ε
        · exact hx1 ⟨hnotInner, hlt⟩
        · have hge : 1 + ε ≤ ‖x‖ := le_of_not_gt hlt
          by_cases hmid : ‖x‖ ≤ 2 - ε
          · exact hshell ⟨hge, hmid⟩
          · exact hx2 ⟨lt_of_not_ge hmid, hfar'⟩
      exact smoothUnitBallExtensionApprox_eq_of_norm_ge (d := d) hε hnorm_ge

omit [NeZero d] in
lemma isCompact_sphereOneControl : IsCompact (sphereOneControl (d := d)) := by
  have hclosed : IsClosed (sphereOneControl (d := d)) := by
    unfold sphereOneControl
    exact (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  refine (isCompact_closedBall (0 : E) (5 / 4 : ℝ)).of_isClosed_subset hclosed ?_
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  exact hx.2

omit [NeZero d] in
lemma isCompact_sphereTwoControl : IsCompact (sphereTwoControl (d := d)) := by
  have hclosed : IsClosed (sphereTwoControl (d := d)) := by
    unfold sphereTwoControl
    exact (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  refine (isCompact_closedBall (0 : E) (9 / 4 : ℝ)).of_isClosed_subset hclosed ?_
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  exact hx.2

omit [NeZero d] in
theorem exists_fderiv_bound_on_compact
    {f : E → ℝ} {K U : Set E}
    (hK : IsCompact K) (hKU : K ⊆ U)
    (hcd : ∀ x ∈ U, ContDiffAt ℝ 1 f x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ‖fderiv ℝ f x‖ ≤ C := by
  have hcontU : ContinuousOn (fun x => fderiv ℝ f x) U := by
    intro x hx
    exact ((hcd x hx).continuousAt_fderiv (by simp : (1 : WithTop ℕ∞) ≠ 0)).continuousWithinAt
  rcases IsCompact.exists_bound_of_continuousOn hK (hcontU.mono hKU) with ⟨C, hC⟩
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro x hx
  exact (hC x hx).trans (le_max_left _ _)

omit [NeZero d] in
theorem exists_norm_bound_on_compact
    {f : E → ℝ} {K U : Set E}
    (hK : IsCompact K) (hKU : K ⊆ U)
    (hcont : ContinuousOn f U) :
    ∃ C : ℝ, ∀ x ∈ K, ‖f x‖ ≤ C := by
  rcases IsCompact.exists_bound_of_continuousOn hK (hcont.mono hKU) with ⟨C, hC⟩
  refine ⟨max C 0, ?_⟩
  intro x hx
  exact (hC x hx).trans (le_max_left _ _)

omit [NeZero d] in
lemma unitBallShellFormula_eq_on_sphereOne
    {ψ : E → ℝ} {x : E} (hx : x ∈ Metric.sphere (0 : E) 1) :
    unitBallShellFormula (d := d) ψ x = ψ x := by
  unfold unitBallShellFormula
  rw [EuclideanGeometry.inversion_of_mem_sphere hx]
  rw [Metric.mem_sphere, dist_zero_right] at hx
  simp [hx]
  ring

omit [NeZero d] in
lemma unitBallShellFormula_eq_zero_on_sphereTwo
    {ψ : E → ℝ} {x : E} (hx : x ∈ Metric.sphere (0 : E) 2) :
    unitBallShellFormula (d := d) ψ x = 0 := by
  unfold unitBallShellFormula
  rw [Metric.mem_sphere, dist_zero_right] at hx
  simp [hx]

omit [NeZero d] in
theorem exists_shellSubPsi_fderiv_bound
    {ψ : E → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ x ∈ sphereOneControl (d := d),
        ‖fderiv ℝ (fun y => unitBallShellFormula (d := d) ψ y - ψ y) x‖ ≤ C := by
  let f : E → ℝ := fun y => unitBallShellFormula (d := d) ψ y - ψ y
  have hsubset : sphereOneControl (d := d) ⊆ {x : E | x ≠ 0} := by
    intro x hx
    have : 0 < ‖x‖ := by linarith [hx.1]
    intro hx0
    simpa [hx0] using this.ne'
  rcases exists_fderiv_bound_on_compact (d := d)
      (f := f) (K := sphereOneControl (d := d)) (U := {x : E | x ≠ 0})
      isCompact_sphereOneControl hsubset
      (fun x hx =>
        ((contDiffAt_unitBallShellFormula (d := d) hψ hx).of_le (by norm_num)).sub
          ((hψ.contDiffAt).of_le (by norm_num))) with ⟨C, hC_nonneg, hC⟩
  exact ⟨C, hC_nonneg, hC⟩

omit [NeZero d] in
theorem exists_shellFormula_fderiv_bound
    {ψ : E → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ x ∈ sphereTwoControl (d := d),
        ‖fderiv ℝ (unitBallShellFormula (d := d) ψ) x‖ ≤ C := by
  have hsubset : sphereTwoControl (d := d) ⊆ {x : E | x ≠ 0} := by
    intro x hx
    have : 0 < ‖x‖ := by linarith [hx.1]
    intro hx0
    simpa [hx0] using this.ne'
  rcases exists_fderiv_bound_on_compact (d := d)
      (f := unitBallShellFormula (d := d) ψ) (K := sphereTwoControl (d := d))
      (U := {x : E | x ≠ 0}) isCompact_sphereTwoControl hsubset
      (fun x hx => (contDiffAt_unitBallShellFormula (d := d) hψ hx).of_le (by norm_num))
      with ⟨C, hC_nonneg, hC⟩
  exact ⟨C, hC_nonneg, hC⟩

def sphereOneRadial (x : E) : E :=
  (‖x‖)⁻¹ • x

def sphereTwoRadial (x : E) : E :=
  (2 / ‖x‖) • x

omit [NeZero d] in
lemma mem_sphereOneRadial_of_mem_badAnnulusOne {ε : ℝ} (hε : ε < 1) {x : E}
    (hx : x ∈ unitBallBadAnnulusOne (d := d) ε) :
    sphereOneRadial x ∈ Metric.sphere (0 : E) 1 := by
  have hxnorm : 0 < ‖x‖ := by linarith [hx.1, hε]
  have hx0 : ‖x‖ ≠ 0 := ne_of_gt hxnorm
  rw [Metric.mem_sphere, dist_zero_right, sphereOneRadial, norm_smul, Real.norm_of_nonneg
    (by positivity),
    inv_mul_cancel₀ hx0]

omit [NeZero d] in
lemma mem_sphereTwoRadial_of_mem_badAnnulusTwo {ε : ℝ} (hε : ε < 2) {x : E}
    (hx : x ∈ unitBallBadAnnulusTwo (d := d) ε) :
    sphereTwoRadial x ∈ Metric.sphere (0 : E) 2 := by
  have hxnorm : 0 < ‖x‖ := by linarith [hx.1, hε]
  have hx0 : ‖x‖ ≠ 0 := ne_of_gt hxnorm
  rw [Metric.mem_sphere, dist_zero_right, sphereTwoRadial, norm_smul, Real.norm_eq_abs]
  have hmul : |2 / ‖x‖| * ‖x‖ = 2 := by
    rw [abs_of_nonneg (by positivity)]
    field_simp [hx0]
  simpa using hmul

omit [NeZero d] in
lemma dist_sphereOneRadial_le_of_mem_badAnnulusOne {ε : ℝ} {x : E}
    (hε' : ε < 1) (hx : x ∈ unitBallBadAnnulusOne (d := d) ε) :
    dist x (sphereOneRadial x) ≤ ε := by
  have hxnorm : 0 < ‖x‖ := by linarith [hx.1, hε']
  have hx0 : ‖x‖ ≠ 0 := ne_of_gt hxnorm
  have hsub : x - ‖x‖⁻¹ • x = (1 - ‖x‖⁻¹) • x := by
    simp [sub_eq_add_neg, add_smul, one_smul]
  calc
    dist x (sphereOneRadial x) = |‖x‖ - 1| := by
      rw [dist_eq_norm, sphereOneRadial, hsub, norm_smul, Real.norm_eq_abs]
      have hmul : (1 - ‖x‖⁻¹) * ‖x‖ = ‖x‖ - 1 := by
        field_simp [hx0]
      calc
        |1 - ‖x‖⁻¹| * ‖x‖ = |1 - ‖x‖⁻¹| * |‖x‖| := by
          rw [abs_of_nonneg (norm_nonneg _)]
        _ = |(1 - ‖x‖⁻¹) * ‖x‖| := by rw [← abs_mul]
        _ = |‖x‖ - 1| := by rw [hmul]
    _ ≤ ε := by
      rw [abs_sub_le_iff]
      constructor <;> linarith [hx.1, hx.2]

omit [NeZero d] in
lemma dist_sphereTwoRadial_le_of_mem_badAnnulusTwo {ε : ℝ} {x : E}
    (hε' : ε < 2) (hx : x ∈ unitBallBadAnnulusTwo (d := d) ε) :
    dist x (sphereTwoRadial x) ≤ ε := by
  have hxnorm : 0 < ‖x‖ := by linarith [hx.1, hε']
  have hx0 : ‖x‖ ≠ 0 := ne_of_gt hxnorm
  have hsub : x - (2 / ‖x‖) • x = (1 - 2 / ‖x‖) • x := by
    simp [sub_eq_add_neg, add_smul, one_smul]
  calc
    dist x (sphereTwoRadial x) = |‖x‖ - 2| := by
      rw [dist_eq_norm, sphereTwoRadial, hsub, norm_smul, Real.norm_eq_abs]
      have hmul : (1 - 2 / ‖x‖) * ‖x‖ = ‖x‖ - 2 := by
        field_simp [hx0]
      calc
        |1 - 2 / ‖x‖| * ‖x‖ = |1 - 2 / ‖x‖| * |‖x‖| := by
          rw [abs_of_nonneg (norm_nonneg _)]
        _ = |(1 - 2 / ‖x‖) * ‖x‖| := by rw [← abs_mul]
        _ = |‖x‖ - 2| := by rw [hmul]
    _ ≤ ε := by
      rw [abs_sub_le_iff]
      constructor <;> linarith [hx.1, hx.2]

omit [NeZero d] in
lemma closedBall_sphereOneRadial_subset_control {ε : ℝ} {x : E}
    (hε : ε ≤ (1 / 5 : ℝ)) (hx : x ∈ unitBallBadAnnulusOne (d := d) ε) :
    Metric.closedBall (sphereOneRadial x) ε ⊆ sphereOneControl (d := d) := by
  intro z hz
  have hy : sphereOneRadial x ∈ Metric.sphere (0 : E) 1 :=
    mem_sphereOneRadial_of_mem_badAnnulusOne (d := d) (by linarith) hx
  rw [Metric.mem_sphere, dist_zero_right] at hy
  rw [Metric.mem_closedBall, dist_eq_norm] at hz
  constructor
  · have hlow : ‖z‖ ≥ 1 - ε := by
      have hdist : |‖z‖ - 1| ≤ ε := by
        simpa [hy] using le_trans (abs_norm_sub_norm_le z (sphereOneRadial x)) hz
      rw [abs_sub_le_iff] at hdist
      linarith [hdist.1]
    linarith
  · have hupp : ‖z‖ ≤ 1 + ε := by
      have hdist : |‖z‖ - 1| ≤ ε := by
        simpa [hy] using le_trans (abs_norm_sub_norm_le z (sphereOneRadial x)) hz
      rw [abs_sub_le_iff] at hdist
      linarith [hdist.2]
    linarith

omit [NeZero d] in
lemma closedBall_sphereTwoRadial_subset_control {ε : ℝ} {x : E}
    (hε : ε ≤ (1 / 5 : ℝ)) (hx : x ∈ unitBallBadAnnulusTwo (d := d) ε) :
    Metric.closedBall (sphereTwoRadial x) ε ⊆ sphereTwoControl (d := d) := by
  intro z hz
  have hy : sphereTwoRadial x ∈ Metric.sphere (0 : E) 2 :=
    mem_sphereTwoRadial_of_mem_badAnnulusTwo (d := d) (by linarith) hx
  rw [Metric.mem_sphere, dist_zero_right] at hy
  rw [Metric.mem_closedBall, dist_eq_norm] at hz
  constructor
  · have hlow : ‖z‖ ≥ 2 - ε := by
      have hdist : |‖z‖ - 2| ≤ ε := by
        simpa [hy] using le_trans (abs_norm_sub_norm_le z (sphereTwoRadial x)) hz
      rw [abs_sub_le_iff] at hdist
      linarith [hdist.1]
    linarith
  · have hupp : ‖z‖ ≤ 2 + ε := by
      have hdist : |‖z‖ - 2| ≤ ε := by
        simpa [hy] using le_trans (abs_norm_sub_norm_le z (sphereTwoRadial x)) hz
      rw [abs_sub_le_iff] at hdist
      linarith [hdist.2]
    linarith

-- Helper: cancels ε in the product bound (Cerr * ε) * (M / (2 * ε)) = Cerr * (M / 2)
lemma product_bound_cancel_eps {Cder Cerr ε M : ℝ} (hε : 0 < ε) :
    1 * Cder + (Cerr * ε) * (M / (2 * ε)) ≤ Cder + Cerr * (M / 2) := by
  have key : (Cerr * ε) * (M / (2 * ε)) = Cerr * (M / 2) := by
    field_simp [hε.ne']
  linarith [key]

-- Mean-value bound in a form convenient for the approximation estimates below.
omit [NeZero d] in
lemma norm_sub_le_of_fderiv_bound_closedBall
    {f : E → ℝ} {C : ℝ} {y : E} {ε : ℝ} {x : E}
    (hf : ∀ z ∈ Metric.closedBall y ε, DifferentiableAt ℝ f z)
    (hbound : ∀ z ∈ Metric.closedBall y ε, ‖fderiv ℝ f z‖ ≤ C)
    (hx : x ∈ Metric.closedBall y ε)
    (hε : 0 ≤ ε) :
    ‖f x - f y‖ ≤ C * ‖x - y‖ := by
  have hymem : y ∈ Metric.closedBall y ε := Metric.mem_closedBall_self hε
  have h := (convex_closedBall y ε).norm_image_sub_le_of_norm_fderiv_le hf hbound hymem hx
  simpa [norm_sub_rev] using h

-- Inner proof extracted to a standalone lemma to keep the proof context small.
-- elaboration budget for chained fderiv bound on shell annulus
omit [NeZero d] in
lemma shellSubPsi_error_bound_at
    {ψ : E → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    {C : ℝ} (hC_nonneg : 0 ≤ C) (hC : ∀ x ∈ sphereOneControl (d := d),
      ‖fderiv ℝ (fun y => unitBallShellFormula (d := d) ψ y - ψ y) x‖ ≤ C)
    {n : ℕ} {x : E} (hx : x ∈ unitBallBadAnnulusOne (d := d) (unitBallApproxEps n)) :
    ‖unitBallShellFormula (d := d) ψ x - ψ x‖ ≤ C * unitBallApproxEps n := by
  have hsubset := closedBall_sphereOneRadial_subset_control (d := d)
    (unitBallApproxEps_le_one_fifth n) hx
  have hDiffAt : ∀ z ∈ Metric.closedBall (sphereOneRadial x) (unitBallApproxEps n),
      DifferentiableAt ℝ (fun w => unitBallShellFormula (d := d) ψ w - ψ w) z :=
    fun z hz => by
      have hznz : z ≠ (0 : E) := by
        have : 0 < ‖z‖ := by linarith [(hsubset hz).1]
        intro hz0; simpa [hz0] using this.ne'
      exact DifferentiableAt.sub
        ((contDiffAt_unitBallShellFormula (d := d) hψ hznz).differentiableAt (by simp))
        (hψ.differentiable (by simp) |>.differentiableAt)
  have hdist : dist x (sphereOneRadial x) ≤ unitBallApproxEps n :=
    dist_sphereOneRadial_le_of_mem_badAnnulusOne (d := d)
      (unitBallApproxEps_lt_one n) hx
  have hxmem : x ∈ Metric.closedBall (sphereOneRadial x) (unitBallApproxEps n) :=
    Metric.mem_closedBall.mpr hdist
  have hmvt := norm_sub_le_of_fderiv_bound_closedBall (d := d)
    hDiffAt (fun z hz => hC z (hsubset hz)) hxmem (le_of_lt (unitBallApproxEps_pos n))
  have hy0 : unitBallShellFormula (d := d) ψ (sphereOneRadial x) - ψ (sphereOneRadial x) = 0 :=
    by simp [unitBallShellFormula_eq_on_sphereOne (d := d)
      (mem_sphereOneRadial_of_mem_badAnnulusOne (d := d) (unitBallApproxEps_lt_one n) hx)]
  rw [hy0, sub_zero] at hmvt
  calc
    ‖unitBallShellFormula (d := d) ψ x - ψ x‖ ≤ C * ‖x - sphereOneRadial x‖ := hmvt
    _ = C * dist x (sphereOneRadial x) := by rw [dist_eq_norm]
    _ ≤ C * unitBallApproxEps n := by gcongr

omit [NeZero d] in
theorem exists_shellSubPsi_error_bound
    {ψ : E → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ n x, x ∈ unitBallBadAnnulusOne (d := d) (unitBallApproxEps n) →
        ‖unitBallShellFormula (d := d) ψ x - ψ x‖ ≤ C * unitBallApproxEps n := by
  rcases exists_shellSubPsi_fderiv_bound (d := d) hψ with ⟨C, hC_nonneg, hC⟩
  exact ⟨C, hC_nonneg, fun n x hx => shellSubPsi_error_bound_at (d := d) hψ hC_nonneg hC hx⟩

omit [NeZero d] in
lemma shellFormula_error_bound_at
    {ψ : E → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    {C : ℝ} (hC_nonneg : 0 ≤ C) (hC : ∀ x ∈ sphereTwoControl (d := d),
      ‖fderiv ℝ (unitBallShellFormula (d := d) ψ) x‖ ≤ C)
    {n : ℕ} {x : E} (hx : x ∈ unitBallBadAnnulusTwo (d := d) (unitBallApproxEps n)) :
    ‖unitBallShellFormula (d := d) ψ x‖ ≤ C * unitBallApproxEps n := by
  have hsubset := closedBall_sphereTwoRadial_subset_control (d := d)
    (unitBallApproxEps_le_one_fifth n) hx
  have hDiffAt : ∀ z ∈ Metric.closedBall (sphereTwoRadial x) (unitBallApproxEps n),
      DifferentiableAt ℝ (unitBallShellFormula (d := d) ψ) z :=
    fun z hz => by
      have hznz : z ≠ (0 : E) := by
        have : 0 < ‖z‖ := by linarith [(hsubset hz).1]
        intro hz0; simpa [hz0] using this.ne'
      exact (contDiffAt_unitBallShellFormula (d := d) hψ hznz).differentiableAt (by simp)
  have hdist : dist x (sphereTwoRadial x) ≤ unitBallApproxEps n :=
    dist_sphereTwoRadial_le_of_mem_badAnnulusTwo (d := d)
      (by linarith [unitBallApproxEps_lt_one n]) hx
  have hxmem : x ∈ Metric.closedBall (sphereTwoRadial x) (unitBallApproxEps n) :=
    Metric.mem_closedBall.mpr hdist
  have hmvt := norm_sub_le_of_fderiv_bound_closedBall (d := d)
    hDiffAt (fun z hz => hC z (hsubset hz)) hxmem (le_of_lt (unitBallApproxEps_pos n))
  have hy0 : unitBallShellFormula (d := d) ψ (sphereTwoRadial x) = 0 :=
    unitBallShellFormula_eq_zero_on_sphereTwo (d := d)
      (mem_sphereTwoRadial_of_mem_badAnnulusTwo (d := d) (by linarith [unitBallApproxEps_lt_one n])
        hx)
  rw [hy0, sub_zero] at hmvt
  calc
    ‖unitBallShellFormula (d := d) ψ x‖ ≤ C * ‖x - sphereTwoRadial x‖ := hmvt
    _ = C * dist x (sphereTwoRadial x) := by rw [dist_eq_norm]
    _ ≤ C * unitBallApproxEps n := by gcongr

omit [NeZero d] in
theorem exists_shellFormula_error_bound
    {ψ : E → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ n x, x ∈ unitBallBadAnnulusTwo (d := d) (unitBallApproxEps n) →
        ‖unitBallShellFormula (d := d) ψ x‖ ≤ C * unitBallApproxEps n := by
  rcases exists_shellFormula_fderiv_bound (d := d) hψ with ⟨C, hC_nonneg, hC⟩
  exact ⟨C, hC_nonneg, fun n x hx => shellFormula_error_bound_at (d := d) hψ hC_nonneg hC hx⟩

-- elaboration budget for bad-set indicator error bound assembly
omit [NeZero d] in
theorem exists_fun_error_bound_badSet
    {ψ : E → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ n x,
        ‖smoothUnitBallExtensionApprox (d := d) (unitBallApproxEps n) ψ x -
            exactUnitBallExtensionModel (d := d) ψ x‖
          ≤ (unitBallBadSet (d := d) (unitBallApproxEps n)).indicator (fun _ => C) x := by
  rcases exists_shellSubPsi_error_bound (d := d) hψ with ⟨C1, hC1_nonneg, hC1⟩
  rcases exists_shellFormula_error_bound (d := d) hψ with ⟨C2, hC2_nonneg, hC2⟩
  refine ⟨max (C1 / 5) (C2 / 5), by positivity, ?_⟩
  intro n x
  by_cases hbad : x ∈ unitBallBadSet (d := d) (unitBallApproxEps n)
  · rw [Set.indicator_of_mem hbad]
    rcases hbad with hx1 | hx2
    · have hεsmall : unitBallApproxEps n ≤ (1 / 5 : ℝ) := unitBallApproxEps_le_one_fifth n
      have hxball2 : x ∈ Metric.ball (0 : E) (2 - unitBallApproxEps n) := by
        rw [Metric.mem_ball, dist_zero_right]; linarith [hx1.2, hεsmall]
      have hβ2 : sphereTwoBlend (d := d) (unitBallApproxEps n) x = 1 :=
        sphereTwoBlend_eq_one_of_mem_ball (d := d) (unitBallApproxEps_pos n) hxball2
      by_cases hxle1 : ‖x‖ ≤ 1
      · have hxclosed : x ∈ Metric.closedBall (0 : E) 1 := by
          rw [Metric.mem_closedBall, dist_zero_right]; exact hxle1
        have hEq :
            smoothUnitBallExtensionApprox (d := d) (unitBallApproxEps n) ψ x -
              exactUnitBallExtensionModel (d := d) ψ x =
              sphereOneBlend (d := d) (unitBallApproxEps n) x *
                (unitBallShellFormula (d := d) ψ x - ψ x) := by
          unfold smoothUnitBallExtensionApprox exactUnitBallExtensionModel exactUnitBallShellOrZero
          simp [hβ2, hxclosed, sub_eq_add_neg]; ring
        calc ‖smoothUnitBallExtensionApprox (d := d) (unitBallApproxEps n) ψ x -
              exactUnitBallExtensionModel (d := d) ψ x‖
              = ‖sphereOneBlend (d := d) (unitBallApproxEps n) x *
                  (unitBallShellFormula (d := d) ψ x - ψ x)‖ := by rw [hEq]
          _ ≤ ‖unitBallShellFormula (d := d) ψ x - ψ x‖ := by
                rw [norm_mul, Real.norm_eq_abs]
                nlinarith [abs_of_nonneg
                  (sphereOneBlend_nonneg (d := d) (ε := unitBallApproxEps n) (x := x)),
                  sphereOneBlend_le_one (d := d) (ε := unitBallApproxEps n) (x := x),
                  norm_nonneg (unitBallShellFormula (d := d) ψ x - ψ x)]
          _ ≤ C1 * unitBallApproxEps n := hC1 n x hx1
          _ ≤ max (C1 / 5) (C2 / 5) := by
                have := unitBallApproxEps_le_one_fifth n
                exact le_trans (by nlinarith [hC1_nonneg]) (le_max_left _ _)
      · have hxOuter : x ∈ unitBallOuterShell (d := d) :=
          ⟨by linarith, by linarith [hx1.2, hεsmall]⟩
        have hEq :
            smoothUnitBallExtensionApprox (d := d) (unitBallApproxEps n) ψ x -
              exactUnitBallExtensionModel (d := d) ψ x =
              (1 - sphereOneBlend (d := d) (unitBallApproxEps n) x) *
                (ψ x - unitBallShellFormula (d := d) ψ x) := by
          unfold smoothUnitBallExtensionApprox exactUnitBallExtensionModel exactUnitBallShellOrZero
          simp [hβ2, hxOuter, hxle1, sub_eq_add_neg]; ring
        calc ‖smoothUnitBallExtensionApprox (d := d) (unitBallApproxEps n) ψ x -
              exactUnitBallExtensionModel (d := d) ψ x‖
              = ‖(1 - sphereOneBlend (d := d) (unitBallApproxEps n) x) *
                  (ψ x - unitBallShellFormula (d := d) ψ x)‖ := by rw [hEq]
          _ ≤ ‖ψ x - unitBallShellFormula (d := d) ψ x‖ := by
                rw [norm_mul, Real.norm_eq_abs]
                have h1 : |1 - sphereOneBlend (d := d) (unitBallApproxEps n) x| ≤ 1 := by
                  have hle : (0 : ℝ) ≤ 1 - sphereOneBlend (d := d) (unitBallApproxEps n) x := by
                    linarith [sphereOneBlend_le_one (d := d) (ε := unitBallApproxEps n) (x := x)]
                  rw [abs_of_nonneg hle]
                  linarith [sphereOneBlend_nonneg (d := d) (ε := unitBallApproxEps n) (x := x)]
                nlinarith [norm_nonneg (ψ x - unitBallShellFormula (d := d) ψ x)]
          _ = ‖unitBallShellFormula (d := d) ψ x - ψ x‖ := norm_sub_rev _ _
          _ ≤ C1 * unitBallApproxEps n := hC1 n x hx1
          _ ≤ max (C1 / 5) (C2 / 5) := by
                have := unitBallApproxEps_le_one_fifth n
                exact le_trans (by nlinarith [hC1_nonneg]) (le_max_left _ _)
    · have hεsmall : unitBallApproxEps n ≤ (1 / 5 : ℝ) := unitBallApproxEps_le_one_fifth n
      have hβ1 : sphereOneBlend (d := d) (unitBallApproxEps n) x = 1 := by
        apply sphereOneBlend_eq_one_of_norm_ge (d := d) (unitBallApproxEps_pos n); linarith [hx2.1]
      have hnotclosed1 : x ∉ Metric.closedBall (0 : E) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right]; linarith [hx2.1, hεsmall]
      by_cases hxlt2 : ‖x‖ < 2
      · have hxOuter : x ∈ unitBallOuterShell (d := d) := ⟨by linarith [hx2.1], hxlt2⟩
        have hExactModel :
            exactUnitBallExtensionModel (d := d) ψ x = unitBallShellFormula (d := d) ψ x := by
          unfold exactUnitBallExtensionModel exactUnitBallShellOrZero
          simp [hxOuter, hnotclosed1]
        have hEq :
            smoothUnitBallExtensionApprox (d := d) (unitBallApproxEps n) ψ x -
              exactUnitBallExtensionModel (d := d) ψ x =
              (sphereTwoBlend (d := d) (unitBallApproxEps n) x - 1) *
                unitBallShellFormula (d := d) ψ x := by
          rw [hExactModel]; unfold smoothUnitBallExtensionApprox; simp [hβ1, sub_eq_add_neg]; ring
        calc ‖smoothUnitBallExtensionApprox (d := d) (unitBallApproxEps n) ψ x -
              exactUnitBallExtensionModel (d := d) ψ x‖
              = ‖(sphereTwoBlend (d := d) (unitBallApproxEps n) x - 1) *
                  unitBallShellFormula (d := d) ψ x‖ := by rw [hEq]
          _ ≤ ‖unitBallShellFormula (d := d) ψ x‖ := by
                rw [norm_mul, Real.norm_eq_abs, abs_sub_comm]
                have h1 : |1 - sphereTwoBlend (d := d) (unitBallApproxEps n) x| ≤ 1 := by
                  have hle : (0 : ℝ) ≤ 1 - sphereTwoBlend (d := d) (unitBallApproxEps n) x := by
                    linarith [sphereTwoBlend_le_one (d := d) (ε := unitBallApproxEps n) (x := x)]
                  rw [abs_of_nonneg hle]
                  linarith [sphereTwoBlend_nonneg (d := d) (ε := unitBallApproxEps n) (x := x)]
                nlinarith [norm_nonneg (unitBallShellFormula (d := d) ψ x)]
          _ ≤ C2 * unitBallApproxEps n := hC2 n x hx2
          _ ≤ max (C1 / 5) (C2 / 5) := by
                have := unitBallApproxEps_le_one_fifth n
                exact le_trans (by nlinarith [hC2_nonneg]) (le_max_right _ _)
      · have hxge2 : 2 ≤ ‖x‖ := by linarith
        have hnotOuter : x ∉ unitBallOuterShell (d := d) := fun h => not_lt_of_ge hxge2 h.2
        have hExactModel :
            exactUnitBallExtensionModel (d := d) ψ x = 0 := by
          unfold exactUnitBallExtensionModel exactUnitBallShellOrZero
          simp [hnotclosed1, hnotOuter]
        have hEq :
            smoothUnitBallExtensionApprox (d := d) (unitBallApproxEps n) ψ x -
              exactUnitBallExtensionModel (d := d) ψ x =
              sphereTwoBlend (d := d) (unitBallApproxEps n) x *
                unitBallShellFormula (d := d) ψ x := by
          rw [hExactModel]; unfold smoothUnitBallExtensionApprox; simp [hβ1, sub_eq_add_neg]
        calc ‖smoothUnitBallExtensionApprox (d := d) (unitBallApproxEps n) ψ x -
              exactUnitBallExtensionModel (d := d) ψ x‖
              = ‖sphereTwoBlend (d := d) (unitBallApproxEps n) x *
                  unitBallShellFormula (d := d) ψ x‖ := by rw [hEq]
          _ ≤ ‖unitBallShellFormula (d := d) ψ x‖ := by
                rw [norm_mul, Real.norm_eq_abs]
                nlinarith [abs_of_nonneg
                  (sphereTwoBlend_nonneg (d := d) (ε := unitBallApproxEps n) (x := x)),
                  sphereTwoBlend_le_one (d := d) (ε := unitBallApproxEps n) (x := x),
                  norm_nonneg (unitBallShellFormula (d := d) ψ x)]
          _ ≤ C2 * unitBallApproxEps n := hC2 n x hx2
          _ ≤ max (C1 / 5) (C2 / 5) := by
                have := unitBallApproxEps_le_one_fifth n
                exact le_trans (by nlinarith [hC2_nonneg]) (le_max_right _ _)
  · rw [Set.indicator_of_notMem hbad]
    rw [smoothUnitBallExtensionApprox_eq_unitBallExtension_of_not_mem_badSet (d := d) hbad,
      ← exactUnitBallExtensionModel_eq_unitBallExtension (d := d) (ψ := ψ)]
    simp

end SmoothApproximationInternal

end DeGiorgi
end
end
-- ====== end DifferentialGeometry/External/DeGiorgi/BallExtension/ApproximationControl.lean ======

-- ====== begin DifferentialGeometry/External/DeGiorgi/BallExtension/SmoothApproximation.lean ======
section


/-!
# Ball Extension Smooth Approximation

This file contains the convergence and public `W^{1,p}` packaging for the
smooth approximants of the explicit unit-ball extension.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace DeGiorgi

variable {d : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)

open SmoothApproximationInternal

abbrev exactUnitBallExtensionGrad (ψ : E → ℝ) : E → E :=
  SmoothApproximationInternal.exactUnitBallExtensionGrad (d := d) ψ

omit [NeZero d] in
private lemma tendsto_sub_unitBallExtension_pointwise
    {ψ : E → ℝ} {x : E}
    (hx1 : x ∉ Metric.sphere (0 : E) 1) (hx2 : x ∉ Metric.sphere (0 : E) 2) :
    Tendsto (fun n =>
      smoothUnitBallExtensionApprox (d := d) (unitBallApproxEps n) ψ x -
        unitBallExtension (d := d) ψ x) atTop (nhds 0) := by
  have hx1' : ‖x‖ ≠ 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hx1
  have hx2' : ‖x‖ ≠ 2 := by simpa [Metric.mem_sphere, dist_zero_right] using hx2
  have hpt := tendsto_smoothUnitBallExtensionApprox_pointwise (d := d) (ψ := ψ) hx1' hx2'
  rwa [tendsto_sub_nhds_zero_iff]

-- AE version of above.
private lemma tendsto_sub_unitBallExtension_pointwise_ae
    {ψ : E → ℝ} (_hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) :
    ∀ᵐ x ∂(volume : Measure E), Tendsto (fun n =>
      smoothUnitBallExtensionApprox (d := d) (unitBallApproxEps n) ψ x -
        unitBallExtension (d := d) ψ x) atTop (nhds 0) := by
  have hae1 : ∀ᵐ x ∂(volume : Measure E), x ∉ Metric.sphere (0 : E) 1 := by
    rw [ae_iff]; simpa [Metric.sphere, dist_zero_right] using
      Measure.addHaar_sphere (μ := (volume : Measure E)) (x := (0 : E)) 1
  have hae2 : ∀ᵐ x ∂(volume : Measure E), x ∉ Metric.sphere (0 : E) 2 := by
    rw [ae_iff]; simpa [Metric.sphere, dist_zero_right] using
      Measure.addHaar_sphere (μ := (volume : Measure E)) (x := (0 : E)) 2
  filter_upwards [hae1, hae2] with x hx1 hx2
  exact tendsto_sub_unitBallExtension_pointwise (d := d) hx1 hx2

-- Standalone helper: indicator eLpNorm monotonicity for dominated families.
omit [NeZero d] in
private lemma eLpNorm_indicator_le_of_norm_le {F : E → ℝ} {H : E → ℝ}
    (hF : AEStronglyMeasurable F volume)
    (hFH : ∀ x, ‖F x‖ ≤ ‖H x‖) (s : Set E) (hs : MeasurableSet s) {p : ℝ≥0∞} :
    eLpNorm (s.indicator F) p (volume : Measure E) ≤
      eLpNorm (s.indicator H) p (volume : Measure E) :=
  eLpNorm_mono (hF.indicator hs) fun x => by
    unfold Set.indicator
    split
    · exact hFH x
    · simp

private theorem tendsto_eLpNorm_smoothUnitBallExtensionApprox_sub_unitBallExtension
    {p : ℝ} (hp : 1 < p) {ψ : E → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) :
    Tendsto
      (fun n =>
        eLpNorm
          (fun x =>
            smoothUnitBallExtensionApprox (d := d) (unitBallApproxEps n) ψ x -
              unitBallExtension (d := d) ψ x)
          (ENNReal.ofReal p) volume)
      atTop (nhds 0) := by
  rcases exists_fun_error_bound_badSet (d := d) hψ with ⟨C, hC_nonneg, hC⟩
  let K : Set E := Metric.closedBall (0 : E) (9 / 4 : ℝ)
  let F : ℕ → E → ℝ := fun n x =>
    smoothUnitBallExtensionApprox (d := d) (unitBallApproxEps n) ψ x -
      unitBallExtension (d := d) ψ x
  let H : E → ℝ := K.indicator fun _ => C
  have hHp : 1 ≤ ENNReal.ofReal p := by simpa using (ENNReal.ofReal_le_ofReal hp.le)
  have hHp' : ENNReal.ofReal p ≠ ∞ := by simp
  have hH_memLp : MemLp H (ENNReal.ofReal p) volume := by
    unfold H K
    rw [MeasureTheory.memLp_indicator_iff_restrict (μ := volume)
      (s := Metric.closedBall (0 : E) (9 / 4 : ℝ))
      (p := ENNReal.ofReal p) Metric.isClosed_closedBall.measurableSet.nullMeasurableSet]
    let : IsFiniteMeasure (volume.restrict (Metric.closedBall (0 : E) (9 / 4 : ℝ))) := by
      refine ⟨by simpa using (measure_closedBall_lt_top (x := (0 : E)) (r := (9 / 4 : ℝ)))⟩
    simpa using (memLp_const C : MemLp (fun _ : E => C) (ENNReal.ofReal p)
      (volume.restrict (Metric.closedBall (0 : E) (9 / 4 : ℝ))))
  have hF_meas : ∀ n, AEStronglyMeasurable (F n) volume := by
    intro n; unfold F
    exact ((smoothUnitBallExtensionApprox_contDiff (d := d) (unitBallApproxEps_pos n)
      (unitBallApproxEps_lt_one n) hψ).continuous.aestronglyMeasurable.sub
        ((measurable_exactUnitBallExtensionModel (d := d) hψ).aestronglyMeasurable.congr
          (Filter.EventuallyEq.of_eq
            (exactUnitBallExtensionModel_eq_unitBallExtension (d := d) (ψ := ψ)))))
  have hF_dom : ∀ n x, ‖F n x‖ ≤ H x := by
    intro n x; unfold F H K
    by_cases hxK : x ∈ Metric.closedBall (0 : E) (9 / 4 : ℝ)
    · rw [Set.indicator_of_mem hxK]
      by_cases hbad : x ∈ unitBallBadSet (d := d) (unitBallApproxEps n)
      · have hbound := hC n x
        rw [Set.indicator_of_mem hbad] at hbound
        have hEqx : exactUnitBallExtensionModel (d := d) ψ x = unitBallExtension (d := d) ψ x :=
          congrFun (exactUnitBallExtensionModel_eq_unitBallExtension (d := d) (ψ := ψ)) x
        simpa [hEqx] using hbound
      · have hEq := smoothUnitBallExtensionApprox_eq_unitBallExtension_of_not_mem_badSet
          (d := d) (ψ := ψ) (n := n) hbad
        simp [hEq, hC_nonneg]
    · rw [Set.indicator_of_notMem hxK]
      have hxnot : x ∉ unitBallBadSet (d := d) (unitBallApproxEps n) := by
        intro hxbad
        rcases hxbad with hx1 | hx2
        · have hxK' := sphereOneControl_subset_closedBall (d := d)
            (badAnnulusOne_subset_sphereOneControl (d := d) n hx1)
          exact hxK (by rw [Metric.mem_closedBall, dist_zero_right] at hxK' ⊢; linarith)
        · exact hxK (sphereTwoControl_subset_closedBall (d := d)
            (badAnnulusTwo_subset_sphereTwoControl (d := d) n hx2))
      simp [smoothUnitBallExtensionApprox_eq_unitBallExtension_of_not_mem_badSet
        (d := d) (ψ := ψ) (n := n) hxnot]
  have hH_nonneg : ∀ x, 0 ≤ H x := by
    intro x; unfold H K
    by_cases hxK : x ∈ Metric.closedBall (0 : E) (9 / 4 : ℝ) <;> simp
      [Set.indicator, hxK, hC_nonneg]
  have hF_dom_norm : ∀ n x, ‖F n x‖ ≤ ‖H x‖ := fun n x => by
    have := hF_dom n x
    simp only [Real.norm_eq_abs] at this ⊢
    exact this.trans (le_abs_self _)
  have huiF : UnifIntegrable F (ENNReal.ofReal p) volume := by
    refine unifIntegrable_iff.mpr fun ε hε => ?_
    obtain ⟨δ, hδ, hδ'⟩ :=
      unifIntegrable_iff.mp
        (MeasureTheory.unifIntegrable_const (ι := ℕ) (p := ENNReal.ofReal p)
          hHp hHp' hH_memLp) ε hε
    exact ⟨δ, hδ, fun n s hμs =>
      le_trans (eLpNorm_mono (hF_meas n).restrict (fun x => hF_dom_norm n x))
        (hδ' 0 s hμs)⟩
  have hutF : UnifTight F (ENNReal.ofReal p) volume := by
    intro ε hε
    obtain ⟨s, hs, hμs, hs'⟩ := (MeasureTheory.unifTight_const
      (ι := ℕ) (p := ENNReal.ofReal p) hHp' hH_memLp).exists_measurableSet_indicator hε.ne'
    exact ⟨s, hμs.ne, fun n =>
      le_trans (eLpNorm_indicator_le_of_norm_le (d := d) (hF_meas n)
        (fun x => hF_dom_norm n x) sᶜ hs.compl) (hs' 0)⟩
  have hF_ae : ∀ᵐ x ∂volume, Tendsto (fun n => F n x) atTop (nhds 0) := by
    have hae1 : ∀ᵐ x ∂(volume : Measure E), x ∉ Metric.sphere (0 : E) 1 := by
      rw [ae_iff]; simpa [Metric.sphere, dist_zero_right] using
        Measure.addHaar_sphere (μ := (volume : Measure E)) (x := (0 : E)) 1
    have hae2 : ∀ᵐ x ∂(volume : Measure E), x ∉ Metric.sphere (0 : E) 2 := by
      rw [ae_iff]; simpa [Metric.sphere, dist_zero_right] using
        Measure.addHaar_sphere (μ := (volume : Measure E)) (x := (0 : E)) 2
    exact tendsto_sub_unitBallExtension_pointwise_ae (d := d) hψ
  have hLpF0 :=
    MeasureTheory.tendsto_Lp_of_tendsto_ae hHp hHp' hF_meas
      (MeasureTheory.MemLp.zero' (p := ENNReal.ofReal p) (μ := volume)) huiF hutF hF_ae
  have hEq0 : (fun n => eLpNorm (F n - fun _ => (0 : ℝ)) (ENNReal.ofReal p) volume) =
      (fun n => eLpNorm (F n) (ENNReal.ofReal p) volume) := by
    funext n; congr 1; ext x; simp
  rw [hEq0] at hLpF0
  simpa [F] using hLpF0

omit [NeZero d] in
-- elaboration budget for gradApply error bound on inner bad annulus
private theorem exists_gradApply_error_bound_badAnnulusOne
    {ψ : E → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ n x i,
        x ∈ unitBallBadAnnulusOne (d := d) (unitBallApproxEps n) →
        x ∉ Metric.sphere (0 : E) 1 →
        ‖(fderiv ℝ (smoothUnitBallExtensionApprox (d := d) (unitBallApproxEps n) ψ) x)
            (EuclideanSpace.single i 1) -
          exactUnitBallExtensionGradApply (d := d) ψ i x‖ ≤ C := by
  rcases exists_shellSubPsi_fderiv_bound (d := d) hψ with ⟨Cder, hCder_nonneg, hCder⟩
  rcases exists_shellSubPsi_error_bound (d := d) hψ with ⟨Cerr, hCerr_nonneg, hCerr⟩
  refine ⟨Cder + Cerr * (↑Mst / 2), by positivity, ?_⟩
  intro n x i hx hxSphere
  let ε := unitBallApproxEps n
  have hε : 0 < ε := unitBallApproxEps_pos n
  have hεsmall : ε ≤ (1 / 5 : ℝ) := unitBallApproxEps_le_one_fifth n
  have hxball2 : x ∈ Metric.ball (0 : E) (2 - ε) := by
    rw [Metric.mem_ball, dist_zero_right]
    linarith [hx.2, hεsmall]
  have hβ2 : sphereTwoBlend (d := d) ε x = 1 :=
    sphereTwoBlend_eq_one_of_mem_ball (d := d) hε hxball2
  let Eerr : E → ℝ := fun y => unitBallShellFormula (d := d) ψ y - ψ y
  have hEerr_cd1 : ContDiffAt ℝ 1 Eerr x := by
    have hShell_cd1 :
        ContDiffAt ℝ 1 (unitBallShellFormula (d := d) ψ) x := by
      have hx0 : x ≠ (0 : E) := by
        have : 0 < ‖x‖ := by linarith [hx.1, hεsmall]
        intro hx0
        simpa [hx0] using this.ne'
      exact (contDiffAt_unitBallShellFormula (d := d) hψ hx0).of_le (by simp)
    exact hShell_cd1.sub ((hψ.contDiffAt).of_le (by simp))
  have hEerr_diff : DifferentiableAt ℝ Eerr x := by
    exact hEerr_cd1.differentiableAt (by simp)
  have hβ_contDiff1 : ContDiff ℝ 1 (sphereOneBlend (d := d) ε) :=
    (contDiff_sphereOneBlend (d := d) hε (by linarith [unitBallApproxEps_lt_one n])).of_le
      (by simp)
  have hβ_diff : DifferentiableAt ℝ (sphereOneBlend (d := d) ε) x :=
    (hβ_contDiff1.differentiable (by simp)).differentiableAt
  have hEerr_val : ‖Eerr x‖ ≤ Cerr * ε := hCerr n x hx
  have hEerr_fderiv : ‖fderiv ℝ Eerr x‖ ≤ Cder := by
    exact hCder x (badAnnulusOne_subset_sphereOneControl (d := d) n hx)
  have hβ_fderiv : ‖fderiv ℝ (sphereOneBlend (d := d) ε) x‖ ≤ ↑Mst / (2 * ε) := by
    simpa [div_eq_mul_inv, two_mul, mul_assoc, mul_left_comm, mul_comm] using
      sphereOneBlend_fderiv_bound (d := d) hε x
  by_cases hlt1 : ‖x‖ < 1
  · have hxball : x ∈ Metric.ball (0 : E) 1 := by simpa [Metric.mem_ball, dist_zero_right] using
                                                    hlt1
    have hEq :
        smoothUnitBallExtensionApprox (d := d) ε ψ =ᶠ[𝓝 x]
          fun y => ψ y + sphereOneBlend (d := d) ε y * Eerr y := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hxball2] with y hy
      unfold smoothUnitBallExtensionApprox Eerr
      rw [sphereTwoBlend_eq_one_of_mem_ball (d := d) hε hy]
      ring
    have hEqDer :
        (fderiv ℝ (smoothUnitBallExtensionApprox (d := d) ε ψ) x)
            (EuclideanSpace.single i 1) -
          exactUnitBallExtensionGradApply (d := d) ψ i x =
        (fderiv ℝ (fun y => sphereOneBlend (d := d) ε y * Eerr y) x)
          (EuclideanSpace.single i 1) := by
      have hψ_diff : DifferentiableAt ℝ ψ x := (hψ.differentiable (by simp)).differentiableAt
      have hprod_diff : DifferentiableAt ℝ (fun y => sphereOneBlend (d := d) ε y * Eerr y) x :=
        hβ_diff.mul hEerr_diff
      have hDeriv : fderiv ℝ (smoothUnitBallExtensionApprox (d := d) ε ψ) x =
          fderiv ℝ (fun y => ψ y + sphereOneBlend (d := d) ε y * Eerr y) x :=
        Filter.EventuallyEq.fderiv_eq hEq
      have hExact : exactUnitBallExtensionGradApply (d := d) ψ i x =
          (fderiv ℝ ψ x) (EuclideanSpace.single i 1) := by
        simp [exactUnitBallExtensionGradApply, hxball]
      rw [hExact, show (fderiv ℝ (smoothUnitBallExtensionApprox (d := d) ε ψ) x) =
        fderiv ℝ ψ x + fderiv ℝ (fun y => sphereOneBlend (d := d) ε y * Eerr y) x from
        hDeriv.trans (fderiv_add hψ_diff hprod_diff), add_apply,
        add_sub_cancel_left]
    have hprod :=
      norm_fderiv_mul_le (d := d) (f := sphereOneBlend (d := d) ε) (g := Eerr) hβ_diff hEerr_diff
    have hei : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by simp
    calc
      ‖(fderiv ℝ (smoothUnitBallExtensionApprox (d := d) ε ψ) x)
          (EuclideanSpace.single i 1) -
        exactUnitBallExtensionGradApply (d := d) ψ i x‖
          = ‖(fderiv ℝ (fun y => sphereOneBlend (d := d) ε y * Eerr y) x)
              (EuclideanSpace.single i 1)‖ := by rw [hEqDer]
      _ ≤ ‖fderiv ℝ (fun y => sphereOneBlend (d := d) ε y * Eerr y) x‖ := by
            simpa [hei] using
              ContinuousLinearMap.le_opNorm
                (fderiv ℝ (fun y => sphereOneBlend (d := d) ε y * Eerr y) x)
                (EuclideanSpace.single i (1 : ℝ))
      _ ≤ |sphereOneBlend (d := d) ε x| * ‖fderiv ℝ Eerr x‖ +
            |Eerr x| * ‖fderiv ℝ (sphereOneBlend (d := d) ε) x‖ := hprod
      _ ≤ 1 * Cder + (Cerr * ε) * (↑Mst / (2 * ε)) := by
            have hβabs : |sphereOneBlend (d := d) ε x| ≤ 1 := by
              rw [abs_of_nonneg (sphereOneBlend_nonneg (d := d) (ε := ε) (x := x))]
              exact sphereOneBlend_le_one (d := d) (ε := ε) (x := x)
            have hterm1 :
                |sphereOneBlend (d := d) ε x| * ‖fderiv ℝ Eerr x‖ ≤ 1 * Cder := by
              exact mul_le_mul hβabs hEerr_fderiv (norm_nonneg _) (by positivity)
            have hterm2 :
                |Eerr x| * ‖fderiv ℝ (sphereOneBlend (d := d) ε) x‖
                  ≤ (Cerr * ε) * (↑Mst / (2 * ε)) := by
              exact mul_le_mul hEerr_val hβ_fderiv (by positivity) (by positivity)
            linarith
      _ ≤ Cder + Cerr * (↑Mst / 2) := product_bound_cancel_eps hε
  · have hgt1 : 1 < ‖x‖ := by
      have hle1 : 1 ≤ ‖x‖ := by linarith
      have hx1' : (1 : ℝ) ≠ ‖x‖ := by
        rw [Metric.mem_sphere, dist_zero_right] at hxSphere
        exact ne_comm.mp hxSphere
      exact lt_of_le_of_ne hle1 hx1'
    have hxOuter : x ∈ unitBallOuterShell (d := d) := by
      constructor
      · exact hgt1
      · linarith [hx.2, hεsmall]
    let Gerr : E → ℝ := fun y => (1 - sphereOneBlend (d := d) ε y) * Eerr y
    have hγ_diff : DifferentiableAt ℝ (fun y => 1 - sphereOneBlend (d := d) ε y) x :=
      by simpa using ((hasFDerivAt_const (1 : ℝ) x).sub hβ_diff.hasFDerivAt).differentiableAt
    have hγ_fderiv : ‖fderiv ℝ (fun y => 1 - sphereOneBlend (d := d) ε y) x‖
        ≤ ↑Mst / (2 * ε) := by
      have hγ_eq :
          fderiv ℝ (fun y => 1 - sphereOneBlend (d := d) ε y) x =
            -fderiv ℝ (sphereOneBlend (d := d) ε) x := by
        have heq : (fun y => 1 - sphereOneBlend (d := d) ε y) =
            (fun _ : E => (1 : ℝ)) - sphereOneBlend (d := d) ε := by
          funext y
          rfl
        rw [heq]
        simpa using ((hasFDerivAt_const (1 : ℝ) x).sub hβ_diff.hasFDerivAt).fderiv
      rw [hγ_eq, norm_neg]
      exact hβ_fderiv
    have hEq :
        smoothUnitBallExtensionApprox (d := d) ε ψ =ᶠ[𝓝 x]
          fun y => unitBallShellFormula (d := d) ψ y - Gerr y := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hxball2] with y hy
      unfold smoothUnitBallExtensionApprox Gerr
      rw [sphereTwoBlend_eq_one_of_mem_ball (d := d) hε hy]
      simp [Eerr]
      ring
    have hExact :
        exactUnitBallExtensionGradApply (d := d) ψ i x =
          (fderiv ℝ (unitBallShellFormula (d := d) ψ) x) (EuclideanSpace.single i 1) := by
      simp [exactUnitBallExtensionGradApply, exactUnitBallShellGradApply, hxOuter, hlt1]
    have hx0 : x ≠ (0 : E) := by
      have : 0 < ‖x‖ := by linarith
      intro hx0
      simpa [hx0] using this.ne'
    have hShell_hasFDerivAt :
        HasFDerivAt (unitBallShellFormula (d := d) ψ)
          (fderiv ℝ (unitBallShellFormula (d := d) ψ) x) x := by
      exact ((contDiffAt_unitBallShellFormula (d := d) hψ hx0).differentiableAt
        (by simp)).hasFDerivAt
    have hGerr_diff : DifferentiableAt ℝ Gerr x := hγ_diff.mul hEerr_diff
    have hEqDer :
        (fderiv ℝ (smoothUnitBallExtensionApprox (d := d) ε ψ) x)
            (EuclideanSpace.single i 1) -
          exactUnitBallExtensionGradApply (d := d) ψ i x =
        -((fderiv ℝ Gerr x) (EuclideanSpace.single i 1)) := by
      have hDeriv : fderiv ℝ (smoothUnitBallExtensionApprox (d := d) ε ψ) x =
          fderiv ℝ (fun y => unitBallShellFormula (d := d) ψ y - Gerr y) x :=
        Filter.EventuallyEq.fderiv_eq hEq
      rw [hExact, show (fderiv ℝ (smoothUnitBallExtensionApprox (d := d) ε ψ) x) =
        fderiv ℝ (unitBallShellFormula (d := d) ψ) x - fderiv ℝ Gerr x from
        hDeriv.trans (fderiv_sub hShell_hasFDerivAt.differentiableAt hGerr_diff),
        sub_apply, sub_sub_cancel_left]
    have hprod :=
      norm_fderiv_mul_le (d := d) (f := fun y => 1 - sphereOneBlend (d := d) ε y)
        (g := Eerr) hγ_diff hEerr_diff
    have hei : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by simp
    calc
      ‖(fderiv ℝ (smoothUnitBallExtensionApprox (d := d) ε ψ) x)
          (EuclideanSpace.single i 1) -
        exactUnitBallExtensionGradApply (d := d) ψ i x‖
          = ‖(fderiv ℝ Gerr x) (EuclideanSpace.single i 1)‖ := by
              rw [hEqDer, norm_neg]
      _ ≤ ‖fderiv ℝ Gerr x‖ := by
            simpa [hei] using
              ContinuousLinearMap.le_opNorm
                (fderiv ℝ Gerr x) (EuclideanSpace.single i (1 : ℝ))
      _ ≤ |1 - sphereOneBlend (d := d) ε x| * ‖fderiv ℝ Eerr x‖ +
            |Eerr x| * ‖fderiv ℝ (fun y => 1 - sphereOneBlend (d := d) ε y) x‖ := hprod
      _ ≤ 1 * Cder + (Cerr * ε) * (↑Mst / (2 * ε)) := by
            have hγabs : |1 - sphereOneBlend (d := d) ε x| ≤ 1 := by
              have hγ_nonneg : 0 ≤ 1 - sphereOneBlend (d := d) ε x := by
                linarith [sphereOneBlend_le_one (d := d) (ε := ε) (x := x)]
              rw [abs_of_nonneg hγ_nonneg]
              linarith [sphereOneBlend_nonneg (d := d) (ε := ε) (x := x)]
            have hterm1 :
                |1 - sphereOneBlend (d := d) ε x| * ‖fderiv ℝ Eerr x‖ ≤ 1 * Cder := by
              exact mul_le_mul hγabs hEerr_fderiv (norm_nonneg _) (by positivity)
            have hterm2 :
                |Eerr x| * ‖fderiv ℝ (fun y => 1 - sphereOneBlend (d := d) ε y) x‖
                  ≤ (Cerr * ε) * (↑Mst / (2 * ε)) := by
              exact mul_le_mul hEerr_val hγ_fderiv (by positivity) (by positivity)
            linarith
      _ ≤ Cder + Cerr * (↑Mst / 2) := product_bound_cancel_eps hε

omit [NeZero d] in
-- elaboration budget for gradApply error bound on outer bad annulus
private theorem exists_gradApply_error_bound_badAnnulusTwo
    {ψ : E → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ n x i,
        x ∈ unitBallBadAnnulusTwo (d := d) (unitBallApproxEps n) →
        x ∉ Metric.sphere (0 : E) 2 →
        ‖(fderiv ℝ (smoothUnitBallExtensionApprox (d := d) (unitBallApproxEps n) ψ) x)
            (EuclideanSpace.single i 1) -
          exactUnitBallExtensionGradApply (d := d) ψ i x‖ ≤ C := by
  rcases exists_shellFormula_fderiv_bound (d := d) hψ with ⟨Cder, hCder_nonneg, hCder⟩
  rcases exists_shellFormula_error_bound (d := d) hψ with ⟨Cerr, hCerr_nonneg, hCerr⟩
  refine ⟨Cder + Cerr * (↑Mst / 2), by positivity, ?_⟩
  intro n x i hx hxSphere
  let ε := unitBallApproxEps n
  have hε : 0 < ε := unitBallApproxEps_pos n
  have hεsmall : ε ≤ (1 / 5 : ℝ) := unitBallApproxEps_le_one_fifth n
  let Ferr : E → ℝ := unitBallShellFormula (d := d) ψ
  have hFerr_cd1 : ContDiffAt ℝ 1 Ferr x := by
    have hx0 : x ≠ (0 : E) := by
      have : 0 < ‖x‖ := by linarith [hx.1]
      intro hx0
      simpa [hx0] using this.ne'
    exact (contDiffAt_unitBallShellFormula (d := d) hψ hx0).of_le (by simp)
  have hFerr_diff : DifferentiableAt ℝ Ferr x := by
    exact hFerr_cd1.differentiableAt (by simp)
  have hβ_contDiff1 : ContDiff ℝ 1 (sphereTwoBlend (d := d) ε) :=
    (contDiff_sphereTwoBlend (d := d) hε (by linarith [unitBallApproxEps_lt_one n])).of_le
      (by simp)
  have hβ_diff : DifferentiableAt ℝ (sphereTwoBlend (d := d) ε) x :=
    (hβ_contDiff1.differentiable (by simp)).differentiableAt
  have hFerr_val : ‖Ferr x‖ ≤ Cerr * ε := hCerr n x hx
  have hFerr_fderiv : ‖fderiv ℝ Ferr x‖ ≤ Cder := by
    exact hCder x (badAnnulusTwo_subset_sphereTwoControl (d := d) n hx)
  have hβ_fderiv : ‖fderiv ℝ (sphereTwoBlend (d := d) ε) x‖ ≤ ↑Mst / (2 * ε) := by
    simpa [div_eq_mul_inv, two_mul, mul_assoc, mul_left_comm, mul_comm] using
      sphereTwoBlend_fderiv_bound (d := d) hε x
  by_cases hxlt2 : ‖x‖ < 2
  · have hxOuter : x ∈ unitBallOuterShell (d := d) := by
      constructor <;> linarith [hx.1]
    have hgt1 : 1 + ε < ‖x‖ := by
      linarith [hx.1, hεsmall]
    have hEq :
        smoothUnitBallExtensionApprox (d := d) ε ψ =ᶠ[𝓝 x]
          fun y => unitBallShellFormula (d := d) ψ y +
            (sphereTwoBlend (d := d) ε y - 1) * Ferr y := by
      have hNhds : {y : E | 1 + ε < ‖y‖} ∈ 𝓝 x :=
        (isOpen_lt continuous_const continuous_norm).mem_nhds hgt1
      filter_upwards [hNhds] with y hy
      unfold smoothUnitBallExtensionApprox Ferr
      rw [sphereOneBlend_eq_one_of_norm_ge (d := d) hε (le_of_lt hy)]
      ring
    have hExact :
        exactUnitBallExtensionGradApply (d := d) ψ i x =
          (fderiv ℝ (unitBallShellFormula (d := d) ψ) x) (EuclideanSpace.single i 1) := by
      have hxnotBall1 : x ∉ Metric.ball (0 : E) 1 := by
        rw [Metric.mem_ball, dist_zero_right]
        exact not_lt_of_ge (le_of_lt hxOuter.1)
      simp [exactUnitBallExtensionGradApply, exactUnitBallShellGradApply, hxnotBall1, hxOuter]
    have hβm1_diff : DifferentiableAt ℝ (fun y => sphereTwoBlend (d := d) ε y - 1) x := by
      simpa using (hβ_diff.hasFDerivAt.sub (hasFDerivAt_const (1 : ℝ) x)).differentiableAt
    have hEqDer :
        (fderiv ℝ (smoothUnitBallExtensionApprox (d := d) ε ψ) x)
            (EuclideanSpace.single i 1) -
          exactUnitBallExtensionGradApply (d := d) ψ i x =
        (fderiv ℝ (fun y => (sphereTwoBlend (d := d) ε y - 1) * Ferr y) x)
          (EuclideanSpace.single i 1) := by
      have hShell_diff : DifferentiableAt ℝ (unitBallShellFormula (d := d) ψ) x := hFerr_diff
      have hDeriv : fderiv ℝ (smoothUnitBallExtensionApprox (d := d) ε ψ) x =
          fderiv ℝ (fun y => unitBallShellFormula (d := d) ψ y +
            (sphereTwoBlend (d := d) ε y - 1) * Ferr y) x :=
        Filter.EventuallyEq.fderiv_eq hEq
      rw [hExact, show (fderiv ℝ (smoothUnitBallExtensionApprox (d := d) ε ψ) x) =
        fderiv ℝ (unitBallShellFormula (d := d) ψ) x +
          fderiv ℝ (fun y => (sphereTwoBlend (d := d) ε y - 1) * Ferr y) x from
        hDeriv.trans (fderiv_add hShell_diff (hβm1_diff.mul hFerr_diff)),
        add_apply, add_sub_cancel_left]
    have hβm1_fderiv :
        ‖fderiv ℝ (fun y => sphereTwoBlend (d := d) ε y - 1) x‖ ≤ ↑Mst / (2 * ε) := by
      have hβm1_eq :
          fderiv ℝ (fun y => sphereTwoBlend (d := d) ε y - 1) x =
            fderiv ℝ (sphereTwoBlend (d := d) ε) x := by
        have heq : (fun y => sphereTwoBlend (d := d) ε y - 1) =
            sphereTwoBlend (d := d) ε - fun _ : E => (1 : ℝ) := by
          funext y
          rfl
        rw [heq]
        simpa using (hβ_diff.hasFDerivAt.sub (hasFDerivAt_const (1 : ℝ) x)).fderiv
      rw [hβm1_eq]
      exact hβ_fderiv
    have hβm1_diff : DifferentiableAt ℝ (fun y => sphereTwoBlend (d := d) ε y - 1) x := by
      simpa using (hβ_diff.hasFDerivAt.sub (hasFDerivAt_const (1 : ℝ) x)).differentiableAt
    have hprod :=
      norm_fderiv_mul_le (d := d) (f := fun y => sphereTwoBlend (d := d) ε y - 1)
        (g := Ferr)
        hβm1_diff hFerr_diff
    have hei : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by simp
    calc
      ‖(fderiv ℝ (smoothUnitBallExtensionApprox (d := d) ε ψ) x)
          (EuclideanSpace.single i 1) -
        exactUnitBallExtensionGradApply (d := d) ψ i x‖
          = ‖(fderiv ℝ (fun y => (sphereTwoBlend (d := d) ε y - 1) * Ferr y) x)
              (EuclideanSpace.single i 1)‖ := by rw [hEqDer]
      _ ≤ ‖fderiv ℝ (fun y => (sphereTwoBlend (d := d) ε y - 1) * Ferr y) x‖ := by
            simpa [hei] using
              ContinuousLinearMap.le_opNorm
                (fderiv ℝ (fun y => (sphereTwoBlend (d := d) ε y - 1) * Ferr y) x)
                (EuclideanSpace.single i (1 : ℝ))
      _ ≤ |sphereTwoBlend (d := d) ε x - 1| * ‖fderiv ℝ Ferr x‖ +
            |Ferr x| * ‖fderiv ℝ (fun y => sphereTwoBlend (d := d) ε y - 1) x‖ := hprod
      _ ≤ 1 * Cder + (Cerr * ε) * (↑Mst / (2 * ε)) := by
            have hβabs : |sphereTwoBlend (d := d) ε x - 1| ≤ 1 := by
              rw [abs_sub_comm]
              have : 0 ≤ 1 - sphereTwoBlend (d := d) ε x := by
                linarith [sphereTwoBlend_le_one (d := d) (ε := ε) (x := x)]
              rw [abs_of_nonneg this]
              linarith [sphereTwoBlend_nonneg (d := d) (ε := ε) (x := x)]
            have hterm1 :
                |sphereTwoBlend (d := d) ε x - 1| * ‖fderiv ℝ Ferr x‖ ≤ 1 * Cder := by
              exact mul_le_mul hβabs hFerr_fderiv (norm_nonneg _) (by positivity)
            have hterm2 :
                |Ferr x| * ‖fderiv ℝ (fun y => sphereTwoBlend (d := d) ε y - 1) x‖
                  ≤ (Cerr * ε) * (↑Mst / (2 * ε)) := by
              exact mul_le_mul hFerr_val hβm1_fderiv (by positivity) (by positivity)
            linarith
      _ ≤ Cder + Cerr * (↑Mst / 2) := product_bound_cancel_eps hε
  · have hgt2 : 2 < ‖x‖ := by
        have hle2 : 2 ≤ ‖x‖ := by linarith
        have hx2' : (2 : ℝ) ≠ ‖x‖ := by
          simpa [Metric.mem_sphere, dist_zero_right, eq_comm] using hxSphere
        exact lt_of_le_of_ne hle2 hx2'
    have hgt1 : 1 + ε < ‖x‖ := by
      linarith [hgt2, unitBallApproxEps_lt_one n]
    have hEq :
        smoothUnitBallExtensionApprox (d := d) ε ψ =ᶠ[𝓝 x]
          fun y => sphereTwoBlend (d := d) ε y * Ferr y := by
      have hNhds : {y : E | 1 + ε < ‖y‖} ∈ 𝓝 x :=
        (isOpen_lt continuous_const continuous_norm).mem_nhds hgt1
      filter_upwards [hNhds] with y hy
      unfold smoothUnitBallExtensionApprox Ferr
      rw [sphereOneBlend_eq_one_of_norm_ge (d := d) hε (le_of_lt hy)]
      ring
    have hExact :
        exactUnitBallExtensionGradApply (d := d) ψ i x = 0 := by
      have hxnotBall1 : x ∉ Metric.ball (0 : E) 1 := by
        rw [Metric.mem_ball, dist_zero_right]
        exact not_lt_of_ge (le_trans (by norm_num) (le_of_lt hgt2))
      have hnotOuter : x ∉ unitBallOuterShell (d := d) := by
        intro hxOuter
        exact not_lt_of_ge (le_of_lt hgt2) hxOuter.2
      simp [exactUnitBallExtensionGradApply, exactUnitBallShellGradApply, hxnotBall1, hnotOuter]
    have hEqDer :
        (fderiv ℝ (smoothUnitBallExtensionApprox (d := d) ε ψ) x)
            (EuclideanSpace.single i 1) -
          exactUnitBallExtensionGradApply (d := d) ψ i x =
        (fderiv ℝ (fun y => sphereTwoBlend (d := d) ε y * Ferr y) x)
          (EuclideanSpace.single i 1) := by
      have hDeriv : fderiv ℝ (smoothUnitBallExtensionApprox (d := d) ε ψ) x =
          fderiv ℝ (fun y => sphereTwoBlend (d := d) ε y * Ferr y) x :=
        Filter.EventuallyEq.fderiv_eq hEq
      rw [hExact, sub_zero, hDeriv]
    have hprod :=
      norm_fderiv_mul_le (d := d) (f := sphereTwoBlend (d := d) ε) (g := Ferr) hβ_diff hFerr_diff
    have hei : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by simp
    calc
      ‖(fderiv ℝ (smoothUnitBallExtensionApprox (d := d) ε ψ) x)
          (EuclideanSpace.single i 1) -
        exactUnitBallExtensionGradApply (d := d) ψ i x‖
          = ‖(fderiv ℝ (fun y => sphereTwoBlend (d := d) ε y * Ferr y) x)
              (EuclideanSpace.single i 1)‖ := by rw [hEqDer]
      _ ≤ ‖fderiv ℝ (fun y => sphereTwoBlend (d := d) ε y * Ferr y) x‖ := by
            simpa [hei] using
              ContinuousLinearMap.le_opNorm
                (fderiv ℝ (fun y => sphereTwoBlend (d := d) ε y * Ferr y) x)
                (EuclideanSpace.single i (1 : ℝ))
      _ ≤ |sphereTwoBlend (d := d) ε x| * ‖fderiv ℝ Ferr x‖ +
            |Ferr x| * ‖fderiv ℝ (sphereTwoBlend (d := d) ε) x‖ := hprod
      _ ≤ 1 * Cder + (Cerr * ε) * (↑Mst / (2 * ε)) := by
            have hβabs : |sphereTwoBlend (d := d) ε x| ≤ 1 := by
              rw [abs_of_nonneg (sphereTwoBlend_nonneg (d := d) (ε := ε) (x := x))]
              exact sphereTwoBlend_le_one (d := d) (ε := ε) (x := x)
            have hterm1 :
                |sphereTwoBlend (d := d) ε x| * ‖fderiv ℝ Ferr x‖ ≤ 1 * Cder := by
              exact mul_le_mul hβabs hFerr_fderiv (norm_nonneg _) (by positivity)
            have hterm2 :
                |Ferr x| * ‖fderiv ℝ (sphereTwoBlend (d := d) ε) x‖
                  ≤ (Cerr * ε) * (↑Mst / (2 * ε)) := by
              exact mul_le_mul hFerr_val hβ_fderiv (by positivity) (by positivity)
            linarith
      _ ≤ Cder + Cerr * (↑Mst / 2) := product_bound_cancel_eps hε

-- elaboration budget for fderiv equality off the bad set
omit [NeZero d] in
private lemma
    fderiv_smoothUnitBallExtensionApprox_eq_exactUnitBallExtensionGradApply_of_not_mem_badSet
    {ψ : E → ℝ} {n : ℕ} {x : E} {i : Fin d}
    (hx1 : x ∉ Metric.sphere (0 : E) 1)
    (hx2 : x ∉ Metric.sphere (0 : E) 2)
    (hx1L : x ∉ Metric.sphere (0 : E) (1 - unitBallApproxEps n))
    (hx1R : x ∉ Metric.sphere (0 : E) (1 + unitBallApproxEps n))
    (hx2L : x ∉ Metric.sphere (0 : E) (2 - unitBallApproxEps n))
    (hx2R : x ∉ Metric.sphere (0 : E) (2 + unitBallApproxEps n))
    (hbad : x ∉ unitBallBadSet (d := d) (unitBallApproxEps n)) :
    (fderiv ℝ (smoothUnitBallExtensionApprox (d := d) (unitBallApproxEps n) ψ) x)
        (EuclideanSpace.single i 1) =
      exactUnitBallExtensionGradApply (d := d) ψ i x := by
  let ε := unitBallApproxEps n
  by_cases hlt1 : ‖x‖ < 1
  · have hcore : ‖x‖ < 1 - ε := by
      by_contra hnot
      have hge : 1 - ε ≤ ‖x‖ := by
        exact not_lt.mp hnot
      have hne : (1 - ε : ℝ) ≠ ‖x‖ := by
        intro hEq
        exact hx1L (by simpa [Metric.mem_sphere, dist_zero_right, eq_comm] using hEq)
      have hgt : 1 - ε < ‖x‖ := lt_of_le_of_ne hge hne
      have hlt : ‖x‖ < 1 + ε := by
        linarith [hlt1, unitBallApproxEps_pos n]
      exact hbad (Or.inl ⟨hgt, hlt⟩)
    have hxcore : x ∈ Metric.ball (0 : E) (1 - ε) := by
      simpa [Metric.mem_ball, dist_zero_right] using hcore
    have hEq :
        smoothUnitBallExtensionApprox (d := d) ε ψ =ᶠ[𝓝 x]
          unitBallExtension (d := d) ψ := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hxcore] with y hy
      simpa using smoothUnitBallExtensionApprox_eq_of_mem_innerCore (d := d)
        (unitBallApproxEps_pos n) (ψ := ψ) hy
    have hDer :
        fderiv ℝ (smoothUnitBallExtensionApprox (d := d) ε ψ) x =
          fderiv ℝ (unitBallExtension (d := d) ψ) x :=
      Filter.EventuallyEq.fderiv_eq hEq
    have hxball : x ∈ Metric.ball (0 : E) 1 := by
      simpa [Metric.mem_ball, dist_zero_right] using hlt1
    calc
      (fderiv ℝ (smoothUnitBallExtensionApprox (d := d) ε ψ) x)
          (EuclideanSpace.single i 1)
          = (fderiv ℝ (unitBallExtension (d := d) ψ) x) (EuclideanSpace.single i 1) := by
              simpa using congrArg (fun A => A (EuclideanSpace.single i 1)) hDer
      _ = exactUnitBallExtensionGradApply (d := d) ψ i x := by
            simpa [exactUnitBallExtensionGradApply, hxball] using
              congrArg (fun T : E →L[ℝ] ℝ => T (EuclideanSpace.single i 1))
                (fderiv_unitBallExtension_eq_of_mem_ball (d := d) (u := ψ) hxball)
  · by_cases hlt2 : ‖x‖ < 2
    · have hgt1 : 1 < ‖x‖ := by
        have hle1 : 1 ≤ ‖x‖ := by linarith
        have hx1' : (1 : ℝ) ≠ ‖x‖ := by
          simpa [Metric.mem_sphere, dist_zero_right, eq_comm] using hx1
        exact lt_of_le_of_ne hle1 hx1'
      have hcoreL : 1 + ε < ‖x‖ := by
        by_contra hnot
        have hle : ‖x‖ ≤ 1 + ε := by linarith
        have hne : ‖x‖ ≠ 1 + ε := by
          intro hEq
          exact hx1R (by simpa [Metric.mem_sphere, dist_zero_right] using hEq)
        have hlt : ‖x‖ < 1 + ε := lt_of_le_of_ne hle hne
        exact hbad (Or.inl ⟨by linarith, hlt⟩)
      have hcoreR : ‖x‖ < 2 - ε := by
        by_contra hnot
        have hge : 2 - ε ≤ ‖x‖ := by
          exact not_lt.mp hnot
        have hne : (2 - ε : ℝ) ≠ ‖x‖ := by
          intro hEq
          exact hx2L (by simpa [Metric.mem_sphere, dist_zero_right, eq_comm] using hEq)
        have hgt : 2 - ε < ‖x‖ := lt_of_le_of_ne hge hne
        exact hbad (Or.inr ⟨hgt, by linarith⟩)
      have hEq :
          smoothUnitBallExtensionApprox (d := d) ε ψ =ᶠ[𝓝 x]
            unitBallExtension (d := d) ψ := by
        have hLeft :
            {y : E | 1 + ε < ‖y‖} ∈ 𝓝 x :=
          (isOpen_lt continuous_const continuous_norm).mem_nhds hcoreL
        have hRight :
            {y : E | ‖y‖ < 2 - ε} ∈ 𝓝 x :=
          (isOpen_lt continuous_norm continuous_const).mem_nhds hcoreR
        filter_upwards [hLeft, hRight] with y hyL hyR
        simpa using smoothUnitBallExtensionApprox_eq_of_mem_shellCore (d := d)
          (unitBallApproxEps_pos n) (ψ := ψ) hyL hyR
      have hDer :
          fderiv ℝ (smoothUnitBallExtensionApprox (d := d) ε ψ) x =
            fderiv ℝ (unitBallExtension (d := d) ψ) x :=
        Filter.EventuallyEq.fderiv_eq hEq
      have hxOuter : x ∈ unitBallOuterShell (d := d) := by
        constructor <;> linarith
      calc
        (fderiv ℝ (smoothUnitBallExtensionApprox (d := d) ε ψ) x)
            (EuclideanSpace.single i 1)
            = (fderiv ℝ (unitBallExtension (d := d) ψ) x) (EuclideanSpace.single i 1) := by
                simpa using congrArg (fun A => A (EuclideanSpace.single i 1)) hDer
        _ = exactUnitBallExtensionGradApply (d := d) ψ i x := by
              simpa [exactUnitBallExtensionGradApply, exactUnitBallShellGradApply, hxOuter, hlt1]
                using
                congrArg (fun T : E →L[ℝ] ℝ => T (EuclideanSpace.single i 1))
                  (fderiv_unitBallExtension_eq_shellFormula_of_mem_outerShell (d := d) hxOuter)
    · have hgt2 : 2 < ‖x‖ := by
        have hle2 : 2 ≤ ‖x‖ := by linarith
        have hx2' : (2 : ℝ) ≠ ‖x‖ := by
          simpa [Metric.mem_sphere, dist_zero_right, eq_comm] using hx2
        exact lt_of_le_of_ne hle2 hx2'
      have hfar : 2 + ε < ‖x‖ := by
        by_contra hnot
        have hle : ‖x‖ ≤ 2 + ε := by linarith
        have hne : ‖x‖ ≠ 2 + ε := by
          intro hEq
          exact hx2R (by simpa [Metric.mem_sphere, dist_zero_right] using hEq)
        have hlt : ‖x‖ < 2 + ε := lt_of_le_of_ne hle hne
        exact hbad (Or.inr ⟨by linarith, hlt⟩)
      have hEq :
          smoothUnitBallExtensionApprox (d := d) ε ψ =ᶠ[𝓝 x] fun _ : E => (0 : ℝ) := by
        have hNhds :
            {y : E | 2 + ε < ‖y‖} ∈ 𝓝 x :=
          (isOpen_lt continuous_const continuous_norm).mem_nhds hfar
        filter_upwards [hNhds] with y hy
        simpa using smoothUnitBallExtensionApprox_eq_zero_of_norm_ge (d := d)
          (unitBallApproxEps_pos n) (ψ := ψ) (le_of_lt hy)
      have hDer :
          fderiv ℝ (smoothUnitBallExtensionApprox (d := d) ε ψ) x = 0 :=
        by simpa using (Filter.EventuallyEq.fderiv_eq hEq)
      have hnotOuter : x ∉ unitBallOuterShell (d := d) := by
        intro hxOuter
        linarith [hxOuter.2, hgt2]
      simpa [exactUnitBallExtensionGradApply, exactUnitBallShellGradApply, hlt1, hlt2,
        hnotOuter]
        using congrArg (fun A => A (EuclideanSpace.single i 1)) hDer

-- Standalone: pointwise gradient convergence at a point away from spheres.
-- elaboration budget for pointwise fderiv convergence
omit [NeZero d] in
private lemma tendsto_fderiv_sub_exactGrad_pointwise
    {ψ : E → ℝ} {x : E} {i : Fin d}
    (hx1 : x ∉ Metric.sphere (0 : E) 1) (hx2 : x ∉ Metric.sphere (0 : E) 2)
    (hgrad : exactUnitBallExtensionGradApply (d := d) ψ i x =
      (fderiv ℝ (unitBallExtension (d := d) ψ) x) (EuclideanSpace.single i 1)) :
    Tendsto (fun n =>
      (fderiv ℝ (smoothUnitBallExtensionApprox (d := d) (unitBallApproxEps n) ψ) x)
          (EuclideanSpace.single i 1) -
        exactUnitBallExtensionGradApply (d := d) ψ i x) atTop (nhds 0) := by
  have hx1' : ‖x‖ ≠ 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hx1
  have hx2' : ‖x‖ ≠ 2 := by simpa [Metric.mem_sphere, dist_zero_right] using hx2
  have hpt := tendsto_fderiv_smoothUnitBallExtensionApprox_pointwise (d := d) (ψ := ψ) hx1' hx2'
  -- hpt : Tendsto (fun n => fderiv(smoothApprox n) x) atTop (nhds (fderiv(E) x))
  -- We need: fderiv(smoothApprox n)(ei) - exactGrad i x → 0
  -- Since exactGrad i x = fderiv(E)(ei) (by hgrad), this is:
  --   fderiv(smoothApprox n)(ei) - fderiv(E)(ei) → 0
  rw [hgrad]
  have happly : Tendsto (fun n =>
      (fderiv ℝ (smoothUnitBallExtensionApprox (d := d) (unitBallApproxEps n) ψ) x)
        (EuclideanSpace.single i 1)) atTop
      (nhds ((fderiv ℝ (unitBallExtension (d := d) ψ) x) (EuclideanSpace.single i 1))) :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).continuous.continuousAt.tendsto.comp
      hpt
  rwa [tendsto_sub_nhds_zero_iff]

private theorem tendsto_eLpNorm_fderiv_smoothUnitBallExtensionApprox_sub_exactGradApply
    {p : ℝ} (hp : 1 < p) {ψ : E → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) :
    ∀ i : Fin d,
      Tendsto
        (fun n =>
          eLpNorm
            (fun x =>
              (fderiv ℝ (smoothUnitBallExtensionApprox (d := d) (unitBallApproxEps n) ψ) x)
                  (EuclideanSpace.single i 1) -
                exactUnitBallExtensionGradApply (d := d) ψ i x)
            (ENNReal.ofReal p) volume)
        atTop (nhds 0) := by
  rcases exists_gradApply_error_bound_badAnnulusOne (d := d) hψ with ⟨C1, hC1_nonneg, hC1⟩
  rcases exists_gradApply_error_bound_badAnnulusTwo (d := d) hψ with ⟨C2, hC2_nonneg, hC2⟩
  intro i
  let C : ℝ := max C1 C2
  let K : Set E := Metric.closedBall (0 : E) (9 / 4 : ℝ)
  let F : ℕ → E → ℝ := fun n x =>
    (fderiv ℝ (smoothUnitBallExtensionApprox (d := d) (unitBallApproxEps n) ψ) x)
        (EuclideanSpace.single i 1) -
      exactUnitBallExtensionGradApply (d := d) ψ i x
  let H : E → ℝ := K.indicator fun _ => C
  have hHp : 1 ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp.le
  have hHp' : ENNReal.ofReal p ≠ ∞ := by simp
  have hH_memLp : MemLp H (ENNReal.ofReal p) volume := by
    unfold H K
    rw [MeasureTheory.memLp_indicator_iff_restrict (μ := volume)
      (s := Metric.closedBall (0 : E) (9 / 4 : ℝ))
      (p := ENNReal.ofReal p) Metric.isClosed_closedBall.measurableSet.nullMeasurableSet]
    let : IsFiniteMeasure (volume.restrict (Metric.closedBall (0 : E) (9 / 4 : ℝ))) := by
      refine ⟨by simpa using measure_closedBall_lt_top (x := (0 : E)) (r := (9 / 4 : ℝ))⟩
    simpa using (memLp_const C : MemLp (fun _ : E => C) (ENNReal.ofReal p)
      (volume.restrict (Metric.closedBall (0 : E) (9 / 4 : ℝ))))
  have hF_meas : ∀ n, AEStronglyMeasurable (F n) volume := by
    intro n; unfold F
    have hderiv_cont :
        Continuous (fun x =>
          (fderiv ℝ (smoothUnitBallExtensionApprox (d := d) (unitBallApproxEps n) ψ) x)
            (EuclideanSpace.single i 1)) :=
      ((smoothUnitBallExtensionApprox_contDiff (d := d) (unitBallApproxEps_pos n)
        (unitBallApproxEps_lt_one n) hψ).continuous_fderiv (by simp)).clm_apply continuous_const
    exact hderiv_cont.aestronglyMeasurable.sub
      (measurable_exactUnitBallExtensionGradApply (d := d) hψ i).aestronglyMeasurable
  -- AE domination by H
  have hF_dom : ∀ n, ∀ᵐ x ∂volume, ‖F n x‖ ≤ H x := by
    intro n
    have hae1 : ∀ᵐ x ∂(volume : Measure E), x ∉ Metric.sphere (0 : E) 1 := by
      rw [ae_iff]; simpa [Metric.sphere, dist_zero_right] using
        Measure.addHaar_sphere (μ := (volume : Measure E)) (x := (0 : E)) 1
    have hae2 : ∀ᵐ x ∂(volume : Measure E), x ∉ Metric.sphere (0 : E) 2 := by
      rw [ae_iff]; simpa [Metric.sphere, dist_zero_right] using
        Measure.addHaar_sphere (μ := (volume : Measure E)) (x := (0 : E)) 2
    have hae1L : ∀ᵐ x ∂(volume : Measure E),
        x ∉ Metric.sphere (0 : E) (1 - unitBallApproxEps n) := by
      rw [ae_iff]; simpa [Metric.sphere, dist_zero_right] using
        Measure.addHaar_sphere (μ := (volume : Measure E)) (x := (0 : E)) _
    have hae1R : ∀ᵐ x ∂(volume : Measure E),
        x ∉ Metric.sphere (0 : E) (1 + unitBallApproxEps n) := by
      rw [ae_iff]; simpa [Metric.sphere, dist_zero_right] using
        Measure.addHaar_sphere (μ := (volume : Measure E)) (x := (0 : E)) _
    have hae2L : ∀ᵐ x ∂(volume : Measure E),
        x ∉ Metric.sphere (0 : E) (2 - unitBallApproxEps n) := by
      rw [ae_iff]; simpa [Metric.sphere, dist_zero_right] using
        Measure.addHaar_sphere (μ := (volume : Measure E)) (x := (0 : E)) _
    have hae2R : ∀ᵐ x ∂(volume : Measure E),
        x ∉ Metric.sphere (0 : E) (2 + unitBallApproxEps n) := by
      rw [ae_iff]; simpa [Metric.sphere, dist_zero_right] using
        Measure.addHaar_sphere (μ := (volume : Measure E)) (x := (0 : E)) _
    filter_upwards [hae1, hae2, hae1L, hae1R, hae2L, hae2R] with x hx1 hx2 hx1L hx1R hx2L hx2R
    unfold F H K C
    by_cases hxK : x ∈ Metric.closedBall (0 : E) (9 / 4 : ℝ)
    · rw [Set.indicator_of_mem hxK]
      by_cases hbad : x ∈ unitBallBadSet (d := d) (unitBallApproxEps n)
      · rcases hbad with hxA1 | hxA2
        · exact le_trans (hC1 n x i hxA1 hx1) (le_max_left _ _)
        · exact le_trans (hC2 n x i hxA2 hx2) (le_max_right _ _)
      · have hEq :=
          fderiv_smoothUnitBallExtensionApprox_eq_exactUnitBallExtensionGradApply_of_not_mem_badSet
            (d := d) (ψ := ψ) (n := n) (i := i) hx1 hx2 hx1L hx1R hx2L hx2R hbad
        have hC_nonneg : 0 ≤ C := le_trans hC1_nonneg (le_max_left _ _)
        simp only [hEq, sub_self, norm_zero]; exact hC_nonneg
    · rw [Set.indicator_of_notMem hxK]
      have hbad : x ∉ unitBallBadSet (d := d) (unitBallApproxEps n) := by
        intro hxBad
        rcases hxBad with hx1' | hx2'
        · have hxK' := sphereOneControl_subset_closedBall (d := d)
            (badAnnulusOne_subset_sphereOneControl (d := d) n hx1')
          exact hxK (by rw [Metric.mem_closedBall, dist_zero_right] at hxK' ⊢; linarith)
        · exact hxK (sphereTwoControl_subset_closedBall (d := d)
            (badAnnulusTwo_subset_sphereTwoControl (d := d) n hx2'))
      have hEq :=
        fderiv_smoothUnitBallExtensionApprox_eq_exactUnitBallExtensionGradApply_of_not_mem_badSet
          (d := d) (ψ := ψ) (n := n) (i := i) hx1 hx2 hx1L hx1R hx2L hx2R hbad
      simp [hEq]
  -- Indicator domination for norms
  have hF_dom_norm : ∀ n, ∀ᵐ x ∂volume, ‖F n x‖ ≤ ‖H x‖ := by
    intro n
    filter_upwards [hF_dom n] with x hx
    exact hx.trans (le_abs_self _)
  -- UnifIntegrable and UnifTight
  have huiF : UnifIntegrable F (ENNReal.ofReal p) volume := by
    refine unifIntegrable_iff.mpr fun ε hε => ?_
    obtain ⟨δ, hδ, hδ'⟩ :=
      unifIntegrable_iff.mp
        (MeasureTheory.unifIntegrable_const (ι := ℕ) (p := ENNReal.ofReal p)
          hHp hHp' hH_memLp) ε hε
    exact ⟨δ, hδ, fun n s hμs =>
      le_trans (eLpNorm_mono_ae (hF_meas n).restrict
        ((hF_dom_norm n).filter_mono ae_restrict_le)) (hδ' 0 s hμs)⟩
  have hutF : UnifTight F (ENNReal.ofReal p) volume := by
    intro ε hε
    obtain ⟨s, hs, hμs, hs'⟩ := (MeasureTheory.unifTight_const
      (ι := ℕ) (p := ENNReal.ofReal p) hHp' hH_memLp).exists_measurableSet_indicator hε.ne'
    exact ⟨s, hμs.ne, fun n =>
      le_trans (eLpNorm_mono_ae ((hF_meas n).indicator hs.compl)
        ((hF_dom_norm n).mono fun x hx => by
          simp only [Set.indicator]; split <;> [exact hx; exact le_refl _]))
        (hs' 0)⟩
  -- Pointwise AE convergence
  have hF_ae : ∀ᵐ x ∂volume, Tendsto (fun n => F n x) atTop (nhds 0) := by
    have hae1 : ∀ᵐ x ∂(volume : Measure E), x ∉ Metric.sphere (0 : E) 1 := by
      rw [ae_iff]; simpa [Metric.sphere, dist_zero_right] using
        Measure.addHaar_sphere (μ := (volume : Measure E)) (x := (0 : E)) 1
    have hae2 : ∀ᵐ x ∂(volume : Measure E), x ∉ Metric.sphere (0 : E) 2 := by
      rw [ae_iff]; simpa [Metric.sphere, dist_zero_right] using
        Measure.addHaar_sphere (μ := (volume : Measure E)) (x := (0 : E)) 2
    have hgrad_ae : ∀ᵐ x ∂volume,
        exactUnitBallExtensionGradApply (d := d) ψ i x =
          (fderiv ℝ (unitBallExtension (d := d) ψ) x) (EuclideanSpace.single i 1) := by
      filter_upwards [ae_eq_exactUnitBallExtensionGrad (d := d) (ψ := ψ)] with x hx
      simp only [exactUnitBallExtensionGradApply,
        smoothUnitBallExtensionGrad] at hx ⊢
      exact congrArg (· i) hx
    filter_upwards [hae1, hae2, hgrad_ae] with x hx1 hx2 hgrad
    exact tendsto_fderiv_sub_exactGrad_pointwise (d := d) hx1 hx2 hgrad
  -- Conclude via Vitali convergence
  have hLpF0 :=
    MeasureTheory.tendsto_Lp_of_tendsto_ae hHp hHp' hF_meas
      (MeasureTheory.MemLp.zero' (p := ENNReal.ofReal p) (μ := volume)) huiF hutF hF_ae
  have hEq0 : (fun n => eLpNorm (F n - fun _ => (0 : ℝ)) (ENNReal.ofReal p) volume) =
      (fun n => eLpNorm (F n) (ENNReal.ofReal p) volume) := by
    funext n; congr 1; ext x; simp
  rw [hEq0] at hLpF0
  simpa [F] using hLpF0

-- elaboration budget for L^p membership of smooth approximant
omit [NeZero d] in
private theorem memLp_smoothUnitBallExtensionApprox_sub_unitBallExtension
    {p : ℝ} (_hp : 1 < p) {ψ : E → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (n : ℕ) :
    MemLp
      (fun x =>
        smoothUnitBallExtensionApprox (d := d) (unitBallApproxEps n) ψ x -
          unitBallExtension (d := d) ψ x)
      (ENNReal.ofReal p) volume := by
  rcases exists_fun_error_bound_badSet (d := d) hψ with ⟨C, hC_nonneg, hC⟩
  let K : Set E := Metric.closedBall (0 : E) (9 / 4 : ℝ)
  let F : E → ℝ := fun x =>
    smoothUnitBallExtensionApprox (d := d) (unitBallApproxEps n) ψ x -
      unitBallExtension (d := d) ψ x
  let H : E → ℝ := K.indicator fun _ => C
  have hF_meas : AEStronglyMeasurable F volume := by
    unfold F
    exact ((smoothUnitBallExtensionApprox_contDiff (d := d) (unitBallApproxEps_pos n)
      (unitBallApproxEps_lt_one n) hψ).continuous.aestronglyMeasurable.sub
        ((measurable_exactUnitBallExtensionModel (d := d) hψ).aestronglyMeasurable.congr
          (Filter.EventuallyEq.of_eq
            (exactUnitBallExtensionModel_eq_unitBallExtension (d := d) (ψ := ψ)))))
  have hHp' : ENNReal.ofReal p ≠ ∞ := by simp
  have hH_memLp : MemLp H (ENNReal.ofReal p) volume := by
    unfold H K
    rw [MeasureTheory.memLp_indicator_iff_restrict (μ := volume)
      (s := Metric.closedBall (0 : E) (9 / 4 : ℝ))
      (p := ENNReal.ofReal p) Metric.isClosed_closedBall.measurableSet.nullMeasurableSet]
    let : IsFiniteMeasure (volume.restrict (Metric.closedBall (0 : E) (9 / 4 : ℝ))) := by
      refine ⟨by
        simpa using (measure_closedBall_lt_top (x := (0 : E)) (r := (9 / 4 : ℝ)))⟩
    simpa using (memLp_const C : MemLp (fun _ : E => C) (ENNReal.ofReal p)
      (volume.restrict (Metric.closedBall (0 : E) (9 / 4 : ℝ))))
  have hF_dom : ∀ x, ‖F x‖ ≤ H x := by
    intro x
    unfold F H K
    by_cases hxK : x ∈ Metric.closedBall (0 : E) (9 / 4 : ℝ)
    · by_cases hbad : x ∈ unitBallBadSet (d := d) (unitBallApproxEps n)
      · rw [Set.indicator_of_mem hxK]
        have hbound := hC n x
        rw [Set.indicator_of_mem hbad] at hbound
        have hEqx :
            exactUnitBallExtensionModel (d := d) ψ x = unitBallExtension (d := d) ψ x :=
          congrFun (exactUnitBallExtensionModel_eq_unitBallExtension (d := d) (ψ := ψ)) x
        simpa [hEqx] using hbound
      · rw [Set.indicator_of_mem hxK]
        have hEq := smoothUnitBallExtensionApprox_eq_unitBallExtension_of_not_mem_badSet
          (d := d) (ψ := ψ) (n := n) hbad
        have hC_nonneg' : 0 ≤ C := hC_nonneg
        simpa [hEq] using hC_nonneg'
    · rw [Set.indicator_of_notMem hxK]
      have hbad : x ∉ unitBallBadSet (d := d) (unitBallApproxEps n) := by
        intro hxBad
        rcases hxBad with hx1 | hx2
        · have hxK' : x ∈ Metric.closedBall (0 : E) (5 / 4 : ℝ) :=
            sphereOneControl_subset_closedBall (d := d)
              (badAnnulusOne_subset_sphereOneControl (d := d) n hx1)
          have : x ∈ Metric.closedBall (0 : E) (9 / 4 : ℝ) := by
            rw [Metric.mem_closedBall, dist_zero_right] at hxK' ⊢
            linarith
          exact hxK this
        · exact hxK (sphereTwoControl_subset_closedBall (d := d)
            (badAnnulusTwo_subset_sphereTwoControl (d := d) n hx2))
      have hEq := smoothUnitBallExtensionApprox_eq_unitBallExtension_of_not_mem_badSet
        (d := d) (ψ := ψ) (n := n) hbad
      simp [hEq]
  have hH_nonneg : ∀ x, 0 ≤ H x := by
    intro x
    unfold H K
    by_cases hxK : x ∈ Metric.closedBall (0 : E) (9 / 4 : ℝ) <;> simp
      [Set.indicator, hxK, hC_nonneg]
  exact MemLp.of_le hH_memLp hF_meas <|
    (Eventually.of_forall hF_dom).mono fun x hx => by
      simpa [abs_of_nonneg (hH_nonneg x)] using hx

private theorem memLp_fderiv_smoothUnitBallExtensionApprox_sub_exactGradApply
    {p : ℝ} (_hp : 1 < p) {ψ : E → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (n : ℕ) (i : Fin d) :
    MemLp
      (fun x =>
        (fderiv ℝ (smoothUnitBallExtensionApprox (d := d) (unitBallApproxEps n) ψ) x)
            (EuclideanSpace.single i 1) -
          exactUnitBallExtensionGradApply (d := d) ψ i x)
      (ENNReal.ofReal p) volume := by
  rcases exists_gradApply_error_bound_badAnnulusOne (d := d) hψ with ⟨C1, hC1_nonneg, hC1⟩
  rcases exists_gradApply_error_bound_badAnnulusTwo (d := d) hψ with ⟨C2, hC2_nonneg, hC2⟩
  let C : ℝ := max C1 C2
  let K : Set E := Metric.closedBall (0 : E) (9 / 4 : ℝ)
  let F : E → ℝ := fun x =>
    (fderiv ℝ (smoothUnitBallExtensionApprox (d := d) (unitBallApproxEps n) ψ) x)
        (EuclideanSpace.single i 1) -
      exactUnitBallExtensionGradApply (d := d) ψ i x
  let H : E → ℝ := K.indicator fun _ => C
  have hF_meas : AEStronglyMeasurable F volume := by
    unfold F
    have hderiv_cont :
        Continuous (fun x =>
          (fderiv ℝ (smoothUnitBallExtensionApprox (d := d) (unitBallApproxEps n) ψ) x)
            (EuclideanSpace.single i 1)) :=
      ((smoothUnitBallExtensionApprox_contDiff (d := d) (unitBallApproxEps_pos n)
        (unitBallApproxEps_lt_one n) hψ).continuous_fderiv
          (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0)).clm_apply continuous_const
    exact hderiv_cont.aestronglyMeasurable.sub
      (measurable_exactUnitBallExtensionGradApply (d := d) hψ i).aestronglyMeasurable
  have hH_memLp : MemLp H (ENNReal.ofReal p) volume := by
    unfold H K
    rw [MeasureTheory.memLp_indicator_iff_restrict (μ := volume)
      (s := Metric.closedBall (0 : E) (9 / 4 : ℝ))
      (p := ENNReal.ofReal p) Metric.isClosed_closedBall.measurableSet.nullMeasurableSet]
    let : IsFiniteMeasure (volume.restrict (Metric.closedBall (0 : E) (9 / 4 : ℝ))) := by
      refine ⟨by
        simpa using (measure_closedBall_lt_top (x := (0 : E)) (r := (9 / 4 : ℝ)))⟩
    simpa using (memLp_const C : MemLp (fun _ : E => C) (ENNReal.ofReal p)
      (volume.restrict (Metric.closedBall (0 : E) (9 / 4 : ℝ))))
  have hs1 : volume (Metric.sphere (0 : E) 1) = 0 := by
    simpa using (Measure.addHaar_sphere (μ := (volume : Measure E)) (x := (0 : E)) 1)
  have hs2 : volume (Metric.sphere (0 : E) 2) = 0 := by
    simpa using (Measure.addHaar_sphere (μ := (volume : Measure E)) (x := (0 : E)) 2)
  have hs1L : volume (Metric.sphere (0 : E) (1 - unitBallApproxEps n)) = 0 := by
    simpa using
      (Measure.addHaar_sphere (μ := (volume : Measure E)) (x := (0 : E))
        (1 - unitBallApproxEps n))
  have hs1R : volume (Metric.sphere (0 : E) (1 + unitBallApproxEps n)) = 0 := by
    simpa using
      (Measure.addHaar_sphere (μ := (volume : Measure E)) (x := (0 : E))
        (1 + unitBallApproxEps n))
  have hs2L : volume (Metric.sphere (0 : E) (2 - unitBallApproxEps n)) = 0 := by
    simpa using
      (Measure.addHaar_sphere (μ := (volume : Measure E)) (x := (0 : E))
        (2 - unitBallApproxEps n))
  have hs2R : volume (Metric.sphere (0 : E) (2 + unitBallApproxEps n)) = 0 := by
    simpa using
      (Measure.addHaar_sphere (μ := (volume : Measure E)) (x := (0 : E))
        (2 + unitBallApproxEps n))
  have hF_dom :
      ∀ᵐ x ∂volume, ‖F x‖ ≤ H x := by
    have hae1 : ∀ᵐ x ∂volume, x ∉ Metric.sphere (0 : E) 1 := by
      rw [ae_iff]
      simpa [Metric.sphere, dist_zero_right] using hs1
    have hae2 : ∀ᵐ x ∂volume, x ∉ Metric.sphere (0 : E) 2 := by
      rw [ae_iff]
      simpa [Metric.sphere, dist_zero_right] using hs2
    have hae1L : ∀ᵐ x ∂volume, x ∉ Metric.sphere (0 : E) (1 - unitBallApproxEps n) := by
      rw [ae_iff]
      simpa [Metric.sphere, dist_zero_right] using hs1L
    have hae1R : ∀ᵐ x ∂volume, x ∉ Metric.sphere (0 : E) (1 + unitBallApproxEps n) := by
      rw [ae_iff]
      simpa [Metric.sphere, dist_zero_right] using hs1R
    have hae2L : ∀ᵐ x ∂volume, x ∉ Metric.sphere (0 : E) (2 - unitBallApproxEps n) := by
      rw [ae_iff]
      simpa [Metric.sphere, dist_zero_right] using hs2L
    have hae2R : ∀ᵐ x ∂volume, x ∉ Metric.sphere (0 : E) (2 + unitBallApproxEps n) := by
      rw [ae_iff]
      simpa [Metric.sphere, dist_zero_right] using hs2R
    filter_upwards [hae1, hae2, hae1L, hae1R, hae2L, hae2R] with x hx1 hx2 hx1L hx1R hx2L hx2R
    unfold F H K C
    by_cases hxK : x ∈ Metric.closedBall (0 : E) (9 / 4 : ℝ)
    · by_cases hbad : x ∈ unitBallBadSet (d := d) (unitBallApproxEps n)
      · rw [Set.indicator_of_mem hxK]
        rcases hbad with hxA1 | hxA2
        · exact le_trans (hC1 n x i hxA1 hx1) (le_max_left _ _)
        · exact le_trans (hC2 n x i hxA2 hx2) (le_max_right _ _)
      · rw [Set.indicator_of_mem hxK]
        have hEq :=
          fderiv_smoothUnitBallExtensionApprox_eq_exactUnitBallExtensionGradApply_of_not_mem_badSet
            (d := d) (ψ := ψ) (n := n) (i := i) hx1 hx2 hx1L hx1R hx2L hx2R hbad
        have hC_nonneg : 0 ≤ C := by
          exact le_trans hC1_nonneg (le_max_left _ _)
        simp only [hEq, sub_self, norm_zero]; exact hC_nonneg
    · rw [Set.indicator_of_notMem hxK]
      have hbad : x ∉ unitBallBadSet (d := d) (unitBallApproxEps n) := by
        intro hxBad
        rcases hxBad with hx1 | hx2
        · have hxK' : x ∈ Metric.closedBall (0 : E) (5 / 4 : ℝ) :=
            sphereOneControl_subset_closedBall (d := d)
              (badAnnulusOne_subset_sphereOneControl (d := d) n hx1)
          have : x ∈ Metric.closedBall (0 : E) (9 / 4 : ℝ) := by
            rw [Metric.mem_closedBall, dist_zero_right] at hxK' ⊢
            linarith
          exact hxK this
        · exact hxK (sphereTwoControl_subset_closedBall (d := d)
            (badAnnulusTwo_subset_sphereTwoControl (d := d) n hx2))
      have hEq :=
        fderiv_smoothUnitBallExtensionApprox_eq_exactUnitBallExtensionGradApply_of_not_mem_badSet
          (d := d) (ψ := ψ) (n := n) (i := i) hx1 hx2 hx1L hx1R hx2L hx2R hbad
      simp [hEq]
  have hH_nonneg : ∀ x, 0 ≤ H x := by
    intro x
    unfold H K
    by_cases hxK : x ∈ Metric.closedBall (0 : E) (9 / 4 : ℝ)
    · rw [Set.indicator_of_mem hxK]
      exact le_trans hC1_nonneg (le_max_left _ _)
    · rw [Set.indicator_of_notMem hxK]
  exact MemLp.of_le hH_memLp hF_meas <|
    hF_dom.mono fun x hx => by
      simpa [abs_of_nonneg (hH_nonneg x)] using hx

/-!
This block smooths the explicit unit-ball extension on smooth compactly
supported inputs by blending across shrinking annuli around `‖x‖ = 1` and
`‖x‖ = 2`. It provides the final analytic bridge needed to upgrade the explicit
extension operator to a full `W^{1,p}` witness on rough data.
-/

theorem hasWeakPartials_of_global_smoothApprox
    {p : ℝ} (hp : 1 < p)
    {v : E → ℝ} {G : E → E} {Φ : ℕ → E → ℝ}
    (hv_memLp : MemLp v (ENNReal.ofReal p) volume)
    (hG_memLp : ∀ i : Fin d, MemLp (fun x => G x i) (ENNReal.ofReal p) volume)
    (hΦ_smooth : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (Φ n))
    (hΦ_cpt : ∀ n, HasCompactSupport (Φ n))
    (hΦ_fun :
      Tendsto
        (fun n => eLpNorm (fun x => Φ n x - v x) (ENNReal.ofReal p) volume)
        atTop (nhds 0))
    (hΦ_grad :
      ∀ i : Fin d,
        Tendsto
          (fun n =>
            eLpNorm
              (fun x => (fderiv ℝ (Φ n) x) (EuclideanSpace.single i 1) - G x i)
              (ENNReal.ofReal p) volume)
          atTop (nhds 0)) :
    ∀ i : Fin d, HasWeakPartialDeriv i (fun x => G x i) v Set.univ := by
  let _ := (inferInstance : NeZero d)
  intro i
  have hΦ_wd : ∀ n, HasWeakPartialDeriv i
      (fun x => (fderiv ℝ (Φ n) x) (EuclideanSpace.single i 1)) (Φ n) Set.univ := by
    intro n
    simpa using (HasWeakPartialDeriv.of_contDiff (Ω := Set.univ) (i := i) (f := Φ n)
      isOpen_univ ((hΦ_smooth n).of_le (by simp)))
  have hΦ_fun_memLp : ∀ n, MemLp (fun x => Φ n x - v x) (ENNReal.ofReal p) volume := by
    intro n
    exact ((hΦ_smooth n).continuous.memLp_of_hasCompactSupport (hΦ_cpt n)).sub hv_memLp
  have hΦ_grad_memLp : ∀ n,
      MemLp (fun x => (fderiv ℝ (Φ n) x) (EuclideanSpace.single i 1) - G x i)
        (ENNReal.ofReal p) volume := by
    intro n
    have hderiv_smooth : ContDiff ℝ (⊤ : ℕ∞)
        (fun x => (fderiv ℝ (Φ n) x) (EuclideanSpace.single i 1)) :=
      (hΦ_smooth n).fderiv_right (m := (⊤ : ℕ∞)) (by simp) |>.clm_apply contDiff_const
    exact (hderiv_smooth.continuous.memLp_of_hasCompactSupport
      ((hΦ_cpt n).fderiv_apply (𝕜 := ℝ) _)).sub (hG_memLp i)
  exact HasWeakPartialDeriv.of_eLpNormApprox_p (d := d) (Ω := Set.univ) isOpen_univ hp
    (by simpa using hv_memLp) (by simpa using hG_memLp i)
    hΦ_wd (fun n => by simpa using hΦ_fun_memLp n) (by simpa using hΦ_fun)
    (fun n => by simpa using hΦ_grad_memLp n) (by simpa using hΦ_grad i)

omit [NeZero d] in
private lemma differentiableAt_unitBallExtension_of_smooth
    {ψ : E → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) {x : E}
    (hx1 : x ∉ Metric.sphere (0 : E) 1) (hx2 : x ∉ Metric.sphere (0 : E) 2) :
    DifferentiableAt ℝ (unitBallExtension (d := d) ψ) x := by
  by_cases hlt1 : ‖x‖ < 1
  · -- Inside ball: unitBallExtension ψ =ᶠ ψ
    have hEq : unitBallExtension (d := d) ψ =ᶠ[𝓝 x] ψ :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨Metric.ball (0 : E) 1,
        Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball, dist_zero_right]),
        fun y hy => unitBallExtension_eq_of_mem_ball (d := d) hy⟩
    exact (Filter.EventuallyEq.differentiableAt_iff hEq).mpr
      ((hψ.differentiable (by simp)).differentiableAt)
  · by_cases hlt2 : ‖x‖ < 2
    · -- Annulus: unitBallExtension ψ =ᶠ shellFormula
      have hgt1 : 1 < ‖x‖ := lt_of_le_of_ne (not_lt.mp hlt1)
        (by simpa [Metric.mem_sphere, dist_zero_right, eq_comm] using hx1)
      have hxOuter : x ∈ unitBallOuterShell (d := d) := ⟨hgt1, hlt2⟩
      have hEq : unitBallExtension (d := d) ψ =ᶠ[𝓝 x] unitBallShellFormula (d := d) ψ :=
        Filter.eventuallyEq_iff_exists_mem.mpr ⟨unitBallOuterShell (d := d),
          (isOpen_unitBallOuterShell (d := d)).mem_nhds hxOuter,
          fun y hy => unitBallExtension_eq_shellFormula_of_mem_outerShell (d := d) hy⟩
      exact (Filter.EventuallyEq.differentiableAt_iff hEq).mpr
        (((contDiffOn_unitBallShellFormula (d := d) (hψ.of_le (by simp))).differentiableOn
          (by simp)).differentiableAt
            ((isOpen_unitBallOuterShell (d := d)).mem_nhds hxOuter))
    · -- Outside: unitBallExtension ψ =ᶠ 0
      have hgt2 : 2 < ‖x‖ := lt_of_le_of_ne (not_lt.mp hlt2)
        (by simpa [Metric.mem_sphere, dist_zero_right, eq_comm] using hx2)
      have hEq : unitBallExtension (d := d) ψ =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
        Filter.eventuallyEq_iff_exists_mem.mpr ⟨{y | 2 < ‖y‖},
          (isOpen_lt continuous_const continuous_norm).mem_nhds hgt2,
          fun y hy => unitBallExtension_eq_zero_of_two_le_norm (d := d) (le_of_lt hy)⟩
      exact (Filter.EventuallyEq.differentiableAt_iff hEq).mpr (differentiableAt_const 0)

private lemma ae_eq_exactUnitBallExtensionGrad_sub
    {u v : E → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hv : ContDiff ℝ (⊤ : ℕ∞) v) :
    exactUnitBallExtensionGrad (d := d) (fun x => u x - v x) =ᵐ[volume]
      (fun x => exactUnitBallExtensionGrad (d := d) u x - exactUnitBallExtensionGrad (d := d) v
        x) := by
  have hae1 : ∀ᵐ x ∂(volume : Measure E), x ∉ Metric.sphere (0 : E) 1 := by
    rw [ae_iff]
    simpa [Metric.sphere, dist_zero_right] using
      Measure.addHaar_sphere (μ := (volume : Measure E)) (x := (0 : E)) 1
  have hae2 : ∀ᵐ x ∂(volume : Measure E), x ∉ Metric.sphere (0 : E) 2 := by
    rw [ae_iff]
    simpa [Metric.sphere, dist_zero_right] using
      Measure.addHaar_sphere (μ := (volume : Measure E)) (x := (0 : E)) 2
  have hae_sub :
      exactUnitBallExtensionGrad (d := d) (fun x => u x - v x) =ᵐ[volume]
        smoothUnitBallExtensionGrad (d := d) (fun x => u x - v x) := by
    simpa [exactUnitBallExtensionGrad] using
      (ae_eq_exactUnitBallExtensionGrad (d := d) (ψ := fun x => u x - v x))
  have hae_u :
      exactUnitBallExtensionGrad (d := d) u =ᵐ[volume]
        smoothUnitBallExtensionGrad (d := d) u := by
    simpa [exactUnitBallExtensionGrad] using
      (ae_eq_exactUnitBallExtensionGrad (d := d) (ψ := u))
  have hae_v :
      exactUnitBallExtensionGrad (d := d) v =ᵐ[volume]
        smoothUnitBallExtensionGrad (d := d) v := by
    simpa [exactUnitBallExtensionGrad] using
      (ae_eq_exactUnitBallExtensionGrad (d := d) (ψ := v))
  filter_upwards
      [hae_sub, hae_u, hae_v, hae1, hae2] with x huv hux hvx hx1 hx2
  rw [huv, hux, hvx]
  -- Goal: smoothGrad(u-v) x = smoothGrad(u) x - smoothGrad(v) x
  have hdu := differentiableAt_unitBallExtension_of_smooth (d := d) hu hx1 hx2
  have hdv := differentiableAt_unitBallExtension_of_smooth (d := d) hv hx1 hx2
  ext i
  simp only [smoothUnitBallExtensionGrad, PiLp.toLp_apply, unitBallExtension_sub]
  exact congrArg (· (EuclideanSpace.single i 1)) (fderiv_sub hdu hdv)

theorem exactUnitBallExtensionGrad_bound
    {p : ℝ} (hp : 1 < p) {ψ : E → ℝ}
    (hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ) :
    (∫⁻ x, (ENNReal.ofReal ‖exactUnitBallExtensionGrad (d := d) ψ x‖) ^ p ∂volume)
      ≤ (∫⁻ x in Metric.ball (0 : E) 1, (ENNReal.ofReal ‖fderiv ℝ ψ x‖) ^ p ∂volume) +
          CUnitBallExtensionGrad d p *
            (∫⁻ x in Metric.ball (0 : E) 1, (ENNReal.ofReal |ψ x|) ^ p ∂volume +
             ∫⁻ x in Metric.ball (0 : E) 1, (ENNReal.ofReal ‖fderiv ℝ ψ x‖) ^ p ∂volume) := by
  have hψ_smooth1 : ContDiff ℝ 1 ψ := hψ_smooth.of_le (by simp)
  have hest := smooth_unitBallExtension_W1p_estimate (d := d) (p := p) hp.le hψ_smooth1
  have hgrad_ae :
      exactUnitBallExtensionGrad (d := d) ψ =ᵐ[volume]
        smoothUnitBallExtensionGrad (d := d) ψ := by
    simpa [exactUnitBallExtensionGrad] using
      (ae_eq_exactUnitBallExtensionGrad (d := d) (ψ := ψ))
  have hgrad_norm_ae :
      (fun x => (ENNReal.ofReal ‖exactUnitBallExtensionGrad (d := d) ψ x‖) ^ p) =ᵐ[volume]
        (fun x =>
          (ENNReal.ofReal ‖fderiv ℝ (unitBallExtension (d := d) ψ) x‖) ^ p) := by
    filter_upwards [hgrad_ae] with x hx
    -- hx : exactUnitBallExtensionGrad ψ x = smoothUnitBallExtensionGrad ψ x
    -- Goal: ‖exactGrad ψ x‖ = ‖fderiv (unitBallExtension ψ) x‖
    -- smoothGrad uses fderiv, and norm_fderiv_eq_norm_partials_local converts
    congr 1
    rw [hx, smoothUnitBallExtensionGrad, norm_fderiv_eq_norm_partials_local (d := d)]
  have hs2 : volume (Metric.sphere (0 : E) 2) = 0 := by
    simpa using (Measure.addHaar_sphere (μ := (volume : Measure E)) (x := (0 : E)) 2)
  have hderiv_support_ae :
      (fun x => (ENNReal.ofReal ‖fderiv ℝ (unitBallExtension (d := d) ψ) x‖) ^ p) =ᵐ[volume]
        (Metric.ball (0 : E) 2).indicator
          (fun x => (ENNReal.ofReal ‖fderiv ℝ (unitBallExtension (d := d) ψ) x‖) ^ p) := by
    have hae2 : ∀ᵐ x ∂(volume : Measure E), x ∉ Metric.sphere (0 : E) 2 := by
      rw [ae_iff]; simpa [Metric.sphere, dist_zero_right] using hs2
    filter_upwards [hae2] with x hx
    by_cases hball : x ∈ Metric.ball (0 : E) 2
    · simp [hball]
    · have hnorm : 2 ≤ ‖x‖ := by
        rw [Metric.mem_ball, dist_zero_right] at hball
        linarith
      have hgt2 : 2 < ‖x‖ := by
        exact lt_of_le_of_ne hnorm (fun hEq =>
          hx (by rw [Metric.mem_sphere, dist_zero_right]; exact hEq.symm))
      have hzero :
          fderiv ℝ (unitBallExtension (d := d) ψ) x = 0 := by
        simpa using fderiv_unitBallExtension_eq_zero_of_norm_gt_two (d := d) (ψ := ψ) hgt2
      simp [Set.indicator, hball, hzero, ENNReal.zero_rpow_of_pos (by positivity : (0 : ℝ) < p)]
  calc
    ∫⁻ x, (ENNReal.ofReal ‖exactUnitBallExtensionGrad (d := d) ψ x‖) ^ p ∂volume
        = ∫⁻ x, (ENNReal.ofReal ‖fderiv ℝ (unitBallExtension (d := d) ψ) x‖) ^ p ∂volume := by
            exact lintegral_congr_ae hgrad_norm_ae
    _ = ∫⁻ x, (Metric.ball (0 : E) 2).indicator
          (fun x => (ENNReal.ofReal ‖fderiv ℝ (unitBallExtension (d := d) ψ) x‖) ^ p) x
          ∂volume := by
          exact lintegral_congr_ae hderiv_support_ae
    _ = ∫⁻ x in Metric.ball (0 : E) 2,
          (ENNReal.ofReal ‖fderiv ℝ (unitBallExtension (d := d) ψ) x‖) ^ p ∂volume := by
          rw [lintegral_indicator Metric.isOpen_ball.measurableSet]
    _ ≤ (∫⁻ x in Metric.ball (0 : E) 1, (ENNReal.ofReal ‖fderiv ℝ ψ x‖) ^ p ∂volume) +
          CUnitBallExtensionGrad d p *
            (∫⁻ x in Metric.ball (0 : E) 1, (ENNReal.ofReal |ψ x|) ^ p ∂volume +
             ∫⁻ x in Metric.ball (0 : E) 1, (ENNReal.ofReal ‖fderiv ℝ ψ x‖) ^ p ∂volume) := by
          simpa [CUnitBallExtensionGrad] using hest.2


/-- Smooth-input interface smoothing for the explicit extension operator.

For smooth compactly supported input `ψ`, the piecewise extension
`unitBallExtension ψ` can itself be approximated globally in full `W^{1,p}` by
smooth compactly supported functions. The gradient side is expressed against
some global field `Gψ` attached to the exact extension.

The surrounding rough-data extension theorem follows from this together with the
already available unit-ball approximation theorem.
-/
theorem smooth_input_unitBallExtension_smoothing
    {p : ℝ} (hp : 1 < p) {ψ : E → ℝ}
    (hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (_hψ_cpt : HasCompactSupport ψ) :
    ∃ Gψ : E → E,
      MemLp (unitBallExtension (d := d) ψ) (ENNReal.ofReal p) volume ∧
      (∀ i : Fin d, MemLp (fun x => Gψ x i) (ENNReal.ofReal p) volume) ∧
      (∫⁻ x, (ENNReal.ofReal |unitBallExtension (d := d) ψ x|) ^ p ∂volume)
        ≤ CUnitBallExtensionFun d *
          ∫⁻ x in Metric.ball (0 : E) 1, (ENNReal.ofReal |ψ x|) ^ p ∂volume ∧
      (∫⁻ x, (ENNReal.ofReal ‖Gψ x‖) ^ p ∂volume)
        ≤ (∫⁻ x in Metric.ball (0 : E) 1, (ENNReal.ofReal ‖fderiv ℝ ψ x‖) ^ p ∂volume) +
          CUnitBallExtensionGrad d p *
            (∫⁻ x in Metric.ball (0 : E) 1, (ENNReal.ofReal |ψ x|) ^ p ∂volume +
             ∫⁻ x in Metric.ball (0 : E) 1, (ENNReal.ofReal ‖fderiv ℝ ψ x‖) ^ p ∂volume) ∧
      ∃ Φ : ℕ → E → ℝ,
        (∀ n, ContDiff ℝ (⊤ : ℕ∞) (Φ n)) ∧
        (∀ n, HasCompactSupport (Φ n)) ∧
        Tendsto
          (fun n =>
            eLpNorm (fun x => Φ n x - unitBallExtension (d := d) ψ x)
              (ENNReal.ofReal p) volume)
          atTop (nhds 0) ∧
        ∀ i : Fin d,
          Tendsto
            (fun n =>
              eLpNorm
                (fun x => (fderiv ℝ (Φ n) x) (EuclideanSpace.single i 1) - Gψ x i)
                (ENNReal.ofReal p) volume)
            atTop (nhds 0) := by
  let _ := _hψ_cpt
  have hΦ_smooth : ∀ n, ContDiff ℝ (⊤ : ℕ∞)
      (smoothUnitBallExtensionApprox (d := d) (unitBallApproxEps n) ψ) :=
    fun n => smoothUnitBallExtensionApprox_contDiff (d := d) (unitBallApproxEps_pos n)
      (unitBallApproxEps_lt_one n) hψ_smooth
  have hΦ_cpt : ∀ n, HasCompactSupport
      (smoothUnitBallExtensionApprox (d := d) (unitBallApproxEps n) ψ) :=
    fun n => smoothUnitBallExtensionApprox_hasCompactSupport (d := d) (ψ := ψ)
      (unitBallApproxEps_pos n)
  have huExt_memLp : MemLp (unitBallExtension (d := d) ψ) (ENNReal.ofReal p) volume := by
    have hΦ0_memLp : MemLp (smoothUnitBallExtensionApprox (d := d) (unitBallApproxEps 0) ψ)
        (ENNReal.ofReal p) (volume : Measure E) :=
      (hΦ_smooth 0).continuous.memLp_of_hasCompactSupport (hΦ_cpt 0)
    have hDiff_memLp :=
      memLp_smoothUnitBallExtensionApprox_sub_unitBallExtension (d := d) hp hψ_smooth 0
    have hTmp := hΦ0_memLp.sub hDiff_memLp
    exact memLp_congr_ae (Filter.Eventually.of_forall fun x => by simp [sub_sub_cancel]) |>.mp hTmp
  have hGψ_memLp : ∀ i : Fin d,
      MemLp (fun x => (exactUnitBallExtensionGrad (d := d) ψ x) i)
        (ENNReal.ofReal p) volume := by
    intro i
    have hderiv_memLp :
        MemLp
          (fun x => (fderiv ℝ (smoothUnitBallExtensionApprox (d := d) (unitBallApproxEps 0) ψ) x)
            (EuclideanSpace.single i 1))
          (ENNReal.ofReal p) volume := by
      have hderiv_smooth :
          ContDiff ℝ (⊤ : ℕ∞)
            (fun x => (fderiv ℝ (smoothUnitBallExtensionApprox (d := d) (unitBallApproxEps 0) ψ) x)
              (EuclideanSpace.single i 1)) :=
        (hΦ_smooth 0).fderiv_right (m := (⊤ : ℕ∞)) (by simp)
          |>.clm_apply contDiff_const
      exact hderiv_smooth.continuous.memLp_of_hasCompactSupport
        ((hΦ_cpt 0).fderiv_apply (𝕜 := ℝ) _)
    have hDiff_memLp :=
      memLp_fderiv_smoothUnitBallExtensionApprox_sub_exactGradApply (d := d) hp hψ_smooth 0 i
    have hTmp := hderiv_memLp.sub hDiff_memLp
    exact memLp_congr_ae (Filter.Eventually.of_forall fun x => by
      simp [sub_sub_cancel, exactUnitBallExtensionGrad,
        SmoothApproximationInternal.exactUnitBallExtensionGrad, exactUnitBallExtensionGradApply])
      |>.mp hTmp
  have hweak :
      ∀ i : Fin d, HasWeakPartialDeriv i
        (fun x => (exactUnitBallExtensionGrad (d := d) ψ x) i)
        (unitBallExtension (d := d) ψ) Set.univ := by
    have hΦ_tendsto_fun :=
      tendsto_eLpNorm_smoothUnitBallExtensionApprox_sub_unitBallExtension (d := d) hp hψ_smooth
    have hΦ_tendsto_grad :=
      tendsto_eLpNorm_fderiv_smoothUnitBallExtensionApprox_sub_exactGradApply (d := d) hp hψ_smooth
    exact hasWeakPartials_of_global_smoothApprox (d := d) hp huExt_memLp hGψ_memLp
      hΦ_smooth hΦ_cpt hΦ_tendsto_fun (fun i => by
        convert hΦ_tendsto_grad i using 2
        congr 2)
  let hwExt : MemW1pWitness (ENNReal.ofReal p)
      (unitBallExtension (d := d) ψ) Set.univ :=
    { memLp := by rw [Measure.restrict_univ]; exact huExt_memLp
      weakGrad := exactUnitBallExtensionGrad (d := d) ψ
      weakGrad_component_memLp := by
        intro i; rw [Measure.restrict_univ]; exact hGψ_memLp i
      isWeakGrad := hweak }
  rcases exists_global_smooth_W1p_approx_of_localizedWitness
      (d := d) (Ω := Set.univ) isOpen_univ hp hwExt
      (unitBallExtension_hasCompactSupport (d := d) ψ) (Set.subset_univ _) with
    ⟨Ψ, hΨ_smooth, hΨ_cpt, hΨ_fun, hΨ_grad⟩
  have hψ_smooth1 : ContDiff ℝ 1 ψ := hψ_smooth.of_le (by simp)
  have hest := smooth_unitBallExtension_W1p_estimate (d := d) (p := p) hp.le hψ_smooth1
  have hfun_bound :
      (∫⁻ x, (ENNReal.ofReal |unitBallExtension (d := d) ψ x|) ^ p ∂volume)
        ≤ CUnitBallExtensionFun d *
          ∫⁻ x in Metric.ball (0 : E) 1, (ENNReal.ofReal |ψ x|) ^ p ∂volume := by
    have hfun_support :
        (fun x => (ENNReal.ofReal |unitBallExtension (d := d) ψ x|) ^ p) =
          (Metric.ball (0 : E) 2).indicator
            (fun x => (ENNReal.ofReal |unitBallExtension (d := d) ψ x|) ^ p) := by
      funext x
      by_cases hx : x ∈ Metric.ball (0 : E) 2
      · simp [hx]
      · have hnorm : 2 ≤ ‖x‖ := by
          simp only [Metric.mem_ball, dist_zero_right, not_lt] at hx; exact hx
        have hzero := unitBallExtension_eq_zero_of_two_le_norm (d := d) (u := ψ) hnorm
        simp only [hzero, abs_zero, ENNReal.ofReal_zero, Set.indicator_of_notMem hx,
          ENNReal.zero_rpow_of_pos (show (0 : ℝ) < p by linarith)]
    rw [hfun_support, lintegral_indicator Metric.isOpen_ball.measurableSet]
    exact hest.1
  have hgrad_bound := exactUnitBallExtensionGrad_bound (d := d) hp hψ_smooth
  refine ⟨exactUnitBallExtensionGrad (d := d) ψ,
    huExt_memLp, hGψ_memLp, hfun_bound, hgrad_bound,
    Ψ, hΨ_smooth, hΨ_cpt, hΨ_fun, ?_⟩
  intro i
  have h := hΨ_grad i
  refine (Filter.tendsto_congr fun n => eLpNorm_congr_ae ?_).mpr h
  filter_upwards with x; simp [hwExt]


-- elaboration budget for component-vs-norm lintegral bound
omit [NeZero d] in
/-- Lintegral component bound: ∫ |F · i|^p ≤ ∫ ‖F‖^p. Uses lintegral_mono. -/
theorem lintegral_rpow_abs_component_le_lintegral_rpow_norm
    {p : ℝ} (hp : 0 < p) {F : E → E} (i : Fin d) {μ : Measure E} :
    ∫⁻ x, (ENNReal.ofReal |F x i|) ^ p ∂μ ≤
      ∫⁻ x, (ENNReal.ofReal ‖F x‖) ^ p ∂μ := by
  apply lintegral_mono
  intro x
  apply ENNReal.rpow_le_rpow _ hp.le
  exact ENNReal.ofReal_le_ofReal (by
    simpa using PiLp.norm_apply_le (p := (2 : ℝ≥0∞)) (x := F x) (i := i))

/-- Component Cauchy bound for weak gradients of smooth extensions.
Uses HasWeakPartialDeriv.ae_eq + lintegral_rpow_abs_component_le. -/
theorem weakGrad_component_cauchy_bound
    {p : ℝ} (hp : 1 < p)
    {ψ₁ ψ₂ : E → ℝ}
    (_hψ₁_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ₁) (_hψ₂_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ₂)
    (_hψ₁_cpt : HasCompactSupport ψ₁) (_hψ₂_cpt : HasCompactSupport ψ₂)
    {G₁ G₂ : E → E} {i : Fin d}
    (_hG₁_wd : HasWeakPartialDeriv i (fun x => G₁ x i)
        (unitBallExtension (d := d) ψ₁) Set.univ)
    (_hG₂_wd : HasWeakPartialDeriv i (fun x => G₂ x i)
        (unitBallExtension (d := d) ψ₂) Set.univ)
    (_hG₁_memLp : MemLp (fun x => G₁ x i) (ENNReal.ofReal p) volume)
    (_hG₂_memLp : MemLp (fun x => G₂ x i) (ENNReal.ofReal p) volume) :
    ∫⁻ x, (ENNReal.ofReal |G₁ x i - G₂ x i|) ^ p ∂volume ≤
      ∫⁻ x, (ENNReal.ofReal ‖exactUnitBallExtensionGrad (d := d) (fun x => ψ₁ x - ψ₂ x) x‖) ^ p
        ∂volume := by
  set ψ : E → ℝ := fun x => ψ₁ x - ψ₂ x with hψ_def
  have hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ := _hψ₁_smooth.sub _hψ₂_smooth
  have hp_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa using ENNReal.ofReal_le_ofReal hp.le
  have hGdiff_wd : HasWeakPartialDeriv i (fun x => G₁ x i - G₂ x i)
      (unitBallExtension (d := d) ψ) Set.univ := by
    intro φ hφ hφ_supp hφ_tsupport
    have h1 := _hG₁_wd φ hφ hφ_supp hφ_tsupport
    have h2 := _hG₂_wd φ hφ hφ_supp hφ_tsupport
    let ei : E := EuclideanSpace.single i (1 : ℝ)
    have hderiv_cont : Continuous (fun x => (fderiv ℝ φ x) ei) :=
      (hφ.continuous_fderiv (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0)).clm_apply
        continuous_const
    have hderiv_supp : HasCompactSupport (fun x => (fderiv ℝ φ x) ei) :=
      hφ_supp.fderiv_apply (𝕜 := ℝ) ei
    have hG₁_loc : LocallyIntegrable (fun x => G₁ x i) (volume.restrict Set.univ) := by
      rw [Measure.restrict_univ]; exact _hG₁_memLp.locallyIntegrable hp_enn
    have hG₂_loc : LocallyIntegrable (fun x => G₂ x i) (volume.restrict Set.univ) := by
      rw [Measure.restrict_univ]; exact _hG₂_memLp.locallyIntegrable hp_enn
    have hG₁_int : Integrable (fun x => G₁ x i * φ x) (volume.restrict Set.univ) := by
      simpa [smul_eq_mul] using
        hG₁_loc.integrable_smul_right_of_hasCompactSupport hφ.continuous hφ_supp
    have hG₂_int : Integrable (fun x => G₂ x i * φ x) (volume.restrict Set.univ) := by
      simpa [smul_eq_mul] using
        hG₂_loc.integrable_smul_right_of_hasCompactSupport hφ.continuous hφ_supp
    have hLHS : ∀ x, unitBallExtension (d := d) ψ x * (fderiv ℝ φ x) ei =
        unitBallExtension (d := d) ψ₁ x * (fderiv ℝ φ x) ei -
        unitBallExtension (d := d) ψ₂ x * (fderiv ℝ φ x) ei := by
      intro x; simp only [hψ_def, unitBallExtension_sub (d := d) ψ₁ ψ₂]; ring
    have hψ₁_memLp : MemLp (unitBallExtension (d := d) ψ₁) (ENNReal.ofReal p) volume := by
      rcases smooth_input_unitBallExtension_smoothing (d := d) hp _hψ₁_smooth _hψ₁_cpt with
        ⟨_, hml, _⟩; exact hml
    have hψ₂_memLp : MemLp (unitBallExtension (d := d) ψ₂) (ENNReal.ofReal p) volume := by
      rcases smooth_input_unitBallExtension_smoothing (d := d) hp _hψ₂_smooth _hψ₂_cpt with
        ⟨_, hml, _⟩; exact hml
    have hψ₁_loc : LocallyIntegrable (unitBallExtension (d := d) ψ₁)
        (volume.restrict Set.univ) := by
      rw [Measure.restrict_univ]; exact hψ₁_memLp.locallyIntegrable hp_enn
    have hψ₂_loc : LocallyIntegrable (unitBallExtension (d := d) ψ₂)
        (volume.restrict Set.univ) := by
      rw [Measure.restrict_univ]; exact hψ₂_memLp.locallyIntegrable hp_enn
    have hψ₁_int : Integrable (fun x => unitBallExtension (d := d) ψ₁ x * (fderiv ℝ φ x) ei)
        (volume.restrict Set.univ) := by
      simpa [smul_eq_mul, mul_comm] using
        hψ₁_loc.integrable_smul_right_of_hasCompactSupport hderiv_cont hderiv_supp
    have hψ₂_int : Integrable (fun x => unitBallExtension (d := d) ψ₂ x * (fderiv ℝ φ x) ei)
        (volume.restrict Set.univ) := by
      simpa [smul_eq_mul, mul_comm] using
        hψ₂_loc.integrable_smul_right_of_hasCompactSupport hderiv_cont hderiv_supp
    calc ∫ x in Set.univ,
          unitBallExtension (d := d) ψ x * (fderiv ℝ φ x) ei
        = ∫ x in Set.univ, (unitBallExtension (d := d) ψ₁ x * (fderiv ℝ φ x) ei -
            unitBallExtension (d := d) ψ₂ x * (fderiv ℝ φ x) ei) := by
          congr 1; ext x; exact hLHS x
      _ = (∫ x in Set.univ, unitBallExtension (d := d) ψ₁ x * (fderiv ℝ φ x) ei) -
          (∫ x in Set.univ, unitBallExtension (d := d) ψ₂ x * (fderiv ℝ φ x) ei) :=
          integral_sub hψ₁_int hψ₂_int
      _ = (-∫ x in Set.univ, G₁ x i * φ x) - (-∫ x in Set.univ, G₂ x i * φ x) := by
          rw [h1, h2]
      _ = -∫ x in Set.univ, (G₁ x i - G₂ x i) * φ x := by
          have hsub := (integral_sub hG₁_int hG₂_int).symm
          have hfun : (fun x => G₁ x i * φ x - G₂ x i * φ x) =
              (fun x => (G₁ x i - G₂ x i) * φ x) := by funext x; ring
          linarith [hsub, hfun ▸ hsub]
  have hΦ_smooth_ψ : ∀ n, ContDiff ℝ (⊤ : ℕ∞)
      (smoothUnitBallExtensionApprox (d := d) (unitBallApproxEps n) ψ) :=
    fun n => smoothUnitBallExtensionApprox_contDiff (d := d) (unitBallApproxEps_pos n)
      (unitBallApproxEps_lt_one n) hψ_smooth
  have hΦ_cpt_ψ : ∀ n, HasCompactSupport
      (smoothUnitBallExtensionApprox (d := d) (unitBallApproxEps n) ψ) :=
    fun n => smoothUnitBallExtensionApprox_hasCompactSupport (d := d) (ψ := ψ)
      (unitBallApproxEps_pos n)
  have hExt_memLp : MemLp (unitBallExtension (d := d) ψ) (ENNReal.ofReal p) volume := by
    have hΦ0_memLp : MemLp (smoothUnitBallExtensionApprox (d := d) (unitBallApproxEps 0) ψ)
        (ENNReal.ofReal p) (volume : Measure E) :=
      (hΦ_smooth_ψ 0).continuous.memLp_of_hasCompactSupport (hΦ_cpt_ψ 0)
    have hDiff_memLp :=
      memLp_smoothUnitBallExtensionApprox_sub_unitBallExtension (d := d) hp hψ_smooth 0
    exact memLp_congr_ae (Filter.Eventually.of_forall fun x => by
      simp [sub_sub_cancel]) |>.mp (hΦ0_memLp.sub hDiff_memLp)
  have hGψ_memLp : ∀ j : Fin d,
      MemLp (fun x => (exactUnitBallExtensionGrad (d := d) ψ x) j)
        (ENNReal.ofReal p) volume := by
    intro j
    have hderiv_memLp :
        MemLp (fun x => (fderiv ℝ (smoothUnitBallExtensionApprox (d := d)
            (unitBallApproxEps 0) ψ) x) (EuclideanSpace.single j 1))
          (ENNReal.ofReal p) volume := by
      exact ((hΦ_smooth_ψ 0).fderiv_right (m := (⊤ : ℕ∞)) (by simp)
        |>.clm_apply contDiff_const).continuous.memLp_of_hasCompactSupport
          ((hΦ_cpt_ψ 0).fderiv_apply (𝕜 := ℝ) _)
    have hDiff_memLp :=
      memLp_fderiv_smoothUnitBallExtensionApprox_sub_exactGradApply
        (d := d) hp hψ_smooth 0 j
    exact memLp_congr_ae (Filter.Eventually.of_forall fun x => by
      simp [sub_sub_cancel, exactUnitBallExtensionGrad,
        SmoothApproximationInternal.exactUnitBallExtensionGrad, exactUnitBallExtensionGradApply])
        |>.mp (hderiv_memLp.sub hDiff_memLp)
  have hExact_wd : HasWeakPartialDeriv i
      (fun x => (exactUnitBallExtensionGrad (d := d) ψ x) i)
      (unitBallExtension (d := d) ψ) Set.univ :=
    hasWeakPartials_of_global_smoothApprox (d := d) hp hExt_memLp hGψ_memLp
      hΦ_smooth_ψ hΦ_cpt_ψ
      (tendsto_eLpNorm_smoothUnitBallExtensionApprox_sub_unitBallExtension
        (d := d) hp hψ_smooth)
      (fun j => by
        convert tendsto_eLpNorm_fderiv_smoothUnitBallExtensionApprox_sub_exactGradApply
          (d := d) hp hψ_smooth j using 2
        congr 2) i
  have hGdiff_loc : LocallyIntegrable (fun x => G₁ x i - G₂ x i)
      (volume.restrict Set.univ) := by
    rw [Measure.restrict_univ]
    exact (_hG₁_memLp.sub _hG₂_memLp).locallyIntegrable hp_enn
  have hExact_loc : LocallyIntegrable
      (fun x => (exactUnitBallExtensionGrad (d := d) ψ x) i)
      (volume.restrict Set.univ) := by
    rw [Measure.restrict_univ]; exact (hGψ_memLp i).locallyIntegrable hp_enn
  have hae : (fun x => G₁ x i - G₂ x i) =ᵐ[volume.restrict Set.univ]
      (fun x => (exactUnitBallExtensionGrad (d := d) ψ x) i) :=
    HasWeakPartialDeriv.ae_eq isOpen_univ hGdiff_wd hExact_wd hGdiff_loc hExact_loc
  rw [Measure.restrict_univ] at hae
  calc ∫⁻ x, (ENNReal.ofReal |G₁ x i - G₂ x i|) ^ p ∂volume
      = ∫⁻ x, (ENNReal.ofReal |(exactUnitBallExtensionGrad (d := d) ψ x) i|) ^ p
          ∂volume := by
        apply lintegral_congr_ae
        filter_upwards [hae] with x hx; rw [hx]
    _ ≤ ∫⁻ x, (ENNReal.ofReal ‖exactUnitBallExtensionGrad (d := d) ψ x‖) ^ p
          ∂volume :=
        lintegral_rpow_abs_component_le_lintegral_rpow_norm (d := d) (by linarith) i



end DeGiorgi
end
end
-- ====== end DifferentialGeometry/External/DeGiorgi/BallExtension/SmoothApproximation.lean ======

-- ====== begin DifferentialGeometry/External/DeGiorgi/BallExtension.lean ======
section


/-!
# Chapter 02: Ball Extension

This file collects the main extension estimates built from the core, geometry,
rough-input, and smooth-approximation layers.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace DeGiorgi

variable {d : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)

-- === Main extension estimates ===
-- Pre-compiled in the geometry file where PiLp instance synthesis is already resolved.


end DeGiorgi
end
end
-- ====== end DifferentialGeometry/External/DeGiorgi/BallExtension.lean ======
