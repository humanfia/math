-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Complex/DiskBoundaryChart.lean, DifferentialGeometry/Geometry/Coordinates/OrthogonalCurve.lean, DifferentialGeometry/Geometry/Coordinates/EmbeddedCurve.lean, DifferentialGeometry/Geometry/Coordinates/ConformalEnergy.lean, DifferentialGeometry/Geometry/HarmonicMap/BoundaryRegularity.lean, DifferentialGeometry/Geometry/HarmonicMap/DiskBoundaryRegularity.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Normed.Operator.Bilinear
import Submission.DG.Analysis.Calculus.Inverse.LocalInverse
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Submission.DG.Geometry.Submanifold.SecondFundamentalForm.MetricCompatibility
import Submission.DG.Topology.Manifold.ChartPartialDiffeomorph
import Submission.DG.Analysis.InnerProductSpace.ConformalPair
import Submission.DG.Analysis.FunctionalAnalysis.BilinearCoercivity
import Submission.DG.Geometry.Metric.Pullback.Coefficients
import Submission.DG.Analysis.Elliptic.ComplexPlane.ConformalBoundaryRegularity
import Submission.DG.Geometry.HarmonicMap.ConformalSource
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Topology.Instances.AddCircle.Real

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Complex/DiskBoundaryChart.lean ======
section


noncomputable section
open Set Filter Manifold
open scoped Topology ContDiff

namespace Complex

private def forward (p z : ℂ) : ℂ := p * (1 + Complex.I * z) / (1 - Complex.I * z)
private def inverse (p w : ℂ) : ℂ := Complex.I * (p - w) / (p + w)

private theorem forward_denom_ne_zero {z : ℂ} (hz : z ≠ -Complex.I) : 1 - Complex.I * z ≠ 0 := by
  intro he
  apply hz
  have hIz : Complex.I * z = 1 := (sub_eq_zero.mp he).symm
  calc
    z = (-Complex.I * Complex.I) * z := by simp
    _ = -Complex.I * (Complex.I * z) := mul_assoc _ _ _
    _ = -Complex.I := by rw [hIz, mul_one]

private theorem inverse_denom_ne_zero {p w : ℂ} (hw : w ≠ -p) : p + w ≠ 0 := by
  intro he
  apply hw
  linear_combination he

private theorem forward_ne_antipode {p z : ℂ} (hp : p ≠ 0) (hz : z ≠ -Complex.I) :
    forward p z ≠ -p := by
  intro he
  have hd := forward_denom_ne_zero hz
  have h := (div_eq_iff hd).mp he
  have hzero : (2 : ℂ) * p = 0 := by
    linear_combination h
  exact (mul_ne_zero (by norm_num) hp) hzero

private theorem inverse_ne_pole {p w : ℂ} (hp : p ≠ 0) (hw : w ≠ -p) :
    inverse p w ≠ -Complex.I := by
  intro he
  have hd := inverse_denom_ne_zero hw
  have h := (div_eq_iff hd).mp he
  have hzero : (2 : ℂ) * Complex.I * p = 0 := by
    linear_combination h
  exact (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) hp) hzero

private theorem inverse_forward {p z : ℂ} (hp : p ≠ 0) (hz : z ≠ -Complex.I) :
    inverse p (forward p z) = z := by
  have hd := forward_denom_ne_zero hz
  dsimp only [inverse, forward]
  field_simp [hd, hp]
  ring_nf
  simp only [Complex.I_sq]
  field_simp [hp]

private theorem forward_inverse {p w : ℂ} (hp : p ≠ 0) (hw : w ≠ -p) :
    forward p (inverse p w) = w := by
  have hd := inverse_denom_ne_zero hw
  dsimp only [inverse, forward]
  field_simp [hd, hp]
  ring_nf
  simp only [Complex.I_sq]
  field_simp [hp]
  ring

private theorem norm_sq_difference (z : ℂ) :
    ‖1 - Complex.I * z‖ ^ 2 - ‖1 + Complex.I * z‖ ^ 2 = 4 * z.im := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]
  ring

private theorem norm_forward_le_one_iff {p z : ℂ} (hp : ‖p‖ = 1) (hz : z ≠ -Complex.I) :
    ‖forward p z‖ ≤ 1 ↔ 0 ≤ z.im := by
  have hd : 0 < ‖1 - Complex.I * z‖ := norm_pos_iff.mpr (forward_denom_ne_zero hz)
  rw [forward, norm_div, norm_mul, hp, one_mul, div_le_one hd,
    ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  constructor <;> intro h <;> nlinarith [norm_sq_difference z]

private theorem norm_forward_lt_one_iff {p z : ℂ} (hp : ‖p‖ = 1) (hz : z ≠ -Complex.I) :
    ‖forward p z‖ < 1 ↔ 0 < z.im := by
  have hd : 0 < ‖1 - Complex.I * z‖ := norm_pos_iff.mpr (forward_denom_ne_zero hz)
  rw [forward, norm_div, norm_mul, hp, one_mul, div_lt_one hd,
    ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)]
  constructor <;> intro h <;> nlinarith [norm_sq_difference z]

private theorem norm_forward_eq_one_iff {p z : ℂ} (hp : ‖p‖ = 1) (hz : z ≠ -Complex.I) :
    ‖forward p z‖ = 1 ↔ z.im = 0 := by
  constructor
  · intro he
    have hle := (norm_forward_le_one_iff hp hz).mp he.le
    have hnot : ¬ 0 < z.im := by rw [← norm_forward_lt_one_iff hp hz, he]; exact lt_irrefl _
    exact le_antisymm (le_of_not_gt hnot) hle
  · intro he
    apply le_antisymm ((norm_forward_le_one_iff hp hz).mpr he.ge)
    apply le_of_not_gt
    rw [norm_forward_lt_one_iff hp hz, he]
    exact lt_irrefl _

private theorem hasDerivAt_forward (p : ℂ) {z : ℂ} (hz : z ≠ -Complex.I) :
    HasDerivAt (forward p) (2 * Complex.I * p / (1 - Complex.I * z) ^ 2) z := by
  have hI : HasDerivAt (fun w => Complex.I * w) Complex.I z := hasDerivAt_const_mul Complex.I
  have hA : HasDerivAt (fun w => 1 + Complex.I * w) Complex.I z := by
    convert! HasDerivAt.add (hasDerivAt_const z 1) hI using 1
    simp
  have hN : HasDerivAt (fun w => p * (1 + Complex.I * w)) (p * Complex.I) z :=
    (hasDerivAt_const_mul p).comp z hA
  have hD : HasDerivAt (fun w => 1 - Complex.I * w) (-Complex.I) z := by
    convert! HasDerivAt.sub (hasDerivAt_const z 1) hI using 1
    simp
  convert! hN.div hD (forward_denom_ne_zero hz) using 1
  ring

private theorem hasDerivAt_inverse (p : ℂ) {w : ℂ} (hw : w ≠ -p) :
    HasDerivAt (inverse p) (-2 * Complex.I * p / (p + w) ^ 2) w := by
  have hA : HasDerivAt (fun z => p - z) (-1) w := by
    convert! HasDerivAt.sub (hasDerivAt_const w p) (hasDerivAt_id w) using 1
    simp
  have hN : HasDerivAt (fun z => Complex.I * (p - z)) (-Complex.I) w := by
    convert! (hasDerivAt_const_mul Complex.I).comp w hA using 1
    ring
  have hD : HasDerivAt (fun z => p + z) 1 w := by
    convert! HasDerivAt.add (hasDerivAt_const w p) (hasDerivAt_id w) using 1
    simp
  convert! hN.div hD (inverse_denom_ne_zero hw) using 1
  ring

private theorem contDiffOn_forward (p : ℂ) : ContDiffOn ℂ ∞ (forward p) {z | z ≠ -Complex.I} := by
  exact (contDiffOn_const.mul (contDiffOn_const.add (contDiffOn_const.mul contDiffOn_id))).div
    (contDiffOn_const.sub (contDiffOn_const.mul contDiffOn_id))
    (fun z hz => forward_denom_ne_zero hz)

private theorem contDiffOn_inverse (p : ℂ) : ContDiffOn ℂ ∞ (inverse p) {w | w ≠ -p} := by
  exact (contDiffOn_const.mul (contDiffOn_const.sub contDiffOn_id)).div
    (contDiffOn_const.add contDiffOn_id) (fun w hw => inverse_denom_ne_zero hw)

def diskBoundaryChart (p : ℂ) (hp : ‖p‖ = 1) :
    PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ℂ ℂ ∞ := by
  have hp₀ : p ≠ 0 := norm_ne_zero_iff.mp (by rw [hp]; exact one_ne_zero)
  exact {
    toFun := forward p
    invFun := inverse p
    source := {z | z ≠ -Complex.I}
    target := {w | w ≠ -p}
    map_source' := fun _ hz => forward_ne_antipode hp₀ hz
    map_target' := fun _ hw => inverse_ne_pole hp₀ hw
    left_inv' := fun _ hz => inverse_forward hp₀ hz
    right_inv' := fun _ hw => forward_inverse hp₀ hw
    open_source := isOpen_ne
    open_target := isOpen_ne
    contMDiffOn_toFun := ((contDiffOn_forward p).restrict_scalars ℝ).contMDiffOn
    contMDiffOn_invFun := ((contDiffOn_inverse p).restrict_scalars ℝ).contMDiffOn }

theorem diskBoundaryChart_source (p : ℂ) (hp : ‖p‖ = 1) :
    (diskBoundaryChart p hp).source = {z | z ≠ -Complex.I} := rfl

theorem diskBoundaryChart_target (p : ℂ) (hp : ‖p‖ = 1) :
    (diskBoundaryChart p hp).target = {w | w ≠ -p} := rfl

theorem diskBoundaryChart_apply (p : ℂ) (hp : ‖p‖ = 1) (z : ℂ) :
    diskBoundaryChart p hp z = p * (1 + Complex.I * z) / (1 - Complex.I * z) := rfl

theorem diskBoundaryChart_symm_apply (p : ℂ) (hp : ‖p‖ = 1) (w : ℂ) :
    (diskBoundaryChart p hp).symm w = Complex.I * (p - w) / (p + w) := rfl

theorem diskBoundaryChart_zero (p : ℂ) (hp : ‖p‖ = 1) : diskBoundaryChart p hp 0 = p := by
  simp only [diskBoundaryChart_apply, mul_zero, add_zero, sub_zero, mul_one, div_one]

theorem hasDerivAt_diskBoundaryChart (p : ℂ) (hp : ‖p‖ = 1) {z : ℂ}
    (hz : z ∈ (diskBoundaryChart p hp).source) :
    HasDerivAt (diskBoundaryChart p hp) (2 * Complex.I * p / (1 - Complex.I * z) ^ 2) z :=
  hasDerivAt_forward p hz

theorem hasDerivAt_diskBoundaryChart_symm (p : ℂ) (hp : ‖p‖ = 1) {w : ℂ}
    (hw : w ∈ (diskBoundaryChart p hp).target) :
    HasDerivAt (diskBoundaryChart p hp).symm (-2 * Complex.I * p / (p + w) ^ 2) w :=
  hasDerivAt_inverse p hw

theorem deriv_diskBoundaryChart_ne_zero (p : ℂ) (hp : ‖p‖ = 1) {z : ℂ}
    (hz : z ∈ (diskBoundaryChart p hp).source) : deriv (diskBoundaryChart p hp) z ≠ 0 := by
  rw [(hasDerivAt_diskBoundaryChart p hp hz).deriv]
  apply div_ne_zero
  · exact mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero)
      (norm_ne_zero_iff.mp (by rw [hp]; exact one_ne_zero))
  · exact pow_ne_zero 2 (forward_denom_ne_zero hz)

theorem norm_diskBoundaryChart_le_one_iff (p : ℂ) (hp : ‖p‖ = 1) {z : ℂ}
    (hz : z ∈ (diskBoundaryChart p hp).source) : ‖diskBoundaryChart p hp z‖ ≤ 1 ↔ 0 ≤ z.im :=
  norm_forward_le_one_iff hp hz

theorem norm_diskBoundaryChart_lt_one_iff (p : ℂ) (hp : ‖p‖ = 1) {z : ℂ}
    (hz : z ∈ (diskBoundaryChart p hp).source) : ‖diskBoundaryChart p hp z‖ < 1 ↔ 0 < z.im :=
  norm_forward_lt_one_iff hp hz

theorem norm_diskBoundaryChart_eq_one_iff (p : ℂ) (hp : ‖p‖ = 1) {z : ℂ}
    (hz : z ∈ (diskBoundaryChart p hp).source) : ‖diskBoundaryChart p hp z‖ = 1 ↔ z.im = 0 :=
  norm_forward_eq_one_iff hp hz

private theorem ne_neg_I_of_im_nonneg {z : ℂ} (hz : 0 ≤ z.im) : z ≠ -Complex.I := by
  intro he
  rw [he] at hz
  norm_num at hz

theorem diskBoundaryChart_image_upperHalfPlane (p : ℂ) (hp : ‖p‖ = 1) :
    diskBoundaryChart p hp '' {z | 0 < z.im} = Metric.ball (0 : ℂ) 1 := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact mem_ball_zero_iff.mpr ((norm_diskBoundaryChart_lt_one_iff p hp
      (ne_neg_I_of_im_nonneg hz.le)).mpr hz)
  · intro hw
    have hn : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    have ht : w ∈ (diskBoundaryChart p hp).target := by
      intro he
      rw [he, norm_neg, hp] at hn
      exact (lt_irrefl (1 : ℝ)) hn
    have hs : (diskBoundaryChart p hp).symm w ∈ (diskBoundaryChart p hp).source :=
      (diskBoundaryChart p hp).toPartialEquiv.map_target ht
    have hi : diskBoundaryChart p hp ((diskBoundaryChart p hp).symm w) = w :=
      (diskBoundaryChart p hp).toPartialEquiv.right_inv ht
    refine ⟨(diskBoundaryChart p hp).symm w, ?_, hi⟩
    apply (norm_diskBoundaryChart_lt_one_iff p hp hs).mp
    rwa [hi]

theorem diskBoundaryChart_image_closed_upperHalfPlane (p : ℂ) (hp : ‖p‖ = 1) :
    diskBoundaryChart p hp '' {z | 0 ≤ z.im} = Metric.closedBall (0 : ℂ) 1 \ {-p} := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hs : z ∈ (diskBoundaryChart p hp).source := ne_neg_I_of_im_nonneg hz
    refine ⟨mem_closedBall_zero_iff.mpr ((norm_diskBoundaryChart_le_one_iff p hp hs).mpr hz), ?_⟩
    exact (diskBoundaryChart p hp).toOpenPartialHomeomorph.map_source hs
  · rintro ⟨hw, ht⟩
    have hs : (diskBoundaryChart p hp).symm w ∈ (diskBoundaryChart p hp).source :=
      (diskBoundaryChart p hp).toPartialEquiv.map_target ht
    have hi : diskBoundaryChart p hp ((diskBoundaryChart p hp).symm w) = w :=
      (diskBoundaryChart p hp).toPartialEquiv.right_inv ht
    refine ⟨(diskBoundaryChart p hp).symm w, ?_, hi⟩
    apply (norm_diskBoundaryChart_le_one_iff p hp hs).mp
    rw [hi]
    exact mem_closedBall_zero_iff.mp hw

theorem diskBoundaryChart_image_real_axis (p : ℂ) (hp : ‖p‖ = 1) :
    diskBoundaryChart p hp '' {z | z.im = 0} = Metric.sphere (0 : ℂ) 1 \ {-p} := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hs : z ∈ (diskBoundaryChart p hp).source := ne_neg_I_of_im_nonneg hz.ge
    refine ⟨?_, (diskBoundaryChart p hp).toOpenPartialHomeomorph.map_source hs⟩
    exact mem_sphere_zero_iff_norm.mpr ((norm_diskBoundaryChart_eq_one_iff p hp hs).mpr hz)
  · rintro ⟨hw, ht⟩
    have hs : (diskBoundaryChart p hp).symm w ∈ (diskBoundaryChart p hp).source :=
      (diskBoundaryChart p hp).toPartialEquiv.map_target ht
    have hi : diskBoundaryChart p hp ((diskBoundaryChart p hp).symm w) = w :=
      (diskBoundaryChart p hp).toPartialEquiv.right_inv ht
    refine ⟨(diskBoundaryChart p hp).symm w, ?_, hi⟩
    apply (norm_diskBoundaryChart_eq_one_iff p hp hs).mp
    rw [hi]
    exact mem_sphere_zero_iff_norm.mp hw


end Complex
end
end
-- ====== end DifferentialGeometry/Analysis/Complex/DiskBoundaryChart.lean ======

-- ====== begin DifferentialGeometry/Geometry/Coordinates/OrthogonalCurve.lean ======
section


noncomputable section
open Set Filter
open scoped Topology ContDiff

namespace DifferentialGeometry.Geometry

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private def normalProjection (B : V →L[ℝ] V →L[ℝ] ℝ) (t : V) : V →L[ℝ] V :=
  ContinuousLinearMap.id ℝ V - (B t t)⁻¹ • (B t).smulRight t

private theorem normalProjection_apply (B : V →L[ℝ] V →L[ℝ] ℝ) (t v : V) :
    normalProjection B t v = v - (B t v / B t t) • t := by
  simp only [normalProjection, sub_apply, ContinuousLinearMap.id_apply,
    smul_apply, ContinuousLinearMap.smulRight_apply, smul_smul, div_eq_mul_inv]
  rw [mul_comm]

private theorem apply_normalProjection (B : V →L[ℝ] V →L[ℝ] ℝ) (t v : V)
    (ht : B t t ≠ 0) : B t (normalProjection B t v) = 0 := by
  rw [normalProjection_apply, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ ht, sub_self]

private def affineCurveMap (c : ℝ → V) (N : ℝ → V →L[ℝ] V)
    (l : V →L[ℝ] ℝ) (t : V) (z : V) : V :=
  c (l z) + N (l z) (z - l z • t)

private theorem affineCurveMap_axis (c : ℝ → V) (N : ℝ → V →L[ℝ] V)
    (l : V →L[ℝ] ℝ) (t : V) (hlt : l t = 1) (s : ℝ) :
    affineCurveMap c N l t (s • t) = c s := by
  simp [affineCurveMap, map_smul, hlt]

private theorem hasFDerivAt_affineCurveMap_axis {c : ℝ → V} {N : ℝ → V →L[ℝ] V}
    {l : V →L[ℝ] ℝ} {t : V} (hlt : l t = 1) {s : ℝ}
    (hc : DifferentiableAt ℝ c s) (hN : DifferentiableAt ℝ N s) :
    HasFDerivAt (affineCurveMap c N l t)
      (l.smulRight (deriv c s) + (N s).comp
        (ContinuousLinearMap.id ℝ V - l.smulRight t)) (s • t) := by
  let A : V →L[ℝ] V := ContinuousLinearMap.id ℝ V - l.smulRight t
  have hls : l (s • t) = s := by simp [map_smul, hlt]
  have hAz : A (s • t) = 0 := by simp [A, hlt]
  have hcD := (show HasFDerivAt c (ContinuousLinearMap.toSpanSingleton ℝ (deriv c s))
    (l (s • t)) by rw [hls]; exact hc.hasDerivAt.hasFDerivAt).comp (s • t) l.hasFDerivAt
  have hND := (show HasFDerivAt N (fderiv ℝ N s) (l (s • t)) by
    rw [hls]; exact hN.hasFDerivAt).comp (s • t) l.hasFDerivAt
  have hd := hcD.add (hND.clm_apply A.hasFDerivAt)
  convert! hd using 1
  ext v
  simp [hls, hAz, A]

private theorem contDiffOn_normalProjection {J : Set ℝ} {B : ℝ → V →L[ℝ] V →L[ℝ] ℝ}
    {T : ℝ → V} (hB : ContDiffOn ℝ ∞ B J) (hT : ContDiffOn ℝ ∞ T J)
    (hq : ∀ s ∈ J, B s (T s) (T s) ≠ 0) :
    ContDiffOn ℝ ∞ (fun s => normalProjection (B s) (T s)) J := by
  have hqC := (hB.clm_apply hT).clm_apply hT
  exact contDiffOn_const.sub ((hqC.inv hq).smul ((hB.clm_apply hT).smulRight hT))

theorem exists_orthogonal_curve_coordinates [CompleteSpace V]
    {J : Set ℝ} (hJ : IsOpen J) (h0 : (0 : ℝ) ∈ J)
    {c : ℝ → V} (hc : ContDiffOn ℝ ∞ c J)
    {B : ℝ → V →L[ℝ] V →L[ℝ] ℝ} (hB : ContDiffOn ℝ ∞ B J)
    (hq0 : B 0 (deriv c 0) (deriv c 0) ≠ 0) :
    let t := deriv c 0
    let l : V →L[ℝ] ℝ := (B 0 t t)⁻¹ • B 0 t
    ∃ e : OpenPartialHomeomorph V V,
      0 ∈ e.source ∧ e.source ⊆ l ⁻¹' J ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      (∀ z, e z = c (l z) + (z - l z • t) -
        (B (l z) (deriv c (l z)) (z - l z • t) /
          B (l z) (deriv c (l z)) (deriv c (l z))) • deriv c (l z)) ∧
      ∀ s, s • t ∈ e.source →
        e (s • t) = c s ∧ e.symm (c s) = s • t ∧
        B s (deriv c s) (deriv c s) ≠ 0 ∧
        ∀ v, B s (fderiv ℝ e (s • t) t) (fderiv ℝ e (s • t) v) =
          B s (deriv c s) (deriv c s) * l v := by
  dsimp only
  let t := deriv c 0
  let l : V →L[ℝ] ℝ := (B 0 t t)⁻¹ • B 0 t
  have hlt : l t = 1 := by simp only [l, smul_apply, smul_eq_mul]; exact inv_mul_cancel₀ hq0
  let T := deriv c
  let q : ℝ → ℝ := fun s => B s (T s) (T s)
  have hT : ContDiffOn ℝ ∞ T J := hc.deriv_of_isOpen hJ (by simp)
  have hq : ContDiffOn ℝ ∞ q J := (hB.clm_apply hT).clm_apply hT
  let K : Set ℝ := J ∩ q ⁻¹' {r : ℝ | r ≠ 0}
  have hK : IsOpen K := hq.continuousOn.isOpen_inter_preimage hJ isOpen_ne
  have h0K : (0 : ℝ) ∈ K := ⟨h0, hq0⟩
  let N : ℝ → V →L[ℝ] V := fun s => normalProjection (B s) (T s)
  have hN : ContDiffOn ℝ ∞ N K :=
    contDiffOn_normalProjection (hB.mono inter_subset_left) (hT.mono inter_subset_left)
      (fun s hs => hs.2)
  let F := affineCurveMap c N l t
  have hF : ContDiffOn ℝ ∞ F (l ⁻¹' K) :=
    ((hc.mono inter_subset_left).comp l.contDiff.contDiffOn (fun z hz => hz)).add
      ((hN.comp l.contDiff.contDiffOn (fun z hz => hz)).clm_apply
        (contDiffOn_id.sub (l.contDiff.contDiffOn.smul contDiffOn_const)))
  have hU : IsOpen (l ⁻¹' K) := hK.preimage l.continuous
  have h0U : (0 : V) ∈ l ⁻¹' K := by simpa using h0K
  have hA (v : V) : N 0 v = v - l v • t := by
    rw [normalProjection_apply]
    simp only [l, smul_apply, smul_eq_mul, div_eq_mul_inv]
    rw [mul_comm]
  have hd0 := hasFDerivAt_affineCurveMap_axis hlt
    ((hc.contDiffAt (hJ.mem_nhds h0)).differentiableAt (by simp))
    ((hN.contDiffAt (hK.mem_nhds h0K)).differentiableAt (by simp))
  have hD0 : l.smulRight (deriv c 0) + (N 0).comp
      (ContinuousLinearMap.id ℝ V - l.smulRight t) = ContinuousLinearMap.id ℝ V := by
    ext v
    change l v • t + N 0 (v - l v • t) = v
    rw [hA]
    simp only [map_sub, map_smul, hlt, smul_eq_mul, mul_one, sub_self, zero_smul, sub_zero]
    exact add_sub_cancel _ _
  rw [zero_smul, hD0] at hd0
  obtain ⟨e, he0, heU, he, hei, heF⟩ :=
    DifferentialGeometry.Analysis.exists_localInverse_of_hasFDerivAt_equiv
      (A := ContinuousLinearEquiv.refl ℝ V) hF hU h0U hd0
  refine ⟨e, he0, fun z hz => (heU hz).1, he, hei, ?_, ?_⟩
  · intro z
    rw [heF]
    change c (l z) + N (l z) (z - l z • t) = _
    rw [normalProjection_apply]
    exact (add_sub_assoc _ _ _).symm
  · intro s hs
    have hls : l (s • t) = s := by simp [map_smul, hlt]
    have hsK : s ∈ K := by
      have hh := heU hs
      change l (s • t) ∈ K at hh
      rwa [hls] at hh
    have heaxis : e (s • t) = c s := (heF _).trans (affineCurveMap_axis c N l t hlt s)
    refine ⟨heaxis, ?_, hsK.2, ?_⟩
    · rw [← heaxis]
      exact e.left_inv hs
    · have hd := hasFDerivAt_affineCurveMap_axis hlt
        ((hc.contDiffAt (hJ.mem_nhds hsK.1)).differentiableAt (by simp))
        ((hN.contDiffAt (hK.mem_nhds hsK)).differentiableAt (by simp))
      have heF' : (e : V → V) = F := funext heF
      intro v
      rw [heF', hd.fderiv]
      have hDt : (l.smulRight (deriv c s) + (N s).comp
          (ContinuousLinearMap.id ℝ V - l.smulRight t)) t = deriv c s := by simp [hlt]
      rw [hDt]
      change B s (deriv c s) (l v • deriv c s + N s (v - l v • t)) = _
      rw [map_add, map_smul, smul_eq_mul,
        apply_normalProjection (B s) (deriv c s) (v - l v • t) hsK.2, add_zero, mul_comm]

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Coordinates/OrthogonalCurve.lean ======

-- ====== begin DifferentialGeometry/Geometry/Coordinates/EmbeddedCurve.lean ======
section


noncomputable section
open Set Filter Bundle Manifold
open scoped Topology ContDiff Manifold

namespace DifferentialGeometry.Geometry

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem contDiffOn_chartMetricBilin (g : SmoothRiemannianMetric I M) (a : M) :
    ContDiffOn ℝ ∞ (chartMetricBilin g a) (extChartAt I a).target := by
  apply contDiffOn_clm_apply.mpr
  intro v
  apply contDiffOn_clm_apply.mpr
  intro w
  have hEq (z : E) : chartMetricBilin g a z v w =
      ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        Operator.chartGramOnE g a i j z * Riemannian.Geodesic.chartCoord (E := E) i v *
          Riemannian.Geodesic.chartCoord (E := E) j w := by
    exact Riemannian.AlongCurve.inner_eq_chartGramOnE_bilinear_on_baseSet g a v w
  have hs : ContDiffOn ℝ ∞ (fun z : E =>
      ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        Operator.chartGramOnE g a i j z * Riemannian.Geodesic.chartCoord (E := E) i v *
          Riemannian.Geodesic.chartCoord (E := E) j w) (extChartAt I a).target := by
    apply ContDiffOn.sum
    intro i _
    apply ContDiffOn.sum
    intro j _
    exact ((Operator.chartGramOnE_contDiffOn g a i j).mul contDiffOn_const).mul contDiffOn_const
  exact hs.congr (fun z _ => hEq z)

omit [FiniteDimensional ℝ E] in
private theorem chartMetricBilin_pos (g : SmoothRiemannianMetric I M) (a : M)
    {z : E} (hz : z ∈ (extChartAt I a).target) {v : E} (hv : v ≠ 0) :
    0 < chartMetricBilin g a z v v := by
  have hp : (extChartAt I a).symm z ∈ (trivializationAt E (TangentSpace I) a).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet, extChartAt_source] using
      (extChartAt I a).map_target hz
  apply g.pos
  intro hzero
  apply hv
  change Connection.trivFromE I a ((extChartAt I a).symm z) v = 0 at hzero
  calc
    v = Connection.trivToE I a ((extChartAt I a).symm z)
        (Connection.trivFromE I a ((extChartAt I a).symm z) v) :=
      (Connection.trivToE_trivFromE I a hp v).symm
    _ = 0 := by rw [hzero, map_zero]

omit [FiniteDimensional ℝ E] in
private theorem deriv_chartCurve_zero {c : ℝ → M}
    (hc : MDifferentiableAt 𝓘(ℝ, ℝ) I c 0) :
    deriv (fun s => extChartAt I (c 0) (c s)) 0 =
      mfderiv 𝓘(ℝ, ℝ) I c 0 1 := by
  have hh := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := I) (I'' := 𝓘(ℝ, E)) 0
    (mdifferentiableAt_extChartAt (I := I) (mem_chart_source H (c 0))) hc
  rw [mfderiv_eq_fderiv, mfderiv_extChartAt_self] at hh
  have hv := congrArg (fun D => NormedSpace.fromTangentSpace (𝕜 := ℝ)
    (extChartAt I (c 0) (c 0))
      (D ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℝ)).symm (1 : ℝ)))) hh
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply,
    fderiv_apply_one_eq_deriv] using! hv

private theorem exists_restrict_curve_axis
    {V C N : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace C] [TopologicalSpace N]
    {γ : C → N} (hγ : Topology.IsEmbedding γ)
    (p : OpenPartialHomeomorph ℝ C) (hp0 : (0 : ℝ) ∈ p.source)
    (e : OpenPartialHomeomorph V N) (he0 : (0 : V) ∈ e.source)
    {l : V →L[ℝ] ℝ} {t : V} (hlt : l t = 1)
    (haxis : ∀ s, s • t ∈ e.source → e (s • t) = γ (p s)) :
    ∃ U : Set V, IsOpen U ∧ (0 : V) ∈ U ∧ U ⊆ e.source ∧
      ∀ x ∈ e.target, e.symm x ∈ U →
        (x ∈ range γ ↔ e.symm x = l (e.symm x) • t) := by
  let S : Set ℝ := p.source ∩ (fun s : ℝ => s • t) ⁻¹' e.source
  have hS : IsOpen S := p.open_source.inter
    (e.open_source.preimage (continuous_id.smul continuous_const))
  have h0S : (0 : ℝ) ∈ S := ⟨hp0, by simpa using he0⟩
  have hD : IsOpen (p '' S) := p.isOpen_image_of_subset_source hS inter_subset_left
  obtain ⟨W, hW, hpre⟩ := hγ.isInducing.isOpen_iff.mp hD
  have hc0 : e (0 : V) ∈ W := by
    have hpW : p 0 ∈ γ ⁻¹' W := by rw [hpre]; exact mem_image_of_mem p h0S
    have heq : e (0 : V) = γ (p 0) := by simpa using haxis 0 (by simpa using he0)
    rw [heq]
    exact hpW
  refine ⟨e.source ∩ e ⁻¹' W, e.isOpen_inter_preimage hW, ⟨he0, hc0⟩,
    inter_subset_left, ?_⟩
  intro x hx hxU
  constructor
  · rintro ⟨a, rfl⟩
    have hWa : a ∈ γ ⁻¹' W := by
      change γ a ∈ W
      rw [← e.right_inv hx]
      exact hxU.2
    rw [hpre] at hWa
    obtain ⟨s, hs, hsa⟩ := hWa
    have hEs : e (s • t) = γ a := (haxis s hs.2).trans (congrArg γ hsa)
    have hi : e.symm (γ a) = s • t := by rw [← hEs]; exact e.left_inv hs.2
    rw [hi]
    simp [map_smul, hlt]
  · intro hxt
    refine ⟨p (l (e.symm x)), ?_⟩
    rw [← haxis (l (e.symm x)) (by rw [← hxt]; exact e.map_target hx), ← hxt]
    exact e.right_inv hx

omit [FiniteDimensional ℝ E] in
private theorem chartMetricBilin_eq_pullback [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (a : M) {z : E}
    (hz : z ∈ (extChartAt I a).target) (v w : E) :
    chartMetricBilin g a z v w =
      g.inner ((extChartAt I a).symm z)
        (mfderiv 𝓘(ℝ, E) I (extChartAt I a).symm z v)
        (mfderiv 𝓘(ℝ, E) I (extChartAt I a).symm z w) := by
  have hp : (extChartAt I a).symm z ∈ (chartAt H a).source := by
    simpa only [extChartAt_source] using (extChartAt I a).map_target hz
  have hL : Connection.trivFromE I a ((extChartAt I a).symm z) =
      mfderiv 𝓘(ℝ, E) I (extChartAt I a).symm z := by
    rw [Connection.trivFromE, TangentBundle.symmL_trivializationAt hp,
      (extChartAt I a).right_inv hz, I.range_eq_univ, mfderivWithin_univ]
  change g.inner ((extChartAt I a).symm z)
    (Connection.trivFromE I a ((extChartAt I a).symm z) v)
    (Connection.trivFromE I a ((extChartAt I a).symm z) w) = _
  rw [hL]
  rfl

private theorem exists_orthogonal_local_curve_chart [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) {c : ℝ → M} {J : Set ℝ}
    (hJ : IsOpen J) (h0 : (0 : ℝ) ∈ J)
    (hc : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ c J)
    (hv : mfderiv 𝓘(ℝ, ℝ) I c 0 1 ≠ 0) :
    ∃ (t : E) (l : E →L[ℝ] ℝ) (Φ : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞),
      l t = 1 ∧ 0 ∈ Φ.source ∧ Φ 0 = c 0 ∧ Φ.source ⊆ l ⁻¹' J ∧
      ∀ s, s • t ∈ Φ.source → Φ (s • t) = c s ∧
        0 < g.inner (Φ (s • t))
          (mfderiv 𝓘(ℝ, E) I Φ (s • t) t) (mfderiv 𝓘(ℝ, E) I Φ (s • t) t) ∧
        ∀ v : E, g.inner (Φ (s • t))
            (mfderiv 𝓘(ℝ, E) I Φ (s • t) t) (mfderiv 𝓘(ℝ, E) I Φ (s • t) v) =
          g.inner (Φ (s • t))
            (mfderiv 𝓘(ℝ, E) I Φ (s • t) t) (mfderiv 𝓘(ℝ, E) I Φ (s • t) t) * l v := by
  let a := c 0
  let α := extChartAtPartialDiffeomorph I ∞ a
  let J' : Set ℝ := J ∩ c ⁻¹' α.source
  have hJ' : IsOpen J' := hc.continuousOn.isOpen_inter_preimage hJ α.open_source
  have h0' : (0 : ℝ) ∈ J' := ⟨h0, mem_extChartAt_source a⟩
  let cc : ℝ → E := fun s => extChartAt I a (c s)
  have hcc : ContDiffOn ℝ ∞ cc J' := contMDiffOn_iff_contDiffOn.mp
    (α.contMDiffOn_toFun.comp (hc.mono inter_subset_left) inter_subset_right)
  have hccmap : MapsTo cc J' (extChartAt I a).target :=
    fun s hs => (extChartAt I a).map_source hs.2
  let B : ℝ → E →L[ℝ] E →L[ℝ] ℝ := fun s => chartMetricBilin g a (cc s)
  have hB : ContDiffOn ℝ ∞ B J' := (contDiffOn_chartMetricBilin g a).comp hcc hccmap
  have hdc : deriv cc 0 ≠ 0 := by
    rw [deriv_chartCurve_zero ((hc.contMDiffAt (hJ.mem_nhds h0)).mdifferentiableAt (by simp))]
    exact hv
  have hq0 : B 0 (deriv cc 0) (deriv cc 0) ≠ 0 :=
    (chartMetricBilin_pos g a (hccmap h0') hdc).ne'
  let t := deriv cc 0
  let l : E →L[ℝ] ℝ := (B 0 t t)⁻¹ • B 0 t
  have hlt : l t = 1 := by simp only [l, smul_apply, smul_eq_mul]; exact inv_mul_cancel₀ hq0
  obtain ⟨e, he0, heJ, he, hei, _, haxis⟩ :=
    exists_orthogonal_curve_coordinates hJ' h0' hcc hB hq0
  let R : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E E ∞ :=
    { e.toPartialEquiv with
      open_source := e.open_source
      open_target := e.open_target
      contMDiffOn_toFun := contMDiffOn_iff_contDiffOn.mpr he
      contMDiffOn_invFun := contMDiffOn_iff_contDiffOn.mpr hei }
  let Φ : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞ := R.trans α.symm
  have hΦ0 : (0 : E) ∈ Φ.source := by
    refine ⟨he0, ?_⟩
    have hezero : e (0 : E) = cc 0 := by simpa using (haxis 0 (by simpa using he0)).1
    change e (0 : E) ∈ (extChartAt I a).target
    rw [hezero]
    exact hccmap h0'
  have hΦJ : Φ.source ⊆ l ⁻¹' J := fun z hz => (heJ hz.1).1
  have hsJ (s : ℝ) (hs : s • t ∈ Φ.source) : s ∈ J' := by
    have hh := heJ hs.1
    change l (s • t) ∈ J' at hh
    simpa only [map_smul, hlt, smul_eq_mul, mul_one] using hh
  have hΦaxis (s : ℝ) (hs : s • t ∈ Φ.source) : Φ (s • t) = c s := by
    change (extChartAt I a).symm (e (s • t)) = c s
    rw [(haxis s hs.1).1]
    exact (extChartAt I a).left_inv (hsJ s hs).2
  have hchain (z : E) (hz : z ∈ Φ.source) : mfderiv 𝓘(ℝ, E) I Φ z =
      (mfderiv 𝓘(ℝ, E) I (extChartAt I a).symm (e z)).comp (fderiv ℝ e z) := by
    have hh := mfderiv_comp (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E)) (I'' := I) z
      (α.symm.mdifferentiableAt (by simp) hz.2) (R.mdifferentiableAt (by simp) hz.1)
    rw [mfderiv_eq_fderiv] at hh
    exact hh
  have hmetric (z : E) (hz : z ∈ Φ.source) (v w : E) :
      g.inner (Φ z) (mfderiv 𝓘(ℝ, E) I Φ z v) (mfderiv 𝓘(ℝ, E) I Φ z w) =
        chartMetricBilin g a (e z) (fderiv ℝ e z v) (fderiv ℝ e z w) := by
    rw [hchain z hz]
    exact (chartMetricBilin_eq_pullback g a hz.2 (fderiv ℝ e z v) (fderiv ℝ e z w)).symm
  refine ⟨t, l, Φ, hlt, hΦ0, ?_, hΦJ, ?_⟩
  · simpa using hΦaxis 0 (by simpa using hΦ0)
  · intro s hs
    have hdiag : g.inner (Φ (s • t))
        (mfderiv 𝓘(ℝ, E) I Φ (s • t) t) (mfderiv 𝓘(ℝ, E) I Φ (s • t) t) =
        B s (deriv cc s) (deriv cc s) := by
      rw [hmetric (s • t) hs, (haxis s hs.1).1]
      have hh := (haxis s hs.1).2.2.2 t
      change B s (fderiv ℝ e (s • t) t) (fderiv ℝ e (s • t) t) =
        B s (deriv cc s) (deriv cc s) * l t at hh
      rw [hlt, mul_one] at hh
      exact hh
    have hT : deriv cc s ≠ 0 := by
      intro hzero
      apply (haxis s hs.1).2.2.1
      rw [hzero, map_zero]
    refine ⟨hΦaxis s hs, ?_, ?_⟩
    · rw [hdiag]
      exact chartMetricBilin_pos g a (hccmap (hsJ s hs)) hT
    · intro v
      rw [hdiag]
      erw [hmetric (s • t) hs t v]
      rw [(haxis s hs.1).1]
      exact (haxis s hs.1).2.2.2 v

theorem exists_orthogonal_chart_of_embedded_curve [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) {C : Type*} [TopologicalSpace C]
    {γ : C → M} (hγ : Topology.IsEmbedding γ)
    (p : OpenPartialHomeomorph ℝ C) (hp0 : (0 : ℝ) ∈ p.source)
    (hc : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ (γ ∘ p) p.source)
    (hv : mfderiv 𝓘(ℝ, ℝ) I (γ ∘ p) 0 1 ≠ 0) :
    ∃ (t : E) (l : E →L[ℝ] ℝ) (Φ : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞),
      l t = 1 ∧ 0 ∈ Φ.source ∧ Φ 0 = γ (p 0) ∧ Φ.source ⊆ l ⁻¹' p.source ∧
      (∀ s, s • t ∈ Φ.source → Φ (s • t) = γ (p s) ∧
        0 < g.inner (Φ (s • t))
          (mfderiv 𝓘(ℝ, E) I Φ (s • t) t) (mfderiv 𝓘(ℝ, E) I Φ (s • t) t) ∧
        ∀ v : E, g.inner (Φ (s • t))
            (mfderiv 𝓘(ℝ, E) I Φ (s • t) t) (mfderiv 𝓘(ℝ, E) I Φ (s • t) v) =
          g.inner (Φ (s • t))
            (mfderiv 𝓘(ℝ, E) I Φ (s • t) t) (mfderiv 𝓘(ℝ, E) I Φ (s • t) t) * l v) ∧
      ∀ x ∈ Φ.target, x ∈ range γ ↔ Φ.symm x - l (Φ.symm x) • t = 0 := by
  obtain ⟨t, l, Φ, hlt, hΦ0, hΦc, hΦJ, haxis⟩ :=
    exists_orthogonal_local_curve_chart g p.open_source hp0 hc hv
  obtain ⟨U, hU, hU0, hUs, hcurve⟩ := exists_restrict_curve_axis hγ p hp0
    Φ.toOpenPartialHomeomorph hΦ0 hlt (fun s hs => (haxis s hs).1)
  let ψ := Φ.toOpenPartialHomeomorph.restrOpen U hU
  let Ψ : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞ :=
    { ψ.toPartialEquiv with
      open_source := ψ.open_source
      open_target := ψ.open_target
      contMDiffOn_toFun := Φ.contMDiffOn_toFun.mono inter_subset_left
      contMDiffOn_invFun := Φ.contMDiffOn_invFun.mono inter_subset_left }
  refine ⟨t, l, Ψ, hlt, ⟨hΦ0, hU0⟩, hΦc, fun z hz => hΦJ hz.1,
    fun s hs => haxis s hs.1, ?_⟩
  intro x hx
  have hh := hcurve x hx.1 (Ψ.toOpenPartialHomeomorph.map_target hx).2
  exact hh.trans sub_eq_zero.symm

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Coordinates/EmbeddedCurve.lean ======

-- ====== begin DifferentialGeometry/Geometry/Coordinates/ConformalEnergy.lean ======
section


noncomputable section
open Set Filter Bundle Manifold InnerProductSpace
open scoped Topology ContDiff Manifold

namespace DifferentialGeometry.Geometry

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
private theorem continuousOn_coordinateMetric (g : SmoothRiemannianMetric I M)
    (Φ : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞) :
    ContinuousOn (pullbackMetricCoefficients g Φ) Φ.source :=
  (contDiffOn_pullback_metric_coefficients g Φ.open_source Φ.contMDiffOn_toFun).continuousOn

omit [FiniteDimensional ℝ E] in
private theorem coordinateMetric_pos (g : SmoothRiemannianMetric I M)
    (Φ : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞) {x : E} (hx : x ∈ Φ.source)
    {v : E} (hv : v ≠ 0) : 0 < pullbackMetricCoefficients g Φ x v v :=
  pullbackMetricCoefficients_pos g
    ((Φ.isLocalDiffeomorphAt 𝓘(ℝ, E) I ∞ hx).mfderivToContinuousLinearEquiv
      (by simp)).injective hv

omit [FiniteDimensional ℝ E] in
private theorem coordinateMetric_posSemidef (g : SmoothRiemannianMetric I M)
    (Φ : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞) (x : E) :
    LinearMap.IsPosSemidef (pullbackMetricCoefficients g Φ x).toBilinForm :=
  pullbackMetricCoefficients_isPosSemidef g Φ x

private theorem exists_compact_coordinateMetric_bounds (g : SmoothRiemannianMetric I M)
    (Φ : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞) {K : Set E}
    (hK : IsCompact K) (hKs : K ⊆ Φ.source) :
    ∃ m A : ℝ, 0 < m ∧ m ≤ A ∧ ∀ x ∈ K, ∀ v : E,
      m * ‖v‖ ^ 2 ≤ pullbackMetricCoefficients g Φ x v v ∧ pullbackMetricCoefficients g Φ x v v ≤ A * ‖v‖ ^ 2 := by
  have hc := (continuousOn_coordinateMetric g Φ).mono hKs
  obtain ⟨m, hm, hml⟩ := exists_pos_mul_norm_sq_le_bilinear_of_isCompact hK (pullbackMetricCoefficients g Φ)
    hc (fun x hx v hv => coordinateMetric_pos g Φ (hKs hx) hv)
  have hcq : ContinuousOn (fun p : E × E => pullbackMetricCoefficients g Φ p.1 p.2 p.2)
      (K ×ˢ Metric.closedBall (0 : E) 1) :=
    ((hc.comp (s := K ×ˢ Metric.closedBall (0 : E) 1) continuousOn_fst (fun _ hp => hp.1)).clm_apply continuousOn_snd).clm_apply
      continuousOn_snd
  obtain ⟨C, hC⟩ := (hK.prod (isCompact_closedBall (0 : E) 1)).exists_bound_of_continuousOn hcq
  refine ⟨m, max m C, hm, le_max_left _ _, fun x hx v => ⟨hml x hx v, ?_⟩⟩
  by_cases hv : v = 0
  · simp [hv]
  let w := (‖v‖⁻¹ : ℝ) • v
  have hw : ‖w‖ = 1 := norm_smul_inv_norm hv
  have hunit : w ∈ Metric.closedBall (0 : E) 1 := by
    simpa only [Metric.mem_closedBall, dist_zero_right, hw] using (le_refl (1 : ℝ))
  have hb : pullbackMetricCoefficients g Φ x w w ≤ max m C :=
    (le_abs_self _).trans ((hC (x, w) ⟨hx, hunit⟩).trans (le_max_right _ _))
  have hrestore : ‖v‖ • w = v := by
    simp only [w, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv), one_smul]
  calc
    pullbackMetricCoefficients g Φ x v v = ‖v‖ ^ 2 * pullbackMetricCoefficients g Φ x w w := by
      conv_lhs => rw [← hrestore]
      simp only [map_smul, smul_apply, smul_eq_mul]
      ring
    _ ≤ ‖v‖ ^ 2 * max m C := mul_le_mul_of_nonneg_left hb (sq_nonneg _)
    _ = max m C * ‖v‖ ^ 2 := mul_comm _ _

private theorem exists_local_coordinateMetric_bounds (g : SmoothRiemannianMetric I M)
    (Φ : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞) {x₀ : E} (hx₀ : x₀ ∈ Φ.source) :
    ∃ r m A : ℝ, 0 < r ∧ 0 < m ∧ m ≤ A ∧ Metric.closedBall x₀ r ⊆ Φ.source ∧
      ∀ x ∈ Metric.closedBall x₀ r, ∀ v : E,
        m * ‖v‖ ^ 2 ≤ pullbackMetricCoefficients g Φ x v v ∧ pullbackMetricCoefficients g Φ x v v ≤ A * ‖v‖ ^ 2 := by
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp (Φ.open_source.mem_nhds hx₀)
  have hs : Metric.closedBall x₀ (δ / 2) ⊆ Φ.source :=
    (Metric.closedBall_subset_ball (by linarith : δ / 2 < δ)).trans hsub
  obtain ⟨m, A, hm, hmA, hb⟩ := exists_compact_coordinateMetric_bounds g Φ (isCompact_closedBall _ _) hs
  exact ⟨δ / 2, m, A, half_pos hδ, hm, hmA, hs, hb⟩

omit [FiniteDimensional ℝ E] in
private theorem norm_sq_add_le_transverse_of_conformal
    (B : E →L[ℝ] E →L[ℝ] ℝ) (hB : LinearMap.IsPosSemidef B.toBilinForm)
    {m A : ℝ} (hm : 0 < m) (hlo : ∀ v : E, m * ‖v‖ ^ 2 ≤ B v v)
    (hhi : ∀ v : E, B v v ≤ A * ‖v‖ ^ 2)
    {u v : E} (ho : B u v = 0) (he : B u u = B v v) (t : E) (a b : ℝ) :
    ‖u‖ ^ 2 + ‖v‖ ^ 2 ≤ (2 * A / m) * (‖u - a • t‖ ^ 2 + ‖v - b • t‖ ^ 2) := by
  have hb := hB.apply_self_le_sum_sub_smul_of_orthogonal ho he t a b
  change B u u ≤ B (u - a • t) (u - a • t) + B (v - b • t) (v - b • t) at hb
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hm).mpr
  nlinarith [hlo u, hlo v, hhi (u - a • t), hhi (v - b • t)]

omit [FiniteDimensional ℝ E] in
private theorem coordinateMetric_fderiv (g : SmoothRiemannianMetric I M)
    (Φ : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞) {U : ℂ → M} {z : ℂ}
    (hU : MDifferentiableAt 𝓘(ℝ, ℂ) I U z) (hz : U z ∈ Φ.target) (v w : ℂ) :
    let X := Φ.symm ∘ U
    pullbackMetricCoefficients g Φ (X z) (fderiv ℝ X z v) (fderiv ℝ X z w) =
      g.inner (U z) (mfderiv 𝓘(ℝ, ℂ) I U z v) (mfderiv 𝓘(ℝ, ℂ) I U z w) :=
  pullbackMetricCoefficients_fderiv_symm g Φ hU hz v w

theorem exists_transverse_coordinate_energy_bound (g : SmoothRiemannianMetric I M)
    (Φ : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞) {x₀ : E} (hx₀ : x₀ ∈ Φ.source)
    :
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ Metric.closedBall x₀ r ⊆ Φ.source ∧
      ∀ (t : E) (l : E →L[ℝ] ℝ) (U : ℂ → M) (z : ℂ), MDifferentiableAt 𝓘(ℝ, ℂ) I U z → U z ∈ Φ.target →
        Φ.symm (U z) ∈ Metric.closedBall x₀ r →
        g.inner (U z) (mfderiv 𝓘(ℝ, ℂ) I U z (1 : ℂ)) (mfderiv 𝓘(ℝ, ℂ) I U z Complex.I) = 0 →
        g.inner (U z) (mfderiv 𝓘(ℝ, ℂ) I U z (1 : ℂ)) (mfderiv 𝓘(ℝ, ℂ) I U z (1 : ℂ)) =
          g.inner (U z) (mfderiv 𝓘(ℝ, ℂ) I U z Complex.I) (mfderiv 𝓘(ℝ, ℂ) I U z Complex.I) →
        let X := Φ.symm ∘ U
        let Y := fun q => X q - l (X q) • t
        ‖fderiv ℝ X z 1‖ ^ 2 + ‖fderiv ℝ X z Complex.I‖ ^ 2 ≤
          C * (‖fderiv ℝ Y z 1‖ ^ 2 + ‖fderiv ℝ Y z Complex.I‖ ^ 2) := by
  obtain ⟨r, m, A, hr, hm, hmA, hrs, hb⟩ := exists_local_coordinateMetric_bounds g Φ hx₀
  have hA : 0 < A := hm.trans_le hmA
  refine ⟨r, 2 * A / m, hr, by positivity, hrs, ?_⟩
  intro t l U z hU hz hball ho he
  let X := Φ.symm ∘ U
  let Y := fun q => X q - l (X q) • t
  have hX : DifferentiableAt ℝ X z := mdifferentiableAt_iff_differentiableAt.mp
    (((Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds hz)).mdifferentiableAt
      (by simp)).comp z hU)
  have hY : fderiv ℝ Y z = fderiv ℝ X z - (l.comp (fderiv ℝ X z)).smulRight t := by
    have hl := l.hasFDerivAt.comp z hX.hasFDerivAt
    exact (hX.hasFDerivAt.sub (hl.smul_const t)).fderiv
  have ho' : pullbackMetricCoefficients g Φ (X z) (fderiv ℝ X z 1) (fderiv ℝ X z Complex.I) = 0 := by
    rw [coordinateMetric_fderiv g Φ hU hz]
    exact ho
  have he' : pullbackMetricCoefficients g Φ (X z) (fderiv ℝ X z 1) (fderiv ℝ X z 1) =
      pullbackMetricCoefficients g Φ (X z) (fderiv ℝ X z Complex.I) (fderiv ℝ X z Complex.I) := by
    rw [coordinateMetric_fderiv g Φ hU hz, coordinateMetric_fderiv g Φ hU hz]
    exact he
  have hbound := norm_sq_add_le_transverse_of_conformal (pullbackMetricCoefficients g Φ (X z))
    (coordinateMetric_posSemidef g Φ (X z)) hm
    (fun v => (hb (X z) hball v).1) (fun v => (hb (X z) hball v).2) ho' he' t
    (l (fderiv ℝ X z 1)) (l (fderiv ℝ X z Complex.I))
  change ‖fderiv ℝ X z 1‖ ^ 2 + ‖fderiv ℝ X z Complex.I‖ ^ 2 ≤
    (2 * A / m) * (‖fderiv ℝ Y z 1‖ ^ 2 + ‖fderiv ℝ Y z Complex.I‖ ^ 2)
  rw [hY]
  exact hbound

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Coordinates/ConformalEnergy.lean ======

-- ====== begin DifferentialGeometry/Geometry/HarmonicMap/BoundaryRegularity.lean ======
section


noncomputable section
open Set Filter Metric Manifold
open scoped Topology ContDiff Manifold
namespace DifferentialGeometry.Geometry

private theorem exists_halfDisk_mapsTo_of_continuousWithinAt
    {V : Type*} [TopologicalSpace V] {X : ℂ → V} {R : ℝ} (hR : 0 < R)
    (hX : ContinuousWithinAt X {z : ℂ | ‖z‖ ≤ R ∧ 0 ≤ z.im} 0)
    {Ω : Set V} (hΩ : IsOpen Ω) (h0 : X 0 ∈ Ω) :
    ∃ r : ℝ, 0 < r ∧ r < R ∧ MapsTo X {z : ℂ | ‖z‖ ≤ r ∧ 0 ≤ z.im} Ω := by
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.mp (hX (hΩ.mem_nhds h0))
  let r := min R δ / 2
  have hr : 0 < r := half_pos (lt_min hR hδ)
  have hrR : r < R := by dsimp [r]; linarith [min_le_left R δ]
  have hrδ : r < δ := by dsimp [r]; linarith [min_le_right R δ]
  refine ⟨r, hr, hrR, fun z hz => hsub ⟨?_, ⟨hz.1.trans hrR.le, hz.2⟩⟩⟩
  simpa using hz.1.trans_lt hrδ

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [I.Boundaryless]

theorem exists_contMDiffOn_halfDisk_of_orthogonal_coordinates
    (g : SmoothRiemannianMetric I M) (Φ : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞)
    (t : E) (l : E →L[ℝ] ℝ) (ht : t ≠ 0)
    {U : ℂ → M} {R : ℝ} (hR : 0 < R)
    (hU : ContinuousOn U {z : ℂ | ‖z‖ ≤ R ∧ 0 ≤ z.im})
    (hUi : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ U {z : ℂ | ‖z‖ < R ∧ 0 < z.im})
    (hmap : MapsTo U {z : ℂ | ‖z‖ ≤ R ∧ 0 ≤ z.im} Φ.target)
    (htrace : ∀ x : ℝ, |x| ≤ R → Φ.symm (U x) - l (Φ.symm (U x)) • t = 0)
    (haxis : ∀ x : ℝ, |x| ≤ R → ∀ v : E,
      pullbackMetricCoefficients g Φ (Φ.symm (U x)) t v =
        pullbackMetricCoefficients g Φ (Φ.symm (U x)) t t * l v)
    (ho : ∀ z ∈ {z : ℂ | ‖z‖ < R ∧ 0 < z.im},
      g.inner (U z) (mfderiv 𝓘(ℝ, ℂ) I U z (1 : ℂ)) (mfderiv 𝓘(ℝ, ℂ) I U z Complex.I) = 0)
    (he : ∀ z ∈ {z : ℂ | ‖z‖ < R ∧ 0 < z.im},
      g.inner (U z) (mfderiv 𝓘(ℝ, ℂ) I U z (1 : ℂ)) (mfderiv 𝓘(ℝ, ℂ) I U z (1 : ℂ)) =
        g.inner (U z) (mfderiv 𝓘(ℝ, ℂ) I U z Complex.I) (mfderiv 𝓘(ℝ, ℂ) I U z Complex.I))
    (hH : ∀ z ∈ {z : ℂ | ‖z‖ < R ∧ 0 < z.im}, planarTension g U z = 0) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < R ∧
      ContMDiffOn 𝓘(ℝ, ℂ) I ∞ U {z : ℂ | ‖z‖ ≤ ρ ∧ 0 ≤ z.im} := by
  let K : Set ℂ := {z | ‖z‖ ≤ R ∧ 0 ≤ z.im}
  let S : Set ℂ := {z | ‖z‖ < R ∧ 0 < z.im}
  let X := Φ.symm ∘ U
  let x₀ := X 0
  let a := U 0
  let e := Φ.trans (extChartAtPartialDiffeomorph I ∞ a)
  let Ω := e.source
  have h0K : (0 : ℂ) ∈ K := by simp [K, hR.le]
  have hXmap : MapsTo X K Φ.source := fun z hz =>
    Φ.toOpenPartialHomeomorph.map_target (hmap hz)
  have hX : ContinuousOn X K := Φ.contMDiffOn_invFun.continuousOn.comp hU hmap
  have hSO : IsOpen S := (isOpen_lt continuous_norm (continuous_const (y := R))).inter
    (isOpen_lt (continuous_const (y := (0 : ℝ))) Complex.continuous_im)
  have hSiK : S ⊆ K := fun z hz => ⟨hz.1.le, hz.2.le⟩
  have hXi : ContDiffOn ℝ ∞ X S :=
    (Φ.contMDiffOn_invFun.comp hUi (fun z hz => hmap (hSiK hz))).contDiffOn
  have hright (z : ℂ) (hz : z ∈ K) : Φ (X z) = U z :=
    Φ.toOpenPartialHomeomorph.right_inv (hmap hz)
  have hΩ : IsOpen Ω := e.open_source
  have hx₀ : x₀ ∈ Ω := by
    change x₀ ∈ Φ.source ∧ Φ x₀ ∈ (extChartAtPartialDiffeomorph I ∞ a).source
    refine ⟨hXmap h0K, ?_⟩
    rw [hright 0 h0K]
    exact mem_extChartAt_source a
  obtain ⟨δ, C, hδ, hC, hδs, henergy⟩ := exists_transverse_coordinate_energy_bound g Φ (hXmap h0K)
  obtain ⟨η, hη, hηs⟩ := Metric.mem_nhds_iff.mp (hΩ.mem_nhds hx₀)
  let ε := min δ (η / 2)
  have hε : 0 < ε := lt_min hδ (half_pos hη)
  have hεδ : ε ≤ δ := min_le_left _ _
  have hεη : ε < η := by dsimp [ε]; linarith [min_le_right δ (η / 2)]
  let L := Metric.closedBall x₀ ε
  have hLΩ : L ⊆ Ω := (Metric.closedBall_subset_ball hεη).trans hηs
  have hLδ : L ⊆ Metric.closedBall x₀ δ := Metric.closedBall_subset_closedBall hεδ
  obtain ⟨Q, hQ, _, hQbound, hPDE⟩ := exists_quadratic_laplacian_coordinates g Φ a
  obtain ⟨A, hA, hQA⟩ := hQbound L (isCompact_closedBall _ _) hLΩ
  obtain ⟨r, hr, hrR, hXr⟩ := exists_halfDisk_mapsTo_of_continuousWithinAt hR (hX 0 h0K)
    Metric.isOpen_ball (Metric.mem_ball_self hε)
  let Kr : Set ℂ := {z | ‖z‖ ≤ r ∧ 0 ≤ z.im}
  let Sr : Set ℂ := {z | ‖z‖ < r ∧ 0 < z.im}
  have hKrK : Kr ⊆ K := fun z hz => ⟨hz.1.trans hrR.le, hz.2⟩
  have hSrKr : Sr ⊆ Kr := fun z hz => ⟨hz.1.le, hz.2.le⟩
  have hSrS : Sr ⊆ S := fun z hz => ⟨hz.1.trans hrR, hz.2⟩
  have hSrO : IsOpen Sr := (isOpen_lt continuous_norm (continuous_const (y := r))).inter
    (isOpen_lt (continuous_const (y := (0 : ℝ))) Complex.continuous_im)
  have hXL : MapsTo X Kr L := fun z hz => Metric.ball_subset_closedBall (hXr hz)
  have hXΩ : MapsTo X Kr Ω := fun z hz => hLΩ (hXL hz)
  have hU2 : ContMDiffOn 𝓘(ℝ, ℂ) I 2 U Sr :=
    (hUi.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).mono hSrS
  have hUd (z : ℂ) (hz : z ∈ Sr) : MDifferentiableAt 𝓘(ℝ, ℂ) I U z :=
    (hU2.contMDiffAt (hSrO.mem_nhds hz)).mdifferentiableAt (by norm_num)
  have hUchart : MapsTo U Sr (Φ.target ∩ (extChartAt I a).source) := by
    intro z hz
    have hx := hXΩ (hSrKr hz)
    change X z ∈ Φ.source ∧ Φ (X z) ∈ (extChartAtPartialDiffeomorph I ∞ a).source at hx
    refine ⟨hmap (hSiK (hSrS hz)), ?_⟩
    rw [hright z (hKrK (hSrKr hz))] at hx
    exact hx.2
  have hΔX (z : ℂ) (hz : z ∈ Sr) : Laplacian.laplacian X z = Q (X z, fderiv ℝ X z) :=
    hPDE U Sr hSrO hU2 hUchart z hz (hH z (hSrS hz))
  let P : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - l.smulRight t
  have hΔY : ∀ z : ℂ, ‖z‖ < r → 0 < z.im →
      ‖Laplacian.laplacian (fun w => X w - l (X w) • t) z‖ ≤
        (4 * ‖P‖ * A * C) * ‖fderiv ℝ (fun w => X w - l (X w) • t) z‖ ^ 2 := by
    intro z hz hi
    have hs : z ∈ Sr := ⟨hz, hi⟩
    have hXd := (contDiffOn_infty.mp hXi 2).contDiffAt (hSO.mem_nhds (hSrS hs))
    apply hXd.norm_laplacian_clm_comp_le_of_energy_bound P hA hC
    · rw [hΔX z hs]
      exact hQA _ (hXL (hSrKr hs)) _
    · exact henergy t l U z (hUd z hs) (hmap (hKrK (hSrKr hs)))
        (hLδ (hXL (hSrKr hs))) (ho z (hSrS hs)) (he z (hSrS hs))
  have hBt : ∀ z ∈ Kr, 0 < pullbackMetricCoefficients g Φ (X z) t t := by
    intro z hz
    exact pullbackMetricCoefficients_pos g
      ((Φ.isLocalDiffeomorphAt 𝓘(ℝ, E) I ∞ (hXmap (hKrK hz))).mfderivToContinuousLinearEquiv
        (by simp)).injective ht
  obtain ⟨ρ, hρ, hρr, hreg⟩ := Analysis.exists_contDiffOn_halfDisk_of_conformal_transverse
    l t hr (by positivity) (hX.mono hKrK) (hXi.mono hSrS)
    (by intro z hz hi
        have heq : z = (z.re : ℂ) := by apply Complex.ext <;> simp [hi]
        have hab : |z.re| ≤ r := (Complex.abs_re_le_norm z).trans hz
        rw [heq]
        exact htrace z.re (hab.trans hrR.le))
    hΔY hΩ
    (((contDiffOn_pullback_metric_coefficients g Φ.open_source Φ.contMDiffOn_toFun).of_le
      (by norm_num)).mono (fun z hz => hz.1)) hXΩ
    (fun x _ => pullbackMetricCoefficients_isPosSemidef g Φ x) hBt
    (fun x hx => haxis x (hx.trans hrR.le))
    (by intro z hz
        rw [pullbackMetricCoefficients_fderiv_symm g Φ (hUd z hz) (hmap (hKrK (hSrKr hz)))]
        exact ho z (hSrS hz))
    (by intro z hz
        rw [pullbackMetricCoefficients_fderiv_symm g Φ (hUd z hz) (hmap (hKrK (hSrKr hz))),
          pullbackMetricCoefficients_fderiv_symm g Φ (hUd z hz) (hmap (hKrK (hSrKr hz)))]
        exact he z (hSrS hz)) hQ (fun z hz => hΔX z hz)
  refine ⟨ρ, hρ, hρr.trans hrR, ?_⟩
  have hρK : {z : ℂ | ‖z‖ ≤ ρ ∧ 0 ≤ z.im} ⊆ K :=
    fun z hz => ⟨hz.1.trans ((hρr.trans hrR).le), hz.2⟩
  exact (Φ.contMDiffOn_toFun.comp hreg.contMDiffOn (fun z hz => hXmap (hρK hz))).congr
    (fun z hz => (hright z (hρK hz)).symm)

theorem exists_contMDiffOn_halfDisk_of_embedded_curve
    (g : SmoothRiemannianMetric I M) {C : Type*} [TopologicalSpace C]
    {γ : C → M} (hγ : Topology.IsEmbedding γ)
    (p : OpenPartialHomeomorph ℝ C) (hp0 : (0 : ℝ) ∈ p.source)
    (hc : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ (γ ∘ p) p.source)
    (hv : mfderiv 𝓘(ℝ, ℝ) I (γ ∘ p) 0 1 ≠ 0)
    {U : ℂ → M} {R : ℝ} (hR : 0 < R) (h0 : U 0 = γ (p 0))
    (hU : ContinuousOn U {z : ℂ | ‖z‖ ≤ R ∧ 0 ≤ z.im})
    (hUi : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ U {z : ℂ | ‖z‖ < R ∧ 0 < z.im})
    (htrace : ∀ x : ℝ, |x| ≤ R → U x ∈ range γ)
    (ho : ∀ z ∈ {z : ℂ | ‖z‖ < R ∧ 0 < z.im},
      g.inner (U z) (mfderiv 𝓘(ℝ, ℂ) I U z (1 : ℂ)) (mfderiv 𝓘(ℝ, ℂ) I U z Complex.I) = 0)
    (he : ∀ z ∈ {z : ℂ | ‖z‖ < R ∧ 0 < z.im},
      g.inner (U z) (mfderiv 𝓘(ℝ, ℂ) I U z (1 : ℂ)) (mfderiv 𝓘(ℝ, ℂ) I U z (1 : ℂ)) =
        g.inner (U z) (mfderiv 𝓘(ℝ, ℂ) I U z Complex.I) (mfderiv 𝓘(ℝ, ℂ) I U z Complex.I))
    (hH : ∀ z ∈ {z : ℂ | ‖z‖ < R ∧ 0 < z.im}, planarTension g U z = 0) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < R ∧
      ContMDiffOn 𝓘(ℝ, ℂ) I ∞ U {z : ℂ | ‖z‖ ≤ ρ ∧ 0 ≤ z.im} := by
  obtain ⟨t, l, Φ, hlt, hΦ0, hΦc, _, haxis, hcurve⟩ :=
    exists_orthogonal_chart_of_embedded_curve g hγ p hp0 hc hv
  have h0t : U 0 ∈ Φ.target := by
    rw [h0, ← hΦc]
    exact Φ.toOpenPartialHomeomorph.map_source hΦ0
  have h0K : (0 : ℂ) ∈ {z : ℂ | ‖z‖ ≤ R ∧ 0 ≤ z.im} := by simp [hR.le]
  obtain ⟨r, hr, hrR, hmap⟩ := exists_halfDisk_mapsTo_of_continuousWithinAt hR (hU 0 h0K)
    Φ.open_target h0t
  let Kr : Set ℂ := {z | ‖z‖ ≤ r ∧ 0 ≤ z.im}
  let Sr : Set ℂ := {z | ‖z‖ < r ∧ 0 < z.im}
  have hKrK : Kr ⊆ {z : ℂ | ‖z‖ ≤ R ∧ 0 ≤ z.im} := fun z hz => ⟨hz.1.trans hrR.le, hz.2⟩
  have hSrS : Sr ⊆ {z : ℂ | ‖z‖ < R ∧ 0 < z.im} := fun z hz => ⟨hz.1.trans hrR, hz.2⟩
  have hreal (x : ℝ) (hx : |x| ≤ r) : (x : ℂ) ∈ Kr := by simpa [Kr] using hx
  have htrans (x : ℝ) (hx : |x| ≤ r) : Φ.symm (U x) - l (Φ.symm (U x)) • t = 0 :=
    (hcurve _ (hmap (hreal x hx))).mp (htrace x (hx.trans hrR.le))
  have horth (x : ℝ) (hx : |x| ≤ r) (v : E) :
      pullbackMetricCoefficients g Φ (Φ.symm (U x)) t v =
        pullbackMetricCoefficients g Φ (Φ.symm (U x)) t t * l v := by
    have hs : Φ.symm (U x) ∈ Φ.source := Φ.toOpenPartialHomeomorph.map_target (hmap (hreal x hx))
    have hrep : Φ.symm (U x) = l (Φ.symm (U x)) • t := sub_eq_zero.mp (htrans x hx)
    have ha := (haxis (l (Φ.symm (U x))) (by rwa [← hrep])).2.2 v
    rw [← hrep] at ha
    exact ha
  have ht : t ≠ 0 := by intro ht; rw [ht, map_zero] at hlt; exact zero_ne_one hlt
  obtain ⟨ρ, hρ, hρr, hreg⟩ := exists_contMDiffOn_halfDisk_of_orthogonal_coordinates g Φ t l ht hr
    (hU.mono hKrK) (hUi.mono hSrS) hmap htrans horth
    (fun z hz => ho z (hSrS hz)) (fun z hz => he z (hSrS hz)) (fun z hz => hH z (hSrS hz))
  exact ⟨ρ, hρ, hρr.trans hrR, hreg⟩


end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/HarmonicMap/BoundaryRegularity.lean ======

-- ====== begin DifferentialGeometry/Geometry/HarmonicMap/DiskBoundaryRegularity.lean ======
section


noncomputable section
open Set Filter Metric Manifold
open scoped Topology ContDiff Manifold
namespace DifferentialGeometry.Geometry

private theorem exists_regular_addCircle_parametrization
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M]
    {T : ℝ} (hT : 0 < T) {γ : AddCircle T → M} (θ : ℝ)
    (hc : ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun s : ℝ => γ (s : AddCircle T)))
    (hv : mfderiv 𝓘(ℝ, ℝ) I (fun s : ℝ => γ (s : AddCircle T)) θ (1 : ℝ) ≠ 0) :
    ∃ p : OpenPartialHomeomorph ℝ (AddCircle T), (0 : ℝ) ∈ p.source ∧ p 0 = (θ : AddCircle T) ∧
      ContMDiffOn 𝓘(ℝ, ℝ) I ∞ (γ ∘ p) p.source ∧
      mfderiv 𝓘(ℝ, ℝ) I (γ ∘ p) 0 (1 : ℝ) ≠ 0 := by
  let : Fact (0 < T) := ⟨hT⟩
  let a := (Homeomorph.addLeft θ).toOpenPartialHomeomorph
  let p := a.trans (AddCircle.openPartialHomeomorphCoe T (θ - T / 2))
  have hp (s : ℝ) : p s = ((θ + s : ℝ) : AddCircle T) := rfl
  have hp0 : (0 : ℝ) ∈ p.source := by
    change 0 ∈ a.source ∧ a 0 ∈ Ioo (θ - T / 2) (θ - T / 2 + T)
    refine ⟨mem_univ _, ?_⟩
    change θ + 0 ∈ Ioo _ _
    constructor <;> linarith
  have hpc : ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ ∘ p) :=
    hc.comp ((contDiff_const.add contDiff_id).contMDiff)
  refine ⟨p, hp0, by rw [hp]; simp, hpc.contMDiffOn, ?_⟩
  have ha : HasFDerivAt (fun s : ℝ => θ + s) (ContinuousLinearMap.id ℝ ℝ) 0 := by
    simpa using! (hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ)).const_add θ
  have hd := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) (I'' := I) 0
    (hc.mdifferentiable (by simp) (θ + 0))
    (mdifferentiableAt_iff_differentiableAt.mpr ha.differentiableAt)
  have he := congrArg (fun D : ℝ →L[ℝ] E => D 1) hd
  rw [mfderiv_eq_fderiv, ha.fderiv] at he
  change mfderiv 𝓘(ℝ, ℝ) I (γ ∘ p) 0 (1 : ℝ) = _ at he
  rw [he]
  change mfderiv 𝓘(ℝ, ℝ) I (fun s : ℝ => γ (s : AddCircle T)) (θ + 0) (1 : ℝ) ≠ 0
  convert! hv using 1
  simp
  congr 2
  simp

private theorem contMDiffWithinAt_of_comp_diskBoundaryChart
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M]
    {U : ℂ → M} {p : ℂ} (hp : ‖p‖ = 1) {ρ : ℝ} (hρ : 0 < ρ)
    (hU : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ (U ∘ Complex.diskBoundaryChart p hp)
      {z : ℂ | ‖z‖ ≤ ρ ∧ 0 ≤ z.im}) :
    ContMDiffWithinAt 𝓘(ℝ, ℂ) I ∞ U (Metric.closedBall (0 : ℂ) 1) p := by
  let ψ := Complex.diskBoundaryChart p hp
  have h0 : (0 : ℂ) ∈ ψ.source := by simp [ψ, Complex.diskBoundaryChart_source]
  have hψ0 : ψ 0 = p := Complex.diskBoundaryChart_zero p hp
  have hpT : p ∈ ψ.target := hψ0 ▸ ψ.toOpenPartialHomeomorph.map_source h0
  have hinv : ψ.symm p = 0 := by
    rw [← hψ0]
    exact ψ.toPartialEquiv.left_inv h0
  have hright {w : ℂ} (hw : w ∈ ψ.target) : ψ (ψ.symm w) = w :=
    ψ.toPartialEquiv.right_inv hw
  have hinorm : ‖ψ.symm p‖ < ρ := by rw [hinv, norm_zero]; exact hρ
  have hi : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ψ.symm p :=
    ψ.contMDiffOn_invFun.contMDiffAt (ψ.open_target.mem_nhds hpT)
  let A : Set ℂ := {w | w ∈ Metric.closedBall (0 : ℂ) 1 ∧ w ∈ ψ.target ∧ ‖ψ.symm w‖ < ρ}
  have hA : A ∈ 𝓝[Metric.closedBall (0 : ℂ) 1] p := by
    have hb : {w | ‖ψ.symm w‖ < ρ} ∈ 𝓝 p :=
      (hi.continuousAt.norm).preimage_mem_nhds (isOpen_Iio.mem_nhds hinorm)
    exact inter_mem self_mem_nhdsWithin (inter_mem
      (mem_nhdsWithin_of_mem_nhds (ψ.open_target.mem_nhds hpT)) (mem_nhdsWithin_of_mem_nhds hb))
  have hm : MapsTo ψ.symm A {z : ℂ | ‖z‖ ≤ ρ ∧ 0 ≤ z.im} := by
    intro w hw
    refine ⟨hw.2.2.le, ?_⟩
    apply (Complex.norm_diskBoundaryChart_le_one_iff p hp
      (ψ.toOpenPartialHomeomorph.map_target hw.2.1)).mp
    change ‖ψ (ψ.symm w)‖ ≤ 1
    rw [hright hw.2.1]
    exact mem_closedBall_zero_iff.mp hw.1
  have hreg : ContMDiffWithinAt 𝓘(ℝ, ℂ) I ∞ (U ∘ ψ) {z : ℂ | ‖z‖ ≤ ρ ∧ 0 ≤ z.im}
      (ψ.symm p) := by
    rw [hinv]
    exact hU 0 (by simp [hρ.le])
  have heq : EqOn U ((U ∘ ψ) ∘ ψ.symm) A := by
    intro w hw
    dsimp only [Function.comp_apply]
    rw [hright hw.2.1]
  have hpA : p ∈ A := ⟨by simp [Metric.mem_closedBall, hp], hpT, hinorm⟩
  exact ((hreg.comp p hi.contMDiffWithinAt hm).congr heq (heq hpA)).mono_of_mem_nhdsWithin hA

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [I.Boundaryless]

theorem contMDiffOn_closedDisk_of_embedded_loop
    (g : SmoothRiemannianMetric I M) {T : ℝ} (hT : 0 < T) {γ : AddCircle T → M}
    (hγ : Topology.IsEmbedding γ)
    (hγc : ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun s : ℝ => γ (s : AddCircle T)))
    (hγv : ∀ θ : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun s : ℝ => γ (s : AddCircle T)) θ (1 : ℝ) ≠ 0)
    {U : ℂ → M} (hU : ContinuousOn U (Metric.closedBall (0 : ℂ) 1))
    (hUi : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ U (Metric.ball (0 : ℂ) 1))
    (htrace : ∀ z : ℂ, ‖z‖ = 1 → U z ∈ range γ)
    (ho : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      g.inner (U z) (mfderiv 𝓘(ℝ, ℂ) I U z (1 : ℂ)) (mfderiv 𝓘(ℝ, ℂ) I U z Complex.I) = 0)
    (he : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      g.inner (U z) (mfderiv 𝓘(ℝ, ℂ) I U z (1 : ℂ)) (mfderiv 𝓘(ℝ, ℂ) I U z (1 : ℂ)) =
        g.inner (U z) (mfderiv 𝓘(ℝ, ℂ) I U z Complex.I) (mfderiv 𝓘(ℝ, ℂ) I U z Complex.I))
    (hH : ∀ z ∈ Metric.ball (0 : ℂ) 1, planarTension g U z = 0) :
    ContMDiffOn 𝓘(ℝ, ℂ) I ∞ U (Metric.closedBall (0 : ℂ) 1) := by
  intro p hp
  have hpn : ‖p‖ ≤ 1 := mem_closedBall_zero_iff.mp hp
  rcases lt_or_eq_of_le hpn with hpi | hpb
  · exact (hUi.contMDiffAt (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hpi))).contMDiffWithinAt
  let ψ := Complex.diskBoundaryChart p hpb
  let V := U ∘ ψ
  let K : Set ℂ := {z | ‖z‖ ≤ 1 ∧ 0 ≤ z.im}
  let S : Set ℂ := {z | ‖z‖ < 1 ∧ 0 < z.im}
  have hKsrc : K ⊆ ψ.source := by
    intro z hz
    change z ≠ -Complex.I
    intro hzi
    have hi := hz.2
    rw [hzi] at hi
    norm_num at hi
  have hSK : S ⊆ K := fun z hz => ⟨hz.1.le, hz.2.le⟩
  have hmap : MapsTo ψ K (Metric.closedBall (0 : ℂ) 1) := fun z hz =>
    mem_closedBall_zero_iff.mpr ((Complex.norm_diskBoundaryChart_le_one_iff p hpb (hKsrc hz)).mpr hz.2)
  have hmapi : MapsTo ψ S (Metric.ball (0 : ℂ) 1) := fun z hz =>
    mem_ball_zero_iff.mpr ((Complex.norm_diskBoundaryChart_lt_one_iff p hpb (hKsrc (hSK hz))).mpr hz.2)
  have hV : ContinuousOn V K := hU.comp (ψ.contMDiffOn_toFun.continuousOn.mono hKsrc) hmap
  have hVi : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ V S :=
    hUi.comp (ψ.contMDiffOn_toFun.mono (hSK.trans hKsrc)) hmapi
  have hψanalytic (z : ℂ) (hz : z ∈ ψ.source) : AnalyticAt ℂ ψ z := by
    have hd : DifferentiableOn ℂ ψ ψ.source := fun w hw =>
      (Complex.hasDerivAt_diskBoundaryChart p hpb hw).differentiableAt.differentiableWithinAt
    exact hd.analyticAt (ψ.open_source.mem_nhds hz)
  have hU2 (z : ℂ) (hz : z ∈ S) : ContMDiffAt 𝓘(ℝ, ℂ) I 2 U (ψ z) :=
    (hUi.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).contMDiffAt
      (Metric.isOpen_ball.mem_nhds (hmapi hz))
  have hconf (z : ℂ) (hz : z ∈ S) := conformal_mfderiv_comp_complex g
    ((hU2 z hz).mdifferentiableAt (by norm_num)) (hψanalytic z (hKsrc (hSK hz))).differentiableAt
    (ho _ (hmapi hz)) (he _ (hmapi hz))
  have hVH (z : ℂ) (hz : z ∈ S) : planarTension g V z = 0 := by
    rw [planarTension_comp_holomorphic g (hU2 z hz) (hψanalytic z (hKsrc (hSK hz))), hH _ (hmapi hz), smul_zero]
  obtain ⟨c, hc⟩ := htrace p hpb
  obtain ⟨θ, hθ⟩ := QuotientAddGroup.mk_surjective c
  obtain ⟨q, hq0, hqθ, hqc, hqv⟩ := exists_regular_addCircle_parametrization hT θ hγc (hγv θ)
  have hV0 : V 0 = γ (q 0) := by
    change U (Complex.diskBoundaryChart p hpb 0) = _
    rw [Complex.diskBoundaryChart_zero, hqθ, hθ, hc]
  have hVtrace (x : ℝ) (hx : |x| ≤ 1) : V x ∈ range γ := by
    have hxK : (x : ℂ) ∈ K := by simpa [K] using hx
    apply htrace
    exact (Complex.norm_diskBoundaryChart_eq_one_iff p hpb (hKsrc hxK)).mpr (by simp)
  obtain ⟨ρ, hρ, _, hreg⟩ := exists_contMDiffOn_halfDisk_of_embedded_curve g hγ q hq0 hqc hqv
    (by norm_num : (0 : ℝ) < 1) hV0 hV hVi hVtrace
    (fun z hz => (hconf z hz).1) (fun z hz => (hconf z hz).2) hVH
  exact contMDiffWithinAt_of_comp_diskBoundaryChart hpb hρ hreg

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/HarmonicMap/DiskBoundaryRegularity.lean ======
