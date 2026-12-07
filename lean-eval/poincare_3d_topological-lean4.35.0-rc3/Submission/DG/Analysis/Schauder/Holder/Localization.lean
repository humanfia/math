-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Schauder/Holder/Scaling.lean, DifferentialGeometry/Analysis/Schauder/Holder/Localization.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Submission.DG.Analysis.Schauder.Holder.Basic
import Mathlib.Analysis.Calculus.MeanValue

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Schauder/Holder/Scaling.lean ======
section


noncomputable section

open Set
open scoped NNReal

namespace DifferentialGeometry.Analysis.Schauder

def parabolicDilation {V : Type*} [SMul Real V]
    (r : NNReal) (p : ParabolicPoint V) : ParabolicPoint V :=
  parabolicPoint ((r : Real) ^ 2 * p.time) ((r : Real) • p.space)

def parabolicTranslation {V : Type*} [Add V]
    (p0 p : ParabolicPoint V) : ParabolicPoint V :=
  parabolicPoint (p0.time + p.time) (p0.space + p.space)

def parabolicDilationAt {V : Type*} [Add V] [SMul Real V]
    (r : NNReal) (p0 p : ParabolicPoint V) : ParabolicPoint V :=
  parabolicTranslation p0 (parabolicDilation r p)

def parabolicTimeCenteredDilationAt {V : Type*} [Add V] [SMul Real V]
    (tau : Real) (r : NNReal) (p0 p : ParabolicPoint V) :
    ParabolicPoint V :=
  parabolicDilationAt r p0 (parabolicPoint (p.time - tau) p.space)

def parabolicInverseDilationAt {V : Type*} [AddGroup V] [SMul Real V]
    (r : NNReal) (p0 p : ParabolicPoint V) : ParabolicPoint V :=
  parabolicPoint ((p.time - p0.time) / (r : Real) ^ 2)
    ((r : Real)⁻¹ • (p.space - p0.space))

@[simp]
theorem parabolicDilation_time {V : Type*} [SMul Real V]
    (r : NNReal) (p : ParabolicPoint V) :
    (parabolicDilation r p).time = (r : Real) ^ 2 * p.time := rfl

@[simp]
theorem parabolicDilation_space {V : Type*} [SMul Real V]
    (r : NNReal) (p : ParabolicPoint V) :
    (parabolicDilation r p).space = (r : Real) • p.space := rfl

@[simp]
theorem parabolicTranslation_time {V : Type*} [Add V]
    (p0 p : ParabolicPoint V) :
    (parabolicTranslation p0 p).time = p0.time + p.time := rfl

@[simp]
theorem parabolicTranslation_space {V : Type*} [Add V]
    (p0 p : ParabolicPoint V) :
    (parabolicTranslation p0 p).space = p0.space + p.space := rfl

@[simp]
theorem parabolicDilationAt_time {V : Type*} [Add V] [SMul Real V]
    (r : NNReal) (p0 p : ParabolicPoint V) :
    (parabolicDilationAt r p0 p).time =
      p0.time + (r : Real) ^ 2 * p.time := rfl

@[simp]
theorem parabolicDilationAt_space {V : Type*} [Add V] [SMul Real V]
    (r : NNReal) (p0 p : ParabolicPoint V) :
    (parabolicDilationAt r p0 p).space =
      p0.space + (r : Real) • p.space := rfl

@[simp]
theorem parabolicTimeCenteredDilationAt_time
    {V : Type*} [Add V] [SMul Real V]
    (tau : Real) (r : NNReal) (p0 p : ParabolicPoint V) :
    (parabolicTimeCenteredDilationAt tau r p0 p).time =
      p0.time + (r : Real) ^ 2 * (p.time - tau) :=
  rfl

@[simp]
theorem parabolicTimeCenteredDilationAt_space
    {V : Type*} [Add V] [SMul Real V]
    (tau : Real) (r : NNReal) (p0 p : ParabolicPoint V) :
    (parabolicTimeCenteredDilationAt tau r p0 p).space =
      p0.space + (r : Real) • p.space :=
  rfl

theorem parabolicTimeCenteredDilationAt_eq_dilationAt
    {V : Type*} [NormedAddCommGroup V] [NormedSpace Real V]
    (tau : Real) (r : NNReal) (p0 p : ParabolicPoint V) :
    parabolicTimeCenteredDilationAt tau r p0 p =
      parabolicDilationAt r
        (parabolicPoint (p0.time - (r : Real) ^ 2 * tau) p0.space) p := by
  apply Prod.ext
  · apply Metric.Snowflaking.ext
    change p0.time + (r : Real) ^ 2 * (p.time - tau) =
      p0.time - (r : Real) ^ 2 * tau + (r : Real) ^ 2 * p.time
    ring
  · rfl

@[simp]
theorem parabolicTimeCenteredDilationAt_center
    {V : Type*} [NormedAddCommGroup V] [NormedSpace Real V]
    (tau : Real) (r : NNReal) (p0 : ParabolicPoint V) :
    parabolicTimeCenteredDilationAt tau r p0
        (parabolicPoint tau 0) = p0 := by
  rw [← parabolicPoint_time_space p0]
  apply Prod.ext
  · apply Metric.Snowflaking.ext
    change p0.time + (r : Real) ^ 2 * (tau - tau) = p0.time
    ring
  · change p0.space + (r : Real) • (0 : V) = p0.space
    simp

@[simp]
theorem parabolicInverseDilationAt_time
    {V : Type*} [AddGroup V] [SMul Real V]
    (r : NNReal) (p0 p : ParabolicPoint V) :
    (parabolicInverseDilationAt r p0 p).time =
      (p.time - p0.time) / (r : Real) ^ 2 := rfl

@[simp]
theorem parabolicInverseDilationAt_space
    {V : Type*} [AddGroup V] [SMul Real V]
    (r : NNReal) (p0 p : ParabolicPoint V) :
    (parabolicInverseDilationAt r p0 p).space =
      (r : Real)⁻¹ • (p.space - p0.space) := rfl

@[simp]
theorem parabolicDilation_zero {V : Type*} [NormedAddCommGroup V]
    [NormedSpace Real V] (p : ParabolicPoint V) :
    parabolicDilation 0 p = parabolicPoint 0 0 := by
  rcases p with ⟨⟨t⟩, x⟩
  apply Prod.ext
  · apply Metric.Snowflaking.ext
    change (0 : Real) ^ 2 * t = 0
    norm_num
  · change (0 : Real) • x = 0
    simp

@[simp]
theorem parabolicDilation_one {V : Type*} [NormedAddCommGroup V]
    [NormedSpace Real V] (p : ParabolicPoint V) :
    parabolicDilation 1 p = p := by
  rcases p with ⟨⟨t⟩, x⟩
  apply Prod.ext
  · apply Metric.Snowflaking.ext
    change (1 : Real) ^ 2 * t = t
    ring
  · change (1 : Real) • x = x
    simp

theorem dist_parabolicDilation {V : Type*} [NormedAddCommGroup V]
    [NormedSpace Real V] (r : NNReal) (p q : ParabolicPoint V) :
    dist (parabolicDilation r p) (parabolicDilation r q) =
      (r : Real) * dist p q := by
  rcases p with ⟨⟨t⟩, x⟩
  rcases q with ⟨⟨s⟩, y⟩
  change dist (parabolicPoint ((r : Real) ^ 2 * t) ((r : Real) • x))
      (parabolicPoint ((r : Real) ^ 2 * s) ((r : Real) • y)) =
    (r : Real) * dist (parabolicPoint t x) (parabolicPoint s y)
  rw [dist_parabolicPoint, dist_parabolicPoint, dist_smul₀]
  have htime : |(r : Real) ^ 2 * t - (r : Real) ^ 2 * s| ^ (1 / 2 : Real) =
      (r : Real) * |t - s| ^ (1 / 2 : Real) := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg (r : Real)),
      ← Real.sqrt_eq_rpow, Real.sqrt_mul (sq_nonneg (r : Real)),
      Real.sqrt_sq_eq_abs, abs_of_nonneg r.coe_nonneg, Real.sqrt_eq_rpow]
  rw [htime, Real.norm_eq_abs, abs_of_nonneg r.coe_nonneg,
    ← mul_max_of_nonneg _ _ r.coe_nonneg]

theorem dist_parabolicTranslation {V : Type*} [NormedAddCommGroup V]
    (p0 p q : ParabolicPoint V) :
    dist (parabolicTranslation p0 p) (parabolicTranslation p0 q) =
      dist p q := by
  rcases p0 with ⟨⟨t0⟩, x0⟩
  rcases p with ⟨⟨t⟩, x⟩
  rcases q with ⟨⟨s⟩, y⟩
  simp only [parabolicTranslation, dist_parabolicPoint]
  rw [add_sub_add_left_eq_sub, dist_add_left]
  rfl

theorem dist_parabolicDilationAt {V : Type*} [NormedAddCommGroup V]
    [NormedSpace Real V] (r : NNReal) (p0 p q : ParabolicPoint V) :
    dist (parabolicDilationAt r p0 p) (parabolicDilationAt r p0 q) =
      (r : Real) * dist p q := by
  change dist (parabolicTranslation p0 (parabolicDilation r p))
    (parabolicTranslation p0 (parabolicDilation r q)) = _
  rw [dist_parabolicTranslation,
    dist_parabolicDilation]

theorem dist_parabolicTimeCenteredDilationAt
    {V : Type*} [NormedAddCommGroup V] [NormedSpace Real V]
    (tau : Real) (r : NNReal) (p0 p q : ParabolicPoint V) :
    dist (parabolicTimeCenteredDilationAt tau r p0 p)
        (parabolicTimeCenteredDilationAt tau r p0 q) =
      (r : Real) * dist p q := by
  rcases p with ⟨⟨t⟩, x⟩
  rcases q with ⟨⟨s⟩, y⟩
  rw [parabolicTimeCenteredDilationAt, parabolicTimeCenteredDilationAt,
    dist_parabolicDilationAt]
  change (r : Real) *
      max (|(t - tau) - (s - tau)| ^ (1 / 2 : Real)) (dist x y) =
    (r : Real) * max (|t - s| ^ (1 / 2 : Real)) (dist x y)
  congr 1
  ring_nf

theorem lipschitzWith_parabolicTimeCenteredDilationAt
    {V : Type*} [NormedAddCommGroup V] [NormedSpace Real V]
    (tau : Real) (r : NNReal) (p0 : ParabolicPoint V) :
    LipschitzWith r (parabolicTimeCenteredDilationAt tau r p0) := by
  apply LipschitzWith.of_dist_le_mul
  intro p q
  exact (dist_parabolicTimeCenteredDilationAt tau r p0 p q).le

@[simp]
theorem parabolicDilationAt_origin {V : Type*} [NormedAddCommGroup V]
    [NormedSpace Real V] (r : NNReal) (p0 : ParabolicPoint V) :
    parabolicDilationAt r p0 (parabolicPoint 0 0) = p0 := by
  rw [← parabolicPoint_time_space p0]
  simp [parabolicDilationAt, parabolicTranslation, parabolicDilation]

@[simp]
theorem parabolicDilationAt_inverseDilationAt
    {V : Type*} [NormedAddCommGroup V] [NormedSpace Real V]
    (r : NNReal) (hr : 0 < r) (p0 p : ParabolicPoint V) :
    parabolicDilationAt r p0 (parabolicInverseDilationAt r p0 p) = p := by
  rcases p0 with ⟨⟨t0⟩, x0⟩
  rcases p with ⟨⟨t⟩, x⟩
  apply Prod.ext
  · apply Metric.Snowflaking.ext
    change t0 + (r : Real) ^ 2 * ((t - t0) / (r : Real) ^ 2) = t
    field_simp
    ring
  · change x0 + (r : Real) • ((r : Real)⁻¹ • (x - x0)) = x
    rw [smul_smul]
    simp [hr.ne']

@[simp]
theorem parabolicInverseDilationAt_dilationAt
    {V : Type*} [NormedAddCommGroup V] [NormedSpace Real V]
    (r : NNReal) (hr : 0 < r) (p0 p : ParabolicPoint V) :
    parabolicInverseDilationAt r p0 (parabolicDilationAt r p0 p) = p := by
  rcases p0 with ⟨⟨t0⟩, x0⟩
  rcases p with ⟨⟨t⟩, x⟩
  apply Prod.ext
  · apply Metric.Snowflaking.ext
    change (t0 + (r : Real) ^ 2 * t - t0) / (r : Real) ^ 2 = t
    field_simp
    ring
  · change (r : Real)⁻¹ • (x0 + (r : Real) • x - x0) = x
    simp [hr.ne']

theorem dist_parabolicInverseDilationAt
    {V : Type*} [NormedAddCommGroup V] [NormedSpace Real V]
    (r : NNReal) (hr : 0 < r) (p0 p q : ParabolicPoint V) :
    dist (parabolicInverseDilationAt r p0 p)
        (parabolicInverseDilationAt r p0 q) =
      (r : Real)⁻¹ * dist p q := by
  have h := dist_parabolicDilationAt r p0
    (parabolicInverseDilationAt r p0 p)
    (parabolicInverseDilationAt r p0 q)
  simp only [parabolicDilationAt_inverseDilationAt r hr p0] at h
  calc
    dist (parabolicInverseDilationAt r p0 p)
        (parabolicInverseDilationAt r p0 q) =
        (r : Real)⁻¹ * ((r : Real) *
          dist (parabolicInverseDilationAt r p0 p)
            (parabolicInverseDilationAt r p0 q)) := by
          field_simp
    _ = (r : Real)⁻¹ * dist p q := by rw [h]

@[simp]
theorem parabolicInverseDilationAt_center
    {V : Type*} [NormedAddCommGroup V] [NormedSpace Real V]
    (r : NNReal) (p0 : ParabolicPoint V) :
    parabolicInverseDilationAt r p0 p0 = parabolicPoint 0 0 := by
  rcases p0 with ⟨⟨t0⟩, x0⟩
  apply Prod.ext
  · apply Metric.Snowflaking.ext
    change (t0 - t0) / (r : Real) ^ 2 = 0
    simp
  · change (r : Real)⁻¹ • (x0 - x0) = 0
    simp

theorem parabolicDilationAt_inverse_eq_inverseDilationAt
    {V : Type*} [NormedAddCommGroup V] [NormedSpace Real V]
    (r : NNReal) (hr : 0 < r) (p0 p : ParabolicPoint V) :
    parabolicDilationAt r⁻¹
        (parabolicInverseDilationAt r p0 (parabolicPoint 0 0)) p =
      parabolicInverseDilationAt r p0 p := by
  rcases p0 with ⟨⟨t0⟩, x0⟩
  rcases p with ⟨⟨t⟩, x⟩
  apply Prod.ext
  · apply Metric.Snowflaking.ext
    change (0 - t0) / (r : Real) ^ 2 +
      ((r⁻¹ : NNReal) : Real) ^ 2 * t =
        (t - t0) / (r : Real) ^ 2
    simp only [NNReal.coe_inv]
    field_simp
    ring
  · change (r : Real)⁻¹ • (0 - x0) +
      ((r⁻¹ : NNReal) : Real) • x =
        (r : Real)⁻¹ • (x - x0)
    simp only [NNReal.coe_inv, zero_sub, smul_neg, smul_sub]
    abel

def parabolicPreimage {V : Type*} [SMul Real V]
    (r : NNReal) (Q : Set (ParabolicPoint V)) : Set (ParabolicPoint V) :=
  parabolicDilation r ⁻¹' Q

def parabolicPreimageAt {V : Type*} [Add V] [SMul Real V]
    (r : NNReal) (p0 : ParabolicPoint V)
    (Q : Set (ParabolicPoint V)) : Set (ParabolicPoint V) :=
  parabolicDilationAt r p0 ⁻¹' Q

def parabolicRescaleTimeInterval {V : Type*}
    (r : NNReal) (p0 : ParabolicPoint V) (R : Real) : Set Real :=
  Set.Icc (p0.time - (r : Real) ^ 2 * R)
    (p0.time + (r : Real) ^ 2 * R)

theorem parabolicPreimageAt_inverse_preimageAt
    {V : Type*} [NormedAddCommGroup V] [NormedSpace Real V]
    (r : NNReal) (hr : 0 < r) (p0 : ParabolicPoint V)
    (Q : Set (ParabolicPoint V)) :
    parabolicPreimageAt r⁻¹
        (parabolicInverseDilationAt r p0 (parabolicPoint 0 0))
        (parabolicPreimageAt r p0 Q) = Q := by
  ext p
  change parabolicDilationAt r p0
      (parabolicDilationAt r⁻¹
        (parabolicInverseDilationAt r p0 (parabolicPoint 0 0)) p) ∈ Q ↔ p ∈ Q
  rw [parabolicDilationAt_inverse_eq_inverseDilationAt r hr,
    parabolicDilationAt_inverseDilationAt r hr]

theorem parabolicPreimageAt_one_time_parabolicCylinder_Ioo
    {V : Type*} [NormedAddCommGroup V] [NormedSpace Real V]
    (tau a b : Real) (Omega : Set V) :
    parabolicPreimageAt 1 (parabolicPoint tau 0)
        (parabolicCylinder (Set.Ioo (a + tau) (b + tau)) Omega) =
      parabolicCylinder (Set.Ioo a b) Omega := by
  ext p
  change ((a + tau < tau + 1 ^ 2 * p.time ∧
      tau + 1 ^ 2 * p.time < b + tau) ∧
      0 + (1 : Real) • p.space ∈ Omega) ↔
    (a < p.time ∧ p.time < b) ∧ p.space ∈ Omega
  simp only [one_pow, one_mul, one_smul, zero_add]
  constructor <;> rintro ⟨htime, hspace⟩
  · exact ⟨⟨by linarith, by linarith⟩, hspace⟩
  · exact ⟨⟨by linarith, by linarith⟩, hspace⟩

theorem parabolicPreimageAt_inverse_ball
    {V : Type*} [NormedAddCommGroup V] [NormedSpace Real V]
    (r : NNReal) (hr : 0 < r) (p0 : ParabolicPoint V) (R : Real) :
    parabolicPreimageAt r⁻¹
        (parabolicInverseDilationAt r p0 (parabolicPoint 0 0))
        (Metric.ball (parabolicPoint 0 0) R) =
      Metric.ball p0 ((r : Real) * R) := by
  ext p
  change dist (parabolicDilationAt r⁻¹
      (parabolicInverseDilationAt r p0 (parabolicPoint 0 0)) p)
      (parabolicPoint 0 0) < R ↔ dist p p0 < (r : Real) * R
  rw [parabolicDilationAt_inverse_eq_inverseDilationAt r hr p0 p,
    ← parabolicInverseDilationAt_center r p0,
    dist_parabolicInverseDilationAt r hr p0]
  rw [inv_mul_lt_iff₀ (NNReal.coe_pos.mpr hr)]

theorem parabolicPreimageAt_inverse_unitBall
    {V : Type*} [NormedAddCommGroup V] [NormedSpace Real V]
    (r : NNReal) (hr : 0 < r) (p0 : ParabolicPoint V) :
    parabolicPreimageAt r⁻¹
        (parabolicInverseDilationAt r p0 (parabolicPoint 0 0))
        (Metric.ball (parabolicPoint 0 0) 1) =
      Metric.ball p0 r := by
  simpa using! parabolicPreimageAt_inverse_ball r hr p0 1

def parabolicRescale {V F : Type*} [SMul Real V]
    (r : NNReal) (u : Real → V → F) : Real → V → F :=
  fun t x ↦ u ((r : Real) ^ 2 * t) ((r : Real) • x)

def parabolicRescaleAt {V F : Type*} [Add V] [SMul Real V]
    (r : NNReal) (p0 : ParabolicPoint V) (u : Real → V → F) :
    Real → V → F :=
  fun t x ↦ u (p0.time + (r : Real) ^ 2 * t)
    (p0.space + (r : Real) • x)

private def boundedContinuousFunctionCompContinuousCLM
    {X Y F : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [NormedAddCommGroup F] [NormedSpace Real F]
    (g : C(Y, X)) :
    BoundedContinuousFunction X F →L[Real]
      BoundedContinuousFunction Y F :=
  LinearMap.mkContinuous
    { toFun := fun f : BoundedContinuousFunction X F ↦
        BoundedContinuousFunction.compContinuous f g
      map_add' := by
        intro f h
        apply BoundedContinuousFunction.ext
        intro y
        rfl
      map_smul' := by
        intro c f
        apply BoundedContinuousFunction.ext
        intro y
        rfl }
    1
    (fun f ↦ by
      rw [one_mul]
      exact (BoundedContinuousFunction.norm_le (norm_nonneg f)).2
        (fun y ↦ f.norm_coe_le_norm (g y)))

private def parabolicSpatialAffineContinuousMap
    {V : Type*} [NormedAddCommGroup V] [NormedSpace Real V]
    (r : NNReal) (p0 : ParabolicPoint V) : C(V, V) :=
  ⟨fun x ↦ p0.space + (r : Real) • x,
    continuous_const.add (continuous_id.const_smul (r : Real))⟩

private def boundedContinuousFunctionConstSMul
    {X F : Type*} [TopologicalSpace X]
    [NormedAddCommGroup F] [NormedSpace Real F]
    (c : Real) (f : BoundedContinuousFunction X F) :
    BoundedContinuousFunction X F :=
  f.comp (fun y ↦ c • y)
    ((c • ContinuousLinearMap.id Real F).lipschitzWith)

@[simp]
private theorem boundedContinuousFunctionConstSMul_apply
    {X F : Type*} [TopologicalSpace X]
    [NormedAddCommGroup F] [NormedSpace Real F]
    (c : Real) (f : BoundedContinuousFunction X F) (x : X) :
    boundedContinuousFunctionConstSMul c f x = c • f x :=
  rfl

namespace BoundedContinuousFunction

def parabolicRescaleAt
    {V F : Type*} [NormedAddCommGroup V] [NormedSpace Real V]
    [NormedAddCommGroup F]
    (r : NNReal) (p0 : ParabolicPoint V)
    (u : Real → BoundedContinuousFunction V F) :
    Real → BoundedContinuousFunction V F :=
  fun t ↦ (u (p0.time + (r : Real) ^ 2 * t)).compContinuous
    (parabolicSpatialAffineContinuousMap r p0)

def parabolicTimeDerivativeRescaleAt
    {V F : Type*} [NormedAddCommGroup V] [NormedSpace Real V]
    [NormedAddCommGroup F] [NormedSpace Real F]
    (r : NNReal) (p0 : ParabolicPoint V)
    (dtimeU : Real → BoundedContinuousFunction V F) :
    Real → BoundedContinuousFunction V F :=
  fun t ↦ boundedContinuousFunctionConstSMul ((r : Real) ^ 2)
    (parabolicRescaleAt r p0 dtimeU t)

def parabolicSpatialDerivativeRescaleAt
    {V F : Type*} [NormedAddCommGroup V] [NormedSpace Real V]
    [NormedAddCommGroup F] [NormedSpace Real F]
    (r : NNReal) (p0 : ParabolicPoint V)
    (du : Real → BoundedContinuousFunction V (V →L[Real] F)) :
    Real → BoundedContinuousFunction V (V →L[Real] F) :=
  fun t ↦ boundedContinuousFunctionConstSMul (r : Real)
    (parabolicRescaleAt r p0 du t)

def parabolicSpatialSecondDerivativeRescaleAt
    {V F : Type*} [NormedAddCommGroup V] [NormedSpace Real V]
    [NormedAddCommGroup F] [NormedSpace Real F]
    (r : NNReal) (p0 : ParabolicPoint V)
    (d2u : Real → BoundedContinuousFunction V
      (V →L[Real] V →L[Real] F)) :
    Real → BoundedContinuousFunction V (V →L[Real] V →L[Real] F) :=
  fun t ↦ boundedContinuousFunctionConstSMul ((r : Real) ^ 2)
    (parabolicRescaleAt (V := V) (F := V →L[Real] V →L[Real] F)
      r p0 d2u t)

def parabolicTimeCenteredRescaleAt
    {V F : Type*} [NormedAddCommGroup V] [NormedSpace Real V]
    [NormedAddCommGroup F]
    (tau : Real) (r : NNReal) (p0 : ParabolicPoint V)
    (u : Real → BoundedContinuousFunction V F) :
    Real → BoundedContinuousFunction V F :=
  fun t ↦ parabolicRescaleAt r p0 u (t - tau)

def parabolicTimeCenteredTimeDerivativeRescaleAt
    {V F : Type*} [NormedAddCommGroup V] [NormedSpace Real V]
    [NormedAddCommGroup F] [NormedSpace Real F]
    (tau : Real) (r : NNReal) (p0 : ParabolicPoint V)
    (dtimeU : Real → BoundedContinuousFunction V F) :
    Real → BoundedContinuousFunction V F :=
  fun t ↦ parabolicTimeDerivativeRescaleAt r p0 dtimeU (t - tau)

def parabolicTimeCenteredSpatialDerivativeRescaleAt
    {V F : Type*} [NormedAddCommGroup V] [NormedSpace Real V]
    [NormedAddCommGroup F] [NormedSpace Real F]
    (tau : Real) (r : NNReal) (p0 : ParabolicPoint V)
    (du : Real → BoundedContinuousFunction V (V →L[Real] F)) :
    Real → BoundedContinuousFunction V (V →L[Real] F) :=
  fun t ↦ parabolicSpatialDerivativeRescaleAt r p0 du (t - tau)

def parabolicTimeCenteredSpatialSecondDerivativeRescaleAt
    {V F : Type*} [NormedAddCommGroup V] [NormedSpace Real V]
    [NormedAddCommGroup F] [NormedSpace Real F]
    (tau : Real) (r : NNReal) (p0 : ParabolicPoint V)
    (d2u : Real → BoundedContinuousFunction V
      (V →L[Real] V →L[Real] F)) :
    Real → BoundedContinuousFunction V (V →L[Real] V →L[Real] F) :=
  fun t ↦ parabolicSpatialSecondDerivativeRescaleAt r p0 d2u (t - tau)

@[simp]
theorem parabolicRescaleAt_apply
    {V F : Type*} [NormedAddCommGroup V] [NormedSpace Real V]
    [NormedAddCommGroup F]
    (r : NNReal) (p0 : ParabolicPoint V)
    (u : Real → BoundedContinuousFunction V F) (t : Real) (x : V) :
    parabolicRescaleAt r p0 u t x =
      u (p0.time + (r : Real) ^ 2 * t)
        (p0.space + (r : Real) • x) :=
  rfl

theorem coe_parabolicRescaleAt
    {V F : Type*} [NormedAddCommGroup V] [NormedSpace Real V]
    [NormedAddCommGroup F]
    (r : NNReal) (p0 : ParabolicPoint V)
    (u : Real → BoundedContinuousFunction V F) :
    (fun t x ↦ parabolicRescaleAt r p0 u t x) =
      DifferentialGeometry.Analysis.Schauder.parabolicRescaleAt
        r p0 (fun t x ↦ u t x) :=
  rfl

theorem coe_parabolicTimeCenteredRescaleAt
    {V F : Type*} [NormedAddCommGroup V] [NormedSpace Real V]
    [NormedAddCommGroup F]
    (tau : Real) (r : NNReal) (p0 : ParabolicPoint V)
    (u : Real → BoundedContinuousFunction V F) :
    (fun t x ↦ parabolicTimeCenteredRescaleAt tau r p0 u t x) =
      DifferentialGeometry.Analysis.Schauder.parabolicRescaleAt r
        (parabolicPoint (p0.time - (r : Real) ^ 2 * tau) p0.space)
        (fun t x ↦ u t x) := by
  funext t x
  change u (p0.time + (r : Real) ^ 2 * (t - tau))
      (p0.space + (r : Real) • x) =
    u (p0.time - (r : Real) ^ 2 * tau + (r : Real) ^ 2 * t)
      (p0.space + (r : Real) • x)
  congr 1
  ring_nf

@[simp]
theorem parabolicTimeDerivativeRescaleAt_apply
    {V F : Type*} [NormedAddCommGroup V] [NormedSpace Real V]
    [NormedAddCommGroup F] [NormedSpace Real F]
    (r : NNReal) (p0 : ParabolicPoint V)
    (dtimeU : Real → BoundedContinuousFunction V F) (t : Real) (x : V) :
    parabolicTimeDerivativeRescaleAt r p0 dtimeU t x =
      (r : Real) ^ 2 • dtimeU
        (p0.time + (r : Real) ^ 2 * t)
        (p0.space + (r : Real) • x) :=
  rfl

@[simp]
theorem parabolicSpatialDerivativeRescaleAt_apply
    {V F : Type*} [NormedAddCommGroup V] [NormedSpace Real V]
    [NormedAddCommGroup F] [NormedSpace Real F]
    (r : NNReal) (p0 : ParabolicPoint V)
    (du : Real → BoundedContinuousFunction V (V →L[Real] F))
    (t : Real) (x : V) :
    parabolicSpatialDerivativeRescaleAt r p0 du t x =
      (r : Real) • du (p0.time + (r : Real) ^ 2 * t)
        (p0.space + (r : Real) • x) :=
  rfl

@[simp]
theorem parabolicSpatialSecondDerivativeRescaleAt_apply
    {V F : Type*} [NormedAddCommGroup V] [NormedSpace Real V]
    [NormedAddCommGroup F] [NormedSpace Real F]
    (r : NNReal) (p0 : ParabolicPoint V)
    (d2u : Real → BoundedContinuousFunction V
      (V →L[Real] V →L[Real] F)) (t : Real) (x : V) :
    parabolicSpatialSecondDerivativeRescaleAt r p0 d2u t x =
      (r : Real) ^ 2 • d2u (p0.time + (r : Real) ^ 2 * t)
        (p0.space + (r : Real) • x) :=
  rfl

@[simp]
theorem parabolicTimeCenteredRescaleAt_apply
    {V F : Type*} [NormedAddCommGroup V] [NormedSpace Real V]
    [NormedAddCommGroup F]
    (tau : Real) (r : NNReal) (p0 : ParabolicPoint V)
    (u : Real → BoundedContinuousFunction V F) (t : Real) (x : V) :
    parabolicTimeCenteredRescaleAt tau r p0 u t x =
      u (p0.time + (r : Real) ^ 2 * (t - tau))
        (p0.space + (r : Real) • x) :=
  rfl

@[simp]
theorem parabolicTimeCenteredTimeDerivativeRescaleAt_apply
    {V F : Type*} [NormedAddCommGroup V] [NormedSpace Real V]
    [NormedAddCommGroup F] [NormedSpace Real F]
    (tau : Real) (r : NNReal) (p0 : ParabolicPoint V)
    (dtimeU : Real → BoundedContinuousFunction V F)
    (t : Real) (x : V) :
    parabolicTimeCenteredTimeDerivativeRescaleAt
        tau r p0 dtimeU t x =
      (r : Real) ^ 2 •
        dtimeU (p0.time + (r : Real) ^ 2 * (t - tau))
          (p0.space + (r : Real) • x) :=
  rfl

@[simp]
theorem parabolicTimeCenteredSpatialDerivativeRescaleAt_apply
    {V F : Type*} [NormedAddCommGroup V] [NormedSpace Real V]
    [NormedAddCommGroup F] [NormedSpace Real F]
    (tau : Real) (r : NNReal) (p0 : ParabolicPoint V)
    (du : Real → BoundedContinuousFunction V (V →L[Real] F))
    (t : Real) (x : V) :
    parabolicTimeCenteredSpatialDerivativeRescaleAt tau r p0 du t x =
      (r : Real) •
        du (p0.time + (r : Real) ^ 2 * (t - tau))
          (p0.space + (r : Real) • x) :=
  rfl

@[simp]
theorem parabolicTimeCenteredSpatialSecondDerivativeRescaleAt_apply
    {V F : Type*} [NormedAddCommGroup V] [NormedSpace Real V]
    [NormedAddCommGroup F] [NormedSpace Real F]
    (tau : Real) (r : NNReal) (p0 : ParabolicPoint V)
    (d2u : Real → BoundedContinuousFunction V
      (V →L[Real] V →L[Real] F))
    (t : Real) (x : V) :
    parabolicTimeCenteredSpatialSecondDerivativeRescaleAt
        tau r p0 d2u t x =
      (r : Real) ^ 2 •
        d2u (p0.time + (r : Real) ^ 2 * (t - tau))
          (p0.space + (r : Real) • x) :=
  rfl

theorem hasDerivAt_parabolicRescaleAt
    {V F : Type*} [NormedAddCommGroup V] [NormedSpace Real V]
    [NormedAddCommGroup F] [NormedSpace Real F]
    (r : NNReal) (p0 : ParabolicPoint V)
    (u dtimeU : Real → BoundedContinuousFunction V F) (t : Real)
    (hu : HasDerivAt u
      (dtimeU (p0.time + (r : Real) ^ 2 * t))
      (p0.time + (r : Real) ^ 2 * t)) :
    HasDerivAt (parabolicRescaleAt r p0 u)
      (parabolicTimeDerivativeRescaleAt r p0 dtimeU t) t := by
  have htime : HasDerivAt
      (fun s : Real ↦ p0.time + (r : Real) ^ 2 * s)
      ((r : Real) ^ 2) t := by
    have h :=
      (hasDerivAt_const_mul (x := t) ((r : Real) ^ 2)).add_const p0.time
    apply h.congr_of_eventuallyEq
    filter_upwards with s
    ring_nf
  have hcomp : HasDerivAt
      (fun s : Real ↦ u (p0.time + (r : Real) ^ 2 * s))
      ((r : Real) ^ 2 • dtimeU
        (p0.time + (r : Real) ^ 2 * t)) t := by
    simpa only [Function.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, one_smul] using!
      (hu.hasFDerivAt.comp t htime.hasFDerivAt).hasDerivAt
  let L : BoundedContinuousFunction V F →L[Real]
      BoundedContinuousFunction V F :=
    boundedContinuousFunctionCompContinuousCLM
      (parabolicSpatialAffineContinuousMap r p0)
  have hresult := L.hasFDerivAt.comp_hasDerivAt t hcomp
  change HasDerivAt
    (fun s : Real ↦ L (u (p0.time + (r : Real) ^ 2 * s)))
    (boundedContinuousFunctionConstSMul ((r : Real) ^ 2)
      (L (dtimeU (p0.time + (r : Real) ^ 2 * t)))) t
  exact hresult

theorem continuous_parabolicRescaleAt
    {V F : Type*} [NormedAddCommGroup V] [NormedSpace Real V]
    [NormedAddCommGroup F] [NormedSpace Real F]
    (r : NNReal) (p0 : ParabolicPoint V)
    (u : Real → BoundedContinuousFunction V F) (hu : Continuous u) :
    Continuous (parabolicRescaleAt r p0 u) := by
  let L : BoundedContinuousFunction V F →L[Real]
      BoundedContinuousFunction V F :=
    boundedContinuousFunctionCompContinuousCLM
      (parabolicSpatialAffineContinuousMap r p0)
  have htime : Continuous
      (fun t : Real ↦ p0.time + (r : Real) ^ 2 * t) :=
    continuous_const.add (continuous_const.mul continuous_id)
  change Continuous
    (fun t : Real ↦ L (u (p0.time + (r : Real) ^ 2 * t)))
  exact L.continuous.comp (hu.comp htime)

theorem hasFDerivAt_parabolicRescaleAt
    {V F : Type*} [NormedAddCommGroup V] [NormedSpace Real V]
    [NormedAddCommGroup F] [NormedSpace Real F]
    (r : NNReal) (p0 : ParabolicPoint V)
    (u : Real → BoundedContinuousFunction V F)
    (du : Real → BoundedContinuousFunction V (V →L[Real] F))
    (t : Real) (x : V)
    (hu : HasFDerivAt
      (u (p0.time + (r : Real) ^ 2 * t) : V → F)
      (du (p0.time + (r : Real) ^ 2 * t)
        (p0.space + (r : Real) • x))
      (p0.space + (r : Real) • x)) :
    HasFDerivAt (parabolicRescaleAt r p0 u t : V → F)
      (parabolicSpatialDerivativeRescaleAt r p0 du t x) x := by
  have haffine : HasFDerivAt
      (fun y : V ↦ p0.space + (r : Real) • y)
      ((r : Real) • ContinuousLinearMap.id Real V) x := by
    have hconst : HasFDerivAt (fun _ : V ↦ p0.space)
        (0 : V →L[Real] V) x := hasFDerivAt_const (x := x) p0.space
    have hlinear : HasFDerivAt (fun y : V ↦ (r : Real) • y)
        ((r : Real) • ContinuousLinearMap.id Real V) x :=
      (hasFDerivAt_id x).const_smul (r : Real)
    simpa only [Pi.add_apply, zero_add] using! hconst.add hlinear
  have hresult := hu.comp x haffine
  have hfun : (parabolicRescaleAt r p0 u t : V → F) =
      (u (p0.time + (r : Real) ^ 2 * t) : V → F) ∘
        fun y => p0.space + (r : Real) • y := by
    funext y
    rfl
  have hderiv : parabolicSpatialDerivativeRescaleAt r p0 du t x =
      (du (p0.time + (r : Real) ^ 2 * t)
        (p0.space + (r : Real) • x)).comp
          ((r : Real) • ContinuousLinearMap.id Real V) := by
    ext z
    simp
  rw [hfun, hderiv]
  exact hresult

theorem hasFDerivAt_parabolicSpatialDerivativeRescaleAt
    {V F : Type*} [NormedAddCommGroup V] [NormedSpace Real V]
    [NormedAddCommGroup F] [NormedSpace Real F]
    (r : NNReal) (p0 : ParabolicPoint V)
    (du : Real → BoundedContinuousFunction V (V →L[Real] F))
    (d2u : Real → BoundedContinuousFunction V
      (V →L[Real] V →L[Real] F))
    (t : Real) (x : V)
    (hdu : HasFDerivAt
      (du (p0.time + (r : Real) ^ 2 * t) : V → V →L[Real] F)
      (d2u (p0.time + (r : Real) ^ 2 * t)
        (p0.space + (r : Real) • x))
      (p0.space + (r : Real) • x)) :
    HasFDerivAt
      (parabolicSpatialDerivativeRescaleAt r p0 du t :
        V → V →L[Real] F)
      (parabolicSpatialSecondDerivativeRescaleAt r p0 d2u t x) x := by
  have haffine : HasFDerivAt
      (fun y : V ↦ p0.space + (r : Real) • y)
      ((r : Real) • ContinuousLinearMap.id Real V) x := by
    have hconst : HasFDerivAt (fun _ : V ↦ p0.space)
        (0 : V →L[Real] V) x := hasFDerivAt_const (x := x) p0.space
    have hlinear : HasFDerivAt (fun y : V ↦ (r : Real) • y)
        ((r : Real) • ContinuousLinearMap.id Real V) x :=
      (hasFDerivAt_id x).const_smul (r : Real)
    simpa only [Pi.add_apply, zero_add] using! hconst.add hlinear
  have hcomp := hdu.comp x haffine
  have hscaled := hcomp.const_smul (r : Real)
  have hfun : (parabolicSpatialDerivativeRescaleAt r p0 du t : V → V →L[Real] F) =
      (r : Real) • (du (p0.time + (r : Real) ^ 2 * t) : V → V →L[Real] F) ∘
        fun y => p0.space + (r : Real) • y := by
    ext y z
    rfl
  have hderiv : parabolicSpatialSecondDerivativeRescaleAt r p0 d2u t x =
      (r : Real) • ((d2u (p0.time + (r : Real) ^ 2 * t)
        (p0.space + (r : Real) • x)).comp
          ((r : Real) • ContinuousLinearMap.id Real V)) := by
    ext z w
    simp only [parabolicSpatialSecondDerivativeRescaleAt,
      boundedContinuousFunctionConstSMul_apply,
      parabolicRescaleAt_apply, ContinuousLinearMap.comp_apply,
      smul_apply, ContinuousLinearMap.id_apply, map_smul]
    rw [pow_two, mul_smul]
  rw [hfun, hderiv]
  exact hscaled

theorem contDiff_two_parabolicRescaleAt
    {V F : Type*} [NormedAddCommGroup V] [NormedSpace Real V]
    [NormedAddCommGroup F] [NormedSpace Real F]
    (r : NNReal) (p0 : ParabolicPoint V)
    (u : Real → BoundedContinuousFunction V F)
    (du : Real → BoundedContinuousFunction V (V →L[Real] F))
    (d2u : Real → BoundedContinuousFunction V
      (V →L[Real] V →L[Real] F))
    (t : Real)
    (hu : ∀ x, HasFDerivAt
      (u (p0.time + (r : Real) ^ 2 * t) : V → F)
      (du (p0.time + (r : Real) ^ 2 * t) x) x)
    (hdu : ∀ x, HasFDerivAt
      (du (p0.time + (r : Real) ^ 2 * t) : V → V →L[Real] F)
      (d2u (p0.time + (r : Real) ^ 2 * t) x) x) :
    ContDiff Real 2 (parabolicRescaleAt r p0 u t : V → F) := by
  apply contDiff_two_of_hasFDerivAt
    (parabolicRescaleAt r p0 u t)
    (parabolicSpatialDerivativeRescaleAt r p0 du t)
    (parabolicSpatialSecondDerivativeRescaleAt r p0 d2u t)
  · intro x
    exact hasFDerivAt_parabolicRescaleAt r p0 u du t x
      (hu (p0.space + (r : Real) • x))
  · intro x
    exact hasFDerivAt_parabolicSpatialDerivativeRescaleAt
      r p0 du d2u t x (hdu (p0.space + (r : Real) • x))

theorem hasDerivAt_parabolicTimeCenteredRescaleAt
    {V F : Type*} [NormedAddCommGroup V] [NormedSpace Real V]
    [NormedAddCommGroup F] [NormedSpace Real F]
    (tau : Real) (r : NNReal) (p0 : ParabolicPoint V)
    (u dtimeU : Real → BoundedContinuousFunction V F) (t : Real)
    (hu : HasDerivAt u
      (dtimeU (p0.time + (r : Real) ^ 2 * (t - tau)))
      (p0.time + (r : Real) ^ 2 * (t - tau))) :
    HasDerivAt (parabolicTimeCenteredRescaleAt tau r p0 u)
      (parabolicTimeCenteredTimeDerivativeRescaleAt
        tau r p0 dtimeU t) t := by
  have hrescaled := hasDerivAt_parabolicRescaleAt
    r p0 u dtimeU (t - tau) hu
  have hshift : HasDerivAt (fun s : Real ↦ s - tau) 1 t :=
    (hasDerivAt_id t).sub_const tau
  have hcomp := hrescaled.hasFDerivAt.comp_hasDerivAt t hshift
  simpa only [parabolicTimeCenteredRescaleAt,
    parabolicTimeCenteredTimeDerivativeRescaleAt,
    Function.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    one_smul] using! hcomp

theorem continuous_parabolicTimeCenteredRescaleAt
    {V F : Type*} [NormedAddCommGroup V] [NormedSpace Real V]
    [NormedAddCommGroup F] [NormedSpace Real F]
    (tau : Real) (r : NNReal) (p0 : ParabolicPoint V)
    (u : Real → BoundedContinuousFunction V F) (hu : Continuous u) :
    Continuous (parabolicTimeCenteredRescaleAt tau r p0 u) := by
  exact (continuous_parabolicRescaleAt r p0 u hu).comp
    (continuous_id.sub continuous_const)

theorem hasFDerivAt_parabolicTimeCenteredRescaleAt
    {V F : Type*} [NormedAddCommGroup V] [NormedSpace Real V]
    [NormedAddCommGroup F] [NormedSpace Real F]
    (tau : Real) (r : NNReal) (p0 : ParabolicPoint V)
    (u : Real → BoundedContinuousFunction V F)
    (du : Real → BoundedContinuousFunction V (V →L[Real] F))
    (t : Real) (x : V)
    (hu : HasFDerivAt
      (u (p0.time + (r : Real) ^ 2 * (t - tau)) : V → F)
      (du (p0.time + (r : Real) ^ 2 * (t - tau))
        (p0.space + (r : Real) • x))
      (p0.space + (r : Real) • x)) :
    HasFDerivAt (parabolicTimeCenteredRescaleAt tau r p0 u t : V → F)
      (parabolicTimeCenteredSpatialDerivativeRescaleAt
        tau r p0 du t x) x := by
  exact hasFDerivAt_parabolicRescaleAt r p0 u du (t - tau) x hu

theorem hasFDerivAt_parabolicTimeCenteredSpatialDerivativeRescaleAt
    {V F : Type*} [NormedAddCommGroup V] [NormedSpace Real V]
    [NormedAddCommGroup F] [NormedSpace Real F]
    (tau : Real) (r : NNReal) (p0 : ParabolicPoint V)
    (du : Real → BoundedContinuousFunction V (V →L[Real] F))
    (d2u : Real → BoundedContinuousFunction V
      (V →L[Real] V →L[Real] F))
    (t : Real) (x : V)
    (hdu : HasFDerivAt
      (du (p0.time + (r : Real) ^ 2 * (t - tau)) :
        V → V →L[Real] F)
      (d2u (p0.time + (r : Real) ^ 2 * (t - tau))
        (p0.space + (r : Real) • x))
      (p0.space + (r : Real) • x)) :
    HasFDerivAt
      (parabolicTimeCenteredSpatialDerivativeRescaleAt
        tau r p0 du t : V → V →L[Real] F)
      (parabolicTimeCenteredSpatialSecondDerivativeRescaleAt
        tau r p0 d2u t x) x := by
  exact hasFDerivAt_parabolicSpatialDerivativeRescaleAt
    r p0 du d2u (t - tau) x hdu

theorem contDiff_two_parabolicTimeCenteredRescaleAt
    {V F : Type*} [NormedAddCommGroup V] [NormedSpace Real V]
    [NormedAddCommGroup F] [NormedSpace Real F]
    (tau : Real) (r : NNReal) (p0 : ParabolicPoint V)
    (u : Real → BoundedContinuousFunction V F)
    (du : Real → BoundedContinuousFunction V (V →L[Real] F))
    (d2u : Real → BoundedContinuousFunction V
      (V →L[Real] V →L[Real] F))
    (t : Real)
    (hu : ∀ x, HasFDerivAt
      (u (p0.time + (r : Real) ^ 2 * (t - tau)) : V → F)
      (du (p0.time + (r : Real) ^ 2 * (t - tau)) x) x)
    (hdu : ∀ x, HasFDerivAt
      (du (p0.time + (r : Real) ^ 2 * (t - tau)) :
        V → V →L[Real] F)
      (d2u (p0.time + (r : Real) ^ 2 * (t - tau)) x) x) :
    ContDiff Real 2
      (parabolicTimeCenteredRescaleAt tau r p0 u t : V → F) := by
  exact contDiff_two_parabolicRescaleAt r p0 u du d2u (t - tau) hu hdu

end BoundedContinuousFunction

def parabolicSourceRescaleAt
    {V F : Type*} [Add V] [SMul Real V] [SMul Real F]
    (r : NNReal) (p0 : ParabolicPoint V) (f : ParabolicPoint V → F) :
    ParabolicPoint V → F :=
  fun p ↦ (r : Real) ^ 2 • f (parabolicDilationAt r p0 p)

def parabolicTimeCenteredSourceRescaleAt
    {V F : Type*} [Add V] [SMul Real V] [SMul Real F]
    (tau : Real) (r : NNReal) (p0 : ParabolicPoint V)
    (f : ParabolicPoint V → F) : ParabolicPoint V → F :=
  fun p ↦ (r : Real) ^ 2 •
    f (parabolicTimeCenteredDilationAt tau r p0 p)

@[simp]
theorem parabolicRescale_apply {V F : Type*} [SMul Real V]
    (r : NNReal) (u : Real → V → F) (t : Real) (x : V) :
    parabolicRescale r u t x =
      u ((r : Real) ^ 2 * t) ((r : Real) • x) := rfl

@[simp]
theorem parabolicRescaleAt_apply {V F : Type*} [Add V] [SMul Real V]
    (r : NNReal) (p0 : ParabolicPoint V) (u : Real → V → F)
    (t : Real) (x : V) :
    parabolicRescaleAt r p0 u t x =
      u (p0.time + (r : Real) ^ 2 * t)
        (p0.space + (r : Real) • x) := rfl

theorem contDiff_parabolicRescaleAt_space
    {V F : Type*} [NormedAddCommGroup V] [NormedSpace Real V]
    [NormedAddCommGroup F] [NormedSpace Real F]
    {n : WithTop ℕ∞} (r : NNReal) (p0 : ParabolicPoint V)
    (u : Real → V → F) (t : Real)
    (hspace : ContDiff Real n
      (u (p0.time + (r : Real) ^ 2 * t))) :
    ContDiff Real n (parabolicRescaleAt r p0 u t) := by
  have haffine : ContDiff Real n
      (fun x : V ↦ p0.space + (r : Real) • x) := by
    simpa only [id_eq] using
      (contDiff_const.add (contDiff_id.const_smul (r : Real)))
  simpa only [parabolicRescaleAt_apply, Function.comp_apply] using!
    hspace.comp haffine

@[simp]
theorem parabolicRescaleAt_inverse_rescaleAt
    {V F : Type*} [NormedAddCommGroup V] [NormedSpace Real V]
    (r : NNReal) (hr : 0 < r) (p0 : ParabolicPoint V)
    (u : Real → V → F) :
    parabolicRescaleAt r⁻¹
        (parabolicInverseDilationAt r p0 (parabolicPoint 0 0))
        (parabolicRescaleAt r p0 u) = u := by
  funext t x
  change u
      (parabolicDilationAt r p0
        (parabolicDilationAt r⁻¹
          (parabolicInverseDilationAt r p0 (parabolicPoint 0 0))
          (parabolicPoint t x))).time
      (parabolicDilationAt r p0
        (parabolicDilationAt r⁻¹
          (parabolicInverseDilationAt r p0 (parabolicPoint 0 0))
          (parabolicPoint t x))).space = u t x
  rw [parabolicDilationAt_inverse_eq_inverseDilationAt r hr,
    parabolicDilationAt_inverseDilationAt r hr]
  rfl

@[simp]
theorem parabolicSourceRescaleAt_apply
    {V F : Type*} [Add V] [SMul Real V] [SMul Real F]
    (r : NNReal) (p0 : ParabolicPoint V) (f : ParabolicPoint V → F)
    (p : ParabolicPoint V) :
    parabolicSourceRescaleAt r p0 f p =
      (r : Real) ^ 2 • f (parabolicDilationAt r p0 p) := rfl

@[simp]
theorem parabolicTimeCenteredSourceRescaleAt_apply
    {V F : Type*} [Add V] [SMul Real V] [SMul Real F]
    (tau : Real) (r : NNReal) (p0 : ParabolicPoint V)
    (f : ParabolicPoint V → F) (p : ParabolicPoint V) :
    parabolicTimeCenteredSourceRescaleAt tau r p0 f p =
      (r : Real) ^ 2 •
        f (parabolicTimeCenteredDilationAt tau r p0 p) :=
  rfl

theorem parabolicTimeCenteredSourceRescaleAt_eq_parabolicSourceRescaleAt
    {V F : Type*} [NormedAddCommGroup V] [NormedSpace Real V]
    [NormedAddCommGroup F] [NormedSpace Real F]
    (tau : Real) (r : NNReal) (p0 : ParabolicPoint V)
    (f : ParabolicPoint V → F) :
    parabolicTimeCenteredSourceRescaleAt tau r p0 f =
      parabolicSourceRescaleAt r
        (parabolicPoint (p0.time - (r : Real) ^ 2 * tau) p0.space) f := by
  funext p
  rw [parabolicTimeCenteredSourceRescaleAt_apply,
    parabolicSourceRescaleAt_apply,
    parabolicTimeCenteredDilationAt_eq_dilationAt]

theorem parabolicDilation_mapsTo_preimage {V : Type*} [SMul Real V]
    (r : NNReal) (Q : Set (ParabolicPoint V)) :
    MapsTo (parabolicDilation r) (parabolicPreimage r Q) Q :=
  fun _ hp => hp

theorem parabolicDilationAt_mapsTo_preimage
    {V : Type*} [Add V] [SMul Real V]
    (r : NNReal) (p0 : ParabolicPoint V) (Q : Set (ParabolicPoint V)) :
    MapsTo (parabolicDilationAt r p0) (parabolicPreimageAt r p0 Q) Q :=
  fun _ hp => hp

theorem parabolicHolder_dilation
    {V F : Type*} [NormedAddCommGroup V] [NormedSpace Real V]
    [MetricSpace F] {alpha C : NNReal} {Q : Set (ParabolicPoint V)}
    {f : ParabolicPoint V → F} (r : NNReal)
    (hf : HolderWith C alpha (Q.domRestrict f)) :
    HolderWith (C * r ^ (alpha : Real)) alpha
      ((parabolicPreimage r Q).domRestrict (f ∘ parabolicDilation r)) := by
  intro p q
  change edist (f (parabolicDilation r p.1)) (f (parabolicDilation r q.1)) ≤ _
  have hpQ : parabolicDilation r p.1 ∈ Q := p.2
  have hqQ : parabolicDilation r q.1 ∈ Q := q.2
  have hdist := hf.edist_le
    (x := ⟨parabolicDilation r p.1, hpQ⟩)
    (y := ⟨parabolicDilation r q.1, hqQ⟩)
  change edist (f (parabolicDilation r p.1)) (f (parabolicDilation r q.1)) ≤
    (C : ENNReal) * edist (parabolicDilation r p.1)
      (parabolicDilation r q.1) ^ (alpha : Real) at hdist
  rw [edist_dist, edist_dist, dist_parabolicDilation r] at hdist
  rw [edist_dist, edist_dist]
  change ENNReal.ofReal (dist (f (parabolicDilation r p.1))
      (f (parabolicDilation r q.1))) ≤
    (C * r ^ (alpha : Real) : NNReal) *
      ENNReal.ofReal (dist p.1 q.1) ^ (alpha : Real)
  simp only [ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg _ alpha.coe_nonneg]
  calc
    ENNReal.ofReal (dist (f (parabolicDilation r p.1))
      (f (parabolicDilation r q.1))) ≤
        C * ENNReal.ofReal ((r : Real) * dist p.1 q.1) ^ (alpha : Real) := hdist
    _ = (C * (r : ENNReal) ^ (alpha : Real)) *
        ENNReal.ofReal (dist p.1 q.1) ^ (alpha : Real) := by
      rw [ENNReal.ofReal_mul r.coe_nonneg, ENNReal.ofReal_coe_nnreal,
        ENNReal.mul_rpow_of_nonneg _ _ alpha.coe_nonneg]
      ring

theorem parabolicHolder_dilationAt
    {V F : Type*} [NormedAddCommGroup V] [NormedSpace Real V]
    [MetricSpace F] {alpha C : NNReal} {Q : Set (ParabolicPoint V)}
    {f : ParabolicPoint V → F} (r : NNReal) (p0 : ParabolicPoint V)
    (hf : HolderWith C alpha (Q.domRestrict f)) :
    HolderWith (C * r ^ (alpha : Real)) alpha
      ((parabolicPreimageAt r p0 Q).domRestrict
        (f ∘ parabolicDilationAt r p0)) := by
  intro p q
  change edist (f (parabolicDilationAt r p0 p.1))
      (f (parabolicDilationAt r p0 q.1)) ≤ _
  have hpQ : parabolicDilationAt r p0 p.1 ∈ Q := p.2
  have hqQ : parabolicDilationAt r p0 q.1 ∈ Q := q.2
  have hdist := hf.edist_le
    (x := ⟨parabolicDilationAt r p0 p.1, hpQ⟩)
    (y := ⟨parabolicDilationAt r p0 q.1, hqQ⟩)
  change edist (f (parabolicDilationAt r p0 p.1))
      (f (parabolicDilationAt r p0 q.1)) ≤
    (C : ENNReal) * edist (parabolicDilationAt r p0 p.1)
      (parabolicDilationAt r p0 q.1) ^ (alpha : Real) at hdist
  rw [edist_dist, edist_dist, dist_parabolicDilationAt r] at hdist
  rw [edist_dist, edist_dist]
  change ENNReal.ofReal (dist (f (parabolicDilationAt r p0 p.1))
      (f (parabolicDilationAt r p0 q.1))) ≤
    (C * r ^ (alpha : Real) : NNReal) *
      ENNReal.ofReal (dist p.1 q.1) ^ (alpha : Real)
  simp only [ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg _ alpha.coe_nonneg]
  calc
    ENNReal.ofReal (dist (f (parabolicDilationAt r p0 p.1))
      (f (parabolicDilationAt r p0 q.1))) ≤
        C * ENNReal.ofReal ((r : Real) * dist p.1 q.1) ^
          (alpha : Real) := hdist
    _ = (C * (r : ENNReal) ^ (alpha : Real)) *
        ENNReal.ofReal (dist p.1 q.1) ^ (alpha : Real) := by
      rw [ENNReal.ofReal_mul r.coe_nonneg, ENNReal.ofReal_coe_nnreal,
        ENNReal.mul_rpow_of_nonneg _ _ alpha.coe_nonneg]
      ring

theorem parabolicHolder_timeCenteredDilationAt
    {V F : Type*} [NormedAddCommGroup V] [NormedSpace Real V]
    [MetricSpace F] {alpha K : NNReal} {P Q : Set (ParabolicPoint V)}
    {f : ParabolicPoint V → F} (tau : Real) (r : NNReal)
    (p0 : ParabolicPoint V)
    (hmap : MapsTo (parabolicTimeCenteredDilationAt tau r p0) Q P)
    (hf : HolderWith K alpha (P.domRestrict f)) :
    HolderWith (K * r ^ (alpha : Real)) alpha
      (Q.domRestrict (f ∘ parabolicTimeCenteredDilationAt tau r p0)) := by
  let g : Q → P := fun p ↦
    ⟨parabolicTimeCenteredDilationAt tau r p0 p.1, hmap p.2⟩
  have hg : LipschitzWith r g :=
    ((lipschitzWith_parabolicTimeCenteredDilationAt tau r p0).restrict Q)
      |>.subtype_mk fun p ↦ hmap p.2
  have hcomp := hf.comp hg.holderWith
  simpa only [g, Function.comp_apply, Set.domRestrict_apply, mul_one] using! hcomp

namespace BoundedContinuousFunction

theorem parabolicTimeCenteredRescaleAt_holderWith
    {V F : Type*} [NormedAddCommGroup V] [NormedSpace Real V]
    [NormedAddCommGroup F]
    {alpha K : NNReal} {P Q : Set (ParabolicPoint V)}
    (tau : Real) (r : NNReal) (p0 : ParabolicPoint V)
    (u : Real → BoundedContinuousFunction V F)
    (hmap : MapsTo (parabolicTimeCenteredDilationAt tau r p0) Q P)
    (hu : HolderWith K alpha
      (P.domRestrict (fun p ↦ u p.time p.space))) :
    HolderWith (K * r ^ (alpha : Real)) alpha
      (Q.domRestrict (fun p ↦
        parabolicTimeCenteredRescaleAt tau r p0 u p.time p.space)) := by
  simpa only [Function.comp_apply, Set.domRestrict_apply,
    parabolicTimeCenteredRescaleAt_apply,
    parabolicTimeCenteredDilationAt_time,
    parabolicTimeCenteredDilationAt_space] using!
      parabolicHolder_timeCenteredDilationAt tau r p0 hmap hu

theorem parabolicTimeCenteredTimeDerivativeRescaleAt_holderWith
    {V F : Type*} [NormedAddCommGroup V] [NormedSpace Real V]
    [NormedAddCommGroup F] [NormedSpace Real F]
    {alpha K : NNReal} {P Q : Set (ParabolicPoint V)}
    (tau : Real) (r : NNReal) (p0 : ParabolicPoint V)
    (dtimeU : Real → BoundedContinuousFunction V F)
    (hmap : MapsTo (parabolicTimeCenteredDilationAt tau r p0) Q P)
    (hu : HolderWith K alpha
      (P.domRestrict (fun p ↦ dtimeU p.time p.space))) :
    HolderWith (K * r ^ (alpha : Real) * r ^ 2) alpha
      (Q.domRestrict (fun p ↦
        parabolicTimeCenteredTimeDerivativeRescaleAt
          tau r p0 dtimeU p.time p.space)) := by
  have hpull := parabolicHolder_timeCenteredDilationAt
    tau r p0 hmap hu
  have hscaled := hpull.smul ((r : Real) ^ 2)
  have hrnorm : ‖(r : Real) ^ 2‖₊ = r ^ 2 := by
    ext
    simp only [coe_nnnorm, Real.norm_of_nonneg (sq_nonneg (r : Real)),
      NNReal.coe_pow]
  rw [hrnorm] at hscaled
  simpa only [Function.comp_apply, Set.domRestrict_apply, Pi.smul_apply,
    parabolicTimeCenteredTimeDerivativeRescaleAt_apply,
    parabolicTimeCenteredDilationAt_time,
    parabolicTimeCenteredDilationAt_space] using! hscaled

theorem parabolicTimeCenteredSpatialDerivativeRescaleAt_holderWith
    {V F : Type*} [NormedAddCommGroup V] [NormedSpace Real V]
    [NormedAddCommGroup F] [NormedSpace Real F]
    {alpha K : NNReal} {P Q : Set (ParabolicPoint V)}
    (tau : Real) (r : NNReal) (p0 : ParabolicPoint V)
    (du : Real → BoundedContinuousFunction V (V →L[Real] F))
    (hmap : MapsTo (parabolicTimeCenteredDilationAt tau r p0) Q P)
    (hu : HolderWith K alpha
      (P.domRestrict (fun p ↦ du p.time p.space))) :
    HolderWith (K * r ^ (alpha : Real) * r) alpha
      (Q.domRestrict (fun p ↦
        parabolicTimeCenteredSpatialDerivativeRescaleAt
          tau r p0 du p.time p.space)) := by
  have hpull := parabolicHolder_timeCenteredDilationAt
    tau r p0 hmap hu
  have hscaled := hpull.smul (r : Real)
  have hrnorm : ‖(r : Real)‖₊ = r := by
    ext
    simp only [coe_nnnorm, Real.norm_of_nonneg r.coe_nonneg]
  rw [hrnorm] at hscaled
  simpa only [Function.comp_apply, Set.domRestrict_apply, Pi.smul_apply,
    parabolicTimeCenteredSpatialDerivativeRescaleAt_apply,
    parabolicTimeCenteredDilationAt_time,
    parabolicTimeCenteredDilationAt_space] using! hscaled

theorem parabolicTimeCenteredSpatialSecondDerivativeRescaleAt_holderWith
    {V F : Type*} [NormedAddCommGroup V] [NormedSpace Real V]
    [NormedAddCommGroup F] [NormedSpace Real F]
    {alpha K : NNReal} {P Q : Set (ParabolicPoint V)}
    (tau : Real) (r : NNReal) (p0 : ParabolicPoint V)
    (d2u : Real → BoundedContinuousFunction V
      (V →L[Real] V →L[Real] F))
    (hmap : MapsTo (parabolicTimeCenteredDilationAt tau r p0) Q P)
    (hu : HolderWith K alpha
      (P.domRestrict (fun p ↦ d2u p.time p.space))) :
    HolderWith (K * r ^ (alpha : Real) * r ^ 2) alpha
      (Q.domRestrict (fun p ↦
        parabolicTimeCenteredSpatialSecondDerivativeRescaleAt
          tau r p0 d2u p.time p.space)) := by
  have hpull := parabolicHolder_timeCenteredDilationAt
    tau r p0 hmap hu
  have hscaled := hpull.smul ((r : Real) ^ 2)
  have hrnorm : ‖(r : Real) ^ 2‖₊ = r ^ 2 := by
    ext
    simp only [coe_nnnorm, Real.norm_of_nonneg (sq_nonneg (r : Real)),
      NNReal.coe_pow]
  rw [hrnorm] at hscaled
  simpa only [Function.comp_apply, Set.domRestrict_apply, Pi.smul_apply,
    parabolicTimeCenteredSpatialSecondDerivativeRescaleAt_apply,
    parabolicTimeCenteredDilationAt_time,
    parabolicTimeCenteredDilationAt_space] using! hscaled

theorem norm_parabolicTimeCenteredRescaleAt_le
    {V F : Type*} [NormedAddCommGroup V] [NormedSpace Real V]
    [NormedAddCommGroup F]
    {P Q : Set (ParabolicPoint V)}
    (tau : Real) (r : NNReal) (p0 : ParabolicPoint V)
    (u : Real → BoundedContinuousFunction V F) (M : NNReal)
    (hmap : MapsTo (parabolicTimeCenteredDilationAt tau r p0) Q P)
    (hu : ∀ p, p ∈ P → ‖u p.time p.space‖ ≤ M) :
    ∀ p, p ∈ Q →
      ‖parabolicTimeCenteredRescaleAt tau r p0 u p.time p.space‖ ≤ M := by
  intro p hp
  simpa only [parabolicTimeCenteredRescaleAt_apply,
    parabolicTimeCenteredDilationAt_time,
    parabolicTimeCenteredDilationAt_space] using! hu _ (hmap hp)

theorem norm_parabolicTimeCenteredTimeDerivativeRescaleAt_le
    {V F : Type*} [NormedAddCommGroup V] [NormedSpace Real V]
    [NormedAddCommGroup F] [NormedSpace Real F]
    {P Q : Set (ParabolicPoint V)}
    (tau : Real) (r : NNReal) (p0 : ParabolicPoint V)
    (dtimeU : Real → BoundedContinuousFunction V F) (M : NNReal)
    (hmap : MapsTo (parabolicTimeCenteredDilationAt tau r p0) Q P)
    (hu : ∀ p, p ∈ P → ‖dtimeU p.time p.space‖ ≤ M) :
    ∀ p, p ∈ Q →
      ‖parabolicTimeCenteredTimeDerivativeRescaleAt
        tau r p0 dtimeU p.time p.space‖ ≤ r ^ 2 * M := by
  intro p hp
  rw [parabolicTimeCenteredTimeDerivativeRescaleAt_apply, norm_smul,
    Real.norm_of_nonneg (sq_nonneg (r : Real))]
  calc
    (r : Real) ^ 2 *
        ‖dtimeU (parabolicTimeCenteredDilationAt tau r p0 p).time
          (parabolicTimeCenteredDilationAt tau r p0 p).space‖ ≤
        (r : Real) ^ 2 * M :=
      mul_le_mul_of_nonneg_left (hu _ (hmap hp)) (sq_nonneg (r : Real))
    _ = (r ^ 2 * M : NNReal) := by
      simp only [NNReal.coe_mul, NNReal.coe_pow]

theorem norm_parabolicTimeCenteredSpatialDerivativeRescaleAt_le
    {V F : Type*} [NormedAddCommGroup V] [NormedSpace Real V]
    [NormedAddCommGroup F] [NormedSpace Real F]
    {P Q : Set (ParabolicPoint V)}
    (tau : Real) (r : NNReal) (p0 : ParabolicPoint V)
    (du : Real → BoundedContinuousFunction V (V →L[Real] F))
    (M : NNReal)
    (hmap : MapsTo (parabolicTimeCenteredDilationAt tau r p0) Q P)
    (hu : ∀ p, p ∈ P → ‖du p.time p.space‖ ≤ M) :
    ∀ p, p ∈ Q →
      ‖parabolicTimeCenteredSpatialDerivativeRescaleAt
        tau r p0 du p.time p.space‖ ≤ r * M := by
  intro p hp
  rw [parabolicTimeCenteredSpatialDerivativeRescaleAt_apply, norm_smul,
    Real.norm_of_nonneg r.coe_nonneg]
  calc
    (r : Real) *
        ‖du (parabolicTimeCenteredDilationAt tau r p0 p).time
          (parabolicTimeCenteredDilationAt tau r p0 p).space‖ ≤
        (r : Real) * M :=
      mul_le_mul_of_nonneg_left (hu _ (hmap hp)) r.coe_nonneg
    _ = (r * M : NNReal) := by
      simp only [NNReal.coe_mul]

theorem norm_parabolicTimeCenteredSpatialSecondDerivativeRescaleAt_le
    {V F : Type*} [NormedAddCommGroup V] [NormedSpace Real V]
    [NormedAddCommGroup F] [NormedSpace Real F]
    {P Q : Set (ParabolicPoint V)}
    (tau : Real) (r : NNReal) (p0 : ParabolicPoint V)
    (d2u : Real → BoundedContinuousFunction V
      (V →L[Real] V →L[Real] F)) (M : NNReal)
    (hmap : MapsTo (parabolicTimeCenteredDilationAt tau r p0) Q P)
    (hu : ∀ p, p ∈ P → ‖d2u p.time p.space‖ ≤ M) :
    ∀ p, p ∈ Q →
      ‖parabolicTimeCenteredSpatialSecondDerivativeRescaleAt
        tau r p0 d2u p.time p.space‖ ≤ r ^ 2 * M := by
  intro p hp
  rw [parabolicTimeCenteredSpatialSecondDerivativeRescaleAt_apply,
    norm_smul, Real.norm_of_nonneg (sq_nonneg (r : Real))]
  calc
    (r : Real) ^ 2 *
        ‖d2u (parabolicTimeCenteredDilationAt tau r p0 p).time
          (parabolicTimeCenteredDilationAt tau r p0 p).space‖ ≤
        (r : Real) ^ 2 * M :=
      mul_le_mul_of_nonneg_left (hu _ (hmap hp)) (sq_nonneg (r : Real))
    _ = (r ^ 2 * M : NNReal) := by
      simp only [NNReal.coe_mul, NNReal.coe_pow]

end BoundedContinuousFunction

theorem parabolicDilationAt_mapsTo_ball
    {V : Type*} [NormedAddCommGroup V] [NormedSpace Real V]
    (r : NNReal) (hr : 0 < r) (R : Real) (p0 : ParabolicPoint V) :
    MapsTo (parabolicDilationAt r p0)
      (Metric.ball (parabolicPoint 0 0) R)
      (Metric.ball p0 ((r : Real) * R)) := by
  intro p hp
  rw [Metric.mem_ball]
  have hcenter := parabolicDilationAt_origin r p0
  calc
    dist (parabolicDilationAt r p0 p) p0 =
        dist (parabolicDilationAt r p0 p)
          (parabolicDilationAt r p0 (parabolicPoint 0 0)) := by
      rw [hcenter]
    _ = (r : Real) * dist p (parabolicPoint 0 0) :=
      dist_parabolicDilationAt r p0 p (parabolicPoint 0 0)
    _ < (r : Real) * R :=
      mul_lt_mul_of_pos_left (Metric.mem_ball.mp hp) hr

theorem parabolicTimeCenteredDilationAt_mapsTo_ball
    {V : Type*} [NormedAddCommGroup V] [NormedSpace Real V]
    (tau : Real) (r : NNReal) (hr : 0 < r)
    (R : Real) (p0 : ParabolicPoint V) :
    MapsTo (parabolicTimeCenteredDilationAt tau r p0)
      (Metric.ball (parabolicPoint tau 0) R)
      (Metric.ball p0 ((r : Real) * R)) := by
  intro p hp
  rw [Metric.mem_ball]
  calc
    dist (parabolicTimeCenteredDilationAt tau r p0 p) p0 =
        dist (parabolicTimeCenteredDilationAt tau r p0 p)
          (parabolicTimeCenteredDilationAt tau r p0
            (parabolicPoint tau 0)) := by
      rw [parabolicTimeCenteredDilationAt_center]
    _ = (r : Real) * dist p (parabolicPoint tau 0) :=
      dist_parabolicTimeCenteredDilationAt
        tau r p0 p (parabolicPoint tau 0)
    _ < (r : Real) * R :=
      mul_lt_mul_of_pos_left (Metric.mem_ball.mp hp) hr

theorem parabolicTimeCenteredDilationAt_mapsTo_rescaleTimeCylinder
    {V : Type*} [NormedAddCommGroup V] [NormedSpace Real V]
    (R : Real) (r : NNReal) (p0 : ParabolicPoint V) :
    MapsTo (parabolicTimeCenteredDilationAt R r p0)
      (parabolicCylinder (Set.Icc 0 (2 * R)) Set.univ)
      (parabolicCylinder (parabolicRescaleTimeInterval r p0 R) Set.univ) := by
  intro p hp
  refine ⟨?_, Set.mem_univ _⟩
  rw [parabolicRescaleTimeInterval]
  simp only [parabolicTimeCenteredDilationAt_time]
  have hr2 : 0 ≤ (r : Real) ^ 2 := sq_nonneg _
  constructor <;> nlinarith [hp.1.1, hp.1.2]

theorem parabolicDilationAt_mapsTo_unitBall
    {V : Type*} [NormedAddCommGroup V] [NormedSpace Real V]
    (r : NNReal) (hr : 0 < r) (p0 : ParabolicPoint V) :
    MapsTo (parabolicDilationAt r p0)
      (Metric.ball (parabolicPoint 0 0) 1) (Metric.ball p0 r) := by
  intro p hp
  rw [Metric.mem_ball]
  have hcenter := parabolicDilationAt_origin r p0
  calc
    dist (parabolicDilationAt r p0 p) p0 =
        dist (parabolicDilationAt r p0 p)
          (parabolicDilationAt r p0 (parabolicPoint 0 0)) := by
      rw [hcenter]
    _ = (r : Real) * dist p (parabolicPoint 0 0) :=
      dist_parabolicDilationAt r p0 p (parabolicPoint 0 0)
    _ < (r : Real) * 1 :=
      mul_lt_mul_of_pos_left (Metric.mem_ball.mp hp) hr
    _ = (r : Real) := by ring

theorem parabolicHolder_dilationAt_ball
    {V F : Type*} [NormedAddCommGroup V] [NormedSpace Real V]
    [MetricSpace F] {alpha C : NNReal} (r : NNReal) (hr : 0 < r)
    (R : Real) (p0 : ParabolicPoint V) {f : ParabolicPoint V → F}
    (hf : HolderWith C alpha
      ((Metric.ball p0 ((r : Real) * R)).domRestrict f)) :
    HolderWith (C * r ^ (alpha : Real)) alpha
      ((Metric.ball (parabolicPoint 0 0) R).domRestrict
        (f ∘ parabolicDilationAt r p0)) := by
  have hadapt := parabolicHolder_dilationAt r p0 hf
  exact ((HolderWith.restrict_iff.mp hadapt).mono
    (parabolicDilationAt_mapsTo_ball r hr R p0)).holderWith

theorem parabolicHolder_dilationAt_unitBall
    {V F : Type*} [NormedAddCommGroup V] [NormedSpace Real V]
    [MetricSpace F] {alpha C : NNReal} (r : NNReal) (hr : 0 < r)
    (p0 : ParabolicPoint V) {f : ParabolicPoint V → F}
    (hf : HolderWith C alpha ((Metric.ball p0 r).domRestrict f)) :
    HolderWith (C * r ^ (alpha : Real)) alpha
      ((Metric.ball (parabolicPoint 0 0) 1).domRestrict
        (f ∘ parabolicDilationAt r p0)) := by
  have hadapt := parabolicHolder_dilationAt r p0 hf
  exact ((HolderWith.restrict_iff.mp hadapt).mono
    (parabolicDilationAt_mapsTo_unitBall r hr p0)).holderWith

theorem parabolicTimeCenteredSourceRescaleAt_holderWith
    {V F : Type*} [NormedAddCommGroup V] [NormedSpace Real V]
    [NormedAddCommGroup F] [NormedSpace Real F]
    {alpha K : NNReal} {P Q : Set (ParabolicPoint V)}
    (tau : Real) (r : NNReal) (p0 : ParabolicPoint V)
    (f : ParabolicPoint V → F)
    (hmap : MapsTo (parabolicTimeCenteredDilationAt tau r p0) Q P)
    (hf : HolderWith K alpha (P.domRestrict f)) :
    HolderWith (K * r ^ (alpha : Real) * r ^ 2) alpha
      (Q.domRestrict (parabolicTimeCenteredSourceRescaleAt tau r p0 f)) := by
  have hpull := parabolicHolder_timeCenteredDilationAt
    tau r p0 hmap hf
  have hscaled := hpull.smul ((r : Real) ^ 2)
  have hrnorm : ‖(r : Real) ^ 2‖₊ = r ^ 2 := by
    ext
    simp only [coe_nnnorm, Real.norm_of_nonneg (sq_nonneg (r : Real)),
      NNReal.coe_pow]
  rw [hrnorm] at hscaled
  simpa only [parabolicTimeCenteredSourceRescaleAt,
    Function.comp_apply, Set.domRestrict_apply, Pi.smul_apply] using! hscaled

theorem norm_parabolicTimeCenteredSourceRescaleAt_le
    {V F : Type*} [NormedAddCommGroup V] [NormedSpace Real V]
    [NormedAddCommGroup F] [NormedSpace Real F]
    {P Q : Set (ParabolicPoint V)}
    (tau : Real) (r : NNReal) (p0 : ParabolicPoint V)
    (f : ParabolicPoint V → F) (B : NNReal)
    (hmap : MapsTo (parabolicTimeCenteredDilationAt tau r p0) Q P)
    (hf : ∀ p, p ∈ P → ‖f p‖ ≤ B) :
    ∀ p, p ∈ Q →
      ‖parabolicTimeCenteredSourceRescaleAt tau r p0 f p‖ ≤
        r ^ 2 * B := by
  intro p hp
  rw [parabolicTimeCenteredSourceRescaleAt_apply, norm_smul,
    Real.norm_of_nonneg (sq_nonneg (r : Real))]
  calc
    (r : Real) ^ 2 *
        ‖f (parabolicTimeCenteredDilationAt tau r p0 p)‖ ≤
        (r : Real) ^ 2 * B :=
      mul_le_mul_of_nonneg_left (hf _ (hmap hp)) (sq_nonneg (r : Real))
    _ = (r ^ 2 * B : NNReal) := by
      simp only [NNReal.coe_mul, NNReal.coe_pow]

theorem parabolicSourceRescaleAt_holderWith_unitBall
    {V F : Type*} [NormedAddCommGroup V] [NormedSpace Real V]
    [NormedAddCommGroup F] [NormedSpace Real F]
    {alpha K : NNReal} (r : NNReal) (hr : 0 < r)
    (p0 : ParabolicPoint V) (f : ParabolicPoint V → F)
    (hf : HolderWith K alpha ((Metric.ball p0 r).domRestrict f)) :
    HolderWith (K * r ^ (alpha : Real) * r ^ 2) alpha
      ((Metric.ball (parabolicPoint 0 0) 1).domRestrict
        (parabolicSourceRescaleAt r p0 f)) := by
  have hadapt := parabolicHolder_dilationAt_unitBall r hr p0 hf
  have hscaled := hadapt.smul ((r : Real) ^ 2)
  have hrnorm : ‖(r : Real) ^ 2‖₊ = r ^ 2 := by
    ext
    simp only [coe_nnnorm, Real.norm_of_nonneg (sq_nonneg (r : Real)),
      NNReal.coe_pow]
  rw [hrnorm] at hscaled
  simpa only [parabolicSourceRescaleAt, Function.comp_apply,
    Set.domRestrict_apply, Pi.smul_apply] using! hscaled

theorem norm_parabolicSourceRescaleAt_le_of_mem_unitBall
    {V F : Type*} [NormedAddCommGroup V] [NormedSpace Real V]
    [NormedAddCommGroup F] [NormedSpace Real F]
    (r : NNReal) (hr : 0 < r) (p0 : ParabolicPoint V)
    (f : ParabolicPoint V → F) (B : NNReal)
    (hf : ∀ p, p ∈ Metric.ball p0 r → ‖f p‖ ≤ B)
    (p : ParabolicPoint V)
    (hp : p ∈ Metric.ball (parabolicPoint 0 0) 1) :
    ‖parabolicSourceRescaleAt r p0 f p‖ ≤ r ^ 2 * B := by
  have hmap := parabolicDilationAt_mapsTo_unitBall r hr p0 hp
  rw [parabolicSourceRescaleAt_apply, norm_smul,
    Real.norm_of_nonneg (sq_nonneg (r : Real))]
  calc
    (r : Real) ^ 2 * ‖f (parabolicDilationAt r p0 p)‖ ≤
        (r : Real) ^ 2 * B :=
      mul_le_mul_of_nonneg_left (hf _ hmap) (sq_nonneg (r : Real))
    _ = (r ^ 2 * B : NNReal) := by
      simp only [NNReal.coe_mul, NNReal.coe_pow]

theorem parabolicSpatialJet_rescale
    {V F : Type*} [NormedAddCommGroup V] [NormedSpace Real V]
    [NormedAddCommGroup F] [NormedSpace Real F]
    (r : NNReal) (u : Real → V → F) (j : Nat)
    (p : ParabolicPoint V)
    (hspace : ContDiff Real j (u ((r : Real) ^ 2 * p.time))) :
    parabolicSpatialJet j (parabolicRescale r u) p =
      (r : Real) ^ j •
        parabolicSpatialJet j u (parabolicDilation r p) := by
  unfold parabolicSpatialJet parabolicRescale
  have h := iteratedFDeriv_comp_const_smul (r : Real) hspace
  exact congrFun h p.space

theorem parabolicTimeDerivative_rescale
    {V F : Type*} [NormedAddCommGroup V] [NormedSpace Real V]
    [NormedAddCommGroup F] [NormedSpace Real F]
    (r : NNReal) (u : Real → V → F) (p : ParabolicPoint V) :
    parabolicTimeDerivative (parabolicRescale r u) p =
      (r : Real) ^ 2 •
        parabolicTimeDerivative u (parabolicDilation r p) := by
  unfold parabolicTimeDerivative parabolicRescale
  have h := fderiv_comp_smul
    (f := fun t ↦ u t ((r : Real) • p.space))
    (x := p.time) ((r : Real) ^ 2)
  simpa only [smul_apply, smul_eq_mul, mul_one] using!
    congrArg (fun L : Real →L[Real] F ↦ L 1) h

theorem parabolicSpatialJet_rescaleAt
    {V F : Type*} [NormedAddCommGroup V] [NormedSpace Real V]
    [NormedAddCommGroup F] [NormedSpace Real F]
    (r : NNReal) (p0 : ParabolicPoint V) (u : Real → V → F)
    (j : Nat) (p : ParabolicPoint V)
    (hspace : ContDiff Real j
      (u (p0.time + (r : Real) ^ 2 * p.time))) :
    parabolicSpatialJet j (parabolicRescaleAt r p0 u) p =
      (r : Real) ^ j •
        parabolicSpatialJet j u (parabolicDilationAt r p0 p) := by
  unfold parabolicSpatialJet parabolicRescaleAt
  have htranslated : ContDiff Real j
      (fun x ↦ u (p0.time + (r : Real) ^ 2 * p.time) (p0.space + x)) :=
    hspace.comp (contDiff_const.add contDiff_id)
  have h := iteratedFDeriv_comp_const_smul (r : Real) htranslated
  simpa only [iteratedFDeriv_comp_add_left] using! congrFun h p.space

theorem parabolicTimeDerivative_rescaleAt
    {V F : Type*} [NormedAddCommGroup V] [NormedSpace Real V]
    [NormedAddCommGroup F] [NormedSpace Real F]
    (r : NNReal) (p0 : ParabolicPoint V) (u : Real → V → F)
    (p : ParabolicPoint V) :
    parabolicTimeDerivative (parabolicRescaleAt r p0 u) p =
      (r : Real) ^ 2 •
        parabolicTimeDerivative u (parabolicDilationAt r p0 p) := by
  unfold parabolicTimeDerivative parabolicRescaleAt
  let f : Real → F := fun t ↦
    u (p0.time + t) (p0.space + (r : Real) • p.space)
  have h := fderiv_comp_smul (f := f) (x := p.time) ((r : Real) ^ 2)
  have htranslate : fderiv Real f ((r : Real) ^ 2 * p.time) =
      fderiv Real
        (fun t ↦ u t (p0.space + (r : Real) • p.space))
        (p0.time + (r : Real) ^ 2 * p.time) := by
    simpa only [f] using! fderiv_comp_add_left
      (f := fun t ↦ u t (p0.space + (r : Real) • p.space))
      (x := (r : Real) ^ 2 * p.time) p0.time
  change fderiv Real (fun t ↦ f ((r : Real) ^ 2 * t)) p.time =
    (r : Real) ^ 2 • fderiv Real f ((r : Real) ^ 2 * p.time) at h
  rw [htranslate] at h
  simpa only [f, smul_apply, smul_eq_mul, mul_one] using!
    congrArg (fun L : Real →L[Real] F ↦ L 1) h

def parabolicC2HolderRescaleConst
    (r alpha C : NNReal) : NNReal :=
  (∑ j ∈ Finset.range 3, r ^ j * C) + r ^ 2 * C +
    C * r ^ (alpha : Real) * r ^ 2 +
      C * r ^ (alpha : Real) * r ^ 2

theorem eParabolicC2HolderGaugeOn_rescale_le
    {V F : Type*} [NormedAddCommGroup V] [NormedSpace Real V]
    [NormedAddCommGroup F] [NormedSpace Real F]
    (r alpha C : NNReal) (Q : Set (ParabolicPoint V))
    (u : Real → V → F)
    (hspace : ∀ p ∈ Q, ContDiff Real 2 (u p.time))
    (h : eParabolicC2HolderGaugeOn alpha Q u ≤ C) :
    eParabolicC2HolderGaugeOn alpha (parabolicPreimage r Q)
      (parabolicRescale r u) ≤
        parabolicC2HolderRescaleConst r alpha C := by
  let Cspatial : Nat → NNReal := fun j ↦ r ^ j * C
  have hspatial : ∀ j < 3, ∀ p ∈ parabolicPreimage r Q,
      ‖parabolicSpatialJet j (parabolicRescale r u) p‖ ≤ Cspatial j := by
    intro j hj p hp
    rw [parabolicSpatialJet_rescale r u j p
      ((hspace (parabolicDilation r p) hp).of_le (by
        exact_mod_cast Nat.le_of_lt_succ hj))]
    calc
      ‖(r : Real) ^ j • parabolicSpatialJet j u (parabolicDilation r p)‖ =
          (r : Real) ^ j *
            ‖parabolicSpatialJet j u (parabolicDilation r p)‖ := by
        rw [norm_smul, Real.norm_of_nonneg (pow_nonneg r.coe_nonneg j)]
      _ ≤ (r : Real) ^ j * C :=
        mul_le_mul_of_nonneg_left
          (parabolicSpatialJet_norm_le h (by omega) hp)
          (pow_nonneg r.coe_nonneg j)
      _ = (Cspatial j : Real) := by
        simp only [Cspatial, NNReal.coe_mul, NNReal.coe_pow]
  have htime : ∀ p ∈ parabolicPreimage r Q,
      ‖parabolicTimeDerivative (parabolicRescale r u) p‖ ≤
        ((r ^ 2 * C : NNReal) : Real) := by
    intro p hp
    rw [parabolicTimeDerivative_rescale r u p]
    calc
      ‖(r : Real) ^ 2 • parabolicTimeDerivative u (parabolicDilation r p)‖ =
          (r : Real) ^ 2 *
            ‖parabolicTimeDerivative u (parabolicDilation r p)‖ := by
        rw [norm_smul, Real.norm_of_nonneg (sq_nonneg (r : Real))]
      _ ≤ (r : Real) ^ 2 * C :=
        mul_le_mul_of_nonneg_left
          (parabolicTimeDerivative_norm_le h hp) (sq_nonneg (r : Real))
      _ = (r ^ 2 * C : NNReal) := by
        simp only [NNReal.coe_mul, NNReal.coe_pow]
  have hspatialHolder : HolderWith
      (C * r ^ (alpha : Real) * r ^ 2) alpha
      ((parabolicPreimage r Q).domRestrict
        (parabolicSpatialJet 2 (parabolicRescale r u))) := by
    have hadapt := parabolicHolder_dilation r
      (parabolicSpatialJet_holderWith_restrict h)
    have hscaled := hadapt.smul ((r : Real) ^ 2)
    have hrnorm : ‖(r : Real) ^ 2‖₊ = r ^ 2 := by
      ext
      simp only [coe_nnnorm, Real.norm_of_nonneg (sq_nonneg (r : Real)),
        NNReal.coe_pow]
    have hfun : (parabolicPreimage r Q).domRestrict
        (parabolicSpatialJet 2 (parabolicRescale r u)) =
        (r : Real) ^ 2 • (parabolicPreimage r Q).domRestrict
          (parabolicSpatialJet 2 u ∘ parabolicDilation r) := by
      funext p
      simp only [Pi.smul_apply, Function.comp_apply, Set.domRestrict_apply]
      exact (parabolicSpatialJet_rescale r u 2 p.1
        ((hspace (parabolicDilation r p.1) p.2).of_le le_rfl))
    rw [hfun]
    simpa only [hrnorm] using! hscaled
  have htimeHolder : HolderWith
      (C * r ^ (alpha : Real) * r ^ 2) alpha
      ((parabolicPreimage r Q).domRestrict
        (parabolicTimeDerivative (parabolicRescale r u))) := by
    have hadapt := parabolicHolder_dilation r
      (parabolicTimeDerivative_holderWith_restrict h)
    have hscaled := hadapt.smul ((r : Real) ^ 2)
    have hrnorm : ‖(r : Real) ^ 2‖₊ = r ^ 2 := by
      ext
      simp only [coe_nnnorm, Real.norm_of_nonneg (sq_nonneg (r : Real)),
        NNReal.coe_pow]
    have hfun : (parabolicPreimage r Q).domRestrict
        (parabolicTimeDerivative (parabolicRescale r u)) =
        (r : Real) ^ 2 • (parabolicPreimage r Q).domRestrict
          (parabolicTimeDerivative u ∘ parabolicDilation r) := by
      funext p
      simp only [Pi.smul_apply, Function.comp_apply, Set.domRestrict_apply]
      exact parabolicTimeDerivative_rescale r u p.1
    rw [hfun]
    simpa only [hrnorm] using! hscaled
  have hresult := eParabolicC2HolderGaugeOn_le Cspatial (r ^ 2 * C)
    (C * r ^ (alpha : Real) * r ^ 2)
    (C * r ^ (alpha : Real) * r ^ 2)
    hspatial htime hspatialHolder htimeHolder
  unfold parabolicC2HolderRescaleConst
  simpa only [Cspatial] using! hresult

theorem eParabolicC2HolderGaugeOn_rescaleAt_le
    {V F : Type*} [NormedAddCommGroup V] [NormedSpace Real V]
    [NormedAddCommGroup F] [NormedSpace Real F]
    (r alpha C : NNReal) (p0 : ParabolicPoint V)
    (Q : Set (ParabolicPoint V))
    (u : Real → V → F)
    (hspace : ∀ p ∈ Q, ContDiff Real 2 (u p.time))
    (h : eParabolicC2HolderGaugeOn alpha Q u ≤ C) :
    eParabolicC2HolderGaugeOn alpha (parabolicPreimageAt r p0 Q)
      (parabolicRescaleAt r p0 u) ≤
        parabolicC2HolderRescaleConst r alpha C := by
  let Cspatial : Nat → NNReal := fun j ↦ r ^ j * C
  have hspatial : ∀ j < 3, ∀ p ∈ parabolicPreimageAt r p0 Q,
      ‖parabolicSpatialJet j (parabolicRescaleAt r p0 u) p‖ ≤
        Cspatial j := by
    intro j hj p hp
    rw [parabolicSpatialJet_rescaleAt r p0 u j p
      ((hspace (parabolicDilationAt r p0 p) hp).of_le
        (by exact_mod_cast Nat.le_of_lt_succ hj))]
    calc
      ‖(r : Real) ^ j • parabolicSpatialJet j u
          (parabolicDilationAt r p0 p)‖ =
          (r : Real) ^ j *
            ‖parabolicSpatialJet j u (parabolicDilationAt r p0 p)‖ := by
        rw [norm_smul, Real.norm_of_nonneg (pow_nonneg r.coe_nonneg j)]
      _ ≤ (r : Real) ^ j * C :=
        mul_le_mul_of_nonneg_left
          (parabolicSpatialJet_norm_le h (by omega) hp)
          (pow_nonneg r.coe_nonneg j)
      _ = (Cspatial j : Real) := by
        simp only [Cspatial, NNReal.coe_mul, NNReal.coe_pow]
  have htime : ∀ p ∈ parabolicPreimageAt r p0 Q,
      ‖parabolicTimeDerivative (parabolicRescaleAt r p0 u) p‖ ≤
        ((r ^ 2 * C : NNReal) : Real) := by
    intro p hp
    rw [parabolicTimeDerivative_rescaleAt r p0 u p]
    calc
      ‖(r : Real) ^ 2 • parabolicTimeDerivative u
          (parabolicDilationAt r p0 p)‖ =
          (r : Real) ^ 2 *
            ‖parabolicTimeDerivative u (parabolicDilationAt r p0 p)‖ := by
        rw [norm_smul, Real.norm_of_nonneg (sq_nonneg (r : Real))]
      _ ≤ (r : Real) ^ 2 * C :=
        mul_le_mul_of_nonneg_left
          (parabolicTimeDerivative_norm_le h hp) (sq_nonneg (r : Real))
      _ = (r ^ 2 * C : NNReal) := by
        simp only [NNReal.coe_mul, NNReal.coe_pow]
  have hspatialHolder : HolderWith
      (C * r ^ (alpha : Real) * r ^ 2) alpha
      ((parabolicPreimageAt r p0 Q).domRestrict
        (parabolicSpatialJet 2 (parabolicRescaleAt r p0 u))) := by
    have hadapt := parabolicHolder_dilationAt r p0
      (parabolicSpatialJet_holderWith_restrict h)
    have hscaled := hadapt.smul ((r : Real) ^ 2)
    have hrnorm : ‖(r : Real) ^ 2‖₊ = r ^ 2 := by
      ext
      simp only [coe_nnnorm, Real.norm_of_nonneg (sq_nonneg (r : Real)),
        NNReal.coe_pow]
    have hfun : (parabolicPreimageAt r p0 Q).domRestrict
        (parabolicSpatialJet 2 (parabolicRescaleAt r p0 u)) =
        (r : Real) ^ 2 • (parabolicPreimageAt r p0 Q).domRestrict
          (parabolicSpatialJet 2 u ∘ parabolicDilationAt r p0) := by
      funext p
      simp only [Pi.smul_apply, Function.comp_apply, Set.domRestrict_apply]
      exact parabolicSpatialJet_rescaleAt r p0 u 2 p.1
        ((hspace (parabolicDilationAt r p0 p.1) p.2).of_le le_rfl)
    rw [hfun]
    simpa only [hrnorm] using! hscaled
  have htimeHolder : HolderWith
      (C * r ^ (alpha : Real) * r ^ 2) alpha
      ((parabolicPreimageAt r p0 Q).domRestrict
        (parabolicTimeDerivative (parabolicRescaleAt r p0 u))) := by
    have hadapt := parabolicHolder_dilationAt r p0
      (parabolicTimeDerivative_holderWith_restrict h)
    have hscaled := hadapt.smul ((r : Real) ^ 2)
    have hrnorm : ‖(r : Real) ^ 2‖₊ = r ^ 2 := by
      ext
      simp only [coe_nnnorm, Real.norm_of_nonneg (sq_nonneg (r : Real)),
        NNReal.coe_pow]
    have hfun : (parabolicPreimageAt r p0 Q).domRestrict
        (parabolicTimeDerivative (parabolicRescaleAt r p0 u)) =
        (r : Real) ^ 2 • (parabolicPreimageAt r p0 Q).domRestrict
          (parabolicTimeDerivative u ∘ parabolicDilationAt r p0) := by
      funext p
      simp only [Pi.smul_apply, Function.comp_apply, Set.domRestrict_apply]
      exact parabolicTimeDerivative_rescaleAt r p0 u p.1
    rw [hfun]
    simpa only [hrnorm] using! hscaled
  have hresult := eParabolicC2HolderGaugeOn_le Cspatial (r ^ 2 * C)
    (C * r ^ (alpha : Real) * r ^ 2)
    (C * r ^ (alpha : Real) * r ^ 2)
    hspatial htime hspatialHolder htimeHolder
  unfold parabolicC2HolderRescaleConst
  simpa only [Cspatial] using! hresult

theorem eParabolicC2HolderGaugeOn_le_of_rescaleAt
    {V F : Type*} [NormedAddCommGroup V] [NormedSpace Real V]
    [NormedAddCommGroup F] [NormedSpace Real F]
    (r alpha C : NNReal) (hr : 0 < r) (p0 : ParabolicPoint V)
    (Q : Set (ParabolicPoint V)) (u : Real → V → F)
    (hspace : ∀ p ∈ Q, ContDiff Real 2 (u p.time))
    (h : eParabolicC2HolderGaugeOn alpha (parabolicPreimageAt r p0 Q)
      (parabolicRescaleAt r p0 u) ≤ C) :
    eParabolicC2HolderGaugeOn alpha Q u ≤
      parabolicC2HolderRescaleConst r⁻¹ alpha C := by
  have hscaled : ∀ p ∈ parabolicPreimageAt r p0 Q,
      ContDiff Real 2 (parabolicRescaleAt r p0 u p.time) := by
    intro p hp
    exact contDiff_parabolicRescaleAt_space r p0 u p.time
      (hspace (parabolicDilationAt r p0 p) hp)
  have hresult := eParabolicC2HolderGaugeOn_rescaleAt_le r⁻¹ alpha C
    (parabolicInverseDilationAt r p0 (parabolicPoint 0 0))
    (parabolicPreimageAt r p0 Q) (parabolicRescaleAt r p0 u) hscaled h
  rw [parabolicPreimageAt_inverse_preimageAt r hr p0 Q,
    parabolicRescaleAt_inverse_rescaleAt r hr p0 u] at hresult
  exact hresult

theorem eParabolicC2HolderGaugeOn_parabolicCylinder_Ioo_le_of_timeTranslate
    {V F : Type*} [NormedAddCommGroup V] [NormedSpace Real V]
    [NormedAddCommGroup F] [NormedSpace Real F]
    (tau a b : Real) (Omega : Set V) (alpha C : NNReal)
    (u : Real → V → F)
    (hspace : ∀ p ∈ parabolicCylinder (Set.Ioo (a + tau) (b + tau)) Omega,
      ContDiff Real 2 (u p.time))
    (h : eParabolicC2HolderGaugeOn alpha
      (parabolicCylinder (Set.Ioo a b) Omega)
      (parabolicRescaleAt 1 (parabolicPoint tau 0) u) ≤ C) :
    eParabolicC2HolderGaugeOn alpha
        (parabolicCylinder (Set.Ioo (a + tau) (b + tau)) Omega) u ≤
      parabolicC2HolderRescaleConst 1 alpha C := by
  have hinput : eParabolicC2HolderGaugeOn alpha
      (parabolicPreimageAt 1 (parabolicPoint tau 0)
        (parabolicCylinder (Set.Ioo (a + tau) (b + tau)) Omega))
      (parabolicRescaleAt 1 (parabolicPoint tau 0) u) ≤ C := by
    rw [parabolicPreimageAt_one_time_parabolicCylinder_Ioo]
    exact h
  have hresult := eParabolicC2HolderGaugeOn_le_of_rescaleAt 1 alpha C
    (by norm_num) (parabolicPoint tau 0)
    (parabolicCylinder (Set.Ioo (a + tau) (b + tau)) Omega) u hspace hinput
  simpa only [inv_one] using! hresult

theorem eParabolicC2HolderGaugeOn_scaledBall_le_of_rescaleAt
    {V F : Type*} [NormedAddCommGroup V] [NormedSpace Real V]
    [NormedAddCommGroup F] [NormedSpace Real F]
    (r alpha C : NNReal) (hr : 0 < r) (p0 : ParabolicPoint V)
    (R : Real) (u : Real → V → F)
    (hspace : ∀ p ∈ Metric.ball p0 ((r : Real) * R),
      ContDiff Real 2 (u p.time))
    (h : eParabolicC2HolderGaugeOn alpha
      (Metric.ball (parabolicPoint 0 0) R)
      (parabolicRescaleAt r p0 u) ≤ C) :
    eParabolicC2HolderGaugeOn alpha (Metric.ball p0 ((r : Real) * R)) u ≤
      parabolicC2HolderRescaleConst r⁻¹ alpha C := by
  have hscaled : ∀ p ∈ Metric.ball (parabolicPoint (V := V) 0 0) R,
      ContDiff Real 2 (parabolicRescaleAt r p0 u p.time) := by
    intro p hp
    exact contDiff_parabolicRescaleAt_space r p0 u p.time
      (hspace (parabolicDilationAt r p0 p)
        (parabolicDilationAt_mapsTo_ball r hr R p0 hp))
  have hresult := eParabolicC2HolderGaugeOn_rescaleAt_le r⁻¹ alpha C
    (parabolicInverseDilationAt r p0 (parabolicPoint 0 0))
    (Metric.ball (parabolicPoint 0 0) R)
    (parabolicRescaleAt r p0 u) hscaled h
  rw [parabolicPreimageAt_inverse_ball r hr p0 R,
    parabolicRescaleAt_inverse_rescaleAt r hr p0 u] at hresult
  exact hresult

theorem eParabolicC2HolderGaugeOn_ball_le_of_rescaleAt
    {V F : Type*} [NormedAddCommGroup V] [NormedSpace Real V]
    [NormedAddCommGroup F] [NormedSpace Real F]
    (r alpha C : NNReal) (hr : 0 < r) (p0 : ParabolicPoint V)
    (u : Real → V → F)
    (hspace : ∀ p ∈ Metric.ball p0 r, ContDiff Real 2 (u p.time))
    (h : eParabolicC2HolderGaugeOn alpha
      (Metric.ball (parabolicPoint 0 0) 1)
      (parabolicRescaleAt r p0 u) ≤ C) :
    eParabolicC2HolderGaugeOn alpha (Metric.ball p0 r) u ≤
      parabolicC2HolderRescaleConst r⁻¹ alpha C := by
  have hspace' : ∀ p ∈ Metric.ball p0 ((r : Real) * 1),
      ContDiff Real 2 (u p.time) := by
    simpa only [mul_one] using! hspace
  simpa using! eParabolicC2HolderGaugeOn_scaledBall_le_of_rescaleAt
    r alpha C hr p0 1 u hspace' h

def parabolicLinearMap {V W : Type*} [NormedAddCommGroup V]
    [NormedSpace Real V] [NormedAddCommGroup W] [NormedSpace Real W]
    (L : V →L[Real] W) (p : ParabolicPoint V) : ParabolicPoint W :=
  parabolicPoint p.time (L p.space)

@[simp]
theorem parabolicLinearMap_time {V W : Type*} [NormedAddCommGroup V]
    [NormedSpace Real V] [NormedAddCommGroup W] [NormedSpace Real W]
    (L : V →L[Real] W) (p : ParabolicPoint V) :
    (parabolicLinearMap L p).time = p.time := rfl

@[simp]
theorem parabolicLinearMap_space {V W : Type*} [NormedAddCommGroup V]
    [NormedSpace Real V] [NormedAddCommGroup W] [NormedSpace Real W]
    (L : V →L[Real] W) (p : ParabolicPoint V) :
    (parabolicLinearMap L p).space = L p.space := rfl

theorem dist_parabolicLinearMap_le {V W : Type*} [NormedAddCommGroup V]
    [NormedSpace Real V] [NormedAddCommGroup W] [NormedSpace Real W]
    (L : V →L[Real] W) (p q : ParabolicPoint V) :
    dist (parabolicLinearMap L p) (parabolicLinearMap L q) ≤
      max 1 ‖L‖ * dist p q := by
  rcases p with ⟨⟨t⟩, x⟩
  rcases q with ⟨⟨s⟩, y⟩
  change dist (parabolicPoint t (L x)) (parabolicPoint s (L y)) ≤
    max 1 ‖L‖ * dist (parabolicPoint t x) (parabolicPoint s y)
  rw [dist_parabolicPoint, dist_parabolicPoint]
  let D : Real := max (|t - s| ^ (1 / 2 : Real)) (dist x y)
  have hD0 : 0 ≤ D :=
    (Real.rpow_nonneg (abs_nonneg _) _).trans (le_max_left _ _)
  have htime : |t - s| ^ (1 / 2 : Real) ≤ max 1 ‖L‖ * D := by
    calc
      |t - s| ^ (1 / 2 : Real) ≤ D := le_max_left _ _
      _ = 1 * D := by rw [one_mul]
      _ ≤ max 1 ‖L‖ * D :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hD0
  have hspace : dist (L x) (L y) ≤ max 1 ‖L‖ * D := by
    calc
      dist (L x) (L y) = ‖L (x - y)‖ := by
        rw [dist_eq_norm, map_sub]
      _ ≤ ‖L‖ * ‖x - y‖ := L.le_opNorm (x - y)
      _ = ‖L‖ * dist x y := by rw [dist_eq_norm]
      _ ≤ max 1 ‖L‖ * D :=
        mul_le_mul (le_max_right _ _) (le_max_right _ _)
          (dist_nonneg) (by positivity)
  exact max_le htime hspace

theorem lipschitzWith_parabolicLinearMap
    {V W : Type*} [NormedAddCommGroup V] [NormedSpace Real V]
    [NormedAddCommGroup W] [NormedSpace Real W]
    (L : V →L[Real] W) :
    LipschitzWith (max 1 ‖L‖₊) (parabolicLinearMap L) := by
  apply LipschitzWith.of_dist_le_mul
  intro p q
  simpa only [NNReal.coe_max, NNReal.coe_one, coe_nnnorm] using
    dist_parabolicLinearMap_le L p q

def parabolicLinearPreimage {V W : Type*} [NormedAddCommGroup V]
    [NormedSpace Real V] [NormedAddCommGroup W] [NormedSpace Real W]
    (L : V →L[Real] W) (Q : Set (ParabolicPoint W)) : Set (ParabolicPoint V) :=
  parabolicLinearMap L ⁻¹' Q

@[simp]
theorem parabolicLinearPreimage_cylinder_univ
    {V W : Type*} [NormedAddCommGroup V] [NormedSpace Real V]
    [NormedAddCommGroup W] [NormedSpace Real W]
    (L : V →L[Real] W) (J : Set Real) :
    parabolicLinearPreimage L (parabolicCylinder J Set.univ) =
      parabolicCylinder J Set.univ := by
  ext p
  simp [parabolicLinearPreimage, parabolicCylinder]

theorem parabolicHolder_linearMap
    {V W F : Type*} [NormedAddCommGroup V] [NormedSpace Real V]
    [NormedAddCommGroup W] [NormedSpace Real W]
    [MetricSpace F] {alpha C : NNReal} {Q : Set (ParabolicPoint V)}
    {f : ParabolicPoint V → F} (L : W →L[Real] V)
    (hf : HolderWith C alpha (Q.domRestrict f)) :
    HolderWith (C * (max 1 ‖L‖₊) ^ (alpha : Real)) alpha
      ((parabolicLinearPreimage L Q).domRestrict
        (f ∘ parabolicLinearMap L)) := by
  let g : parabolicLinearPreimage L Q → Q := fun p =>
    ⟨parabolicLinearMap L p.1, p.2⟩
  have hg : LipschitzWith (max 1 ‖L‖₊) g :=
    ((lipschitzWith_parabolicLinearMap L).restrict
      (parabolicLinearPreimage L Q)).subtype_mk fun p => p.2
  have hcomp := hf.comp hg.holderWith
  simpa only [g, Function.comp_apply, Set.domRestrict_apply, mul_one] using! hcomp

theorem parabolicSpatialJet_linearEquiv
    {V W F : Type*} [NormedAddCommGroup V] [NormedSpace Real V]
    [NormedAddCommGroup W] [NormedSpace Real W]
    [NormedAddCommGroup F] [NormedSpace Real F]
    (L : W ≃L[Real] V) (u : Real → V → F) (j : Nat)
    (p : ParabolicPoint W) :
    parabolicSpatialJet j (fun t x => u t (L x)) p =
      (parabolicSpatialJet j u
        (parabolicLinearMap (L : W →L[Real] V) p)).compContinuousLinearMap
          (fun _ => (L : W →L[Real] V)) := by
  unfold parabolicSpatialJet
  simp only [parabolicLinearMap_time, parabolicLinearMap_space]
  have h := L.iteratedFDerivWithin_comp_right (u p.time)
    uniqueDiffOn_univ (mem_univ (L p.space)) j
  simpa only [preimage_univ, iteratedFDerivWithin_univ,
    Function.comp_apply] using! h

theorem parabolicTimeDerivative_linearEquiv
    {V W F : Type*} [NormedAddCommGroup V] [NormedSpace Real V]
    [NormedAddCommGroup W] [NormedSpace Real W]
    [NormedAddCommGroup F] [NormedSpace Real F]
    (L : W ≃L[Real] V) (u : Real → V → F) (p : ParabolicPoint W) :
    parabolicTimeDerivative (fun t x => u t (L x)) p =
      parabolicTimeDerivative u
        (parabolicLinearMap (L : W →L[Real] V) p) := by
  rfl

theorem lipschitzWith_compContinuousLinearMapL
    {V F : Type*} [NormedAddCommGroup V] [NormedSpace Real V]
    [NormedAddCommGroup F] [NormedSpace Real F]
    (j : Nat) (L : V →L[Real] V) :
    LipschitzWith (∏ _ : Fin j, ‖L‖₊)
      (ContinuousMultilinearMap.compContinuousLinearMapL
        (F := F) (fun _ : Fin j => L)) := by
  apply LipschitzWith.of_dist_le_mul
  intro B C
  rw [dist_eq_norm, ← map_sub]
  simpa only [dist_eq_norm, NNReal.coe_prod, coe_nnnorm, mul_comm,
    ContinuousMultilinearMap.compContinuousLinearMapL_apply] using
    ContinuousMultilinearMap.norm_compContinuousLinearMap_le
      (B - C) (fun _ : Fin j => L)

def contDiffHolderLinearEquivConst
    {V : Type*} [NormedAddCommGroup V] [NormedSpace Real V]
    (L : V ≃L[Real] V) (alpha C : NNReal) : NNReal :=
  let R := max 1 ‖(L.symm : V →L[Real] V)‖₊
  C + R * C + R ^ 2 * C + R ^ 2 * (C * R ^ (alpha : Real))

theorem eContDiffHolderGaugeOn_linearEquiv_le
    {V F : Type*} [NormedAddCommGroup V] [NormedSpace Real V]
    [NormedAddCommGroup F] [NormedSpace Real F]
    (L : V ≃L[Real] V) (alpha C : NNReal) (u : V → F)
    (h : eContDiffHolderGaugeOn 2 alpha Set.univ (fun x ↦ u (L x)) ≤ C) :
    eContDiffHolderGaugeOn 2 alpha Set.univ u ≤
      contDiffHolderLinearEquivConst L alpha C := by
  let v : V → F := fun x ↦ u (L x)
  let R : NNReal := max 1 ‖(L.symm : V →L[Real] V)‖₊
  let Cspatial : Nat → NNReal := fun j ↦
    match j with
    | 0 => C
    | 1 => R * C
    | _ => R ^ 2 * C
  have h' : eContDiffHolderGaugeOn 2 alpha Set.univ v ≤ C := h
  have hR : ‖(L.symm : V →L[Real] V)‖₊ ≤ R := le_max_right _ _
  have hspatial : ∀ j ≤ 2, ∀ x ∈ (Set.univ : Set V),
      ‖iteratedFDeriv Real j u x‖ ≤ Cspatial j := by
    intro j hj x hx
    let q := L.symm x
    have heq : iteratedFDeriv Real j u x =
        (iteratedFDeriv Real j v q).compContinuousLinearMap
          (fun _ ↦ (L.symm : V →L[Real] V)) := by
      have hlin := L.symm.iteratedFDerivWithin_comp_right v
        uniqueDiffOn_univ (mem_univ (L.symm x)) j
      have hfun : v ∘ L.symm = u := by
        funext y
        simp only [v, Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply]
      rw [hfun] at hlin
      simpa only [v, q, preimage_univ, iteratedFDerivWithin_univ,
        Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply] using! hlin
    rw [heq]
    have hnorm := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
      (iteratedFDeriv Real j v q)
      (fun _ : Fin j ↦ (L.symm : V →L[Real] V))
    have hadapt := spatialJet_norm_le h' hj (Set.mem_univ q)
    interval_cases j
    · calc
        ‖(iteratedFDeriv Real 0 v q).compContinuousLinearMap
            (fun _ ↦ (L.symm : V →L[Real] V))‖ ≤
            ‖iteratedFDeriv Real 0 v q‖ * 1 := by
          simpa only [Finset.prod_fin_eq_prod_range,
            Finset.prod_range_zero] using! hnorm
        _ = ‖iteratedFDeriv Real 0 v q‖ := mul_one _
        _ ≤ (Cspatial 0 : Real) := by simpa only [Cspatial] using! hadapt
    · calc
        ‖(iteratedFDeriv Real 1 v q).compContinuousLinearMap
            (fun _ ↦ (L.symm : V →L[Real] V))‖ ≤
            ‖iteratedFDeriv Real 1 v q‖ *
              ‖(L.symm : V →L[Real] V)‖ := by
          simpa only [Fin.prod_univ_one] using! hnorm
        _ ≤ C * (R : Real) := by
          exact mul_le_mul hadapt (by exact_mod_cast hR)
            (norm_nonneg _) C.coe_nonneg
        _ = (Cspatial 1 : Real) := by
          simp only [Cspatial, NNReal.coe_mul]
          ring
    · calc
        ‖(iteratedFDeriv Real 2 v q).compContinuousLinearMap
            (fun _ ↦ (L.symm : V →L[Real] V))‖ ≤
            ‖iteratedFDeriv Real 2 v q‖ *
              (‖(L.symm : V →L[Real] V)‖ *
                ‖(L.symm : V →L[Real] V)‖) := by
          simpa only [Fin.prod_univ_two] using! hnorm
        _ ≤ C * ((R : Real) * R) := by
          apply mul_le_mul hadapt
          · exact mul_le_mul (by exact_mod_cast hR) (by exact_mod_cast hR)
              (norm_nonneg _) R.coe_nonneg
          · positivity
          · exact C.coe_nonneg
        _ = (Cspatial 2 : Real) := by
          simp only [Cspatial, NNReal.coe_mul, NNReal.coe_pow]
          ring
  have hholder : HolderWith (R ^ 2 * (C * R ^ (alpha : Real))) alpha
      ((Set.univ : Set V).domRestrict (iteratedFDeriv Real 2 u)) := by
    have hadapt := topSpatialJet_holderWith_restrict h'
    have hadaptGlobal : HolderWith C alpha (iteratedFDeriv Real 2 v) :=
      holderOnWith_univ.mp (HolderWith.restrict_iff.mp hadapt)
    have hdomain : HolderWith (C * R ^ (alpha : Real)) alpha
        ((Set.univ : Set V).domRestrict
          (iteratedFDeriv Real 2 v ∘ L.symm)) := by
      have hraw := hadaptGlobal.comp L.symm.lipschitzWith.holderWith
      have hraw' : HolderWith
          (C * ‖(L.symm : V →L[Real] V)‖₊ ^ (alpha : Real)) alpha
          (iteratedFDeriv Real 2 v ∘ L.symm) := by
        simpa only [mul_one] using! hraw
      have hweak : HolderWith (C * R ^ (alpha : Real)) alpha
          (iteratedFDeriv Real 2 v ∘ L.symm) :=
        hraw'.mono (by gcongr)
      have hrestrict := (hweak.holderOnWith (Set.univ : Set V)).holderWith
      simpa only [Function.comp_apply, Set.domRestrict_apply, mul_one] using! hrestrict
    let P := ContinuousMultilinearMap.compContinuousLinearMapL
      (F := F) (fun _ : Fin 2 ↦ (L.symm : V →L[Real] V))
    have hP0 := lipschitzWith_compContinuousLinearMapL
      (F := F) 2 (L.symm : V →L[Real] V)
    have hprod : (∏ _ : Fin 2, ‖(L.symm : V →L[Real] V)‖₊) ≤ R ^ 2 := by
      simpa only [Fin.prod_univ_two, pow_two] using!
        mul_le_mul hR hR (by positivity) (by positivity)
    have hP : LipschitzWith (R ^ 2) P := hP0.weaken hprod
    have hcomp := hP.holderWith.comp hdomain
    have hcomp' : HolderWith (R ^ 2 * (C * R ^ (alpha : Real))) alpha
        (P ∘ (Set.univ : Set V).domRestrict
          (iteratedFDeriv Real 2 v ∘ L.symm)) := by
      simpa only [NNReal.coe_one, NNReal.rpow_one, one_mul] using! hcomp
    have hfun : (Set.univ : Set V).domRestrict (iteratedFDeriv Real 2 u) =
        P ∘ (Set.univ : Set V).domRestrict
          (iteratedFDeriv Real 2 v ∘ L.symm) := by
      funext x
      have hlin := L.symm.iteratedFDerivWithin_comp_right v
        uniqueDiffOn_univ (mem_univ (L.symm x.1)) 2
      have hv : v ∘ L.symm = u := by
        funext y
        simp only [v, Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply]
      rw [hv] at hlin
      simpa only [P, v, Function.comp_apply, Set.domRestrict_apply,
        preimage_univ, iteratedFDerivWithin_univ,
        ContinuousLinearEquiv.apply_symm_apply] using! hlin
    rw [hfun]
    exact hcomp'
  have hresult := eContDiffHolderGaugeOn_le Cspatial
    (R ^ 2 * (C * R ^ (alpha : Real))) hspatial hholder
  unfold contDiffHolderLinearEquivConst
  simpa only [R, Cspatial, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_pow,
    NNReal.coe_rpow] using! hresult

def parabolicC2HolderLinearEquivConst
    {V : Type*} [NormedAddCommGroup V] [NormedSpace Real V]
    (L : V ≃L[Real] V) (alpha C : NNReal) : NNReal :=
  let R := max 1 ‖(L.symm : V →L[Real] V)‖₊
  C + R * C + R ^ 2 * C + C +
    R ^ 2 * (C * R ^ (alpha : Real)) + C * R ^ (alpha : Real)

theorem parabolicC2HolderLinearEquivConst_add
    {V : Type*} [NormedAddCommGroup V] [NormedSpace Real V]
    (L : V ≃L[Real] V) (alpha C₁ C₂ : NNReal) :
    parabolicC2HolderLinearEquivConst L alpha (C₁ + C₂) =
      parabolicC2HolderLinearEquivConst L alpha C₁ +
        parabolicC2HolderLinearEquivConst L alpha C₂ := by
  unfold parabolicC2HolderLinearEquivConst
  ring

theorem parabolicC2HolderLinearEquivConst_nnreal_mul
    {V : Type*} [NormedAddCommGroup V] [NormedSpace Real V]
    (L : V ≃L[Real] V) (alpha c C : NNReal) :
    parabolicC2HolderLinearEquivConst L alpha (c * C) =
      c * parabolicC2HolderLinearEquivConst L alpha C := by
  unfold parabolicC2HolderLinearEquivConst
  ring

theorem eParabolicC2HolderGaugeOn_linearEquiv_le
    {V F : Type*} [NormedAddCommGroup V] [NormedSpace Real V]
    [NormedAddCommGroup F] [NormedSpace Real F]
    (L : V ≃L[Real] V) (alpha C : NNReal) (J : Set Real)
    (u : Real → V → F)
    (h : eParabolicC2HolderGaugeOn alpha
      (parabolicCylinder J Set.univ) (fun t x => u t (L x)) ≤ C) :
    eParabolicC2HolderGaugeOn alpha (parabolicCylinder J Set.univ) u ≤
      parabolicC2HolderLinearEquivConst L alpha C := by
  let Q : Set (ParabolicPoint V) := parabolicCylinder J Set.univ
  let v : Real → V → F := fun t x => u t (L x)
  let R : NNReal := max 1 ‖(L.symm : V →L[Real] V)‖₊
  let Cspatial : Nat → NNReal := fun j =>
    match j with
    | 0 => C
    | 1 => R * C
    | _ => R ^ 2 * C
  have h' : eParabolicC2HolderGaugeOn alpha Q v ≤ C := h
  have hR : ‖(L.symm : V →L[Real] V)‖₊ ≤ R := by
    exact le_max_right _ _
  have hspatial : ∀ j < 3, ∀ p ∈ Q,
      ‖parabolicSpatialJet j u p‖ ≤ Cspatial j := by
    intro j hj p hp
    let q := parabolicLinearMap (L.symm : V →L[Real] V) p
    have hq : q ∈ Q := by
      simpa only [q, Q, parabolicCylinder, parabolicLinearMap_time,
        parabolicLinearMap_space, mem_ofPred_eq, mem_univ, and_true] using! hp
    have heq : parabolicSpatialJet j u p =
        (parabolicSpatialJet j v q).compContinuousLinearMap
          (fun _ => (L.symm : V →L[Real] V)) := by
      have hlin := parabolicSpatialJet_linearEquiv L.symm v j p
      simpa only [v, q, ContinuousLinearEquiv.apply_symm_apply] using! hlin
    rw [heq]
    have hnorm := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
      (parabolicSpatialJet j v q)
      (fun _ : Fin j => (L.symm : V →L[Real] V))
    have hadapt := parabolicSpatialJet_norm_le h' (Nat.le_of_lt_succ hj) hq
    interval_cases j
    · calc
        ‖(parabolicSpatialJet 0 v q).compContinuousLinearMap
            (fun _ => (L.symm : V →L[Real] V))‖ ≤
            ‖parabolicSpatialJet 0 v q‖ * 1 := by
          simpa only [Finset.prod_fin_eq_prod_range,
            Finset.prod_range_zero] using! hnorm
        _ = ‖parabolicSpatialJet 0 v q‖ := mul_one _
        _ ≤ (Cspatial 0 : Real) := by
          simpa only [Cspatial] using! hadapt
    · calc
        ‖(parabolicSpatialJet 1 v q).compContinuousLinearMap
            (fun _ => (L.symm : V →L[Real] V))‖ ≤
            ‖parabolicSpatialJet 1 v q‖ *
              ‖(L.symm : V →L[Real] V)‖ := by
          simpa only [Fin.prod_univ_one] using! hnorm
        _ ≤ C * (R : Real) := by
          exact mul_le_mul hadapt (by exact_mod_cast hR)
            (norm_nonneg _) C.coe_nonneg
        _ = (Cspatial 1 : Real) := by
          simp only [Cspatial, NNReal.coe_mul]
          ring
    · calc
        ‖(parabolicSpatialJet 2 v q).compContinuousLinearMap
            (fun _ => (L.symm : V →L[Real] V))‖ ≤
            ‖parabolicSpatialJet 2 v q‖ *
              (‖(L.symm : V →L[Real] V)‖ *
                ‖(L.symm : V →L[Real] V)‖) := by
          simpa only [Fin.prod_univ_two] using! hnorm
        _ ≤ C * ((R : Real) * R) := by
          apply mul_le_mul hadapt
          · exact mul_le_mul (by exact_mod_cast hR) (by exact_mod_cast hR)
              (norm_nonneg _) R.coe_nonneg
          · positivity
          · exact C.coe_nonneg
        _ = (Cspatial 2 : Real) := by
          simp only [Cspatial, NNReal.coe_mul, NNReal.coe_pow]
          ring
  have htime : ∀ p ∈ Q, ‖parabolicTimeDerivative u p‖ ≤ C := by
    intro p hp
    let q := parabolicLinearMap (L.symm : V →L[Real] V) p
    have hq : q ∈ Q := by
      simpa only [q, Q, parabolicCylinder, parabolicLinearMap_time,
        parabolicLinearMap_space, mem_ofPred_eq, mem_univ, and_true] using! hp
    have heq := parabolicTimeDerivative_linearEquiv L.symm v p
    have heq' : parabolicTimeDerivative u p =
        parabolicTimeDerivative v q := by
      simpa only [v, q, ContinuousLinearEquiv.apply_symm_apply] using! heq
    rw [heq']
    exact parabolicTimeDerivative_norm_le h' hq
  have hspatialHolder : HolderWith
      (R ^ 2 * (C * R ^ (alpha : Real))) alpha
      (Q.domRestrict (parabolicSpatialJet 2 u)) := by
    have hadapt := parabolicSpatialJet_holderWith_restrict h'
    have hdomain : HolderWith (C * R ^ (alpha : Real)) alpha
        (Q.domRestrict (parabolicSpatialJet 2 v ∘
          parabolicLinearMap (L.symm : V →L[Real] V))) := by
      have hraw := parabolicHolder_linearMap
        (L.symm : V →L[Real] V) hadapt
      simpa only [R, Q, parabolicLinearPreimage_cylinder_univ] using! hraw
    let P := ContinuousMultilinearMap.compContinuousLinearMapL
      (F := F) (fun _ : Fin 2 => (L.symm : V →L[Real] V))
    have hP0 := lipschitzWith_compContinuousLinearMapL
      (F := F) 2 (L.symm : V →L[Real] V)
    have hprod : (∏ _ : Fin 2, ‖(L.symm : V →L[Real] V)‖₊) ≤ R ^ 2 := by
      simpa only [Fin.prod_univ_two, pow_two] using!
        mul_le_mul hR hR (by positivity) (by positivity)
    have hP : LipschitzWith (R ^ 2) P := hP0.weaken hprod
    have hcomp := hP.holderWith.comp hdomain
    have hcomp' : HolderWith
        (R ^ 2 * (C * R ^ (alpha : Real))) alpha
        (P ∘ Q.domRestrict (parabolicSpatialJet 2 v ∘
          parabolicLinearMap (L.symm : V →L[Real] V))) := by
      simpa only [NNReal.coe_one, NNReal.rpow_one, one_mul] using! hcomp
    have hfun : Q.domRestrict (parabolicSpatialJet 2 u) =
        P ∘ Q.domRestrict (parabolicSpatialJet 2 v ∘
          parabolicLinearMap (L.symm : V →L[Real] V)) := by
      funext p
      have hlin := parabolicSpatialJet_linearEquiv L.symm v 2 p.1
      simpa only [P, v, Function.comp_apply, Set.domRestrict_apply,
        ContinuousLinearEquiv.apply_symm_apply] using! hlin
    rw [hfun]
    exact hcomp'
  have htimeHolder : HolderWith (C * R ^ (alpha : Real)) alpha
      (Q.domRestrict (parabolicTimeDerivative u)) := by
    have hadapt := parabolicTimeDerivative_holderWith_restrict h'
    have hraw := parabolicHolder_linearMap
      (L.symm : V →L[Real] V) hadapt
    have hraw' : HolderWith (C * R ^ (alpha : Real)) alpha
        (Q.domRestrict (parabolicTimeDerivative v ∘
          parabolicLinearMap (L.symm : V →L[Real] V))) := by
      simpa only [R, Q, parabolicLinearPreimage_cylinder_univ] using! hraw
    have hfun : Q.domRestrict (parabolicTimeDerivative u) =
        Q.domRestrict (parabolicTimeDerivative v ∘
          parabolicLinearMap (L.symm : V →L[Real] V)) := by
      funext p
      have hlin := parabolicTimeDerivative_linearEquiv L.symm v p.1
      simpa only [v, Function.comp_apply, Set.domRestrict_apply,
        ContinuousLinearEquiv.apply_symm_apply] using! hlin
    rw [hfun]
    exact hraw'
  have hresult := eParabolicC2HolderGaugeOn_le Cspatial C
    (R ^ 2 * (C * R ^ (alpha : Real)))
    (C * R ^ (alpha : Real)) hspatial htime hspatialHolder htimeHolder
  unfold parabolicC2HolderLinearEquivConst
  simpa only [Q, R, Cspatial, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_pow,
    NNReal.coe_rpow] using! hresult

end DifferentialGeometry.Analysis.Schauder
end
end
-- ====== end DifferentialGeometry/Analysis/Schauder/Holder/Scaling.lean ======

-- ====== begin DifferentialGeometry/Analysis/Schauder/Holder/Localization.lean ======
section


noncomputable section


open Set
open scoped ENNReal NNReal

namespace DifferentialGeometry.Analysis.Schauder

variable {X V F : Type*} [MetricSpace X]
  [NormedAddCommGroup V] [NormedSpace Real V]
  [NormedAddCommGroup F] [NormedSpace Real F]

theorem ball_parabolicPoint_eq_parabolicCylinder
    {Y : Type*} [PseudoMetricSpace Y]
    (t0 R : Real) (hR : 0 ≤ R) (x0 : Y) :
    Metric.ball (parabolicPoint t0 x0) R =
      parabolicCylinder (Set.Ioo (t0 - R ^ 2) (t0 + R ^ 2))
        (Metric.ball x0 R) := by
  ext p
  rw [Metric.mem_ball]
  change dist p (parabolicPoint t0 x0) < R ↔
    (t0 - R ^ 2 < p.time ∧ p.time < t0 + R ^ 2) ∧
      dist p.space x0 < R
  rw [← parabolicPoint_time_space p, dist_parabolicPoint]
  simp only [parabolicPoint_time, parabolicPoint_space]
  constructor
  · intro hp
    have hmax := max_lt_iff.mp hp
    have htimeRoot : Real.sqrt |p.time - t0| < R := by
      simpa only [Real.sqrt_eq_rpow] using hmax.1
    have htimeSq :=
      (sq_lt_sq₀ (Real.sqrt_nonneg |p.time - t0|) hR).mpr htimeRoot
    rw [Real.sq_sqrt (abs_nonneg _)] at htimeSq
    have htime := abs_lt.mp htimeSq
    exact ⟨⟨by linarith, by linarith⟩, hmax.2⟩
  · rintro ⟨htime, hspace⟩
    have htimeAbs : |p.time - t0| < R ^ 2 := by
      rw [abs_lt]
      constructor <;> linarith
    have htimeSq : (Real.sqrt |p.time - t0|) ^ 2 < R ^ 2 := by
      rw [Real.sq_sqrt (abs_nonneg _)]
      exact htimeAbs
    have htimeRoot :=
      (sq_lt_sq₀ (Real.sqrt_nonneg |p.time - t0|) hR).mp htimeSq
    apply max_lt_iff.mpr
    exact ⟨by simpa only [Real.sqrt_eq_rpow] using htimeRoot, hspace⟩

omit [NormedSpace Real V] in
theorem parabolicRescaleTimeInterval_subset_of_ball_subset
    {J : Set Real} {Omega : Set V} {p : ParabolicPoint V}
    (r : NNReal) (hr : 0 < r) (R : Real) (hR1 : R < 1)
    (hball : Metric.ball p r ⊆ parabolicCylinder J Omega) :
    parabolicRescaleTimeInterval r p R ⊆ J := by
  intro t ht
  have hrReal : 0 < (r : Real) := NNReal.coe_pos.mpr hr
  have hpoint : parabolicPoint t p.space ∈ Metric.ball p r := by
    rw [← parabolicPoint_time_space p,
      ball_parabolicPoint_eq_parabolicCylinder p.time r r.coe_nonneg p.space]
    refine ⟨?_, Metric.mem_ball_self hrReal⟩
    change p.time - (r : Real) ^ 2 < t ∧
      t < p.time + (r : Real) ^ 2
    rw [parabolicRescaleTimeInterval] at ht
    have hscaleLt : (r : Real) ^ 2 * R < (r : Real) ^ 2 :=
      by simpa only [mul_one] using
        mul_lt_mul_of_pos_left hR1 (pow_pos hrReal 2)
    constructor <;> linarith [ht.1, ht.2]
  exact (hball hpoint).1

theorem eParabolicC2HolderGaugeOn_ball_le_of_timeTranslate
    (tau R : Real) (hR : 0 ≤ R) (x0 : V) (alpha C : NNReal)
    (u : Real → V → F)
    (hspace : ∀ p ∈ Metric.ball (parabolicPoint 0 x0) R,
      ContDiff Real 2 (u p.time))
    (h : eParabolicC2HolderGaugeOn alpha
      (parabolicCylinder (Set.Ioo (-R ^ 2 - tau) (R ^ 2 - tau))
        (Metric.ball x0 R))
      (parabolicRescaleAt 1 (parabolicPoint tau 0) u) ≤ C) :
    eParabolicC2HolderGaugeOn alpha
        (Metric.ball (parabolicPoint 0 x0) R) u ≤
      parabolicC2HolderRescaleConst 1 alpha C := by
  have hspace' : ∀ p ∈ parabolicCylinder
      (Set.Ioo (-R ^ 2 - tau + tau) (R ^ 2 - tau + tau))
      (Metric.ball x0 R), ContDiff Real 2 (u p.time) := by
    intro p hp
    apply hspace p
    rw [ball_parabolicPoint_eq_parabolicCylinder 0 R hR x0]
    simpa only [zero_sub, zero_add,
      show -R ^ 2 - tau + tau = -R ^ 2 by ring,
      show R ^ 2 - tau + tau = R ^ 2 by ring] using hp
  rw [ball_parabolicPoint_eq_parabolicCylinder 0 R hR x0]
  have hresult :=
    eParabolicC2HolderGaugeOn_parabolicCylinder_Ioo_le_of_timeTranslate
      tau (-R ^ 2 - tau) (R ^ 2 - tau) (Metric.ball x0 R)
        alpha C u hspace' h
  rw [show -R ^ 2 - tau + tau = -R ^ 2 by ring,
    show R ^ 2 - tau + tau = R ^ 2 by ring] at hresult
  simpa only [zero_sub, zero_add] using hresult

theorem eParabolicC2HolderGaugeOn_centered_ball_le_of_parabolicCylinder
    {t₀ t₁ r : Real} (hr : 0 ≤ r) (htime : t₁ - t₀ = 2 * r ^ 2)
    (center : V) (alpha C : NNReal)
    (u : Real → BoundedContinuousFunction V F)
    (du : Real → BoundedContinuousFunction V (V →L[Real] F))
    (d2u : Real → BoundedContinuousFunction V (V →L[Real] V →L[Real] F))
    (hu : ∀ s ∈ Set.Ioo t₀ t₁, ∀ x,
      HasFDerivAt (u s : V → F) (du s x) x)
    (hdu : ∀ s ∈ Set.Ioo t₀ t₁, ∀ x,
      HasFDerivAt (du s : V → V →L[Real] F) (d2u s x) x)
    (h : eParabolicC2HolderGaugeOn alpha
      (parabolicCylinder (Set.Ioo t₀ t₁) (Metric.ball center r))
      (fun t x ↦ u t x) ≤ C) :
    eParabolicC2HolderGaugeOn alpha
        (Metric.ball (parabolicPoint 0 center) r)
        (fun t x ↦ u ((t₀ + t₁) / 2 + t) x) ≤
      parabolicC2HolderRescaleConst 1 alpha C := by
  let midpoint : Real := (t₀ + t₁) / 2
  let v : Real → V → F := fun t x ↦ u (midpoint + t) x
  let tau : Real := -midpoint
  have hspace : ∀ p ∈ Metric.ball (parabolicPoint 0 center) r,
      ContDiff Real 2 (v p.time) := by
    intro p hp
    have hpCylinder : p ∈ parabolicCylinder
        (Set.Ioo (-r ^ 2) (r ^ 2)) (Metric.ball center r) := by
      rw [ball_parabolicPoint_eq_parabolicCylinder 0 r hr center] at hp
      simpa only [zero_sub, zero_add] using hp
    have hs : midpoint + p.time ∈ Set.Ioo t₀ t₁ := by
      dsimp only [midpoint]
      constructor <;> nlinarith [htime, hpCylinder.1.1, hpCylinder.1.2]
    exact contDiff_two_of_hasFDerivAt (u (midpoint + p.time))
      (du (midpoint + p.time)) (d2u (midpoint + p.time))
      (hu (midpoint + p.time) hs) (hdu (midpoint + p.time) hs)
  have htranslate : parabolicRescaleAt 1 (parabolicPoint tau 0) v =
      fun t x ↦ u t x := by
    funext t x
    change u (midpoint + (tau + 1 ^ 2 * t)) (0 + (1 : Real) • x) = u t x
    rw [one_pow, one_mul, one_smul, zero_add]
    congr 2
    dsimp only [tau]
    ring
  have hleft : -r ^ 2 - tau = t₀ := by
    dsimp only [tau, midpoint]
    nlinarith [htime]
  have hright : r ^ 2 - tau = t₁ := by
    dsimp only [tau, midpoint]
    nlinarith [htime]
  have hsource : eParabolicC2HolderGaugeOn alpha
      (parabolicCylinder (Set.Ioo (-r ^ 2 - tau) (r ^ 2 - tau))
        (Metric.ball center r))
      (parabolicRescaleAt 1 (parabolicPoint tau 0) v) ≤ C := by
    rw [hleft, hright, htranslate]
    exact h
  have hresult := eParabolicC2HolderGaugeOn_ball_le_of_timeTranslate
    tau r hr center alpha C v hspace hsource
  simpa only [v, midpoint] using hresult

def parabolicInteriorRadius
    (a t₀ t₁ b r R : Real) : Real :=
  min (Real.sqrt (t₀ - a))
    (min (Real.sqrt (b - t₁)) (R - r)) / 2

theorem parabolicInteriorRadius_pos
    {a t₀ t₁ b r R : Real}
    (hat₀ : a < t₀) (ht₁b : t₁ < b) (hrR : r < R) :
    0 < parabolicInteriorRadius a t₀ t₁ b r R := by
  unfold parabolicInteriorRadius
  apply div_pos
  · exact lt_min (Real.sqrt_pos.2 (sub_pos.2 hat₀))
      (lt_min (Real.sqrt_pos.2 (sub_pos.2 ht₁b)) (sub_pos.2 hrR))
  · norm_num

theorem ball_parabolicInteriorRadius_subset_parabolicCylinder
    {a t₀ t₁ b r R : Real}
    (hat₀ : a < t₀) (ht₁b : t₁ < b)
    (hrR : r < R) {center : X} {p : ParabolicPoint X}
    (hp : p ∈ parabolicCylinder (Set.Icc t₀ t₁)
      (Metric.closedBall center r)) :
    Metric.ball p (parabolicInteriorRadius a t₀ t₁ b r R) ⊆
      parabolicCylinder (Set.Icc a b) (Metric.closedBall center R) := by
  let delta := parabolicInteriorRadius a t₀ t₁ b r R
  have hdelta : 0 < delta := parabolicInteriorRadius_pos hat₀ ht₁b hrR
  have hdleft : delta ≤ Real.sqrt (t₀ - a) / 2 := by
    dsimp only [delta, parabolicInteriorRadius]
    exact div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have hdright : delta ≤ Real.sqrt (b - t₁) / 2 := by
    dsimp only [delta, parabolicInteriorRadius]
    exact div_le_div_of_nonneg_right
      ((min_le_right _ _).trans (min_le_left _ _)) (by norm_num)
  have hdspace : delta ≤ (R - r) / 2 := by
    dsimp only [delta, parabolicInteriorRadius]
    exact div_le_div_of_nonneg_right
      ((min_le_right _ _).trans (min_le_right _ _)) (by norm_num)
  have hdleftSq : delta ^ 2 ≤ t₀ - a := by
    have hsqrtSq : (Real.sqrt (t₀ - a)) ^ 2 = t₀ - a :=
      Real.sq_sqrt (sub_nonneg.2 hat₀.le)
    nlinarith [sq_nonneg (Real.sqrt (t₀ - a) / 2 - delta)]
  have hdrightSq : delta ^ 2 ≤ b - t₁ := by
    have hsqrtSq : (Real.sqrt (b - t₁)) ^ 2 = b - t₁ :=
      Real.sq_sqrt (sub_nonneg.2 ht₁b.le)
    nlinarith [sq_nonneg (Real.sqrt (b - t₁) / 2 - delta)]
  intro q hq
  have hqdist : dist q p < delta := by
    simpa only [delta] using Metric.mem_ball.mp hq
  have hqdistMax :
      max (|q.time - p.time| ^ (1 / 2 : Real))
          (dist q.space p.space) < delta := by
    calc
      max (|q.time - p.time| ^ (1 / 2 : Real))
          (dist q.space p.space) = dist q p := by
        rw [← parabolicPoint_time_space q, ← parabolicPoint_time_space p,
          dist_parabolicPoint]
        rfl
      _ < delta := hqdist
  have htimeSqrt : Real.sqrt |q.time - p.time| < delta := by
    rw [Real.sqrt_eq_rpow]
    exact (le_max_left _ _).trans_lt hqdistMax
  have htimeAbs : |q.time - p.time| < delta ^ 2 := by
    have hsqrtSq : (Real.sqrt |q.time - p.time|) ^ 2 =
        |q.time - p.time| := Real.sq_sqrt (abs_nonneg _)
    nlinarith [Real.sqrt_nonneg |q.time - p.time|]
  have htimeBounds := abs_lt.mp htimeAbs
  have hqa : a ≤ q.time := by
    linarith [hp.1.1]
  have hqb : q.time ≤ b := by
    linarith [hp.1.2]
  have hspaceDist : dist q.space p.space < delta :=
    (le_max_right _ _).trans_lt hqdistMax
  have hqcenter : dist q.space center ≤ R := by
    calc
      dist q.space center ≤ dist q.space p.space + dist p.space center :=
        dist_triangle _ _ _
      _ ≤ delta + r := add_le_add hspaceDist.le
        (Metric.mem_closedBall.mp hp.2)
      _ ≤ R := by linarith
  exact ⟨⟨hqa, hqb⟩, Metric.mem_closedBall.mpr hqcenter⟩

theorem exists_finite_ball_cover_of_isCompact
    {K : Set X} (hK : IsCompact K) (radius : K → Real)
    (hradius : ∀ x, 0 < radius x) :
    ∃ s : Finset K, K ⊆ ⋃ x ∈ s, Metric.ball x.1 (radius x) := by
  let U : K → Set X := fun x ↦ Metric.ball x.1 (radius x)
  have hcover : K ⊆ ⋃ x, U x := by
    intro x hx
    exact Set.mem_iUnion.mpr
      ⟨⟨x, hx⟩, Metric.mem_ball_self (hradius ⟨x, hx⟩)⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover U
    (fun _ ↦ Metric.isOpen_ball) hcover
  exact ⟨s, hs⟩

theorem exists_finite_buffered_ball_cover_of_isCompact
    {K : Set X} (hK : IsCompact K) (radius : K → Real)
    (hradius : ∀ x, 0 < radius x) (theta : NNReal) (htheta : 0 < theta) :
    ∃ s : Finset K, ∃ delta : NNReal, 0 < delta ∧
      (∀ x ∈ s, (delta : Real) ≤ (theta : Real) * radius x) ∧
      K ⊆ ⋃ x ∈ s, Metric.ball x.1 ((theta : Real) * radius x) := by
  have hscaledRadius : ∀ x, 0 < (theta : Real) * radius x := by
    intro x
    exact mul_pos (NNReal.coe_pos.mpr htheta) (hradius x)
  obtain ⟨s, hs⟩ := exists_finite_ball_cover_of_isCompact hK
    (fun x ↦ (theta : Real) * radius x) hscaledRadius
  let deltaReal : Real := if h : s.Nonempty then
      s.inf' h (fun x ↦ (theta : Real) * radius x) else 1
  have hdeltaReal : 0 < deltaReal := by
    rw [show deltaReal = if h : s.Nonempty then
        s.inf' h (fun x ↦ (theta : Real) * radius x) else 1 by rfl]
    split
    · next h =>
        rw [Finset.lt_inf'_iff]
        exact fun x _ ↦ hscaledRadius x
    · exact one_pos
  let delta : NNReal := ⟨deltaReal, hdeltaReal.le⟩
  have hdelta : 0 < delta := by exact_mod_cast hdeltaReal
  have hdeltaLe : ∀ x ∈ s,
      (delta : Real) ≤ (theta : Real) * radius x := by
    intro x hx
    dsimp only [delta]
    change deltaReal ≤ (theta : Real) * radius x
    rw [show deltaReal = if h : s.Nonempty then
        s.inf' h (fun y ↦ (theta : Real) * radius y) else 1 by rfl]
    split
    · next h => exact Finset.inf'_le _ hx
    · next h => exact (h ⟨x, hx⟩).elim
  exact ⟨s, delta, hdelta, hdeltaLe, hs⟩

omit [NormedSpace Real V] [NormedSpace Real F] in
theorem holderWith_parabolicCylinder_Icc_of_time_support
    {a b S T : Real} (ha : 0 < a) (haT : a ≤ T) (hbT : b < T)
    (hTS : T ≤ S)
    {alpha K : NNReal} (f : ParabolicPoint V → F)
    (hsupport : ∀ p, p.time ∈ Set.Icc (0 : Real) S →
      p.time ∉ Set.Ioo a b → f p = 0)
    (hlocal : HolderWith K alpha
      ((parabolicCylinder (Set.Ioc (0 : Real) T) Set.univ).domRestrict f)) :
    HolderWith K alpha
      ((parabolicCylinder (Set.Icc (0 : Real) S) Set.univ).domRestrict f) := by
  let Q := parabolicCylinder (Set.Icc (0 : Real) S) (Set.univ : Set V)
  let U := parabolicCylinder (Set.Ioc (0 : Real) T) (Set.univ : Set V)
  let project : Q → U := fun p ↦
    ⟨parabolicPoint
      ((Set.projIcc a T haT p.1.time : Set.Icc a T) : Real) p.1.space,
      ⟨⟨ha.trans_le (Set.projIcc a T haT p.1.time).2.1,
        (Set.projIcc a T haT p.1.time).2.2⟩, Set.mem_univ p.1.space⟩⟩
  have hproject : LipschitzWith 1 project := by
    apply LipschitzWith.of_dist_le_mul
    intro p q
    change dist (project p).1 (project q).1 ≤ (1 : Real) * dist p.1 q.1
    rw [one_mul]
    dsimp only [project]
    rw [dist_parabolicPoint, ← parabolicPoint_time_space p.1,
      ← parabolicPoint_time_space q.1, dist_parabolicPoint]
    apply max_le_max
    · exact Real.rpow_le_rpow
        (abs_nonneg _)
        (Set.abs_projIcc_sub_projIcc haT)
        (by norm_num)
    · exact le_rfl
  have hprojectValue : ∀ p : Q, f (project p).1 = f p.1 := by
    intro p
    have hprojectMem : (project p).1.time ∈ Set.Icc (0 : Real) S := by
      exact ⟨le_trans (le_of_lt ha)
          (Set.projIcc a T haT p.1.time).2.1,
        (Set.projIcc a T haT p.1.time).2.2.trans hTS⟩
    by_cases hp : p.1.time ∈ Set.Icc a T
    · have hproj := Set.projIcc_of_mem haT hp
      change f (parabolicPoint
        ((Set.projIcc a T haT p.1.time : Set.Icc a T) : Real) p.1.space) =
          f p.1
      rw [show ((Set.projIcc a T haT p.1.time : Set.Icc a T) : Real) =
        p.1.time from congrArg Subtype.val hproj, parabolicPoint_time_space]
    · by_cases hpa : p.1.time < a
      · have hproj := Set.projIcc_of_le_left haT hpa.le
        have hprojectTime : (project p).1.time = a := by
          change ((Set.projIcc a T haT p.1.time : Set.Icc a T) : Real) = a
          exact congrArg Subtype.val hproj
        rw [hsupport p.1 p.2.1 (fun hmem ↦ (not_lt_of_ge hpa.le) hmem.1),
          hsupport (project p).1 hprojectMem (fun hmem ↦
            (lt_irrefl a) (hprojectTime ▸ hmem.1))]
      · have hpT : T < p.1.time := by
          by_contra hnot
          exact hp ⟨le_of_not_gt hpa, le_of_not_gt hnot⟩
        have hproj := Set.projIcc_of_right_le haT hpT.le
        have hprojectTime : (project p).1.time = T := by
          change ((Set.projIcc a T haT p.1.time : Set.Icc a T) : Real) = T
          exact congrArg Subtype.val hproj
        rw [hsupport p.1 p.2.1 (fun hmem ↦
            (not_lt_of_ge (hbT.le.trans hpT.le)) hmem.2),
          hsupport (project p).1 hprojectMem (fun hmem ↦
            (not_lt_of_ge hbT.le) (hprojectTime ▸ hmem.2))]
  have hcomp := hlocal.comp hproject.holderWith
  have hfun :
      ((parabolicCylinder (Set.Ioc (0 : Real) T) Set.univ).domRestrict f) ∘
          project = Q.domRestrict f := by
    funext p
    exact hprojectValue p
  rw [hfun] at hcomp
  simpa only [Q, NNReal.one_rpow, mul_one] using hcomp

omit [NormedAddCommGroup V] [NormedSpace Real V] [NormedSpace Real F] in
theorem eSupNormOn_parabolicCylinder_Icc_le_Ioc_of_time_support
    {a b S T : Real} (ha : 0 < a) (haT : a ≤ T) (hbT : b < T)
    (hTS : T ≤ S)
    (f : ParabolicPoint V → F)
    (hsupport : ∀ p, p.time ∈ Set.Icc (0 : Real) S →
      p.time ∉ Set.Ioo a b → f p = 0) :
    eSupNormOn (parabolicCylinder (Set.Icc (0 : Real) S) Set.univ) f ≤
      eSupNormOn (parabolicCylinder (Set.Ioc (0 : Real) T) Set.univ) f := by
  let Q := parabolicCylinder (Set.Icc (0 : Real) S) (Set.univ : Set V)
  let U := parabolicCylinder (Set.Ioc (0 : Real) T) (Set.univ : Set V)
  let project : Q → U := fun p ↦
    ⟨parabolicPoint
      ((Set.projIcc a T haT p.1.time : Set.Icc a T) : Real) p.1.space,
      ⟨⟨ha.trans_le (Set.projIcc a T haT p.1.time).2.1,
        (Set.projIcc a T haT p.1.time).2.2⟩, Set.mem_univ p.1.space⟩⟩
  have hprojectValue : ∀ p : Q, f (project p).1 = f p.1 := by
    intro p
    have hprojectMem : (project p).1.time ∈ Set.Icc (0 : Real) S := by
      exact ⟨le_trans (le_of_lt ha)
          (Set.projIcc a T haT p.1.time).2.1,
        (Set.projIcc a T haT p.1.time).2.2.trans hTS⟩
    by_cases hp : p.1.time ∈ Set.Icc a T
    · have hproj := Set.projIcc_of_mem haT hp
      change f (parabolicPoint
        ((Set.projIcc a T haT p.1.time : Set.Icc a T) : Real) p.1.space) =
          f p.1
      rw [show ((Set.projIcc a T haT p.1.time : Set.Icc a T) : Real) =
        p.1.time from congrArg Subtype.val hproj, parabolicPoint_time_space]
    · by_cases hpa : p.1.time < a
      · have hproj := Set.projIcc_of_le_left haT hpa.le
        have hprojectTime : (project p).1.time = a := by
          change ((Set.projIcc a T haT p.1.time : Set.Icc a T) : Real) = a
          exact congrArg Subtype.val hproj
        rw [hsupport p.1 p.2.1 (fun hmem ↦ (not_lt_of_ge hpa.le) hmem.1),
          hsupport (project p).1 hprojectMem (fun hmem ↦
            (lt_irrefl a) (hprojectTime ▸ hmem.1))]
      · have hpT : T < p.1.time := by
          by_contra hnot
          exact hp ⟨le_of_not_gt hpa, le_of_not_gt hnot⟩
        have hproj := Set.projIcc_of_right_le haT hpT.le
        have hprojectTime : (project p).1.time = T := by
          change ((Set.projIcc a T haT p.1.time : Set.Icc a T) : Real) = T
          exact congrArg Subtype.val hproj
        rw [hsupport p.1 p.2.1 (fun hmem ↦
            (not_lt_of_ge (hbT.le.trans hpT.le)) hmem.2),
          hsupport (project p).1 hprojectMem (fun hmem ↦
            (not_lt_of_ge hbT.le) (hprojectTime ▸ hmem.2))]
  rw [eSupNormOn_le]
  intro p hp
  rw [← hprojectValue ⟨p, hp⟩]
  exact norm_le_eSupNormOn U f (project ⟨p, hp⟩).1 (project ⟨p, hp⟩).2

omit [NormedSpace Real V] [NormedSpace Real F] in
theorem eHolderSeminormOn_parabolicCylinder_Icc_le_Ioc_of_time_support
    {a b S T : Real} (ha : 0 < a) (haT : a ≤ T) (hbT : b < T)
    (hTS : T ≤ S)
    (alpha : NNReal) (f : ParabolicPoint V → F)
    (hsupport : ∀ p, p.time ∈ Set.Icc (0 : Real) S →
      p.time ∉ Set.Ioo a b → f p = 0) :
    eHolderSeminormOn alpha
        (parabolicCylinder (Set.Icc (0 : Real) S) Set.univ) f ≤
      eHolderSeminormOn alpha
        (parabolicCylinder (Set.Ioc (0 : Real) T) Set.univ) f := by
  unfold eHolderSeminormOn eHolderNorm
  apply le_iInf
  intro C
  apply le_iInf
  intro hC
  exact HolderWith.eHolderNorm_le
    (holderWith_parabolicCylinder_Icc_of_time_support
      ha haT hbT hTS f hsupport hC)

theorem eParabolicC2HolderGaugeOn_Icc_le_Ioc_of_time_support
    {a b S T : Real} (ha : 0 < a) (haT : a ≤ T) (hbT : b < T)
    (hTS : T ≤ S)
    (alpha : NNReal) (u : Real → V → F)
    (hspatialSupport : ∀ j < 3, ∀ p,
      p.time ∈ Set.Icc (0 : Real) S →
        p.time ∉ Set.Ioo a b → parabolicSpatialJet j u p = 0)
    (htimeSupport : ∀ p,
      p.time ∈ Set.Icc (0 : Real) S →
        p.time ∉ Set.Ioo a b → parabolicTimeDerivative u p = 0) :
    eParabolicC2HolderGaugeOn alpha
        (parabolicCylinder (Set.Icc (0 : Real) S) Set.univ) u ≤
      eParabolicC2HolderGaugeOn alpha
        (parabolicCylinder (Set.Ioc (0 : Real) T) Set.univ) u := by
  unfold eParabolicC2HolderGaugeOn
  gcongr with j hj
  · exact eSupNormOn_parabolicCylinder_Icc_le_Ioc_of_time_support
      ha haT hbT hTS _ (hspatialSupport j (Finset.mem_range.mp hj))
  · exact eSupNormOn_parabolicCylinder_Icc_le_Ioc_of_time_support
      ha haT hbT hTS _ htimeSupport
  · exact eHolderSeminormOn_parabolicCylinder_Icc_le_Ioc_of_time_support
      ha haT hbT hTS alpha _ (hspatialSupport 2 (by norm_num))
  · exact eHolderSeminormOn_parabolicCylinder_Icc_le_Ioc_of_time_support
      ha haT hbT hTS alpha _ htimeSupport

theorem eContDiffHolderGaugeOn_congr {s : Set V} {f g : V → F}
    {k : Nat} (hfg : ∀ j ≤ k,
      Set.EqOn (iteratedFDeriv Real j f) (iteratedFDeriv Real j g) s)
    (alpha : NNReal) :
    eContDiffHolderGaugeOn k alpha s f =
      eContDiffHolderGaugeOn k alpha s g := by
  unfold eContDiffHolderGaugeOn
  congr 1
  · apply Finset.sum_congr rfl
    intro j hj
    exact eSupNormOn_congr
      (hfg j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
  · exact eHolderSeminormOn_congr (hfg k le_rfl) alpha

theorem eParabolicC2HolderGaugeOn_congr
    {Q : Set (ParabolicPoint V)} {u v : Real → V → F}
    (hspatial : ∀ j ≤ 2,
      Set.EqOn (parabolicSpatialJet j u) (parabolicSpatialJet j v) Q)
    (htime : Set.EqOn (parabolicTimeDerivative u)
      (parabolicTimeDerivative v) Q)
    (alpha : NNReal) :
    eParabolicC2HolderGaugeOn alpha Q u =
      eParabolicC2HolderGaugeOn alpha Q v := by
  have hsum :
      (∑ j ∈ Finset.range 3,
        eSupNormOn Q (parabolicSpatialJet j u)) =
      ∑ j ∈ Finset.range 3,
        eSupNormOn Q (parabolicSpatialJet j v) := by
    apply Finset.sum_congr rfl
    intro j hj
    exact eSupNormOn_congr
      (hspatial j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
  have hsupTime : eSupNormOn Q (parabolicTimeDerivative u) =
      eSupNormOn Q (parabolicTimeDerivative v) :=
    eSupNormOn_congr htime
  have hholderSpatial :
      eHolderSeminormOn alpha Q (parabolicSpatialJet 2 u) =
        eHolderSeminormOn alpha Q (parabolicSpatialJet 2 v) :=
    eHolderSeminormOn_congr (hspatial 2 le_rfl) alpha
  have hholderTime :
      eHolderSeminormOn alpha Q (parabolicTimeDerivative u) =
        eHolderSeminormOn alpha Q (parabolicTimeDerivative v) :=
    eHolderSeminormOn_congr htime alpha
  unfold eParabolicC2HolderGaugeOn
  rw [hsum, hsupTime, hholderSpatial, hholderTime]

theorem eParabolicC2HolderGaugeWithLowerJetsOn_congr
    {Q : Set (ParabolicPoint V)} {u v : Real → V → F}
    (hvalue : Set.EqOn (fun p ↦ u p.time p.space)
      (fun p ↦ v p.time p.space) Q)
    (hspatial : ∀ j ≤ 2,
      Set.EqOn (parabolicSpatialJet j u) (parabolicSpatialJet j v) Q)
    (htime : Set.EqOn (parabolicTimeDerivative u)
      (parabolicTimeDerivative v) Q)
    (alpha : NNReal) :
    eParabolicC2HolderGaugeWithLowerJetsOn alpha Q u =
      eParabolicC2HolderGaugeWithLowerJetsOn alpha Q v := by
  unfold eParabolicC2HolderGaugeWithLowerJetsOn
  rw [eParabolicC2HolderGaugeOn_congr hspatial htime alpha,
    eHolderSeminormOn_congr hvalue alpha,
    eHolderSeminormOn_congr (hspatial 1 (by norm_num)) alpha]

theorem isParabolicC2On_congr_of_eqOn_open
    {Q U : Set (ParabolicPoint V)} (hU : IsOpen U) (hQU : Q ⊆ U)
    {u v : Real → V → F}
    (huv : Set.EqOn (fun p ↦ u p.time p.space)
      (fun p ↦ v p.time p.space) U)
    (hu : IsParabolicC2On Q u) :
    IsParabolicC2On Q v := by
  constructor
  · intro p hp
    have hmap : ContinuousAt
        (fun x ↦ parabolicPoint p.time x) p.space := by
      unfold parabolicPoint
      exact (continuous_const.prodMk continuous_id).continuousAt
    have heq : u p.time =ᶠ[nhds p.space] v p.time := by
      filter_upwards [hmap (hU.mem_nhds (hQU hp))] with x hx
      exact huv hx
    exact (hu.1 p hp).congr_of_eventuallyEq heq.symm
  · intro p hp
    have hmap : ContinuousAt
        (fun t ↦ parabolicPoint t p.space) p.time := by
      unfold parabolicPoint
      exact (Metric.Snowflaking.continuous_toSnowflaking.prodMk
        continuous_const).continuousAt
    have heq : (fun t ↦ u t p.space) =ᶠ[nhds p.time]
        fun t ↦ v t p.space := by
      filter_upwards [hmap (hU.mem_nhds (hQU hp))] with t ht
      exact huv ht
    exact heq.differentiableAt_iff.mp (hu.2 p hp)

theorem eParabolicC2HolderGaugeOn_congr_of_eqOn_open
    {Q U : Set (ParabolicPoint V)} (hU : IsOpen U) (hQU : Q ⊆ U)
    {u v : Real → V → F}
    (huv : Set.EqOn (fun p ↦ u p.time p.space)
      (fun p ↦ v p.time p.space) U)
    (alpha : NNReal) :
    eParabolicC2HolderGaugeOn alpha Q u =
      eParabolicC2HolderGaugeOn alpha Q v := by
  apply eParabolicC2HolderGaugeOn_congr
  · intro j _hj p hp
    have hmap : ContinuousAt
        (fun x ↦ parabolicPoint p.time x) p.space := by
      unfold parabolicPoint
      exact (continuous_const.prodMk continuous_id).continuousAt
    have heq : u p.time =ᶠ[nhds p.space] v p.time := by
      filter_upwards [hmap (hU.mem_nhds (hQU hp))] with x hx
      exact huv hx
    unfold parabolicSpatialJet
    exact (Filter.EventuallyEq.iteratedFDeriv Real heq j).eq_of_nhds
  · intro p hp
    have hmap : ContinuousAt
        (fun t ↦ parabolicPoint t p.space) p.time := by
      unfold parabolicPoint
      exact (Metric.Snowflaking.continuous_toSnowflaking.prodMk
        continuous_const).continuousAt
    have heq : (fun t ↦ u t p.space) =ᶠ[nhds p.time]
        fun t ↦ v t p.space := by
      filter_upwards [hmap (hU.mem_nhds (hQU hp))] with t ht
      exact huv ht
    unfold parabolicTimeDerivative
    rw [heq.fderiv_eq]

theorem eParabolicC2HolderGaugeWithLowerJetsOn_congr_of_eqOn_open
    {Q U : Set (ParabolicPoint V)} (hU : IsOpen U) (hQU : Q ⊆ U)
    {u v : Real → V → F}
    (huv : Set.EqOn (fun p ↦ u p.time p.space)
      (fun p ↦ v p.time p.space) U)
    (alpha : NNReal) :
    eParabolicC2HolderGaugeWithLowerJetsOn alpha Q u =
      eParabolicC2HolderGaugeWithLowerJetsOn alpha Q v := by
  unfold eParabolicC2HolderGaugeWithLowerJetsOn
  rw [eParabolicC2HolderGaugeOn_congr_of_eqOn_open hU hQU huv alpha,
    eHolderSeminormOn_congr (huv.mono hQU) alpha]
  congr 1
  apply eHolderSeminormOn_congr
  intro p hp
  have hmap : ContinuousAt
      (fun x ↦ parabolicPoint p.time x) p.space := by
    unfold parabolicPoint
    exact (continuous_const.prodMk continuous_id).continuousAt
  have heq : u p.time =ᶠ[nhds p.space] v p.time := by
    filter_upwards [hmap (hU.mem_nhds (hQU hp))] with x hx
    exact huv hx
  unfold parabolicSpatialJet
  exact (Filter.EventuallyEq.iteratedFDeriv Real heq 1).eq_of_nhds

theorem eContDiffHolderGaugeOn_congr_of_eqOn_open
    {s U : Set V} (hU : IsOpen U) (hsU : s ⊆ U)
    {f g : V → F} (hfg : Set.EqOn f g U)
    (k : Nat) (alpha : NNReal) :
    eContDiffHolderGaugeOn k alpha s f =
      eContDiffHolderGaugeOn k alpha s g := by
  apply eContDiffHolderGaugeOn_congr
  intro j hj x hx
  have heq : f =ᶠ[nhds x] g :=
    Filter.mem_of_superset (hU.mem_nhds (hsU hx)) hfg
  exact (Filter.EventuallyEq.iteratedFDeriv Real heq j).eq_of_nhds

def holderBallOscillationConst (R : Real) (alpha K : NNReal) : NNReal :=
  K * (Real.toNNReal R) ^ (alpha : Real)

def bufferedBallHolderConst
    (alpha C B delta : NNReal) : NNReal :=
  C + 2 * B / delta ^ (alpha : Real)

omit [NormedSpace Real F] [NormedAddCommGroup V] [NormedSpace Real V] in
theorem holderWith_restrict_of_buffered_ball_cover
    {ι : Type*} {K : Set X} {alpha C B delta : NNReal}
    (hdelta : 0 < delta) (center : ι → X) (radius : ι → Real)
    (hbuffer : ∀ i, (delta : Real) ≤ radius i / 2)
    (hcover : ∀ x ∈ K, ∃ i, x ∈ Metric.ball (center i) (radius i / 2))
    {f : X → F}
    (hlocal : ∀ i, HolderWith C alpha
      ((Metric.ball (center i) (radius i)).domRestrict f))
    (hbound : ∀ x ∈ K, ‖f x‖ ≤ B) :
    HolderWith (bufferedBallHolderConst alpha C B delta) alpha
      (K.domRestrict f) := by
  intro x y
  rw [edist_dist, edist_dist]
  have hreal : dist (f x.1) (f y.1) ≤
      (bufferedBallHolderConst alpha C B delta : Real) *
        dist x.1 y.1 ^ (alpha : Real) := by
    obtain ⟨i, hxi⟩ := hcover x.1 x.2
    have hrhalf_pos : 0 < radius i / 2 :=
      lt_of_lt_of_le (by exact_mod_cast hdelta) (hbuffer i)
    have hradius_pos : 0 < radius i := by linarith
    have hxfull : x.1 ∈ Metric.ball (center i) (radius i) := by
      rw [Metric.mem_ball] at hxi ⊢
      exact hxi.trans (half_lt_self hradius_pos)
    by_cases hxy : dist x.1 y.1 < radius i / 2
    · have hyfull : y.1 ∈ Metric.ball (center i) (radius i) := by
        rw [Metric.mem_ball] at hxi ⊢
        calc
          dist y.1 (center i) ≤ dist y.1 x.1 + dist x.1 (center i) :=
            dist_triangle _ _ _
          _ = dist x.1 y.1 + dist x.1 (center i) := by rw [dist_comm y.1 x.1]
          _ < radius i / 2 + radius i / 2 := add_lt_add hxy hxi
          _ = radius i := by ring
      exact (hlocal i).dist_le ⟨x.1, hxfull⟩ ⟨y.1, hyfull⟩ |>.trans
        (mul_le_mul_of_nonneg_right
          (by
            exact_mod_cast
              (show C ≤ bufferedBallHolderConst alpha C B delta by
                exact le_add_of_nonneg_right (zero_le)))
          (Real.rpow_nonneg (dist_nonneg) _))
    · have hdelta_dist : (delta : Real) ≤ dist x.1 y.1 :=
        (hbuffer i).trans (le_of_not_gt hxy)
      have hdelta_pow_pos : 0 < (delta : Real) ^ (alpha : Real) :=
        Real.rpow_pos_of_pos (by exact_mod_cast hdelta) _
      have hrpow : (delta : Real) ^ (alpha : Real) ≤
          dist x.1 y.1 ^ (alpha : Real) :=
        Real.rpow_le_rpow delta.coe_nonneg hdelta_dist alpha.coe_nonneg
      have hdist_f : dist (f x.1) (f y.1) ≤ 2 * (B : Real) := by
        rw [dist_eq_norm]
        exact (norm_sub_le (f x.1) (f y.1)).trans
          ((add_le_add (hbound x.1 x.2) (hbound y.1 y.2)).trans_eq (by ring))
      calc
        dist (f x.1) (f y.1) ≤ 2 * (B : Real) := hdist_f
        _ = (2 * (B : Real) / (delta : Real) ^ (alpha : Real)) *
            (delta : Real) ^ (alpha : Real) := by
              rw [div_mul_cancel₀ _ hdelta_pow_pos.ne']
        _ ≤ (2 * (B : Real) / (delta : Real) ^ (alpha : Real)) *
            dist x.1 y.1 ^ (alpha : Real) :=
              mul_le_mul_of_nonneg_left hrpow (by positivity)
        _ ≤ (bufferedBallHolderConst alpha C B delta : Real) *
            dist x.1 y.1 ^ (alpha : Real) := by
              apply mul_le_mul_of_nonneg_right _
                (Real.rpow_nonneg (dist_nonneg) _)
              simp only [bufferedBallHolderConst, NNReal.coe_add,
                NNReal.coe_div, NNReal.coe_mul, NNReal.coe_ofNat,
                NNReal.coe_rpow]
              exact le_add_of_nonneg_left C.coe_nonneg
  calc
    ENNReal.ofReal (dist (f x.1) (f y.1)) ≤
        ENNReal.ofReal
          ((bufferedBallHolderConst alpha C B delta : Real) *
            dist x.1 y.1 ^ (alpha : Real)) := ENNReal.ofReal_le_ofReal hreal
    _ = (bufferedBallHolderConst alpha C B delta : ENNReal) *
        ENNReal.ofReal (dist x.1 y.1) ^ (alpha : Real) := by
      rw [ENNReal.ofReal_mul (by positivity :
          (0 : Real) ≤ bufferedBallHolderConst alpha C B delta)]
      congr 1
      · exact ENNReal.ofReal_coe_nnreal
      · rw [ENNReal.ofReal_rpow_of_nonneg (dist_nonneg) alpha.coe_nonneg]
    _ = (bufferedBallHolderConst alpha C B delta : ENNReal) *
        ENNReal.ofReal (dist x y) ^ (alpha : Real) := by
      rw [Subtype.dist_eq]

omit [NormedSpace Real F] [NormedAddCommGroup V] [NormedSpace Real V] in
theorem holderWith_restrict_of_finite_buffered_ball_cover
    {K : Set X} {alpha C B delta : NNReal}
    (hdelta : 0 < delta) (s : Finset X) (radius : X → Real)
    (hbuffer : ∀ x ∈ s, (delta : Real) ≤ radius x / 2)
    (hcover : K ⊆ ⋃ x ∈ s, Metric.ball x (radius x / 2))
    {f : X → F}
    (hlocal : ∀ x ∈ s, HolderWith C alpha
      ((Metric.ball x (radius x)).domRestrict f))
    (hbound : ∀ x ∈ K, ‖f x‖ ≤ B) :
    HolderWith (bufferedBallHolderConst alpha C B delta) alpha
      (K.domRestrict f) := by
  apply holderWith_restrict_of_buffered_ball_cover hdelta
    (fun x : ↥s ↦ x.1) (fun x : ↥s ↦ radius x.1)
  · intro x
    exact hbuffer x.1 x.2
  · intro x hx
    rcases Set.mem_iUnion₂.mp (hcover hx) with ⟨y, hy, hxy⟩
    exact ⟨⟨y, hy⟩, hxy⟩
  · intro x
    exact hlocal x.1 x.2
  · exact hbound

def bufferedParabolicC2HolderGaugeConst
    (alpha C delta : NNReal) : NNReal :=
  4 * C + 2 * bufferedBallHolderConst alpha C C delta

theorem eParabolicC2HolderGaugeOn_le_of_buffered_ball_cover
    {ι : Type*} {Q : Set (ParabolicPoint V)} {alpha C delta : NNReal}
    (hdelta : 0 < delta) (center : ι → ParabolicPoint V)
    (radius : ι → Real)
    (hbuffer : ∀ i, (delta : Real) ≤ radius i / 2)
    (hcover : ∀ q ∈ Q, ∃ i, q ∈ Metric.ball (center i) (radius i / 2))
    (u : Real → V → F)
    (hlocal : ∀ i,
      eParabolicC2HolderGaugeOn alpha
        (Metric.ball (center i) (radius i)) u ≤ C) :
    eParabolicC2HolderGaugeOn alpha Q u ≤
      bufferedParabolicC2HolderGaugeConst alpha C delta := by
  have hhalfFull : ∀ i,
      Metric.ball (center i) (radius i / 2) ⊆
        Metric.ball (center i) (radius i) := by
    intro i q hq
    rw [Metric.mem_ball] at hq ⊢
    have hrhalf_pos : 0 < radius i / 2 :=
      lt_of_lt_of_le (by exact_mod_cast hdelta) (hbuffer i)
    exact hq.trans (half_lt_self (by linarith))
  have hspatialNorm : ∀ j < 3, ∀ q ∈ Q,
      ‖parabolicSpatialJet j u q‖ ≤ C := by
    intro j hj q hq
    obtain ⟨i, hqi⟩ := hcover q hq
    exact parabolicSpatialJet_norm_le (hlocal i)
      (Nat.le_of_lt_succ hj) (hhalfFull i hqi)
  have htimeNorm : ∀ q ∈ Q, ‖parabolicTimeDerivative u q‖ ≤ C := by
    intro q hq
    obtain ⟨i, hqi⟩ := hcover q hq
    exact parabolicTimeDerivative_norm_le (hlocal i) (hhalfFull i hqi)
  have hspatialHolderLocal : ∀ i, HolderWith C alpha
      ((Metric.ball (center i) (radius i)).domRestrict
        (parabolicSpatialJet 2 u)) := by
    intro i
    exact parabolicSpatialJet_holderWith_restrict (hlocal i)
  have htimeHolderLocal : ∀ i, HolderWith C alpha
      ((Metric.ball (center i) (radius i)).domRestrict
        (parabolicTimeDerivative u)) := by
    intro i
    exact parabolicTimeDerivative_holderWith_restrict (hlocal i)
  have hspatialHolder := holderWith_restrict_of_buffered_ball_cover
    hdelta center radius hbuffer hcover hspatialHolderLocal
      (hspatialNorm 2 (by norm_num))
  have htimeHolder := holderWith_restrict_of_buffered_ball_cover
    hdelta center radius hbuffer hcover htimeHolderLocal htimeNorm
  have hspatialSup : ∀ j < 3,
      eSupNormOn Q (parabolicSpatialJet j u) ≤ C := by
    intro j hj
    rw [eSupNormOn_le]
    intro q hq
    exact ENNReal.ofReal_le_coe.mpr (hspatialNorm j hj q hq)
  have htimeSup : eSupNormOn Q (parabolicTimeDerivative u) ≤ C := by
    rw [eSupNormOn_le]
    intro q hq
    exact ENNReal.ofReal_le_coe.mpr (htimeNorm q hq)
  have hspatialSeminorm :
      eHolderSeminormOn alpha Q (parabolicSpatialJet 2 u) ≤
        bufferedBallHolderConst alpha C C delta :=
    hspatialHolder.eHolderNorm_le
  have htimeSeminorm :
      eHolderSeminormOn alpha Q (parabolicTimeDerivative u) ≤
        bufferedBallHolderConst alpha C C delta :=
    htimeHolder.eHolderNorm_le
  unfold eParabolicC2HolderGaugeOn bufferedParabolicC2HolderGaugeConst
  calc
    (∑ j ∈ Finset.range 3,
        eSupNormOn Q (parabolicSpatialJet j u)) +
        eSupNormOn Q (parabolicTimeDerivative u) +
        eHolderSeminormOn alpha Q (parabolicSpatialJet 2 u) +
        eHolderSeminormOn alpha Q (parabolicTimeDerivative u) ≤
      (∑ _j ∈ Finset.range 3, (C : ENNReal)) + C +
        bufferedBallHolderConst alpha C C delta +
        bufferedBallHolderConst alpha C C delta := by
          gcongr with j hj
          exact hspatialSup j (Finset.mem_range.mp hj)
    _ = (4 * C + 2 * bufferedBallHolderConst alpha C C delta : NNReal) := by
      simp only [Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, Nat.cast_ofNat, ENNReal.coe_add, ENNReal.coe_mul,
        ENNReal.coe_ofNat]
      ring

theorem eParabolicC2HolderGaugeOn_le_of_finite_buffered_ball_cover
    {Q : Set (ParabolicPoint V)} {alpha C delta : NNReal}
    (hdelta : 0 < delta) (s : Finset (ParabolicPoint V))
    (radius : ParabolicPoint V → Real)
    (hbuffer : ∀ p ∈ s, (delta : Real) ≤ radius p / 2)
    (hcover : Q ⊆ ⋃ p ∈ s, Metric.ball p (radius p / 2))
    (u : Real → V → F)
    (hlocal : ∀ p ∈ s,
      eParabolicC2HolderGaugeOn alpha (Metric.ball p (radius p)) u ≤ C) :
    eParabolicC2HolderGaugeOn alpha Q u ≤
      bufferedParabolicC2HolderGaugeConst alpha C delta := by
  apply eParabolicC2HolderGaugeOn_le_of_buffered_ball_cover hdelta
    (fun p : ↥s ↦ p.1) (fun p : ↥s ↦ radius p.1)
  · intro p
    exact hbuffer p.1 p.2
  · intro q hq
    rcases Set.mem_iUnion₂.mp (hcover hq) with ⟨p, hp, hqp⟩
    exact ⟨⟨p, hp⟩, hqp⟩
  · intro p
    exact hlocal p.1 p.2

theorem eParabolicC2HolderGaugeOn_le_of_finite_buffered_ball_cover_sum
    {ι : Type*} {Q : Set (ParabolicPoint V)} {alpha delta : NNReal}
    (hdelta : 0 < delta) (s : Finset ι)
    (center : ι → ParabolicPoint V) (radius : ι → Real)
    (hbuffer : ∀ i ∈ s, (delta : Real) ≤ radius i / 2)
    (hcover : Q ⊆ ⋃ i ∈ s, Metric.ball (center i) (radius i / 2))
    (u : Real → V → F) (localBound : ι → NNReal)
    (hlocal : ∀ i ∈ s,
      eParabolicC2HolderGaugeOn alpha
        (Metric.ball (center i) (radius i)) u ≤ localBound i) :
    eParabolicC2HolderGaugeOn alpha Q u ≤
      bufferedParabolicC2HolderGaugeConst alpha
        (∑ i ∈ s, localBound i) delta := by
  apply eParabolicC2HolderGaugeOn_le_of_buffered_ball_cover hdelta
    (fun i : ↥s ↦ center i.1) (fun i : ↥s ↦ radius i.1)
  · intro i
    exact hbuffer i.1 i.2
  · intro q hq
    rcases Set.mem_iUnion₂.mp (hcover hq) with ⟨i, hi, hqi⟩
    exact ⟨⟨i, hi⟩, hqi⟩
  · intro i
    apply (hlocal i.1 i.2).trans
    exact_mod_cast Finset.single_le_sum
      (fun j _ ↦ zero_le) i.2

theorem eParabolicC2HolderGaugeOn_le_of_finite_buffered_scaledBall_rescaleAt
    {ι : Type*} {Q : Set (ParabolicPoint V)} {alpha delta : NNReal}
    (hdelta : 0 < delta) (s : Finset ι)
    (center : ι → ParabolicPoint V) (scale : ι → NNReal)
    (innerRadius : ι → Real)
    (hscale : ∀ i ∈ s, 0 < scale i)
    (hbuffer : ∀ i ∈ s,
      (delta : Real) ≤ ((scale i : Real) * innerRadius i) / 2)
    (hcover : Q ⊆ ⋃ i ∈ s,
      Metric.ball (center i) (((scale i : Real) * innerRadius i) / 2))
    (u : Real → V → F)
    (hspace : ∀ i ∈ s, ∀ p ∈ Metric.ball (center i)
      ((scale i : Real) * innerRadius i), ContDiff Real 2 (u p.time))
    (localBound : ι → NNReal)
    (hlocal : ∀ i ∈ s,
      eParabolicC2HolderGaugeOn alpha
        (Metric.ball (parabolicPoint 0 0) (innerRadius i))
        (parabolicRescaleAt (scale i) (center i) u) ≤ localBound i) :
    eParabolicC2HolderGaugeOn alpha Q u ≤
      bufferedParabolicC2HolderGaugeConst alpha
        (∑ i ∈ s,
          parabolicC2HolderRescaleConst (scale i)⁻¹ alpha (localBound i))
        delta := by
  apply eParabolicC2HolderGaugeOn_le_of_finite_buffered_ball_cover_sum
    hdelta s center (fun i ↦ (scale i : Real) * innerRadius i)
      hbuffer hcover u
    (fun i ↦ parabolicC2HolderRescaleConst
      (scale i)⁻¹ alpha (localBound i))
  intro i hi
  exact eParabolicC2HolderGaugeOn_scaledBall_le_of_rescaleAt
    (scale i) alpha (localBound i) (hscale i hi) (center i) (innerRadius i)
      u (hspace i hi) (hlocal i hi)

theorem eParabolicC2HolderGaugeOn_le_of_finite_buffered_rescaleAt
    {ι : Type*} {Q : Set (ParabolicPoint V)} {alpha delta : NNReal}
    (hdelta : 0 < delta) (s : Finset ι)
    (center : ι → ParabolicPoint V) (radius : ι → NNReal)
    (hradius : ∀ i ∈ s, 0 < radius i)
    (hbuffer : ∀ i ∈ s, (delta : Real) ≤ (radius i : Real) / 2)
    (hcover : Q ⊆ ⋃ i ∈ s,
      Metric.ball (center i) ((radius i : Real) / 2))
    (u : Real → V → F) (hspace : ∀ t, ContDiff Real 2 (u t))
    (localBound : ι → NNReal)
    (hlocal : ∀ i ∈ s,
      eParabolicC2HolderGaugeOn alpha
        (Metric.ball (parabolicPoint 0 0) 1)
        (parabolicRescaleAt (radius i) (center i) u) ≤ localBound i) :
    eParabolicC2HolderGaugeOn alpha Q u ≤
      bufferedParabolicC2HolderGaugeConst alpha
        (∑ i ∈ s,
          parabolicC2HolderRescaleConst (radius i)⁻¹ alpha (localBound i))
        delta := by
  have hbuffer' : ∀ i ∈ s,
      (delta : Real) ≤ ((radius i : Real) * 1) / 2 := by
    simpa only [mul_one] using hbuffer
  have hcover' : Q ⊆ ⋃ i ∈ s,
      Metric.ball (center i) (((radius i : Real) * 1) / 2) := by
    simpa only [mul_one] using hcover
  simpa only [mul_one] using
    eParabolicC2HolderGaugeOn_le_of_finite_buffered_scaledBall_rescaleAt
      hdelta s center radius (fun _ ↦ 1) hradius hbuffer' hcover'
        u (fun _ _ p _ ↦ hspace p.time) localBound hlocal

omit [NormedSpace Real F] [NormedAddCommGroup V] [NormedSpace Real V] in
theorem norm_sub_le_holderBallOscillationConst_of_mem_ball
    {center x : X} {R : Real} (hR : 0 < R)
    {alpha K : NNReal} {f : X → F}
    (hf : HolderWith K alpha ((Metric.ball center R).domRestrict f))
    (hx : x ∈ Metric.ball center R) :
    ‖f center - f x‖ ≤ holderBallOscillationConst R alpha K := by
  have hcenter : center ∈ Metric.ball center R := by
    simpa only [Metric.mem_ball, dist_self] using hR
  have hraw := hf.dist_le
    (⟨center, hcenter⟩ : Metric.ball center R)
    (⟨x, hx⟩ : Metric.ball center R)
  have hdist : dist center x ≤ R := by
    simpa only [dist_comm] using (Metric.mem_ball.mp hx).le
  have hrpow : dist center x ^ (alpha : Real) ≤ R ^ (alpha : Real) :=
    Real.rpow_le_rpow (dist_nonneg) hdist alpha.coe_nonneg
  calc
    ‖f center - f x‖ = dist (f center) (f x) := (dist_eq_norm _ _).symm
    _ ≤ (K : Real) * dist center x ^ (alpha : Real) := by
      simpa only [Set.domRestrict_apply, Subtype.dist_eq] using hraw
    _ ≤ (K : Real) * R ^ (alpha : Real) :=
      mul_le_mul_of_nonneg_left hrpow K.coe_nonneg
    _ = holderBallOscillationConst R alpha K := by
      simp only [holderBallOscillationConst, NNReal.coe_mul, NNReal.coe_rpow,
        Real.coe_toNNReal R hR.le]

theorem holderWith_smul_of_norm_le
    {X₀ : Type*} [PseudoEMetricSpace X₀]
    {alpha C D M N : NNReal} {f : X₀ → Real} {g : X₀ → F}
    (hf : HolderWith C alpha f) (hg : HolderWith D alpha g)
    (hfnorm : ∀ x, ‖f x‖ ≤ M) (hgnorm : ∀ x, ‖g x‖ ≤ N) :
    HolderWith (M * D + N * C) alpha (f • g) := by
  intro x y
  have hleft : edist (f x • g x) (f x • g y) ≤
      (M : ENNReal) * edist (g x) (g y) := by
    refine (edist_smul_le (f x) (g x) (g y)).trans ?_
    rw [ENNReal.smul_def]
    have hnorm : (↑‖f x‖₊ : ENNReal) ≤ (M : ENNReal) := by
      exact_mod_cast hfnorm x
    exact _root_.mul_le_mul_left hnorm _
  have hright : edist (f x • g y) (f y • g y) ≤
      edist (f x) (f y) * (N : ENNReal) := by
    rw [edist_dist, edist_dist]
    have hreal : dist (f x • g y) (f y • g y) ≤
        dist (f x) (f y) * (N : Real) :=
      (dist_pair_smul (f x) (f y) (g y)).trans
        (mul_le_mul_of_nonneg_left
          (by simpa only [dist_zero_right] using hgnorm y) dist_nonneg)
    calc
      ENNReal.ofReal (dist (f x • g y) (f y • g y)) ≤
          ENNReal.ofReal (dist (f x) (f y) * (N : Real)) :=
        ENNReal.ofReal_le_ofReal hreal
      _ = ENNReal.ofReal (dist (f x) (f y)) * (N : ENNReal) := by
        rw [ENNReal.ofReal_mul (dist_nonneg : 0 ≤ dist (f x) (f y))]
        congr 1
        exact ENNReal.ofReal_coe_nnreal
  calc
    edist (f x • g x) (f y • g y) ≤
        edist (f x • g x) (f x • g y) +
          edist (f x • g y) (f y • g y) := edist_triangle _ _ _
    _ ≤ (M : ENNReal) * edist (g x) (g y) +
        edist (f x) (f y) * (N : ENNReal) := add_le_add hleft hright
    _ ≤ (M : ENNReal) * ((D : ENNReal) * edist x y ^ (alpha : Real)) +
        ((C : ENNReal) * edist x y ^ (alpha : Real)) * (N : ENNReal) := by
      gcongr
      · exact hg x y
      · exact hf x y
    _ = ((M * D + N * C : NNReal) : ENNReal) *
        edist x y ^ (alpha : Real) := by
      push_cast
      ring

theorem holderWith_congr
    {X₀ Y₀ : Type*} [PseudoEMetricSpace X₀] [PseudoEMetricSpace Y₀]
    {alpha C : NNReal} {f g : X₀ → Y₀}
    (hf : HolderWith C alpha f) (hfg : ∀ x, f x = g x) :
    HolderWith C alpha g := by
  have h : f = g := funext hfg
  exact h ▸ hf

theorem holderWith_add
    {X₀ Y₀ : Type*} [PseudoEMetricSpace X₀] [SeminormedAddCommGroup Y₀]
    {alpha C D : NNReal} {f g : X₀ → Y₀}
    (hf : HolderWith C alpha f) (hg : HolderWith D alpha g) :
    HolderWith (C + D) alpha (f + g) := by
  intro x y
  simp only [Pi.add_apply, ENNReal.coe_add]
  grw [edist_add_add_le, hf x y, hg x y]
  rw [add_mul]

theorem holderWith_smul_of_eq_zero_outside
    {Q U : Set X} {alpha Kchi Ku Mchi Mu : NNReal}
    (chi : X → Real) (u : X → F)
    (hchi : HolderWith Kchi alpha (Q.domRestrict chi))
    (hu : HolderWith Ku alpha ((Q ∩ U).domRestrict u))
    (hchiNorm : ∀ x, x ∈ Q → x ∈ U → ‖chi x‖ ≤ Mchi)
    (huNorm : ∀ x, x ∈ Q → x ∈ U → ‖u x‖ ≤ Mu)
    (hchiZero : ∀ x, x ∈ Q → x ∉ U → chi x = 0) :
    HolderWith (Mchi * Ku + Mu * Kchi) alpha
      (Q.domRestrict (fun x ↦ chi x • u x)) := by
  intro x y
  rw [edist_dist, edist_dist]
  have hreal : dist (chi x.1 • u x.1) (chi y.1 • u y.1) ≤
      ((Mchi * Ku + Mu * Kchi : NNReal) : Real) *
        dist x y ^ (alpha : Real) := by
    by_cases hxU : x.1 ∈ U
    · by_cases hyU : y.1 ∈ U
      · rw [dist_eq_norm]
        calc
          ‖chi x.1 • u x.1 - chi y.1 • u y.1‖ =
              ‖chi x.1 • (u x.1 - u y.1) +
                (chi x.1 - chi y.1) • u y.1‖ := by
            congr 1
            module
          _ ≤ ‖chi x.1 • (u x.1 - u y.1)‖ +
              ‖(chi x.1 - chi y.1) • u y.1‖ := norm_add_le _ _
          _ ≤ (Mchi : Real) * ((Ku : Real) * dist x y ^ (alpha : Real)) +
              ((Kchi : Real) * dist x y ^ (alpha : Real)) * (Mu : Real) := by
            rw [norm_smul, norm_smul]
            gcongr
            · simpa only [Real.norm_eq_abs] using hchiNorm x.1 x.2 hxU
            · have h := hu.dist_le
                (⟨x.1, ⟨x.2, hxU⟩⟩ : (Q ∩ U : Set X))
                (⟨y.1, ⟨y.2, hyU⟩⟩ : (Q ∩ U : Set X))
              simpa only [Set.domRestrict_apply, Subtype.dist_eq, dist_eq_norm] using h
            · change |chi x.1 - chi y.1| ≤
                (Kchi : Real) * dist x y ^ (alpha : Real)
              simpa only [Set.domRestrict_apply, Real.dist_eq, Subtype.dist_eq] using
                hchi.dist_le x y
            · exact huNorm y.1 y.2 hyU
          _ = ((Mchi * Ku + Mu * Kchi : NNReal) : Real) *
              dist x y ^ (alpha : Real) := by
            push_cast
            ring
      · rw [hchiZero y.1 y.2 hyU, zero_smul, dist_zero_right, norm_smul]
        calc
          ‖chi x.1‖ * ‖u x.1‖ ≤
              ((Kchi : Real) * dist x y ^ (alpha : Real)) * (Mu : Real) := by
            gcongr
            · have hc := hchi.dist_le x y
              simpa only [Set.domRestrict_apply, Real.dist_eq,
                hchiZero y.1 y.2 hyU, sub_zero, Real.norm_eq_abs,
                Subtype.dist_eq] using hc
            · exact huNorm x.1 x.2 hxU
          _ ≤ ((Mchi * Ku + Mu * Kchi : NNReal) : Real) *
              dist x y ^ (alpha : Real) := by
            push_cast
            rw [show (Kchi : Real) * dist x y ^ (alpha : Real) * Mu =
              (Mu * Kchi) * dist x y ^ (alpha : Real) by ring, add_mul]
            exact le_add_of_nonneg_left
              (mul_nonneg (mul_nonneg Mchi.coe_nonneg Ku.coe_nonneg)
                (Real.rpow_nonneg (dist_nonneg : 0 ≤ dist x y) _))
    · rw [hchiZero x.1 x.2 hxU, zero_smul]
      by_cases hyU : y.1 ∈ U
      · rw [dist_zero_left, norm_smul]
        calc
          ‖chi y.1‖ * ‖u y.1‖ ≤
              ((Kchi : Real) * dist x y ^ (alpha : Real)) * (Mu : Real) := by
            gcongr
            · have hc := hchi.dist_le x y
              simpa only [Set.domRestrict_apply, Real.dist_eq,
                hchiZero x.1 x.2 hxU, zero_sub, norm_neg,
                Real.norm_eq_abs, abs_neg, Subtype.dist_eq] using hc
            · exact huNorm y.1 y.2 hyU
          _ ≤ ((Mchi * Ku + Mu * Kchi : NNReal) : Real) *
              dist x y ^ (alpha : Real) := by
            push_cast
            rw [show (Kchi : Real) * dist x y ^ (alpha : Real) * Mu =
              (Mu * Kchi) * dist x y ^ (alpha : Real) by ring, add_mul]
            exact le_add_of_nonneg_left
              (mul_nonneg (mul_nonneg Mchi.coe_nonneg Ku.coe_nonneg)
                (Real.rpow_nonneg (dist_nonneg : 0 ≤ dist x y) _))
      · rw [hchiZero y.1 y.2 hyU, zero_smul, dist_self]
        positivity
  calc
    ENNReal.ofReal (dist (chi x.1 • u x.1) (chi y.1 • u y.1)) ≤
        ENNReal.ofReal (((Mchi * Ku + Mu * Kchi : NNReal) : Real) *
          dist x y ^ (alpha : Real)) := ENNReal.ofReal_le_ofReal hreal
    _ = ((Mchi * Ku + Mu * Kchi : NNReal) : ENNReal) *
        ENNReal.ofReal (dist x y ^ (alpha : Real)) := by
      rw [ENNReal.ofReal_mul (by positivity :
        (0 : Real) ≤ ((Mchi * Ku + Mu * Kchi : NNReal) : Real))]
      congr 1
      exact ENNReal.ofReal_coe_nnreal
    _ = ((Mchi * Ku + Mu * Kchi : NNReal) : ENNReal) *
        ENNReal.ofReal (dist x y) ^ (alpha : Real) := by
      rw [ENNReal.ofReal_rpow_of_nonneg (dist_nonneg) alpha.coe_nonneg]

omit [MetricSpace X] in
theorem norm_smul_le_of_eq_zero_outside
    {Q U : Set X} {Mchi Mu : NNReal}
    (chi : X → Real) (u : X → F)
    (hchiNorm : ∀ x, x ∈ Q → x ∈ U → ‖chi x‖ ≤ Mchi)
    (huNorm : ∀ x, x ∈ Q → x ∈ U → ‖u x‖ ≤ Mu)
    (hchiZero : ∀ x, x ∈ Q → x ∉ U → chi x = 0) :
    ∀ x, x ∈ Q → ‖chi x • u x‖ ≤ Mchi * Mu := by
  intro x hxQ
  by_cases hxU : x ∈ U
  · rw [norm_smul]
    exact mul_le_mul (hchiNorm x hxQ hxU) (huNorm x hxQ hxU)
      (norm_nonneg _) Mchi.coe_nonneg
  · rw [hchiZero x hxQ hxU, zero_smul, norm_zero]
    positivity

def cutoffExtension (chi : X → Real) (f0 : F) (f : X → F) : X → F :=
  fun x ↦ f0 + chi x • (f x - f0)

omit [MetricSpace X] in
@[simp]
theorem cutoffExtension_apply
    (chi : X → Real) (f0 : F) (f : X → F) (x : X) :
    cutoffExtension chi f0 f x = f0 + chi x • (f x - f0) :=
  rfl

omit [MetricSpace X] in
theorem cutoffExtension_eq_of_eq_one
    (chi : X → Real) (f0 : F) (f : X → F) {x : X}
    (hx : chi x = 1) : cutoffExtension chi f0 f x = f x := by
  rw [cutoffExtension_apply, hx, one_smul, add_sub_cancel]

omit [MetricSpace X] in
theorem cutoffExtension_eq_of_eq_zero
    (chi : X → Real) (f0 : F) (f : X → F) {x : X}
    (hx : chi x = 0) : cutoffExtension chi f0 f x = f0 := by
  rw [cutoffExtension_apply, hx, zero_smul, add_zero]

theorem cutoffExtension_holderWith
    {Q U : Set X} {alpha Kchi Kf Mchi Mf : NNReal}
    (chi : X → Real) (f0 : F) (f : X → F)
    (hchi : HolderWith Kchi alpha (Q.domRestrict chi))
    (hf : HolderWith Kf alpha ((Q ∩ U).domRestrict f))
    (hchiNorm : ∀ x, x ∈ Q → x ∈ U → ‖chi x‖ ≤ Mchi)
    (hfNorm : ∀ x, x ∈ Q → x ∈ U → ‖f x‖ ≤ Mf)
    (hchiZero : ∀ x, x ∈ Q → x ∉ U → chi x = 0) :
    HolderWith (Mchi * Kf + (Mf + ‖f0‖₊) * Kchi) alpha
      (Q.domRestrict (cutoffExtension chi f0 f)) := by
  have hdiff : HolderWith Kf alpha
      ((Q ∩ U).domRestrict (fun x ↦ f x - f0)) := by
    intro x y
    simpa only [Set.domRestrict_apply, edist_dist, dist_eq_norm,
      sub_sub_sub_cancel_right] using hf x y
  have hdiffNorm : ∀ x, x ∈ Q → x ∈ U →
      ‖f x - f0‖ ≤ Mf + ‖f0‖₊ := by
    intro x hxQ hxU
    exact (norm_sub_le _ _).trans (add_le_add (hfNorm x hxQ hxU) le_rfl)
  have hproduct := holderWith_smul_of_eq_zero_outside
    (Mu := Mf + ‖f0‖₊)
    chi (fun x ↦ f x - f0) hchi hdiff hchiNorm hdiffNorm hchiZero
  intro x y
  simpa only [cutoffExtension, Set.domRestrict_apply, edist_dist,
    dist_eq_norm, add_sub_add_left_eq_sub] using hproduct x y

omit [MetricSpace X] in
theorem norm_cutoffExtension_le
    {Q U : Set X} {Mchi Mf : NNReal}
    (chi : X → Real) (f0 : F) (f : X → F)
    (hchiNorm : ∀ x, x ∈ Q → x ∈ U → ‖chi x‖ ≤ Mchi)
    (hfNorm : ∀ x, x ∈ Q → x ∈ U → ‖f x‖ ≤ Mf)
    (hchiZero : ∀ x, x ∈ Q → x ∉ U → chi x = 0) :
    ∀ x, x ∈ Q →
      ‖cutoffExtension chi f0 f x‖ ≤
        ‖f0‖₊ + Mchi * (Mf + ‖f0‖₊) := by
  have hdiffNorm : ∀ x, x ∈ Q → x ∈ U →
      ‖f x - f0‖ ≤ Mf + ‖f0‖₊ := by
    intro x hxQ hxU
    exact (norm_sub_le _ _).trans (add_le_add (hfNorm x hxQ hxU) le_rfl)
  have hproduct := norm_smul_le_of_eq_zero_outside
    (Mu := Mf + ‖f0‖₊)
    chi (fun x ↦ f x - f0) hchiNorm hdiffNorm hchiZero
  intro x hxQ
  rw [cutoffExtension_apply]
  exact (norm_add_le _ _).trans
    (add_le_add le_rfl (by simpa using hproduct x hxQ))

theorem holderWith_comp_continuousLinearMap_of_norm_le_one
    {X₀ A B : Type*} [PseudoEMetricSpace X₀]
    [NormedAddCommGroup A] [NormedSpace Real A]
    [NormedAddCommGroup B] [NormedSpace Real B]
    {alpha K : NNReal} {f : X₀ → A}
    (L : A →L[Real] B) (hL : ‖L‖ ≤ 1)
    (hf : HolderWith K alpha f) :
    HolderWith K alpha (fun x ↦ L (f x)) := by
  have hraw := L.lipschitzWith.holderWith.comp hf
  have hraw' : HolderWith (‖L‖₊ * K) alpha (fun x ↦ L (f x)) := by
    change HolderWith (‖L‖₊ * K) alpha (⇑L ∘ f)
    simpa only [NNReal.coe_one, NNReal.rpow_one, one_mul] using hraw
  have hnorm : ‖L‖₊ * K ≤ K := by
    apply mul_le_of_le_one_left zero_le
    exact_mod_cast hL
  exact hraw'.mono hnorm

omit [NormedSpace Real F] in
theorem holderWith_finset_sum
    {X₀ I : Type*} [PseudoEMetricSpace X₀]
    {alpha : NNReal} {K : I → NNReal} {f : I → X₀ → F}
    (s : Finset I) (h : ∀ i ∈ s, HolderWith (K i) alpha (f i)) :
    HolderWith (∑ i ∈ s, K i) alpha (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      change HolderWith 0 alpha (0 : X₀ → F)
      exact HolderWith.zero
  | @insert i s hi ih =>
      have hi' := h i (Finset.mem_insert_self i s)
      have hs' := ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj)
      rw [Finset.sum_insert hi]
      have hfun : (fun x => ∑ j ∈ insert i s, f j x) =
          f i + fun x => ∑ j ∈ s, f j x := by
        funext x
        rw [Finset.sum_insert hi, Pi.add_apply]
      rw [hfun]
      exact holderWith_add hi' hs'

theorem holderWith_of_hasFDerivAt_of_norm_le
    {A : Type*} [NormedAddCommGroup A] [NormedSpace Real A]
    {f : V → A} {df : V → V →L[Real] A}
    {alpha M N : NNReal}
    (halpha0 : 0 ≤ alpha) (halpha1 : alpha ≤ 1)
    (hf : ∀ x, HasFDerivAt f (df x) x)
    (hfnorm : ∀ x, ‖f x‖ ≤ M)
    (hdfnorm : ∀ x, ‖df x‖ ≤ N) :
    HolderWith (max (2 * M) N) alpha f := by
  have hlip : LipschitzWith N f := by
    apply lipschitzWith_of_nnnorm_fderiv_le (𝕜 := Real)
    · exact fun x ↦ (hf x).differentiableAt
    · intro x
      rw [(hf x).fderiv]
      exact_mod_cast hdfnorm x
  have hzero : HolderWith (2 * M) 0 f :=
    holderWith_zero_of_norm_le hfnorm
  exact hzero.of_le_of_le hlip.holderWith halpha0 halpha1

theorem eHolderSeminormOn_smul_le
    {s : Set X} {alpha C D M N : NNReal}
    {f : X → Real} {g : X → F}
    (hf : HolderWith C alpha (s.domRestrict f))
    (hg : HolderWith D alpha (s.domRestrict g))
    (hfnorm : ∀ x ∈ s, ‖f x‖ ≤ M)
    (hgnorm : ∀ x ∈ s, ‖g x‖ ≤ N) :
    eHolderSeminormOn alpha s (f • g) ≤ M * D + N * C := by
  apply HolderWith.eHolderNorm_le
  have hproduct := holderWith_smul_of_norm_le hf hg
    (fun x ↦ hfnorm x x.2) (fun x ↦ hgnorm x x.2)
  change HolderWith (M * D + N * C) alpha
    (s.domRestrict f • s.domRestrict g)
  exact hproduct

end DifferentialGeometry.Analysis.Schauder

end
end
-- ====== end DifferentialGeometry/Analysis/Schauder/Holder/Localization.lean ======
