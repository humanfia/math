module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Poincare.Geometrization.Chapter04.RadialContraction

@[expose] public section

/-!
# GC blueprint, Chapter 4: the analytic normalization at curvature zero

AC35 removes the apparent singularities of `sinh u / u` and
`(cosh u - 1) / u²`.  Their values at zero are respectively one and one
half.  The first extension is continuous by the derivative of `sinh`;
the second is one half of the square of the first at `u/2`, by the
hyperbolic half-angle identity.  This proves the actual limits without
excluding zero values of the curvature parameter along the sequence.

The final section fixes the Euclidean cosine and angle conventions,
including zero radial sides, for comparison with the scaled hyperbolic
formulas.  No strictness of the triangle inequalities is imposed.
-/

open Filter Set
open scoped Topology

namespace Poincare.Geometrization.Chapter04

noncomputable section

/-- `sinh u / u`, continuously extended by the value one at zero. -/
def normalizedSinh : ℝ → ℝ :=
  Function.update (fun u ↦ Real.sinh u / u) 0 1

/-- `(cosh u - 1) / u²`, continuously extended by the value one half
at zero. -/
def normalizedCosh : ℝ → ℝ :=
  Function.update (fun u ↦ (Real.cosh u - 1) / u ^ 2) 0 (1 / 2)

@[simp] theorem normalizedSinh_zero : normalizedSinh 0 = 1 := by
  simp [normalizedSinh]

@[simp] theorem normalizedCosh_zero : normalizedCosh 0 = 1 / 2 := by
  simp [normalizedCosh]

theorem normalizedSinh_of_ne_zero {u : ℝ} (hu : u ≠ 0) :
    normalizedSinh u = Real.sinh u / u := by
  simp [normalizedSinh, hu]

theorem normalizedCosh_of_ne_zero {u : ℝ} (hu : u ≠ 0) :
    normalizedCosh u = (Real.cosh u - 1) / u ^ 2 := by
  simp [normalizedCosh, hu]

/-- The normalized sinh identity also holds at the removable singularity. -/
theorem mul_normalizedSinh (u : ℝ) :
    u * normalizedSinh u = Real.sinh u := by
  by_cases hu : u = 0
  · simp [hu]
  rw [normalizedSinh_of_ne_zero hu]
  field_simp

/-- The normalized cosh identity also holds at the removable singularity. -/
theorem sq_mul_normalizedCosh (u : ℝ) :
    u ^ 2 * normalizedCosh u = Real.cosh u - 1 := by
  by_cases hu : u = 0
  · simp [hu]
  rw [normalizedCosh_of_ne_zero hu]
  field_simp

/-- The derivative of sinh at zero proves continuity of its normalized
extension at zero, rather than merely a limit on the positive ray. -/
theorem continuousAt_normalizedSinh_zero : ContinuousAt normalizedSinh 0 := by
  simpa only [Real.sinh_zero, Real.cosh_zero, sub_zero, normalizedSinh] using
    (Real.hasDerivAt_sinh 0).continuousAt_div

theorem continuous_normalizedSinh : Continuous normalizedSinh := by
  rw [continuous_iff_continuousAt]
  intro u
  by_cases hu : u = 0
  · simpa only [hu] using continuousAt_normalizedSinh_zero
  rw [normalizedSinh, continuousAt_update_of_ne hu]
  exact Real.continuous_sinh.continuousAt.div continuousAt_id hu

/-- The half-angle identity reduces the second-order removable singularity
to the first-order one. -/
theorem normalizedCosh_eq_half_mul_sq (u : ℝ) :
    normalizedCosh u = (1 / 2) * normalizedSinh (u / 2) ^ 2 := by
  by_cases hu : u = 0
  · simp [hu]
  rw [normalizedCosh_of_ne_zero hu,
    normalizedSinh_of_ne_zero (div_ne_zero hu (by norm_num)),
    cosh_sub_one_eq_two_mul_sinh_sq_half]
  field_simp

theorem continuous_normalizedCosh : Continuous normalizedCosh := by
  have h : normalizedCosh = fun u ↦ (1 / 2) * normalizedSinh (u / 2) ^ 2 :=
    funext normalizedCosh_eq_half_mul_sq
  rw [h]
  exact continuous_const.mul
    ((continuous_normalizedSinh.comp (continuous_id.div_const 2)).pow 2)

theorem continuousAt_normalizedCosh_zero : ContinuousAt normalizedCosh 0 :=
  continuous_normalizedCosh.continuousAt

/-- First actual removable-singularity limit, valid over an arbitrary
filter and allowing the input to equal zero. -/
theorem tendsto_normalizedSinh_zero
    {ι : Type*} {l : Filter ι} {u : ι → ℝ}
    (hu : Tendsto u l (𝓝 0)) :
    Tendsto (fun i ↦ normalizedSinh (u i)) l (𝓝 1) := by
  simpa only [normalizedSinh_zero, Function.comp_def] using
    continuousAt_normalizedSinh_zero.tendsto.comp hu

/-- Second actual removable-singularity limit, including zero inputs. -/
theorem tendsto_normalizedCosh_zero
    {ι : Type*} {l : Filter ι} {u : ι → ℝ}
    (hu : Tendsto u l (𝓝 0)) :
    Tendsto (fun i ↦ normalizedCosh (u i)) l (𝓝 (1 / 2)) := by
  simpa only [normalizedCosh_zero, Function.comp_def] using
    continuousAt_normalizedCosh_zero.tendsto.comp hu

/-- The unextended sinh quotient has the stated punctured limit. -/
theorem tendsto_sinh_div_nhdsNE_zero :
    Tendsto (fun u : ℝ ↦ Real.sinh u / u) (𝓝[≠] 0) (𝓝 1) := by
  apply (tendsto_normalizedSinh_zero
    (show Tendsto (fun u : ℝ ↦ u) (𝓝[≠] 0) (𝓝 0) from nhdsWithin_le_nhds)).congr'
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact normalizedSinh_of_ne_zero hu

/-- The unextended cosh quotient has the stated punctured limit. -/
theorem tendsto_cosh_sub_one_div_sq_nhdsNE_zero :
    Tendsto (fun u : ℝ ↦ (Real.cosh u - 1) / u ^ 2) (𝓝[≠] 0) (𝓝 (1 / 2)) := by
  apply (tendsto_normalizedCosh_zero
    (show Tendsto (fun u : ℝ ↦ u) (𝓝[≠] 0) (𝓝 0) from nhdsWithin_le_nhds)).congr'
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact normalizedCosh_of_ne_zero hu

/-- Curvature `-κ` scales side lengths by `sqrt κ`.  This product tends
to zero when the unscaled side has any finite limit. -/
theorem tendsto_sqrt_mul_zero
    {ι : Type*} {l : Filter ι} {κ a : ι → ℝ} {a₀ : ℝ}
    (hκ : Tendsto κ l (𝓝 0)) (ha : Tendsto a l (𝓝 a₀)) :
    Tendsto (fun i ↦ Real.sqrt (κ i) * a i) l (𝓝 0) := by
  simpa only [Real.sqrt_zero, zero_mul] using hκ.sqrt.mul ha

theorem tendsto_normalizedSinh_sqrt_mul
    {ι : Type*} {l : Filter ι} {κ a : ι → ℝ} {a₀ : ℝ}
    (hκ : Tendsto κ l (𝓝 0)) (ha : Tendsto a l (𝓝 a₀)) :
    Tendsto (fun i ↦ normalizedSinh (Real.sqrt (κ i) * a i)) l (𝓝 1) :=
  tendsto_normalizedSinh_zero (tendsto_sqrt_mul_zero hκ ha)

theorem tendsto_normalizedCosh_sqrt_mul
    {ι : Type*} {l : Filter ι} {κ a : ι → ℝ} {a₀ : ℝ}
    (hκ : Tendsto κ l (𝓝 0)) (ha : Tendsto a l (𝓝 a₀)) :
    Tendsto (fun i ↦ normalizedCosh (Real.sqrt (κ i) * a i)) l (𝓝 (1 / 2)) :=
  tendsto_normalizedCosh_zero (tendsto_sqrt_mul_zero hκ ha)

/-- The square of the curvature length scale is the curvature parameter,
not its square. -/
theorem sqrt_mul_sq {κ : ℝ} (hκ : 0 ≤ κ) (a : ℝ) :
    (Real.sqrt κ * a) ^ 2 = κ * a ^ 2 := by
  rw [mul_pow, Real.sq_sqrt hκ]

/-- Euclidean cosine law with the same zero-radial-side convention as
`hyperbolicComparisonCosine`. -/
def euclideanComparisonCosine (a b c : ℝ) : ℝ :=
  if a = 0 ∨ b = 0 then 1 else (a ^ 2 + b ^ 2 - c ^ 2) / (2 * a * b)

/-- Euclidean comparison angle of a side-length triple. -/
def euclideanComparisonAngleOfSides (a b c : ℝ) : ℝ :=
  Real.arccos (euclideanComparisonCosine a b c)

/-- Euclidean comparison angle of three points in any pseudometric space. -/
def euclideanComparisonAngle
    {X : Type*} [PseudoMetricSpace X] (q x y : X) : ℝ :=
  euclideanComparisonAngleOfSides (dist q x) (dist q y) (dist x y)

theorem euclideanComparisonCosine_of_ne_zero
    {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    euclideanComparisonCosine a b c = (a ^ 2 + b ^ 2 - c ^ 2) / (2 * a * b) := by
  simp only [euclideanComparisonCosine, ite_eq_right (not_or_intro ha hb)]

@[simp] theorem euclideanComparisonCosine_zero_left (b c : ℝ) :
    euclideanComparisonCosine 0 b c = 1 := by
  simp [euclideanComparisonCosine]

@[simp] theorem euclideanComparisonCosine_zero_right (a c : ℝ) :
    euclideanComparisonCosine a 0 c = 1 := by
  simp [euclideanComparisonCosine]

theorem euclideanComparisonAngleOfSides_nonneg (a b c : ℝ) :
    0 ≤ euclideanComparisonAngleOfSides a b c := Real.arccos_nonneg _

theorem euclideanComparisonAngleOfSides_le_pi (a b c : ℝ) :
    euclideanComparisonAngleOfSides a b c ≤ Real.pi := Real.arccos_le_pi _

theorem euclideanComparisonAngle_nonneg
    {X : Type*} [PseudoMetricSpace X] (q x y : X) :
    0 ≤ euclideanComparisonAngle q x y := euclideanComparisonAngleOfSides_nonneg _ _ _

theorem euclideanComparisonAngle_le_pi
    {X : Type*} [PseudoMetricSpace X] (q x y : X) :
    euclideanComparisonAngle q x y ≤ Real.pi := euclideanComparisonAngleOfSides_le_pi _ _ _

end

end Poincare.Geometrization.Chapter04
