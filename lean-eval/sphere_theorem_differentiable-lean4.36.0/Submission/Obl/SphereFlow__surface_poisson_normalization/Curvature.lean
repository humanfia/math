import Submission.Obl.SphereFlow__surface_poisson_normalization.Algebra
import Submission.Obl.SphereFlow__PIC2__curvature_compact.Geometry

set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

open Bundle Filter
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__surface_poisson_normalization

open Submission.Obl.SphereFlow__quarter_pinched_pic2
open Submission.Obl.SphereFlow__PIC2__curvature_compact

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

/-- Every point of a surface admits a pair of global smooth fields that is
orthonormal at that point. No globally nonvanishing frame is required. -/
lemma exists_orthonormal_fields (hdim : Module.finrank ℝ E = 2) (x : M) :
    ∃ X Y : Fields I M,
      metricForm x X X = 1 ∧ metricForm x Y Y = 1 ∧ metricForm x X Y = 0 := by
  let b : OrthonormalBasis (Fin 2) ℝ (TangentSpace I x) :=
    (stdOrthonormalBasis ℝ (TangentSpace I x)).reindex (finCongr hdim)
  obtain ⟨X, hX, hXx⟩ := Submission.Seed.SphereBridge.exists_smooth_vectorField_eq (b 0)
  obtain ⟨Y, hY, hYx⟩ := Submission.Seed.SphereBridge.exists_smooth_vectorField_eq (b 1)
  refine ⟨⟨X, hX⟩, ⟨Y, hY⟩, ?_, ?_, ?_⟩
  · change inner ℝ (X x) (X x) = 1
    rw [hXx]
    exact b.inner_eq_one 0
  · change inner ℝ (Y x) (Y x) = 1
    rw [hYx]
    exact b.inner_eq_one 1
  · change inner ℝ (X x) (Y x) = 0
    rw [hXx, hYx]
    exact b.orthonormal.inner_eq_zero (by decide : (0 : Fin 2) ≠ 1)

/-- The Gram determinant of two smooth tangent fields. -/
noncomputable def gram (X Y : Fields I M) : Scalars I M :=
  pairing X X * pairing Y Y - pairing X Y * pairing X Y

@[simp] lemma gram_apply (X Y : Fields I M) (x : M) :
    gram X Y x = inner ℝ (X x) (X x) * inner ℝ (Y x) (Y x) -
      inner ℝ (X x) (Y x) ^ 2 := by
  simp [gram, pow_two]

variable [Nontrivial E]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
  (htor : cov.torsion = 0)
  (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible cov)

include htor hmet

/-- On a real surface all sectional curvature numerators at a point are one
scalar times the corresponding Gram determinant. -/
lemma exists_gaussian_at (hdim : Module.finrank ℝ E = 2) (x : M) :
    ∃ k : ℝ, ∀ X Y : Fields I M,
      curvatureForm cov x X Y Y X = k * gram X Y x := by
  let b : OrthonormalBasis (Fin 2) ℝ (TangentSpace I x) :=
    (stdOrthonormalBasis ℝ (TangentSpace I x)).reindex (finCongr hdim)
  obtain ⟨U, hU, hUx⟩ := Submission.Seed.SphereBridge.exists_smooth_vectorField_eq (b 0)
  obtain ⟨V, hV, hVx⟩ := Submission.Seed.SphereBridge.exists_smooth_vectorField_eq (b 1)
  let U' : Fields I M := ⟨U, hU⟩
  let V' : Fields I M := ⟨V, hV⟩
  let Z (W : Fields I M) : Fields I M := b.repr (W x) 0 • U' + b.repr (W x) 1 • V'
  have hZ (W : Fields I M) : Z W x = W x := by
    change b.repr (W x) 0 • U x + b.repr (W x) 1 • V x = W x
    rw [hUx, hVx]
    simpa only [Fin.sum_univ_two] using b.sum_repr (W x)
  refine ⟨curvatureForm cov x U' V' V' U', ?_⟩
  intro X Y
  calc
    curvatureForm cov x X Y Y X = curvatureForm cov x (Z X) (Z Y) (Z Y) (Z X) :=
      curvatureForm_congr cov htor hmet x (hZ X).symm (hZ Y).symm (hZ Y).symm (hZ X).symm
    _ = (b.repr (X x) 0 * b.repr (Y x) 1 - b.repr (X x) 1 * b.repr (Y x) 0) ^ 2 *
        curvatureForm cov x U' V' V' U' :=
      alternating_pair_expansion (curvatureForm cov x) (curvatureForm_first cov x)
        (curvatureForm_last' cov htor hmet x) U' V' _ _ _ _
    _ = curvatureForm cov x U' V' V' U' * gram X Y x := by
      rw [gram_apply, gram_eq_det_sq b]
      ring

/-- The field formula for Gaussian curvature defines a smooth scalar function.
Smoothness follows locally by dividing one fixed smooth curvature numerator by
its nonzero Gram determinant. -/
lemma exists_smooth_gaussianCurvature (hdim : Module.finrank ℝ E = 2) :
    ∃ K : M → ℝ, ContMDiff I (modelWithCornersSelf ℝ ℝ) ∞ K ∧
      ∀ (X Y : Fields I M) (x : M),
        curvatureForm cov x X Y Y X = K x * gram X Y x := by
  classical
  choose K hK using exists_gaussian_at cov htor hmet hdim
  refine ⟨K, ?_, fun X Y x ↦ hK x X Y⟩
  intro x
  obtain ⟨X, Y, hX, hY, hXY⟩ := exists_orthonormal_fields (I := I) hdim x
  have hgram : gram X Y x = 1 := by
    change inner ℝ (X x) (X x) = 1 at hX
    change inner ℝ (Y x) (Y x) = 1 at hY
    change inner ℝ (X x) (Y x) = 0 at hXY
    simp only [gram_apply, hX, hY, hXY]
    norm_num
  have hden : gram X Y x ≠ 0 := by rw [hgram]; norm_num
  have hnum : ContMDiff I (modelWithCornersSelf ℝ ℝ) ∞
      (fun y ↦ curvatureForm cov y X Y Y X) := (pairing (curvature cov X Y Y) X).contMDiff
  have hquot := (hnum x).div₀ ((gram X Y).contMDiff x) hden
  apply hquot.congr_of_eventuallyEq
  filter_upwards [(gram X Y).contMDiff.continuous.continuousAt.eventually_ne hden] with y hy
  exact (eq_div_iff hy).mpr (hK y X Y).symm

/-- Strict sectional positivity is strict positivity of the scalar Gaussian
curvature supplied by the preceding construction. -/
lemma exists_positive_smooth_gaussianCurvature (hdim : Module.finrank ℝ E = 2)
    (hpos : ∀ X Y : Fields I M, ∀ x : M,
      metricForm x X X = 1 → metricForm x Y Y = 1 → metricForm x X Y = 0 →
      0 < curvatureForm cov x X Y Y X) :
    ∃ K : M → ℝ, ContMDiff I (modelWithCornersSelf ℝ ℝ) ∞ K ∧
      (∀ x, 0 < K x) ∧ ∀ (X Y : Fields I M) (x : M),
        curvatureForm cov x X Y Y X = K x * gram X Y x := by
  obtain ⟨K, hK, hform⟩ := exists_smooth_gaussianCurvature cov htor hmet hdim
  refine ⟨K, hK, ?_, hform⟩
  intro x
  obtain ⟨X, Y, hX, hY, hXY⟩ := exists_orthonormal_fields (I := I) hdim x
  have hp := hpos X Y x hX hY hXY
  have hg : gram X Y x = 1 := by
    change inner ℝ (X x) (X x) = 1 at hX
    change inner ℝ (Y x) (Y x) = 1 at hY
    change inner ℝ (X x) (Y x) = 0 at hXY
    simp only [gram_apply, hX, hY, hXY]
    norm_num
  simpa only [hform X Y x, hg, mul_one] using hp

end Submission.Obl.SphereFlow__surface_poisson_normalization
