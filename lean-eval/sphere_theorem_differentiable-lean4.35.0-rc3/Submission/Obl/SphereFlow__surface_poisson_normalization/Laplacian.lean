import Submission.Obl.SphereFlow__surface_poisson_normalization.Curvature
import Submission.Obl.SphereFlow__surface_poisson_normalization.Hessian
import Submission.Obl.SphereFlow__surface_poisson_normalization.TraceAlgebra

set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

open Bundle Filter
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__surface_poisson_normalization

open Submission.Obl.SphereFlow__quarter_pinched_pic2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [Nontrivial E]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]

/-- The numerator of the inverse-metric contraction of the Hessian in a pair
of fields. Dividing by the Gram determinant gives the Laplacian wherever the
pair is a basis. -/
noncomputable def traceNumerator (f : Scalars I M) (X Y : Fields I M) : Scalars I M :=
  pairing Y Y * hessian cov f X X -
    ((2 : ℝ) • pairing X Y) * hessian cov f X Y + pairing X X * hessian cov f Y Y

@[simp] lemma traceNumerator_apply (f : Scalars I M) (X Y : Fields I M) (x : M) :
    traceNumerator cov f X Y x =
      inner ℝ (Y x) (Y x) * hessian cov f X X x -
      2 * inner ℝ (X x) (Y x) * hessian cov f X Y x +
      inner ℝ (X x) (X x) * hessian cov f Y Y x := by
  simp [traceNumerator, mul_assoc]

variable (htor : cov.torsion = 0)
include htor

lemma exists_laplacian_at (hdim : Module.finrank ℝ E = 2) (f : Scalars I M) (x : M) :
    ∃ l : ℝ, ∀ X Y : Fields I M,
      traceNumerator cov f X Y x = l * gram X Y x := by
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
  let Q := hessianForm cov htor f x
  have hQ (X Y : Fields I M) : Q X Y = Q (Z X) (Z Y) :=
    hessian_congr cov htor f X Y (Z X) (Z Y) x (hZ X).symm (hZ Y).symm
  have hsymm (X Y : Fields I M) : Q X Y = Q Y X :=
    congrArg (fun a : Scalars I M ↦ a x) (hessian_symm cov htor f X Y)
  refine ⟨Q U' U' + Q V' V', ?_⟩
  intro X Y
  have hcalc := bilinear_trace_expansion Q hsymm U' V'
    (b.repr (X x) 0) (b.repr (X x) 1) (b.repr (Y x) 0) (b.repr (Y x) 1)
  calc
    traceNumerator cov f X Y x =
      ((b.repr (Y x) 0) ^ 2 + (b.repr (Y x) 1) ^ 2) * Q (Z X) (Z X) -
      2 * (b.repr (X x) 0 * b.repr (Y x) 0 + b.repr (X x) 1 * b.repr (Y x) 1) *
        Q (Z X) (Z Y) +
      ((b.repr (X x) 0) ^ 2 + (b.repr (X x) 1) ^ 2) * Q (Z Y) (Z Y) := by
        rw [traceNumerator_apply]
        change inner ℝ (Y x) (Y x) * Q X X -
          2 * inner ℝ (X x) (Y x) * Q X Y + inner ℝ (X x) (X x) * Q Y Y = _
        rw [inner_eq_coordinates_two b (Y x) (Y x),
          inner_eq_coordinates_two b (X x) (Y x),
          inner_eq_coordinates_two b (X x) (X x), hQ X X, hQ X Y, hQ Y Y]
        simp only [pow_two]
    _ = (b.repr (X x) 0 * b.repr (Y x) 1 - b.repr (X x) 1 * b.repr (Y x) 0) ^ 2 *
        (Q U' U' + Q V' V') := hcalc
    _ = (Q U' U' + Q V' V') * gram X Y x := by
      rw [gram_apply, gram_eq_det_sq b]
      ring

/-- A smooth scalar Laplacian exists, with exactly the orthonormal-field
formula used in the frozen Poisson statement. -/
lemma exists_smooth_laplacian (hdim : Module.finrank ℝ E = 2) (f : Scalars I M) :
    ∃ l : Scalars I M, ∀ (X Y : Fields I M) (x : M),
      metricForm x X X = 1 → metricForm x Y Y = 1 → metricForm x X Y = 0 →
      hessian cov f X X x + hessian cov f Y Y x = l x := by
  classical
  choose l hl using exists_laplacian_at cov htor hdim f
  have hsmooth : ContMDiff I (modelWithCornersSelf ℝ ℝ) ∞ l := by
    intro x
    obtain ⟨X, Y, hX, hY, hXY⟩ := exists_orthonormal_fields (I := I) hdim x
    have hg : gram X Y x = 1 := by
      change inner ℝ (X x) (X x) = 1 at hX
      change inner ℝ (Y x) (Y x) = 1 at hY
      change inner ℝ (X x) (Y x) = 0 at hXY
      simp only [gram_apply, hX, hY, hXY]
      norm_num
    have hden : gram X Y x ≠ 0 := by rw [hg]; norm_num
    have hquot := ((traceNumerator cov f X Y).contMDiff x).div₀ ((gram X Y).contMDiff x) hden
    apply hquot.congr_of_eventuallyEq
    filter_upwards [(gram X Y).contMDiff.continuous.continuousAt.eventually_ne hden] with y hy
    exact (eq_div_iff hy).mpr (hl y X Y).symm
  refine ⟨⟨l, hsmooth⟩, ?_⟩
  intro X Y x hX hY hXY
  change hessian cov f X X x + hessian cov f Y Y x = l x
  have heq := hl x X Y
  change inner ℝ (X x) (X x) = 1 at hX
  change inner ℝ (Y x) (Y x) = 1 at hY
  change inner ℝ (X x) (Y x) = 0 at hXY
  simpa only [traceNumerator_apply, gram_apply, hX, hY, hXY, one_mul,
    mul_one, mul_zero, zero_mul, zero_pow (by decide : 2 ≠ 0), sub_zero] using heq

end Submission.Obl.SphereFlow__surface_poisson_normalization
