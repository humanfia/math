import Mathlib
import ChallengeDeps

set_option linter.unusedSectionVars false

open Bundle
open scoped Manifold ContDiff

namespace Submission.Obl.SphereFlow__Blowup__quantitative_schur_normalization

/-- A curvature of absolute value one that is less than one away from a
nonnegative number has positive sign. -/
lemma curvature_one_of_nonnegative_roundness {K κ ε : ℝ}
    (hK : |K| = 1) (hκ : 0 ≤ κ) (hε : ε < 1) (hround : |K - κ| ≤ ε) :
    K = 1 := by
  rcases le_total 0 K with h | h
  · simpa [abs_of_nonneg h] using hK
  · rw [abs_of_nonpos h] at hK
    have hh := (abs_le.mp hround).1
    linarith

/-- An additive normalization loses at most a second copy of the approximation error. -/
lemma shift_error {K p p₀ η : ℝ} (hK : |K - p| ≤ η) (hp₀ : |p₀ - 1| ≤ η) :
    |K - (p + (1 - p₀))| ≤ 2 * η := by
  calc
    |K - (p + (1 - p₀))| = |(K - p) + (p₀ - 1)| := by congr 1; ring
    _ ≤ |K - p| + |p₀ - 1| := abs_add_le _ _
    _ ≤ 2 * η := by linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

abbrev SmoothField (X : (x : M) → TangentSpace I x) : Prop :=
  ContMDiff I I.tangent ∞ (fun x : M => Bundle.TotalSpace.mk' E x (X x))

/-- Normalizing by a constant shift leaves the differential unchanged. -/
lemma mvfderiv_shift (p : M → ℝ) (hp : ContMDiff I 𝓘(ℝ, ℝ) ∞ p)
    (a : ℝ) (x : M) :
    mvfderiv I (fun y => p y + a) x = mvfderiv I p x := by
  rw [mvfderiv_fun_add ((hp x).mdifferentiableAt (by simp)) mdifferentiableAt_const,
    mvfderiv_const, add_zero]

/-- Exact normalization of an approximate sectional-curvature function.
The original metric can be retained: adding a constant to the approximant
changes its sectional error by at most the error at the normalizing point. -/
theorem normalize_by_shift
    (h : RiemannianMetric (TangentSpace I : M → Type _))
    (A : CovariantDerivative I E (TangentSpace I : M → Type _))
    (p : M → ℝ) (hp : ContMDiff I 𝓘(ℝ, ℝ) ∞ p)
    (x₀ : M) (η δ : ℝ) (hp₀ : |p x₀ - 1| ≤ η)
    (hsec : ∀ X Y : (x : M) → TangentSpace I x,
      SmoothField X → SmoothField Y → ∀ x : M,
      h.inner x (X x) (X x) = 1 → h.inner x (Y x) (Y x) = 1 →
      h.inner x (X x) (Y x) = 0 →
      |h.inner x (LeanEval.Geometry.SphereTheorem.curv A X Y Y x) (X x) - p x| ≤ η)
    (hgrad : ∀ (x : M) (v : TangentSpace I x), h.inner x v v = 1 →
      |mvfderiv I p x v| ≤ δ) :
    ∃ q : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ q ∧ (∃ x : M, q x = 1) ∧
      (∀ X Y : (x : M) → TangentSpace I x,
        SmoothField X → SmoothField Y → ∀ x : M,
        h.inner x (X x) (X x) = 1 → h.inner x (Y x) (Y x) = 1 →
        h.inner x (X x) (Y x) = 0 →
        |h.inner x (LeanEval.Geometry.SphereTheorem.curv A X Y Y x) (X x) - q x| ≤ 2 * η) ∧
      (∀ (x : M) (v : TangentSpace I x), h.inner x v v = 1 →
        |mvfderiv I q x v| ≤ δ) := by
  refine ⟨fun x => p x + (1 - p x₀), hp.add contMDiff_const, ⟨x₀, by ring⟩, ?_, ?_⟩
  · intro X Y hX hY x hXX hYY hXY
    exact shift_error (hsec X Y hX hY x hXX hYY hXY) hp₀
  · intro x v hv
    rw [mvfderiv_shift p hp]
    exact hgrad x v hv

/-- The conclusion of the quantitative Schur theorem follows from a smooth
approximation and its gradient estimate, using scale one. -/
theorem conclusion_of_approximation
    (h : RiemannianMetric (TangentSpace I : M → Type _))
    (A : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hsmooth : ∀ X Y : (x : M) → TangentSpace I x,
      SmoothField X → SmoothField Y →
      ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x : M => h.inner x (X x) (Y x)))
    (htor : A.torsion = 0)
    (hmet : @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
      (Bundle.RiemannianBundle.mk h) A)
    (ε η δ : ℝ) (hε : ε < 1) (hη : 2 * η ≤ δ)
    (hmax : ∃ x : M, ∃ X Y : (x : M) → TangentSpace I x,
      SmoothField X ∧ SmoothField Y ∧
      h.inner x (X x) (X x) = 1 ∧ h.inner x (Y x) (Y x) = 1 ∧
      h.inner x (X x) (Y x) = 0 ∧
      |h.inner x (LeanEval.Geometry.SphereTheorem.curv A X Y Y x) (X x)| = 1)
    (hround : ∀ x : M, ∃ κ : ℝ, 0 ≤ κ ∧
      ∀ X Y : (x : M) → TangentSpace I x,
        SmoothField X → SmoothField Y →
        h.inner x (X x) (X x) = 1 → h.inner x (Y x) (Y x) = 1 →
        h.inner x (X x) (Y x) = 0 →
        |h.inner x (LeanEval.Geometry.SphereTheorem.curv A X Y Y x) (X x) - κ| ≤ ε)
    (p : M → ℝ) (hp : ContMDiff I 𝓘(ℝ, ℝ) ∞ p)
    (hsec : ∀ X Y : (x : M) → TangentSpace I x,
      SmoothField X → SmoothField Y → ∀ x : M,
      h.inner x (X x) (X x) = 1 → h.inner x (Y x) (Y x) = 1 →
      h.inner x (X x) (Y x) = 0 →
      |h.inner x (LeanEval.Geometry.SphereTheorem.curv A X Y Y x) (X x) - p x| ≤ η)
    (hgrad : ∀ (x : M) (v : TangentSpace I x), h.inner x v v = 1 →
      |mvfderiv I p x v| ≤ δ) :
    ∃ c : ℝ, 0 < c ∧
      ∃ (hnew : RiemannianMetric (TangentSpace I : M → Type _)) (q : M → ℝ),
      (∀ (x : M) (v w : TangentSpace I x), hnew.inner x v w = c * h.inner x v w) ∧
      (∀ X Y : (x : M) → TangentSpace I x,
        SmoothField X → SmoothField Y →
        ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x : M => hnew.inner x (X x) (Y x))) ∧
      A.torsion = 0 ∧
      @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
        (Bundle.RiemannianBundle.mk hnew) A ∧
      ContMDiff I 𝓘(ℝ, ℝ) ∞ q ∧ (∃ x : M, q x = 1) ∧
      (∀ X Y : (x : M) → TangentSpace I x,
        SmoothField X → SmoothField Y → ∀ x : M,
        hnew.inner x (X x) (X x) = 1 → hnew.inner x (Y x) (Y x) = 1 →
        hnew.inner x (X x) (Y x) = 0 →
        |hnew.inner x (LeanEval.Geometry.SphereTheorem.curv A X Y Y x) (X x) - q x| ≤ δ) ∧
      (∀ (x : M) (v : TangentSpace I x), hnew.inner x v v = 1 →
        |mvfderiv I q x v| ≤ δ) := by
  obtain ⟨x₀, X, Y, hX, hY, hXX, hYY, hXY, hK⟩ := hmax
  obtain ⟨κ, hκ, hk⟩ := hround x₀
  have hone := curvature_one_of_nonnegative_roundness hK hκ hε
    (hk X Y hX hY hXX hYY hXY)
  have hp₀ : |p x₀ - 1| ≤ η := by
    have hh := hsec X Y hX hY x₀ hXX hYY hXY
    rw [hone, abs_sub_comm] at hh
    exact hh
  obtain ⟨q, hq, hqone, hqsec, hqgrad⟩ :=
    normalize_by_shift h A p hp x₀ η δ hp₀ hsec hgrad
  refine ⟨1, zero_lt_one, h, q, ?_, hsmooth, htor, hmet, hq, hqone, ?_, hqgrad⟩
  · intro x v w
    simp
  · intro X Y hX hY x hXX hYY hXY
    exact (hqsec X Y hX hY x hXX hYY hXY).trans hη

end Submission.Obl.SphereFlow__Blowup__quantitative_schur_normalization
