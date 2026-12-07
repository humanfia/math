import Submission.Obl.SphereFlow__IsoperimetricComparison__curvature_bound.NormalPatch

open Bundle CovariantDerivative VectorField LeanEval.Geometry.SphereTheorem Set Filter MeasureTheory
open scoped Manifold ContDiff Topology

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section

namespace Submission.Obl.SphereFlow__IsoperimetricComparison__curvature_bound

open Submission.Obl.SphereFlow__conformal_surface_rounding

lemma sqrt_scaled_determinant (a b c t : ℝ) (ht : 0 ≤ t) :
    Real.sqrt ((t * a) * (t * b) - (t * c) ^ 2) = t * Real.sqrt (a * b - c ^ 2) := by
  rw [show (t * a) * (t * b) - (t * c) ^ 2 = t ^ 2 * (a * b - c ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

def weightedDiskArea (g : RiemannianMetric (TangentSpace I : M → Type _))
    (u : M → ℝ) (F : ℝ × ℝ → M) : ℝ :=
  ∫ p in unitDisk, Real.exp (2 * u (F p)) *
    Real.sqrt (diskGram g F p e₁ e₁ * diskGram g F p e₂ e₂ - diskGram g F p e₁ e₂ ^ 2)

def weightedDiskLength (g : RiemannianMetric (TangentSpace I : M → Type _))
    (u : M → ℝ) (F : ℝ × ℝ → M) : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.exp (u (F (circle θ))) *
    Real.sqrt (diskGram g F (circle θ) (circleTangent θ) (circleTangent θ))

def WeightedDiskComparison (g : RiemannianMetric (TangentSpace I : M → Type _))
    (u : M → ℝ) (k z : ℝ) : Prop :=
  ∀ F : ℝ × ℝ → M,
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ F {p | p.1 ^ 2 + p.2 ^ 2 < 2} →
    InjOn F unitDisk →
    (∀ p ∈ unitDisk, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I F p)) →
    16 * Real.pi ^ 2 / k * rosenauProfile z (k * weightedDiskArea g u F / (4 * Real.pi)) ≤
      weightedDiskLength g u F ^ 2

variable [RiemannianBundle (TangentSpace I : M → Type _)]

lemma diskGram_confMetric (u : M → ℝ) (F : ℝ × ℝ → M) (p a b : ℝ × ℝ) :
    diskGram (confMetric I u) F p a b = Real.exp (2 * u (F p)) *
      diskGram (RiemannianBundle.g : RiemannianMetric (TangentSpace I : M → Type _)) F p a b := rfl

lemma diskArea_confMetric (u : M → ℝ) (F : ℝ × ℝ → M) :
    diskArea (confMetric I u) F = weightedDiskArea
      (RiemannianBundle.g : RiemannianMetric (TangentSpace I : M → Type _)) u F := by
  unfold diskArea weightedDiskArea
  apply setIntegral_congr_fun unitDisk_isClosed.measurableSet
  intro p _
  dsimp only
  rw [diskGram_confMetric, diskGram_confMetric, diskGram_confMetric]
  exact sqrt_scaled_determinant _ _ _ _ (Real.exp_pos _).le

lemma diskLength_confMetric (u : M → ℝ) (F : ℝ × ℝ → M) :
    diskLength (confMetric I u) F = weightedDiskLength
      (RiemannianBundle.g : RiemannianMetric (TangentSpace I : M → Type _)) u F := by
  unfold diskLength weightedDiskLength
  apply intervalIntegral.integral_congr
  intro θ _
  dsimp only
  rw [diskGram_confMetric]
  have he : Real.exp (2 * u (F (circle θ))) = Real.exp (u (F (circle θ))) ^ 2 := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  rw [he, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_pos _).le]

theorem diskComparison_confMetric {u : M → ℝ} {k z : ℝ}
    (hc : WeightedDiskComparison
      (RiemannianBundle.g : RiemannianMetric (TangentSpace I : M → Type _)) u k z) :
    DiskComparison (confMetric I u) k z := by
  intro F hF hi hD
  rw [diskArea_confMetric, diskLength_confMetric]
  exact hc F hF hi hD

variable [I.Boundaryless] [T2Space M] [CompactSpace M]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

theorem conformal_curvature_le_of_comparison (hdim : Module.finrank ℝ E = 2)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞] (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) {k z : ℝ} (hk : 0 < k) (hz : 0 < z)
    (hc : WeightedDiskComparison
      (RiemannianBundle.g : RiemannianMetric (TangentSpace I : M → Type _)) u k z)
    {X Y : ∀ x : M, TangentSpace I x}
    (hX : ContMDiff I I.tangent ∞ (T% X)) (hY : ContMDiff I I.tangent ∞ (T% Y))
    (x : M) (hXX : inner ℝ (X x) (X x) = 1) (hYY : inner ℝ (Y x) (Y x) = 1)
    (hXY : inner ℝ (X x) (Y x) = 0) :
    Real.exp (-2 * u x) * (inner ℝ (curv cov X Y Y x) (X x) -
      ((mvfderiv I (fun y => mvfderiv I u y (X y)) x (X x) - mvfderiv I u x (cov X x (X x))) +
        (mvfderiv I (fun y => mvfderiv I u y (Y y)) x (Y x) - mvfderiv I u x (cov Y x (Y x))))) ≤
      k * (z * Real.cosh z / Real.sinh z) := by
  let g := confMetric I u
  let cov' := confCov I cov u
  have hg := confMetric_contMDiff (I := I) hu
  have htor' := confCov_torsion cov u htor
  have hmet' := confCov_compat cov hu hmet
  have hcov' := Submission.SphereFlow.connection_regularity g hg cov' htor' hmet'
  have := hcov'
  let c := Real.exp (-u x)
  let X' := fun y => c • X y
  let Y' := fun y => c • Y y
  have hXs : ContMDiff I I.tangent ∞ (T% X') := hX.const_smul_section
  have hYs : ContMDiff I I.tangent ∞ (T% Y') := hY.const_smul_section
  have hc₂ : c * c = Real.exp (-2 * u x) := by
    dsimp only [c]
    rw [← Real.exp_add]
    congr 1
    ring
  have he₂ : Real.exp (2 * u x) * c * c = 1 := by
    dsimp only [c]
    rw [← Real.exp_add, ← Real.exp_add]
    convert Real.exp_zero using 1
    congr 1
    ring
  have he₄ : Real.exp (2 * u x) * (c * c * c) * c = Real.exp (-2 * u x) := by
    calc
      _ = (Real.exp (2 * u x) * c * c) * (c * c) := by ring
      _ = _ := by rw [he₂, one_mul, hc₂]
  have h11 : g.inner x (X' x) (X' x) = 1 := by
    change Real.exp (2 * u x) * inner ℝ (c • X x) (c • X x) = 1
    rw [real_inner_smul_left, real_inner_smul_right, hXX]
    simpa only [mul_one, mul_assoc] using he₂
  have h22 : g.inner x (Y' x) (Y' x) = 1 := by
    change Real.exp (2 * u x) * inner ℝ (c • Y x) (c • Y x) = 1
    rw [real_inner_smul_left, real_inner_smul_right, hYY]
    simpa only [mul_one, mul_assoc] using he₂
  have h12 : g.inner x (X' x) (Y' x) = 0 := by
    change Real.exp (2 * u x) * inner ℝ (c • X x) (c • Y x) = 0
    rw [real_inner_smul_left, real_inner_smul_right, hXY]
    simp
  have hcomp : DiskComparison g k z := diskComparison_confMetric hc
  have hb : g.inner x (curv cov' X' Y' Y' x) (X' x) ≤ k * (z * Real.cosh z / Real.sinh z) := by
    let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
    let : IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _) :=
      ⟨g.inner, hg, fun _ _ _ => rfl⟩
    exact sectional_curvature_le_of_comparison cov' htor' hmet' hk hz hcomp hXs hYs x h11 h22 h12
  have hcore := inner_curv_confCov cov htor hmet hu hX hY x hXX hYY hXY
  have hpar := parseval_two hdim (X x) (Y x) (grad I u x) hXX hYY hXY
  rw [inner_grad, inner_grad, inner_grad] at hpar
  have hcurv : inner ℝ (curv cov' X Y Y x) (X x) = inner ℝ (curv cov X Y Y x) (X x) -
      ((mvfderiv I (fun y => mvfderiv I u y (X y)) x (X x) - mvfderiv I u x (cov X x (X x))) +
        (mvfderiv I (fun y => mvfderiv I u y (Y y)) x (Y x) - mvfderiv I u x (cov Y x (Y x)))) := by
    linear_combination hcore - hpar
  have hv : g.inner x (curv cov' X' Y' Y' x) (X' x) =
      Real.exp (-2 * u x) * inner ℝ (curv cov' X Y Y x) (X x) := by
    change Real.exp (2 * u x) * inner ℝ
      (curv cov' (fun y => c • X y) (fun y => c • Y y) (fun y => c • Y y) x) (c • X x) = _
    rw [curv_const_smul cov' htor' hX hY, real_inner_smul_left, real_inner_smul_right]
    calc
      _ = (Real.exp (2 * u x) * (c * c * c) * c) * inner ℝ (curv cov' X Y Y x) (X x) := by ring
      _ = _ := by rw [he₄]
  rwa [hv, hcurv] at hb

end Submission.Obl.SphereFlow__IsoperimetricComparison__curvature_bound
