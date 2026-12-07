import Submission.Obl.SphereFlow__surface_rounding.Complex.LocalPoisson
import Submission.Obl.SphereFlow__surface_rounding.Complex.EuclidChart

/-!
# Isothermal charts

Every point of a compact connected surface with positive curvature has an isothermal chart: a
local diffeomorphism `z` into `ℂ` with `g₀ = e^{-2λ} |dz|²`. Here `λ` solves `Δ₀ λ = K₀` near the
point (`LocalPoisson.lean`), so that `e^{2λ} g₀` is flat there (`ConformalFlat.lean`), and `z` is a
Euclidean chart of `e^{2λ} g₀` (`EuclidChart.lean`). The chart comes with the parallel orthonormal
frame of `e^{2λ} g₀` it is built from.
-/

open Bundle CovariantDerivative VectorField LeanEval.Geometry.SphereTheorem Set Filter
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__surface_rounding.Complex

open Submission.Obl.constant_curvature_sphere
open Submission.Obl.SphereFlow__conformal_surface_rounding

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The conformal connection of `e^{2u} g₀` (o025's `confCov`) for an explicit metric `g₀`. -/
noncomputable def confCovOf (g₀ : Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) (u : M → ℝ) :
    CovariantDerivative I E (TangentSpace I : M → Type _) :=
  letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g₀⟩
  confCov I cov u

/-- An isothermal chart of `g₀` near `x₀`, with its conformal factor and the parallel
orthonormal frame of `e^{2λ} g₀`. -/
structure IsothermalChart (g₀ : Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) (x₀ : M) where
  chart : PartialDiffeomorph I 𝓘(ℝ, ℂ) M ℂ ∞
  mem_source : x₀ ∈ chart.source
  conf : M → ℝ
  conf_smooth : ContMDiff I (modelWithCornersSelf ℝ ℝ) ∞ conf
  conf_laplacian : ∀ x ∈ chart.source, ∀ (X Y : (x : M) → TangentSpace I x),
    ContMDiff I (ModelWithCorners.tangent I) ∞ (fun x : M => Bundle.TotalSpace.mk' E x (X x)) →
    ContMDiff I (ModelWithCorners.tangent I) ∞ (fun x : M => Bundle.TotalSpace.mk' E x (Y x)) →
    g₀.inner x (X x) (X x) = (1 : ℝ) → g₀.inner x (Y x) (Y x) = (1 : ℝ) →
    g₀.inner x (X x) (Y x) = (0 : ℝ) →
    (mvfderiv I (fun y : M => mvfderiv I conf y (X y)) x (X x) -
        mvfderiv I conf x (cov X x (X x))) +
      (mvfderiv I (fun y : M => mvfderiv I conf y (Y y)) x (Y x) -
        mvfderiv I conf x (cov Y x (Y x)))
      = g₀.inner x (LeanEval.Geometry.SphereTheorem.curv cov X Y Y x) (X x)
  frame₁ : (y : M) → TangentSpace I y
  frame₂ : (y : M) → TangentSpace I y
  smooth₁ : ContMDiffOn I I.tangent ∞ (T% frame₁) chart.source
  smooth₂ : ContMDiffOn I I.tangent ∞ (T% frame₂) chart.source
  parallel₁ : ∀ y ∈ chart.source, ∀ w : TangentSpace I y, confCovOf g₀ cov conf frame₁ y w = 0
  parallel₂ : ∀ y ∈ chart.source, ∀ w : TangentSpace I y, confCovOf g₀ cov conf frame₂ y w = 0
  orthonormal : ∀ y ∈ chart.source,
    Real.exp (2 * conf y) * g₀.inner y (frame₁ y) (frame₁ y) = 1 ∧
    Real.exp (2 * conf y) * g₀.inner y (frame₂ y) (frame₂ y) = 1 ∧
    Real.exp (2 * conf y) * g₀.inner y (frame₁ y) (frame₂ y) = 0
  mvfderiv_eq : ∀ y ∈ chart.source, ∀ w : TangentSpace I y,
    mvfderiv I chart y w =
      ((Real.exp (2 * conf y) * g₀.inner y w (frame₁ y) : ℝ) : ℂ) +
        ((Real.exp (2 * conf y) * g₀.inner y w (frame₂ y) : ℝ) : ℂ) * Complex.I

variable [ModelWithCorners.Boundaryless I] [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- Every point of a compact connected positively curved surface has an isothermal chart. -/
theorem exists_isothermalChart (g₀ : Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    (hdim : Module.finrank ℝ E = 2)
    (hg : ContMDiff I (ModelWithCorners.prod I (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) ∞
      (fun x : M => Bundle.TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g₀.inner x)))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hc : CovariantDerivative.ContMDiffCovariantDerivative cov ∞) (htor : cov.torsion = 0)
    (hmet : @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
      (Bundle.RiemannianBundle.mk g₀) cov)
    (hpos : ∀ X Y : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X x)) →
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Y x)) →
      ∀ x, g₀.inner x (X x) (X x) = 1 → g₀.inner x (Y x) (Y x) = 1 →
        g₀.inner x (X x) (Y x) = 0 →
        0 < g₀.inner x (LeanEval.Geometry.SphereTheorem.curv cov X Y Y x) (X x))
    (x₀ : M) : Nonempty (IsothermalChart g₀ cov x₀) := by
  obtain ⟨l, U, hl, hU, hx₀U, hΔ⟩ :=
    exists_local_curvature_potential g₀ hdim hg cov hc htor hmet hpos x₀
  letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g₀⟩
  letI : IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _) :=
    ⟨g₀.inner, hg, fun _ _ _ ↦ rfl⟩
  have := hc
  have hflat : FlatOn (confCov I cov l) U := flatOn_confCov hdim cov htor hmet hl hΔ
  let ghat := confMetric I l
  let covhat := confCov I cov l
  have hcovhat : covhat = confCovOf g₀ cov l := rfl
  have hghat : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (ghat.inner x)) :=
    confMetric_contMDiff (I := I) hl
  have hghat_inner : ∀ y (v w : TangentSpace I y),
      ghat.inner y v w = Real.exp (2 * l y) * g₀.inner y v w := fun _ _ _ ↦ rfl
  have htor' : covhat.torsion = 0 := confCov_torsion cov l htor
  have hmet' : @IsMetricCompatible E _ _ H _ I M _ _ _ ⟨ghat⟩ covhat :=
    confCov_compat cov hl hmet
  have hcov' : CovariantDerivative.ContMDiffCovariantDerivative covhat ∞ :=
    Submission.SphereFlow.connection_regularity ghat hghat covhat htor' hmet'
  have hflat' : FlatOn covhat U := hflat
  clear_value ghat
  letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨ghat⟩
  letI : IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _) :=
    ⟨ghat.inner, hghat, fun _ _ _ ↦ rfl⟩
  have := hcov'
  obtain ⟨C⟩ := exists_euclidChart covhat hdim htor' hmet' hU hflat' hx₀U
  let Ψ := restrictPartialDiffeomorph C.chart U
  have hsrc : ∀ y ∈ Ψ.source, y ∈ C.chart.source ∧ y ∈ U := fun y hy ↦
    ⟨hy.1, interior_subset hy.2⟩
  have hΨfun : (Ψ : M → ℂ) = C.chart := rfl
  refine ⟨{ chart := Ψ
            mem_source := ⟨C.mem_source, by rw [hU.interior_eq]; exact hx₀U⟩
            conf := l
            conf_smooth := hl
            conf_laplacian := fun x hx ↦ hΔ x (hsrc x hx).2
            frame₁ := C.frame₁
            frame₂ := C.frame₂
            smooth₁ := C.smooth₁.mono fun y hy ↦ (hsrc y hy).1
            smooth₂ := C.smooth₂.mono fun y hy ↦ (hsrc y hy).1
            parallel₁ := fun y hy w ↦ by rw [← hcovhat]; exact C.parallel₁ y (hsrc y hy).1 w
            parallel₂ := fun y hy w ↦ by rw [← hcovhat]; exact C.parallel₂ y (hsrc y hy).1 w
            orthonormal := fun y hy ↦ by
              have h := C.orthonormal y (hsrc y hy).1
              rw [← hghat_inner, ← hghat_inner, ← hghat_inner]
              exact h
            mvfderiv_eq := fun y hy w ↦ by
              rw [hΨfun, C.mvfderiv_eq y (hsrc y hy).1 w, ← hghat_inner, ← hghat_inner]
              rfl }⟩

end Submission.Obl.SphereFlow__surface_rounding.Complex
