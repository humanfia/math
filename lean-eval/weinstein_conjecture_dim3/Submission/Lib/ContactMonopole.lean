import ChallengeDeps
import Submission.Lib.MonopoleVortices

/-! # Critical values, curvature primitives, and local contact monopoles -/

noncomputable section

namespace Submission.Lib.ContactMonopole

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.MonopoleVortices
open Filter MeasureTheory Set
open scoped Manifold ContDiff Topology

/-- All interior estimates on the unit box use data on this larger open set. -/
def wideBox : Set BoxSpace := Metric.ball 0 2

section Charts

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M]

/-- Both coordinate maps are smooth up to the closed double box. -/
def SmoothChart (e : OpenPartialHomeomorph BoxSpace M) : Prop :=
  ∀ p ∈ Metric.closedBall (0 : BoxSpace) 2,
    p ∈ e.source ∧ ContMDiffAt 𝓘(ℝ, BoxSpace) I ∞ e p ∧
      ContMDiffAt I 𝓘(ℝ, BoxSpace) ∞ e.symm (e p)

/-- A finite set of coordinate charts in which to measure forms.
The images of the open unit boxes already cover the manifold. -/
structure BoxCover (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] where
  size : ℕ
  chart : Fin size → OpenPartialHomeomorph BoxSpace M
  smooth : ∀ i, SmoothChart I (chart i)
  covers : ∀ x : M, ∃ i, x ∈ chart i '' box

/-- The coordinate norm of the pullback of a two-form. -/
def twoFormSize (e : OpenPartialHomeomorph BoxSpace M) (F : TwoForm I (M := M))
    (p : BoxSpace) : ℝ :=
  let D : BoxSpace →L[ℝ] E := mfderiv 𝓘(ℝ, BoxSpace) I e p
  let T : E →L[ℝ] E →L[ℝ] ℝ := F (e p)
  ‖T.bilinearComp D D‖

/-- Coordinate sup and integral bounds on the curvature. -/
def CurvatureBounds (c : BoxCover I M) (F : TwoForm I (M := M)) (B J : ℝ) : Prop :=
  ∀ i, (∀ p ∈ box, twoFormSize I (c.chart i) F p ≤ B) ∧
    (∫ p in box, twoFormSize I (c.chart i) F p) ≤ J

/-- A sup bound on a one-form in the same charts. -/
def PrimitiveBound (c : BoxCover I M) (P : OneForm I (M := M)) (L : ℝ) : Prop :=
  ∀ i p, p ∈ box →
    let D : BoxSpace →L[ℝ] E := mfderiv 𝓘(ℝ, BoxSpace) I (c.chart i) p
    ‖(P (c.chart i p)).comp D‖ ≤ L

/-- The curvature relative to a flat determinant reference is exact.
Pairing any primitive with it controls the adjusted Chern–Simons value. -/
def CurvaturePairing (c : BoxCover I M) (C r energy cs : ℝ) : Prop :=
  ∃ F : TwoForm I (M := M), (∃ P : OneForm I (M := M), IsExteriorDerivative I P F) ∧
    CurvatureBounds I c F (C * r) (C * (1 + |energy|)) ∧
    ∀ (P : OneForm I (M := M)) (L : ℝ), IsExteriorDerivative I P F →
      PrimitiveBound I c P L → cs ≤ C * (1 + |energy|) * (1 + L)

/-- On each coordinate line the actual time is τ times the first coordinate. -/
def ReebChart (R : (x : M) → TangentSpace I x) (τ : ℝ)
    (e : OpenPartialHomeomorph BoxSpace M) : Prop :=
  SmoothChart I e ∧ ∀ z ∈ Metric.ball (0 : ℂ) 2, ∃ γ : ℝ → M,
    IsMIntegralCurve (I := I) γ R ∧ ∀ s ∈ Ioo (-2 : ℝ) 2, e (s, z) = γ (τ * s)

end Charts

/-- The sign-rescaled critical value differentiates to the contact energy on
regular branches. The adjusted Chern–Simons term is subquadratic in a fixed degree. -/
def ActionBranches (S : Set ℝ) (action energy : ℝ → ℝ) : Prop :=
  (∀ a b, (S ∩ Icc a b).Finite) ∧
  (∀ᶠ r in atTop, ContinuousAt action r) ∧
  (∀ᶠ r in atTop ⊓ 𝓟 Sᶜ, HasDerivAt action (energy r) r) ∧
  Tendsto (fun r ↦ (r * energy r - action r) / r ^ 2) (atTop ⊓ 𝓟 Sᶜ) (𝓝 0)

/-- Together with the Reeb direction these lifts form a smooth frame. -/
structure BoxFrame where
  X : BoxSpace → BoxSpace
  Y : BoxSpace → BoxSpace
  smoothX : ContDiffOn ℝ ∞ X wideBox
  smoothY : ContDiffOn ℝ ∞ Y wideBox
  oriented : ∀ p ∈ wideBox, 0 < area (X p).2 (Y p).2

/-- A spinor pair and a real unitary connection potential in a trivialization. -/
structure Field where
  α : BoxSpace → ℂ
  β : BoxSpace → ℂ
  A : BoxSpace → BoxSpace →L[ℝ] ℝ

def diracTop (τ : ℝ) (q : BoxFrame) (u : Field) (p : BoxSpace) : ℂ :=
  Complex.I * cov u.A u.α p (τ⁻¹, 0) - cov u.A u.β p (q.X p) +
    Complex.I * cov u.A u.β p (q.Y p)

def diracBot (τ : ℝ) (q : BoxFrame) (u : Field) (p : BoxSpace) : ℂ :=
  cov u.A u.α p (q.X p) + Complex.I * cov u.A u.α p (q.Y p) -
    Complex.I * cov u.A u.β p (τ⁻¹, 0)

/-- Zeroth-order monopole bounds in an arbitrary unitary gauge.
The Dirac residuals are smooth zeroth-order spin connection terms. Their derivatives
are controlled relative to the derivatives of the two spinors. -/
def FieldEquations (τ : ℝ) (q : BoxFrame) (K r : ℝ) (u : Field) : Prop :=
  ContDiffOn ℝ ∞ u.α wideBox ∧ ContDiffOn ℝ ∞ u.β wideBox ∧
  ContDiffOn ℝ ∞ u.A wideBox ∧ ∀ p ∈ wideBox,
    let W : BoxSpace := (τ⁻¹, 0)
    let F := curv u.A p
    ‖u.α p‖ ≤ 1 + K / r ∧ ‖u.β p‖ ≤ K / Real.sqrt r ∧
    ‖diracTop τ q u p‖ ≤ K ∧ ‖diracBot τ q u p‖ ≤ K ∧
    |F (q.X p) (q.Y p) - r * (‖u.α p‖ ^ 2 - ‖u.β p‖ ^ 2 - 1)| ≤ K ∧
    |F (q.Y p) W| ≤ K * Real.sqrt r ∧ |F W (q.X p)| ≤ K * Real.sqrt r ∧
    ∀ v, ‖cov u.A (diracTop τ q u) p v‖ + ‖cov u.A (diracBot τ q u) p v‖ ≤
      K * (‖v‖ + ‖cov u.A u.α p v‖ + ‖cov u.A u.β p v‖)

end Submission.Lib.ContactMonopole
