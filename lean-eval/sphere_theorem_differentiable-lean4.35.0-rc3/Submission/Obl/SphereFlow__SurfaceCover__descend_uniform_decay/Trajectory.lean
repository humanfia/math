import Submission.Obl.SphereFlow__SurfaceCover__descend_uniform_decay.FrameTransport
import Submission.Obl.SphereFlow__SurfaceCover__descend_uniform_decay.Descent

/-! # Lifting the Poisson equation and conformal flow trajectories -/

open Bundle
open scoped Manifold ContDiff

set_option linter.unusedSectionVars false

namespace Submission.Obl.SphereFlow__SurfaceCover__descend_uniform_decay

open Submission.Obl.SphereFlow__quarter_pinched_pic2
open Submission.Obl.SphereFlow__Ricci__short_time_classical_flow
open Submission.Obl.SphereFlow__surface_poisson_normalization

section Predicates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The two-field expression in the frozen statements. -/
noncomputable def frameLap
    (c : CovariantDerivative I E (TangentSpace I : M → Type _))
    (f : M → ℝ) (X Y : Fields I M) (x : M) : ℝ :=
  (mvfderiv I (fun z => mvfderiv I f z (X z)) x (X x) - mvfderiv I f x (c X x (X x))) +
    (mvfderiv I (fun z => mvfderiv I f z (Y z)) x (Y x) - mvfderiv I f x (c Y x (Y x)))

def PoissonEquation (g : RiemannianMetric (TangentSpace I : M → Type _))
    (c : CovariantDerivative I E (TangentSpace I : M → Type _)) (v : M → ℝ) (k : ℝ) : Prop :=
  ∀ X Y : Fields I M, ∀ x : M,
    g.inner x (X x) (X x) = 1 → g.inner x (Y x) (Y x) = 1 → g.inner x (X x) (Y x) = 0 →
      frameLap c v X Y x = g.inner x (LeanEval.Geometry.SphereTheorem.curv c X Y Y x) (X x) - k

def Trajectory (g : RiemannianMetric (TangentSpace I : M → Type _))
    (c : CovariantDerivative I E (TangentSpace I : M → Type _)) (k : ℝ)
    (T : WithTop ℝ) (w : ℝ → M → ℝ) : Prop :=
  ContMDiffOn ((modelWithCornersSelf ℝ ℝ).prod I) (modelWithCornersSelf ℝ ℝ) ∞
    (fun q : ℝ × M => w q.1 q.2) {q : ℝ × M | 0 ≤ q.1 ∧ (q.1 : WithTop ℝ) < T} ∧
  (∀ x, w 0 x = 0) ∧
  ∀ t : ℝ, 0 < t → (t : WithTop ℝ) < T → ∀ X Y : Fields I M, ∀ x : M,
    g.inner x (X x) (X x) = 1 → g.inner x (Y x) (Y x) = 1 → g.inner x (X x) (Y x) = 0 →
      HasDerivAt (fun s => w s x)
        (k + Real.exp (-2 * w t x) *
          (frameLap c (w t) X Y x - g.inner x (LeanEval.Geometry.SphereTheorem.curv c X Y Y x) (X x))) t

end Predicates

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [CompleteSpace F]
  [Nontrivial F]
  {H K : Type*} [TopologicalSpace H] [TopologicalSpace K]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace K N] [IsManifold J ∞ N] [T2Space N]
  {p : N → M} (hp : IsLocalDiffeomorph J I ∞ p)
  (g : RiemannianMetric (TangentSpace I : M → Type _)) (hg : SmoothMetric g)
  (gN : RiemannianMetric (TangentSpace J : N → Type _)) (hgN : SmoothMetric gN)
  (hiso : ∀ y (u v : TangentSpace J y),
    gN.inner y u v = g.inner (p y) (mfderiv J I p y u) (mfderiv J I p y v))
  (c : CovariantDerivative I E (TangentSpace I : M → Type _))
  (cN : CovariantDerivative J F (TangentSpace J : N → Type _))
  [c.ContMDiffCovariantDerivative ∞] [cN.ContMDiffCovariantDerivative ∞]
  (htor : c.torsion = 0) (htorN : cN.torsion = 0)
  (hmet : @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
    (RiemannianBundle.mk g) c)
  (hmetN : @LeanEval.Geometry.SphereTheorem.IsMetricCompatible F _ _ K _ J N _ _ _
    (RiemannianBundle.mk gN) cN)

include hp hg hgN hiso htor htorN hmet hmetN

theorem frameLap_comp {f : M → ℝ} (hf : ContMDiff I (modelWithCornersSelf ℝ ℝ) ∞ f)
    (X Y : Fields J N) (y : N) :
    frameLap cN (f ∘ p) X Y y =
      frameLap c f (matchingField hp y X) (matchingField hp y Y) (p y) := by
  let f' : Scalars I M := ⟨f, hf⟩
  exact congrArg₂ (fun a b : ℝ => a + b)
    (hessian_matchingField hp g hg gN hgN hiso c cN htor htorN hmet hmetN f' y X X)
    (hessian_matchingField hp g hg gN hgN hiso c cN htor htorN hmet hmetN f' y Y Y)

/-- The background Poisson equation lifts along a smooth local isometry. -/
theorem poisson_lift {v : M → ℝ} (hv : ContMDiff I (modelWithCornersSelf ℝ ℝ) ∞ v)
    {k : ℝ} (hP : PoissonEquation g c v k) : PoissonEquation gN cN (v ∘ p) k := by
  intro X Y y h11 h22 h12
  unfold PoissonEquation at hP
  rw [frameLap_comp hp g hg gN hgN hiso c cN htor htorN hmet hmetN hv,
    sectional_matchingField hp g hg gN hgN hiso c cN htor htorN hmet hmetN]
  exact hP _ _ _
    ((metric_matchingField hp g gN hiso y X X).trans h11)
    ((metric_matchingField hp g gN hiso y Y Y).trans h22)
    ((metric_matchingField hp g gN hiso y X Y).trans h12)

/-- Composition with a local isometry lifts every trajectory in the frozen equation. -/
theorem trajectory_lift {k : ℝ} {T : WithTop ℝ} {w : ℝ → M → ℝ}
    (hw : Trajectory g c k T w) : Trajectory gN cN k T (fun t y => w t (p y)) := by
  refine ⟨contMDiffOn_lift hp.contMDiff hw.1, fun y => hw.2.1 (p y), ?_⟩
  intro t ht htT X Y y h11 h22 h12
  have hwt := contMDiff_slice_of_cylinder hw.1 ht.le htT
  have h := hw.2.2 t ht htT (matchingField hp y X) (matchingField hp y Y) (p y)
    ((metric_matchingField hp g gN hiso y X X).trans h11)
    ((metric_matchingField hp g gN hiso y Y Y).trans h22)
    ((metric_matchingField hp g gN hiso y X Y).trans h12)
  change HasDerivAt (fun s => w s (p y))
    (k + Real.exp (-2 * w t (p y)) * (frameLap cN (w t ∘ p) X Y y - _)) t
  rw [frameLap_comp hp g hg gN hgN hiso c cN htor htorN hmet hmetN hwt,
    sectional_matchingField hp g hg gN hgN hiso c cN htor htorN hmet hmetN]
  exact h

end Submission.Obl.SphereFlow__SurfaceCover__descend_uniform_decay
