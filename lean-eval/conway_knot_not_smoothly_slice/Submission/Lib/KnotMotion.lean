-- Adapted from: here:o001
import Mathlib
import ChallengeDeps

open LeanEval.KnotTheory
open MeasureTheory
open scoped Topology Convolution

namespace Submission.Lib.KnotMotion

/-- Traverse the polygon once in time (2π), assigning the same time to every edge. -/
noncomputable def parameter (P : PLKnot) (s : ℝ) : R3 :=
  plCurve P.vertices (s / (2 * Real.pi) * P.vertices.length)

/-- Image after convolution in the circle parameter with a centered, normalized smooth bump. -/
noncomputable def roundedImage (P : PLKnot) (φ : ContDiffBump (0 : ℝ)) : Set R3 :=
  Set.range (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] parameter P)

/-- One can change the presentation of a simple image or move the vertices of a simple
polygon continuously while keeping the number of vertices fixed. -/
def VertexStep (P Q : PLKnot) : Prop :=
  P.IsSimple ∧ Q.IsSimple ∧
    (P.image = Q.image ∨ ∃ V : unitInterval → PLKnot,
      V 0 = P ∧ V 1 = Q ∧
      (∀ t, (V t).IsSimple ∧ (V t).vertices.length = P.vertices.length) ∧
      ∀ i : Fin P.vertices.length, Continuous (fun t => (V t).vertices.getD i.val 0))

/-- A path of periodic embeddings with locally positive projected secant slopes,
uniformly for times near the given time. The final parameter may run backwards. -/
def ProjectedMotion (P Q : PLKnot) : Prop :=
  ∃ H : unitInterval → ℝ → R3,
    H 0 = parameter P ∧ (H 1 = parameter Q ∨ H 1 = fun s => parameter Q (-s)) ∧
    Continuous (Function.uncurry H) ∧
    (∀ t, Function.Periodic (H t) (2 * Real.pi) ∧
      Set.InjOn (H t) (Set.Ico 0 (2 * Real.pi))) ∧
    ∀ t s, ∃ (L : R3 →L[ℝ] ℝ) (r m : ℝ), 0 < r ∧ 0 < m ∧
      ∀ᶠ z in 𝓝 t, ∀ u ∈ Metric.ball s r, ∀ v ∈ Metric.ball s r,
        u ≤ v → m * (v - u) ≤ L (H z v - H z u)

/-- The endpoint images of a family of smooth knots continuous in the (C¹) topology. -/
def SmoothMotion (A B : Set R3) : Prop :=
  ∃ F : unitInterval → Knot,
    Continuous (fun p : unitInterval × ℝ => (F p.1).curve p.2) ∧
    Continuous (fun p : unitInterval × ℝ => deriv (F p.1).curve p.2) ∧
    Set.range (F 0).curve = A ∧ Set.range (F 1).curve = B

end Submission.Lib.KnotMotion
