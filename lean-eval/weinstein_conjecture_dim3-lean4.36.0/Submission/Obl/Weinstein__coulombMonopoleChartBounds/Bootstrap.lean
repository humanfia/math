-- Adapted from this LOT tree, o041/x0078 at bf6d38d, Bootstrap.lean.
import Submission.Obl.Weinstein__coulombMonopoleChartBounds.EllipticGain
import Submission.Obl.Weinstein__coulombMonopoleChartBounds.SobolevProducts
import Submission.Obl.Weinstein__coulombMonopoleChartBounds.FrameJets

/-! # Bootstrap of uniform framed estimates and passage to chart jets -/

noncomputable section

namespace Submission.Obl.Weinstein__coulombMonopoleChartBounds

set_option backward.isDefEq.respectTransparency false

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.MonopoleVortices
open Submission.Lib.FramedMonopole Submission.Lib.FramedWeitzenbock
open MeasureTheory Set Metric
open scoped ContDiff Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
  [MeasurableSpace M] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A word of length `l` uses exactly `l` of the framed Sobolev derivatives. -/
theorem uniformOrder_frameJet (f : Frame I M) (μ : Measure M) (w : List (Fin 3))
    (m : ℕ) (U : ℕ → M → V) (u : UniformOrder f μ (m+w.length) U) :
    UniformOrder f μ m (fun n => frameJet f w (U n)) := by
  induction w generalizing m with
  | nil => exact u
  | cons j w ih =>
    have hw := ih (m+1) (by simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm 1] using u)
    exact hw.2 j

omit [MeasurableSpace M] in
theorem frameJet_smooth (f : Frame I M) (w : List (Fin 3)) {u : M → V} (hu : ContMDiff I 𝓘(ℝ,V) ∞ u) :
    ContMDiff I 𝓘(ℝ,V) ∞ (frameJet f w u) := by
  induction w with
  | nil => exact hu
  | cons j w ih => exact frame_deriv_smooth f ih j

/-- The all-order elliptic bootstrap, followed by the chart estimate, for any fixed
linear projection of the extended field. -/
theorem projected_chart_bounds_of_bootstrap [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M]
    [I.Boundaryless] [BorelSpace M] {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)
    (U : ℕ → M → Variation) (hU : ∀ n, ContMDiff I 𝓘(ℝ,Variation) ∞ (U n))
    (h₂ : UniformOrder g.frame g.vol 2 U)
    (hP : ∀ m, UniformOrder g.frame g.vol (m+2) U →
      UniformOrder g.frame g.vol (m+2) (fun n => framePrincipal g.frame (U n)))
    (em : ProductEmbeddings g.frame g.vol Variation) (π : Variation →L[ℝ] V)
    (i : Fin c.size) (m : ℕ) : ∃ C : ℝ, ∀ n x, x ∈ closedBall (0:BoxSpace) 1 →
      ‖iteratedFDeriv ℝ m ((fun y => π (U n y)) ∘ c.chart i) x‖ ≤ C := by
  have h (k : ℕ) : UniformOrder g.frame g.vol (k+2) U := by
    induction k with
    | zero => exact h₂
    | succ k ih => exact framePrincipal_gain g (k+2) hU ih (hP k ih)
  have hproj (w : List (Fin 3)) {u : M → Variation} (hu : ContMDiff I 𝓘(ℝ,Variation) ∞ u) :
      frameJet g.frame w (fun x => π (u x)) = fun x => π (frameJet g.frame w u x) := by
    induction w with
    | nil => rfl
    | cons j w ih =>
      simp only [frameJet, ih]
      exact funext (frame_deriv_linear g.frame π (frameJet_smooth g.frame w hu) j)
  apply chart_jet_bounds_of_frame g.frame c _ (fun n => π.contDiff.contMDiff.comp (hU n)) _ i m
  intro w
  have hw := uniformOrder_frameJet g.frame g.vol w 2 U (by simpa only [Nat.add_comm 2] using h w.length)
  obtain ⟨C,hC⟩ := em.sup _ (fun n => frameJet_smooth g.frame w (hU n)) hw
  refine ⟨‖π‖*C,fun n x => ?_⟩
  change ‖frameJet g.frame w (fun y => π (U n y)) x‖ ≤ _
  rw [hproj w (hU n)]
  exact (π.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hC n x) (norm_nonneg _))

end Submission.Obl.Weinstein__coulombMonopoleChartBounds
