module

public import Poincare.Geometrization.Chapter04.FiniteConfigurationDomain

@[expose] public section

/-!
# GC blueprint, Chapter 4: lifting finite configurations

AC34 uses witnessed coverage in MC06 to lift a finite target configuration
to actual points of the approximation's closed-ball domain.  Exact
basepoint preservation gives the strict radial bound; distortion and two
coverage errors give the strict three-error bound.  No continuity of the
approximation map is assumed.
-/

open Set

namespace Poincare.Geometrization.Chapter04

noncomputable section

open Chapter03

/-- A sufficiently small pairwise-distance error prevents distinct,
quantitatively separated labels from acquiring the same lift.  The
separation parameter may be any lower bound for the minimum target
separation. -/
theorem configuration_lift_injective_of_separation
    {ι Z Y : Type*} [PseudoMetricSpace Z] [PseudoMetricSpace Y]
    {z : ι → Z} {y : ι → Y} {ε δ : ℝ}
    (herror : ∀ a b, |dist (z a) (z b) - dist (y a) (y b)| < 3 * ε)
    (hseparation : Pairwise fun a b ↦ δ ≤ dist (y a) (y b))
    (hεδ : 3 * ε < δ) : Function.Injective z := by
  intro a b hab
  by_contra hne
  have hdist := herror a b
  rw [hab, dist_self, zero_sub, abs_neg, abs_of_nonneg dist_nonneg] at hdist
  exact (not_lt_of_ge (hseparation hne)) (hdist.trans hεδ)

/-- The lifting argument with an explicit radial margin.  Finiteness is
needed only to choose one common padded radius, not to lift a family
already known to lie inside that margin. -/
theorem configuration_lifting_of_radial_margin
    {ι Z Y : Type*} [PseudoMetricSpace Z] [PseudoMetricSpace Y]
    {o : Z} {q : Y} {R ε : ℝ}
    (A : ClosedBallApproximation o q R ε) (y : ι → Y)
    (hmargin : ∀ a, dist q (y a) + 2 * ε < R) :
    ∃ z : ι → Metric.closedBall o R,
      (∀ a, dist (A.map (z a)) (y a) < ε ∧
        dist o (z a : Z) < dist q (y a) + 2 * ε ∧
        dist q (y a) + 2 * ε < R) ∧
      ∀ a b, |dist (z a : Z) (z b : Z) - dist (y a) (y b)| < 3 * ε := by
  have hsR : (R - ε) + ε ≤ R := by linarith
  let target : ι → Metric.closedBall q (R - ε) := fun a ↦
    ⟨y a, Metric.mem_closedBall.mpr (by
      rw [dist_comm]
      linarith [hmargin a, A.error_pos])⟩
  let z : ι → Metric.closedBall o R := fun a ↦
    A.localQuasiInversePoint (R - ε) hsR (target a)
  have hclose (a : ι) : dist (A.map (z a)) (y a) < ε :=
    A.localQuasiInverse_forward_close (R - ε) hsR (target a)
  refine ⟨z, ?_, ?_⟩
  · intro a
    exact ⟨hclose a, A.coveringWitness_radius_lt (z a) (y a) (hclose a), hmargin a⟩
  · intro a b
    exact A.localQuasiInverse_distortion (R - ε) hsR (target a) (target b)

/-- **AC34, lifting a finite configuration.**  The radius is exactly
`max {1, dist q (y a) | a} + 2`.  The witnesses belong to the actual
closed-ball domain, satisfy the printed strict coverage and radial
bounds, and have pairwise distance error strictly less than `3 * ε`.
The hypothesis `0 < ε` is retained in `A.error_pos`. -/
theorem finite_configuration_lifting
    {ι Z Y : Type*} [Fintype ι] [MetricSpace Z] [MetricSpace Y]
    {o : Z} {q : Y} (y : ι → Y) {ε : ℝ} (hεquarter : ε < 1 / 4)
    (A : ClosedBallApproximation o q (finiteConfigurationRadius q y) ε) :
    ∃ z : ι → Metric.closedBall o (finiteConfigurationRadius q y),
      (∀ a, dist (A.map (z a)) (y a) < ε ∧
        dist o (z a : Z) < dist q (y a) + 2 * ε ∧
        dist q (y a) + 2 * ε < finiteConfigurationRadius q y) ∧
      ∀ a b, |dist (z a : Z) (z b : Z) - dist (y a) (y b)| < 3 * ε :=
  configuration_lifting_of_radial_margin A y
    (finiteConfiguration_dist_add_two_error_lt_radius q y hεquarter)

/-- The distinctness clause of AC34.  In particular, `δ` may be the
minimum distance of the distinct target points.  A positive lower bound
on that minimum suffices; its positivity already follows from
`A.error_pos` and `3 * ε < δ`. -/
theorem finite_configuration_lifting_injective
    {ι Z Y : Type*} [Fintype ι] [MetricSpace Z] [MetricSpace Y]
    {o : Z} {q : Y} (y : ι → Y) {ε δ : ℝ} (hεquarter : ε < 1 / 4)
    (A : ClosedBallApproximation o q (finiteConfigurationRadius q y) ε)
    (hseparation : Pairwise fun a b ↦ δ ≤ dist (y a) (y b))
    (hεδ : 3 * ε < δ) :
    ∃ z : ι → Metric.closedBall o (finiteConfigurationRadius q y),
      Function.Injective (fun a ↦ (z a : Z)) ∧
      (∀ a, dist (A.map (z a)) (y a) < ε ∧
        dist o (z a : Z) < dist q (y a) + 2 * ε ∧
        dist q (y a) + 2 * ε < finiteConfigurationRadius q y) ∧
      ∀ a b, |dist (z a : Z) (z b : Z) - dist (y a) (y b)| < 3 * ε := by
  obtain ⟨z, hpoint, herror⟩ := finite_configuration_lifting y hεquarter A
  exact ⟨z, configuration_lift_injective_of_separation herror hseparation hεδ,
    hpoint, herror⟩

end

end Poincare.Geometrization.Chapter04
