import Mathlib

/-!
# Descent of a uniform time-derivative bound

The constants of a bound on all lifted trajectories also work downstairs, since
composition with the projection does not change a time derivative at a fixed point.
-/

open scoped Manifold ContDiff

namespace Submission.Obl.SphereFlow__SurfaceCover__descend_uniform_decay

/-- A uniform bound for a class of lifted trajectories descends along a surjection. -/
theorem uniform_decay_of_surjective_lift {M N : Type*} (p : N → M)
    (hp : Function.Surjective p)
    (P : WithTop ℝ → (ℝ → M → ℝ) → Prop)
    (Q : WithTop ℝ → (ℝ → N → ℝ) → Prop)
    (hlift : ∀ T w, P T w → Q T (fun t y => w t (p y)))
    (hdecay : ∃ A r : ℝ, 0 < r ∧ ∀ T : WithTop ℝ, 0 < T →
      ∀ w : ℝ → N → ℝ, Q T w → ∀ t : ℝ, 0 < t → (t : WithTop ℝ) < T →
        ∀ y d, HasDerivAt (fun s => w s y) d t → -(A * Real.exp (-(r * t))) ≤ d) :
    ∃ A r : ℝ, 0 < r ∧ ∀ T : WithTop ℝ, 0 < T →
      ∀ w : ℝ → M → ℝ, P T w → ∀ t : ℝ, 0 < t → (t : WithTop ℝ) < T →
        ∀ x d, HasDerivAt (fun s => w s x) d t → -(A * Real.exp (-(r * t))) ≤ d := by
  obtain ⟨A, r, hr, h⟩ := hdecay
  refine ⟨A, r, hr, ?_⟩
  intro T hT w hw t ht htT x d hd
  obtain ⟨y, rfl⟩ := hp x
  exact h T hT (fun s y => w s (p y)) (hlift T w hw) t ht htT y d hd

section SmoothLift

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H K : Type*} [TopologicalSpace H] [TopologicalSpace K]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace K N]

/-- Restriction to a fixed time is smooth, including at the initial time. -/
theorem contMDiff_slice_of_cylinder {T : WithTop ℝ} {w : ℝ → M → ℝ}
    (hw : ContMDiffOn ((modelWithCornersSelf ℝ ℝ).prod I) (modelWithCornersSelf ℝ ℝ) ∞
      (fun q : ℝ × M => w q.1 q.2) {q : ℝ × M | 0 ≤ q.1 ∧ (q.1 : WithTop ℝ) < T})
    {t : ℝ} (ht : 0 ≤ t) (htT : (t : WithTop ℝ) < T) :
    ContMDiff I (modelWithCornersSelf ℝ ℝ) ∞ (w t) := by
  rw [← contMDiffOn_univ]
  exact hw.comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn
    (fun _ _ => ⟨ht, htT⟩)

/-- Spatial composition lifts smoothness on the whole time cylinder, including time zero. -/
theorem contMDiffOn_lift {p : N → M} (hp : ContMDiff J I ∞ p)
    {T : WithTop ℝ} {w : ℝ → M → ℝ}
    (hw : ContMDiffOn ((modelWithCornersSelf ℝ ℝ).prod I) (modelWithCornersSelf ℝ ℝ) ∞
      (fun q : ℝ × M => w q.1 q.2) {q : ℝ × M | 0 ≤ q.1 ∧ (q.1 : WithTop ℝ) < T}) :
    ContMDiffOn ((modelWithCornersSelf ℝ ℝ).prod J) (modelWithCornersSelf ℝ ℝ) ∞
      (fun q : ℝ × N => w q.1 (p q.2))
      {q : ℝ × N | 0 ≤ q.1 ∧ (q.1 : WithTop ℝ) < T} := by
  exact hw.comp (contMDiff_fst.prodMk (hp.comp contMDiff_snd)).contMDiffOn
    (fun _ hq => hq)

end SmoothLift

end Submission.Obl.SphereFlow__SurfaceCover__descend_uniform_decay
