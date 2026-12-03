import Mathlib
import Submission.Lib.HS304SphereWittInputs

set_option autoImplicit false

namespace Submission.Obl.hs304_semialgebraic_generator_regular_ball

open Topology TopologicalSpace
open Submission.Lib.HS304SheafWitt

noncomputable section

/-- A nonempty open part of a Euclidean manifold contains a literal chart ball.
The conclusion also applies in dimension zero. -/
theorem exists_chart_ball {d : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    (V : Set M) (hV : IsOpen V) (hne : V.Nonempty) :
    ∃ (center : EuclideanSpace ℝ (Fin d)) (radius : ℝ), 0 < radius ∧
      ∃ i : C(↥(Metric.ball center radius), M),
        IsOpenEmbedding i ∧ Set.range i ⊆ V := by
  obtain ⟨x, hx⟩ := hne
  let e := chartAt (EuclideanSpace ℝ (Fin d)) x
  have hxs : x ∈ e.source := mem_chart_source _ x
  have hy : e x ∈ e.target ∩ e.symm ⁻¹' V :=
    ⟨e.map_source hxs, by simpa only [Set.mem_preimage, e.left_inv hxs] using hx⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (e.isOpen_inter_preimage_symm hV) (e x) hy
  have hsub : Metric.ball (e x) r ⊆ e.target := fun z hz => (hball hz).1
  let j : ↥(Metric.ball (e x) r) → e.target := Set.inclusion hsub
  have hj : IsOpenEmbedding j :=
    IsOpenEmbedding.inclusion hsub (Metric.isOpen_ball.preimage continuous_subtype_val)
  have hi : IsOpenEmbedding (fun z : ↥(Metric.ball (e x) r) => e.symm z.val) :=
    e.symm.isOpenEmbedding_restrict.comp hj
  refine ⟨e x, r, hr, ⟨_, hi.continuous⟩, hi, ?_⟩
  rintro z ⟨y, rfl⟩
  exact (hball y.property).2

/-- The standard sphere has a chart ball inside every prescribed nonempty open. -/
theorem sphere_exists_chart_ball (d : ℕ)
    (V : Set (TestSpace.sphere d).top) (hV : IsOpen V) (hne : V.Nonempty) :
    ∃ (center : EuclideanSpace ℝ (Fin d)) (radius : ℝ) (_hr : 0 < radius),
      ∃ i : C((TestSpace.euclideanOpen d
          ⟨Metric.ball center radius, Metric.isOpen_ball⟩).top, (TestSpace.sphere d).top),
        IsOpenEmbedding i ∧ Set.range i ⊆ V := by
  let : ChartedSpace (EuclideanSpace ℝ (Fin d)) (TestSpace.sphere d).top :=
    inferInstanceAs (ChartedSpace (EuclideanSpace ℝ (Fin d))
      ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1))
  obtain ⟨c, r, hr, i, hi, hiV⟩ := exists_chart_ball (d := d) V hV hne
  exact ⟨c, r, hr, i, hi, hiV⟩

end
end Submission.Obl.hs304_semialgebraic_generator_regular_ball
