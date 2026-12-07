import Mathlib

open Set MeasureTheory
open scoped Topology

namespace Submission.Obl.SphereFlow__PoissonSurface__local_regularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]

/-- Smooth almost-everywhere representatives on neighborhoods patch uniquely
on their overlaps, and a countable subcover preserves the almost-everywhere
equality on the whole open set. -/
theorem patch_smooth_representatives
    (μ : Measure E) [μ.IsOpenPosMeasure] {U : Set E} {u : E → ℝ}
    (hloc : ∀ x ∈ U, ∃ V : Set E, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧
      ∃ v : E → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) v V ∧ u =ᵐ[μ.restrict V] v) :
    ∃ w : E → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) w U ∧ u =ᵐ[μ.restrict U] w := by
  classical
  choose V hVo hxV hVU v hv hae using fun x : U => hloc x x.property
  let w : E → ℝ := fun x => if hx : x ∈ U then v ⟨x, hx⟩ x else 0
  have hcompat (x y : U) : EqOn (v x) (v y) (V x ∩ V y) := by
    apply Measure.eqOn_open_of_ae_eq (μ := μ) _ ((hVo x).inter (hVo y))
      ((hv x).continuousOn.mono inter_subset_left)
      ((hv y).continuousOn.mono inter_subset_right)
    have hax : u =ᵐ[μ.restrict (V x ∩ V y)] v x :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_left (hae x)
    have hay : u =ᵐ[μ.restrict (V x ∩ V y)] v y :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_right (hae y)
    exact hax.symm.trans hay
  have hw (x : U) : EqOn w (v x) (V x) := by
    intro y hy
    have hyU := hVU x hy
    dsimp only [w]
    rw [dite_eq_left hyU]
    exact hcompat ⟨y, hyU⟩ x ⟨hxV ⟨y, hyU⟩, hy⟩
  refine ⟨w, ?_, ?_⟩
  · apply contDiffOn_of_locally_contDiffOn
    intro x hx
    exact ⟨V ⟨x, hx⟩, hVo ⟨x, hx⟩, hxV ⟨x, hx⟩,
      ((hv ⟨x, hx⟩).congr (hw ⟨x, hx⟩)).mono inter_subset_right⟩
  · obtain ⟨s, hs, hcover⟩ :=
      (HereditarilyLindelofSpace.isLindelof U).elim_countable_subcover V hVo
      (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hxV ⟨x, hx⟩⟩)
    apply ae_restrict_of_ae_restrict_of_subset hcover
    apply (ae_restrict_biUnion_iff V hs (fun x => u x = w x)).mpr
    intro i hi
    filter_upwards [hae i, ae_restrict_mem (hVo i).measurableSet] with x hxu hx
    exact hxu.trans (hw i hx).symm

end Submission.Obl.SphereFlow__PoissonSurface__local_regularity
