import Submission.Obl.hs304_finite_cw_no_edges_loops.AnnulusDeformation
import Mathlib.Topology.Order.Compact

noncomputable section

open Metric Set Topology

namespace Submission.Obl.hs304_simply_connected_cw_comparison

/-- A compact map into a cell attachment can be pushed into the base once it
avoids the center of the cell. The deformation fixes every point in the base. -/
theorem homotopy_into_base_of_avoids_center {E X K : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [TopologicalSpace X] [T2Space X] [TopologicalSpace K] [CompactSpace K]
    (Φ : E → X) (A : Set X)
    (hΦ : ContinuousOn Φ (closedBall 0 1)) (hA : IsClosed A)
    (hinj : InjOn Φ (ball 0 1)) (hboundary : Φ '' sphere 0 1 ⊆ A)
    (hdisj : Disjoint (Φ '' ball 0 1) A)
    (g : C(K, X)) (hcover : ∀ x, g x ∈ A ∪ Φ '' closedBall 0 1)
    (havoid : ∀ x, g x ≠ Φ 0) :
    ∃ g' : C(K, X), (∀ x, g' x ∈ A) ∧
      Nonempty (g.HomotopyRel g' {x | g x ∈ A}) := by
  let B : Set (closedBall (0 : E) 1) := {v | Φ v.val ∈ range g}
  have hBc : IsCompact B :=
    ((isCompact_range g.continuous).isClosed.preimage hΦ.domRestrict).isCompact
  have hr : ∃ r : ℝ, 0 < r ∧ ∀ v ∈ B, r ≤ ‖(v : E)‖ := by
    rcases eq_empty_or_nonempty B with hb | hb
    · refine ⟨1, one_pos, ?_⟩
      intro v hv
      simp only [hb, mem_empty_iff_false] at hv
    · obtain ⟨v, hv, hmin⟩ := hBc.exists_isMinOn hb
        (continuous_norm.comp continuous_subtype_val).continuousOn
      have hv0 : (v : E) ≠ 0 := by
        intro hz
        obtain ⟨x, hx⟩ := hv
        exact havoid x (hx.trans (congrArg Φ hz))
      exact ⟨‖(v : E)‖, norm_pos_iff.mpr hv0, fun w hw ↦ hmin hw⟩
  obtain ⟨r, hr, hrad⟩ := hr
  have hcollar (x : K) :
      g x ∈ A ∪ Φ '' {v : E | r ≤ ‖v‖ ∧ ‖v‖ ≤ 1} := by
    rcases hcover x with ha | ⟨v, hv, hvg⟩
    · exact Or.inl ha
    · exact Or.inr ⟨v, ⟨hrad ⟨v, hv⟩ ⟨x, hvg.symm⟩,
        mem_closedBall_zero_iff.mp hv⟩, hvg⟩
  obtain ⟨F, hzero, hone, hfix, _⟩ :=
    Submission.Obl.hs304_finite_cw_no_edges_loops.annulus_deformation
      Φ A r hr hΦ hA hinj hboundary hdisj
  let j : C(K, ↥(A ∪ Φ '' {v : E | r ≤ ‖v‖ ∧ ‖v‖ ≤ 1})) :=
    ⟨fun x ↦ ⟨g x, hcollar x⟩, g.continuous.subtype_mk _⟩
  let g' : C(K, X) := F.comp ((ContinuousMap.const K (1 : unitInterval)).prodMk j)
  refine ⟨g', fun x ↦ hone (j x), ⟨{
    toFun := fun tx ↦ F (tx.1, j tx.2)
    continuous_toFun := F.continuous.comp
      (continuous_fst.prodMk (j.continuous.comp continuous_snd))
    map_zero_left := fun x ↦ hzero (j x)
    map_one_left := fun _ ↦ rfl
    prop' := fun t x hx ↦ hfix t (j x) hx }⟩⟩

end Submission.Obl.hs304_simply_connected_cw_comparison
