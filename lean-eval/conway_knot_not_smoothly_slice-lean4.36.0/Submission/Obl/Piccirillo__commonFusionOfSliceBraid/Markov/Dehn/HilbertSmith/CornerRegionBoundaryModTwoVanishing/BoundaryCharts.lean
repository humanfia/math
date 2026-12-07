import Mathlib

noncomputable section

section
namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.HilbertSmith.hs_corner_region_boundary_mod_two_vanishing
open Set Function
open scoped Topology ContDiff

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_region_boundary_mod_two_vanishing.exists_subtype_chart, obligation o361, Submission/Obl/hs_corner_region_boundary_mod_two_vanishing/BoundaryCharts.lean:34-78, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from same-tree o306, sessions x0562 and x0653, commit 8b7b434.
--   where it stands there: section | namespace Submission.Obl.hs_corner_region_boundary_mod_two_vanishing | open Set Function | open scoped Topology ContDiff
/-- A chart on a subset `S` of `Y`, read off from a chart `Θ` of `Y` in which `S` is the preimage
of a model set `M` that is homeomorphic to `H` (through `σ`, with inverse `l`). -/
theorem exists_subtype_chart {Y H' H : Type*} [TopologicalSpace Y] [TopologicalSpace H']
    [TopologicalSpace H] {S : Set Y} (Θ : OpenPartialHomeomorph Y H') (M : Set H')
    (σ : H' → H) (l : H → H') (hσ : ContinuousOn σ M) (hl : Continuous l)
    (hlM : ∀ z, l z ∈ M) (hσl : ∀ z, σ (l z) = z) (hlσ : ∀ m ∈ M, l (σ m) = m)
    (hS : ∀ y ∈ Θ.source, (y ∈ S ↔ Θ y ∈ M)) (p : S) (hp : (p : Y) ∈ Θ.source) :
    ∃ c : OpenPartialHomeomorph S H, p ∈ c.source := by
  classical
  let G : H → S := fun z => if h : Θ.symm (l z) ∈ S then ⟨_, h⟩ else p
  have hG : ∀ z ∈ l ⁻¹' Θ.target, (G z : Y) = Θ.symm (l z) := by
    intro z hz
    have h1 : Θ.symm (l z) ∈ Θ.source := Θ.map_target hz
    have h2 : Θ.symm (l z) ∈ S := (hS _ h1).2 (by rw [Θ.right_inv hz]; exact hlM z)
    simp [G, h2]
  have hmap : ∀ x : S, (x : Y) ∈ Θ.source → l (σ (Θ x)) ∈ Θ.target := by
    intro x hx
    rw [hlσ _ ((hS _ hx).1 x.2)]
    exact Θ.map_source hx
  refine ⟨{ toFun := fun x => σ (Θ x),
             invFun := G,
             source := {x | (x : Y) ∈ Θ.source},
             target := l ⁻¹' Θ.target,
             map_source' := fun x hx => hmap x hx,
             map_target' := ?_,
             left_inv' := ?_,
             right_inv' := ?_,
             open_source := Θ.open_source.preimage continuous_subtype_val,
             open_target := Θ.open_target.preimage hl,
             continuousOn_toFun := ?_,
             continuousOn_invFun := ?_ }, hp⟩
  · intro z hz
    change (G z : Y) ∈ Θ.source
    rw [hG z hz]
    exact Θ.map_target hz
  · intro x hx
    apply Subtype.ext
    rw [hG _ (hmap x hx), hlσ _ ((hS _ hx).1 x.2), Θ.left_inv hx]
  · intro z hz
    rw [hG z hz, Θ.right_inv hz, hσl]
  · exact hσ.comp (Θ.continuousOn.comp continuous_subtype_val.continuousOn (fun x hx => hx))
      (fun x hx => (hS _ hx).1 x.2)
  · refine (Topology.IsInducing.subtypeVal.continuousOn_iff).2 ?_
    exact (Θ.continuousOn_symm.comp hl.continuousOn (fun z hz => hz)).congr
      (fun z hz => hG z hz)

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.HilbertSmith.hs_corner_region_boundary_mod_two_vanishing
end

section
namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.HilbertSmith.hs_corner_region_boundary_mod_two_vanishing
open Set Function
open scoped Topology ContDiff

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_region_boundary_mod_two_vanishing.nonempty_chartedSpace_of_forall, obligation o361, Submission/Obl/hs_corner_region_boundary_mod_two_vanishing/BoundaryCharts.lean:80-88, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from same-tree o306, sessions x0562 and x0653, commit 8b7b434.
--   where it stands there: section | namespace Submission.Obl.hs_corner_region_boundary_mod_two_vanishing | open Set Function | open scoped Topology ContDiff
/-- A space in which every point lies in the source of some chart is a charted space. -/
theorem nonempty_chartedSpace_of_forall {X H : Type*} [TopologicalSpace X] [TopologicalSpace H]
    (h : ∀ x : X, ∃ c : OpenPartialHomeomorph X H, x ∈ c.source) :
    Nonempty (ChartedSpace H X) := by
  choose c hc using h
  exact ⟨{ atlas := Set.range c,
           chartAt := c,
           mem_chart_source := hc,
           chart_mem_atlas := fun x => ⟨x, rfl⟩ }⟩

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.HilbertSmith.hs_corner_region_boundary_mod_two_vanishing
end

end
