import Submission.Port.RealIrreducible
import Mathlib

/-!
# Compact basin components and open return maps

A connected component is closed relative to its ambient set. Consequently an
open continuous map which preserves a bounded component of its attracting
basin maps that component onto itself.
-/

open Set Filter Topology

namespace Submission.Obl.parabolic_characteristic_component_attachment

lemma closure_component_inter_subset {X : Type*} [TopologicalSpace X]
    (A : Set X) (a : X) :
    closure (connectedComponentIn A a) ∩ A ⊆ connectedComponentIn A a := by
  intro x hx
  by_cases ha : a ∈ A
  · have hp : IsPreconnected (insert x (connectedComponentIn A a)) :=
      isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _)
        (insert_subset_iff.mpr ⟨hx.1, subset_closure⟩)
    have hs : insert x (connectedComponentIn A a) ⊆ A :=
      insert_subset_iff.mpr ⟨hx.2, connectedComponentIn_subset _ _⟩
    exact hp.subset_connectedComponentIn
      (mem_insert_of_mem _ (mem_connectedComponentIn ha)) hs (mem_insert _ _)
  · simpa [connectedComponentIn_eq_empty ha] using hx.1

/-- An open continuous map preserving a bounded component is surjective on it
provided boundary points cannot map into the component. -/
theorem component_image_eq {X : Type*} [MetricSpace X] [ProperSpace X]
    {f : X → X} {A U : Set X} {a : X}
    (hf : Continuous f) (hfo : IsOpenMap f)
    (hU : U = connectedComponentIn A a) (ha : a ∈ U)
    (ho : IsOpen U) (hb : Bornology.IsBounded U)
    (hmap : MapsTo f U U) (hback : f ⁻¹' U ⊆ A) : f '' U = U := by
  have hUc : IsPreconnected U := by
    rw [hU]
    exact isPreconnected_connectedComponentIn
  refine hmap.image_subset.antisymm ?_
  apply hUc.subset_of_closure_inter_subset (hfo U ho)
    ⟨f a, hmap ha, mem_image_of_mem _ ha⟩
  intro y hy
  have hclosed : IsClosed (f '' closure U) :=
    (hb.isCompact_closure.image hf).isClosed
  have hyimage : y ∈ f '' closure U :=
    closure_minimal (image_mono subset_closure) hclosed hy.1
  obtain ⟨x, hx, rfl⟩ := hyimage
  have hxU : x ∈ U := by
    rw [hU] at hx ⊢
    exact closure_component_inter_subset A a ⟨hx, hback hy.2⟩
  exact mem_image_of_mem _ hxU

/-- Under the same hypotheses, the frontier is also mapped onto itself. -/
theorem component_frontier_image_eq {X : Type*} [MetricSpace X] [ProperSpace X]
    {f : X → X} {A U : Set X} {a : X}
    (hf : Continuous f) (hfo : IsOpenMap f)
    (hU : U = connectedComponentIn A a) (ha : a ∈ U)
    (ho : IsOpen U) (hb : Bornology.IsBounded U)
    (hmap : MapsTo f U U) (hback : f ⁻¹' U ⊆ A) :
    f '' frontier U = frontier U := by
  have him : f '' U = U := component_image_eq hf hfo hU ha ho hb hmap hback
  have hcl : f '' closure U = closure U := by
    have hsub : f '' closure U ⊆ closure U := by
      simpa only [him] using image_closure_subset_closure_image (s := U) hf
    refine hsub.antisymm ?_
    apply closure_minimal _ (hb.isCompact_closure.image hf).isClosed
    calc
      U = f '' U := him.symm
      _ ⊆ f '' closure U := image_mono subset_closure
  simp only [frontier, ho.interior_eq]
  apply Subset.antisymm
  · rintro y ⟨x, hx, rfl⟩
    refine ⟨hcl ▸ mem_image_of_mem f hx.1, ?_⟩
    intro hfx
    apply hx.2
    rw [hU] at hx ⊢
    exact closure_component_inter_subset A a ⟨hx.1, hback hfx⟩
  · intro y hy
    have hyim : y ∈ f '' closure U := hcl.symm ▸ hy.1
    obtain ⟨x, hx, rfl⟩ := hyim
    exact ⟨x, ⟨hx, fun hxU => hy.2 (hmap hxU)⟩, rfl⟩

/-- A preimage of an open subset of the basin still belongs to its interior. -/
lemma preimage_basin_component_subset {X : Type*} [TopologicalSpace X]
    {f : X → X} {U : Set X} {a z : X}
    (hf : Continuous f)
    (hU : U = connectedComponentIn
      (interior {w : X | Tendsto (fun n : ℕ => f^[n] w) atTop (𝓝 z)}) a)
    (ho : IsOpen U) :
    f ⁻¹' U ⊆ interior {w : X | Tendsto (fun n : ℕ => f^[n] w) atTop (𝓝 z)} := by
  apply (ho.preimage hf).subset_interior_iff.mpr
  intro w hw
  have hFw : Tendsto (fun n : ℕ => f^[n] (f w)) atTop (𝓝 z) := by
    have hsubset := (connectedComponentIn_subset
      (interior {w : X | Tendsto (fun n : ℕ => f^[n] w) atTop (𝓝 z)}) a)
    exact interior_subset (hsubset (hU ▸ hw))
  apply (tendsto_add_atTop_iff_nat 1).mp
  simpa only [Nat.add_one, Function.iterate_succ_apply] using hFw

/-- A bounded open forward-invariant component of a basin is mapped onto
itself by a continuous open return map. -/
theorem basin_component_image_eq {X : Type*} [MetricSpace X] [ProperSpace X]
    {f : X → X} {U : Set X} {a z : X}
    (hf : Continuous f) (hfo : IsOpenMap f)
    (hU : U = connectedComponentIn
      (interior {w : X | Tendsto (fun n : ℕ => f^[n] w) atTop (𝓝 z)}) a)
    (ha : a ∈ U) (ho : IsOpen U) (hb : Bornology.IsBounded U)
    (hmap : MapsTo f U U) : f '' U = U :=
  component_image_eq hf hfo hU ha ho hb hmap
    (preimage_basin_component_subset hf hU ho)

/-- The frontier of a bounded basin component is invariant and is covered by
its continuous open return map. -/
theorem basin_component_frontier_image_eq {X : Type*} [MetricSpace X] [ProperSpace X]
    {f : X → X} {U : Set X} {a z : X}
    (hf : Continuous f) (hfo : IsOpenMap f)
    (hU : U = connectedComponentIn
      (interior {w : X | Tendsto (fun n : ℕ => f^[n] w) atTop (𝓝 z)}) a)
    (ha : a ∈ U) (ho : IsOpen U) (hb : Bornology.IsBounded U)
    (hmap : MapsTo f U U) : f '' frontier U = frontier U :=
  component_frontier_image_eq hf hfo hU ha ho hb hmap
    (preimage_basin_component_subset hf hU ho)

end Submission.Obl.parabolic_characteristic_component_attachment
