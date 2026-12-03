import Mathlib
import Submission.Seed.HSPort.hs_wandering_point.Wandering
import Submission.Seed.HSPort.hs_newman.Cyclic.Topology

namespace Submission.Obl.hs304_newman_no_small_finite

open Set Filter Topology Function

/-- A periodic homeomorphism has connected invariant neighborhoods, as small as
prescribed, at each fixed point of a locally connected space. -/
theorem invariant_connected_nhds
    {X : Type*} [TopologicalSpace X] [LocallyConnectedSpace X]
    (g : X ≃ₜ X) (q : ℕ) (hq : 0 < q) (hperiod : (g : X → X)^[q] = id)
    (x : X) (hx : g x = x) {U : Set X} (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ W : Set X, IsOpen W ∧ IsConnected W ∧ x ∈ W ∧ W ⊆ U ∧ g '' W = W := by
  let S : Set X := ⋂ i : Fin q, (g : X → X)^[i.val] ⁻¹' U
  have hS : IsOpen S := isOpen_iInter_of_finite fun i =>
    hU.preimage (g.continuous.iterate i.val)
  have hxS : x ∈ S := mem_iInter.mpr fun i => by
    change (g : X → X)^[i.val] x ∈ U
    simpa only [iterate_fixed hx] using hxU
  have hgS : g '' S = S :=
    Submission.Seed.HSPort.hs_newman.Cyclic.invariant_core_image g hq hperiod U
  let W := connectedComponentIn S x
  have hxW : x ∈ W := mem_connectedComponentIn hxS
  have hmap : MapsTo g W W := by
    have h := g.continuous.continuousOn.mapsTo_connectedComponentIn hxS
    rw [hgS, hx] at h
    exact h
  refine ⟨W, hS.connectedComponentIn, ⟨⟨x, hxW⟩, isPreconnected_connectedComponentIn⟩, hxW, ?_, ?_⟩
  · intro y hy
    have hyS := connectedComponentIn_subset S x hy
    exact mem_iInter.mp hyS ⟨0, hq⟩
  · apply subset_antisymm hmap.image_subset
    intro y hy
    have hit : ∀ i : ℕ, (g : X → X)^[i] y ∈ W := by
      intro i
      induction i with
      | zero => exact hy
      | succ i hi =>
        rw [iterate_succ_apply']
        exact hmap hi
    refine ⟨(g : X → X)^[q - 1] y, hit _, ?_⟩
    rw [← iterate_succ_apply' (g : X → X), Nat.succ_eq_add_one, Nat.sub_add_cancel hq, hperiod]
    rfl

/-- Euclidean Newman rigidity propagates across charts on a connected manifold. -/
theorem manifold_periodic_rigidity
    {E : Type*} [TopologicalSpace E] [LocallyConnectedSpace E]
    (hN : ∀ V : Set E, IsOpen V → IsConnected V →
      ∀ (h : V ≃ₜ V) (q : ℕ), 0 < q → (h : V → V)^[q] = id →
      (∃ U : Set V, IsOpen U ∧ U.Nonempty ∧ ∀ x ∈ U, h x = x) →
      ∀ x, h x = x)
    {M : Type*} [TopologicalSpace M] [T2Space M] [ConnectedSpace M] [ChartedSpace E M]
    (g : M ≃ₜ M) (q : ℕ) (hq : 0 < q) (hperiod : (g : M → M)^[q] = id)
    (hpatch : ∃ U : Set M, IsOpen U ∧ U.Nonempty ∧ ∀ x ∈ U, g x = x) :
    ∀ x, g x = x := by
  let : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace E M
  let F : Set M := {x | g x = x}
  have hFc : IsClosed F := isClosed_eq g.continuous continuous_id
  have hclosed : IsClosed (interior F) := by
    apply isClosed_of_closure_subset
    intro x hx
    have hxF : g x = x := closure_minimal interior_subset hFc hx
    let e := chartAt E x
    obtain ⟨W, hWo, hWc, hxW, hWS, hgW⟩ :=
      invariant_connected_nhds g q hq hperiod x hxF e.open_source (mem_chart_source E x)
    have hmem : ∀ y : M, y ∈ W ↔ g y ∈ W := fun y =>
      (Set.ext_iff.mp (Submission.Seed.HSPort.hs_newman.Cyclic.preimage_eq_of_image_eq g hgW) y).symm
    let gW := g.subtype hmem
    have hWperiod : (gW : W → W)^[q] = id := by
      funext y
      apply Subtype.ext
      have hs : Semiconj (Subtype.val : W → M) gW g := fun _ => rfl
      simpa only [hperiod, id_eq] using hs.iterate_right q y
    have hWpatch : ∃ U : Set W, IsOpen U ∧ U.Nonempty ∧ ∀ y ∈ U, gW y = y := by
      refine ⟨Subtype.val ⁻¹' interior F, isOpen_interior.preimage continuous_subtype_val, ?_, ?_⟩
      · obtain ⟨y, hyW, hyF⟩ := mem_closure_iff_nhds.mp hx W (hWo.mem_nhds hxW)
        exact ⟨⟨y, hyW⟩, hyF⟩
      · intro y hy
        exact Subtype.ext (show y.val ∈ F from interior_subset hy)
    have hall := Submission.Seed.HSPort.hs_wandering_point.newman_in_chart
      hN e hWo hWc hWS gW q hq hWperiod hWpatch
    apply mem_interior_iff_mem_nhds.mpr
    refine Filter.mem_of_superset (hWo.mem_nhds hxW) ?_
    intro y hy
    exact congrArg Subtype.val (hall ⟨y, hy⟩)
  obtain ⟨U, hU, hUne, hfix⟩ := hpatch
  have hUF : U ⊆ interior F := interior_maximal hfix hU
  have hwhole : interior F = univ :=
    (show IsClopen (interior F) from ⟨hclosed, isOpen_interior⟩).eq_univ (hUne.mono hUF)
  intro x
  exact (show x ∈ F from interior_subset (by rw [hwhole]; trivial))

end Submission.Obl.hs304_newman_no_small_finite
