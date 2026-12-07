-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/Surgery/PolygonRegions.lean.
-- Adapted from o150/x0392 at 715ed45, Surgery/PolygonRegions.lean.
-- Adapted from LOT o011, branch x0328, 0ed8345, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/Markov/Meridian/PolygonRegions.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Surgery.PolygonParents

/-! Incidence of polygonal regions and cuffs before and after a paired reattachment. -/

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PolygonClocks.Meridian.NestedPolygons.Parents

open Set Function Topology
open LeanEval.Topology.ClassificationOfSurfaces.Moise (Plane)
open Piccirillo__plBallOfPolyhedralBoundaryImage (ChartFormulas)

noncomputable section

variable {I : Type*} {J : NestedPolygons I} (N : J.Parents)

def cutRegion (v : Option I) : Set Plane :=
  {x | x ∈ J.cap v ∧ ∀ i, N.parent i = v → x ∉ interior (J.cap (some i))}

theorem cutRegion_closed (v : Option I) : IsClosed (N.cutRegion v) := by
  have eq : N.cutRegion v = J.cap v ∩ ⋂ i : {i : I // N.parent i = v}, (interior (J.cap (some i.val)))ᶜ := by
    ext x
    simp [cutRegion]
  rw [eq]
  exact (J.polygon v).isCompact_closedRegion.isClosed.inter (isClosed_iInter fun _ => isOpen_interior.isClosed_compl)

theorem misses_inner [Finite I] {v : Option I} {i : I} {x : Plane} (hx : x ∈ N.cutRegion v)
    (sub : J.cap (some i) ⊆ interior (J.cap v)) : x ∉ interior (J.cap (some i)) := by
  obtain ⟨k,hk,covered⟩ := N.covering_child i v sub
  exact fun inside => hx.2 k hk (interior_mono covered inside)

/-- A cuff belongs only to the region it encloses and the region directly
outside it. This statement is for the original unswitched planar coordinates. -/
theorem regions_at_rim [Finite I] (i : I) (v : Option I) {x : Plane}
    (hx : x ∈ N.cutRegion v) (hr : x ∈ J.rim (some i)) : v = some i ∨ v = N.parent i := by
  by_cases eq : v = some i
  · exact Or.inl eq
  have front : x ∈ frontier (J.cap (some i)) := by rwa [(J.polygon _).frontier_closedRegion]
  rcases J.compare eq with h|h|h
  · exact (front.2 (h hx.1)).elim
  · obtain ⟨k,hk,sub⟩ := N.covering_child i v h
    by_cases ik : i = k
    · exact Or.inr (ik ▸ hk.symm)
    · exact (hx.2 k hk (J.deep_of_subset (fun e => ik (Option.some.inj e)) sub (J.rim_in_cap _ hr))).elim
  · exact (disjoint_left.mp h hx.1 (J.rim_in_cap _ hr)).elim

/-- Two distinct cut regions can overlap only on the shared polygonal rim
of a parent and its direct child. -/
theorem regions_meet [Finite I] (u v : Option I) {x : Plane} (hu : x ∈ N.cutRegion u) (hv : x ∈ N.cutRegion v) :
    u = v ∨ ∃ i, x ∈ J.rim (some i) ∧
      ((u = some i ∧ v = N.parent i) ∨ (v = some i ∧ u = N.parent i)) := by
  by_cases eq : u = v
  · exact Or.inl eq
  have joint (a b : Option I) (ne : a ≠ b) (ha : x ∈ N.cutRegion a) (hb : x ∈ N.cutRegion b)
      (deeper : J.cap a ⊆ interior (J.cap b)) :
      ∃ i, x ∈ J.rim (some i) ∧ a = some i ∧ b = N.parent i := by
    cases a with
    | none =>
      cases b with
      | none => exact (ne rfl).elim
      | some j => exact (J.not_deep none (deeper.trans (interior_subset.trans (J.within j)))).elim
    | some i =>
      have r : x ∈ frontier (J.cap (some i)) := ⟨subset_closure ha.1,N.misses_inner hb deeper⟩
      have rim : x ∈ J.rim (some i) := by
        rw [(J.polygon _).frontier_closedRegion] at r
        exact r
      exact ⟨i,rim,rfl,(N.regions_at_rim i b hb rim).resolve_left ne.symm⟩
  rcases J.compare eq with a|a|a
  · obtain ⟨i,hr,hi,hj⟩ := joint u v eq hu hv a
    exact Or.inr ⟨i,hr,Or.inl ⟨hi,hj⟩⟩
  · obtain ⟨i,hr,hi,hj⟩ := joint v u (Ne.symm eq) hv hu a
    exact Or.inr ⟨i,hr,Or.inr ⟨hi,hj⟩⟩
  · exact (disjoint_left.mp a hu.1 hv.1).elim

/-- A single open neighborhood of a cuff misses every nonincident closed
region, uniformly all around the cuff. -/
theorem near_rim [Finite I] (i : I) : ∃ W : Set Plane, IsOpen W ∧ J.rim (some i) ⊆ W ∧
    ∀ v x, x ∈ W → x ∈ N.cutRegion v → v = some i ∨ v = N.parent i := by
  let Bad := {v : Option I // v ≠ some i ∧ v ≠ N.parent i}
  let V := ⋃ v : Bad, N.cutRegion v.val
  have closed : IsClosed V := isClosed_iUnion_of_finite fun v => N.cutRegion_closed v.val
  refine ⟨Vᶜ,closed.isOpen_compl,?_,?_⟩
  · intro x hr bad
    obtain ⟨v,hv⟩ := mem_iUnion.mp bad
    exact (N.regions_at_rim i v.val hv hr).elim v.property.1 v.property.2
  · intro v x hx hv
    by_contra! h
    exact hx (mem_iUnion.mpr ⟨⟨v,h⟩,hv⟩)

/-- Permuting fillings never changes the original cut regions. It only
changes which marked cap fills each hole. -/
def reattach (σ : Equiv.Perm I) (e : ∀ i, J.cap (some (σ i)) ≃ₜ J.cap (some i))
    (affine : ∀ i, ChartFormulas (e i))
    (rim : ∀ (i) (x : J.cap (some (σ i))), x.val ∈ J.rim (some (σ i)) → (e i x).val ∈ J.rim (some i)) :
    CapAttachments I Plane where
  parent i := N.parent (σ i)
  cap := J.cap
  socket i := J.cap (some (σ i))
  closed_cap v := (J.polygon v).isCompact_closedRegion.isClosed
  closed_socket i := (J.polygon _).isCompact_closedRegion.isClosed
  inside i := N.inside (σ i)
  siblings i j eq ne := N.siblings (σ i) (σ j) eq (fun h => ne (σ.injective h))
  marking := e
  affine := affine
  outer_rim i x h := by
    rw [(J.polygon _).frontier_closedRegion] at h ⊢
    exact rim i x h

theorem reattach_region (σ : Equiv.Perm I) (e : ∀ i, J.cap (some (σ i)) ≃ₜ J.cap (some i))
    (affine : ∀ i, ChartFormulas (e i)) (rim) (v : Option I) :
    (N.reattach σ e affine rim).region v = N.cutRegion v := by
  ext x
  constructor
  · rintro ⟨hx,h⟩
    refine ⟨hx,fun i hi => ?_⟩
    simpa only [reattach,σ.apply_symm_apply] using h (σ.symm i) (by simpa [reattach] using hi)
  · rintro ⟨hx,h⟩
    exact ⟨hx,fun i hi => h (σ i) hi⟩

end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PolygonClocks.Meridian.NestedPolygons.Parents
