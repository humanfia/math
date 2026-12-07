import Submission.Obl.Piccirillo__matchSplitRims.Parameters
import Submission.Obl.Piccirillo__triangleMovesOfFinitePLLinkMap.LinkSweep

namespace Submission.Obl.Piccirillo__carriesGridLinkOfReturnMarks

open Set LeanEval.KnotTheory
open Submission.Lib.OrientedPolygonMoves Submission.Lib.OrientedBraidClosure
open Submission.Lib.RibbonPresentation Submission.Lib.ArtinMarkov
open Submission.Obl.Piccirillo__matchSplitRims Submission.Obl.Piccirillo__triangleMovesOfFinitePLLinkMap

theorem represented_carrier {d : Diagram} {L : Set PLKnot} (h : Represents d L) :
    carrier L = ⋃ i, range (component d i) := by
  apply Subset.antisymm
  · apply iUnion₂_subset
    intro P hp
    obtain ⟨i, hi⟩ := h.1 P hp
    have heq : loop P = component d i := by
      funext t
      simp only [loop, component, hi]
    rw [← loop_range, heq]
    exact subset_iUnion (fun j => range (component d j)) i
  · apply iUnion_subset
    intro i
    obtain ⟨P, hp, hP⟩ := h.2 i
    have heq : range (component d i) = P.image := by
      simpa only [image_id, loop_range] using image_range_of_carries hP
    exact heq ▸ component_subset hp

private theorem closed_polygon {P : PLKnot} (hp : P.IsSimple) : IsClosed P.image := by
  have h : SimpleLoop (loop P) := polygon_simpleLoop P hp
  rw [← loop_range, ← h.per.image_Icc zero_lt_one 0]
  exact (isCompact_Icc.image h.cont).isClosed

/-- Within a link a connected set meeting a component lies in it. The finite
union of the other polygon images is closed and disjoint from that component. -/
private theorem subset_component {L : Set PLKnot} (hL : IsLink L) {Q : PLKnot} (hq : Q ∈ L)
    {T : Set R3} (hc : IsPreconnected T) (hin : T ⊆ carrier L)
    (hmeet : (T ∩ Q.image).Nonempty) : T ⊆ Q.image := by
  let rest := carrier (L \ {Q})
  have hclosed : IsClosed rest :=
    hL.1.sdiff.isClosed_biUnion fun R hr => closed_polygon (hL.2.1 R hr.1)
  have hcover : T ⊆ Q.image ∪ rest := by
    intro z hz
    obtain ⟨R, hR, hzR⟩ := mem_iUnion₂.mp (hin hz)
    by_cases he : R = Q
    · exact Or.inl (he ▸ hzR)
    · exact Or.inr (component_subset (show R ∈ L \ {Q} from ⟨hR, he⟩) hzR)
  intro z hz
  by_contra hn
  obtain ⟨y, _, hyQ, hyr⟩ := isPreconnected_closed_iff.mp hc _ _
    (closed_polygon (hL.2.1 Q hq)) hclosed hcover hmeet ⟨z, hz, (hcover hz).resolve_left hn⟩
  obtain ⟨R, hr, hyR⟩ := mem_iUnion₂.mp hyr
  exact disjoint_left.mp (hL.2.2 hr.1 hq hr.2) hyR hyQ

private theorem image_subset_at {L M : Set PLKnot} (h : R3 ≃ₜ R3) (hL : IsLink L)
    (hM : IsLink M) (cover : h '' carrier L = carrier M) {P Q : PLKnot}
    (hp : P ∈ L) (hq : Q ∈ M) {x : R3} (hx : x ∈ P.image) (hy : h x ∈ Q.image) :
    h '' P.image ⊆ Q.image := by
  have hs : SimpleLoop (loop P) := polygon_simpleLoop P (hL.2.1 P hp)
  have hc : IsPreconnected P.image := loop_range P ▸ isPreconnected_range hs.cont
  apply subset_component hM hq (hc.image _ h.continuous.continuousOn)
  · rw [← cover]
    exact image_mono (component_subset hp)
  · exact ⟨h x, mem_image_of_mem h hx, hy⟩

theorem image_eq_at {L M : Set PLKnot} (h : R3 ≃ₜ R3) (hL : IsLink L) (hM : IsLink M)
    (cover : h '' carrier L = carrier M) {P Q : PLKnot}
    (hp : P ∈ L) (hq : Q ∈ M) {x : R3} (hx : x ∈ P.image) (hy : h x ∈ Q.image) :
    h '' P.image = Q.image := by
  apply Subset.antisymm (image_subset_at h hL hM cover hp hq hx hy)
  have back : h.symm '' carrier M = carrier L := by
    rw [← cover, h.image_symm, h.injective.preimage_image]
  have sub := image_subset_at h.symm hM hL back hq hp hy (by simpa using hx)
  intro y hyQ
  exact ⟨h.symm y, sub (mem_image_of_mem _ hyQ), h.apply_symm_apply y⟩

end Submission.Obl.Piccirillo__carriesGridLinkOfReturnMarks
