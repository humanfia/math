-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/CutChambers.lean.
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.CapBody
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.CapRegion

/-! Disjoint and nested configurations of the regions bounded by two capped spheres. -/

open Set LeanEval.KnotTheory

namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing

/-- A compact set cannot leave a plane if its whole frontier stays in that plane. -/
theorem contained_in_plane_of_frontier {P : Set R3} (hc : IsCompact P) (q : Frame) (c : ℝ)
    (hf : ∀ x ∈ frontier P, height q x = c) : ∀ x ∈ P, height q x = c := by
  let e := q.toContinuousAffineEquiv.toHomeomorph.trans Pyramid.pack.toContinuousLinearEquiv.toHomeomorph
  have he (x : R3) : e x 2 = height q x := rfl
  intro x hx
  obtain ⟨y,hy,_,_,hxy,_,_⟩ := horizontal_frontier_segment (hc.image e.continuous) (mem_image_of_mem e hx)
  rw [← e.image_frontier] at hy
  obtain ⟨p,hp,rfl⟩ := hy
  exact (he x).symm.trans (hxy.symm.trans ((he p).trans (hf p hp)))

private theorem plane_empty_interior (q : Frame) (c : ℝ) :
    interior {x | height q x = c} = ∅ := by
  let e := q.toContinuousAffineEquiv.toHomeomorph
  have he : {x | height q x = c} = e ⁻¹' ((univ : Set SlicePlane) ×ˢ {c}) := by
    ext x
    exact ⟨fun h => ⟨mem_univ _,h⟩,fun h => h.2⟩
  rw [he,← e.preimage_interior,interior_prod_eq,interior_singleton,prod_empty,preimage_empty]

/-- A preconnected set missing the frontier of a closed set lies on one open side. -/
theorem side_of_preconnected {P Z : Set R3} (hp : IsPreconnected Z) (hc : IsClosed P)
    (hh : ∀ x ∈ Z, x ∉ frontier P) : Z ⊆ interior P ∨ Z ⊆ Pᶜ := by
  apply hp.subset_or_subset isOpen_interior hc.isOpen_compl
    (disjoint_compl_right.mono_left interior_subset)
  intro x hx
  by_cases he : x ∈ P
  · exact Or.inl (by_contra fun hn => hh x hx ⟨subset_closure he,hn⟩)
  · exact Or.inr he

private theorem separate_or_subset {P Q : Set R3} (hp : closure (interior P) = P)
    (hc : IsClosed Q) (hi : IsPreconnected (interior P))
    (h : frontier Q \ frontier P ⊆ Pᶜ) :
    (Disjoint (interior P) Q ∧ Disjoint (interior Q) P) ∨ P ⊆ Q := by
  have hx (x) (hin : x ∈ interior P) (hf : x ∈ frontier Q) : False :=
    h ⟨hf,fun hfp => hfp.2 hin⟩ (interior_subset hin)
  rcases side_of_preconnected hi hc hx with hin | hout
  · exact Or.inr (hp ▸ closure_minimal (hin.trans interior_subset) hc)
  · have hs : interior P ⊆ (interior Q)ᶜ := hout.trans (compl_subset_compl.mpr interior_subset)
    have hs' : P ⊆ (interior Q)ᶜ := hp ▸ closure_minimal hs isOpen_interior.isClosed_compl
    exact Or.inl ⟨disjoint_left.mpr (fun _ hP hQ => hout hP hQ),
      disjoint_left.mpr (fun _ hQ hP => hs' hP hQ)⟩

/-- Separate the two compact chambers once their union cannot have its whole frontier on the contact set unless one contains the other. -/
theorem disjoint_or_nested_of_union_frontier {P Q : Set R3} (pc : IsCompact P) (qc : IsCompact Q)
    (pr : closure (interior P) = P) (qr : closure (interior Q) = Q)
    (pi' : IsPreconnected (interior P)) (qi : IsPreconnected (interior Q))
    (pa : IsPreconnected (frontier P \ frontier Q))
    (qa : IsPreconnected (frontier Q \ frontier P))
    (bounds : frontier (P ∪ Q) ⊆ frontier P ∩ frontier Q → P ⊆ Q ∨ Q ⊆ P) :
    (Disjoint (interior P) Q ∧ Disjoint (interior Q) P ∧ P ∩ Q = frontier P ∩ frontier Q) ∨
      P ⊆ Q ∨ Q ⊆ P := by
  have done' (hh : Disjoint (interior P) Q ∧ Disjoint (interior Q) P) :
      Disjoint (interior P) Q ∧ Disjoint (interior Q) P ∧ P ∩ Q = frontier P ∩ frontier Q := by
    refine ⟨hh.1,hh.2,Subset.antisymm (fun x h => ?_) (inter_subset_inter pc.isClosed.frontier_subset qc.isClosed.frontier_subset)⟩
    exact ⟨⟨subset_closure h.1,fun hi => disjoint_left.mp hh.1 hi h.2⟩,
      ⟨subset_closure h.2,fun hi => disjoint_left.mp hh.2 hi h.1⟩⟩
  rcases side_of_preconnected pa qc.isClosed (fun _ h => h.2) with hinP | houtP
  swap
  · rcases separate_or_subset qr pc.isClosed qi houtP with hs | hs
    · exact Or.inl (done' ⟨hs.2,hs.1⟩)
    · exact Or.inr (Or.inr hs)
  rcases side_of_preconnected qa pc.isClosed (fun _ h => h.2) with hinQ | houtQ
  swap
  · rcases separate_or_subset pr qc.isClosed pi' houtQ with hs | hs
    · exact Or.inl (done' hs)
    · exact Or.inr (Or.inl hs)
  apply Or.inr
  apply bounds
  intro x hx
  rcases frontier_union_subset P Q hx with h | h
  · refine ⟨h.1,by_contra (fun hn => ?_)⟩
    have ho := hinP ⟨h.1,hn⟩
    have he := h.2
    rw [closure_compl] at he
    exact he ho
  · refine ⟨by_contra (fun hn => ?_),h.2⟩
    have ho := hinQ ⟨h.2,hn⟩
    have he := h.1
    rw [closure_compl] at he
    exact he ho

/-- If the common part of two compact ball boundaries lies in one plane, and the
two remaining boundary patches are connected, their solids are nested or meet
only along that common part. Both alternatives also include degenerate empty cases. -/
theorem disjoint_or_nested {P Q : Set R3} (pc : IsCompact P) (qc : IsCompact Q)
    (pr : closure (interior P) = P) (qr : closure (interior Q) = Q)
    (pi' : IsPreconnected (interior P)) (qi : IsPreconnected (interior Q))
    (pa : IsPreconnected (frontier P \ frontier Q))
    (qa : IsPreconnected (frontier Q \ frontier P))
    (q : Frame) (c : ℝ) (hplane : ∀ x ∈ frontier P ∩ frontier Q, height q x = c) :
    (Disjoint (interior P) Q ∧ Disjoint (interior Q) P ∧ P ∩ Q = frontier P ∩ frontier Q) ∨
      P ⊆ Q ∨ Q ⊆ P := by
  apply disjoint_or_nested_of_union_frontier pc qc pr qr pi' qi pa qa
  intro hf
  have hsub : P ⊆ {x | height q x = c} :=
    fun x hx => contained_in_plane_of_frontier (pc.union qc) q c (fun y hy => hplane y (hf hy)) x (Or.inl hx)
  have hi := interior_mono hsub
  rw [plane_empty_interior] at hi
  have he : P = ∅ := by rw [← pr,subset_empty_iff.mp hi,closure_empty]
  exact Or.inl (he ▸ empty_subset _)

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing
