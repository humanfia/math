-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/RegionSurgery.lean.
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.PlaneJoin

/-! The closed regions obtained by undoing a planar disk cut, on either side. -/

open Set Filter LeanEval.KnotTheory
open scoped Topology

namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing

/-- A and B are the two original surface disks. The interior W of the added disk
contains all other points common to the two capped surfaces. -/
structure CutPatches (P Q A B W : Set R3) : Prop where
  left : closure (frontier P \ frontier Q) = A
  right : closure (frontier Q \ frontier P) = B
  rim : frontier P ∩ frontier Q ⊆ W ∪ (A ∩ B)

theorem CutPatches.of_disks {P Q A B C W : Set R3} (fp : frontier P = A ∪ C)
    (fq : frontier Q = B ∪ C) (hab : A ∩ B ⊆ C) (ha : closure (A \ C) = A)
    (hb : closure (B \ C) = B) (hC : C ⊆ W ∪ (A ∩ B)) : CutPatches P Q A B W := by
  have hL : frontier P \ frontier Q = A \ C := by
    rw [fp,fq]
    ext x
    have hh : x ∈ A → x ∈ B → x ∈ C := fun u v => hab ⟨u,v⟩
    simp only [Set.mem_sdiff,mem_union]
    tauto
  have hR : frontier Q \ frontier P = B \ C := by
    rw [fp,fq]
    ext x
    have hh : x ∈ A → x ∈ B → x ∈ C := fun u v => hab ⟨u,v⟩
    simp only [Set.mem_sdiff,mem_union]
    tauto
  refine ⟨hL ▸ ha,hR ▸ hb,?_⟩
  rw [fp,fq]
  rintro x ⟨h,h'⟩
  exact hC (h.elim (fun hx => h'.elim (fun hy => hab ⟨hx,hy⟩) id) id)

private theorem CutPatches.cover_frontiers {P Q A B W : Set R3} (h : CutPatches P Q A B W) :
    frontier P ∪ frontier Q ⊆ (A ∪ B) ∪ W := by
  intro x hx
  by_cases hh : x ∈ frontier P ∩ frontier Q
  · exact (h.rim hh).elim Or.inr (fun hi => Or.inl (Or.inl hi.1))
  rcases hx with hp | hq
  · exact Or.inl (Or.inl (h.left ▸ subset_closure (⟨hp,fun hq => hh ⟨hp,hq⟩⟩ : x ∈ frontier P \ frontier Q)))
  · exact Or.inl (Or.inr (h.right ▸ subset_closure (⟨hq,fun hp => hh ⟨hp,hq⟩⟩ : x ∈ frontier Q \ frontier P)))

private theorem free_frontier_union {P Q : Set R3} (pc : IsClosed P) (qc : IsClosed Q)
    (hdis : Disjoint (interior Q) P) : frontier P \ frontier Q ⊆ frontier (P ∪ Q) := by
  rintro x ⟨hp,hq⟩
  have hx := pc.frontier_subset hp
  have hnot : x ∉ Q := fun h => hq ⟨subset_closure h,fun hi => disjoint_left.mp hdis hi hx⟩
  rw [frontier_eq_closure_inter_closure] at hp ⊢
  refine ⟨subset_closure (Or.inl hx),?_⟩
  rw [compl_union]
  exact (qc.isOpen_compl.closure_inter ⟨hp.2,hnot⟩)

/-- When the pieces meet only at their frontiers, their union removes the entire
interior of the auxiliary disk from its frontier and restores the two original disks. -/
theorem union_cut_region_of_interior {P Q A B W : Set R3} (pc : IsCompact P) (qc : IsCompact Q)
    (pr : closure (interior P) = P) (qr : closure (interior Q) = Q)
    (h : CutPatches P Q A B W) (hi : W ⊆ interior (P ∪ Q))
    (hd : Disjoint (interior P) Q) (hd' : Disjoint (interior Q) P) :
    IsCompact (P ∪ Q) ∧ closure (interior (P ∪ Q)) = P ∪ Q ∧ frontier (P ∪ Q) = A ∪ B := by
  have hclosed := (pc.union qc).isClosed
  have hreg : closure (interior (P ∪ Q)) = P ∪ Q := hclosed.closure_interior_subset.antisymm
    (union_subset (pr.symm.subset.trans (closure_mono (interior_mono subset_union_left)))
      (qr.symm.subset.trans (closure_mono (interior_mono subset_union_right))))
  refine ⟨pc.union qc,hreg,Subset.antisymm (fun x hx => ?_) (union_subset ?_ ?_)⟩
  · have hf : x ∈ frontier P ∪ frontier Q := (frontier_union_subset P Q hx).elim
      (fun hh => Or.inl hh.1) (fun hh => Or.inr hh.2)
    exact (h.cover_frontiers hf).resolve_right (fun hw => hx.2 (hi hw))
  · rw [← h.left]
    exact closure_minimal (free_frontier_union pc.isClosed qc.isClosed hd') isClosed_frontier
  · rw [← h.right,union_comm P Q]
    exact closure_minimal (free_frontier_union qc.isClosed pc.isClosed hd) isClosed_frontier

theorem union_cut_region {P Q A B W : Set R3} (pc : IsCompact P) (qc : IsCompact Q)
    (pr : closure (interior P) = P) (qr : closure (interior Q) = Q) {q : Frame} {c : ℝ}
    (h : CutPatches P Q A B W) (hi : PlaneInterface q c P Q W)
    (hd : Disjoint (interior P) Q) (hd' : Disjoint (interior Q) P) :
    IsCompact (P ∪ Q) ∧ closure (interior (P ∪ Q)) = P ∪ Q ∧ frontier (P ∪ Q) = A ∪ B := by
  exact union_cut_region_of_interior pc qc pr qr h (hi.interior_union pr qr hd) hd hd'

/-- For nested capped regions the discarded common disk disappears upon taking
the regular closed difference. The larger region is the union along exactly the
smaller region's free disk A. -/
theorem nested_cut_region_of_agreement {P Q A B W : Set R3} (pc : IsCompact P) (qc : IsCompact Q)
    (pr : closure (interior P) = P) (qr : closure (interior Q) = Q)
    (h : CutPatches P Q A B W) (hi : ∀ x ∈ W, ∀ᶠ y in 𝓝 x, y ∈ P ↔ y ∈ Q) (hs : P ⊆ Q) :
    let R := closure (interior Q \ P)
    IsCompact R ∧ closure (interior R) = R ∧ frontier R = A ∪ B ∧
      P ∪ R = Q ∧ P ∩ R = A := by
  let O := interior Q \ P
  let R := closure O
  have hopen : IsOpen O := isOpen_interior.sdiff pc.isClosed
  have hclosed : IsClosed R := isClosed_closure
  have hO : O ⊆ interior R := interior_maximal subset_closure hopen
  have hRQ : R ⊆ Q := closure_minimal (fun x h => interior_subset h.1) qc.isClosed
  have hNo : R ⊆ (interior P)ᶜ := closure_minimal
    (fun x h hin => h.2 (interior_subset hin)) isOpen_interior.isClosed_compl
  have hNo' : P ⊆ (interior R)ᶜ := pr ▸ closure_minimal
    (fun x hx hr => hNo (interior_subset hr) hx) isOpen_interior.isClosed_compl
  have hW (x) (hw : x ∈ W) : x ∉ R := by
    intro hr
    obtain ⟨y,he,hy⟩ := mem_closure_iff_nhds.mp hr _ (hi x hw)
    exact hy.2 (he.mpr (interior_subset hy.1))
  have hA : frontier P \ frontier Q ⊆ frontier R := by
    rintro x ⟨hp,hq⟩
    have hx := pc.isClosed.frontier_subset hp
    have hqin : x ∈ interior Q := by_contra (fun hn => hq ⟨subset_closure (hs hx),hn⟩)
    have hcP : x ∈ closure Pᶜ := by rw [frontier_eq_closure_inter_closure] at hp; exact hp.2
    have hr : x ∈ R := isOpen_interior.inter_closure ⟨hqin,hcP⟩
    exact ⟨subset_closure hr,hNo' hx⟩
  have hB : frontier Q \ frontier P ⊆ frontier R := by
    rintro x ⟨hq,hp⟩
    have hx : x ∉ P := fun hP => hp ⟨subset_closure hP,fun hin => hq.2 (interior_mono hs hin)⟩
    have hcQ : x ∈ closure (interior Q) := qr.symm ▸ qc.isClosed.frontier_subset hq
    have hr : x ∈ R := pc.isClosed.isOpen_compl.closure_inter ⟨hcQ,hx⟩
    exact ⟨subset_closure hr,fun hin => hq.2 (interior_mono hRQ hin)⟩
  have ha : A ⊆ frontier R := h.left ▸ closure_minimal hA isClosed_frontier
  have hb : B ⊆ frontier R := h.right ▸ closure_minimal hB isClosed_frontier
  change IsCompact R ∧ closure (interior R) = R ∧ frontier R = A ∪ B ∧ P ∪ R = Q ∧ P ∩ R = A
  refine ⟨qc.of_isClosed_subset hclosed hRQ,hclosed.closure_interior_subset.antisymm (closure_mono hO),
    Subset.antisymm (fun x hx => ?_) (union_subset ha hb),
    Subset.antisymm (union_subset hs hRQ) ?_,Subset.antisymm (fun x hx => ?_) ?_⟩
  · have hr := hclosed.frontier_subset hx
    have hf : x ∈ frontier P ∪ frontier Q := by
      by_cases hin : x ∈ interior Q
      · exact Or.inl ⟨subset_closure (by_contra fun hn => hx.2 (hO ⟨hin,hn⟩)),hNo hr⟩
      · exact Or.inr ⟨subset_closure (hRQ hr),hin⟩
    exact (h.cover_frontiers hf).resolve_right (fun hw => hW x hw hr)
  · rw [← qr]
    apply closure_minimal _ (pc.isClosed.union hclosed)
    intro x hx
    by_cases hm : x ∈ P
    · exact Or.inl hm
    · exact Or.inr (subset_closure (⟨hx,hm⟩ : x ∈ O))
  · have hfp : x ∈ frontier P := ⟨subset_closure hx.1,hNo hx.2⟩
    by_cases hfq : x ∈ frontier Q
    · exact (h.rim ⟨hfp,hfq⟩).elim (fun hw => (hW x hw hx.2).elim) And.left
    · exact h.left ▸ subset_closure (⟨hfp,hfq⟩ : x ∈ frontier P \ frontier Q)
  · refine subset_inter ?_ (ha.trans hclosed.frontier_subset)
    rw [← h.left]
    exact closure_minimal (sdiff_subset.trans pc.isClosed.frontier_subset) pc.isClosed

theorem nested_cut_region {P Q A B W : Set R3} (pc : IsCompact P) (qc : IsCompact Q)
    (pr : closure (interior P) = P) (qr : closure (interior Q) = Q) {q : Frame} {c : ℝ}
    (h : CutPatches P Q A B W) (hi : PlaneInterface q c P Q W) (hs : P ⊆ Q) :
    let R := closure (interior Q \ P)
    IsCompact R ∧ closure (interior R) = R ∧ frontier R = A ∪ B ∧
      P ∪ R = Q ∧ P ∩ R = A := by
  exact nested_cut_region_of_agreement pc qc pr qr h (fun _ hx => hi.agree_of_subset pr qr hs hx) hs

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing
