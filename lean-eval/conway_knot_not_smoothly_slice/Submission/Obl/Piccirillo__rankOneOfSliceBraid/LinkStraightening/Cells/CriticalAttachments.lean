-- Adapted from this LOT tree, o088/x0337 at 9084d9d, Submission/Obl/Piccirillo__plApproximationOnOpenSet/CriticalAttachments.lean.
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.FiniteSkeleton

open Set Filter Topology Geometry LeanEval.KnotTheory

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Cells

open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage

/-- Local relative straightening of one simplex with its entire boundary prescribed.
The cases n=2 and n=3 concern one segment and one triangle, respectively. -/
def FullBoundaryStraightening (n : ℕ) : Prop :=
  ∀ (s : Finset R3) (h : R3 ≃ₜ R3) (U : Set R3), s.card = n →
    AffineIndependent ℝ ((↑) : s → R3) → IsOpen U → faceHull s \ faceRim s ⊆ U →
    (∀ x ∈ faceRim s, HasAffineFormulasAt h x) →
    ∃ (g : R3 ≃ₜ R3) (K : Set R3), IsCompact K ∧ K ⊆ U ∧ EqOn g h Kᶜ ∧
      ∀ x ∈ faceHull s, HasAffineFormulasAt g x

noncomputable def meshSkeleton (M : SimplicialComplex ℝ R3) (n : ℕ) : Set R3 :=
  {x | ∃ s ∈ M.faces, s.card ≤ n ∧ x ∈ faceHull s}

theorem meshSkeleton_closed {M : SimplicialComplex ℝ R3} (hM : M.faces.Finite) (n : ℕ) :
    IsClosed (meshSkeleton M n) := by
  have he : meshSkeleton M n = ⋃ s ∈ {s ∈ M.faces | s.card ≤ n}, faceHull s := by
    ext x
    simp [meshSkeleton,and_assoc]
  rw [he]
  exact (hM.sep (fun s => s.card ≤ n)).isClosed_biUnion fun s _ => (faceHull_compact s).isClosed

private theorem straighten_layer {n : ℕ} (crit : FullBoundaryStraightening n)
    (I : Finset (Finset R3)) {G U : Set R3} (ho : IsOpen U) (hc : IsClosed G)
    (h : R3 ≃ₜ R3) (hOld : ∀ x ∈ G, HasAffineFormulasAt h x)
    (hC : ∀ s ∈ I, s.card = n ∧ AffineIndependent ℝ ((↑) : s → R3) ∧
      faceRim s ⊆ G ∧ faceHull s \ faceRim s ⊆ U \ G)
    (hsep : ∀ s ∈ I, ∀ t ∈ I, s ≠ t → faceHull s ∩ faceHull t ⊆ faceRim s) :
    ∃ (g : R3 ≃ₜ R3) (K : Set R3), IsCompact K ∧ K ⊆ U \ G ∧ EqOn g h Kᶜ ∧
      ∀ x ∈ G ∪ ⋃ s ∈ I, faceHull s, HasAffineFormulasAt g x := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨h,∅,isCompact_empty,empty_subset _,fun _ _ => rfl,by simpa using hOld⟩
  | @insert s I hs ih =>
    have hii := Finset.mem_insert_self s I
    have into {t} (ht : t ∈ I) := Finset.mem_insert_of_mem (b := s) ht
    obtain ⟨f,L,hL,hLU,hf,hpl⟩ := ih (fun t ht => hC t (into ht))
      (fun t ht r hr => hsep t (into ht) r (into hr))
    let S := G ∪ ⋃ t ∈ I, faceHull t
    have hcl : IsClosed S := hc.union (I.finite_toSet.isClosed_biUnion fun t _ => (faceHull_compact t).isClosed)
    have hmov : faceHull s \ faceRim s ⊆ U \ S := by
      intro x hx
      obtain ⟨hU,hG⟩ := (hC s hii).2.2.2 hx
      refine ⟨hU,fun hS => ?_⟩
      rcases hS with hg | ht
      · exact hG hg
      obtain ⟨t,htI,hxt⟩ := mem_iUnion₂.mp ht
      exact hx.2 (hsep s hii t (into htI) (fun he => hs (he ▸ htI)) ⟨hx.1,hxt⟩)
    obtain ⟨g,K,hK,hKU,hg,hnew⟩ := crit s f (U \ S) (hC s hii).1 (hC s hii).2.1
      (ho.sdiff hcl) hmov (fun x hx => hpl x (Or.inl ((hC s hii).2.2.1 hx)))
    refine ⟨g,L ∪ K,hL.union hK,union_subset hLU (fun x hx => ⟨(hKU hx).1,fun hm => (hKU hx).2 (Or.inl hm)⟩),
      fun x hx => (hg (fun hm => hx (Or.inr hm))).trans (hf (fun hm => hx (Or.inl hm))),?_⟩
    have retain (x : R3) (hx : x ∈ S) : HasAffineFormulasAt g x := by
      have hout : x ∉ K := fun hKx => (hKU hKx).2 hx
      exact (hpl x hx).congr (Filter.mem_of_superset (hK.isClosed.isOpen_compl.mem_nhds hout)
        fun _ hy => (hg hy).symm)
    rintro x (hg | ht)
    · exact retain _ (Or.inl hg)
    obtain ⟨t,htI,hxt⟩ := mem_iUnion₂.mp ht
    rcases Finset.mem_insert.mp htI with rfl | htI
    · exact hnew _ hxt
    · exact retain _ (Or.inr (mem_iUnion₂.mpr ⟨t,htI,hxt⟩))

/-- A local full-boundary result raises the dimension of the straightened skeleton
by one while keeping the exterior map and all lower-dimensional germs. -/
theorem straighten_next_skeleton {n : ℕ} (hn : 1 ≤ n) (crit : FullBoundaryStraightening (n+1))
    {M B : SimplicialComplex ℝ R3} (hM : M.faces.Finite) (hBM : B ≤ M)
    (hB : B.space = frontier M.space) (h : R3 ≃ₜ R3)
    (hOld : ∀ x ∈ frontier M.space ∪ meshSkeleton M n, HasAffineFormulasAt h x) :
    ∃ (g : R3 ≃ₜ R3) (K : Set R3), IsCompact K ∧ K ⊆ interior M.space ∧ EqOn g h Kᶜ ∧
      ∀ x ∈ frontier M.space ∪ meshSkeleton M (n+1), HasAffineFormulasAt g x := by
  classical
  let I := hM.toFinset.filter fun s => s.card = n+1 ∧ s ∉ B.faces
  have inI {s} : s ∈ I ↔ s ∈ M.faces ∧ s.card = n+1 ∧ s ∉ B.faces := by simp [I]
  let G := frontier M.space ∪ meshSkeleton M n
  have hG : IsClosed G := isClosed_frontier.union (meshSkeleton_closed hM n)
  have hC (s) (hs : s ∈ I) : s.card = n+1 ∧ AffineIndependent ℝ ((↑) : s → R3) ∧
      faceRim s ⊆ G ∧ faceHull s \ faceRim s ⊆ interior M.space \ G := by
    obtain ⟨hsM,hsc,hsB⟩ := inI.mp hs
    refine ⟨hsc,M.indep hsM,?_,?_⟩
    · rintro x hx
      obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp hx
      have hcard : (s.erase i).card = n := by rw [Finset.card_erase_of_mem hi,hsc]; omega
      exact Or.inr ⟨s.erase i,M.down_closed hsM (Finset.erase_subset ..)
        (Finset.card_pos.mp (by omega)),hcard.le,hx⟩
    · rintro x ⟨hx,hr⟩
      have out {t} (ht : t ∈ M.faces) (hns : ¬s ⊆ t) : x ∉ faceHull t :=
        fun hm => hr (inter_faceHull_subset_rim hsM ht hns ⟨hx,hm⟩)
      have hfr : x ∉ frontier M.space := by
        rw [← hB]
        intro hmem
        obtain ⟨t,ht,hxt⟩ := SimplicialComplex.mem_space_iff.mp hmem
        exact out (hBM ht) (fun hst => hsB (B.down_closed ht hst (M.nonempty_of_mem_faces hsM))) hxt
      refine ⟨by_contra fun hi => hfr ⟨subset_closure (M.convexHull_subset_space hsM hx),hi⟩,?_⟩
      rintro (hf | ⟨t,ht,htc,hxt⟩)
      · exact hfr hf
      · exact out ht (fun hst => by have := Finset.card_le_card hst; omega) hxt
  obtain ⟨g,K,hK,hKU,hfix,hPL⟩ := straighten_layer crit I isOpen_interior hG h hOld hC (by
    intro s hs t ht hne
    exact inter_faceHull_subset_rim (inI.mp hs).1 (inI.mp ht).1 (fun he => hne
      (Finset.eq_of_subset_of_card_le he ((inI.mp ht).2.1.trans (inI.mp hs).2.1.symm).le)))
  refine ⟨g,K,hK,hKU.trans sdiff_subset,hfix,?_⟩
  rintro x (hx | ⟨s,hs,hsc,hx⟩)
  · exact hPL _ (Or.inl (Or.inl hx))
  by_cases hle : s.card ≤ n
  · exact hPL _ (Or.inl (Or.inr ⟨s,hs,hle,hx⟩))
  by_cases hbd : s ∈ B.faces
  · exact hPL _ (Or.inl (Or.inl (hB ▸ B.convexHull_subset_space hbd hx)))
  exact hPL _ (Or.inr (mem_iUnion₂.mpr ⟨s,inI.mpr ⟨hs,by omega,hbd⟩,hx⟩))

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Cells
