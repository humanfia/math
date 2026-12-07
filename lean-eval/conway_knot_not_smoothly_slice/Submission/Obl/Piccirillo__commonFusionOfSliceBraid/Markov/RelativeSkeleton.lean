-- The finite face induction is adapted from this LOT tree, o088/x0191 at 4e3db73,
-- Piccirillo__plApproximationOnOpenSet/{FiniteSkeleton,CriticalAttachments}.lean.
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.VertexGerms
import Submission.Lib.CubicalNeighborhood.Tetrahedra

namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks

open Set Filter Topology Geometry LeanEval.KnotTheory

noncomputable def faceHull (s : Finset R3) : Set R3 := convexHull ℝ (s : Set R3)

/-- The boundary in the affine hull, including when the simplex is not full dimensional. -/
noncomputable def faceRim (s : Finset R3) : Set R3 := ⋃ i ∈ s, faceHull (s.erase i)

theorem faceHull_compact (s : Finset R3) : IsCompact (faceHull s) :=
  s.finite_toSet.isCompact_convexHull ℝ

theorem faceHull_subset_rim {s t : Finset R3} (hst : s ⊆ t) {i : R3}
    (hi : i ∈ t) (hmiss : i ∉ s) : faceHull s ⊆ faceRim t := by
  apply (convexHull_mono (Finset.coe_subset.mpr (Finset.subset_erase.mpr ⟨hst,hmiss⟩))).trans
  exact subset_iUnion₂_of_subset i hi Subset.rfl

theorem inter_faceHull_subset_rim {M : SimplicialComplex ℝ R3} {s t : Finset R3}
    (hs : s ∈ M.faces) (ht : t ∈ M.faces) (hnot : ¬s ⊆ t) :
    faceHull s ∩ faceHull t ⊆ faceRim s := by
  obtain ⟨i,his,hit⟩ := Finset.not_subset.mp hnot
  have hsub : faceHull s ∩ faceHull t ⊆ faceHull (s ∩ t) := by
    simpa only [faceHull,Finset.coe_inter] using M.inter_subset_convexHull hs ht
  exact hsub.trans (faceHull_subset_rim Finset.inter_subset_left his
    (fun hm => hit (Finset.mem_inter.mp hm).2))

/-- Local relative straightening of one simplex with its entire boundary prescribed.
The cases n=2 and n=3 concern one segment and one triangle, respectively. -/
def FullBoundaryStraightening (n : ℕ) : Prop :=
  ∀ (s : Finset R3) (h : R3 ≃ₜ R3) (U : Set R3), CompactAmbient h → s.card = n →
    AffineIndependent ℝ ((↑) : s → R3) → IsOpen U → faceHull s \ faceRim s ⊆ U →
    (∀ x ∈ faceRim s, AffineGerm h x) →
    ∃ (g : R3 ≃ₜ R3) (K : Set R3), IsCompact K ∧ K ⊆ U ∧ EqOn g h Kᶜ ∧
      ∀ x ∈ faceHull s, AffineGerm g x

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
    (h : R3 ≃ₜ R3) (supported : CompactAmbient h) (hOld : ∀ x ∈ G, AffineGerm h x)
    (hC : ∀ s ∈ I, s.card = n ∧ AffineIndependent ℝ ((↑) : s → R3) ∧
      faceRim s ⊆ G ∧ faceHull s \ faceRim s ⊆ U \ G)
    (hsep : ∀ s ∈ I, ∀ t ∈ I, s ≠ t → faceHull s ∩ faceHull t ⊆ faceRim s) :
    ∃ (g : R3 ≃ₜ R3) (K : Set R3), IsCompact K ∧ K ⊆ U \ G ∧ EqOn g h Kᶜ ∧
      ∀ x ∈ G ∪ ⋃ s ∈ I, faceHull s, AffineGerm g x := by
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
    obtain ⟨g,K,hK,hKU,hg,hnew⟩ := crit s f (U \ S) (supported.of_change hL hf) (hC s hii).1 (hC s hii).2.1
      (ho.sdiff hcl) hmov (fun x hx => hpl x (Or.inl ((hC s hii).2.2.1 hx)))
    refine ⟨g,L ∪ K,hL.union hK,union_subset hLU (fun x hx => ⟨(hKU hx).1,fun hm => (hKU hx).2 (Or.inl hm)⟩),
      fun x hx => (hg (fun hm => hx (Or.inr hm))).trans (hf (fun hm => hx (Or.inl hm))),?_⟩
    have retain (x : R3) (hx : x ∈ S) : AffineGerm g x := by
      have hout : x ∉ K := fun hKx => (hKU hKx).2 hx
      exact (hpl x hx).congr (Filter.mem_of_superset (hK.isClosed.isOpen_compl.mem_nhds hout)
        fun _ hy => (hg hy).symm)
    rintro x (hg | ht)
    · exact retain _ (Or.inl hg)
    obtain ⟨t,htI,hxt⟩ := mem_iUnion₂.mp ht
    rcases Finset.mem_insert.mp htI with rfl | htI
    · exact hnew _ hxt
    · exact retain _ (Or.inr (mem_iUnion₂.mpr ⟨t,htI,hxt⟩))

/-- The next dimension of a finite complex can be straightened relative to an
arbitrary marked subcomplex and all germs obtained in earlier dimensions. -/
theorem advance_relative_skeleton {n : ℕ} (crit : FullBoundaryStraightening (n+1))
    {M B : SimplicialComplex ℝ R3} (hM : M.faces.Finite) (hBM : B ≤ M)
    (h : R3 ≃ₜ R3) (supported : CompactAmbient h)
    (old : ∀ x ∈ B.space ∪ meshSkeleton M n, AffineGerm h x) :
    ∃ (g : R3 ≃ₜ R3) (K : Set R3), IsCompact K ∧ Disjoint K B.space ∧ EqOn g h Kᶜ ∧
      ∀ x ∈ B.space ∪ meshSkeleton M (n+1), AffineGerm g x := by
  classical
  let I := hM.toFinset.filter fun s => s.card = n+1 ∧ s ∉ B.faces
  have inI {s} : s ∈ I ↔ s ∈ M.faces ∧ s.card = n+1 ∧ s ∉ B.faces := by simp [I]
  let G := B.space ∪ meshSkeleton M n
  have closedB : IsClosed B.space := by
    unfold SimplicialComplex.space
    exact (hM.subset (fun s hs => hBM hs)).isClosed_biUnion (fun s _ => (faceHull_compact s).isClosed)
  have closedG : IsClosed G := closedB.union (meshSkeleton_closed hM n)
  have cond (s) (hs : s ∈ I) : s.card = n+1 ∧ AffineIndependent ℝ ((↑) : s → R3) ∧
      faceRim s ⊆ G ∧ faceHull s \ faceRim s ⊆ univ \ G := by
    obtain ⟨hsM,hsc,hsB⟩ := inI.mp hs
    refine ⟨hsc,M.indep hsM,?_,?_⟩
    · intro x hx
      obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp hx
      have ne : (s.erase i).Nonempty := by
        by_contra! empty
        rw [empty] at hx
        simp [faceHull] at hx
      exact Or.inr ⟨s.erase i,M.down_closed hsM (Finset.erase_subset ..) ne,
        by rw [Finset.card_erase_of_mem hi,hsc]; omega,hx⟩
    · rintro x ⟨hx,hr⟩
      have out {t} (ht : t ∈ M.faces) (hns : ¬s ⊆ t) : x ∉ faceHull t :=
        fun hm => hr (inter_faceHull_subset_rim hsM ht hns ⟨hx,hm⟩)
      refine ⟨mem_univ _,?_⟩
      rintro (hb | ⟨t,ht,htc,hxt⟩)
      · obtain ⟨t,ht,hxt⟩ := SimplicialComplex.mem_space_iff.mp hb
        exact out (hBM ht) (fun sub => hsB (B.down_closed ht sub (M.nonempty_of_mem_faces hsM))) hxt
      · exact out ht (fun sub => by have := Finset.card_le_card sub; omega) hxt
  obtain ⟨g,K,hK,away,eq,reg⟩ := straighten_layer crit I isOpen_univ closedG h supported old cond (by
    intro s hs t ht ne
    exact inter_faceHull_subset_rim (inI.mp hs).1 (inI.mp ht).1 (fun sub => ne
      (Finset.eq_of_subset_of_card_le sub ((inI.mp ht).2.1.trans (inI.mp hs).2.1.symm).le)))
  refine ⟨g,K,hK,disjoint_left.mpr (fun _ hx h => (away hx).2 (Or.inl h)),eq,?_⟩
  rintro x (hx | ⟨s,hs,hsc,hx⟩)
  · exact reg _ (Or.inl (Or.inl hx))
  by_cases lower : s.card ≤ n
  · exact reg _ (Or.inl (Or.inr ⟨s,hs,lower,hx⟩))
  by_cases marked : s ∈ B.faces
  · exact reg _ (Or.inl (Or.inl (B.convexHull_subset_space marked hx)))
  exact reg _ (Or.inr (mem_iUnion₂.mpr ⟨s,inI.mpr ⟨hs,by omega,marked⟩,hx⟩))

private theorem straighten_vertices : FullBoundaryStraightening 1 := by
  classical
  intro s h U compact card _ op inside _
  obtain ⟨x,rfl⟩ := Finset.card_eq_one.mp card
  have info : x ∈ U := inside (by simp [faceHull,faceRim])
  obtain ⟨g,K,cK,sub,fix,_,pl⟩ := smooth_vertex_germ h compact op info
  exact ⟨g,K,cK,sub,fix,by simpa [faceHull] using pl⟩

/-- Straighten the complete edge skeleton while preserving all marked points.
The resulting map retains compact support for further local operations. -/
theorem straighten_marked_skeleton_one (edges : FullBoundaryStraightening 2)
    {M B : SimplicialComplex ℝ R3} (finite : M.faces.Finite) (sub : B ≤ M)
    (h : R3 ≃ₜ R3) (supported : CompactAmbient h) (marked : ∀ x ∈ B.space, AffineGerm h x) :
    ∃ q : R3 ≃ₜ R3, CompactAmbient q ∧ EqOn q h B.space ∧ ∀ x ∈ B.space ∪ meshSkeleton M 2, AffineGerm q x := by
  have zero : ∀ x ∈ B.space ∪ meshSkeleton M 0, AffineGerm h x := by
    rintro x (hx | ⟨s,hs,card,_⟩)
    · exact marked x hx
    · have := Finset.card_pos.mpr (M.nonempty_of_mem_faces hs)
      omega
  obtain ⟨p,P,cP,dP,eP,atP⟩ := advance_relative_skeleton (n := 0) straighten_vertices finite sub h supported zero
  obtain ⟨q,Q,cQ,dQ,eQ,atQ⟩ := advance_relative_skeleton (n := 1) edges finite sub p (supported.of_change cP eP) atP
  exact ⟨q,(supported.of_change cP eP).of_change cQ eQ,fun x hx =>
    (eQ (disjoint_right.mp dQ hx)).trans (eP (disjoint_right.mp dP hx)),atQ⟩

/-- Relative straightening up through all two-dimensional faces. Its only
geometric inputs are a segment relative to its ends and a triangle relative
to its boundary. -/
theorem straighten_marked_surface (edges : FullBoundaryStraightening 2) (faces : FullBoundaryStraightening 3)
    {M B : SimplicialComplex ℝ R3} (finite : M.faces.Finite) (sub : B ≤ M)
    (dim : ∀ s ∈ M.faces, s.card ≤ 3) (h : R3 ≃ₜ R3) (supported : CompactAmbient h)
    (marked : ∀ x ∈ B.space, AffineGerm h x) :
    ∃ g : R3 ≃ₜ R3, EqOn g h B.space ∧ ∀ x ∈ M.space, AffineGerm g x := by
  obtain ⟨q,cq,eq,atQ⟩ := straighten_marked_skeleton_one edges finite sub h supported marked
  obtain ⟨g,G,_,dG,eG,atG⟩ := advance_relative_skeleton (n := 2) faces finite sub q cq atQ
  refine ⟨g,fun x hx => (eG (disjoint_right.mp dG hx)).trans (eq hx),fun x hx => ?_⟩
  · obtain ⟨s,hs,hx⟩ := SimplicialComplex.mem_space_iff.mp hx
    exact atG _ (Or.inr ⟨s,hs,dim s hs,hx⟩)

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks
