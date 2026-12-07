import Submission.Obl.Piccirillo__cutRibbonImmersionIntoDisksAndBands.Pieces

namespace Submission.Obl.Piccirillo__cutRibbonImmersionIntoDisksAndBands

open Function Filter Set Topology Metric
open Submission.Lib.RibbonSurface
open scoped ContDiff

noncomputable section

def ThickAt (S : Set ℝ) (y : ℝ) : Prop :=
  ∃ l u : ℝ, l < u ∧ y ∈ Icc l u ∧ Icc l u ⊆ S

theorem thickAt_of_nhds {S : Set ℝ} {y : ℝ} (h : S ∈ 𝓝 y) : ThickAt S y := by
  obtain ⟨a,ha,sub⟩ := nhds_basis_closedBall.mem_iff.mp h
  refine ⟨y-a,y+a,by linarith,⟨by linarith,by linarith⟩,?_⟩
  rwa [Real.closedBall_eq_Icc] at sub

structure Intervals (S : Set ℝ) where
  count : ℕ
  lo : Fin count → ℝ
  hi : Fin count → ℝ
  lt : ∀ i, lo i < hi i
  disj : Pairwise (fun i j => Disjoint (Icc (lo i) (hi i)) (Icc (lo j) (hi j)))
  cover : (⋃ i, Icc (lo i) (hi i)) = S
  ends : ∀ i y, y ∈ Icc (lo i) (hi i) → (y ∈ frontier S ↔ y = lo i ∨ y = hi i)

theorem intervals_of_compact {S : Set ℝ} (cs : IsCompact S) (fs : (frontier S).Finite)
    (thick : ∀ x ∈ S, ThickAt S x) : Nonempty (Intervals S) := by
  classical
  let C := (connectedComponentIn S) '' S
  have cc {J : Set ℝ} (hJ : J ∈ C) : IsCompact J ∧ IsConnected J := by
    obtain ⟨x,hx,rfl⟩ := hJ
    refine ⟨?_,isConnected_connectedComponentIn_iff.mpr hx⟩
    rw [connectedComponentIn_eq_image hx]
    let : CompactSpace S := isCompact_iff_compactSpace.mp cs
    exact (isClosed_connectedComponent.isCompact).image continuous_subtype_val
  have jc {J} (h : J ∈ C) := eq_Icc_of_connected_compact (cc h).2 (cc h).1
  have sub {J} (h : J ∈ C) : J ⊆ S := by
    obtain ⟨x,hx,rfl⟩ := h
    exact connectedComponentIn_subset _ _
  have point {J} (h : J ∈ C) {y : ℝ} (hy : y ∈ J) : J = connectedComponentIn S y := by
    obtain ⟨x,hx,rfl⟩ := h
    exact connectedComponentIn_eq hy
  have dis {J K : Set ℝ} (h : J ∈ C) (k : K ∈ C) {y : ℝ} (hy : y ∈ J) (ky : y ∈ K) :
      J = K := (point h hy).trans (point k ky).symm
  have ends {J} (h : J ∈ C) {y : ℝ} (hy : y ∈ J) :
      y ∈ frontier S ↔ y = sInf J ∨ y = sSup J := by
    rw [cs.isClosed.frontier_eq,Set.mem_sdiff, and_iff_right (sub h hy)]
    have hiff : y ∈ interior S ↔ y ∈ interior J := by
      refine ⟨fun hi => ?_,fun hi => interior_mono (sub h) hi⟩
      rw [point h hy,mem_interior_iff_mem_nhds]
      exact connectedComponentIn_mem_nhds (mem_interior_iff_mem_nhds.mp hi)
    rw [hiff,show interior J = Ioo (sInf J) (sSup J) from
      (congrArg interior (jc h)).trans interior_Icc]
    have b := (jc h).subst (motive := fun T => y ∈ T) hy
    change sInf J ≤ y ∧ y ≤ sSup J at b
    simp only [mem_Ioo,not_and_or,not_lt]
    constructor
    · rintro (a | a)
      · exact Or.inl (le_antisymm a b.1)
      · exact Or.inr (le_antisymm b.2 a)
    · rintro (rfl | rfl)
      · exact Or.inl le_rfl
      · exact Or.inr le_rfl
  have low {J} (h : J ∈ C) := (cc h).1.sInf_mem (cc h).2.nonempty
  have finite : C.Finite := by
    apply fs.of_injOn (f := sInf)
    · intro J h
      exact (ends h (low h)).mpr (Or.inl rfl)
    · intro J h K k eq
      exact dis h k (low h) (eq ▸ low k)
  let inst : Fintype C := finite.fintype
  let E := (Fintype.equivFin C).symm
  let J (i : Fin (Fintype.card C)) := (E i).val
  have hJ (i) : J i ∈ C := (E i).property
  refine ⟨⟨_,fun i => sInf (J i),fun i => sSup (J i),?_,?_,?_,?_⟩⟩
  · intro i
    have h := low (hJ i)
    obtain ⟨l,u,lu,hl,hs⟩ := thick _ (sub (hJ i) h)
    have inc := isPreconnected_Icc.subset_connectedComponentIn hl hs
    rw [← point (hJ i) h] at inc
    exact lt_of_le_of_lt (csInf_le (cc (hJ i)).1.bddBelow (inc (left_mem_Icc.mpr lu.le)))
      (lu.trans_le (le_csSup (cc (hJ i)).1.bddAbove (inc (right_mem_Icc.mpr lu.le))))
  · intro i j ne
    rw [← jc (hJ i),← jc (hJ j)]
    exact disjoint_left.mpr fun _ hi hj => ne (E.injective (Subtype.ext (dis (hJ i) (hJ j) hi hj)))
  · ext y
    simp only [mem_iUnion,← jc (hJ _)]
    refine ⟨fun ⟨i,h⟩ => sub (hJ i) h,fun hy => ?_⟩
    let A : C := ⟨connectedComponentIn S y,mem_image_of_mem _ hy⟩
    exact ⟨E.symm A,by simpa [J,A] using (mem_connectedComponentIn hy)⟩
  · intro i y hy
    exact ends (hJ i) (jc (hJ i) ▸ hy)

theorem Intervals.diskProduct {S : Set ℝ} (J : Intervals S) {a b : ℝ} (ab : a < b) :
    DiskFamily (Icc a b ×ˢ S) := by
  rw [← J.cover,prod_iUnion]
  apply DiskFamily.of_union
  · intro i
    apply diskFamily_convex (isCompact_Icc.prod isCompact_Icc) (convex_Icc _ _ |>.prod (convex_Icc _ _))
    rw [interior_prod_eq,interior_Icc,interior_Icc]
    exact (nonempty_Ioo.mpr ab).prod (nonempty_Ioo.mpr (J.lt i))
  · intro i j ne
    exact disjoint_left.mpr fun _ hi hj => disjoint_left.mp (J.disj ne) hi.2 hj.2

end
end Submission.Obl.Piccirillo__cutRibbonImmersionIntoDisksAndBands
