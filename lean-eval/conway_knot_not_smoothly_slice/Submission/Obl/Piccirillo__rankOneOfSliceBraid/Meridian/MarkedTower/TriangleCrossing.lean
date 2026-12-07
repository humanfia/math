-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/TriangleCrossing.lean.
-- Adapted from o150/x0392 at 715ed45, TriangleCrossing.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.FaceWeights
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.FacePlanes
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.ClippedLine
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PhysicalFaces

open Set Function Topology LeanEval.KnotTheory

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.DoublePoints

/-- Physical convex hull of a set of vertex labels. -/
abbrev vertexHull (p : R3 → R3) (s : Finset R3) := convexHull ℝ (p '' (s : Set R3))

/-- At a point on the two faces, omitting this vertex leaves a face still containing
the point. -/
def onErasedFace (p : R3 → R3) (s t : Finset R3) (z i : R3) : Prop :=
  (i ∈ s ∧ z ∈ vertexHull p (s.erase i)) ∨ (i ∈ t ∧ z ∈ vertexHull p (t.erase i))

private theorem shared_weights (p : R3 → R3) {s t : Finset R3} (dis : Disjoint s t)
    (is : AffineIndependent ℝ (fun i : s => p i)) (it : AffineIndependent ℝ (fun i : t => p i)) :
    ∃ A : R3 → R3 →ᵃ[ℝ] ℝ, ∀ v : Finset R3, v = s ∨ v = t →
      ∀ z ∈ affineSpan ℝ (p '' (v : Set R3)), ∀ u : Finset R3, u ⊆ v →
        (z ∈ vertexHull p u ↔ (∀ i ∈ v, 0 ≤ A i z) ∧ v.filter (fun i => A i z ≠ 0) ⊆ u) := by
  classical
  obtain ⟨B,hB⟩ := simplex_face_weights p s is
  obtain ⟨C,hC⟩ := simplex_face_weights p t it
  let A (i : R3) : R3 →ᵃ[ℝ] ℝ := if h : i ∈ s then B ⟨i,h⟩ else if k : i ∈ t then C ⟨i,k⟩ else 0
  have step (v : Finset R3) (D : v → R3 →ᵃ[ℝ] ℝ) (agree : ∀ i : v, A i = D i)
      {z : R3} {u : Finset R3} (H : z ∈ vertexHull p u ↔
        (∀ i : v, 0 ≤ D i z) ∧ ∀ i : v, i.val ∉ u → D i z = 0) :
      z ∈ vertexHull p u ↔ (∀ i ∈ v, 0 ≤ A i z) ∧ v.filter (fun i => A i z ≠ 0) ⊆ u := by
    rw [H]
    simp only [← agree]
    constructor
    · rintro ⟨nn,zeros⟩
      refine ⟨fun i hi => nn ⟨i,hi⟩,?_⟩
      intro i hi
      obtain ⟨iv,alive⟩ := Finset.mem_filter.mp hi
      exact not_not.mp (fun iu => alive (zeros ⟨i,iv⟩ iu))
    · rintro ⟨nn,sub⟩
      exact ⟨fun i => nn i i.2,fun i iu => not_not.mp (fun alive => iu (sub (Finset.mem_filter.mpr ⟨i.2,alive⟩)))⟩
  refine ⟨A,fun v hv z hz u hu => ?_⟩
  rcases hv with rfl | rfl
  · exact step v B (fun i => dite_eq_left i.2) (hB z hz u hu)
  · exact step v C (fun i => by simp only [A,dite_eq_right (Finset.disjoint_right.mp dis i.2),dite_eq_left i.2]) (hC z hz u hu)

/-- Two crossing triangles in relative general position meet along one nondegenerate
segment. Each end lies on exactly one edge of the two triangles together, and every
interior point belongs to the relative interior of both triangles. -/
theorem triangle_crossing (p : R3 → R3) {s t : Finset R3} (st : Disjoint s t)
    (sc : s.card = 3) (tc : t.card = 3)
    (gen : ∀ u : Finset R3, u ⊆ s ∪ t → u.card ≤ 4 → AffineIndependent ℝ (fun i : u => p i))
    (hit : (vertexHull p s ∩ vertexHull p t).Nonempty) :
    ∃ a b : R3, a ≠ b ∧ vertexHull p s ∩ vertexHull p t = segment ℝ a b ∧
      (∃! i, onErasedFace p s t a i) ∧ (∃! i, onErasedFace p s t b i) ∧
      ∀ z ∈ openSegment ℝ a b, ∀ i, ¬onErasedFace p s t z i := by
  classical
  obtain ⟨w,hw⟩ := hit
  obtain ⟨L,emb,ran⟩ := line_of_crossing_triangles p st sc tc gen hw.1 hw.2
  obtain ⟨A,char⟩ := shared_weights p st (gen s Finset.subset_union_left (by omega))
    (gen t Finset.subset_union_right (by omega))
  let V := s ∪ t
  let H := vertexHull p s ∩ vertexHull p t
  let T := L ⁻¹' H
  let S (v : Finset R3) (z : R3) := v.filter (fun i => A i z ≠ 0)
  have sub (v : Finset R3) (z : R3) : S v z ⊆ v := Finset.filter_subset _ _
  have inran : H ⊆ range L := by
    intro z hz
    rw [ran]
    exact ⟨convexHull_subset_affineSpan _ hz.1,convexHull_subset_affineSpan _ hz.2⟩
  have plane (x : ℝ) := (ran ▸ mem_range_self (f := L) x :
    L x ∈ (affineSpan ℝ (p '' (s : Set R3)) : Set R3) ∩ affineSpan ℝ (p '' (t : Set R3)))
  have mem (x : ℝ) : x ∈ T ↔ ∀ i : V, 0 ≤ A i (L x) := by
    have cs := char s (Or.inl rfl) (L x) (plane x).1 s (Finset.Subset.refl _)
    have ct := char t (Or.inr rfl) (L x) (plane x).2 t (Finset.Subset.refl _)
    constructor
    · intro h i
      rcases Finset.mem_union.mp i.2 with hs | ht
      · exact (cs.mp h.1).1 _ hs
      · exact (ct.mp h.2).1 _ ht
    · intro h
      exact ⟨cs.mpr ⟨fun i hi => h ⟨i,Finset.mem_union_left _ hi⟩,sub ..⟩,
        ct.mpr ⟨fun i hi => h ⟨i,Finset.mem_union_right _ hi⟩,sub ..⟩⟩
  have simple (x : ℝ) (hx : x ∈ T) : ((V.filter (fun i => A i (L x) = 0))).card ≤ 1 := by
    let z := L x
    have live (v : Finset R3) (hv : v = s ∨ v = t) (hz : z ∈ vertexHull p v) :
        z ∈ vertexHull p (S v z) := by
      have d := char v hv z (convexHull_subset_affineSpan _ hz)
      exact (d _ (sub v z)).mpr ⟨((d v (Finset.Subset.refl _)).mp hz).1,Finset.Subset.refl _⟩
    have separate := st.mono (sub s z) (sub t z)
    have many : 5 ≤ (S s z).card + (S t z).card := by
      by_contra! few
      have le : (S s z ∪ S t z).card ≤ 4 := by rw [Finset.card_union_of_disjoint separate]; omega
      have dis := disjoint_small_images (s := S s z) (t := S t z) p
        (gen _ (Finset.union_subset_union (sub ..) (sub ..)) le) separate
      exact Set.disjoint_left.mp dis (live s (Or.inl rfl) hx.1) (live t (Or.inr rfl) hx.2)
    have n := Finset.card_filter_add_card_filter_not (s := V) (fun i => A i z = 0)
    have uf : V.filter (fun i => ¬ A i z = 0) = S s z ∪ S t z := Finset.filter_union ..
    rw [uf,Finset.card_union_of_disjoint separate,Finset.card_union_of_disjoint st,sc,tc] at n
    change (V.filter (fun i => A i z = 0)).card ≤ 1
    omega
  have cc (v : Finset R3) : IsCompact (vertexHull p v) := (v.finite_toSet.image p).isCompact_convexHull ℝ
  obtain ⟨u,hu⟩ := inran hw
  obtain ⟨a,b,ab,interval,left,right,mid⟩ := regular_clip (fun i : V => (A i).comp L) T mem
    (emb.isCompact_preimage ((cc s).inter_right (cc t).isClosed)) ⟨u,show L u ∈ H from hu ▸ hw⟩
    (fun x hx i j hi hj => Subtype.ext (Finset.card_le_one.mp (simple x hx) _ (Finset.mem_filter.mpr ⟨i.2,hi⟩)
      _ (Finset.mem_filter.mpr ⟨j.2,hj⟩)))
  have touch {x : ℝ} (hx : x ∈ T) (i : R3) :
      onErasedFace p s t (L x) i ↔ i ∈ V ∧ A i (L x) = 0 := by
    have iff (v : Finset R3) (hv : v = s ∨ v = t) (hz : L x ∈ vertexHull p v) (hi : i ∈ v) :
        L x ∈ vertexHull p (v.erase i) ↔ A i (L x) = 0 := by
      have d := char v hv (L x) (convexHull_subset_affineSpan _ hz)
      rw [d _ (Finset.erase_subset ..)]
      constructor
      · intro h
        by_contra ne
        exact (Finset.mem_erase.mp (h.2 (Finset.mem_filter.mpr ⟨hi,ne⟩))).1 rfl
      · intro zero
        refine ⟨((d v (Finset.Subset.refl _)).mp hz).1,?_⟩
        intro j hj
        obtain ⟨hv,ne⟩ := Finset.mem_filter.mp hj
        exact Finset.mem_erase.mpr ⟨fun eq => ne (eq ▸ zero),hv⟩
    constructor
    · rintro (⟨hi,h⟩ | ⟨hi,h⟩)
      · exact ⟨Finset.mem_union_left _ hi,(iff s (Or.inl rfl) hx.1 hi).mp h⟩
      · exact ⟨Finset.mem_union_right _ hi,(iff t (Or.inr rfl) hx.2 hi).mp h⟩
    · rintro ⟨hi,zero⟩
      rcases Finset.mem_union.mp hi with h | h
      · exact Or.inl ⟨h,(iff s (Or.inl rfl) hx.1 h).mpr zero⟩
      · exact Or.inr ⟨h,(iff t (Or.inr rfl) hx.2 h).mpr zero⟩
  have ends (x : ℝ) (hx : x ∈ T) (h : ∃! i : V, A i (L x) = 0) : ∃! i, onErasedFace p s t (L x) i := by
    obtain ⟨i,hi,unique⟩ := h
    refine ⟨i,(touch hx i).mpr ⟨i.2,hi⟩,fun j hj => ?_⟩
    obtain ⟨jv,zero⟩ := (touch hx j).mp hj
    exact congrArg Subtype.val (unique ⟨j,jv⟩ zero)
  refine ⟨L a,L b,emb.injective.ne ab.ne,?_,ends a (interval ▸ left_mem_Icc.mpr ab.le) left,
    ends b (interval ▸ right_mem_Icc.mpr ab.le) right,?_⟩
  · change H = _
    rw [← image_segment,segment_eq_Icc ab.le,← interval]
    exact (image_preimage_eq_of_subset inran).symm
  · rw [← image_openSegment,openSegment_eq_Ioo ab]
    rintro _ ⟨x,hx,rfl⟩ i h
    obtain ⟨hi,zero⟩ := (touch (interval ▸ Ioo_subset_Icc_self hx) i).mp h
    exact (mid x hx ⟨i,hi⟩).ne' zero

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.DoublePoints
