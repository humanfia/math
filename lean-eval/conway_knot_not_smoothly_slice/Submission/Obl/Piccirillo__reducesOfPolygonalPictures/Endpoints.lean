import Submission.Obl.Piccirillo__reducesOfPolygonalPictures.RealFrames
import Submission.Lib.KirbyIsotopy.RationalTriangle
import Submission.Lib.KirbyIsotopy.RealEdges

namespace Submission.Obl.Piccirillo__reducesOfPolygonalPictures

open Set Function Filter AffineMap LeanEval.KnotTheory
open Submission.Lib.KirbyBands Submission.Lib.MarkedHandles
open Submission.Lib.KirbyIsotopy Submission.Lib.KirbyRealization
open scoped Topology

noncomputable section

/-- A point with an irrational coordinate on a simple rational polygon has a
neighborhood in which the polygon is contained in one rational edge. -/
private theorem rational_edge_germ {p : Loop} (hp : Simple p) {z : R3} (hz : z ∈ loopImage p)
    (hirr : z ∉ range realPoint) : ∃ a b : Point,
    z ∈ segment ℝ (realPoint a) (realPoint b) ∧
    ∀ᶠ y in 𝓝 z, y ∈ loopImage p → y ∈ segment ℝ (realPoint a) (realPoint b) := by
  have hlen := hp.1
  let : NeZero p.length := ⟨by omega⟩
  let P : PLKnot := ⟨p.map realPoint,by simpa using hlen⟩
  have hn : P.vertices.length = p.length := by simp [P]
  have hs : P.IsSimple := (simple_iff_rationalSimple (P := P) rfl).2 hp
  let v := coord P (n := p.length)
  have hv (i : Fin p.length) : v i = realPoint p[i] := by
    simp [v,coord,P,List.getD_eq_getElem?_getD,i.isLt]
  have eq : loopImage p = realLocus v := (loopImage_eq (P := P) rfl).trans (image_eq_realLocus hn)
  obtain ⟨j,hj⟩ := mem_iUnion.mp (eq ▸ hz)
  have inj (k l : Fin p.length) (hk : z ∈ realSeg v k) (hl : z ∈ realSeg v l) : k = l := by
    have par (i : Fin p.length) (hi : z ∈ realSeg v i) : ∃ u ∈ Ico (0:ℝ) 1,
        plCurve P.vertices (i.val+u) = z := by
      rw [realSeg, segment_eq_image_lineMap] at hi
      obtain ⟨u,hu,he⟩ := hi
      refine ⟨u,⟨hu.1,lt_of_le_of_ne hu.2 ?_⟩,(clock_edge hn i hu).trans he⟩
      rintro rfl
      apply hirr
      exact ⟨p[i+1],by simpa [hv] using he⟩
    obtain ⟨u,hu,he⟩ := par k hk
    obtain ⟨t,ht,ht'⟩ := par l hl
    exact same_half_edge hn hs hu ht (he.trans ht'.symm)
  have small : ∀ᶠ y in 𝓝 z, ∀ k, k ≠ j → y ∉ realSeg v k := by
    apply eventually_all.mpr
    intro k
    by_cases h : k = j
    · exact .of_forall (fun _ hk => (hk h).elim)
    have hc : IsClosed (realSeg v k) := by
      rw [realSeg,segment_eq_image_lineMap]
      exact (isCompact_Icc.image (lineMap (k := ℝ) _ _).continuous_of_finiteDimensional).isClosed
    filter_upwards [hc.isOpen_compl.mem_nhds (show z ∉ realSeg v k from fun hk => h (inj k j hk hj))] with y hy _
    exact hy
  refine ⟨p[j],p[j+1],by simpa only [realSeg,hv] using hj,?_⟩
  filter_upwards [small] with y hy hy'
  obtain ⟨k,hk⟩ := mem_iUnion.mp (eq ▸ hy')
  obtain rfl : k = j := by_contra fun h => hy k h hk
  simpa only [realSeg,hv] using hk

private theorem segment_in_line {a b : R3} : segment ℝ a b ⊆ (line[ℝ,a,b] : Set R3) := by
  rw [segment_eq_image_lineMap]
  rintro _ ⟨t,_,rfl⟩
  exact lineMap_mem_affineSpan_pair ..

private theorem other_endpoint_in_line {z a x y : R3} {S : Set R3}
    (hz : z ∈ line[ℝ,x,y]) (hS : segment ℝ z a ⊆ S)
    (hg : ∀ᶠ t in 𝓝 z, t ∈ S → t ∈ segment ℝ x y) : a ∈ line[ℝ,x,y] := by
  let f := lineMap (k := ℝ) z a
  have hf : Tendsto f (𝓝[>] (0:ℝ)) (𝓝 z) := by
    simpa [f] using (f.continuous_of_finiteDimensional.continuousAt (x := 0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  have h₁ : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioo 0 1 :=
    inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one))
  obtain ⟨t,ht,hg⟩ := (h₁.and (hf.eventually hg)).exists
  have hline : f t ∈ line[ℝ,x,y] := segment_in_line (hg (hS (lineMap_mem_segment ℝ _ _ ⟨ht.1.le,ht.2.le⟩)))
  have := lineMap_mem t⁻¹ hz hline
  simpa [f,ht.1.ne'] using this

private theorem join_segments {a b c x y : R3} (ha : a ∈ line[ℝ,x,y]) (hb : b ∈ line[ℝ,x,y])
    (hc : c ∈ line[ℝ,x,y]) (L : R3 →L[ℝ] ℝ) (h₁ : L a < L b) (h₂ : L b < L c) :
    segment ℝ a b ∪ segment ℝ b c = segment ℝ a c := by
  apply (split_collinear (a := a) (b := c) (w := b) h₁ h₂ ?_
    (collinear_triple_of_mem_affineSpan_pair ha hc hb)).symm
  intro s t hst
  simp only [lineMap_apply_module,map_add,map_smul,smul_eq_mul]
  nlinarith only [mul_pos (sub_pos.mpr hst) (sub_pos.mpr (h₁.trans h₂))]

private theorem realLocus_corner {n : ℕ} [NeZero n] {v v' : Fin n → R3} (k : Fin n)
    (fixed : ∀ j, j ≠ k → v j = v' j)
    (he : realSeg v (k-1) ∪ realSeg v k = realSeg v' (k-1) ∪ realSeg v' k) :
    realLocus v = realLocus v' := by
  have sub {a b : Fin n → R3} (h : ∀ j, j ≠ k → a j = b j)
      (H : realSeg a (k-1) ∪ realSeg a k ⊆ realSeg b (k-1) ∪ realSeg b k) :
      realLocus a ⊆ realLocus b := by
    intro z hz
    obtain ⟨j,hj⟩ := mem_iUnion.mp hz
    by_cases h' : j = k-1 ∨ j = k
    · have hmem : z ∈ realSeg a (k-1) ∪ realSeg a k := h'.elim (fun e => Or.inl (e ▸ hj)) (fun e => Or.inr (e ▸ hj))
      exact (H hmem).elim (fun ht => mem_iUnion.mpr ⟨_,ht⟩) (fun ht => mem_iUnion.mpr ⟨_,ht⟩)
    · have hne : j+1 ≠ k := fun e => h' (Or.inl (eq_sub_of_add_eq e))
      exact mem_iUnion.mpr ⟨j,by simpa only [realSeg,h j (fun e => h' (Or.inr e)),h _ hne] using hj⟩
  exact (sub fixed he.subset).antisymm (sub (fun j hj => (fixed j hj).symm) he.superset)

/-- Rationalize the vertices of a presentation of a rational polygon. An
irrational vertex lies on a straight run, where a rational subdivision point
can be substituted without changing the union of the two incident edges. -/
private theorem rational_presentation {n : ℕ} [NeZero n] (hn : 3 ≤ n) {p : Loop} (hp : Simple p)
    (U : Fin n → Set R3) (hU : ∀ j, IsOpen (U j)) (H : Fin n → R3 →L[ℝ] ℝ)
    (rise : ∀ e, ∀ a ∈ U e, ∀ b ∈ U (e+1), H e a < H e b ∧ H (e+1) a < H (e+1) b)
    (v : Fin n → R3) (hv : ∀ j, v j ∈ U j) (hi : realLocus v = loopImage p) :
    ∃ q : Fin n → Point, (∀ j, realPoint (q j) ∈ U j) ∧
      realLocus (realPoint ∘ q) = loopImage p := by
  classical
  have aux (S : Finset (Fin n)) : ∃ w : Fin n → R3, (∀ j, w j ∈ U j) ∧
      realLocus w = loopImage p ∧ ∀ j ∈ S, w j ∈ range realPoint := by
    induction S using Finset.induction with
    | empty => exact ⟨v,hv,hi,by simp⟩
    | insert k S hk ih =>
      obtain ⟨w,hw,him,rat⟩ := ih
      by_cases h : w k ∈ range realPoint
      · exact ⟨w,hw,him,fun j hj => (Finset.mem_insert.mp hj).elim (fun e => e ▸ h) (rat j)⟩
      have hedge (i : Fin n) : realSeg w i ⊆ loopImage p :=
        (subset_iUnion (fun j => realSeg w j) i).trans him.subset
      obtain ⟨a,b,hz,germ⟩ := rational_edge_germ hp (hedge k (left_mem_segment ..)) h
      let A := line[ℝ,realPoint a,realPoint b]
      have hline : w k ∈ A := segment_in_line hz
      have hl : w (k-1) ∈ A := other_endpoint_in_line hline (by
        rw [segment_symm]; simpa only [realSeg,sub_add_cancel] using hedge (k-1)) germ
      have hr : w (k+1) ∈ A := other_endpoint_in_line hline (hedge k) germ
      have hclos : w k ∈ closure (realPoint '' segment ℚ a b) := closure_cast_segment a b ▸ hz
      obtain ⟨z,hzU,q,hq,rfl⟩ := mem_closure_iff.mp hclos (U k) (hU k) (hw k)
      have hqline : realPoint q ∈ A := segment_in_line
        (closure_cast_segment a b ▸ subset_closure (mem_image_of_mem _ hq))
      let w' := update w k (realPoint q)
      have hfix {j} (hj : j ≠ k) : w' j = w j := update_of_ne hj ..
      have hne : (1:Fin n) ≠ 0 := by
        intro e
        have := congrArg Fin.val e
        simp [Nat.mod_eq_of_lt (show 1<n by omega)] at this
      have hnext : k+1 ≠ k := fun eq => hne (add_left_cancel (eq.trans (add_zero k).symm))
      have hprev : k-1 ≠ k := fun eq => hnext ((congrArg (· + 1) eq).symm.trans (sub_add_cancel k 1))
      have inc (x : R3) (hx : x ∈ U k) : H k (w (k-1)) < H k x ∧ H k x < H k (w (k+1)) := by
        have h' : x ∈ U (k-1+1) := by simpa using hx
        exact ⟨by simpa using (rise _ _ (hw (k-1)) _ h').2,(rise k _ hx _ (hw _)).1⟩
      have eq : realLocus w = realLocus w' := by
        apply realLocus_corner k (fun j hj => (hfix hj).symm)
        simp only [realSeg,sub_add_cancel,hfix hprev,hfix hnext,show w' k = realPoint q from update_self ..]
        exact (join_segments hl hline hr _ (inc _ (hw k)).1 (inc _ (hw k)).2).trans
          (join_segments hl hqline hr _ (inc _ hzU).1 (inc _ hzU).2).symm
      refine ⟨w',?_,eq.symm.trans him,?_⟩
      · intro j; by_cases he : j=k
        · simpa [w',he] using hzU
        · rw [hfix he]; exact hw j
      · intro j hj; by_cases he : j=k
        · exact ⟨q,by simp [w',he]⟩
        · rw [hfix he]; exact rat _ ((Finset.mem_insert.mp hj).resolve_left he)
  obtain ⟨w,hw,hi,hr⟩ := aux Finset.univ
  choose q hq using fun j => hr j (Finset.mem_univ j)
  exact ⟨q,fun j => hq j ▸ hw j,by rwa [show realPoint ∘ q = w from funext hq]⟩

theorem locus_of_realImage {p q : Loop} (he : loopImage p = loopImage q) : locus p = locus q := by
  have iff (v : Loop) (x : Point) : realPoint x ∈ loopImage v ↔ x ∈ locus v := by
    rw [loopImage_carrier]
    constructor
    · rintro ⟨e,he,hx⟩
      obtain ⟨y,hy,hy',_⟩ := rational_intersection (A := {x}) (S := ∅) hx (by simp) (by simp)
      obtain rfl : y = x := by simpa using hy'
      exact ⟨e,he,hy⟩
    · intro hx
      rw [←closure_cast_carrier]
      exact subset_closure (mem_image_of_mem _ hx)
  ext x; rw [←iff,he,iff]

theorem endpoint_frame {ι : Type} {m : ι → ℕ} [∀ i, NeZero (m i)] {P : ι → PLKnot}
    {p : ι → Loop} (hp : LinkValid p) (hlen : ∀ i, (P i).vertices.length = m i)
    (hi : ∀ i, (P i).image = loopImage (p i)) (B : FrameBox m)
    (hB : ∀ k, locations P k ∈ B.U k) :
    ∃ q : Vtx m → Point, B.Fits q ∧ ∀ i, locus (linkLoops q i) = locus (p i) := by
  classical
  have hn (i) : 3 ≤ m i := hlen i ▸ (P i).three_le
  have comp (i : ι) := rational_presentation (hn i) (hp.1 i) (fun j => B.U ⟨i,j⟩)
    (fun _ => B.isOpen_U _) (fun j => B.H ⟨i,j⟩) (fun j => B.rise ⟨i,j⟩) (coord (P i))
    (fun j => hB ⟨i,j⟩) ((image_eq_realLocus (hlen i)).symm.trans (hi i))
  choose q hq hsame using comp
  refine ⟨fun k => q k.1 k.2,fun k => hq _ _,?_⟩
  intro i
  apply locus_of_realImage
  let Q : PLKnot := ⟨(List.ofFn (q i)).map realPoint,by simpa using hn i⟩
  have hlenQ : Q.vertices.length = m i := by simp [Q]
  have hc : coord Q = realPoint ∘ q i := by
    funext j
    simp [Q,coord,List.getD_eq_getElem?_getD,Function.comp]
  exact (loopImage_eq (P := Q) rfl).trans ((image_eq_realLocus hlenQ).trans (hc ▸ hsame i))

end
end Submission.Obl.Piccirillo__reducesOfPolygonalPictures
