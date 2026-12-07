-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/GraphEdges.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.FaceSelection

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression

open Set Metric LeanEval.KnotTheory AffineMap
open Submission.Obl.Piccirillo__mapTriangleMoveThroughFinitePL

/-- Closed segments with affine formulas on their full lengths. Points are
allowed as degenerate segments. -/
def SegmentDrawing (f : R3 → R3) (S : Set R3) : Prop :=
  ∃ E : Finset (R3 × R3), S = ⋃ e ∈ E, side e.1 e.2 ∧
    ∀ e ∈ E, ∃ A : R3 →ᵃ[ℝ] R3, EqOn f A (side e.1 e.2)

theorem SegmentDrawing.affine {f : R3 → R3} {S : Set R3} (h : SegmentDrawing f S) : AffineOnPolytopes f S := by
  classical
  obtain ⟨E,rfl,hE⟩ := h
  let ends (e : R3 × R3) : Finset R3 := {e.1,e.2}
  have span e : convexHull ℝ (ends e : Set R3) = side e.1 e.2 := by simp [ends,side,convexHull_pair]
  refine ⟨E.image ends,?_,?_⟩
  · apply iUnion₂_subset
    intro e he x hx
    exact mem_iUnion₂.mpr ⟨_,Finset.mem_image_of_mem ends he,(span e).symm ▸ hx⟩
  · rintro _ hv
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨A,hA⟩ := hE e he
    exact ⟨A,hA.mono ((span e) ▸ inter_subset_right)⟩

theorem SegmentDrawing.image {f : R3 → R3} {S : Set R3} (h : SegmentDrawing f S) :
    ∃ E : Finset (R3 × R3), f '' S = ⋃ e ∈ E, side e.1 e.2 := by
  classical
  obtain ⟨E,rfl,hE⟩ := h
  let g (e : R3 × R3) := (f e.1,f e.2)
  refine ⟨E.image g,?_⟩
  change f '' (⋃ e ∈ E, side e.1 e.2) = ⋃ e ∈ (↑(Finset.image g E) : Set (R3 × R3)), side e.1 e.2
  rw [Finset.coe_image,Set.biUnion_image]
  simp only [image_iUnion]
  refine iUnion₂_congr (fun e he => ?_)
  obtain ⟨A,hA⟩ := hE e he
  rw [hA.image_eq,side,image_segment, ← hA (left_mem_segment ℝ ..), ← hA (right_mem_segment ℝ ..)]

theorem SegmentDrawing.congr {f g : R3 → R3} {S : Set R3} (h : SegmentDrawing f S) (he : EqOn g f S) :
    SegmentDrawing g S := by
  obtain ⟨E,rfl,hE⟩ := h
  refine ⟨E,rfl,fun e h => ?_⟩
  obtain ⟨A,ha⟩ := hE e h
  exact ⟨A,(he.mono (subset_iUnion₂_of_subset e h Subset.rfl)).trans ha⟩

theorem SegmentDrawing.union {f : R3 → R3} {S T : Set R3} (hs : SegmentDrawing f S) (ht : SegmentDrawing f T) :
    SegmentDrawing f (S ∪ T) := by
  classical
  obtain ⟨E,rfl,hE⟩ := hs
  obtain ⟨F,rfl,hF⟩ := ht
  refine ⟨E ∪ F,by simp only [Finset.set_biUnion_union], fun e hm => ?_⟩
  exact (Finset.mem_union.mp hm).elim (hE e) (hF e)

theorem SegmentDrawing.single {f : R3 → R3} {a b : R3} (A : R3 →ᵃ[ℝ] R3) (h : EqOn f A (side a b)) :
    SegmentDrawing f (side a b) := by
  classical
  exact ⟨{(a,b)},by simp,by simpa using (show ∃ L : R3 →ᵃ[ℝ] R3, EqOn f L (side a b) from ⟨A,h⟩)⟩

private theorem dense_off_triples {I : Type*} [Finite I] (t : I → Fin 3 → R3) :
    Dense (⋂ i, (affineSpan ℝ (range (t i)) : Set R3)ᶜ) := by
  apply dense_iInter_of_isOpen (fun i => (affineSpan ℝ (range (t i))).isClosed_of_finiteDimensional.isOpen_compl)
  intro i
  rw [← interior_eq_empty_iff_dense_compl,← not_nonempty_iff_eq_empty]
  let A := affineSpan ℝ (range (t i))
  intro h
  have ht : A = ⊤ := A.affineSpan_coe.symm.trans (A.convex.interior_nonempty_iff_affineSpan_eq_top.mp h)
  exact affineSpan_range_ne_top_of_card_le_finrank ℝ (by simp [R3]) (t i) ht

private theorem side_in_span {a b : R3} {A : AffineSubspace ℝ R3} (ha : a ∈ A) (hb : b ∈ A) :
    side a b ⊆ A := A.convex.segment_subset ha hb

private theorem single_contact {u q x : R3} {A : AffineSubspace ℝ R3} (hu : u ∈ A) (hq : q ∉ A)
    (hx : x ∈ side u q) (hxA : x ∈ A) : x = u := by
  by_contra h
  have hc : x ∈ line[ℝ,u,q] := side_in_span (left_mem_affineSpan_pair ..) (right_mem_affineSpan_pair ..) hx
  have inc := affineSpan_pair_le_of_mem_of_mem hu hxA
  rw [affineSpan_pair_eq_of_right_mem_of_ne hc h] at inc
  exact hq (inc (right_mem_affineSpan_pair ..))

/-- Any prescribed open set contains a bend point for an arc between two
vertices. Its two segments meet an existing finite straight graph only at
their respective starting vertices. -/
theorem free_graph_corner (a b : R3) (hab : a ≠ b) (E : Finset (R3 × R3)) {U : Set R3}
    (ho : IsOpen U) (hne : U.Nonempty) :
    ∃ q ∈ U, Independent a b q ∧
      (∀ z ∈ side a q, z ∈ ⋃ e ∈ E, side e.1 e.2 → z = a) ∧
      (∀ z ∈ side b q, z ∈ ⋃ e ∈ E, side e.1 e.2 → z = b) := by
  classical
  let T := insert (a,b) E
  let src (i : Bool) := if i then b else a
  let t (i : Bool × T) : Fin 3 → R3 := ![src i.1,i.2.val.1,i.2.val.2]
  obtain ⟨q,hout,hq⟩ := (dense_off_triples t).exists_mem_open ho hne
  have off (i : Bool) (e : T) : q ∉ affineSpan ℝ (range (t (i,e))) := mem_iInter.mp hout (i,e)
  have pts (i : Bool) (e : T) :
      src i ∈ affineSpan ℝ (range (t (i,e))) ∧
      e.val.1 ∈ affineSpan ℝ (range (t (i,e))) ∧ e.val.2 ∈ affineSpan ℝ (range (t (i,e))) :=
    ⟨subset_affineSpan _ _ ⟨0,rfl⟩,subset_affineSpan _ _ ⟨1,rfl⟩,subset_affineSpan _ _ ⟨2,rfl⟩⟩
  have avoid (i : Bool) (z : R3) (hz : z ∈ side (src i) q) (hE : z ∈ ⋃ e ∈ E, side e.1 e.2) : z = src i := by
    obtain ⟨e,he,hs⟩ := mem_iUnion₂.mp hE
    let e' : T := ⟨e,Finset.mem_insert_of_mem he⟩
    obtain ⟨h₀,h₁,h₂⟩ := pts i e'
    exact single_contact h₀ (off i e') hz (side_in_span h₁ h₂ hs)
  refine ⟨q,hq,(independent_or_collinear hab).resolve_right ?_,avoid false,avoid true⟩
  intro h
  let p : T := ⟨(a,b),Finset.mem_insert_self ..⟩
  obtain ⟨_,ha,hb⟩ := pts false p
  apply off false p
  apply affineSpan_pair_le_of_mem_of_mem ha hb
  change q ∈ line[ℝ,a,b]
  exact h.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hab

/-- Glue prescribed injections whose two images coincide precisely at matching
source points. The functions can be arbitrary away from their indicated sets. -/
theorem paste_injections {X Y : Type*} {S T : Set X} {f g : X → Y}
    (hf : InjOn f S) (hg : InjOn g T) (compat : EqOn f g (S ∩ T))
    (cross : ∀ x ∈ S, ∀ y ∈ T, f x = g y → x = y) :
    ∃ k : X → Y, EqOn k f S ∧ EqOn k g T ∧ InjOn k (S ∪ T) := by
  classical
  let k := S.piecewise f g
  have hS : EqOn k f S := fun x hx => piecewise_eq_of_mem _ _ _ hx
  have hT : EqOn k g T := by
    intro x hx
    by_cases hs : x ∈ S
    · exact (hS hs).trans (compat ⟨hs,hx⟩)
    · exact piecewise_eq_of_notMem _ _ _ hs
  refine ⟨k,hS,hT,?_⟩
  rintro x (hx|hx) y (hy|hy) eq
  · exact hf hx hy ((hS hx).symm.trans (eq.trans (hS hy)))
  · exact cross x hx y hy ((hS hx).symm.trans (eq.trans (hT hy)))
  · exact (cross y hy x hx ((hS hy).symm.trans (eq.symm.trans (hT hx)))).symm
  · exact hg hx hy ((hT hx).symm.trans (eq.trans (hT hy)))

private theorem side_formula {a b u v : R3} (hs : a ≠ b) (ht : u ≠ v) :
    ∃ L : R3 →ᵃ[ℝ] R3, L a = u ∧ L b = v ∧ InjOn L (side a b) := by
  obtain ⟨i,hi⟩ : ∃ i : Fin 3, a i ≠ b i := by
    by_contra! he
    exact hs (PiLp.ext he)
  let π := (EuclideanSpace.proj (𝕜 := ℝ) i).toLinearMap.toAffineMap
  let t := (b i - a i)⁻¹ • (π - AffineMap.const ℝ R3 (a i))
  have t₀ : t a = 0 := by change (b i - a i)⁻¹ * (a i - a i) = 0; ring
  have t₁ : t b = 1 := by
    change (b i - a i)⁻¹ * (b i - a i) = 1
    exact inv_mul_cancel₀ (sub_ne_zero.mpr hi.symm)
  let L := (lineMap u v).comp t
  have h₀ : L a = u := by simp [L,t₀]
  have h₁ : L b = v := by simp [L,t₁]
  refine ⟨L,h₀,h₁,?_⟩
  rw [side,segment_eq_image_lineMap]
  rintro _ ⟨s,_,rfl⟩ _ ⟨t',_,rfl⟩ he
  simp only [apply_lineMap,h₀,h₁] at he
  rw [lineMap_injective (k := ℝ) ht he]

/-- Draw one edge with two affine pieces through a specified bend point. -/
private theorem bent_side {a b u v q : R3} (hn : a ≠ b) (hq : Independent u v q) :
    ∃ f : R3 → R3, f a = u ∧ f b = v ∧ f (midpoint ℝ a b) = q ∧
      InjOn f (side a b) ∧ SegmentDrawing f (side a b) ∧
      f '' side a b = side u q ∪ side v q := by
  let m := midpoint ℝ a b
  have hm : m ∈ side a b := midpoint_mem_segment ..
  have m₁ : a ≠ m := fun he => hn ((left_eq_midpoint_iff ℝ).mp he)
  have m₂ : b ≠ m := fun he => hn ((right_eq_midpoint_iff ℝ).mp he)
  obtain ⟨L,La,Lm,iL⟩ := side_formula m₁ hq.rotate.rotate.ne.symm
  obtain ⟨M,Mb,Mm,iM⟩ := side_formula m₂ hq.rotate.ne
  have flip : side b m = side m b := segment_symm ..
  have uni : side a m ∪ side b m = side a b := by rw [flip,split_side hm]
  have cross {x y : R3} (hx : x ∈ side a m) (hy : y ∈ side b m) (he : L x = M y) : x = y := by
    have hL := mem_image_of_mem L hx
    have hM := mem_image_of_mem M hy
    rw [side,image_segment,La,Lm] at hL
    rw [side,image_segment,Mb,Mm,segment_symm ℝ v] at hM
    have hv := hq.corner _ hL (he.symm ▸ hM)
    exact (iL hx (right_mem_segment ..) (hv.trans Lm.symm)).trans
      (iM hy (right_mem_segment ..) (he.symm.trans (hv.trans Mm.symm))).symm
  obtain ⟨f,hL,hM,inj⟩ := paste_injections iL iM (by
    rintro x ⟨hx,hy⟩
    rw [flip] at hy
    have he := disjoint_subsegments hn hm x hx hy
    rw [he,Lm,Mm]) (fun _ hx _ hy he => cross hx hy he)
  refine ⟨f,(hL (left_mem_segment ..)).trans La,(hM (left_mem_segment ..)).trans Mb,
    (hL (right_mem_segment ..)).trans Lm,uni ▸ inj,uni ▸ (SegmentDrawing.single L hL).union (SegmentDrawing.single M hM),?_⟩
  rw [← uni,image_union,hL.image_eq,hM.image_eq,side,image_segment,image_segment,La,Mb,Lm,Mm]

/-- Attach a straight source edge to an existing polyhedral graph drawing,
with its endpoint values prescribed. The bend may be placed in any given
nonempty open set. The old drawing is preserved pointwise. -/
theorem attach_graph_edge {f : R3 → R3} {S : Set R3} (hd : SegmentDrawing f S) (hi : InjOn f S)
    {a b : R3} (hn : a ≠ b) (ha : a ∈ S) (hb : b ∈ S)
    (hit : S ∩ side a b ⊆ {a,b}) {U : Set R3} (ho : IsOpen U) (hne : U.Nonempty) :
    ∃ g : R3 → R3, EqOn g f S ∧ InjOn g (S ∪ side a b) ∧ SegmentDrawing g (S ∪ side a b) ∧
      g (midpoint ℝ a b) ∈ U ∧ g '' side a b = side (f a) (g (midpoint ℝ a b)) ∪ side (f b) (g (midpoint ℝ a b)) := by
  obtain ⟨E,hE⟩ := hd.image
  have hn' : f a ≠ f b := fun he => hn (hi ha hb he)
  obtain ⟨q,hq,hI,h₁,h₂⟩ := free_graph_corner _ _ hn' E ho hne
  obtain ⟨d,da,db,dm,id',draw,im⟩ := bent_side hn hI
  obtain ⟨g,old,edge,inj⟩ := paste_injections hi id' (by
    intro z hz
    rcases hit hz with h|h
    · exact h ▸ da.symm
    · exact (mem_singleton_iff.mp h) ▸ db.symm) (by
    intro x hx y hy he
    have hym := mem_image_of_mem d hy
    rw [im] at hym
    have hxm := mem_image_of_mem f hx
    rw [hE,he] at hxm
    rcases hym with h|h
    · have h' := h₁ _ h hxm
      exact (hi hx ha (he.trans h')).trans (id' hy (left_mem_segment ..) (h'.trans da.symm)).symm
    · have h' := h₂ _ h hxm
      exact (hi hx hb (he.trans h')).trans (id' hy (right_mem_segment ..) (h'.trans db.symm)).symm)
  have hm := (edge (midpoint_mem_segment (𝕜 := ℝ) a b)).trans dm
  exact ⟨g,old,inj,(hd.congr old).union (draw.congr edge),hm.symm ▸ hq,hm.symm ▸ edge.image_eq.trans im⟩

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression
