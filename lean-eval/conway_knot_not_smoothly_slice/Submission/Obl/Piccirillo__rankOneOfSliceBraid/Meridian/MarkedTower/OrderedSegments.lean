-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/OrderedSegments.lean.
-- Adapted from o150/x0392 at 715ed45, OrderedSegments.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TriangleCrossing
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.CollisionCells

open Set Function Geometry LeanEval.KnotTheory

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.DoublePoints

abbrev sourceHull (s : Finset R3) := convexHull ℝ (s : Set R3)

/-- Ordered double points on a specified pair of closed source faces. -/
def orderedFacePoints {Y : Type*} (f : R3 → Y) (s t : Finset R3) : Set (R3 × R3) :=
  {z | z.1 ∈ sourceHull s ∧ z.2 ∈ sourceHull t ∧ z.1 ≠ z.2 ∧ f z.1 = f z.2}

/-- A product of the two source faces loses a vertex while retaining the ordered point. -/
def omittedSourceVertex (s t : Finset R3) (z : R3 × R3) (i : R3) : Prop :=
  (i ∈ s ∧ z.1 ∈ sourceHull (s.erase i)) ∨ (i ∈ t ∧ z.2 ∈ sourceHull (t.erase i))

private theorem affine_face_image {p : R3 → R3} {v : Finset R3} (A : R3 →ᵃ[ℝ] R3)
    (eqA : EqOn p A (sourceHull v)) {u : Finset R3} (uv : u ⊆ v) :
    A '' sourceHull u = vertexHull p u := by
  have eq := (eqA.mono ((show (u : Set R3) ⊆ v from uv).trans (subset_convexHull ℝ _))).image_eq
  rw [sourceHull,A.image_convexHull,vertexHull,eq]

private theorem inverse_face_data {p : R3 → R3} {v : Finset R3} (A B : R3 →ᵃ[ℝ] R3)
    (eqA : EqOn p A (sourceHull v)) (inv : ∀ x ∈ sourceHull v, B (A x) = x)
    {w : R3} (hw : w ∈ vertexHull p v) :
    B w ∈ sourceHull v ∧ A (B w) = w ∧
      ∀ u : Finset R3, u ⊆ v → (B w ∈ sourceHull u ↔ w ∈ vertexHull p u) := by
  rw [← affine_face_image A eqA (Finset.Subset.refl v)] at hw
  obtain ⟨x,hx,rfl⟩ := hw
  rw [inv x hx]
  refine ⟨hx,rfl,fun u uv => ?_⟩
  rw [← affine_face_image A eqA uv]
  refine ⟨mem_image_of_mem _,?_⟩
  rintro ⟨y,hy,same⟩
  have yx := (inv y (convexHull_mono (𝕜 := ℝ) uv hy)).symm.trans ((congrArg B same).trans (inv x hx))
  exact yx ▸ hy

/-- A single genuine downstairs collision determines one entire ordered source segment.
Both coordinate projections embed that segment. Its ends have a unique edge label and
no point in its relative interior has an edge label. -/
theorem ordered_crossing_segment {Y : Type*} [TopologicalSpace Y] [T2Space Y] {q : Y → R3}
    (hq : IsLocallyInjective q) {K : SimplicialComplex ℝ R3} {f : R3 → Y}
    (cf : ContinuousOn f K.space) (loc : IsLocallyInjective (K.space.domRestrict f))
    {s t : Finset R3} (hs : s ∈ K.faces) (ht : t ∈ K.faces) (st : Disjoint s t)
    (sc : s.card = 3) (tc : t.card = 3)
    (gen : ∀ u : Finset R3, u ⊆ s ∪ t → u.card ≤ 4 → AffineIndependent ℝ (fun i : u => q (f i)))
    (A C : R3 →ᵃ[ℝ] R3) (eqA : EqOn (q ∘ f) A (sourceHull s)) (eqC : EqOn (q ∘ f) C (sourceHull t))
    (hit : (orderedFacePoints f s t).Nonempty) :
    ∃ a b : R3 × R3, a.1 ≠ b.1 ∧ a.2 ≠ b.2 ∧ orderedFacePoints f s t = segment ℝ a b ∧
      (∃! i, omittedSourceVertex s t a i) ∧ (∃! i, omittedSourceVertex s t b i) ∧
      ∀ z ∈ openSegment ℝ a b, ∀ i, ¬omittedSourceVertex s t z i := by
  classical
  let p := q ∘ f
  obtain ⟨B,ib⟩ := inverse_of_immersed_face hq cf loc (K.convexHull_subset_space hs) (K.indep hs) A eqA
  obtain ⟨D,idc⟩ := inverse_of_immersed_face hq cf loc (K.convexHull_subset_space ht) (K.indep ht) C eqC
  let E := B.prod D
  let H := vertexHull p s ∩ vertexHull p t
  have S {w : R3} (h : w ∈ H) := inverse_face_data A B eqA ib h.1
  have T {w : R3} (h : w ∈ H) := inverse_face_data C D eqC idc h.2
  have image (z : R3 × R3) (hz : z ∈ orderedFacePoints f s t) :
      A z.1 = C z.2 ∧ A z.1 ∈ H ∧ E (A z.1) = z := by
    obtain ⟨hx,hy,_,eq⟩ := hz
    have phys := (eqA hx).symm.trans ((congrArg q eq).trans (eqC hy))
    refine ⟨phys,⟨?_,?_⟩,Prod.ext (ib _ hx) ((congrArg D phys).trans (idc _ hy))⟩
    · rw [← affine_face_image A eqA (Finset.Subset.refl s)]
      exact mem_image_of_mem A hx
    · rw [phys,← affine_face_image C eqC (Finset.Subset.refl t)]
      exact mem_image_of_mem C hy
  obtain ⟨z0,h0⟩ := hit
  obtain ⟨a,b,ab,shape,endA,endB,middle⟩ := triangle_crossing p st sc tc gen ⟨_,(image z0 h0).2.1⟩
  have seg : H = segment ℝ a b := shape
  have ha : a ∈ H := seg ▸ left_mem_segment ℝ a b
  have hb : b ∈ H := seg ▸ right_mem_segment ℝ a b
  have all (w : R3) (hw : w ∈ H) : E w ∈ orderedFacePoints f s t := by
    have sa := S hw
    have tb := T hw
    obtain ⟨hx,hy,ne,eq⟩ := h0
    have record := collision_cell hq (K.convexHull_subset_space hs) (K.convexHull_subset_space ht)
      (convex_convexHull ..) (convex_convexHull ..) cf loc A C D eqA eqC idc hx hy ne eq (B w)
      ⟨sa.1,D w,tb.1,tb.2.1.trans sa.2.1.symm⟩
    rw [sa.2.1] at record
    exact ⟨sa.1,tb.1,record.2.2,record.2.1⟩
  have tags {w : R3} (hw : w ∈ H) (i : R3) : omittedSourceVertex s t (E w) i ↔ onErasedFace p s t w i := by
    change (_ ∧ B w ∈ _) ∨ (_ ∧ D w ∈ _) ↔ _
    rw [(S hw).2.2 _ (Finset.erase_subset i s),(T hw).2.2 _ (Finset.erase_subset i t)]
    rfl
  refine ⟨E a,E b,fun eq => ab ((S ha).2.1.symm.trans ((congrArg A eq).trans (S hb).2.1)),
    fun eq => ab ((T ha).2.1.symm.trans ((congrArg C eq).trans (T hb).2.1)),?_,
    (existsUnique_congr (tags ha)).mpr endA,(existsUnique_congr (tags hb)).mpr endB,?_⟩
  · rw [← image_segment,← seg]
    exact Set.Subset.antisymm (fun z hz => ⟨_,(image z hz).2⟩) (image_subset_iff.mpr all)
  · rw [← image_openSegment]
    rintro _ ⟨w,hw,rfl⟩ i hi
    have h : w ∈ H := seg ▸ openSegment_subset_segment ℝ a b hw
    exact middle w hw i ((tags h i).mp hi)

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.DoublePoints
