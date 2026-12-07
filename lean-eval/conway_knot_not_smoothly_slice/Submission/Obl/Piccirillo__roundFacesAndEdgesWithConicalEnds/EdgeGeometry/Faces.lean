import Submission.Obl.Piccirillo__straightenTriangulatedVertexStars.FaceChart

open Set Filter Metric LeanEval.KnotTheory Geometry
open scoped Topology
open Submission.Obl.Piccirillo__straightenTriangulatedVertexStars

namespace Submission.Obl.Piccirillo__roundFacesAndEdgesWithConicalEnds.EdgeGeometry

private theorem basis_face {ι : Type*} [Fintype ι] (b : AffineBasis ι ℝ R3)
    {S : Set R3} (sub : S ⊆ range b) {x : R3} (hx : x ∈ convexHull ℝ (range b)) :
    x ∈ convexHull ℝ S ↔ ∀ i, b i ∉ S → b.coord i x = 0 := by
  classical
  constructor
  · intro hs i hi
    have eq : EqOn (b.coord i) (AffineMap.const ℝ R3 (0:ℝ)) S := by
      intro p hp
      obtain ⟨j,rfl⟩ := sub hp
      exact b.coord_apply_ne (fun h => hi (h ▸ hp))
    exact AffineMap.eqOn_affineSpan eq (convexHull_subset_affineSpan S hs)
  · intro hz
    let J := Finset.univ.filter fun i => b i ∈ S
    have ij (i : ι) : i ∈ J ↔ b i ∈ S := by simp [J]
    have nonneg : ∀ i, 0 ≤ b.coord i x := by rwa [b.convexHull_eq_nonneg_coord] at hx
    have total : ∑ i ∈ J, b.coord i x = 1 :=
      (Finset.sum_subset J.subset_univ (fun i _ hi => hz i (hi ∘ (ij i).mpr))).trans (b.sum_coord_apply_eq_one x)
    have point : ∑ i ∈ J, b.coord i x • b i = x :=
      (Finset.sum_subset J.subset_univ (fun i _ hi => by rw [hz i (hi ∘ (ij i).mpr),zero_smul])).trans
        (b.linear_combination_coord_eq_self x)
    have h := J.centerMass_mem_convexHull (fun i _ => nonneg i) (total.symm ▸ zero_lt_one) (fun i hi => (ij i).mp hi)
    rwa [Finset.centerMass_eq_of_sum_1 _ _ total,point] at h

/-- If a positive contraction towards a point of a simplex lands in a
second simplex, its starting point already lies in the second simplex. -/
theorem mem_of_contraction {K : SimplicialComplex ℝ R3} {s r : Finset R3}
    (hs : s ∈ K.faces) (hr : r ∈ K.faces) {p q : R3} (hp : p ∈ closedSimplex s)
    (hq : q ∈ closedSimplex s) {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1)
    (hx : AffineMap.lineMap p q t ∈ closedSimplex r) : q ∈ closedSimplex r := by
  classical
  obtain ⟨B,sB,hB,span⟩ := exists_subset_affineIndependent_affineSpan_eq_top (K.indep hs)
  let b : AffineBasis B ℝ R3 := ⟨Subtype.val,hB,by rwa [Subtype.range_coe]⟩
  let := b.finite
  let := Fintype.ofFinite B
  have sub : (s : Set R3) ⊆ range b := fun v hv => ⟨⟨v,sB hv⟩,rfl⟩
  have X := (convex_convexHull ℝ (s : Set R3)).segment_subset hp hq (lineMap_mem_segment ℝ p q ⟨ht.1.le,ht.2⟩)
  let T : Set R3 := (s : Set R3) ∩ (r : Set R3)
  have subT : T ⊆ range b := inter_subset_left.trans sub
  have hT : AffineMap.lineMap p q t ∈ convexHull ℝ T := K.inter_subset_convexHull hs hr ⟨X,hx⟩
  have hzero := (basis_face b subT (convexHull_mono sub X)).mp hT
  apply convexHull_mono (show T ⊆ (r : Set R3) from inter_subset_right)
  apply (basis_face b subT (convexHull_mono sub hq)).mpr
  intro i hi
  have eq := hzero i hi
  rw [AffineMap.apply_lineMap,AffineMap.lineMap_apply_module] at eq
  have nn (z : R3) (hz : z ∈ closedSimplex s) : 0 ≤ b.coord i z := by
    have h := convexHull_mono (𝕜 := ℝ) sub hz
    rw [b.convexHull_eq_nonneg_coord] at h
    exact h i
  have e : t * b.coord i q ≤ 0 := by
    change (1-t)*b.coord i p + t*b.coord i q = 0 at eq
    linarith [mul_nonneg (sub_nonneg.mpr ht.2) (nn p hp)]
  exact le_antisymm (nonpos_of_mul_nonpos_right e ht.1) (nn q hq)

/-- An interior point of an edge belongs only to faces containing both endpoints. -/
theorem edge_incident {K : SimplicialComplex ℝ R3} {a b : R3}
    (edge : {a,b} ∈ K.faces) {s : Finset R3} (hs : s ∈ K.faces)
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (hx : AffineMap.lineMap a b t ∈ closedSimplex s) :
    a ∈ s ∧ b ∈ s := by
  classical
  have ha : a ∈ ({a,b} : Finset R3) := by simp
  have hb : b ∈ ({a,b} : Finset R3) := by simp
  have hA := subset_convexHull ℝ _ ha
  have hB := subset_convexHull ℝ _ hb
  have va := K.down_closed edge (Finset.singleton_subset_iff.mpr ha) (Finset.singleton_nonempty a)
  have vb := K.down_closed edge (Finset.singleton_subset_iff.mpr hb) (Finset.singleton_nonempty b)
  refine ⟨(K.vertex_mem_convexHull_iff va hs).mp ?_,(K.vertex_mem_convexHull_iff vb hs).mp ?_⟩
  · apply mem_of_contraction edge hs hB hA (t := 1-t) ⟨by linarith [ht.2],by linarith [ht.1]⟩
    rwa [AffineMap.lineMap_apply_one_sub]
  · exact mem_of_contraction edge hs hA hB ⟨ht.1,ht.2.le⟩ hx

/-- Around an interior point of an edge all incident faces contain that edge. -/
theorem edge_star {K : SimplicialComplex ℝ R3} (fin : K.faces.Finite) {a b : R3}
    (edge : {a,b} ∈ K.faces) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    ∀ᶠ q in 𝓝 (AffineMap.lineMap a b t), ∀ s ∈ K.faces, q ∈ closedSimplex s → a ∈ s ∧ b ∈ s := by
  have := fin.to_subtype
  have ev := eventually_incident (fun s : K.faces => closedSimplex s.val)
    (fun i => (i.1.finite_toSet.isCompact_convexHull ℝ).isClosed) (AffineMap.lineMap a b t)
  filter_upwards [ev] with q h s hs hq using edge_incident edge hs ht (h ⟨s,hs⟩ hq)

end Submission.Obl.Piccirillo__roundFacesAndEdgesWithConicalEnds.EdgeGeometry
