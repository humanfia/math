-- Adapted from this LOT tree, o061/x0251, Submission/Obl/Piccirillo__fillPolyhedralExterior/VertexChart.lean at 3f134c4.
import Submission.Obl.Piccirillo__collarTriangulatedRegion.VertexShear
import Submission.Lib.PolyhedralBoundaryTriangles
import Submission.Lib.PolyhedralRegions.Polytopes

/-! Coordinates at an arbitrary point of a triangulated frontier. A finite
subdivision after the shear puts the vertex link in positive height. -/

open Set Metric Filter Geometry LeanEval.KnotTheory
open Submission.Lib.AffineArrangement Submission.Lib.PolyhedralRegions
open scoped Topology

namespace Submission.Obl.Piccirillo__collarTriangulatedRegion
namespace VertexShear

private noncomputable abbrev toSpace := (EuclideanSpace.equiv (Fin 3) ℝ).symm

private noncomputable def chart (q : R3 ≃ᵃ[ℝ] Coordinates) (k : ℝ) : R3 ≃ₜ R3 :=
  (((AffineEquiv.toContinuousAffineEquiv q).toHomeomorph).trans (raise k)).trans
    toSpace.toHomeomorph

private theorem chart_formulas (q : R3 ≃ᵃ[ℝ] Coordinates) (k : ℝ) :
    (∃ F : Finset (R3 →ᵃ[ℝ] R3), ∀ y, ∃ A ∈ F, chart q k y = A y) ∧
    (∃ F : Finset (R3 →ᵃ[ℝ] R3), ∀ y, ∃ A ∈ F, (chart q k).symm y = A y) := by
  classical
  constructor
  · obtain ⟨F, hF⟩ := raise_formulas k
    let lift (L : Coordinates →ₗ[ℝ] Coordinates) :=
      toSpace.toLinearEquiv.toAffineEquiv.toAffineMap.comp (L.toAffineMap.comp q.toAffineMap)
    refine ⟨F.image lift, fun y => ?_⟩
    obtain ⟨A, hA, he⟩ := hF (q y)
    exact ⟨lift A, Finset.mem_image_of_mem _ hA, congrArg toSpace he⟩
  · obtain ⟨F, hF⟩ := raise_formulas (-k)
    let lift (L : Coordinates →ₗ[ℝ] Coordinates) :=
      q.symm.toAffineMap.comp (L.toAffineMap.comp toSpace.symm.toLinearEquiv.toAffineEquiv.toAffineMap)
    refine ⟨F.image lift, fun y => ?_⟩
    obtain ⟨A, hA, he⟩ := hF (toSpace.symm y)
    rw [← raise_symm] at he
    exact ⟨lift A, Finset.mem_image_of_mem _ hA, congrArg q.symm he⟩

private theorem sign_on_cell (A : Arrangement) (p : R3 →ᵃ[ℝ] ℝ) (hp : p ∈ A.forms)
    (x : R3) : ∃ a : ℝ, ∀ y ∈ Dc A x, |p y| = a * p y := by
  rcases le_total 0 (p x) with h | h
  · exact ⟨1, fun y hy => by rw [one_mul, abs_of_nonneg (hy _ hp h)]⟩
  · refine ⟨-1, fun y hy => ?_⟩
    rw [abs_of_nonpos (neg_apply_nonneg.mp (hy _ (A.neg_mem hp) (neg_apply_nonneg.mpr h)))]
    ring

private theorem cuts_image_chart {S : Set R3} (hs : IsCompact S) (hc : HasCutPlanes S)
    (q : R3 ≃ᵃ[ℝ] Coordinates) (k : ℝ) : HasCutPlanes (chart q k '' S) := by
  classical
  obtain ⟨F, hF⟩ := hc
  let p (i : Fin 3) := (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).toAffineMap.comp q.toAffineMap
  let A := ofForms (F ∪ {p 0, p 1})
  let K := complex A S
  have hS : K.space = S := space_eq_of_cells hs.isBounded
    (hF A fun _ h => mem_ofForms (Finset.mem_union_left _ h))
  rw [← hS]
  apply cuts_complex_image K (faces_finite ..)
  intro t ht
  obtain ⟨x, _, hsub⟩ := hull_subset_cell_of_face ht
  obtain ⟨a, ha⟩ := sign_on_cell A (p 0) (mem_ofForms (Finset.mem_union_right _ (by simp))) x
  obtain ⟨b, hb⟩ := sign_on_cell A (p 1) (mem_ofForms (Finset.mem_union_right _ (by simp))) x
  refine ⟨toSpace.toLinearEquiv.toAffineEquiv.toAffineMap.comp
    ((formula k a b).toAffineMap.comp q.toAffineMap), fun y hy => ?_⟩
  exact congrArg toSpace (formula_eq (ha y (hsub hy)) (hb y (hsub hy)))

/-- A bounded set cut out by a finite arrangement admits a triangulation with
any specified point as a vertex, including points on a flat face. -/
theorem mesh_at_point {S : Set R3} (hs : Bornology.IsBounded S) (hc : HasCutPlanes S)
    {p : R3} (hp : p ∈ S) : ∃ K : SimplicialComplex ℝ R3,
      K.faces.Finite ∧ K.space = S ∧ p ∈ K.vertices := by
  classical
  have hsingle : HasCutPlanes ({p} : Set R3) := by simpa using cuts_convexHull ({p} : Finset R3)
  obtain ⟨U,hU⟩ := hc
  obtain ⟨V,hV⟩ := hsingle
  let A := ofForms (U ∪ V)
  have hS := hU A (fun _ h => mem_ofForms (Finset.mem_union_left _ h))
  have hx := hV A (fun _ h => mem_ofForms (Finset.mem_union_right _ h))
  have he : rep A p = p := hx p rfl (Cc_subset_Dc p (rep_mem_Cc p))
  have hB : p ∈ B A := he ▸ rep_mem_B p
  refine ⟨complex A S, faces_finite .., space_eq_of_cells hs hS, SimplicialComplex.mem_vertices.mpr ?_⟩
  refine ⟨Finset.singleton_nonempty p, ⟨by simpa, ?_⟩, p, hp, ?_⟩
  · intro a ha b hb
    obtain rfl := Finset.mem_singleton.mp ha
    obtain rfl := Finset.mem_singleton.mp hb
    exact Or.inl (self_mem_Dc _)
  · simpa using self_mem_Dc (T := A) p

/-- A height inequality near a vertex extends along every incident simplex ray. -/
theorem positive_on_incident_face (K : SimplicialComplex ℝ R3)
    (h : ∀ᶠ y in 𝓝 (0 : R3), y ∈ K.space → y ≠ 0 → 0 < y 2)
    {s : Finset R3} (hs : s ∈ K.faces) (hz : 0 ∈ s) {v : R3} (hv : v ∈ s) (hne : v ≠ 0) :
    0 < v 2 := by
  have hseg := (convex_convexHull ℝ (s : Set R3)).segment_subset
    (subset_convexHull ℝ (s : Set R3) hz) (subset_convexHull ℝ (s : Set R3) hv)
  have hcl := segment_subset_closure_openSegment (left_mem_segment ℝ (0 : R3) v)
  obtain ⟨y,hy,hy'⟩ := ((mem_closure_iff_frequently.mp hcl).and_eventually h).exists
  have hys := K.convexHull_subset_space hs (hseg (openSegment_subset_segment ℝ 0 v hy))
  obtain ⟨a,b,ha,hb,hab,rfl⟩ := hy
  simp only [smul_zero, zero_add] at hys hy'
  have hpos := hy' hys (smul_ne_zero hb.ne' hne)
  exact pos_of_mul_pos_right (show 0 < b * v 2 from hpos) hb.le

/-- Move any point of a polyhedral surface to a distinguished vertex at zero.
Every other vertex of an incident face lies strictly above the horizontal
plane. Both changes of coordinates have finitely many affine formulas. -/
theorem positive_vertex_chart {S : Set R3} (hs : IsCompact S) (hc : HasCutPlanes S)
    (T : Finset (Fin 3 → R3)) (hi : ∀ t ∈ T, AffineIndependent ℝ t)
    (hT : S = ⋃ t ∈ T, convexHull ℝ (range t)) (p : R3) (hp : p ∈ S) :
    ∃ (G : R3 ≃ₜ R3) (K : SimplicialComplex ℝ R3), G p = 0 ∧
      (∃ F : Finset (R3 →ᵃ[ℝ] R3), ∀ y, ∃ A ∈ F, G y = A y) ∧
      (∃ F : Finset (R3 →ᵃ[ℝ] R3), ∀ y, ∃ A ∈ F, G.symm y = A y) ∧
      K.faces.Finite ∧ K.space = G '' S ∧ (0 : R3) ∈ K.vertices ∧
      ∀ s ∈ K.faces, (0 : R3) ∈ s → ∀ v ∈ s, v ≠ 0 → 0 < v 2 := by
  classical
  obtain ⟨t,ht,_⟩ := mem_iUnion₂.mp (hT ▸ hp)
  let : Nonempty (T : Type) := ⟨⟨t,ht⟩⟩
  let V (t : T) := (affineSpan ℝ (range t.val)).direction
  have hV (t : T) : V t ≠ ⊤ := by
    have hd : Module.finrank ℝ (V t) = 2 := by
      rw [show V t = vectorSpan ℝ (range t.val) from direction_affineSpan ..]
      exact (hi t t.property).finrank_vectorSpan (by simp)
    intro he
    rw [he] at hd
    norm_num [R3] at hd
  obtain ⟨q,hq⟩ := transverse_coordinates V hV
  obtain ⟨k,hk⟩ := exists_raise (fun t => (V t).map q.toLinearMap) hq
  let e := (AffineEquiv.constVAdd ℝ R3 (-p)).trans q.toAffineEquiv
  let G := chart e k
  have he (y : R3) : e y = q (y - p) := by change q (-p + y) = _; rw [sub_eq_add_neg, add_comm]
  have hzero : G p = 0 := by
    change toSpace (raise k (e p)) = 0
    rw [he, sub_self, map_zero, raise_zero, map_zero]
  have hnear (t : T) : ∀ᶠ y in 𝓝 p, y ∈ convexHull ℝ (range t.val) →
      p ∈ convexHull ℝ (range t.val) := by
    by_cases ht : p ∈ convexHull ℝ (range t.val)
    · exact Eventually.of_forall fun _ _ => ht
    · filter_upwards [((finite_range t.val).isCompact_convexHull ℝ).isClosed.isOpen_compl.mem_nhds ht]
        with y hy h
      exact (hy h).elim
  have hheight : ∀ᶠ y in 𝓝 p, y ∈ S → y ≠ p → 0 < G y 2 := by
    filter_upwards [eventually_all.mpr hnear] with y hy hys hne
    obtain ⟨t',ht',hy'⟩ := mem_iUnion₂.mp (hT ▸ hys)
    let s : T := ⟨t',ht'⟩
    have hp' := hy s hy'
    have hdiff : y - p ∈ V s := AffineSubspace.vsub_mem_direction
      (convexHull_subset_affineSpan _ hy') (convexHull_subset_affineSpan _ hp')
    have hmem : e y ∈ (V s).map q.toLinearMap := ⟨y-p,hdiff,(he y).symm⟩
    have hney : e y ≠ 0 := by rw [he, map_ne_zero_iff _ q.injective]; exact sub_ne_zero.mpr hne
    exact hk s (e y) hmem hney
  obtain ⟨K,hK,hKS,hKv⟩ := mesh_at_point (hs.image G.continuous).isBounded
    (cuts_image_chart hs hc e k) (show (0 : R3) ∈ G '' S from ⟨p,hp,hzero⟩)
  obtain ⟨hG,hI⟩ := chart_formulas e k
  refine ⟨G,K,hzero,hG,hI,hK,hKS,hKv,fun s hsf hz v hv hn => positive_on_incident_face K ?_ hsf hz hv hn⟩
  have ht : Tendsto G.symm (𝓝 0) (𝓝 p) := by
    rw [← hzero]
    simpa using (G.symm.continuous.continuousAt (x := G p)).tendsto
  filter_upwards [ht.eventually hheight] with y hy hys hne
  obtain ⟨x,hx,rfl⟩ := hKS ▸ hys
  rw [G.symm_apply_apply] at hy
  exact hy hx (fun h => hne (h ▸ hzero))

/-- The regular closed region and its finite boundary mesh supply all the
triangle and compactness hypotheses of the vertex construction. -/
theorem positive_frontier_chart {E : Set R3} (hr : closure (interior E) = E)
    (B : SimplicialComplex ℝ R3) (hB : B.faces.Finite) (hBE : B.space = frontier E)
    (p : R3) (hp : p ∈ frontier E) :
    ∃ (G : R3 ≃ₜ R3) (K : SimplicialComplex ℝ R3), G p = 0 ∧
      (∃ F : Finset (R3 →ᵃ[ℝ] R3), ∀ y, ∃ A ∈ F, G y = A y) ∧
      (∃ F : Finset (R3 →ᵃ[ℝ] R3), ∀ y, ∃ A ∈ F, G.symm y = A y) ∧
      K.faces.Finite ∧ K.space = frontier (G '' E) ∧ (0 : R3) ∈ K.vertices ∧
      ∀ s ∈ K.faces, (0 : R3) ∈ s → ∀ v ∈ s, v ≠ 0 → 0 < v 2 := by
  obtain ⟨T,hi,hT⟩ := Submission.Lib.PolyhedralBoundaryTriangles.frontier_triangle_family hr B hB hBE
  have hc : IsCompact (frontier E) := hT ▸ T.finite_toSet.isCompact_biUnion
    (fun t _ => (finite_range t).isCompact_convexHull ℝ)
  obtain ⟨G,K,hp,hG,hI,hK,he,hv,hpos⟩ := positive_vertex_chart hc
    (hBE ▸ cuts_complex B hB) T (fun t ht => (hi t ht).1) hT p hp
  exact ⟨G,K,hp,hG,hI,hK,he.trans (G.image_frontier E),hv,hpos⟩

end VertexShear
end Submission.Obl.Piccirillo__collarTriangulatedRegion
