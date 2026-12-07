import Submission.Lib.AffineArrangement
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CompactPair

open Set LeanEval.KnotTheory Geometry
open Submission.Lib.PolygonMotion

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair

open Submission.Lib.AffineArrangement

/-- Extend the endpoints of an edge to an affine frame. The set version
includes a repeated endpoint. -/
theorem exists_basis_pair (a b : R3) :
    ∃ t : AffineBasis (Fin 4) ℝ R3, ({a, b} : Set R3) ⊆ range t := by
  classical
  have hind : AffineIndependent ℝ ((↑) : ({a, b} : Set R3) → R3) :=
    (affineIndependent_subtype_iff _).mpr (affineIndepOn_pair ℝ a b)
  obtain ⟨u, hsub, hu, hspan⟩ := exists_subset_affineIndependent_affineSpan_eq_top hind
  let c : AffineBasis u ℝ R3 := ⟨Subtype.val, hu, by simpa using hspan⟩
  let : Fintype u := c.setFinite.fintype
  let e : u ≃ Fin 4 := Fintype.equivOfCardEq (by rw [c.card_eq_finrank_add_one]; simp [R3])
  refine ⟨c.reindex e, ?_⟩
  intro x hx
  exact ⟨e ⟨x, hsub hx⟩, by rw [AffineBasis.reindex_apply, e.symm_apply_apply]; rfl⟩

/-- Barycentric halfspaces keep the cell of each point inside the solid. -/
theorem cell_subset_solid {T : Arrangement} (b : AffineBasis (Fin 4) ℝ R3)
    (hb : ∀ j, b.coord j ∈ T.forms) {x : R3} (hx : x ∈ solid b) :
    Dc T x ⊆ solid b := by
  change x ∈ convexHull ℝ (range b) at hx
  change Dc T x ⊆ convexHull ℝ (range b)
  rw [b.convexHull_eq_nonneg_coord] at hx ⊢
  exact fun y hy j => hy (b.coord j) (hb j) (hx j)

/-- If a point lies on a face of a tetrahedron, its arrangement cell stays
inside that face. The barycentric coordinates at the omitted vertices vanish. -/
theorem cell_subset_face {T : Arrangement}
    (b : AffineBasis (Fin 4) ℝ R3) (hforms : ∀ j, b.coord j ∈ T.forms)
    {s : Set R3} (hs : s ⊆ range b) {x : R3} (hx : x ∈ convexHull ℝ s) :
    Dc T x ⊆ convexHull ℝ s := by
  classical
  have hz (j : Fin 4) (hj : b j ∉ s) : b.coord j x = 0 := by
    have he : EqOn (b.coord j) (0 : R3 →ᵃ[ℝ] ℝ) s := by
      intro y hy
      obtain ⟨k, rfl⟩ := hs hy
      exact b.coord_apply_ne (fun h => hj (h ▸ hy))
    exact AffineMap.eqOn_affineSpan he (convexHull_subset_affineSpan _ hx)
  intro y hy
  have hyB : y ∈ convexHull ℝ (range b) := cell_subset_solid b hforms (convexHull_mono hs hx) hy
  rw [b.convexHull_eq_nonneg_coord] at hyB
  have hn (j : Fin 4) (hj : b j ∉ s) : b.coord j y = 0 := by
    have hneg := hy (-(b.coord j)) (neg_mem_Arr (hforms j))
      (show 0 ≤ (-(b.coord j)) x by simp [hz j hj])
    exact le_antisymm (by simpa using hneg) (hyB j)
  let I := Finset.univ.filter (fun j : Fin 4 => b j ∈ s)
  have hsum : ∑ j ∈ I, b.coord j y = 1 := by
    rw [Finset.sum_filter_of_ne (fun j _ h => by_contra fun hj => h (hn j hj))]
    exact b.sum_coord_apply_eq_one _
  have hcomb : ∑ j ∈ I, b.coord j y • b j = y := by
    rw [Finset.sum_filter_of_ne (fun j _ h => by_contra fun hj => h (by rw [hn j hj, zero_smul]))]
    exact b.linear_combination_coord_eq_self _
  rw [← hcomb]
  exact (convex_convexHull ℝ s).sum_mem (fun j _ => hyB j) hsum
    (fun j hj => subset_convexHull ℝ s (Finset.mem_filter.mp hj).2)

private theorem complex_mono (T : Arrangement) {P Q : Set R3} (hPQ : P ⊆ Q) :
    complex T P ≤ complex T Q := by
  rintro s ⟨hne, hch, x, hx, hsub⟩
  exact ⟨hne, hch, x, hPQ hx, hsub⟩

theorem exists_arrangement_for_forms {ι κ : Type*} [Fintype ι] [Fintype κ]
    (p : ι → R3 →ᵃ[ℝ] ℝ) (q : κ → R3 →ᵃ[ℝ] ℝ) :
    ∃ T : Arrangement, (∀ i, p i ∈ T.forms) ∧ ∀ j, q j ∈ T.forms := by
  classical
  let P := Finset.univ.image p ∪ Finset.univ.image q
  refine ⟨ofForms P, fun j => mem_ofForms (P := P) ?_, fun i => mem_ofForms (P := P) ?_⟩
  · exact Finset.mem_union_left _ (Finset.mem_image_of_mem p (Finset.mem_univ j))
  · exact Finset.mem_union_right _ (Finset.mem_image_of_mem q (Finset.mem_univ i))

/-- One finite mesh contains a subcomplex for each prescribed segment, even
if several segments intersect or one has coincident endpoints. -/
theorem segmentwise_triangulation {ι : Type*} [Fintype ι] (b : AffineBasis (Fin 4) ℝ R3)
    (a d : ι → R3) (hinside : (⋃ i, segment ℝ (a i) (d i)) ⊆ solid b) :
    ∃ K : SimplicialComplex ℝ R3, K.faces.Finite ∧ K.space = solid b ∧
      ∀ i, ∃ E : SimplicialComplex ℝ R3, E ≤ K ∧ E.space = segment ℝ (a i) (d i) := by
  classical
  choose c hc using fun i => exists_basis_pair (a i) (d i)
  let coords (q : ι × Fin 4) := (c q.1).coord q.2
  obtain ⟨T,hb,hcoords⟩ := exists_arrangement_for_forms b.coord coords
  have hcoord (i : ι) (j : Fin 4) : (c i).coord j ∈ T.forms := hcoords (i,j)
  refine ⟨complex T (solid b), faces_finite T (solid b), space_eq_of_cells (T := T) (V := solid b)
    ((finite_range (b : Fin 4 → R3)).isCompact_convexHull ℝ).isBounded (fun _ hx => cell_subset_solid (T := T) b hb hx), ?_⟩
  intro i
  have hi : segment ℝ (a i) (d i) ⊆ solid b :=
    (subset_iUnion (fun i => segment ℝ (a i) (d i)) i).trans hinside
  refine ⟨complex T (segment ℝ (a i) (d i)), complex_mono T hi, ?_⟩
  apply space_eq_of_cells (T := T) (V := segment ℝ (a i) (d i))
    (((finite_range (b : Fin 4 → R3)).isCompact_convexHull ℝ).isBounded.subset hi)
  intro x hx
  rw [← convexHull_pair] at hx ⊢
  exact cell_subset_face (T := T) (c i) (hcoord i) (hc i) hx

/-- The union of the prescribed closed segments forms an edge subcomplex. -/
theorem segment_triangulation {ι : Type*} [Fintype ι] (b : AffineBasis (Fin 4) ℝ R3)
    (a d : ι → R3) (hinside : (⋃ i, segment ℝ (a i) (d i)) ⊆ solid b) :
    ∃ K L : SimplicialComplex ℝ R3, K.faces.Finite ∧ K.space = solid b ∧ L ≤ K ∧
      L.space = (⋃ i, segment ℝ (a i) (d i)) ∧ ∀ s ∈ L.faces, s.card ≤ 2 := by
  classical
  obtain ⟨K, hfin, hK, hseg⟩ := segmentwise_triangulation b a d hinside
  choose E hEK hE using hseg
  let L : SimplicialComplex ℝ R3 := {
    faces := {s | ∃ i, s ∈ (E i).faces}
    isRelLowerSet_faces := fun s ⟨i, hs⟩ => ⟨(E i).nonempty_of_mem_faces hs,
      fun u hus hu => ⟨i, (E i).down_closed hs hus hu⟩⟩
    indep := fun ⟨i, hs⟩ => (E i).indep hs
    inter_subset_convexHull := fun ⟨i, hs⟩ ⟨j, ht⟩ =>
      K.inter_subset_convexHull (hEK i hs) (hEK j ht) }
  refine ⟨K, L, hfin, hK, fun _ ⟨i, hs⟩ => hEK i hs, ?_, ?_⟩
  · ext x
    simp only [SimplicialComplex.mem_space_iff, mem_iUnion, ← hE]
    exact ⟨fun ⟨s, ⟨i, hs⟩, hx⟩ => ⟨i, s, hs, hx⟩, fun ⟨i, s, hs, hx⟩ => ⟨s, ⟨i, hs⟩, hx⟩⟩
  · rintro s ⟨i, hs⟩
    let p : Finset R3 := {a i, d i}
    have hsub : (s : Set R3) ⊆ affineSpan ℝ (p : Set R3) := by
      have hcar := (E i).convexHull_subset_space hs
      rw [hE i, ← convexHull_pair] at hcar
      exact (subset_convexHull ℝ _).trans (hcar.trans (by simpa [p] using
        (convexHull_subset_affineSpan (𝕜 := ℝ) ({a i, d i} : Set R3))))
    exact (((E i).indep hs).card_le_card_of_subset_affineSpan hsub).trans
      ((Finset.card_insert_le ..).trans (by simp))

theorem polygon_triangulation (b : AffineBasis (Fin 4) ℝ R3) (P : PLKnot)
    (hP : P.image ⊆ interior (solid b)) :
    ∃ K L : SimplicialComplex ℝ R3, K.faces.Finite ∧ K.space = solid b ∧ L ≤ K ∧
      (∀ s ∈ L.faces, s.card ≤ 2) ∧ L.space = P.image := by
  rw [image_eq_union_segments] at hP ⊢
  obtain ⟨K, L, hK, hD, hL, hC, hdim⟩ := segment_triangulation b _ _ (hP.trans interior_subset)
  exact ⟨K, L, hK, hD, hL, hdim, hC⟩

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair
