-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/OneManifoldBoundary.lean, DifferentialGeometry/Topology/PiecewiseLinear/PreimageBoundary.lean, DifferentialGeometry/Topology/PiecewiseLinear/PreimageBoundaryRelative.lean, DifferentialGeometry/Topology/PiecewiseLinear/BoundaryCrossingObstruction.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Submission.DG.Topology.PiecewiseLinear.SingularGeneralPosition
import Submission.DG.Topology.SimplicialComplex.EdgeGraph
import Mathlib.Topology.MetricSpace.Thickening

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/OneManifoldBoundary.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem IsCombinatorialManifoldWithBoundary.mem_boundaryComplex_one_space_iff_degree_eq_one
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 1 K) (v : K.vertices) :
    (v : E) ∈ (boundaryComplex 1 K).space ↔
      ((SimplicialComplex.edgeGraph K).neighborSet v).ncard = 1 := by
  rw [mem_boundaryComplex_one_space_iff K (fun s hs => hK.card_le K hs),
    SimplicialComplex.ncard_neighborSet_edgeGraph, Set.ncard_eq_one]
  exact and_iff_right v.property

open Classical in
theorem IsCombinatorialManifoldWithBoundary.even_ncard_boundaryComplex_one_space
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 1 K) :
    Even (boundaryComplex 1 K).space.ncard := by
  let _ : Finite K.vertices := (SimplicialComplex.finite_vertices K).to_subtype
  let _ : Fintype K.vertices := Fintype.ofFinite _
  let G := SimplicialComplex.edgeGraph K
  have hdegree (v : K.vertices) : (G.neighborSet v).ncard = 1 ∨
      (G.neighborSet v).ncard = 2 := by
    rw [SimplicialComplex.ncard_neighborSet_edgeGraph]
    rcases (isCombinatorialManifoldWithBoundary_one_iff K).mp hK |>.2 v v.property with h | h
    · exact Or.inl (Set.ncard_eq_one.mpr h)
    · exact Or.inr (Set.ncard_eq_two.mpr h)
  have hodd (v : K.vertices) : Odd (G.degree v) ↔
      (v : E) ∈ (boundaryComplex 1 K).space := by
    rw [hK.mem_boundaryComplex_one_space_iff_degree_eq_one K,
      ← G.card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard]
    rcases hdegree v with h | h <;> rw [h] <;> decide
  have himage : ((↑) : K.vertices → E) '' {v | Odd (G.degree v)} =
      (boundaryComplex 1 K).space := by
    ext x
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact (hodd v).mp hv
    · intro hx
      have hxv : x ∈ K.vertices :=
        ((mem_boundaryComplex_one_space_iff K (fun s hs => hK.card_le K hs)).mp hx).1
      exact ⟨⟨x, hxv⟩, (hodd ⟨x, hxv⟩).mpr hx, rfl⟩
  rw [← himage, Set.ncard_image_of_injective _ Subtype.val_injective]
  simpa only [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred] using
      G.even_card_odd_degree_vertices

open Classical in
theorem IsCombinatorialManifoldWithBoundary.boundaryComplex_one_space_ne_singleton
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 1 K) (x : E) :
    (boundaryComplex 1 K).space ≠ {x} := by
  intro h
  have heven := hK.even_ncard_boundaryComplex_one_space K
  rw [h, Set.ncard_singleton] at heven
  exact (by decide : ¬Even (1 : ℕ)) heven

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/OneManifoldBoundary.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/PreimageBoundary.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

open Classical in
private theorem singleton_mem_preimage_faces_of_mem_boundary
    (K : Geometry.SimplicialComplex ℝ E) (L : Geometry.SimplicialComplex ℝ F)
    (G : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite L.faces]
    (φ : E → F) {m n : ℕ} (hK : IsCombinatorialManifoldWithBoundary (m + 1) K)
    (hL : IsCombinatorialManifold (n + 1) L) (hdim : Module.finrank ℝ F = m + n + 1)
    (hcarrier : ∀ u ∈ G.faces, ∃ s ∈ K.faces, ∃ t ∈ L.faces,
      convexHull ℝ (u : Set E) ⊆ convexHull ℝ (s : Set E) ∩
        simplicialMap K φ ⁻¹' convexHull ℝ (t : Set F))
    (hind : ∀ s ∈ K.faces, AffineIndependent ℝ (fun v : s => φ v))
    (htrans : ∀ s ∈ K.faces, ∀ t ∈ L.faces,
      (convexHull ℝ (s.image φ : Set F) ∩ convexHull ℝ (t : Set F)).Nonempty →
        vectorSpan ℝ (s.image φ : Set F) ⊔ vectorSpan ℝ (t : Set F) = ⊤)
    {x : E} (hx : x ∈ G.space) (hxB : x ∈ (boundaryComplex (m + 1) K).space) :
    {x} ∈ G.faces := by
  obtain ⟨u, hu, hxu⟩ := exists_face_mem_openSimplex G hx
  obtain ⟨s, hs, t, ht, hsub⟩ := hcarrier u hu
  obtain ⟨b, hb, hxb⟩ := (boundaryComplex (m + 1) K).mem_space_iff.mp hxB
  have hbK := boundaryComplex_faces_subset (m + 1) K hb
  have hxc := openSimplex_subset_convexHull u hxu
  have hxw : x ∈ convexHull ℝ ((s ∩ b : Finset E) : Set E) := by
    simpa only [Finset.coe_inter] using K.inter_subset_convexHull hs hbK ⟨(hsub hxc).1, hxb⟩
  have hwne : (s ∩ b).Nonempty := by
    by_contra h
    have hempty := Finset.not_nonempty_iff_eq_empty.mp h
    simp only [hempty, Finset.coe_empty, convexHull_empty, Set.mem_empty_iff_false] at hxw
  have hw := K.down_closed hs Finset.inter_subset_left hwne
  have huw : (u : Set E) ⊆ convexHull ℝ ((s ∩ b : Finset E) : Set E) :=
    subset_convexHull_of_mem_openSimplex (K.indep hs) Finset.inter_subset_left
      (fun z hz => (hsub (subset_convexHull ℝ _ hz)).1) hxu hxw
  have hbound := card_add_finrank_le_of_preimage_transverse_faces K L φ hw ht
    (G.indep hu) (G.nonempty_of_mem_faces hu) (hind _ hw)
    (fun z hz => ⟨huw hz, (hsub (subset_convexHull ℝ _ hz)).2⟩)
    (htrans _ hw _ ht ⟨simplicialMap K φ x,
      simplicialMap_mem_convexHull_image K φ hw hxw, (hsub hxc).2⟩)
  have hbcard := ((hK.mem_boundaryComplex_faces_iff K).mp hb).2.1
  have hwcard := Finset.card_le_card (Finset.inter_subset_right (s₁ := s) (s₂ := b))
  have htcard := hL.card_le L ht
  have hup := Finset.card_pos.mpr (G.nonempty_of_mem_faces hu)
  have hucard : u.card = 1 := by omega
  obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hucard
  have hxv : x = v := by
    simpa only [Finset.coe_singleton, convexHull_singleton, Set.mem_singleton_iff] using hxc
  rwa [hxv]

open Classical in
theorem boundaryComplex_space_preimage_of_transverse_faces
    (K : Geometry.SimplicialComplex ℝ E) (L : Geometry.SimplicialComplex ℝ F)
    (G : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite L.faces] [Finite G.faces]
    (φ : E → F) {m n : ℕ} (hK : IsCombinatorialManifoldWithBoundary (m + 1) K)
    (hL : IsCombinatorialManifold (n + 1) L) (hdim : Module.finrank ℝ F = m + n + 1)
    (hspace : G.space = K.space ∩ simplicialMap K φ ⁻¹' L.space)
    (hcarrier : ∀ u ∈ G.faces, ∃ s ∈ K.faces, ∃ t ∈ L.faces,
      convexHull ℝ (u : Set E) ⊆ convexHull ℝ (s : Set E) ∩
        simplicialMap K φ ⁻¹' convexHull ℝ (t : Set F))
    (hind : ∀ s ∈ K.faces, AffineIndependent ℝ (fun v : s => φ v))
    (htrans : ∀ s ∈ K.faces, ∀ t ∈ L.faces,
      (convexHull ℝ (s.image φ : Set F) ∩ convexHull ℝ (t : Set F)).Nonempty →
        vectorSpan ℝ (s.image φ : Set F) ⊔ vectorSpan ℝ (t : Set F) = ⊤) :
    (boundaryComplex 1 G).space = (boundaryComplex (m + 1) K).space ∩
      simplicialMap K φ ⁻¹' L.space := by
  have hG := isCombinatorialManifoldWithBoundary_preimage_of_transverse_faces K L G φ
    hK hL hdim hspace hcarrier hind htrans
  have hcard : ∀ u ∈ G.faces, u.card ≤ 2 := fun u hu => hG.card_le G hu
  have hdegree := fun {x : E} (hx : {x} ∈ G.faces) =>
    neighbors_singleton_or_pair_of_preimage_transverse_faces K L G φ
      hK hL hdim hcard hspace hcarrier hind htrans hx
  ext x
  constructor
  · intro hx
    have hxspace := boundaryComplex_space_subset 1 G hx
    rw [hspace] at hxspace
    obtain ⟨hxv, hs⟩ := (mem_boundaryComplex_one_space_iff G hcard).mp hx
    refine ⟨?_, hxspace.2⟩
    rcases hdegree hxv with ⟨hxb, _⟩ | ⟨_, hp⟩
    · exact hxb
    · have h1 := Set.ncard_eq_one.mpr hs
      have h2 := Set.ncard_eq_two.mpr hp
      omega
  · rintro ⟨hxB, hxL⟩
    have hxG : x ∈ G.space := hspace.symm ▸
      ⟨boundaryComplex_space_subset (m + 1) K hxB, hxL⟩
    have hxv := singleton_mem_preimage_faces_of_mem_boundary K L G φ hK hL hdim
      hcarrier hind htrans hxG hxB
    apply (mem_boundaryComplex_one_space_iff G hcard).mpr
    refine ⟨hxv, ?_⟩
    rcases hdegree hxv with ⟨_, hs⟩ | ⟨hxb, _⟩
    · exact hs
    · exact (hxb hxB).elim

open Classical in
theorem even_ncard_boundary_preimage_of_transverse_faces
    (K : Geometry.SimplicialComplex ℝ E) (L : Geometry.SimplicialComplex ℝ F)
    [Finite K.faces] [Finite L.faces] (φ : E → F) {m n : ℕ}
    (hK : IsCombinatorialManifoldWithBoundary (m + 1) K)
    (hL : IsCombinatorialManifold (n + 1) L) (hdim : Module.finrank ℝ F = m + n + 1)
    (hind : ∀ s ∈ K.faces, AffineIndependent ℝ (fun v : s => φ v))
    (htrans : ∀ s ∈ K.faces, ∀ t ∈ L.faces,
      (convexHull ℝ (s.image φ : Set F) ∩ convexHull ℝ (t : Set F)).Nonempty →
        vectorSpan ℝ (s.image φ : Set F) ⊔ vectorSpan ℝ (t : Set F) = ⊤) :
    Even ((boundaryComplex (m + 1) K).space ∩ simplicialMap K φ ⁻¹' L.space).ncard := by
  obtain ⟨G, hfinite, hspace, hcarrier⟩ := exists_triangulation_preimage_of_transverse_faces
    K L φ hind htrans
  let _ : Finite G.faces := hfinite.to_subtype
  have hcar : ∀ u ∈ G.faces, ∃ s ∈ K.faces, ∃ t ∈ L.faces,
      convexHull ℝ (u : Set E) ⊆ convexHull ℝ (s : Set E) ∩
        simplicialMap K φ ⁻¹' convexHull ℝ (t : Set F) := by
    intro u hu
    obtain ⟨s, hs, t, ht, hsub, _⟩ := hcarrier u hu
    exact ⟨s, hs, t, ht, hsub⟩
  have hG := isCombinatorialManifoldWithBoundary_preimage_of_transverse_faces K L G φ
    hK hL hdim hspace hcar hind htrans
  rw [← boundaryComplex_space_preimage_of_transverse_faces K L G φ hK hL hdim
    hspace hcar hind htrans]
  exact hG.even_ncard_boundaryComplex_one_space G

open Classical in
theorem even_ncard_boundary_preimage_of_transverse_boundary
    (K : Geometry.SimplicialComplex ℝ E) (L : Geometry.SimplicialComplex ℝ F)
    [Finite K.faces] [Finite L.faces] (φ : E → F) {m n : ℕ}
    (hK : IsCombinatorialManifoldWithBoundary (m + 1) K)
    (hL : IsCombinatorialManifold (n + 1) L) (hdim : Module.finrank ℝ F = m + n + 1)
    (hB : ∀ s ∈ (boundaryComplex (m + 1) K).faces,
      AffineIndependent ℝ (fun v : s => φ v) ∧
        ∀ t ∈ L.faces,
          (convexHull ℝ (s.image φ : Set F) ∩ convexHull ℝ (t : Set F)).Nonempty →
            vectorSpan ℝ (s.image φ : Set F) ⊔ vectorSpan ℝ (t : Set F) = ⊤) :
    Even ((boundaryComplex (m + 1) K).space ∩ simplicialMap K φ ⁻¹' L.space).ncard := by
  obtain ⟨R, ψ, G, hR, hfinite, _, _, _, hfix, hgood, _⟩ :=
    exists_small_simplicialMap_preimage_manifold_relative K (boundaryComplex (m + 1) K) L
      (boundaryComplex_faces_subset (m + 1) K) hK hL hdim φ hB (by norm_num : (0 : ℝ) < 1)
  let _ : Finite R.faces := hfinite.to_subtype
  have heven := even_ncard_boundary_preimage_of_transverse_faces R L ψ
    (hK.of_isSubdivision hR) hL hdim (fun s hs => (hgood s hs).1)
    (fun s hs => (hgood s hs).2.2)
  have hboundary := boundaryComplex_space_of_isSubdivision K R hK hR
  rw [hboundary] at heven
  have heq : (boundaryComplex (m + 1) K).space ∩ simplicialMap R ψ ⁻¹' L.space =
      (boundaryComplex (m + 1) K).space ∩ simplicialMap K φ ⁻¹' L.space := by
    ext x
    constructor
    · rintro ⟨hx, hfx⟩
      exact ⟨hx, by simpa only [Set.mem_preimage, hfix hx] using hfx⟩
    · rintro ⟨hx, hfx⟩
      exact ⟨hx, by simpa only [Set.mem_preimage, hfix hx] using hfx⟩
  rwa [heq] at heven
end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/PreimageBoundary.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/PreimageBoundaryRelative.lean ======
section


open Set Metric

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

open Classical in
theorem even_ncard_boundary_preimage_of_transverse_subcomplex
    (K B : Geometry.SimplicialComplex ℝ E) (L : Geometry.SimplicialComplex ℝ F)
    [Finite K.faces] [Finite L.faces] (hBK : B.faces ⊆ K.faces) (φ : E → F) {m n : ℕ}
    (hK : IsCombinatorialManifoldWithBoundary (m + 1) K)
    (hL : IsCombinatorialManifold (n + 1) L) (hdim : Module.finrank ℝ F = m + n + 1)
    (hB : ∀ s ∈ B.faces, AffineIndependent ℝ (fun v : s => φ v) ∧
      ∀ t ∈ L.faces,
        (convexHull ℝ (s.image φ : Set F) ∩ convexHull ℝ (t : Set F)).Nonempty →
          vectorSpan ℝ (s.image φ : Set F) ⊔ vectorSpan ℝ (t : Set F) = ⊤)
    (hout : ∀ s ∈ (boundaryComplex (m + 1) K).faces, s ∉ B.faces →
      MapsTo (simplicialMap K φ) (convexHull ℝ (s : Set E)) L.spaceᶜ) :
    Even ((boundaryComplex (m + 1) K).space ∩ simplicialMap K φ ⁻¹' L.space).ncard := by
  let J := (boundaryComplex (m + 1) K).faces \ B.faces
  let Q := ⋃ s ∈ J, convexHull ℝ (s : Set E)
  have hJ : J.Finite := (Set.toFinite K.faces).subset fun s hs =>
    boundaryComplex_faces_subset (m + 1) K hs.1
  have hQ : IsCompact Q := hJ.isCompact_biUnion fun s _ => s.finite_toSet.isCompact_convexHull ℝ
  have hQK : Q ⊆ K.space := by
    intro x hx
    obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.mp hx
    exact K.convexHull_subset_space (boundaryComplex_faces_subset (m + 1) K hs.1) hxs
  have hQout : MapsTo (simplicialMap K φ) Q L.spaceᶜ := by
    intro x hx
    obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.mp hx
    exact hout s hs.1 hs.2 hxs
  have himage : IsCompact (simplicialMap K φ '' Q) :=
    hQ.image_of_continuousOn ((isPiecewiseAffineOn_simplicialMap K φ).continuousOn.mono hQK)
  obtain ⟨ε, hε, hthick⟩ := himage.exists_thickening_subset_open
    (isPolyhedron_space L).isClosed.isOpen_compl hQout.image_subset
  obtain ⟨R, ψ, G, hR, hfinite, _, _, hclose, hfix, hgood, _⟩ :=
    exists_small_simplicialMap_preimage_manifold_relative K B L hBK hK hL hdim φ hB hε
  let _ : Finite R.faces := hfinite.to_subtype
  have hnewout : MapsTo (simplicialMap R ψ) Q L.spaceᶜ := by
    intro x hx
    exact hthick (mem_thickening_iff.mpr ⟨simplicialMap K φ x, ⟨x, hx, rfl⟩,
      hclose x (hQK hx)⟩)
  have hcover : ∀ x ∈ (boundaryComplex (m + 1) K).space, x ∈ B.space ∨ x ∈ Q := by
    intro x hx
    obtain ⟨s, hs, hxs⟩ := (boundaryComplex (m + 1) K).mem_space_iff.mp hx
    by_cases hsB : s ∈ B.faces
    · exact Or.inl (B.convexHull_subset_space hsB hxs)
    · exact Or.inr (mem_iUnion₂.mpr ⟨s, ⟨hs, hsB⟩, hxs⟩)
  have heq : (boundaryComplex (m + 1) K).space ∩ simplicialMap R ψ ⁻¹' L.space =
      (boundaryComplex (m + 1) K).space ∩ simplicialMap K φ ⁻¹' L.space := by
    ext x
    constructor
    · rintro ⟨hx, hxL⟩
      rcases hcover x hx with hxB | hxQ
      · exact ⟨hx, by simpa only [mem_preimage, hfix hxB] using hxL⟩
      · exact (hnewout hxQ hxL).elim
    · rintro ⟨hx, hxL⟩
      rcases hcover x hx with hxB | hxQ
      · exact ⟨hx, by simpa only [mem_preimage, hfix hxB] using hxL⟩
      · exact (hQout hxQ hxL).elim
  have heven := even_ncard_boundary_preimage_of_transverse_faces R L ψ
    (hK.of_isSubdivision hR) hL hdim (fun s hs => (hgood s hs).1)
    (fun s hs => (hgood s hs).2.2)
  rwa [boundaryComplex_space_of_isSubdivision K R hK hR, heq] at heven

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/PreimageBoundaryRelative.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/BoundaryCrossingObstruction.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

open Classical in
theorem boundary_preimage_ne_singleton_of_transverse_facet
    (K : Geometry.SimplicialComplex ℝ E) (L : Geometry.SimplicialComplex ℝ F)
    [Finite K.faces] [Finite L.faces] (φ : E → F) {m n : ℕ}
    (hK : IsCombinatorialManifoldWithBoundary (m + 1) K)
    (hL : IsCombinatorialManifold (n + 1) L) (hdim : Module.finrank ℝ F = m + n + 1)
    {s : Finset E} (hs : s ∈ (boundaryComplex (m + 1) K).faces) (hcard : s.card = m + 1)
    {z : E} (hz : z ∈ openSimplex s) (hind : AffineIndependent ℝ (fun v : s => φ v))
    (htrans : ∀ t ∈ L.faces,
      (convexHull ℝ (s.image φ : Set F) ∩ convexHull ℝ (t : Set F)).Nonempty →
        vectorSpan ℝ (s.image φ : Set F) ⊔ vectorSpan ℝ (t : Set F) = ⊤) :
    (boundaryComplex (m + 1) K).space ∩ simplicialMap K φ ⁻¹' L.space ≠ {z} := by
  intro htrace
  have hsK := boundaryComplex_faces_subset (m + 1) K hs
  let B := simplexComplex s (K.indep hsK)
  have hBd : B.faces ⊆ (boundaryComplex (m + 1) K).faces := fun u hu =>
    (boundaryComplex (m + 1) K).down_closed hs hu.2 hu.1
  have hBK : B.faces ⊆ K.faces := hBd.trans (boundaryComplex_faces_subset (m + 1) K)
  have hgood : ∀ u ∈ B.faces, AffineIndependent ℝ (fun v : u => φ v) ∧
      ∀ t ∈ L.faces,
        (convexHull ℝ (u.image φ : Set F) ∩ convexHull ℝ (t : Set F)).Nonempty →
          vectorSpan ℝ (u.image φ : Set F) ⊔ vectorSpan ℝ (t : Set F) = ⊤ := by
    intro u hu
    have hdata := (affineIndependent_image_iff s φ).mp hind
    have huinj : InjOn φ (u : Set E) := hdata.1.mono (Finset.coe_subset.mpr hu.2)
    refine ⟨(affineIndependent_image_iff u φ).mpr ⟨huinj,
      affineIndependent_of_subset hdata.2 (Finset.image_mono φ hu.2)⟩, ?_⟩
    intro t ht hinter
    obtain ⟨y, hyu, hyt⟩ := hinter
    rw [← image_convexHull_simplicialMap K φ (hBK hu) huinj] at hyu
    obtain ⟨w, hwu, hw⟩ := hyu
    have hwz : w = z := htrace.subset
      ⟨(boundaryComplex (m + 1) K).convexHull_subset_space (hBd hu) hwu,
        by change simplicialMap K φ w ∈ L.space; rw [hw]; exact L.convexHull_subset_space ht hyt⟩
    have hsu : s ⊆ u := face_subset_of_mem_openSimplex_of_mem_convexHull K hsK (hBK hu)
      hz (hwz ▸ hwu)
    have hueq : u = s := Finset.Subset.antisymm hu.2 hsu
    subst u
    exact htrans t ht ⟨y, by rw [← hw]; exact simplicialMap_mem_convexHull_image K φ hsK hwu, hyt⟩
  have hout : ∀ u ∈ (boundaryComplex (m + 1) K).faces, u ∉ B.faces →
      MapsTo (simplicialMap K φ) (convexHull ℝ (u : Set E)) L.spaceᶜ := by
    intro u hu huB w hw hwL
    have hwz : w = z := htrace.subset
      ⟨(boundaryComplex (m + 1) K).convexHull_subset_space hu hw, hwL⟩
    have hsu : s ⊆ u := face_subset_of_mem_openSimplex_of_mem_convexHull K hsK
      (boundaryComplex_faces_subset (m + 1) K hu) hz (hwz ▸ hw)
    obtain ⟨w, _, huw, hwcard, _⟩ := hu.2
    have hucard := (Finset.card_le_card huw).trans hwcard
    have hueq : u = s := (Finset.eq_of_subset_of_card_le hsu (by omega)).symm
    exact huB (hueq.symm ▸ show s ∈ B.faces from ⟨K.nonempty_of_mem_faces hsK, Finset.Subset.refl
        s⟩)
  have heven := even_ncard_boundary_preimage_of_transverse_subcomplex K B L hBK φ
    hK hL hdim hgood hout
  rw [htrace, Set.ncard_singleton] at heven
  exact (by decide : ¬Even (1 : ℕ)) heven

open Classical in
theorem boundary_preimage_ne_singleton_of_transverse_openSimplex
    (K : Geometry.SimplicialComplex ℝ E) (L : Geometry.SimplicialComplex ℝ F)
    [Finite K.faces] [Finite L.faces] (φ : E → F) {m n : ℕ}
    (hK : IsCombinatorialManifoldWithBoundary (m + 1) K)
    (hL : IsCombinatorialManifold (n + 1) L) (hdim : Module.finrank ℝ F = m + n + 1)
    {s : Finset E} (hs : s ∈ (boundaryComplex (m + 1) K).faces) (hscard : s.card = m + 1)
    {t : Finset F} (ht : t ∈ L.faces) (htcard : t.card = n + 2)
    {z : E} (hz : z ∈ openSimplex s) (hφz : simplicialMap K φ z ∈ openSimplex t)
    (hind : AffineIndependent ℝ (fun v : s => φ v))
    (hspan : vectorSpan ℝ (s.image φ : Set F) ⊔ vectorSpan ℝ (t : Set F) = ⊤) :
    (boundaryComplex (m + 1) K).space ∩ simplicialMap K φ ⁻¹' L.space ≠ {z} := by
  intro htrace
  apply boundary_preimage_ne_singleton_of_transverse_facet K L φ hK hL hdim hs hscard hz hind
    (fun u hu hinter => ?_) htrace
  obtain ⟨y, hys, hyu⟩ := hinter
  rw [← image_convexHull_simplicialMap K φ (boundaryComplex_faces_subset (m + 1) K hs)
    ((affineIndependent_image_iff s φ).mp hind).1] at hys
  obtain ⟨w, hws, hw⟩ := hys
  have hwz : w = z := htrace.subset
    ⟨(boundaryComplex (m + 1) K).convexHull_subset_space hs hws,
      by change simplicialMap K φ w ∈ L.space; rw [hw]; exact L.convexHull_subset_space hu hyu⟩
  have hzu : simplicialMap K φ z ∈ convexHull ℝ (u : Set F) := by
    rw [← hwz, hw]
    exact hyu
  have htu := face_subset_of_mem_openSimplex_of_mem_convexHull L ht hu hφz hzu
  have hucard := hL.card_le L hu
  have hut : u = t := (Finset.eq_of_subset_of_card_le htu (by omega)).symm
  simpa only [hut] using hspan

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/BoundaryCrossingObstruction.lean ======
