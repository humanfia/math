-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/RelativeSimplexRefinement.lean, DifferentialGeometry/Topology/PiecewiseLinear/RelativeSimplexTriangulation.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Normed.Module.Convex
import Submission.DG.Topology.PiecewiseLinear.RelativeDerivedNeighborhood
import Submission.DG.Topology.PiecewiseLinear.Gluing
import Submission.DG.Topology.PiecewiseLinear.RelativeSubdivision
import Submission.DG.Topology.PiecewiseLinear.ManifoldSubcomplexBoundary
import Submission.DG.Topology.PiecewiseLinear.DerivedNeighborhoodManifold
import Submission.DG.Topology.PiecewiseLinear.DerivedNeighborhoodRetraction

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/RelativeSimplexRefinement.lean ======
section


open Set Topology Metric

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Classical in
private theorem exists_relative_centers
    (K A : Geometry.SimplicialComplex ℝ E) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : Finset E → E, ∀ s ∈ K.faces, c s ∈ openSimplex s ∧
      ((s.filter (· ∈ A.vertices)).Nonempty →
        c s ∈ cthickening ε (convexHull ℝ ((s.filter (· ∈ A.vertices) : Finset E) : Set E))) := by
  have hex (s : Finset E) : ∃ p : E, s ∈ K.faces → p ∈ openSimplex s ∧
      ((s.filter (· ∈ A.vertices)).Nonempty →
        p ∈ cthickening ε (convexHull ℝ ((s.filter (· ∈ A.vertices) : Finset E) : Set E))) := by
    by_cases hs : s ∈ K.faces
    · by_cases hne : (s.filter (· ∈ A.vertices)).Nonempty
      · let t := s.filter (· ∈ A.vertices)
        let z := t.centroid ℝ id
        have hz : z ∈ convexHull ℝ (t : Set E) := t.centroid_mem_convexHull hne
        have hzcl : z ∈ closure (openSimplex s) :=
          convexHull_subset_closure_openSimplex (K.nonempty_of_mem_faces hs)
            (convexHull_mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)) hz)
        obtain ⟨p, hp, hdist⟩ := Metric.mem_closure_iff.mp hzcl ε hε
        exact ⟨p, fun _ => ⟨hp, fun _ =>
          mem_cthickening_of_dist_le p z ε _ hz (by simpa only [dist_comm] using hdist.le)⟩⟩
      · exact ⟨s.centroid ℝ id, fun _ =>
          ⟨centroid_mem_openSimplex_of_mem_faces K s hs, fun h => (hne h).elim⟩⟩
    · exact ⟨0, fun h => (hs h).elim⟩
  choose c hc using hex
  exact ⟨c, hc⟩

open Classical in
private theorem exists_refinement_small_star_of_full
    (K A : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (hA : A.faces ⊆ K.faces)
    (hfull : ∀ s ∈ K.faces, (∀ v ∈ s, v ∈ A.vertices) → s ∈ A.faces)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R : Geometry.SimplicialComplex ℝ E, IsSubdivision R K ∧ R.faces.Finite ∧
      A.faces ⊆ R.faces ∧ (regularNeighborhoodIn R A.space).space ⊆ cthickening ε A.space := by
  let _ : Finite A.faces := ((Set.toFinite K.faces).subset hA).to_subtype
  obtain ⟨c, hc⟩ := exists_relative_centers K A hε
  have hcopen : ∀ s ∈ K.faces, c s ∈ openSimplex s := fun s hs => (hc s hs).1
  let R := relDerived hA (IsSubdivision.refl A) hcopen
  have hAR : A.faces ⊆ R.faces := faces_subset_relDerived hA (IsSubdivision.refl A) hcopen
  have hvertex {s : Finset E} (hs : s ∈ K.faces) {v : E} (hvA : v ∈ A.vertices)
      (hv : v ∈ convexHull ℝ (s : Set E)) : v ∈ s :=
    Finset.singleton_subset_iff.mp
      (face_subset_of_mem_openSimplex_of_mem_convexHull K (hA hvA) hs
        (mem_openSimplex_singleton v) hv)
  refine ⟨R, relDerived_isSubdivision hA (IsSubdivision.refl A) hcopen,
    relDerived_faces_finite hA (IsSubdivision.refl A) hcopen, hAR, ?_⟩
  intro x hx
  obtain ⟨u, ⟨hu, t, ht, hut, y, hyt, hyA⟩, hxu⟩ :=
    (regularNeighborhoodIn R A.space).mem_space_iff.mp hx
  have hxt := convexHull_mono (Finset.coe_subset.mpr hut) hxu
  obtain ⟨τ, d, hrel, rfl⟩ := (mem_relDerived_faces_iff hA (IsSubdivision.refl A) hcopen).mp ht
  obtain ⟨q, hq, hyq⟩ := A.mem_space_iff.mp hyA
  have hyinter : y ∈ convexHull ℝ (((τ ∪ d.image c) ∩ q : Finset E) : Set E) := by
    rw [Finset.coe_inter]
    exact R.inter_subset_convexHull ht (hAR hq) ⟨hyt, hyq⟩
  obtain ⟨v, hv⟩ := nonempty_of_mem_convexHull hyinter
  have hvq := (Finset.mem_inter.mp hv).2
  have hvA : v ∈ A.vertices :=
    A.down_closed hq (Finset.singleton_subset_iff.mpr hvq) (Finset.singleton_nonempty v)
  have hvτ : v ∈ τ := by
    rcases Finset.mem_union.mp (Finset.mem_inter.mp hv).1 with hvτ | hvc
    · exact hvτ
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hvc
      exact (c_notMem_space hA hcopen (hrel.flag.mem_faces hs) (hrel.notMem s hs)
        (A.vertices_subset_space hvA)).elim
  have hτ : τ ∈ A.faces := hrel.base.resolve_left (Finset.nonempty_iff_ne_empty.mp ⟨v, hvτ⟩)
  have hτvertex : ∀ w ∈ τ, w ∈ A.vertices := fun w hw =>
    A.down_closed hτ (Finset.singleton_subset_iff.mpr hw) (Finset.singleton_nonempty w)
  rcases d.eq_empty_or_nonempty with hd | hd
  · have hxτ : x ∈ convexHull ℝ (τ : Set E) := by
      simpa only [hd, Finset.image_empty, Finset.union_empty] using hxt
    exact self_subset_cthickening A.space (A.convexHull_subset_space hτ hxτ)
  · obtain ⟨s, hs, htop⟩ := hrel.flag.exists_top hd
    have hsK := hrel.flag.mem_faces hs
    let w := s.filter (· ∈ A.vertices)
    have hτw : τ ⊆ w := by
      intro z hz
      exact Finset.mem_filter.mpr
        ⟨hvertex hsK (hτvertex z hz) (hrel.subset s hs hz), hτvertex z hz⟩
    have hwne : w.Nonempty := ⟨v, hτw hvτ⟩
    have hwK : w ∈ K.faces := K.down_closed hsK (Finset.filter_subset _ _) hwne
    have hwA : w ∈ A.faces := hfull w hwK (fun z hz => (Finset.mem_filter.mp hz).2)
    have hpts : ((τ ∪ d.image c : Finset E) : Set E) ⊆
        cthickening ε (convexHull ℝ (w : Set E)) := by
      intro z hz
      rcases Finset.mem_union.mp hz with hzτ | hzc
      · exact self_subset_cthickening _ (subset_convexHull ℝ _ (hτw hzτ))
      · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hzc
        have hrK := hrel.flag.mem_faces hr
        have hrne : (r.filter (· ∈ A.vertices)).Nonempty :=
          ⟨v, Finset.mem_filter.mpr ⟨hvertex hrK hvA (hrel.subset r hr hvτ), hvA⟩⟩
        have hfilter : r.filter (· ∈ A.vertices) ⊆ w := by
          intro z hz
          exact Finset.mem_filter.mpr
            ⟨htop r hr (Finset.mem_filter.mp hz).1, (Finset.mem_filter.mp hz).2⟩
        exact cthickening_subset_of_subset ε (convexHull_mono (Finset.coe_subset.mpr hfilter))
          ((hc r hrK).2 hrne)
    exact cthickening_subset_of_subset ε (A.convexHull_subset_space hwA)
      (convexHull_min hpts ((convex_convexHull ℝ (w : Set E)).cthickening ε) hxt)

open Classical in
theorem exists_isSubdivision_regularNeighborhoodIn_subset_cthickening
    (K A : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (hA : A.faces ⊆ K.faces)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R : Geometry.SimplicialComplex ℝ E, IsSubdivision R K ∧ R.faces.Finite ∧
      A.faces ⊆ R.faces ∧ (regularNeighborhoodIn R A.space).space ⊆ cthickening ε A.space := by
  let _ : Finite A.faces := ((Set.toFinite K.faces).subset hA).to_subtype
  let B := relativeBarycentricSubdivision hA
  let _ : Finite B.faces := (relativeBarycentricSubdivision_faces_finite hA).to_subtype
  have hAB : A.faces ⊆ B.faces := faces_subset_relativeBarycentricSubdivision hA
  have hfull : ∀ s ∈ B.faces, (∀ v ∈ s, v ∈ A.vertices) → s ∈ A.faces :=
    fun _ hs hv => mem_faces_of_mem_relDerived_of_forall_singleton_mem hA
      (IsSubdivision.refl A) (centroid_mem_openSimplex_of_mem_faces K) hs hv
  obtain ⟨R, hR, hfin, hAR, hsmall⟩ := exists_refinement_small_star_of_full B A hAB hfull hε
  exact ⟨R, hR.trans (relativeBarycentricSubdivision_isSubdivision hA), hfin, hAR, hsmall⟩

open Classical in
theorem exists_isSubdivision_regularNeighborhoodIn_subset_of_isOpen [FiniteDimensional ℝ E]
    (K A : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (hA : A.faces ⊆ K.faces)
    {U : Set E} (hU : IsOpen U) (hAU : A.space ⊆ U) :
    ∃ R : Geometry.SimplicialComplex ℝ E, IsSubdivision R K ∧ R.faces.Finite ∧
      A.faces ⊆ R.faces ∧ (regularNeighborhoodIn R A.space).space ⊆ U := by
  let _ : Finite A.faces := ((Set.toFinite K.faces).subset hA).to_subtype
  obtain ⟨ε, hε, hthick⟩ := (isPolyhedron_space A).isCompact.exists_cthickening_subset_open hU hAU
  obtain ⟨R, hR, hfin, hAR, hsmall⟩ :=
    exists_isSubdivision_regularNeighborhoodIn_subset_cthickening K A hA hε
  exact ⟨R, hR, hfin, hAR, hsmall.trans hthick⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/RelativeSimplexRefinement.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/RelativeSimplexTriangulation.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem restrict_closure_sdiff_space_of_restrict_space
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] {Q : Set E}
    (hQ : (restrict K Q).space = Q) :
    (restrict K (closure (K.space \ Q))).space = closure (K.space \ Q) := by
  let C := subcomplexGeneratedBy K (restrict K Q).facesᶜ
  have hC : closure (K.space \ Q) = C.space := by
    rw [← hQ]
    exact closure_space_sdiff_space_eq_subcomplexGeneratedBy K K (restrict K Q)
      Subset.rfl (restrict_faces_subset K Q)
  refine Subset.antisymm (restrict_space_subset K _) ?_
  rw [hC]
  intro x hx
  obtain ⟨s, hs, hxs⟩ := C.mem_space_iff.mp hx
  exact (restrict K C.space).convexHull_subset_space
    ⟨subcomplexGeneratedBy_faces_subset K _ hs, C.convexHull_subset_space hs⟩ hxs

open Classical in
theorem exists_isSubdivision_restrict_space_preserving_subcomplex_of_mem_nhdsWithin
    (K A : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (hA : A.faces ⊆ K.faces)
    {P : Set E} (hP : IsPolyhedron P)
    (hregular : closure (K.space \ closure (K.space \ P)) = P)
    (hnhds : ∀ x ∈ A.space, P ∈ 𝓝[K.space] x) :
    ∃ R : Geometry.SimplicialComplex ℝ E, IsSubdivision R K ∧ R.faces.Finite ∧
      A.faces ⊆ R.faces ∧ (restrict R P).space = P := by
  let Q := closure (K.space \ P)
  have hQ : IsPolyhedron Q := (isPolyhedron_space K).closure_sdiff hP
  have hQK : Q ⊆ K.space := closure_minimal sdiff_subset (isPolyhedron_space K).isClosed
  have hAQ : A.space ⊆ Qᶜ := by
    intro x hx hxQ
    obtain ⟨U, hU, hUP⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (hnhds x hx)
    obtain ⟨y, hyU, hyK, hyP⟩ := mem_closure_iff_nhds.mp hxQ U hU
    exact hyP (hUP ⟨hyU, hyK⟩)
  obtain ⟨R₀, hR₀, hfin₀, hAR₀, hstar⟩ :=
    exists_isSubdivision_regularNeighborhoodIn_subset_of_isOpen K A hA hQ.isClosed.isOpen_compl hAQ
  let _ : Finite R₀.faces := hfin₀.to_subtype
  have hQR₀ : Q ⊆ R₀.space := hR₀.space_eq.symm ▸ hQK
  have hdis : Disjoint (regularNeighborhoodIn R₀ A.space).space Q :=
    Set.disjoint_left.mpr fun _ hx hy => hstar hx hy
  obtain ⟨R, hR, hfinR, hAR, hRQ⟩ :=
    exists_isSubdivision_restrict_space_preserving_subcomplex R₀ A hAR₀ hQ hQR₀ hdis
  let _ : Finite R.faces := hfinR.to_subtype
  have hRK : IsSubdivision R K := hR.trans hR₀
  have heq : closure (R.space \ Q) = P := by rw [hRK.space_eq]; exact hregular
  refine ⟨R, hRK, hfinR, hAR, ?_⟩
  have h := restrict_closure_sdiff_space_of_restrict_space R hRQ
  rwa [heq] at h

open Classical in
theorem IsCombinatorialManifoldWithBoundary.exists_triangulation_derivedNeighborhood
    {n : ℕ} (K A : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary (n + 1) K) (hA : A.faces ⊆ K.faces) :
    ∃ T : Geometry.SimplicialComplex ℝ E, T.faces.Finite ∧ A.faces ⊆ T.faces ∧
      T.space = (PiecewiseLinear.derivedNeighborhood K A).space ∧
      IsCombinatorialManifoldWithBoundary (n + 1) T ∧
      (boundaryComplex (n + 1) T).space =
        (boundaryComplex (n + 1) (PiecewiseLinear.derivedNeighborhood K A)).space := by
  let N := PiecewiseLinear.derivedNeighborhood K A
  let _ : Finite N.faces := (derivedNeighborhood_faces_finite K A).to_subtype
  have hN : IsCombinatorialManifoldWithBoundary (n + 1) N := hK.derivedNeighborhood A
  have hNK : N.space ⊆ K.space := derivedNeighborhood_space_subset K A
  obtain ⟨R, hR, hfinR, hAR, hRN⟩ :=
    exists_isSubdivision_restrict_space_preserving_subcomplex_of_mem_nhdsWithin K A hA
      (isPolyhedron_space N) (hK.closure_sdiff_closure_sdiff_eq K N hN hNK)
      (fun _ hx => derivedNeighborhood_mem_nhdsWithin hA hx)
  let _ : Finite R.faces := hfinR.to_subtype
  let T := restrict R N.space
  have hfinT : T.faces.Finite := restrict_faces_finite R N.space
  let _ : Finite T.faces := hfinT.to_subtype
  have hAT : A.faces ⊆ T.faces := by
    intro s hs
    refine ⟨hAR hs, fun x hx => ?_⟩
    exact mem_of_mem_nhdsWithin (space_mono_of_faces_subset hA (A.convexHull_subset_space hs hx))
      (derivedNeighborhood_mem_nhdsWithin hA (A.convexHull_subset_space hs hx))
  have hid : IsPLHomeomorphOn id N.space T.space := by
    rw [hRN]
    exact (isPolyhedron_space N).isPLHomeomorphOn_id
  refine ⟨T, hfinT, hAT, hRN, hN.of_isPLHomeomorphOn hid, ?_⟩
  simpa only [image_id] using boundaryComplex_space_of_isPLHomeomorphOn N T hN hid

open Classical in
structure DerivedNeighborhoodTriangulation
    (K A : Geometry.SimplicialComplex ℝ E) where
  complex : Geometry.SimplicialComplex ℝ E
  finite_faces : complex.faces.Finite
  faces_subset : A.faces ⊆ complex.faces
  space_eq : complex.space = (derivedNeighborhood K A).space

open Classical in
noncomputable def IsCombinatorialManifoldWithBoundary.derivedNeighborhoodTriangulation
    {n : ℕ} (K A : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary (n + 1) K) (hA : A.faces ⊆ K.faces) :
    DerivedNeighborhoodTriangulation K A := by
  let h := hK.exists_triangulation_derivedNeighborhood K A hA
  exact ⟨h.choose, h.choose_spec.1, h.choose_spec.2.1, h.choose_spec.2.2.1⟩

open Classical in
theorem DerivedNeighborhoodTriangulation.isCombinatorialManifoldWithBoundary
    {n : ℕ} {K A : Geometry.SimplicialComplex ℝ E} [Finite K.faces]
    (T : DerivedNeighborhoodTriangulation K A)
    (hK : IsCombinatorialManifoldWithBoundary (n + 1) K) :
    IsCombinatorialManifoldWithBoundary (n + 1) T.complex := by
  let _ : Finite (derivedNeighborhood K A).faces :=
    (derivedNeighborhood_faces_finite K A).to_subtype
  let _ : Finite T.complex.faces := T.finite_faces.to_subtype
  apply (hK.derivedNeighborhood A).of_isPLHomeomorphOn (f := id)
  rw [T.space_eq]
  exact (isPolyhedron_space (derivedNeighborhood K A)).isPLHomeomorphOn_id

open Classical in
theorem DerivedNeighborhoodTriangulation.boundaryComplex_space
    {n : ℕ} {K A : Geometry.SimplicialComplex ℝ E} [Finite K.faces]
    (T : DerivedNeighborhoodTriangulation K A)
    (hK : IsCombinatorialManifoldWithBoundary (n + 1) K) :
    (boundaryComplex (n + 1) T.complex).space =
      (boundaryComplex (n + 1) (derivedNeighborhood K A)).space := by
  let N := derivedNeighborhood K A
  let _ : Finite N.faces := (derivedNeighborhood_faces_finite K A).to_subtype
  let _ : Finite T.complex.faces := T.finite_faces.to_subtype
  have hid : IsPLHomeomorphOn id N.space T.complex.space := by
    rw [T.space_eq]
    exact (isPolyhedron_space N).isPLHomeomorphOn_id
  simpa only [image_id] using boundaryComplex_space_of_isPLHomeomorphOn N T.complex
    (hK.derivedNeighborhood A) hid

open Classical in
noncomputable def DerivedNeighborhoodTriangulation.strongDeformationRetract
    {K A : Geometry.SimplicialComplex ℝ E} [Finite K.faces]
    (T : DerivedNeighborhoodTriangulation K A) (hA : A.faces ⊆ K.faces) :
    DifferentialGeometry.Topology.Homotopy.StrongDeformationRetract
      {x : T.complex.space | (x : E) ∈ A.space} := by
  rw [T.space_eq]
  exact derivedNeighborhoodStrongDeformationRetract hA

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/RelativeSimplexTriangulation.lean ======
