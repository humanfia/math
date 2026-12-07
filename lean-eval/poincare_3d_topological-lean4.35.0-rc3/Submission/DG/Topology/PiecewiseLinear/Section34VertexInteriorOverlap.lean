-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Compactness/LocallyFiniteClosedCover.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34VertexMarkerInterior.lean, DifferentialGeometry/Topology/PiecewiseLinear/PLCellInteriorImage.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34VertexInteriorOverlap.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Topology.NhdsSet
import Mathlib.Topology.Compactness.Compact
import Submission.DG.Topology.PiecewiseLinear.Section34Frame
import Submission.DG.Topology.PiecewiseLinear.Section34CapDeletion

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Compactness/LocallyFiniteClosedCover.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology

theorem mem_interior_of_locally_finite_closed_cover_unique
    {ι X : Type*} [TopologicalSpace X] {D Q : ι → Set X}
    {x : X} {i₀ : ι}
    (hDclosed : ∀ i, IsClosed (D i))
    (hDQ : ∀ i, D i ⊆ Q i)
    (hfinite : ∃ V ∈ 𝓝 x, {i | (Q i ∩ V).Nonempty}.Finite)
    (hother : ∀ i, i ≠ i₀ → x ∉ D i)
    (hint : x ∈ interior (⋃ i, D i)) :
    x ∈ interior (D i₀) := by
  classical
  obtain ⟨V, hV, hF⟩ := hfinite
  let F : Set ι := {i | (Q i ∩ V).Nonempty}
  let B : Set ι := {i | i ∈ F ∧ i ≠ i₀}
  have hB : B.Finite := hF.subset fun i hi => hi.1
  have : Finite B := hB.to_subtype
  have hclosed : IsClosed (⋃ i : B, D i.1) :=
    isClosed_iUnion_of_finite fun i => hDclosed i.1
  have hxB : x ∉ ⋃ i : B, D i.1 := by
    intro hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact hother i.1 i.2.2 hi
  let O : Set X := interior V ∩ (⋃ i : B, D i.1)ᶜ ∩ interior (⋃ i, D i)
  have hOopen : IsOpen O := (isOpen_interior.inter hclosed.isOpen_compl).inter isOpen_interior
  have hxO : x ∈ O := ⟨⟨mem_interior_iff_mem_nhds.mpr hV, hxB⟩, hint⟩
  have hOsub : O ⊆ D i₀ := by
    intro y hy
    obtain ⟨i, hi⟩ := mem_iUnion.mp (interior_subset hy.2)
    have hiF : i ∈ F := ⟨y, hDQ i hi, interior_subset hy.1.1⟩
    by_cases hii : i = i₀
    · exact hii ▸ hi
    · exact False.elim (hy.1.2 (mem_iUnion.mpr ⟨⟨i, hiF, hii⟩, hi⟩))
  exact interior_maximal hOsub hOopen hxO

end DifferentialGeometry.Topology
end
-- ====== end DifferentialGeometry/Topology/Compactness/LocallyFiniteClosedCover.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34VertexMarkerInterior.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
  [TopologicalSpace M₂] [T2Space M₂]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂]
  {U : Set M₁} {h : M₁ → M₂}
  {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {Q Dv DvBd : Section34VertexIndex 𝒦 𝒦' → Set M₂}
  {Cp : Section34VertexIndex 𝒦 𝒦' → Set M₁}
  {G : Section34VertexIndex 𝒦 𝒦' → M₁ → M₂}

theorem section34_vertex_marker_interior_of_deleted_family
    (hsep : ∀ w w', w ≠ w' →
      Disjoint (h '' simplexBody 𝒦' w.1) (G w' '' Cp w'))
    (hDvsub : ∀ w, Dv w ⊆ G w '' Cp w)
    (hDv : ∀ w, IsPLCellOn 3 (Dv w) (DvBd w))
    (hDvQ : ∀ w, Dv w ⊆ Q w)
    (hQlf : ∀ y ∈ ⋃ w, Q w, ∃ V ∈ 𝓝 y, {w | (Q w ∩ V).Nonempty}.Finite)
    (hDnbhd : (⋃ w, Dv w) ∈ nhdsSet (h '' graphSkeletonSpace 𝒦)) :
    ∀ w, h '' simplexBody 𝒦' w.1 ⊆ interior (Dv w) := by
  intro w y hy
  obtain ⟨x, hx, rfl⟩ := hy
  have hxgraph : x ∈ graphSkeletonSpace 𝒦 := w.2.2.2 hx
  have hnear : h x ∈ interior (⋃ v, Dv v) :=
    (subset_interior_iff_mem_nhdsSet.mpr hDnbhd) ⟨x, hxgraph, rfl⟩
  have hQy : h x ∈ ⋃ v, Q v := by
    obtain ⟨v, hv⟩ := mem_iUnion.mp (interior_subset hnear)
    exact mem_iUnion.mpr ⟨v, hDvQ v hv⟩
  have hother (v : Section34VertexIndex 𝒦 𝒦') (hv : v ≠ w) : h x ∉ Dv v := by
    intro hyv
    exact disjoint_left.mp (hsep w v hv.symm)
      ⟨x, hx, rfl⟩ (hDvsub v hyv)
  exact DifferentialGeometry.Topology.mem_interior_of_locally_finite_closed_cover_unique
    (D := Dv) (Q := Q) (i₀ := w)
    (fun v => (hDv v).isCompact.isClosed) hDvQ
    (hQlf (h x) hQy) hother hnear

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34VertexMarkerInterior.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/PLCellInteriorImage.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {M Y : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [TopologicalSpace Y]

theorem IsPLCellOn.exists_image_interior_mem_open
    {S B : Set M} (hS : IsPLCellOn 3 S B)
    {f : M → Y} {x : M} (hx : x ∈ S) (hf : ContinuousAt f x)
    {O : Set Y} (hO : IsOpen O) (hfx : f x ∈ O) :
    (f '' interior S ∩ O).Nonempty := by
  have hxcl : x ∈ closure (interior S) := hS.subset_closure_interior hx
  have hpre : f ⁻¹' O ∈ 𝓝 x := hf (hO.mem_nhds hfx)
  obtain ⟨z, hzpre, hzint⟩ := (mem_closure_iff_nhds.mp hxcl) (f ⁻¹' O) hpre
  exact ⟨f z, ⟨z, hzint, rfl⟩, hzpre⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/PLCellInteriorImage.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34VertexInteriorOverlap.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
  [TopologicalSpace M₂] [T2Space M₂]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂]
  {U : Set M₁} {h : M₁ → M₂}
  {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {src srcBd : Section34CutLabelOf 𝒦 𝒦' → Set M₁}
  {Q Dv DvBd : Section34VertexIndex 𝒦 𝒦' → Set M₂}
  {Cp : Section34VertexIndex 𝒦 𝒦' → Set M₁}
  {G : Section34VertexIndex 𝒦 𝒦' → M₁ → M₂}

theorem section34_source_target_vertex_interiors_meet
    (hU : IsOpen U) (hh : Topology.IsEmbedding (U.domRestrict h))
    (hframe : Section34CutFrame U 𝒦 𝒦' src srcBd)
    (hsep : ∀ w w', w ≠ w' →
      Disjoint (h '' simplexBody 𝒦' w.1) (G w' '' Cp w'))
    (hDvsub : ∀ w, Dv w ⊆ G w '' Cp w)
    (hDv : ∀ w, IsPLCellOn 3 (Dv w) (DvBd w))
    (hDvQ : ∀ w, Dv w ⊆ Q w)
    (hQlf : ∀ y ∈ ⋃ w, Q w, ∃ V ∈ 𝓝 y, {w | (Q w ∩ V).Nonempty}.Finite)
    (hDnbhd : (⋃ w, Dv w) ∈ nhdsSet (h '' graphSkeletonSpace 𝒦))
    (w : Section34VertexIndex 𝒦 𝒦') :
    (h '' interior (src (.vertexBall w)) ∩ interior (Dv w)).Nonempty := by
  classical
  obtain ⟨-, -, -, hcell, -, -, -, -, hcover, -, -, -, -, -, -, -, -, -, -, -,
    hvertex, -, -, -, -⟩ := hframe
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp w.2.2.1
  have haw : a ∈ w.1 := by rw [ha]; simp
  let x : M₁ := 𝒦'.map a
  have hxbody : x ∈ simplexBody 𝒦' w.1 :=
    ⟨a, subset_convexHull ℝ _ haw, rfl⟩
  have hxsrc : x ∈ src (.vertexBall w) := hvertex w hxbody
  have hxU : x ∈ U := hcover ▸ mem_iUnion.mpr ⟨.vertexBall w, hxsrc⟩
  have hcontU : ContinuousOn h U :=
    continuousOn_iff_continuous_domRestrict.mpr hh.continuous
  have hcont : ContinuousAt h x := hcontU.continuousAt (hU.mem_nhds hxU)
  have hmark : h x ∈ interior (Dv w) :=
    section34_vertex_marker_interior_of_deleted_family
      hsep hDvsub hDv hDvQ hQlf hDnbhd w ⟨x, hxbody, rfl⟩
  exact (hcell (.vertexBall w)).exists_image_interior_mem_open
    hxsrc hcont isOpen_interior hmark

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34VertexInteriorOverlap.lean ======
