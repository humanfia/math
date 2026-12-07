-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/Section34SubdivisionCarriers.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34GraphNeighborhoodSubdivision.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.SubdivisionSubordinateToCover
import Submission.DG.Topology.PiecewiseLinear.Section34CarrierSupportLocallyFinite

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34SubdivisionCarriers.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]
  {M₁ : Type u} [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
  {U : Set M₁} {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}

theorem section34CarrierSupport_subset_of_subdivision
    (hsub : IsSubdivision 𝒦'.complex 𝒦.complex) (hmap : 𝒦'.map = 𝒦.map)
    {s t : Finset Ea} (ht : t ∈ 𝒦.complex.faces)
    (hst : convexHull ℝ (s : Set Ea) ⊆ convexHull ℝ (t : Set Ea)) :
    Section34CarrierSupport 𝒦' s ⊆ Section34CarrierSupport 𝒦 t := by
  classical
  intro x hx
  obtain ⟨v, hvs, hx⟩ := mem_iUnion₂.mp hx
  obtain ⟨r, hr, y, hyr, hyx⟩ := mem_iUnion₂.mp hx
  obtain ⟨q, hq, hrq⟩ := hsub.exists_face_subset hr.1
  have hvt : v ∈ convexHull ℝ (t : Set Ea) := hst (subset_convexHull ℝ _ hvs)
  have hvq : v ∈ convexHull ℝ (q : Set Ea) :=
    hrq (subset_convexHull ℝ _ (Finset.mem_coe.mpr hr.2))
  obtain ⟨a, hat, haq⟩ := convexHull_nonempty_iff.mp
    (show (convexHull ℝ ((t : Set Ea) ∩ (q : Set Ea))).Nonempty from
      ⟨v, 𝒦.complex.inter_subset_convexHull ht hq ⟨hvt, hvq⟩⟩)
  refine mem_iUnion₂.mpr ⟨a, hat, mem_iUnion₂.mpr ⟨q, ⟨hq, haq⟩, y, hrq hyr, ?_⟩⟩
  rw [← hmap]
  exact hyx

theorem finite_subdivision_carrier_fibers {ι : Type*}
    (hsub : IsSubdivision 𝒦'.complex 𝒦.complex)
    (f : ι → 𝒦'.complex.faces) (hf : Function.Injective f) (car : ι → Finset Ea)
    (hcar : ∀ i, car i ∈ 𝒦.complex.faces)
    (hcontain : ∀ i, convexHull ℝ ((f i).1 : Set Ea) ⊆ convexHull ℝ (car i : Set Ea)) :
    ∀ t : Finset Ea, {i | car i = t}.Finite := by
  classical
  intro t
  by_cases ht : t ∈ 𝒦.complex.faces
  · let C : Set 𝒦'.complex.space :=
      (Subtype.val : 𝒦'.complex.space → Ea) ⁻¹' convexHull ℝ (t : Set Ea)
    have hC : IsCompact C := by
      rw [Subtype.isCompact_iff, image_preimage_eq_iff.mpr]
      · exact t.finite_toSet.isCompact_convexHull ℝ
      · intro x hx
        refine ⟨⟨x, ?_⟩, rfl⟩
        rw [hsub.space_eq]
        exact 𝒦.complex.convexHull_subset_space ht hx
    refine ((𝒦'.locallyFinite.finite_nonempty_inter_compact hC).preimage hf.injOn).subset ?_
    intro i hi
    have hcent := (f i).1.centroid_mem_convexHull (R := ℝ)
      (𝒦'.complex.nonempty_of_mem_faces (f i).2)
    refine ⟨⟨(f i).1.centroid ℝ id,
      𝒦'.complex.convexHull_subset_space (f i).2 hcent⟩, hcent, ?_⟩
    change (f i).1.centroid ℝ id ∈ convexHull ℝ (t : Set Ea)
    rw [← hi]
    exact hcontain i hcent
  · have hempty : {i | car i = t} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      exact ht (hi ▸ hcar i)
    rw [hempty]
    exact finite_empty

theorem exists_finite_subdivision_carrier_assignment
    (hsub : IsSubdivision 𝒦'.complex 𝒦.complex) (hmap : 𝒦'.map = 𝒦.map) :
    ∃ car : 𝒦'.complex.faces → Finset Ea,
      (∀ s, car s ∈ 𝒦.complex.faces) ∧
      (∀ s, convexHull ℝ (s.1 : Set Ea) ⊆ convexHull ℝ (car s : Set Ea)) ∧
      (∀ s, Section34CarrierSupport 𝒦' s.1 ⊆ Section34CarrierSupport 𝒦 (car s)) ∧
      ∀ t : Finset Ea, {s | car s = t}.Finite := by
  classical
  choose car hcar hcontain using fun s : 𝒦'.complex.faces => hsub.exists_face_subset s.2
  exact ⟨car, hcar, hcontain,
    fun s => section34CarrierSupport_subset_of_subdivision hsub hmap (hcar s) (hcontain s),
    finite_subdivision_carrier_fibers hsub id Function.injective_id car hcar hcontain⟩

theorem exists_subdivision_with_finite_carrier_assignment [FiniteDimensional ℝ Ea] [T2Space M₁]
    {ι : Type*} (hU : IsOpen U)
    (𝒦 : LocallyFinitePLPieceIn Ea 3 M₁ U) (h𝒦 : IsCombinatorialManifold 3 𝒦.complex)
    (O : ι → Set M₁) (hO : ∀ i, IsOpen (O i)) (hcover : U ⊆ ⋃ i, O i) :
    ∃ (𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U)
      (car : Section34VertexIndex 𝒦 𝒦' → Finset Ea),
      IsSubdivision 𝒦'.complex 𝒦.complex ∧ 𝒦'.map = 𝒦.map ∧
      IsCombinatorialManifold 3 𝒦'.complex ∧
      (∀ s ∈ 𝒦'.complex.faces, ∃ i, Section34CarrierSupport 𝒦' s ⊆ O i) ∧
      (∀ w, car w ∈ 𝒦.complex.faces) ∧
      (∀ w, simplexBody 𝒦' w.1 ⊆ simplexBody 𝒦 (car w)) ∧
      (∀ w, Section34CarrierSupport 𝒦' w.1 ⊆ Section34CarrierSupport 𝒦 (car w)) ∧
      ∀ t : Finset Ea, {w | car w = t}.Finite := by
  classical
  obtain ⟨𝒦', hsub, hmap, hman, hsmall⟩ :=
    exists_isSubdivision_section34CarrierSupport_subset hU 𝒦 h𝒦 O hO hcover
  obtain ⟨car, hcar, hcontain, hsupport, hfinite⟩ :=
    exists_finite_subdivision_carrier_assignment hsub hmap
  let f : Section34VertexIndex 𝒦 𝒦' → 𝒦'.complex.faces := fun w => ⟨w.1, w.2.1⟩
  refine ⟨𝒦', car ∘ f, hsub, hmap, hman, hsmall, fun w => hcar (f w), ?_,
    fun w => hsupport (f w), ?_⟩
  · intro w
    change 𝒦'.map '' convexHull ℝ (w.1 : Set Ea) ⊆
      𝒦.map '' convexHull ℝ (car (f w) : Set Ea)
    rw [hmap]
    exact image_mono (hcontain (f w))
  · intro t
    have hf : Function.Injective f := by
      intro w v h
      exact Subtype.ext (congrArg (fun s : 𝒦'.complex.faces => s.1) h)
    exact (hfinite t).preimage hf.injOn

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34SubdivisionCarriers.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34GraphNeighborhoodSubdivision.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]
  {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {U : Set M}

theorem locallyFinite_simplexBody_subtype (𝒦 : LocallyFinitePLPieceIn Ea 3 M U) :
    LocallyFinite fun s : 𝒦.complex.faces =>
      (Subtype.val : U → M) ⁻¹' simplexBody 𝒦 s.1 := by
  intro x
  obtain ⟨V, hV, hfin⟩ := (locallyFinite_section34CarrierSupport 𝒦).2 x.1 x.2
  refine ⟨Subtype.val ⁻¹' V, continuous_subtype_val.continuousAt.preimage_mem_nhds hV, ?_⟩
  refine (hfin.preimage Subtype.val_injective.injOn).subset ?_
  rintro s ⟨y, hy, hyV⟩
  obtain ⟨v, hv⟩ := 𝒦.complex.nonempty_of_mem_faces s.2
  exact ⟨s.2, y.1, mem_iUnion₂.mpr ⟨v, hv, mem_iUnion₂.mpr ⟨s.1, ⟨s.2, hv⟩, hy⟩⟩,
    hyV⟩

theorem isClosed_graphSkeletonSpace_subtype [T2Space M]
    (𝒦 : LocallyFinitePLPieceIn Ea 3 M U) :
    IsClosed ((Subtype.val : U → M) ⁻¹' graphSkeletonSpace 𝒦) := by
  let I := {s : 𝒦.complex.faces // s.1.card ≤ 2}
  have hclosed : ∀ s : I,
      IsClosed ((Subtype.val : U → M) ⁻¹' simplexBody 𝒦 s.1.1) := by
    intro s
    exact ((s.1.1.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).image_of_continuousOn
      (𝒦.continuousOn.mono (𝒦.complex.convexHull_subset_space s.1.2))).isClosed.preimage
        continuous_subtype_val
  have heq : (Subtype.val : U → M) ⁻¹' graphSkeletonSpace 𝒦 =
      ⋃ s : I, (Subtype.val : U → M) ⁻¹' simplexBody 𝒦 s.1.1 := by
    ext x
    constructor
    · intro hx
      obtain ⟨s, hs, hx⟩ := mem_iUnion₂.mp hx
      exact mem_iUnion.mpr ⟨⟨⟨s, hs.1⟩, hs.2⟩, hx⟩
    · intro hx
      obtain ⟨s, hx⟩ := mem_iUnion.mp hx
      exact mem_iUnion₂.mpr ⟨s.1.1, ⟨s.1.2, s.2⟩, hx⟩
  rw [heq]
  exact ((locallyFinite_simplexBody_subtype 𝒦).comp_injective
    (g := fun s : I => s.1) Subtype.val_injective).isClosed_iUnion hclosed

theorem isOpen_sdiff_graphSkeletonSpace [T2Space M]
    (hU : IsOpen U) (𝒦 : LocallyFinitePLPieceIn Ea 3 M U) :
    IsOpen (U \ graphSkeletonSpace 𝒦) := by
  exact (hU.inter_preimage_val_iff (t := (graphSkeletonSpace 𝒦)ᶜ)).mp
    (isClosed_graphSkeletonSpace_subtype 𝒦).isOpen_compl

theorem exists_graph_subdivision_with_finite_carrier_assignment
    [FiniteDimensional ℝ Ea] [T2Space M] {ι : Type*} {W : Set M}
    (hU : IsOpen U) (𝒦 : LocallyFinitePLPieceIn Ea 3 M U)
    (h𝒦 : IsCombinatorialManifold 3 𝒦.complex) (hW : IsOpen W)
    (hΓW : graphSkeletonSpace 𝒦 ⊆ W)
    (O : ι → Set M) (hO : ∀ i, IsOpen (O i)) (hcover : U ⊆ ⋃ i, O i) :
    ∃ (𝒦' : LocallyFinitePLPieceIn Ea 3 M U)
      (car : Section34VertexIndex 𝒦 𝒦' → Finset Ea),
      IsSubdivision 𝒦'.complex 𝒦.complex ∧ 𝒦'.map = 𝒦.map ∧
      IsCombinatorialManifold 3 𝒦'.complex ∧
      (∀ s ∈ 𝒦'.complex.faces, ∃ i, Section34CarrierSupport 𝒦' s ⊆ O i) ∧
      (∀ w, car w ∈ 𝒦.complex.faces) ∧
      (∀ w, simplexBody 𝒦' w.1 ⊆ simplexBody 𝒦 (car w)) ∧
      (∀ w, Section34CarrierSupport 𝒦' w.1 ⊆ Section34CarrierSupport 𝒦 (car w)) ∧
      (∀ t : Finset Ea, {w | car w = t}.Finite) ∧
      ∀ w : Section34VertexIndex 𝒦 𝒦', Section34CarrierSupport 𝒦' w.1 ⊆ W := by
  classical
  let V : Bool → Set M := fun b => if b then W else U \ graphSkeletonSpace 𝒦
  have hV : ∀ b, IsOpen (V b) := by
    intro b
    cases b
    · exact isOpen_sdiff_graphSkeletonSpace hU 𝒦
    · exact hW
  have hcov : U ⊆ ⋃ p : Bool × ι, V p.1 ∩ O p.2 := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover hx)
    by_cases hxΓ : x ∈ graphSkeletonSpace 𝒦
    · exact mem_iUnion.mpr ⟨(true, i), hΓW hxΓ, hi⟩
    · exact mem_iUnion.mpr ⟨(false, i), ⟨hx, hxΓ⟩, hi⟩
  obtain ⟨𝒦', car, hsub, hmap, hman, hsmall, hcar, hbody, hsupport, hfinite⟩ :=
    exists_subdivision_with_finite_carrier_assignment hU 𝒦 h𝒦
      (fun p : Bool × ι => V p.1 ∩ O p.2) (fun p => (hV p.1).inter (hO p.2)) hcov
  refine ⟨𝒦', car, hsub, hmap, hman, ?_, hcar, hbody, hsupport, hfinite, ?_⟩
  · intro s hs
    obtain ⟨p, hp⟩ := hsmall s hs
    exact ⟨p.2, hp.trans inter_subset_right⟩
  · intro w
    obtain ⟨⟨b, i⟩, hi⟩ := hsmall w.1 w.2.1
    cases b
    · obtain ⟨v, hv⟩ := 𝒦'.complex.nonempty_of_mem_faces w.2.1
      have hbody : 𝒦'.map v ∈ simplexBody 𝒦' w.1 :=
        mem_image_of_mem _ (subset_convexHull ℝ _ hv)
      have hsup : 𝒦'.map v ∈ Section34CarrierSupport 𝒦' w.1 :=
        mem_iUnion₂.mpr ⟨v, hv, mem_iUnion₂.mpr ⟨w.1, ⟨w.2.1, hv⟩, hbody⟩⟩
      exact False.elim ((hi hsup).1.2 (w.2.2.2 hbody))
    · exact hi.trans inter_subset_left

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34GraphNeighborhoodSubdivision.lean ======
