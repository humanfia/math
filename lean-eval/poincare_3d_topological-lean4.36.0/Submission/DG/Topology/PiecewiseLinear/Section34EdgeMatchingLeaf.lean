-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/CellDiskOrientationCorrection.lean, DifferentialGeometry/Topology/PiecewiseLinear/FaceRimInteriorDeletedFamily.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34DeletedFamilyTorus.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34NestedDeletedTorus.lean, DifferentialGeometry/Topology/PiecewiseLinear/MarkedCellPositiveExtension.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34RelativeEdgeCharacter.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34PositiveReferenceMaps.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34JointCellMatching.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34EdgeMatchingLeaf.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.MarkedCellOrientation
import Submission.DG.Topology.PiecewiseLinear.CellPairRelativeOrientation
import Submission.DG.Topology.PiecewiseLinear.Section34Frame
import Submission.DG.Topology.PiecewiseLinear.Section34FaceVertexCycle
import Submission.DG.Topology.PiecewiseLinear.CyclicBallUnion
import Submission.DG.Topology.PiecewiseLinear.Section34TargetCells
import Submission.DG.Topology.PiecewiseLinear.SpineNeighborhood
import Submission.DG.Topology.Homeomorph.SubsetImage
import Submission.DG.Topology.PiecewiseLinear.MarkedSpherePositiveExtension
import Submission.DG.Topology.PiecewiseLinear.Section34RelativeVertexSigns
import Submission.DG.Topology.PiecewiseLinear.Section34BoundaryDiskFamilies
import Submission.DG.Topology.PiecewiseLinear.Section34ConfinedTubePiercingConditions
import Submission.DG.Topology.PiecewiseLinear.Section34ReferenceBallMaps
import Submission.DG.Topology.PiecewiseLinear.Section34SourceVertexAdjacency

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/CellDiskOrientationCorrection.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem isPLCirclePositive_of_commuting_corrections
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {S : Set E} (hS : IsPLSphere 1 S) {a b k d : E → E}
    (ha : IsPLHomeomorphOn a S S) (hb : IsPLHomeomorphOn b S S)
    (hk : IsPLHomeomorphOn k S S) (hd : IsPLHomeomorphOn d S S)
    (heq : EqOn (d ∘ b) (a ∘ k) S)
    (hpar : circleOrientationParity S k =
      circleOrientationParity S a + circleOrientationParity S b) :
    IsPLCirclePositive S d := by
  have he := circleOrientationParity_congr heq
  rw [circleOrientationParity_comp hS hd hb, circleOrientationParity_comp hS ha hk, hpar] at he
  have hz : ∀ x : ZMod 2, x + x = 0 := by decide
  rw [← add_assoc, hz, zero_add] at he
  exact circleOrientationParity_eq_zero_iff.mp (add_right_cancel (he.trans (zero_add _).symm))

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M]

theorem IsPLHomeomorphInto.isPLHomeomorphOn_chart_rim
    {D J : Set M} {K : M → M} (hK : IsPLHomeomorphInto 3 K D)
    (hD : IsPLCellOn 2 D J) (hKim : K '' D = D)
    {c : OpenPartialHomeomorph M E3} (hc : c ∈ (plGroupoid 3).maximalAtlas M)
    (hDc : D ⊆ c.source) :
    IsPLHomeomorphOn (c ∘ K ∘ c.symm) (c '' J) (c '' J) := by
  have hJc := hD.boundary_subset.trans hDc
  have hDi := hD.image hK
  rw [hKim] at hDi
  have hKJ := hDi.boundary_eq hD
  obtain ⟨r, hr, hJ⟩ := hD.exists_isPLHomeomorphOn_image_chart hc hDc
  have hpoly : IsPolyhedron (c '' D) := IsPLBall.isPolyhedron ⟨r, hr⟩
  have hJpoly : IsPolyhedron (c '' J) := by
    rw [hJ]
    exact (hr.isPLSphere_image_stdSimplexBoundary (n := 1)).isPolyhedron
  have hk := hK.isPLHomeomorphOn_chart_conjugate hKim hc hDc hpoly
  have heq : EqOn ((c ∘ K ∘ c.symm) ∘ c) (c ∘ K) J := by
    intro x hx
    change c (K (c.symm (c x))) = c (K x)
    rw [c.left_inv (hJc hx)]
  have him : (c ∘ K ∘ c.symm) '' (c '' J) = c '' J := by
    rw [← image_comp, heq.image_eq, image_comp, hKJ]
  have ht := hk.restrict hJpoly (image_mono hD.boundary_subset)
  rwa [him] at ht

theorem exists_positive_disk_correction_of_vertex_parities
    {D J : Set M} (hD : IsPLCellOn 2 D J) {a b k : M → M}
    (ha : IsPLHomeomorphInto 3 a D) (hb : IsPLHomeomorphInto 3 b D)
    (hk : IsPLHomeomorphInto 3 k D)
    (haD : a '' D = D) (hbD : b '' D = D) (hkD : k '' D = D)
    {c : OpenPartialHomeomorph M E3} (hc : c ∈ (plGroupoid 3).maximalAtlas M)
    (hDc : D ⊆ c.source)
    (hpar : circleOrientationParity (c '' J) (c ∘ k ∘ c.symm) =
      circleOrientationParity (c '' J) (c ∘ a ∘ c.symm) +
        circleOrientationParity (c '' J) (c ∘ b ∘ c.symm)) :
    ∃ d : M → M, IsPLHomeomorphInto 3 d D ∧ d '' D = D ∧
      EqOn (d ∘ b) (a ∘ k) D ∧
      IsPLCirclePositive (c '' J) (c ∘ d ∘ c.symm) := by
  have : Nonempty M := ⟨hD.nonempty.choose⟩
  let i := Function.invFunOn b D
  have hbbi : BijOn b D D := ⟨fun _ hx => hbD ▸ mem_image_of_mem b hx, hb.injOn, hbD.ge⟩
  have hibi : BijOn i D D := hbbi.invOn_invFunOn.symm.bijOn
    hbbi.surjOn.mapsTo_invFunOn hbbi.mapsTo
  have hi : IsPLHomeomorphInto 3 i D := hbD ▸ hb.invFunOn
  have hki : IsPLHomeomorphInto 3 (k ∘ i) D :=
    hi.comp_of_image_eq (by rw [hibi.image_eq]; exact hk)
  have hkiD : (k ∘ i) '' D = D := by rw [image_comp, hibi.image_eq, hkD]
  let d := a ∘ k ∘ i
  have hd : IsPLHomeomorphInto 3 d D :=
    hki.comp_of_image_eq (by rw [hkiD]; exact ha)
  have hdD : d '' D = D := by change (a ∘ (k ∘ i)) '' D = D; rw [image_comp, hkiD, haD]
  have heq : EqOn (d ∘ b) (a ∘ k) D := by
    intro x hx
    change a (k (Function.invFunOn b D (b x))) = a (k x)
    rw [hb.injOn.leftInvOn_invFunOn hx]
  have heqc : EqOn ((c ∘ d ∘ c.symm) ∘ (c ∘ b ∘ c.symm))
      ((c ∘ a ∘ c.symm) ∘ (c ∘ k ∘ c.symm)) (c '' J) := by
    rintro _ ⟨x, hx, rfl⟩
    have hxD := hD.boundary_subset hx
    have hbx : b x ∈ D := hbD ▸ mem_image_of_mem b hxD
    have hkx : k x ∈ D := hkD ▸ mem_image_of_mem k hxD
    change c (d (c.symm (c (b (c.symm (c x)))))) =
      c (a (c.symm (c (k (c.symm (c x))))))
    simp only [c.left_inv (hDc hxD), c.left_inv (hDc hbx), c.left_inv (hDc hkx)]
    exact congrArg c (heq hxD)
  obtain ⟨r, hr, hJ⟩ := hD.exists_isPLHomeomorphOn_image_chart hc hDc
  have hS : IsPLSphere 1 (c '' J) := by
    rw [hJ]
    exact hr.isPLSphere_image_stdSimplexBoundary (n := 1)
  exact ⟨d, hd, hdD, heq, isPLCirclePositive_of_commuting_corrections hS
    (ha.isPLHomeomorphOn_chart_rim hD haD hc hDc)
    (hb.isPLHomeomorphOn_chart_rim hD hbD hc hDc)
    (hk.isPLHomeomorphOn_chart_rim hD hkD hc hDc)
    (hd.isPLHomeomorphOn_chart_rim hD hdD hc hDc) heqc hpar⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/CellDiskOrientationCorrection.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/FaceRimInteriorDeletedFamily.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

private theorem interior_iUnion_subfamily_of_locallyFinite_at
    {ι X : Type*} [TopologicalSpace X] {D Q : ι → Set X} {P : ι → Prop} {x : X}
    (hDclosed : ∀ i, IsClosed (D i)) (hDQ : ∀ i, D i ⊆ Q i)
    (hfinite : ∃ V ∈ 𝓝 x, {i | (Q i ∩ V).Nonempty}.Finite)
    (hnot : ∀ i, ¬ P i → x ∉ D i) (hint : x ∈ interior (⋃ i, D i)) :
    x ∈ interior (⋃ i, ⋃ (_ : P i), D i) := by
  obtain ⟨V, hV, hF⟩ := hfinite
  let F : Set ι := {i | (Q i ∩ V).Nonempty}
  let B : Set ι := {i | i ∈ F ∧ ¬ P i}
  have hB : B.Finite := hF.subset (fun i hi => hi.1)
  have : Finite B := hB.to_subtype
  have hclosed : IsClosed (⋃ i : B, D i.1) :=
    isClosed_iUnion_of_finite fun i => hDclosed i.1
  have hxB : x ∉ ⋃ i : B, D i.1 := by
    intro hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact hnot i.1 i.2.2 hi
  let O : Set X := interior V ∩ (⋃ i : B, D i.1)ᶜ ∩ interior (⋃ i, D i)
  have hOopen : IsOpen O := (isOpen_interior.inter hclosed.isOpen_compl).inter isOpen_interior
  have hxO : x ∈ O := ⟨⟨mem_interior_iff_mem_nhds.mpr hV, hxB⟩, hint⟩
  have hOsub : O ⊆ ⋃ i, ⋃ (_ : P i), D i := by
    intro y hy
    obtain ⟨i, hi⟩ := mem_iUnion.mp (interior_subset hy.2)
    have hiF : i ∈ F := ⟨y, hDQ i hi, interior_subset hy.1.1⟩
    have hiP : P i := by
      by_contra hpi
      exact hy.1.2 (mem_iUnion.mpr ⟨⟨i, hiF, hpi⟩, hi⟩)
    exact mem_iUnion₂.mpr ⟨i, hiP, hi⟩
  exact interior_maximal hOsub hOopen hxO

private theorem simplexRim_subset_graphSkeletonSpace
    {Ea : Type} {M : Type*} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {U : Set M} (𝒦 : LocallyFinitePLPieceIn Ea 3 M U)
    (s : Section34SimplexIndex 𝒦 3) :
    simplexRim 𝒦 s.1 ⊆ graphSkeletonSpace 𝒦 := by
  rintro x hx
  obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.mp hx
  change t ⊂ s.1 at ht
  by_cases hne : t.Nonempty
  · have hface : t ∈ 𝒦.complex.faces := 𝒦.complex.down_closed s.2.1 ht.1 hne
    have hcard : t.card ≤ 2 := by
      have hlt := Finset.card_lt_card ht
      omega
    exact mem_iUnion₂.mpr ⟨t, ⟨hface, hcard⟩, hxt⟩
  · have hempty : t = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    subst t
    simp [simplexBody] at hxt

universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea] [FiniteDimensional ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
  [MetricSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂]
  {U : Set M₁} {h : M₁ → M₂}
  {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {Q : Section34VertexIndex 𝒦 𝒦' → Set M₂}
  {ct : Section34SimplexIndex 𝒦 3 → OpenPartialHomeomorph M₂ (EuclideanSpace ℝ (Fin 3))}
  {Sd : Section34SimplexIndex 𝒦 3 → Set (EuclideanSpace ℝ (Fin 3))}

omit [FiniteDimensional ℝ Ea] in
theorem face_rim_subset_interior_of_deleted_family
    (hQsep : ∀ (w : Section34VertexIndex 𝒦 𝒦') (s : Section34SimplexIndex 𝒦 3),
      (Q w ∩ h '' simplexBody 𝒦 s.1).Nonempty → Section34Incident w.1 s.1)
    (hQlf : ∀ y ∈ ⋃ w, Q w, ∃ V ∈ 𝓝 y, {w | (Q w ∩ V).Nonempty}.Finite)
    (htor : Section34OuterTorus 𝒦 𝒦' h Q ct Sd)
    {Dv DvBd : Section34VertexIndex 𝒦 𝒦' → Set M₂}
    (hDv : ∀ w, IsPLCellOn 3 (Dv w) (DvBd w))
    (hDvQ : ∀ w, Dv w ⊆ Q w)
    (hDnbhd : (⋃ w, Dv w) ∈ nhdsSet (h '' graphSkeletonSpace 𝒦)) :
    ∀ s : Section34SimplexIndex 𝒦 3,
      h '' simplexRim 𝒦 s.1 ⊆ interior (section34FaceTorus Dv s) := by
  intro s x hx
  obtain ⟨z, hz, rfl⟩ := hx
  have hzgraph : z ∈ graphSkeletonSpace 𝒦 :=
    simplexRim_subset_graphSkeletonSpace 𝒦 s hz
  have hnear : h z ∈ interior (⋃ w, Dv w) :=
    mem_interior_iff_mem_nhds.mpr
      ((mem_nhdsSet_iff_forall.mp hDnbhd) (h z) ⟨z, hzgraph, rfl⟩)
  have hzbody : h z ∈ h '' simplexBody 𝒦 s.1 := by
    obtain ⟨t, ht, zt⟩ := mem_iUnion₂.mp hz
    change t ⊂ s.1 at ht
    exact ⟨z, image_mono (convexHull_mono (Finset.coe_subset.mpr ht.1)) zt, rfl⟩
  have hQz : h z ∈ ⋃ w, Q w := by
    obtain ⟨-, hrimQ, -, -, -⟩ := htor
    obtain ⟨w, hw, hzw⟩ := mem_iUnion₂.mp (hrimQ s ⟨z, hz, rfl⟩)
    exact mem_iUnion.mpr ⟨w, hzw⟩
  have hnot (w : Section34VertexIndex 𝒦 𝒦')
      (hw : ¬ Section34Incident w.1 s.1) : h z ∉ Dv w := by
    intro hzw
    exact hw (hQsep w s ⟨h z, hDvQ w hzw, hzbody⟩)
  have hincident := interior_iUnion_subfamily_of_locallyFinite_at
    (D := Dv) (Q := Q) (P := fun w => Section34Incident w.1 s.1)
    (fun w => (hDv w).isCompact.isClosed) hDvQ (hQlf (h z) hQz) hnot hnear
  have hfamily : (⋃ w, ⋃ (_ : Section34Incident w.1 s.1), Dv w) =
      section34FaceTorus Dv s := by
    ext y
    constructor
    · intro hy
      obtain ⟨w, hw, hyw⟩ := mem_iUnion₂.mp hy
      exact mem_iUnion₂.mpr ⟨⟨(s, w), hw⟩, rfl, hyw⟩
    · intro hy
      obtain ⟨a, ha, hya⟩ := mem_iUnion₂.mp hy
      have hws : Section34Incident a.1.2.1 s.1 := by
        change a.1.1 = s at ha
        simpa [ha] using a.2
      exact mem_iUnion₂.mpr ⟨a.1.2, hws, hya⟩
  rwa [hfamily] at hincident

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/FaceRimInteriorDeletedFamily.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34DeletedFamilyTorus.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea] [FiniteDimensional ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [ChartedSpace E3 M₁]
  [TopologicalSpace M₂] [ChartedSpace E3 M₂] {U : Set M₁}
  {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {ends : Section34EdgeIndex 𝒦 𝒦' →
    Section34VertexIndex 𝒦 𝒦' × Section34VertexIndex 𝒦 𝒦'}
  {Dv DvBd : Section34VertexIndex 𝒦 𝒦' → Set M₂}
  {Dd DdBd : Section34EdgeIndex 𝒦 𝒦' → Set M₂}

theorem isCombinatorialSolidTorus_image_face_of_deleted_family
    (hsubdiv : IsSubdivision 𝒦'.complex 𝒦.complex) (hmap : 𝒦'.map = 𝒦.map)
    (hends : ∀ e, (e.1 : Set Ea) = ((ends e).1.1 : Set Ea) ∪ ((ends e).2.1 : Set Ea))
    (hDv : ∀ w, IsPLCellOn 3 (Dv w) (DvBd w))
    (hDd : ∀ e, IsPLCellOn 2 (Dd e) (DdBd e))
    (hDmeet : ∀ e, Dv (ends e).1 ∩ Dv (ends e).2 = Dd e)
    (hDadj : ∀ w w', w ≠ w' → (Dv w ∩ Dv w').Nonempty →
      ∃ e : Section34EdgeIndex 𝒦 𝒦',
        (w = (ends e).1 ∧ w' = (ends e).2) ∨ (w = (ends e).2 ∧ w' = (ends e).1))
    (hDddisj : ∀ e d, e ≠ d → Disjoint (Dd e) (Dd d))
    (s : Section34SimplexIndex 𝒦 3) {c : OpenPartialHomeomorph M₂ E3}
    (hc : c ∈ (plGroupoid 3).maximalAtlas M₂)
    (hTc : section34FaceTorus Dv s ⊆ c.source) :
    IsCombinatorialSolidTorus (c '' section34FaceTorus Dv s) := by
  classical
  obtain ⟨n, v, hvi, hvcover, hvadj⟩ := exists_section34Face_vertex_cycle hsubdiv hmap ends hends s
  have hVc (i : Fin (n + 3)) : Dv (v i) ⊆ c.source := fun x hx =>
    hTc (mem_section34FaceTorus_iff.mpr ⟨v i, (hvcover _).mpr ⟨i, rfl⟩, hx⟩)
  let B := fun i : Fin (n + 3) => c '' Dv (v i)
  have hB (i : Fin (n + 3)) : IsPLBall 3 (B i) :=
    ((hDv (v i)).isPLBall_image_chart hc (hVc i)).1
  have hne (i j : Fin (n + 3)) (hij : i ≠ j) : v i ≠ v j := fun he => hij (hvi he)
  have hnext (i j : Fin (n + 3)) (hij : (SimpleGraph.cycleGraph (n + 3)).Adj i j) :
      IsPLBall 2 (B i ∩ B j) := by
    obtain ⟨e, he⟩ := (hvadj i j hij.ne).mp hij
    have hDc : Dd e ⊆ c.source := by
      rcases he with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · rw [← hDmeet e, ← h₁, ← h₂]
        exact inter_subset_left.trans (hVc i)
      · rw [← hDmeet e, ← h₂, ← h₁]
        exact inter_subset_left.trans (hVc j)
    obtain ⟨q, hq, -⟩ := (hDd e).exists_isPLHomeomorphOn_image_chart hc hDc
    have hball : IsPLBall 2 (c '' Dd e) := ⟨q, hq⟩
    change IsPLBall 2 (c '' Dv (v i) ∩ c '' Dv (v j))
    rw [← c.injOn.image_inter (hVc i) (hVc j)]
    rcases he with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rwa [h₁, h₂, hDmeet e]
    · rw [h₁, h₂, inter_comm, hDmeet e]
      exact hball
  have hdis (i j : Fin (n + 3)) (hij : i ≠ j)
      (hnot : ¬ (SimpleGraph.cycleGraph (n + 3)).Adj i j) : Disjoint (B i) (B j) := by
    have hempty : ¬ (Dv (v i) ∩ Dv (v j)).Nonempty := fun ht =>
      hnot ((hvadj i j hij).mpr (hDadj _ _ (hne i j hij) ht))
    rw [disjoint_iff_inter_eq_empty]
    change c '' Dv (v i) ∩ c '' Dv (v j) = ∅
    rw [← c.injOn.image_inter (hVc i) (hVc j), not_nonempty_iff_eq_empty.mp hempty, image_empty]
  have htripleV (w₁ w₂ w₃ : Section34VertexIndex 𝒦 𝒦')
      (h12 : w₁ ≠ w₂) (h13 : w₁ ≠ w₃) (h23 : w₂ ≠ w₃) :
      Dv w₁ ∩ Dv w₂ ∩ Dv w₃ = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro x ⟨⟨hx₁, hx₂⟩, hx₃⟩
    obtain ⟨e, he⟩ := hDadj w₁ w₂ h12 ⟨x, hx₁, hx₂⟩
    obtain ⟨d, hd⟩ := hDadj w₁ w₃ h13 ⟨x, hx₁, hx₃⟩
    have hxd : x ∈ Dd d := by
      rw [← hDmeet d]
      rcases hd with ⟨h₁, h₃⟩ | ⟨h₁, h₃⟩
      · exact ⟨h₁ ▸ hx₁, h₃ ▸ hx₃⟩
      · exact ⟨h₃ ▸ hx₃, h₁ ▸ hx₁⟩
    have hxe : x ∈ Dd e := by
      rw [← hDmeet e]
      rcases he with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact ⟨h₁ ▸ hx₁, h₂ ▸ hx₂⟩
      · exact ⟨h₂ ▸ hx₂, h₁ ▸ hx₁⟩
    have hed : e ≠ d := by
      intro hed
      subst d
      rcases he with ⟨he₁, he₂⟩ | ⟨he₁, he₂⟩ <;>
        rcases hd with ⟨hd₁, hd₃⟩ | ⟨hd₁, hd₃⟩
      · exact h23 (he₂.trans hd₃.symm)
      · exact h12 (hd₁.trans he₂.symm)
      · exact h12 (hd₁.trans he₂.symm)
      · exact h23 (he₂.trans hd₃.symm)
    exact disjoint_left.mp (hDddisj e d hed) hxe hxd
  have htriple (i j k : Fin (n + 3)) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
      B i ∩ B j ∩ B k = ∅ := by
    change (c '' Dv (v i) ∩ c '' Dv (v j)) ∩ c '' Dv (v k) = ∅
    rw [← c.injOn.image_inter (hVc i) (hVc j),
      ← c.injOn.image_inter (inter_subset_left.trans (hVc i)) (hVc k),
      htripleV _ _ _ (hne i j hij) (hne i k hik) (hne j k hjk), image_empty]
  have hunion : (⋃ i, B i) = c '' section34FaceTorus Dv s := by
    apply Subset.antisymm
    · intro z hz
      obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.mp hz
      exact ⟨y, mem_section34FaceTorus_iff.mpr ⟨v i, (hvcover _).mpr ⟨i, rfl⟩, hy⟩, rfl⟩
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨w, hw, hyw⟩ := mem_section34FaceTorus_iff.mp hy
      obtain ⟨i, rfl⟩ := (hvcover w).mp hw
      exact mem_iUnion.mpr ⟨i, y, hyw, rfl⟩
  rw [← hunion]
  exact isCombinatorialSolidTorus_iUnion_of_cycle B hB hnext hdis htriple

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34DeletedFamilyTorus.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34NestedDeletedTorus.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea] [FiniteDimensional ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [ChartedSpace E3 M₁]
  [MetricSpace M₂] [ChartedSpace E3 M₂] {U : Set M₁} {h : M₁ → M₂}
  {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {Q Dv DvBd : Section34VertexIndex 𝒦 𝒦' → Set M₂}
  {Dd DdBd : Section34EdgeIndex 𝒦 𝒦' → Set M₂}
  {ends : Section34EdgeIndex 𝒦 𝒦' →
    Section34VertexIndex 𝒦 𝒦' × Section34VertexIndex 𝒦 𝒦'}
  {ct : Section34SimplexIndex 𝒦 3 → OpenPartialHomeomorph M₂ E3}
  {Sd : Section34SimplexIndex 𝒦 3 → Set E3}

theorem exists_nested_torus_of_deleted_family
    (hsubdiv : IsSubdivision 𝒦'.complex 𝒦.complex) (hmap : 𝒦'.map = 𝒦.map)
    (hends : ∀ e, (e.1 : Set Ea) = ((ends e).1.1 : Set Ea) ∪ ((ends e).2.1 : Set Ea))
    (hQsep : ∀ (w : Section34VertexIndex 𝒦 𝒦') (s : Section34SimplexIndex 𝒦 3),
      (Q w ∩ h '' simplexBody 𝒦 s.1).Nonempty → Section34Incident w.1 s.1)
    (hQlf : ∀ y ∈ ⋃ w, Q w, ∃ V ∈ 𝓝 y, {w | (Q w ∩ V).Nonempty}.Finite)
    (htor : Section34OuterTorus 𝒦 𝒦' h Q ct Sd)
    (hDv : ∀ w, IsPLCellOn 3 (Dv w) (DvBd w))
    (hDd : ∀ e, IsPLCellOn 2 (Dd e) (DdBd e))
    (hDmeet : ∀ e, Dv (ends e).1 ∩ Dv (ends e).2 = Dd e)
    (hDadj : ∀ w w', w ≠ w' → (Dv w ∩ Dv w').Nonempty →
      ∃ e : Section34EdgeIndex 𝒦 𝒦',
        (w = (ends e).1 ∧ w' = (ends e).2) ∨ (w = (ends e).2 ∧ w' = (ends e).1))
    (hDddisj : ∀ e d, e ≠ d → Disjoint (Dd e) (Dd d))
    (hDvQ : ∀ w, Dv w ⊆ Q w)
    (hDnbhd : (⋃ w, Dv w) ∈ nhdsSet (h '' graphSkeletonSpace 𝒦)) :
    ∀ s : Section34SimplexIndex 𝒦 3,
      ∃ (S₁ Te : Set E3) (Φ : section34FaceTorus Dv s ≃ₜ Te),
        section34FaceTorus Dv s ⊆ (ct s).source ∧
        (∀ y : section34FaceTorus Dv s, (Φ y : E3) = ct s (y : M₂)) ∧
        (∀ y : section34FaceTorus Dv s, (y : M₂) ∈ h '' simplexRim 𝒦 s.1 ↔
          (Φ y : E3) ∈ ct s '' (h '' simplexRim 𝒦 s.1)) ∧
        IsTopologicalSolidTorus S₁ ∧ IsCombinatorialSolidTorus Te ∧
        S₁ ⊆ interior Te ∧ Te ⊆ interior (Sd s) ∧
        IsToroidalShell (closure (Sd s \ S₁)) (frontier S₁) (frontier (Sd s)) ∧
        IsSpine S₁ (ct s '' (h '' simplexRim 𝒦 s.1)) ∧
        ct s '' (h '' simplexRim 𝒦 s.1) ⊆ Te := by
  intro s
  obtain ⟨hct, hQc⟩ := htor.1 s
  have hTQ : section34FaceTorus Dv s ⊆
      ⋃ (w : Section34VertexIndex 𝒦 𝒦') (_ : Section34Incident w.1 s.1), Q w := by
    intro y hy
    obtain ⟨w, hw, hyw⟩ := mem_section34FaceTorus_iff.mp hy
    exact mem_iUnion₂.mpr ⟨w, hw, hDvQ w hyw⟩
  have hTc := hTQ.trans hQc
  let Te := ct s '' section34FaceTorus Dv s
  have hTe : IsCombinatorialSolidTorus Te :=
    isCombinatorialSolidTorus_image_face_of_deleted_family hsubdiv hmap hends
      hDv hDd hDmeet hDadj hDddisj s hct hTc
  have hTeSd : Te ⊆ interior (Sd s) := (image_mono hTQ).trans (htor.2.2.2.1 s)
  have hJT : h '' simplexRim 𝒦 s.1 ⊆ interior (section34FaceTorus Dv s) :=
    face_rim_subset_interior_of_deleted_family hQsep hQlf htor hDv hDvQ hDnbhd s
  have hJc : h '' simplexRim 𝒦 s.1 ⊆ (ct s).source :=
    hJT.trans (interior_subset.trans hTc)
  have hJTe : ct s '' (h '' simplexRim 𝒦 s.1) ⊆ interior Te := by
    change ct s '' (h '' simplexRim 𝒦 s.1) ⊆ interior (ct s '' section34FaceTorus Dv s)
    rw [← (ct s).image_interior_of_subset_source hTc]
    exact image_mono hJT
  obtain ⟨S₁, hS₁, hS₁Te, -, hshell, hspine⟩ :=
    (htor.2.2.1 s).2.exists_inner_torus_of_isOpen isOpen_interior hJTe
  let Φ : section34FaceTorus Dv s ≃ₜ Te :=
    (ct s).homeomorphOfImageSubsetSource hTc rfl
  refine ⟨S₁, Te, Φ, hTc, fun _ => rfl, ?_, hS₁, hTe, hS₁Te, hTeSd, hshell, hspine,
    hJTe.trans interior_subset⟩
  intro y
  change (y : M₂) ∈ h '' simplexRim 𝒦 s.1 ↔ ct s y ∈ ct s '' (h '' simplexRim 𝒦 s.1)
  constructor
  · exact fun hy => mem_image_of_mem (ct s) hy
  · rintro ⟨z, hz, hzy⟩
    exact (ct s).injOn (hJc hz) (hTc y.2) hzy ▸ hz

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34NestedDeletedTorus.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/MarkedCellPositiveExtension.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem IsPLBall.exists_extension_of_positive_disk_family
    {P : Set E3} (hP : IsPLBall 3 P) {ι : Type*} [Finite ι]
    {D : ι → Set E3} {q : ι → (Fin 3 → ℝ) → E3}
    (hq : ∀ i, IsPLHomeomorphOn (q i) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (D i))
    (hDP : ∀ i, D i ⊆ frontier P) (hdis : Pairwise fun i j => Disjoint (D i) (D j))
    {δ : ι → E3 → E3} (hδ : ∀ i, IsPLHomeomorphOn (δ i) (D i) (D i))
    (hpos : ∀ i, IsPLCirclePositive (q i '' stdSimplexBoundary 2) (δ i)) :
    ∃ N : E3 → E3, IsPLHomeomorphOn N P P ∧ ∀ i, EqOn N (δ i) (D i) := by
  obtain ⟨F, hF, hFD⟩ := hP.isPLSphere_frontier.exists_extension_of_positive_disk_family
    hq hDP hdis hδ hpos
  obtain ⟨r, hr⟩ := hP
  have hFb : IsPLHomeomorphOn F (r '' stdSimplexBoundary 3)
      (r '' stdSimplexBoundary 3) := by rw [hr.image_stdSimplexBoundary]; exact hF
  obtain ⟨N, hN, hNF⟩ := exists_isPLHomeomorphOn_extension_of_stdSimplexBoundary hr hr hFb
  rw [hr.image_stdSimplexBoundary] at hNF
  exact ⟨N, hN, fun i => (hNF.mono (hDP i)).trans (hFD i)⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M]

theorem IsPLCellOn.exists_extension_of_positive_disk_family
    {P PB : Set M} (hP : IsPLCellOn 3 P PB) {ι : Type*} [Finite ι]
    {D J : ι → Set M} (hD : ∀ i, IsPLCellOn 2 (D i) (J i))
    (hDP : ∀ i, D i ⊆ PB) (hdis : Pairwise fun i j => Disjoint (D i) (D j))
    {b : OpenPartialHomeomorph M E3} (hb : b ∈ (plGroupoid 3).maximalAtlas M)
    (hPb : P ⊆ b.source) {δ : ι → M → M}
    (hδ : ∀ i, IsPLHomeomorphInto 3 (δ i) (D i)) (hδD : ∀ i, δ i '' D i = D i)
    (hpos : ∀ i, IsPLCirclePositive (b '' J i) (b ∘ δ i ∘ b.symm)) :
    ∃ N : M → M, IsPLHomeomorphInto 3 N P ∧ N '' P = P ∧
      ∀ i, EqOn N (δ i) (D i) := by
  have hDP' (i : ι) : D i ⊆ P := (hDP i).trans hP.boundary_subset
  have hDb (i : ι) : D i ⊆ b.source := (hDP' i).trans hPb
  obtain ⟨hB, hPB⟩ := hP.isPLBall_image_chart hb hPb
  choose q hq hqJ using fun i => (hD i).exists_isPLHomeomorphOn_image_chart hb (hDb i)
  have hDfr (i : ι) : b '' D i ⊆ frontier (b '' P) := by
    rw [← hPB]
    exact image_mono (hDP i)
  have hdisb : Pairwise fun i j => Disjoint (b '' D i) (b '' D j) := by
    intro i j hij
    refine disjoint_left.mpr ?_
    rintro z ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
    have hxy : y = x := b.injOn (hDb j hy) (hDb i hx) hyx
    exact disjoint_left.mp (hdis hij) hx (hxy ▸ hy)
  have hδb (i : ι) : IsPLHomeomorphOn (b ∘ δ i ∘ b.symm) (b '' D i) (b '' D i) :=
    (hδ i).isPLHomeomorphOn_chart_conjugate (hδD i) hb (hDb i)
      (IsPLBall.isPolyhedron ⟨q i, hq i⟩)
  have hposb (i : ι) : IsPLCirclePositive (q i '' stdSimplexBoundary 2)
      (b ∘ δ i ∘ b.symm) := by rw [← hqJ i]; exact hpos i
  obtain ⟨n, hn, hnD⟩ := hB.exists_extension_of_positive_disk_family hq hDfr hdisb hδb hposb
  have hBt : b '' P ⊆ b.target := image_subset_iff.mpr fun _ hx => b.map_source (hPb hx)
  have hbback : b.symm '' (b '' P) = P := b.symm_image_image_of_subset_source hPb
  have hi := isPLHomeomorphInto_symm_of_mem_maximalAtlas hb hB.isPolyhedron hBt
  let N := b.symm ∘ n ∘ Function.invFunOn b.symm (b '' P)
  obtain ⟨hN, hNim⟩ := exists_isPLHomeomorphInto_of_isPLHomeomorphOn hi hi hn
  rw [hbback] at hN hNim
  have hNb (x : E3) (hx : x ∈ b '' P) : N (b.symm x) = b.symm (n x) := by
    change b.symm (n (Function.invFunOn b.symm (b '' P) (b.symm x))) = _
    rw [hi.injOn.leftInvOn_invFunOn hx]
  refine ⟨N, hN, hNim, ?_⟩
  intro i x hx
  have hδx : δ i x ∈ D i := hδD i ▸ mem_image_of_mem (δ i) hx
  have ht := hNb (b x) ⟨x, hDP' i hx, rfl⟩
  rw [b.left_inv (hDb i hx), hnD i (mem_image_of_mem b hx)] at ht
  change N x = b.symm (b (δ i (b.symm (b x)))) at ht
  rwa [b.left_inv (hDb i hx), b.left_inv (hDb i hδx)] at ht

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/MarkedCellPositiveExtension.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34RelativeEdgeCharacter.lean ======
section


open Set Topology
open scoped Manifold

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea] [FiniteDimensional ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace E3 M₁]
  [MetricSpace M₂] [ChartedSpace E3 M₂]
  {U : Set M₁} {h : M₁ → M₂}
  {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {src srcBd : Section34CutLabelOf 𝒦 𝒦' → Set M₁}
  {Q Dv DvBd : Section34VertexIndex 𝒦 𝒦' → Set M₂}
  {Dd DdBd : Section34EdgeIndex 𝒦 𝒦' → Set M₂}
  {Cp CpBd Cc CcBd Kcore : Section34VertexIndex 𝒦 𝒦' → Set M₁}
  {ends : Section34EdgeIndex 𝒦 𝒦' →
    Section34VertexIndex 𝒦 𝒦' × Section34VertexIndex 𝒦 𝒦'}
  {Sn Tn Aa Ab₀ Ab₁ Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ : Section34EdgeIndex 𝒦 𝒦' → Set M₁}
  {ε : Section34VertexIndex 𝒦 𝒦' → ℝ}
  {G R : Section34VertexIndex 𝒦 𝒦' → M₁ → M₂}
  {ct : Section34SimplexIndex 𝒦 3 → OpenPartialHomeomorph M₂ E3}
  {Sd : Section34SimplexIndex 𝒦 3 → Set E3}

theorem exists_section34_relative_edge_character
    (hU : IsOpen U) (hh : Topology.IsEmbedding (U.domRestrict h))
    (hframe : Section34CutFrame U 𝒦 𝒦' src srcBd)
    (htor : Section34OuterTorus 𝒦 𝒦' h Q ct Sd)
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends
      Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁ Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hsep : ∀ w w', w ≠ w' →
      Disjoint (h '' simplexBody 𝒦' w.1) (G w' '' Cp w'))
    (hDvsub : ∀ w, Dv w ⊆ G w '' Cp w)
    (hDv : ∀ w, IsPLCellOn 3 (Dv w) (DvBd w))
    (hDd : ∀ e, IsPLCellOn 2 (Dd e) (DdBd e))
    (hDmeet : ∀ e, Dv (ends e).1 ∩ Dv (ends e).2 = Dd e)
    (hDdBd : ∀ e, Dd e ⊆ DvBd (ends e).1 ∩ DvBd (ends e).2)
    (hDvQ : ∀ w, Dv w ⊆ Q w)
    (hQlf : ∀ y ∈ ⋃ w, Q w, ∃ V ∈ 𝓝 y, {w | (Q w ∩ V).Nonempty}.Finite)
    (hDnbhd : (⋃ w, Dv w) ∈ nhdsSet (h '' graphSkeletonSpace 𝒦))
    (hR : ∀ w, IsPLHomeomorphInto 3 (R w) (src (.vertexBall w)))
    (hRim : ∀ w, R w '' src (.vertexBall w) = Dv w)
    (hRD : ∀ w e, (w = (ends e).1 ∨ w = (ends e).2) →
      R w '' src (.splitDisk e) = Dd e) :
    ∃ (σ : Section34VertexIndex 𝒦 𝒦' → ZMod 2)
      (s : Section34EdgeIndex 𝒦 𝒦' → Section34SimplexIndex 𝒦 3)
      (K : Section34EdgeIndex 𝒦 𝒦' → M₂ → M₂), ∀ e,
      ct (s e) ∈ (plGroupoid 3).maximalAtlas M₂ ∧
      Q (ends e).1 ∪ Q (ends e).2 ⊆ (ct (s e)).source ∧
      IsPLHomeomorphInto 3 (K e) (Dv (ends e).1 ∪ Dv (ends e).2) ∧
      K e '' (Dv (ends e).1 ∪ Dv (ends e).2) = Dv (ends e).1 ∪ Dv (ends e).2 ∧
      K e '' Dv (ends e).1 = Dv (ends e).1 ∧ K e '' Dv (ends e).2 = Dv (ends e).2 ∧
      EqOn (K e ∘ R (ends e).2) (R (ends e).1) (src (.splitDisk e)) ∧
      circleOrientationParity (ct (s e) '' DdBd e)
        (ct (s e) ∘ K e ∘ (ct (s e)).symm) = σ (ends e).1 + σ (ends e).2 := by
  obtain ⟨H, F, σ, hHs, hFs, -, -, hH, hF, hsign⟩ :=
    exists_section34_relative_vertex_signs hU hh hframe htor hprep hsep hDvsub
      hDv hDvQ hQlf hDnbhd hR hRim
  obtain ⟨-, -, -, hcell, -, -, -, -, hcover, -⟩ := id hframe
  obtain ⟨-, -, -, -, -, -, -, -, hends, -⟩ := id hprep
  have hcharts (e : Section34EdgeIndex 𝒦 𝒦') :
      ∃ s : Section34SimplexIndex 𝒦 3, ct s ∈ (plGroupoid 3).maximalAtlas M₂ ∧
        Q (ends e).1 ∪ Q (ends e).2 ⊆ (ct s).source := by
    obtain ⟨s, -, -, -, hc, hcs⟩ :=
      exists_section34Edge_common_chart hframe htor (fun e => (hends e).2.1) e
    exact ⟨s, hc, hcs⟩
  choose s hct hcs using hcharts
  have hsrcU (w : Section34VertexIndex 𝒦 𝒦') : src (.vertexBall w) ⊆ U :=
    (subset_iUnion src (.vertexBall w)).trans hcover.subset
  have hhcont : ContinuousOn h U := continuousOn_iff_continuous_domRestrict.mpr hh.continuous
  have hhinj : InjOn h U := by
    intro x hx y hy hxy
    exact congrArg Subtype.val (hh.injective (show U.domRestrict h ⟨x, hx⟩ =
      U.domRestrict h ⟨y, hy⟩ from hxy))
  have hpoint (e : Section34EdgeIndex 𝒦 𝒦') :
      ∃ K : M₂ → M₂,
        IsPLHomeomorphInto 3 K (Dv (ends e).1 ∪ Dv (ends e).2) ∧
        K '' (Dv (ends e).1 ∪ Dv (ends e).2) = Dv (ends e).1 ∪ Dv (ends e).2 ∧
        K '' Dv (ends e).1 = Dv (ends e).1 ∧ K '' Dv (ends e).2 = Dv (ends e).2 ∧
        EqOn (K ∘ R (ends e).2) (R (ends e).1) (src (.splitDisk e)) ∧
        circleOrientationParity (ct (s e) '' DdBd e)
          (ct (s e) ∘ K ∘ (ct (s e)).symm) = σ (ends e).1 + σ (ends e).2 := by
    have hsourceU := union_subset (hsrcU (ends e).1) (hsrcU (ends e).2)
    have hDP := section34_splitDisk_subset_vertex_boundary hframe
      (fun e => (hends e).2.2) (ends e).1 e (Or.inl rfl)
    have hDQ := section34_splitDisk_subset_vertex_boundary hframe
      (fun e => (hends e).2.2) (ends e).2 e (Or.inr rfl)
    have hPh : h '' src (.vertexBall (ends e).1) ⊆ (ct (s e)).source :=
      (section34_image_vertexBall_subset_Q hprep _).trans (subset_union_left.trans (hcs e))
    have hQh : h '' src (.vertexBall (ends e).2) ⊆ (ct (s e)).source :=
      (section34_image_vertexBall_subset_Q hprep _).trans (subset_union_right.trans (hcs e))
    have hPc := (hDvQ (ends e).1).trans (subset_union_left.trans (hcs e))
    have hQc := (hDvQ (ends e).2).trans (subset_union_right.trans (hcs e))
    have hhc : h '' (src (.vertexBall (ends e).1) ∪ src (.vertexBall (ends e).2)) ⊆
        (ct (s e)).source := by rw [image_union]; exact union_subset hPh hQh
    obtain ⟨K, L, hK, hKim, hKP, hKQ, hKgf, hLs, hLt, hL, hχ⟩ :=
      exists_comparison_map_with_orientation_of_cell_pair
        (hcell (.vertexBall (ends e).1)) (hcell (.vertexBall (ends e).2))
        (hDv (ends e).1) (hDv (ends e).2) (hcell (.splitDisk e))
        (hends e).2.2.symm (hDmeet e) hDP hDQ
        ((hDdBd e).trans inter_subset_left) ((hDdBd e).trans inter_subset_right)
        (hR (ends e).1) (hRim (ends e).1) (hR (ends e).2) (hRim (ends e).2)
        (hRD (ends e).1 e (Or.inl rfl)) (hRD (ends e).2 e (Or.inr rfl))
        (hhcont.mono hsourceU) (hhinj.mono hsourceU)
        (H (ends e).1) (F (ends e).1) (H (ends e).2) (F (ends e).2)
        (hHs _) (hFs _) (hHs _) (hFs _) (hH _) (hF _) (hH _) (hF _)
        (ct (s e)) hhc (union_subset hPc hQc)
        (hsign _ _ (subset_union_left.trans (hcs e)))
        (hsign _ _ (subset_union_right.trans (hcs e)))
    obtain ⟨y, hy⟩ := (hDv (ends e).1).isConnected_interior.nonempty
    have hyO : y ∈ interior (Dv (ends e).1 ∪ Dv (ends e).2) :=
      interior_mono subset_union_left hy
    have hyL : y ∈ L.source := hLs ▸ hyO
    have hyc : y ∈ (ct (s e)).source := hPc (interior_subset hy)
    have hLyc : L y ∈ (ct (s e)).source :=
      union_subset hPc hQc (interior_subset (hLt ▸ L.map_source hyL))
    have hcircle := isPLCirclePositive_chart_iff_chartOrientationParity_eq_zero_of_cell_pair
      (hDv (ends e).1) (hDv (ends e).2) (hDd e) (hDmeet e)
      ((hDdBd e).trans inter_subset_left) ((hDdBd e).trans inter_subset_right)
      hK hKim hKP hKQ (hct e) hPc hQc L hLs hL hyL hyc hLyc
    refine ⟨K, hK, hKim, hKP, hKQ, hKgf, ?_⟩
    apply circleOrientationParity_eq_of_positive_iff
    exact hcircle.trans (by rw [hχ y hyL hyc hLyc])
  choose K hK hKim hKP hKQ hKgf hχ using hpoint
  exact ⟨σ, s, K, fun e => ⟨hct e, hcs e, hK e, hKim e, hKP e, hKQ e, hKgf e, hχ e⟩⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34RelativeEdgeCharacter.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34PositiveReferenceMaps.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea] [FiniteDimensional ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace E3 M₁]
  [MetricSpace M₂] [ChartedSpace E3 M₂]
  [HasGroupoid M₁ (plGroupoid 3)] [HasGroupoid M₂ (plGroupoid 3)]
  {U : Set M₁} {h : M₁ → M₂}
  {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {src srcBd : Section34CutLabelOf 𝒦 𝒦' → Set M₁}
  {Q Dv DvBd : Section34VertexIndex 𝒦 𝒦' → Set M₂}
  {Dd DdBd : Section34EdgeIndex 𝒦 𝒦' → Set M₂}
  {Cp CpBd Cc CcBd Kcore : Section34VertexIndex 𝒦 𝒦' → Set M₁}
  {ends : Section34EdgeIndex 𝒦 𝒦' →
    Section34VertexIndex 𝒦 𝒦' × Section34VertexIndex 𝒦 𝒦'}
  {Sn Tn Aa Ab₀ Ab₁ Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ : Section34EdgeIndex 𝒦 𝒦' → Set M₁}
  {ε : Section34VertexIndex 𝒦 𝒦' → ℝ}
  {G : Section34VertexIndex 𝒦 𝒦' → M₁ → M₂}
  {ct : Section34SimplexIndex 𝒦 3 → OpenPartialHomeomorph M₂ E3}
  {Sd : Section34SimplexIndex 𝒦 3 → Set E3}
  {Sp Tp : Section34EdgeIndex 𝒦 𝒦' → Set M₂} {cnt : Section34EdgeIndex 𝒦 𝒦' → ℕ}
  {Pg : Section34EdgeIndex 𝒦 𝒦' → ℕ → Set M₂}

theorem exists_section34_positive_reference_maps
    (hU : IsOpen U) (hh : Topology.IsEmbedding (U.domRestrict h))
    (hframe : Section34CutFrame U 𝒦 𝒦' src srcBd)
    (htor : Section34OuterTorus 𝒦 𝒦' h Q ct Sd)
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends
      Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁ Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34ConfinedTubePiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀
      Ab₁ Bb Bb₀ Bb₁ Sp Tp cnt Pg G)
    (hDvdef : ∀ w, Dv w = G w '' Cp w \
      ⋃ (e : Section34EdgeIndex 𝒦 𝒦') (_ : (ends e).2 = w),
        interior (G (ends e).1 '' Cp (ends e).1))
    (hDv : ∀ w, IsPLCellOn 3 (Dv w) (DvBd w))
    (hDd : ∀ e, IsPLCellOn 2 (Dd e) (DdBd e))
    (hDmeet : ∀ e, Dv (ends e).1 ∩ Dv (ends e).2 = Dd e)
    (hDdBd : ∀ e, Dd e ⊆ DvBd (ends e).1 ∩ DvBd (ends e).2)
    (hDddisj : ∀ e d, e ≠ d → Disjoint (Dd e) (Dd d))
    (hDvQ : ∀ w, Dv w ⊆ Q w)
    (hQlf : ∀ y ∈ ⋃ w, Q w, ∃ V ∈ 𝓝 y, {w | (Q w ∩ V).Nonempty}.Finite)
    (hDnbhd : (⋃ w, Dv w) ∈ nhdsSet (h '' graphSkeletonSpace 𝒦)) :
    ∃ (R : Section34VertexIndex 𝒦 𝒦' → M₁ → M₂)
      (δ : Section34EdgeIndex 𝒦 𝒦' → M₂ → M₂),
      (∀ w, IsPLHomeomorphInto 3 (R w) (src (.vertexBall w))) ∧
      (∀ w, R w '' src (.vertexBall w) = Dv w) ∧
      (∀ w e, (w = (ends e).1 ∨ w = (ends e).2) → R w '' src (.splitDisk e) = Dd e) ∧
      ∀ e, IsPLHomeomorphInto 3 (δ e) (Dd e) ∧ δ e '' Dd e = Dd e ∧
        EqOn (δ e ∘ R (ends e).2) (R (ends e).1) (src (.splitDisk e)) ∧
        ∀ c : OpenPartialHomeomorph M₂ E3, DdBd e ⊆ c.source →
          IsPLCirclePositive (c '' DdBd e) (c ∘ δ e ∘ c.symm) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hsep⟩ := id hpack
  have hDvsub (w : Section34VertexIndex 𝒦 𝒦') : Dv w ⊆ G w '' Cp w := by
    rw [hDvdef w]
    exact sdiff_subset
  obtain ⟨R, hR, hRim, -, hRD⟩ :=
    exists_section34_reference_ball_maps hframe hprep hDv hDd hDdBd hDddisj
  obtain ⟨σ, s, K, hKdata⟩ := exists_section34_relative_edge_character
    hU hh hframe htor hprep hsep hDvsub hDv hDd hDmeet hDdBd hDvQ hQlf hDnbhd hR hRim hRD
  obtain ⟨-, -, -, -, -, -, -, -, hends, -⟩ := id hprep
  choose b hb hbQ using exists_section34_vertex_chart hframe htor
  have hNpoint (w : Section34VertexIndex 𝒦 𝒦') :
      ∃ N : M₂ → M₂, IsPLHomeomorphInto 3 N (Dv w) ∧ N '' Dv w = Dv w ∧
        ∀ e, (w = (ends e).1 ∨ w = (ends e).2) → N '' Dd e = Dd e ∧
          ∀ c : OpenPartialHomeomorph M₂ E3, DdBd e ⊆ c.source →
            circleOrientationParity (c '' DdBd e) (c ∘ N ∘ c.symm) = σ w := by
    let I := {e : Section34EdgeIndex 𝒦 𝒦' // w = (ends e).1 ∨ w = (ends e).2}
    have _ : Finite I := section34_incident_edges_finite (fun e => (hends e).2.1) w
    obtain ⟨hDi, hDBi, hdisi⟩ := section34_target_vertex_boundary_disks hDd hDdBd hDddisj w
    obtain ⟨N, hN, hNim, hND, -, hNσ⟩ :=
      (hDv w).exists_disk_family_map_with_circle_parity
        (fun i : I => hDi i) (fun i : I => hDBi i) (fun i j hij => hdisi hij)
        (hb w) ((hDvQ w).trans (hbQ w)) (σ w)
    exact ⟨N, hN, hNim, fun e he => ⟨hND ⟨e, he⟩, hNσ ⟨e, he⟩⟩⟩
  choose N hN hNim hND using hNpoint
  let R' := fun w => N w ∘ R w
  have hR' (w : Section34VertexIndex 𝒦 𝒦') :
      IsPLHomeomorphInto 3 (R' w) (src (.vertexBall w)) :=
    (hR w).comp_of_image_eq (by rw [hRim w]; exact hN w)
  have hR'im (w : Section34VertexIndex 𝒦 𝒦') : R' w '' src (.vertexBall w) = Dv w := by
    change (N w ∘ R w) '' src (.vertexBall w) = _
    rw [image_comp, hRim w, hNim w]
  have hR'D (w : Section34VertexIndex 𝒦 𝒦') (e : Section34EdgeIndex 𝒦 𝒦')
      (he : w = (ends e).1 ∨ w = (ends e).2) : R' w '' src (.splitDisk e) = Dd e := by
    change (N w ∘ R w) '' src (.splitDisk e) = _
    rw [image_comp, hRD w e he, (hND w e he).1]
  have hδpoint (e : Section34EdgeIndex 𝒦 𝒦') :
      ∃ δ : M₂ → M₂, IsPLHomeomorphInto 3 δ (Dd e) ∧ δ '' Dd e = Dd e ∧
        EqOn (δ ∘ R' (ends e).2) (R' (ends e).1) (src (.splitDisk e)) ∧
        ∀ c : OpenPartialHomeomorph M₂ E3, DdBd e ⊆ c.source →
          IsPLCirclePositive (c '' DdBd e) (c ∘ δ ∘ c.symm) := by
    obtain ⟨hc, hcs, hK, -, hKP, hKQ, hKgf, hKσ⟩ := hKdata e
    have hD₁ : Dd e ⊆ Dv (ends e).1 :=
      ((hDdBd e).trans inter_subset_left).trans (hDv (ends e).1).boundary_subset
    have hD₂ : Dd e ⊆ Dv (ends e).2 :=
      ((hDdBd e).trans inter_subset_right).trans (hDv (ends e).2).boundary_subset
    have hDc : Dd e ⊆ (ct (s e)).source :=
      (hD₁.trans (hDvQ _)).trans (subset_union_left.trans hcs)
    have hJc := (hDd e).boundary_subset.trans hDc
    have hKD : K e '' Dd e = Dd e := by
      rw [← hDmeet e, hK.injOn.image_inter subset_union_left subset_union_right, hKP, hKQ]
    have hpar : circleOrientationParity (ct (s e) '' DdBd e)
        (ct (s e) ∘ K e ∘ (ct (s e)).symm) =
        circleOrientationParity (ct (s e) '' DdBd e)
          (ct (s e) ∘ N (ends e).1 ∘ (ct (s e)).symm) +
        circleOrientationParity (ct (s e) '' DdBd e)
          (ct (s e) ∘ N (ends e).2 ∘ (ct (s e)).symm) := by
      rw [(hND (ends e).1 e (Or.inl rfl)).2 _ hJc,
        (hND (ends e).2 e (Or.inr rfl)).2 _ hJc]
      exact hKσ
    obtain ⟨δ, hδ, hδim, hδN, hpos⟩ := exists_positive_disk_correction_of_vertex_parities
      (hDd e) ((hN (ends e).1).mono_of_isPLCellOn (hDd e) hD₁)
      ((hN (ends e).2).mono_of_isPLCellOn (hDd e) hD₂)
      (hK.mono_of_isPLCellOn (hDd e) (hD₁.trans subset_union_left))
      (hND (ends e).1 e (Or.inl rfl)).1 (hND (ends e).2 e (Or.inr rfl)).1 hKD hc hDc hpar
    refine ⟨δ, hδ, hδim, ?_, ?_⟩
    · intro x hx
      have hxD : R (ends e).2 x ∈ Dd e :=
        hRD (ends e).2 e (Or.inr rfl) ▸ mem_image_of_mem (R (ends e).2) hx
      exact (hδN hxD).trans (congrArg (N (ends e).1) (hKgf hx))
    · intro c' hJc'
      have hDδ := (hDd e).image hδ
      rw [hδim] at hDδ
      have hJδ := hDδ.boundary_eq (hDd e)
      have hchange := circleOrientationParity_chart_eq (ct (s e)) c' hJc hJc'
        (fun x hx => hJδ ▸ mem_image_of_mem δ hx)
      apply circleOrientationParity_eq_zero_iff.mp
      rw [← hchange]
      exact circleOrientationParity_eq_zero_iff.mpr hpos
  choose δ hδ hδim hδR hδpos using hδpoint
  exact ⟨R', δ, hR', hR'im, hR'D, fun e => ⟨hδ e, hδim e, hδR e, hδpos e⟩⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34PositiveReferenceMaps.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34JointCellMatching.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea] [FiniteDimensional ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace E3 M₁]
  [MetricSpace M₂] [ChartedSpace E3 M₂]
  [HasGroupoid M₁ (plGroupoid 3)] [HasGroupoid M₂ (plGroupoid 3)]
  {U : Set M₁} {h : M₁ → M₂}
  {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {src srcBd : Section34CutLabelOf 𝒦 𝒦' → Set M₁}
  {Q Dv DvBd : Section34VertexIndex 𝒦 𝒦' → Set M₂}
  {Dd DdBd : Section34EdgeIndex 𝒦 𝒦' → Set M₂}
  {Cp CpBd Cc CcBd Kcore : Section34VertexIndex 𝒦 𝒦' → Set M₁}
  {ends : Section34EdgeIndex 𝒦 𝒦' →
    Section34VertexIndex 𝒦 𝒦' × Section34VertexIndex 𝒦 𝒦'}
  {Sn Tn Aa Ab₀ Ab₁ Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ : Section34EdgeIndex 𝒦 𝒦' → Set M₁}
  {ε : Section34VertexIndex 𝒦 𝒦' → ℝ}
  {G : Section34VertexIndex 𝒦 𝒦' → M₁ → M₂}
  {ct : Section34SimplexIndex 𝒦 3 → OpenPartialHomeomorph M₂ E3}
  {Sd : Section34SimplexIndex 𝒦 3 → Set E3}
  {Sp Tp : Section34EdgeIndex 𝒦 𝒦' → Set M₂} {cnt : Section34EdgeIndex 𝒦 𝒦' → ℕ}
  {Pg : Section34EdgeIndex 𝒦 𝒦' → ℕ → Set M₂}

private theorem isPLHomeomorphInto_id_of_cell {M : Type*} [TopologicalSpace M]
    [ChartedSpace E3 M] {d : ℕ} {D J : Set M} (hD : IsPLCellOn d D J) :
    IsPLHomeomorphInto 3 (id : M → M) D := by
  obtain ⟨P, r, u, hr, hu, hDP, -⟩ := hD
  have hi := hu.invFunOn
  have him : Function.invFunOn u P '' (u '' P) = P :=
    hu.injOn.invFunOn_image (Subset.refl P)
  have hself := hi.comp_of_image_eq (by rw [him]; exact hu)
  have heq : EqOn (u ∘ Function.invFunOn u P) id (u '' P) :=
    hu.injOn.bijOn_image.invOn_invFunOn.2
  have hid : IsPLOn 3 3 (id : M → M) (u '' P) := hself.isPLOn.congr heq.symm
  rw [hDP]
  refine ⟨hid, injOn_id _, fun y hy => ⟨id, ?_, fun _ _ => rfl⟩⟩
  have hy' : y ∈ u '' P := by simpa only [image_id] using hy
  rw [image_id]
  change ChartedSpace.LiftPropWithinAt (piecewiseAffineProperty 3 3) id (u '' P) y
  exact hid y hy'

theorem exists_section34_joint_cell_matching
    (hU : IsOpen U) (hh : Topology.IsEmbedding (U.domRestrict h))
    (hframe : Section34CutFrame U 𝒦 𝒦' src srcBd)
    (htor : Section34OuterTorus 𝒦 𝒦' h Q ct Sd)
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends
      Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁ Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34ConfinedTubePiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀
      Ab₁ Bb Bb₀ Bb₁ Sp Tp cnt Pg G)
    (hDvdef : ∀ w, Dv w = G w '' Cp w \
      ⋃ (e : Section34EdgeIndex 𝒦 𝒦') (_ : (ends e).2 = w),
        interior (G (ends e).1 '' Cp (ends e).1))
    (hDv : ∀ w, IsPLCellOn 3 (Dv w) (DvBd w))
    (hDd : ∀ e, IsPLCellOn 2 (Dd e) (DdBd e))
    (hDmeet : ∀ e, Dv (ends e).1 ∩ Dv (ends e).2 = Dd e)
    (hDdBd : ∀ e, Dd e ⊆ DvBd (ends e).1 ∩ DvBd (ends e).2)
    (hDadj : ∀ w w', w ≠ w' → (Dv w ∩ Dv w').Nonempty →
      ∃ e : Section34EdgeIndex 𝒦 𝒦',
        (w = (ends e).1 ∧ w' = (ends e).2) ∨ (w = (ends e).2 ∧ w' = (ends e).1))
    (hDddisj : ∀ e d, e ≠ d → Disjoint (Dd e) (Dd d))
    (hDvQ : ∀ w, Dv w ⊆ Q w)
    (hQlf : ∀ y ∈ ⋃ w, Q w, ∃ V ∈ 𝓝 y, {w | (Q w ∩ V).Nonempty}.Finite)
    (hDnbhd : (⋃ w, Dv w) ∈ nhdsSet (h '' graphSkeletonSpace 𝒦)) :
    ∃ F : Section34VertexIndex 𝒦 𝒦' → M₁ → M₂,
      (∀ w, IsPLHomeomorphInto 3 (F w) (src (.vertexBall w))) ∧
      (∀ w, F w '' src (.vertexBall w) = Dv w) ∧
      (∀ w w', EqOn (F w) (F w') (src (.vertexBall w) ∩ src (.vertexBall w'))) ∧
      (∀ w w', F w '' (src (.vertexBall w) ∩ src (.vertexBall w')) = Dv w ∩ Dv w') ∧
      ∀ w e, (w = (ends e).1 ∨ w = (ends e).2) → F w '' src (.splitDisk e) = Dd e := by
  classical
  obtain ⟨R, δ, hR, hRim, hRD, hδ⟩ := exists_section34_positive_reference_maps
    hU hh hframe htor hprep hpack hDvdef hDv hDd hDmeet hDdBd hDddisj hDvQ hQlf hDnbhd
  obtain ⟨-, -, -, -, -, -, -, -, hends, -⟩ := id hprep
  choose b hb hbQ using exists_section34_vertex_chart hframe htor
  let θ := fun (w : Section34VertexIndex 𝒦 𝒦') (e : Section34EdgeIndex 𝒦 𝒦') =>
    if w = (ends e).1 then id else δ e
  have hθ (w : Section34VertexIndex 𝒦 𝒦') (e : Section34EdgeIndex 𝒦 𝒦') :
      IsPLHomeomorphInto 3 (θ w e) (Dd e) ∧ θ w e '' Dd e = Dd e := by
    by_cases he : w = (ends e).1
    · simpa only [θ, ite_eq_left he, image_id] using
        (show IsPLHomeomorphInto 3 (id : M₂ → M₂) (Dd e) ∧ Dd e = Dd e from
          ⟨isPLHomeomorphInto_id_of_cell (hDd e), rfl⟩)
    · simpa only [θ, ite_eq_right he] using ⟨(hδ e).1, (hδ e).2.1⟩
  have hNpoint (w : Section34VertexIndex 𝒦 𝒦') :
      ∃ N : M₂ → M₂, IsPLHomeomorphInto 3 N (Dv w) ∧ N '' Dv w = Dv w ∧
        ∀ e, (w = (ends e).1 ∨ w = (ends e).2) → EqOn N (θ w e) (Dd e) := by
    let I := {e : Section34EdgeIndex 𝒦 𝒦' // w = (ends e).1 ∨ w = (ends e).2}
    have _ : Finite I := section34_incident_edges_finite (fun e => (hends e).2.1) w
    obtain ⟨hDi, hDBi, hdisi⟩ := section34_target_vertex_boundary_disks hDd hDdBd hDddisj w
    have hpos (i : I) : IsPLCirclePositive (b w '' DdBd i.1) (b w ∘ θ w i.1 ∘ (b w).symm) := by
      have hDib : Dd i.1 ⊆ (b w).source :=
        ((hDBi i).trans (hDv w).boundary_subset).trans ((hDvQ w).trans (hbQ w))
      have hJib := (hDd i.1).boundary_subset.trans hDib
      by_cases hi : w = (ends i.1).1
      · obtain ⟨r, hr, hJ⟩ := (hDd i.1).exists_isPLHomeomorphOn_image_chart (hb w) hDib
        have hS : IsPLSphere 1 (b w '' DdBd i.1) := by
          rw [hJ]
          exact hr.isPLSphere_image_stdSimplexBoundary (n := 1)
        apply (isPLCirclePositive_id hS).of_eqOn
        rintro _ ⟨x, hx, rfl⟩
        simp only [θ, ite_eq_left hi, Function.comp_apply, id_eq]
        exact (b w).right_inv ((b w).map_source (hJib hx))
      · simpa only [θ, ite_eq_right hi] using (hδ i.1).2.2.2 (b w) hJib
    obtain ⟨N, hN, hNim, hND⟩ := (hDv w).exists_extension_of_positive_disk_family
      (fun i : I => hDi i) (fun i : I => hDBi i) (fun i j hij => hdisi hij)
      (hb w) ((hDvQ w).trans (hbQ w)) (fun i : I => (hθ w i.1).1)
      (fun i : I => (hθ w i.1).2) hpos
    exact ⟨N, hN, hNim, fun e he => hND ⟨e, he⟩⟩
  choose N hN hNim hND using hNpoint
  let F := fun w => N w ∘ R w
  have hF (w : Section34VertexIndex 𝒦 𝒦') :
      IsPLHomeomorphInto 3 (F w) (src (.vertexBall w)) :=
    (hR w).comp_of_image_eq (by rw [hRim w]; exact hN w)
  have hFim (w : Section34VertexIndex 𝒦 𝒦') : F w '' src (.vertexBall w) = Dv w := by
    change (N w ∘ R w) '' src (.vertexBall w) = _
    rw [image_comp, hRim w, hNim w]
  have hFD (w : Section34VertexIndex 𝒦 𝒦') (e : Section34EdgeIndex 𝒦 𝒦')
      (he : w = (ends e).1 ∨ w = (ends e).2) : F w '' src (.splitDisk e) = Dd e := by
    change (N w ∘ R w) '' src (.splitDisk e) = _
    rw [image_comp, hRD w e he, (hND w e he).image_eq, (hθ w e).2]
  have hedge (e : Section34EdgeIndex 𝒦 𝒦') :
      EqOn (F (ends e).1) (F (ends e).2) (src (.splitDisk e)) := by
    intro x hx
    have hx₁ : R (ends e).1 x ∈ Dd e :=
      hRD (ends e).1 e (Or.inl rfl) ▸ mem_image_of_mem (R (ends e).1) hx
    have hx₂ : R (ends e).2 x ∈ Dd e :=
      hRD (ends e).2 e (Or.inr rfl) ▸ mem_image_of_mem (R (ends e).2) hx
    have h₁ := hND (ends e).1 e (Or.inl rfl) hx₁
    have h₂ := hND (ends e).2 e (Or.inr rfl) hx₂
    simp only [θ, ite_eq_left rfl, id_eq] at h₁
    simp only [θ, ite_eq_right (hends e).1.symm] at h₂
    exact h₁.trans (((hδ e).2.2.1 hx).symm.trans h₂.symm)
  have hcompat (w w' : Section34VertexIndex 𝒦 𝒦') :
      EqOn (F w) (F w') (src (.vertexBall w) ∩ src (.vertexBall w')) := by
    by_cases hww : w = w'
    · subst w'
      exact eqOn_refl _ _
    · intro x hx
      obtain ⟨e, he, horder⟩ := exists_section34Edge_of_vertex_inter_nonempty
        hframe ends (fun e => (hends e).2.1) hww ⟨x, hx⟩
      have hxD : x ∈ src (.splitDisk e) := he.symm ▸ hx
      rcases horder with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hedge e hxD
      · exact (hedge e hxD).symm
  refine ⟨F, hF, hFim, hcompat, ?_, hFD⟩
  intro w w'
  apply Subset.antisymm
  · rintro y ⟨x, hx, rfl⟩
    refine ⟨hFim w ▸ mem_image_of_mem (F w) hx.1, ?_⟩
    rw [hcompat w w' hx]
    exact hFim w' ▸ mem_image_of_mem (F w') hx.2
  · intro y hy
    by_cases hww : w = w'
    · subst w'
      simpa only [inter_self, hFim] using hy.1
    · obtain ⟨e, horder⟩ := hDadj w w' hww ⟨y, hy⟩
      rcases horder with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [← (hends e).2.2, hFD _ e (Or.inl rfl), ← hDmeet e]
        exact hy
      · rw [inter_comm (src (.vertexBall (ends e).2)), ← (hends e).2.2,
          hFD _ e (Or.inr rfl), ← hDmeet e]
        exact ⟨hy.2, hy.1⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34JointCellMatching.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34EdgeMatchingLeaf.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

section Leaves

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea] [FiniteDimensional ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
  [MetricSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂] {U W : Set M₁} {h : M₁ → M₂}
  {η ψ : M₁ → ℝ} {H : Finset Ea → Set M₂}
  {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {src srcBd : Section34CutLabelOf 𝒦 𝒦' → Set M₁}
  {Q : Section34VertexIndex 𝒦 𝒦' → Set M₂}
  {Cp CpBd Cc CcBd Kcore : Section34VertexIndex 𝒦 𝒦' → Set M₁}
  {ε : Section34VertexIndex 𝒦 𝒦' → ℝ}
  {ct : Section34SimplexIndex 𝒦 3 → OpenPartialHomeomorph M₂ (EuclideanSpace ℝ (Fin 3))}
  {Sd : Section34SimplexIndex 𝒦 3 → Set (EuclideanSpace ℝ (Fin 3))}
  {ends : Section34EdgeIndex 𝒦 𝒦' →
    Section34VertexIndex 𝒦 𝒦' × Section34VertexIndex 𝒦 𝒦'}
  {Sn Tn Aa Ab₀ Ab₁ Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ : Section34EdgeIndex 𝒦 𝒦' → Set M₁}
  {Sp Tp : Section34EdgeIndex 𝒦 𝒦' → Set M₂} {cnt : Section34EdgeIndex 𝒦 𝒦' → ℕ}
  {Pg : Section34EdgeIndex 𝒦 𝒦' → ℕ → Set M₂}
  {G : Section34VertexIndex 𝒦 𝒦' → M₁ → M₂}

theorem exists_section34EdgeMatching [T2Space M₁] [SecondCountableTopology M₁]
    [SecondCountableTopology M₂] [HasGroupoid M₁ (plGroupoid 3)] [HasGroupoid M₂ (plGroupoid 3)]
    (hU : IsOpen U) (hh : Topology.IsEmbedding (U.domRestrict h))
    (hframe : Section34CutFrame U 𝒦 𝒦' src srcBd)
    (hN : IsLocallyFiniteRegularNeighborhoodOf (n := 3) (section34CutNeighborhood src)
      (graphSkeletonSpace 𝒦) U)
    (hQsep : ∀ (w : Section34VertexIndex 𝒦 𝒦') (s : Section34SimplexIndex 𝒦 3),
      (Q w ∩ h '' simplexBody 𝒦 s.1).Nonempty → Section34Incident w.1 s.1)
    (hQlf : ∀ y ∈ ⋃ w, Q w, ∃ V ∈ 𝓝 y, {w | (Q w ∩ V).Nonempty}.Finite)
    (htor : Section34OuterTorus 𝒦 𝒦' h Q ct Sd)
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34ConfinedTubePiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀
      Ab₁ Bb Bb₀ Bb₁ Sp Tp cnt Pg G)
    (Dv DvBd : Section34VertexIndex 𝒦 𝒦' → Set M₂)
    (Dd DdBd : Section34EdgeIndex 𝒦 𝒦' → Set M₂)
    (hDvdef : ∀ w, Dv w = G w '' Cp w \
      ⋃ (e : Section34EdgeIndex 𝒦 𝒦') (_ : (ends e).2 = w),
        interior (G (ends e).1 '' Cp (ends e).1))
    (hDv : ∀ w, IsPLCellOn 3 (Dv w) (DvBd w))
    (hDd : ∀ e, IsPLCellOn 2 (Dd e) (DdBd e))
    (hDmeet : ∀ e, Dv (ends e).1 ∩ Dv (ends e).2 = Dd e)
    (hDdBd : ∀ e, Dd e ⊆ DvBd (ends e).1 ∩ DvBd (ends e).2)
    (hDadj : ∀ w w', w ≠ w' → (Dv w ∩ Dv w').Nonempty → ∃ e : Section34EdgeIndex 𝒦 𝒦',
      (w = (ends e).1 ∧ w' = (ends e).2) ∨ (w = (ends e).2 ∧ w' = (ends e).1))
    (hDddisj : ∀ e d, e ≠ d → Disjoint (Dd e) (Dd d))
    (hDvQ : ∀ w, Dv w ⊆ Q w)
    (hDnbhd : (⋃ w, Dv w) ∈ nhdsSet (h '' graphSkeletonSpace 𝒦)) :
    ∃ G' : Section34VertexIndex 𝒦 𝒦' → M₁ → M₂,
      (∀ w, IsPLHomeomorphInto 3 (G' w) (src (.vertexBall w))) ∧
        (∀ w, G' w '' src (.vertexBall w) = Dv w) ∧
        (∀ w w', EqOn (G' w) (G' w') (src (.vertexBall w) ∩ src (.vertexBall w'))) ∧
        (∀ w w', G' w '' (src (.vertexBall w) ∩ src (.vertexBall w')) =
          G' w '' src (.vertexBall w) ∩ G' w' '' src (.vertexBall w')) ∧
        (∀ s : Section34SimplexIndex 𝒦 3, h '' simplexRim 𝒦 s.1 ⊆
          interior (section34FaceTorus (fun w => G' w '' src (.vertexBall w)) s)) ∧
        ∀ s : Section34SimplexIndex 𝒦 3,
          ∃ (S₁ Te : Set (EuclideanSpace ℝ (Fin 3)))
            (Φ : section34FaceTorus (fun w => G' w '' src (.vertexBall w)) s ≃ₜ Te),
            section34FaceTorus (fun w => G' w '' src (.vertexBall w)) s ⊆ (ct s).source ∧
              (∀ y : section34FaceTorus (fun w => G' w '' src (.vertexBall w)) s,
                (Φ y : EuclideanSpace ℝ (Fin 3)) = ct s (y : M₂)) ∧
              (∀ y : section34FaceTorus (fun w => G' w '' src (.vertexBall w)) s,
                (y : M₂) ∈ h '' simplexRim 𝒦 s.1 ↔
                  (Φ y : EuclideanSpace ℝ (Fin 3)) ∈ ct s '' (h '' simplexRim 𝒦 s.1)) ∧
              IsTopologicalSolidTorus S₁ ∧ IsCombinatorialSolidTorus Te ∧
              S₁ ⊆ interior Te ∧ Te ⊆ interior (Sd s) ∧
              IsToroidalShell (closure (Sd s \ S₁)) (frontier S₁) (frontier (Sd s)) ∧
              IsSpine S₁ (ct s '' (h '' simplexRim 𝒦 s.1)) ∧
              ct s '' (h '' simplexRim 𝒦 s.1) ⊆ Te := by
  let _ := hN
  let _ := (inferInstance : SecondCountableTopology M₁)
  let _ := (inferInstance : SecondCountableTopology M₂)
  obtain ⟨F, hF, hFim, hcompat, hinter, -⟩ := exists_section34_joint_cell_matching
    hU hh hframe htor hprep hpack hDvdef hDv hDd hDmeet hDdBd hDadj hDddisj hDvQ hQlf hDnbhd
  have himages : (fun w => F w '' src (.vertexBall w)) = Dv := funext hFim
  refine ⟨F, hF, hFim, hcompat, ?_, ?_, ?_⟩
  · intro w w'
    rw [hFim w, hFim w']
    exact hinter w w'
  · rw [himages]
    exact face_rim_subset_interior_of_deleted_family hQsep hQlf htor hDv hDvQ hDnbhd
  · rw [himages]
    obtain ⟨-, -, -, -, -, -, -, -, hends, -⟩ := id hprep
    exact exists_nested_torus_of_deleted_family hframe.2.1 hframe.2.2.1
      (fun e => (hends e).2.1) hQsep hQlf htor hDv hDd hDmeet hDadj hDddisj hDvQ hDnbhd

end Leaves

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34EdgeMatchingLeaf.lean ======
