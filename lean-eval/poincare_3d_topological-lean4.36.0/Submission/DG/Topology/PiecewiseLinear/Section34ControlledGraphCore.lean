-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/LocallyFiniteIncidentNeighborhood.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34IncidentBufferSubdivision.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34GraphRegularNeighborhood.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34GraphRefinementControl.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34BufferedGraphSubdivision.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34ControlledGraphCore.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Topology.LocallyFinite
import Submission.DG.Topology.PiecewiseLinear.Section34GraphNeighborhoodSubdivision
import Submission.DG.Topology.PiecewiseLinear.DerivedExhaustionRegularNeighborhood
import Submission.DG.Topology.PiecewiseLinear.Section34ControlledVertexCells

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/LocallyFiniteIncidentNeighborhood.lean ======
section


open Set Topology

theorem LocallyFinite.exists_isOpen_mem_subset_of_inter_nonempty
    {ι X : Type*} [TopologicalSpace X] {F O : ι → Set X}
    (hF : LocallyFinite F) (hclosed : ∀ i, IsClosed (F i)) {x : X}
    (hO : ∀ i, x ∈ F i → O i ∈ 𝓝 x) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧
      ∀ i, (V ∩ F i).Nonempty → x ∈ F i ∧ V ⊆ O i := by
  have hgood : (⋂ i ∈ {i | x ∈ F i}, O i) ∈ 𝓝 x :=
    Filter.biInter_mem (hF.point_finite x) |>.mpr hO
  obtain ⟨V, hVsub, hVopen, hxV⟩ := mem_nhds_iff.mp
    (Filter.inter_mem (hF.iInter_compl_mem_nhds hclosed x) hgood)
  refine ⟨V, hVopen, hxV, fun i hi => ?_⟩
  have hxi : x ∈ F i := by
    by_contra hxi
    obtain ⟨y, hyV, hyF⟩ := hi
    exact mem_iInter₂.mp (hVsub hyV).1 i hxi hyF
  exact ⟨hxi, fun y hy => mem_iInter₂.mp (hVsub hy).2 i hxi⟩

theorem LocallyFinite.exists_isOpen_cover_with_incident_buffers
    {ι X : Type*} [TopologicalSpace X] {F O : ι → Set X} {C : Set X}
    (hF : LocallyFinite F) (hclosed : ∀ i, IsClosed (F i)) (hC : IsClosed C)
    (hO : ∀ i, IsOpen (O i)) (hCO : ∀ i, C ∩ F i ⊆ O i) :
    ∃ V : Option C → Set X, (∀ j, IsOpen (V j)) ∧ (⋃ j, V j) = univ ∧
      ∀ j i, (V j ∩ C ∩ F i).Nonempty → V j ⊆ O i := by
  choose V hV hxV hinc using fun x : C =>
    hF.exists_isOpen_mem_subset_of_inter_nonempty hclosed
      (fun i hi => (hO i).mem_nhds (hCO i ⟨x.2, hi⟩))
  let W : Option C → Set X := fun j => j.elim Cᶜ V
  refine ⟨W, ?_, ?_, ?_⟩
  · intro j
    cases j with
    | none => exact hC.isOpen_compl
    | some x => exact hV x
  · apply eq_univ_of_forall
    intro x
    by_cases hx : x ∈ C
    · exact mem_iUnion.mpr ⟨some ⟨x, hx⟩, hxV ⟨x, hx⟩⟩
    · exact mem_iUnion.mpr ⟨none, hx⟩
  · intro j i hi
    cases j with
    | none =>
        obtain ⟨x, ⟨hxW, hxC⟩, -⟩ := hi
        exact False.elim (hxW hxC)
    | some x =>
        exact (hinc x i (hi.mono (s := W (some x) ∩ C ∩ F i) (t := V x ∩ F i)
          (fun _ hy => ⟨hy.1.1, hy.2⟩))).2
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/LocallyFiniteIncidentNeighborhood.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34IncidentBufferSubdivision.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]
  {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {U : Set M}

theorem graphSkeletonSpace_inter_simplexBody_eq_simplexRim
    (𝒦 : LocallyFinitePLPieceIn Ea 3 M U) (s : Section34SimplexIndex 𝒦 3) :
    graphSkeletonSpace 𝒦 ∩ simplexBody 𝒦 s.1 = simplexRim 𝒦 s.1 := by
  classical
  apply Subset.antisymm
  · rintro y ⟨hyΓ, a, ha, hay⟩
    obtain ⟨t, ht, b, hb, hby⟩ := mem_iUnion₂.mp hyΓ
    have hab : a = b := 𝒦.bijOn.injOn (𝒦.complex.convexHull_subset_space s.2.1 ha)
      (𝒦.complex.convexHull_subset_space ht.1 hb) (hay.trans hby.symm)
    have hsmall : (s.1 ∩ t).card < s.1.card :=
      lt_of_le_of_lt (Finset.card_le_card Finset.inter_subset_right)
        (by have := ht.2; have := s.2.2; omega)
    refine mem_iUnion₂.mpr ⟨s.1 ∩ t,
      Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, ?_⟩, a, ?_, hay⟩
    · exact fun h => (ne_of_lt hsmall) (congrArg Finset.card h)
    · simpa only [Finset.coe_inter] using
        𝒦.complex.inter_subset_convexHull s.2.1 ht.1 ⟨ha, hab ▸ hb⟩
  · intro y hy
    obtain ⟨t, ht, a, ha, rfl⟩ := mem_iUnion₂.mp hy
    have hne : t.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.coe_empty, convexHull_empty] at ha
      exact ha
    have hface := 𝒦.complex.down_closed s.2.1 ht.1 hne
    have hcard : t.card ≤ 2 := by have hlt := Finset.card_lt_card ht; omega
    exact ⟨mem_iUnion₂.mpr ⟨t, ⟨hface, hcard⟩, a, ha, rfl⟩,
      a, convexHull_mono (Finset.coe_subset.mpr ht.1) ha, rfl⟩

theorem exists_graph_subdivision_with_incident_buffer_control
    [FiniteDimensional ℝ Ea] [T2Space M] {ι : Type*} {W : Set M}
    (hU : IsOpen U) (𝒦 : LocallyFinitePLPieceIn Ea 3 M U)
    (h𝒦 : IsCombinatorialManifold 3 𝒦.complex) (hW : IsOpen W)
    (hΓW : graphSkeletonSpace 𝒦 ⊆ W)
    (B : Section34SimplexIndex 𝒦 3 → Set M) (hB : ∀ s, IsOpen (B s))
    (hrim : ∀ s, simplexRim 𝒦 s.1 ⊆ B s)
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
      (∀ w : Section34VertexIndex 𝒦 𝒦', Section34CarrierSupport 𝒦' w.1 ⊆ W) ∧
      ∀ (w : Section34VertexIndex 𝒦 𝒦') (s : Section34SimplexIndex 𝒦 3),
        Section34Incident w.1 s.1 → Section34CarrierSupport 𝒦' w.1 ⊆ B s := by
  classical
  let F : Section34SimplexIndex 𝒦 3 → Set U := fun s =>
    (Subtype.val : U → M) ⁻¹' simplexBody 𝒦 s.1
  let C : Set U := (Subtype.val : U → M) ⁻¹' graphSkeletonSpace 𝒦
  have hF : LocallyFinite F := by
    let f : Section34SimplexIndex 𝒦 3 → 𝒦.complex.faces := fun s => ⟨s.1, s.2.1⟩
    apply (locallyFinite_simplexBody_subtype 𝒦).comp_injective (g := f)
    intro s t h
    exact Subtype.ext (congrArg (fun r : 𝒦.complex.faces => r.1) h)
  have hclosed : ∀ s, IsClosed (F s) := fun s =>
    ((s.1.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).image_of_continuousOn
      (𝒦.continuousOn.mono (𝒦.complex.convexHull_subset_space s.2.1))).isClosed.preimage
        continuous_subtype_val
  obtain ⟨V, hV, hVcover, hVB⟩ := hF.exists_isOpen_cover_with_incident_buffers hclosed
    (isClosed_graphSkeletonSpace_subtype 𝒦)
    (fun s => (hB s).preimage continuous_subtype_val)
    (fun s x hx => hrim s ((graphSkeletonSpace_inter_simplexBody_eq_simplexRim 𝒦 s).subset hx))
  let A : Option C × ι → Set M := fun j => (Subtype.val '' V j.1) ∩ O j.2
  have hA : ∀ j, IsOpen (A j) := fun j =>
    (hU.isOpenMap_subtype_val _ (hV j.1)).inter (hO j.2)
  have hAcov : U ⊆ ⋃ j, A j := by
    intro x hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hVcover.symm ▸ mem_univ (⟨x, hx⟩ : U))
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover hx)
    exact mem_iUnion.mpr ⟨(j, i), ⟨⟨x, hx⟩, hj, rfl⟩, hi⟩
  obtain ⟨𝒦', car, hsub, hmap, hman, hsmall, hcar, hbody, hsupp, hfin, hW'⟩ :=
    exists_graph_subdivision_with_finite_carrier_assignment hU 𝒦 h𝒦 hW hΓW A hA hAcov
  refine ⟨𝒦', car, hsub, hmap, hman, ?_, hcar, hbody, hsupp, hfin, hW', ?_⟩
  · intro s hs
    obtain ⟨j, hj⟩ := hsmall s hs
    exact ⟨j.2, hj.trans inter_subset_right⟩
  · intro w s hws
    obtain ⟨j, hj⟩ := hsmall w.1 w.2.1
    obtain ⟨p, hp⟩ := 𝒦'.complex.nonempty_of_mem_faces w.2.1
    have hpbody : 𝒦'.map p ∈ simplexBody 𝒦' w.1 :=
      mem_image_of_mem _ (subset_convexHull ℝ _ hp)
    have hpsupp : 𝒦'.map p ∈ Section34CarrierSupport 𝒦' w.1 :=
      mem_iUnion₂.mpr ⟨p, hp, mem_iUnion₂.mpr ⟨w.1, ⟨w.2.1, hp⟩, hpbody⟩⟩
    obtain ⟨q, hqV, hq⟩ := (hj hpsupp).1
    have hqC : q ∈ C := by
      change (q : M) ∈ graphSkeletonSpace 𝒦
      rw [hq]
      exact w.2.2.2 hpbody
    have hqF : q ∈ F s := by
      change (q : M) ∈ simplexBody 𝒦 s.1
      rw [hq, hmap]
      exact ⟨p, hws hp, rfl⟩
    have hbuffer := hVB j.1 s ⟨q, ⟨hqV, hqC⟩, hqF⟩
    intro x hx
    obtain ⟨q', hq'V, rfl⟩ := (hj hx).1
    exact hbuffer hq'V

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34IncidentBufferSubdivision.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34GraphRegularNeighborhood.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea] [FiniteDimensional ℝ Ea]
  {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {U : Set M}

open Classical in
theorem isLocallyFiniteRegularNeighborhoodOf_section34GraphVertexCells
    {𝒦 𝒦₀ 𝒦' : LocallyFinitePLPieceIn Ea 3 M U}
    (hU : IsOpen U) (h𝒦₀ : IsCombinatorialManifoldWithBoundary 3 𝒦₀.complex)
    (hsub : IsSubdivision 𝒦'.complex 𝒦.complex) (hmap : 𝒦'.map = 𝒦.map)
    (hderived : 𝒦'.complex = secondDerived 𝒦₀.complex) (hmap₀ : 𝒦'.map = 𝒦₀.map) :
    IsLocallyFiniteRegularNeighborhoodOf (n := 3)
      (⋃ w : Section34VertexIndex 𝒦 𝒦', section34GraphVertexCell 𝒦 𝒦' w)
      (graphSkeletonSpace 𝒦) U := by
  let L := restrict 𝒦'.complex (𝒦'.map ⁻¹' graphSkeletonSpace 𝒦)
  have hL : L.faces ⊆ (secondDerived 𝒦₀.complex).faces := by
    rw [← hderived]
    exact restrict_faces_subset _ _
  have hcore := isSubdivision_restrict_preimage_graphSkeletonSpace hsub hmap
  have hcard : ∀ s ∈ L.faces, s.card ≤ 2 := fun s hs => hcore.card_le
    (fun t ht => ((mem_restrict_preimage_graphSkeletonSpace_iff 𝒦).mp ht).2) hs
  have himage : 𝒦'.map '' L.space = graphSkeletonSpace 𝒦 := by
    rw [show L.space = (restrict 𝒦.complex (𝒦.map ⁻¹' graphSkeletonSpace 𝒦)).space
      from hcore.space_eq, hmap, image_restrict_preimage_graphSkeletonSpace]
  have hN := 𝒦₀.isLocallyFiniteRegularNeighborhoodOf_secondDerived hU h𝒦₀ L hL hcard
  rw [← hderived, ← hmap₀, himage] at hN
  rw [iUnion_section34GraphVertexCell]
  exact hN

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34GraphRegularNeighborhood.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34GraphRefinementControl.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] {U : Set X}

theorem exists_section34_graph_refinement_control
    {K T R : LocallyFinitePLPieceIn E 3 X U}
    (hT : IsSubdivision T.complex K.complex) (hTm : T.map = K.map)
    (hR : IsSubdivision R.complex T.complex) (hRm : R.map = T.map) :
    ∃ a : Section34VertexIndex K R → Section34VertexIndex K T,
      (∀ w, Section34CarrierSupport R w.1 ⊆ Section34CarrierSupport T (a w).1) ∧
      ∀ w t, t ∈ K.complex.faces → Section34Incident w.1 t →
        Section34Incident (a w).1 t := by
  classical
  have hvertex (w : Section34VertexIndex K R) :
      ∃ v : Section34VertexIndex K T,
        Section34CarrierSupport R w.1 ⊆ Section34CarrierSupport T v.1 ∧
        ∀ t ∈ K.complex.faces, Section34Incident w.1 t → Section34Incident v.1 t := by
    obtain ⟨p, hwp⟩ := Finset.card_eq_one.mp w.2.2.1
    have hpw : p ∈ w.1 := by rw [hwp]; exact Finset.mem_singleton_self p
    have hpR : p ∈ R.complex.space :=
      R.complex.convexHull_subset_space w.2.1 (subset_convexHull ℝ _ hpw)
    have hpT : p ∈ T.complex.space := hR.space_eq.subset hpR
    let s := carrierFace T.complex p
    have hs : s ∈ T.complex.faces := carrierFace_mem hpT
    have hps : p ∈ openSimplex s := mem_openSimplex_carrierFace hpT
    have hpGraph : R.map p ∈ graphSkeletonSpace K :=
      w.2.2.2 ⟨p, subset_convexHull ℝ _ hpw, rfl⟩
    obtain ⟨t, ⟨ht, hcard⟩, q, hqt, hqp⟩ := mem_iUnion₂.mp hpGraph
    have hqp' : q = p := K.bijOn.injOn (K.complex.convexHull_subset_space ht hqt)
      (hT.space_eq.subset hpT) (by simpa only [hRm, hTm] using hqp)
    have hst := hT.convexHull_subset_of_mem_openSimplex ht hs hps (hqp' ▸ hqt)
    have hsGraph : simplexBody T s ⊆ graphSkeletonSpace K := by
      rintro _ ⟨x, hx, rfl⟩
      exact mem_iUnion₂.mpr ⟨t, ⟨ht, hcard⟩, x, hst hx, (congrFun hTm x).symm⟩
    obtain ⟨v, hvs⟩ := T.complex.nonempty_of_mem_faces hs
    let v' : Section34VertexIndex K T := ⟨{v},
      T.complex.down_closed hs (Finset.singleton_subset_iff.mpr hvs)
        (Finset.singleton_nonempty v), by simp,
      (image_mono (convexHull_mono (by simpa using hvs))).trans hsGraph⟩
    refine ⟨v', ?_, ?_⟩
    · intro x hx
      obtain ⟨p', hp', hx⟩ := mem_iUnion₂.mp hx
      obtain ⟨r, hr, y, hyr, hyx⟩ := mem_iUnion₂.mp hx
      have hpp : p' = p := by simpa only [hwp, Finset.coe_singleton, mem_singleton_iff] using hp'
      subst p'
      obtain ⟨u, hu, hru⟩ := hR.exists_face_subset hr.1
      have hsu : s ⊆ u := carrierFace_subset hpT hu
        (hru (subset_convexHull ℝ _ hr.2))
      exact mem_iUnion₂.mpr ⟨v, by simp [v'], mem_iUnion₂.mpr
        ⟨u, ⟨hu, hsu hvs⟩, y, hru hyr, by rw [← hRm]; exact hyx⟩⟩
    · intro u hu hwu
      have hsu := hT.convexHull_subset_of_mem_openSimplex hu hs hps (hwu hpw)
      have hvu := hsu (subset_convexHull ℝ _ hvs)
      simpa only [v', Section34Incident, Finset.coe_singleton, singleton_subset_iff] using hvu
  choose a hs hi using hvertex
  exact ⟨a, hs, hi⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34GraphRefinementControl.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34BufferedGraphSubdivision.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u v

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea] [FiniteDimensional ℝ Ea]
  {M₁ : Type u} [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
  [T2Space M₁] {M₂ : Type v} [PseudoMetricSpace M₂] {U W : Set M₁} {h : M₁ → M₂}

theorem exists_graph_subdivision_with_image_diameter_and_buffer_control
    (hU : IsOpen U) (𝒦 : LocallyFinitePLPieceIn Ea 3 M₁ U)
    (h𝒦 : IsCombinatorialManifold 3 𝒦.complex) (hW : IsOpen W)
    (hΓW : graphSkeletonSpace 𝒦 ⊆ W) (hh : ContinuousOn h U)
    (B : Section34SimplexIndex 𝒦 3 → Set M₁) (hB : ∀ s, IsOpen (B s))
    (hrim : ∀ s, simplexRim 𝒦 s.1 ⊆ B s)
    (ψ : M₁ → ℝ) (hψc : ContinuousOn ψ U) (hψpos : ∀ x ∈ U, 0 < ψ x) :
    ∃ (𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U)
      (car : Section34VertexIndex 𝒦 𝒦' → Finset Ea),
      IsSubdivision 𝒦'.complex 𝒦.complex ∧ 𝒦'.map = 𝒦.map ∧
      IsCombinatorialManifold 3 𝒦'.complex ∧
      (∀ w, car w ∈ 𝒦.complex.faces) ∧
      (∀ w, simplexBody 𝒦' w.1 ⊆ simplexBody 𝒦 (car w)) ∧
      (∀ w, Section34CarrierSupport 𝒦' w.1 ⊆ Section34CarrierSupport 𝒦 (car w)) ∧
      (∀ t : Finset Ea, {w | car w = t}.Finite) ∧
      (∀ w : Section34VertexIndex 𝒦 𝒦', Section34CarrierSupport 𝒦' w.1 ⊆ W) ∧
      (∀ (w : Section34VertexIndex 𝒦 𝒦') (s : Section34SimplexIndex 𝒦 3),
        Section34Incident w.1 s.1 → Section34CarrierSupport 𝒦' w.1 ⊆ B s) ∧
      ∀ s ∈ 𝒦'.complex.faces, ∀ x ∈ Section34CarrierSupport 𝒦' s,
        ∀ y ∈ Section34CarrierSupport 𝒦' s, ∀ z ∈ Section34CarrierSupport 𝒦' s,
          dist (h y) (h z) < ψ x := by
  let O : U → Set M₁ := fun p =>
    (U ∩ h ⁻¹' Metric.ball (h p) (ψ p / 8)) ∩ (U ∩ ψ ⁻¹' Ioi (ψ p / 2))
  have hO : ∀ p, IsOpen (O p) := fun p =>
    (hh.isOpen_inter_preimage hU Metric.isOpen_ball).inter
      (hψc.isOpen_inter_preimage hU isOpen_Ioi)
  have hcover : U ⊆ ⋃ p, O p := by
    intro x hx
    refine mem_iUnion.mpr ⟨⟨x, hx⟩, ⟨hx, ?_⟩, hx, ?_⟩
    · change dist (h x) (h x) < ψ x / 8
      rw [dist_self]
      exact div_pos (hψpos x hx) (by norm_num)
    · change ψ x / 2 < ψ x
      linarith [hψpos x hx]
  obtain ⟨𝒦', car, hsub, hmap, hman, hsmall, hcar, hbody, hsupp, hfin, hW', hbuffer⟩ :=
    exists_graph_subdivision_with_incident_buffer_control hU 𝒦 h𝒦 hW hΓW
      B hB hrim O hO hcover
  refine ⟨𝒦', car, hsub, hmap, hman, hcar, hbody, hsupp, hfin, hW', hbuffer, ?_⟩
  intro s hs x hx y hy z hz
  obtain ⟨p, hp⟩ := hsmall s hs
  have hyball : dist (h y) (h p) < ψ p / 8 := (hp hy).1.2
  have hzball : dist (h z) (h p) < ψ p / 8 := (hp hz).1.2
  have hxscale : ψ p / 2 < ψ x := (hp hx).2.2
  have hpos : 0 < ψ p := hψpos p p.2
  calc
    dist (h y) (h z) ≤ dist (h y) (h p) + dist (h z) (h p) := by
      simpa only [dist_comm (h p) (h z)] using dist_triangle (h y) (h p) (h z)
    _ < ψ x := by linarith

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34BufferedGraphSubdivision.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34ControlledGraphCore.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u v

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea] [FiniteDimensional ℝ Ea]
  {M₁ : Type u} [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
  [T2Space M₁] {M₂ : Type v} [PseudoMetricSpace M₂] {U W : Set M₁} {h : M₁ → M₂}

theorem exists_section34_controlled_graph_core
    (hU : IsOpen U) (𝒦 : LocallyFinitePLPieceIn Ea 3 M₁ U)
    (h𝒦 : IsCombinatorialManifold 3 𝒦.complex) (hW : IsOpen W)
    (hΓW : graphSkeletonSpace 𝒦 ⊆ W) (hh : ContinuousOn h U)
    (B : Section34SimplexIndex 𝒦 3 → Set M₁) (hB : ∀ s, IsOpen (B s))
    (hrim : ∀ s, simplexRim 𝒦 s.1 ⊆ B s)
    (ψ : M₁ → ℝ) (hψc : ContinuousOn ψ U) (hψpos : ∀ x ∈ U, 0 < ψ x) :
    ∃ (𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U)
      (car : Section34VertexIndex 𝒦 𝒦' → Finset Ea),
      IsSubdivision 𝒦'.complex 𝒦.complex ∧ 𝒦'.map = 𝒦.map ∧
      IsCombinatorialManifold 3 𝒦'.complex ∧
      (∀ w, IsPLCellOn 3 (section34GraphVertexCell 𝒦 𝒦' w)
        (section34GraphVertexBoundary 𝒦 𝒦' w)) ∧
      IsLocallyFiniteRegularNeighborhoodOf (n := 3)
        (⋃ w, section34GraphVertexCell 𝒦 𝒦' w) (graphSkeletonSpace 𝒦) U ∧
      (⋃ w, section34GraphVertexCell 𝒦 𝒦' w) ⊆ W ∧
      (∀ x ∈ U, ∃ V ∈ 𝓝 x, {w : Section34VertexIndex 𝒦 𝒦' |
        (section34GraphVertexCell 𝒦 𝒦' w ∩ V).Nonempty}.Finite) ∧
      (∀ w, simplexBody 𝒦' w.1 ⊆ section34GraphVertexCell 𝒦 𝒦' w) ∧
      (∀ w, section34GraphVertexCell 𝒦 𝒦' w ⊆ Section34CarrierSupport 𝒦' w.1) ∧
      (∀ w, car w ∈ 𝒦.complex.faces) ∧
      (∀ w, simplexBody 𝒦' w.1 ⊆ simplexBody 𝒦 (car w)) ∧
      (∀ w, section34GraphVertexCell 𝒦 𝒦' w ⊆ Section34CarrierSupport 𝒦 (car w)) ∧
      (∀ t : Finset Ea, {w | car w = t}.Finite) ∧
      (∀ w t, t ∈ 𝒦.complex.faces →
        ((section34GraphVertexCell 𝒦 𝒦' w ∩ simplexBody 𝒦 t).Nonempty ↔
          Section34Incident w.1 t)) ∧
      (∀ w t, t ∈ 𝒦.complex.faces → Section34Incident w.1 t →
        section34GraphVertexCell 𝒦 𝒦' w ⊆ Section34CarrierSupport 𝒦 t) ∧
      (∀ (w : Section34VertexIndex 𝒦 𝒦') (s : Section34SimplexIndex 𝒦 3),
        Section34Incident w.1 s.1 → section34GraphVertexCell 𝒦 𝒦' w ⊆ B s) ∧
      ∀ w, ∀ x ∈ section34GraphVertexCell 𝒦 𝒦' w,
        ∀ y ∈ section34GraphVertexCell 𝒦 𝒦' w, ∀ z ∈ section34GraphVertexCell 𝒦 𝒦' w,
          dist (h y) (h z) < ψ x := by
  classical
  obtain ⟨𝒦₀, _, hsub₀, hmap₀, hman₀, _, _, _, _, hW₀, hB₀, hsmall₀⟩ :=
    exists_graph_subdivision_with_image_diameter_and_buffer_control hU 𝒦 h𝒦 hW hΓW hh
      B hB hrim ψ hψc hψpos
  let 𝒦' := 𝒦₀.subdivide (secondDerived 𝒦₀.complex)
    (secondDerived_isSubdivision 𝒦₀.complex) 𝒦₀.locallyFinite_secondDerived
  have hsub' : IsSubdivision 𝒦'.complex 𝒦₀.complex :=
    secondDerived_isSubdivision 𝒦₀.complex
  have hsub : IsSubdivision 𝒦'.complex 𝒦.complex := hsub'.trans hsub₀
  have hmap : 𝒦'.map = 𝒦.map := hmap₀
  have hman := isCombinatorialManifold_of_locallyFinitePLPieceIn hU 𝒦'
  obtain ⟨a, hasupport, haincident⟩ :=
    exists_section34_graph_refinement_control hsub₀ hmap₀ hsub' rfl
  obtain ⟨carF, hcarF, hcontain, hsupp, hfinite⟩ :=
    exists_finite_subdivision_carrier_assignment hsub hmap
  let f : Section34VertexIndex 𝒦 𝒦' → 𝒦'.complex.faces := fun w => ⟨w.1, w.2.1⟩
  have hf : Function.Injective f := by
    intro w z hwz
    apply Subtype.ext
    exact congrArg (fun s : 𝒦'.complex.faces => s.1) hwz
  let car := carF ∘ f
  have hcell := isPLCellOn_section34GraphVertexCell hsub hmap
    hman.isCombinatorialManifoldWithBoundary
  have hCsupp : ∀ w, section34GraphVertexCell 𝒦 𝒦' w ⊆ Section34CarrierSupport 𝒦' w.1 :=
    section34GraphVertexCell_subset_carrierSupport
  have hCcoarse : ∀ w, section34GraphVertexCell 𝒦 𝒦' w ⊆
      Section34CarrierSupport 𝒦₀ (a w).1 := fun w => (hCsupp w).trans (hasupport w)
  refine ⟨𝒦', car, hsub, hmap, hman, hcell,
    isLocallyFiniteRegularNeighborhoodOf_section34GraphVertexCells hU
      hman₀.isCombinatorialManifoldWithBoundary hsub hmap rfl rfl,
    iUnion_subset (fun w => (hCcoarse w).trans (hW₀ (a w))),
    locallyFinite_section34GraphVertexCell 𝒦 𝒦', simplexBody_subset_section34GraphVertexCell,
    hCsupp, fun w => hcarF (f w), ?_, fun w => (hCsupp w).trans (hsupp (f w)),
    fun t => (hfinite t).preimage hf.injOn, ?_, ?_, ?_, ?_⟩
  · intro w
    change 𝒦'.map '' convexHull ℝ (w.1 : Set Ea) ⊆
      𝒦.map '' convexHull ℝ (car w : Set Ea)
    rw [hmap]
    exact image_mono (hcontain (f w))
  · exact fun w t ht => section34GraphVertexCell_inter_simplexBody_nonempty_iff hsub hmap w ht
  · exact fun w t ht => section34GraphVertexCell_subset_incident_carrierSupport hsub hmap w ht
  · intro w s hws
    exact (hCcoarse w).trans (hB₀ (a w) s (haincident w s.1 s.2.1 hws))
  · intro w x hx y hy z hz
    exact hsmall₀ (a w).1 (a w).2.1 x (hCcoarse w hx) y (hCcoarse w hy)
      z (hCcoarse w hz)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34ControlledGraphCore.lean ======
