import Submission.SurfaceC1Atlas
import Submission.BoundaryFlowCollarC1
import Mathlib.Topology.Separation.Regular

open LeanEval.Geometry
open scoped Manifold ContDiff Topology

namespace Submission

open Set
open Function
open Topology
open TopologicalSpace

noncomputable section

namespace AmbientC1CompactSurface

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
  [SecondCountableTopology X] [ChartedSpace ℂ X] [IsManifold mℂ 1 X]

omit [T2Space X] [ConnectedSpace X] [SecondCountableTopology X]
    [IsManifold mℂ 1 X] in
/-- Distinct connected components of the rounded frontier are disjoint as ambient subsets. -/
theorem disjoint_ambientBoundaryComponent
    (K : AmbientC1CompactSurface X)
    {c d : ConnectedComponents (frontier K.carrier)} (hcd : c ≠ d) :
    Disjoint (ambientBoundaryComponent K c) (ambientBoundaryComponent K d) := by
  rw [Set.disjoint_left]
  intro x hxc hxd
  have hxc' : x ∈ range (K.boundaryComponentInclusion c) := by
    rwa [K.range_boundaryComponentInclusion c]
  have hxd' : x ∈ range (K.boundaryComponentInclusion d) := by
    rwa [K.range_boundaryComponentInclusion d]
  obtain ⟨z, rfl⟩ := hxc'
  obtain ⟨w, hw⟩ := hxd'
  have hzw : z.1 = w.1 := by
    apply Subtype.ext
    exact hw.symm
  have hzc : ConnectedComponents.mk z.1 = c := by
    calc
      ConnectedComponents.mk z.1 =
          ConnectedComponents.mk (K.boundaryComponentRepresentative c) := by
        rw [ConnectedComponents.coe_eq_coe]
        exact (connectedComponent_eq z.2).symm
      _ = c := K.connectedComponents_mk_boundaryComponentRepresentative c
  have hwd : ConnectedComponents.mk w.1 = d := by
    calc
      ConnectedComponents.mk w.1 =
          ConnectedComponents.mk (K.boundaryComponentRepresentative d) := by
        rw [ConnectedComponents.coe_eq_coe]
        exact (connectedComponent_eq w.2).symm
      _ = d := K.connectedComponents_mk_boundaryComponentRepresentative d
  apply hcd
  rw [← hzc, ← hwd, hzw]

/-- The union of all ambient frontier components other than `c`. -/
noncomputable def otherAmbientBoundaryComponents
    (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier)) : Set X :=
  ⋃ d : {d : ConnectedComponents (frontier K.carrier) // d ≠ c},
    ambientBoundaryComponent K d.1

omit [ConnectedSpace X] [SecondCountableTopology X] [IsManifold mℂ 1 X] in
theorem isClosed_otherAmbientBoundaryComponents
    (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier)) :
    IsClosed (K.otherAmbientBoundaryComponents c) := by
  let _ : Finite (ConnectedComponents (frontier K.carrier)) :=
    K.finite_connectedComponents_frontier
  unfold otherAmbientBoundaryComponents
  apply isClosed_iUnion_of_finite
  intro d
  exact (AmbientBoundaryComponent.isCompact d.1).isClosed

omit [T2Space X] [ConnectedSpace X] [SecondCountableTopology X]
    [IsManifold mℂ 1 X] in
theorem ambientBoundaryComponent_subset_other
    (K : AmbientC1CompactSurface X)
    {c d : ConnectedComponents (frontier K.carrier)} (hcd : c ≠ d) :
    ambientBoundaryComponent K c ⊆ K.otherAmbientBoundaryComponents d := by
  intro x hx
  rw [otherAmbientBoundaryComponents, mem_iUnion]
  exact ⟨⟨c, hcd⟩, hx⟩

omit [T2Space X] [ConnectedSpace X] [SecondCountableTopology X]
    [IsManifold mℂ 1 X] in
theorem ambientBoundaryComponent_subset_compl_other
    (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier)) :
    ambientBoundaryComponent K c ⊆ (K.otherAmbientBoundaryComponents c)ᶜ := by
  intro x hxc hxother
  rw [otherAmbientBoundaryComponents, mem_iUnion] at hxother
  obtain ⟨d, hxd⟩ := hxother
  exact Set.disjoint_left.mp
    (K.disjoint_ambientBoundaryComponent d.property.symm) hxc hxd

omit [ConnectedSpace X] [IsManifold mℂ 1 X] in
/-- A preliminary ambient neighborhood whose closure misses every other frontier component. -/
theorem exists_componentPreNeighborhood
    (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier)) :
    ∃ U : Set X, IsOpen U ∧ ambientBoundaryComponent K c ⊆ U ∧
      closure U ⊆ (K.otherAmbientBoundaryComponents c)ᶜ := by
  let _ : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace ℂ X
  let _ : RegularSpace X := inferInstance
  let _ : NormalSpace X := inferInstance
  exact normal_exists_closure_subset
    (AmbientBoundaryComponent.isCompact c).isClosed
    (K.isClosed_otherAmbientBoundaryComponents c).isOpen_compl
    (K.ambientBoundaryComponent_subset_compl_other c)

noncomputable def componentPreNeighborhood
    (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier)) : Set X :=
  Classical.choose (K.exists_componentPreNeighborhood c)

omit [ConnectedSpace X] [IsManifold mℂ 1 X] in
theorem isOpen_componentPreNeighborhood
    (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier)) :
    IsOpen (K.componentPreNeighborhood c) :=
  (Classical.choose_spec (K.exists_componentPreNeighborhood c)).1

omit [ConnectedSpace X] [IsManifold mℂ 1 X] in
theorem ambientBoundaryComponent_subset_componentPreNeighborhood
    (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier)) :
    ambientBoundaryComponent K c ⊆ K.componentPreNeighborhood c :=
  (Classical.choose_spec (K.exists_componentPreNeighborhood c)).2.1

omit [ConnectedSpace X] [IsManifold mℂ 1 X] in
theorem closure_componentPreNeighborhood_subset_compl_other
    (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier)) :
    closure (K.componentPreNeighborhood c) ⊆
      (K.otherAmbientBoundaryComponents c)ᶜ :=
  (Classical.choose_spec (K.exists_componentPreNeighborhood c)).2.2

/-- Remove the closures of every other preliminary neighborhood.  The resulting finite family
is open, still contains its indexed frontier component, and is pairwise disjoint. -/
noncomputable def componentDisjointNeighborhood
    (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier)) : Set X :=
  K.componentPreNeighborhood c \
    ⋃ d : {d : ConnectedComponents (frontier K.carrier) // d ≠ c},
      closure (K.componentPreNeighborhood d.1)

omit [ConnectedSpace X] [IsManifold mℂ 1 X] in
theorem isOpen_componentDisjointNeighborhood
    (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier)) :
    IsOpen (K.componentDisjointNeighborhood c) := by
  let _ : Finite (ConnectedComponents (frontier K.carrier)) :=
    K.finite_connectedComponents_frontier
  apply (K.isOpen_componentPreNeighborhood c).sdiff
  apply isClosed_iUnion_of_finite
  intro d
  exact isClosed_closure

omit [ConnectedSpace X] [IsManifold mℂ 1 X] in
theorem ambientBoundaryComponent_subset_componentDisjointNeighborhood
    (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier)) :
    ambientBoundaryComponent K c ⊆ K.componentDisjointNeighborhood c := by
  intro x hxc
  refine ⟨K.ambientBoundaryComponent_subset_componentPreNeighborhood c hxc, ?_⟩
  rw [mem_iUnion]
  rintro ⟨d, hxd⟩
  have hxcOther : x ∈ K.otherAmbientBoundaryComponents d.1 :=
    K.ambientBoundaryComponent_subset_other d.property.symm hxc
  exact (K.closure_componentPreNeighborhood_subset_compl_other d.1 hxd) hxcOther

omit [ConnectedSpace X] [IsManifold mℂ 1 X] in
theorem pairwise_disjoint_componentDisjointNeighborhood
    (K : AmbientC1CompactSurface X) :
    Pairwise (fun c d : ConnectedComponents (frontier K.carrier) =>
      Disjoint (K.componentDisjointNeighborhood c)
        (K.componentDisjointNeighborhood d)) := by
  intro c d hcd
  rw [Set.disjoint_left]
  intro x hxc hxd
  apply hxd.2
  rw [mem_iUnion]
  exact ⟨⟨c, hcd⟩, subset_closure hxc.1⟩

omit [ConnectedSpace X] in
/-- Compactness of a frontier component uniformly shrinks its flow collar into the chosen
ambient neighborhood assigned to that component. -/
theorem exists_separatedCollarRadius
    (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier)) :
    ∃ r : ℝ, 0 < r ∧ r < K.openEmbeddingCollarRadius c ∧
      ∀ (z : K.BoundaryComponentType c) {t : ℝ},
        t ∈ Ioo (-r) r →
          K.reflectedBoundaryFlow c (z, t) ∈
            K.componentDisjointNeighborhood c := by
  let band : Set (K.BoundaryComponentType c × ℝ) :=
    univ ×ˢ Ioo (-K.boundaryComponentCollarRadius c)
      (K.boundaryComponentCollarRadius c)
  let good : Set (K.BoundaryComponentType c × ℝ) :=
    band ∩ K.reflectedBoundaryFlow c ⁻¹'
      K.componentDisjointNeighborhood c
  have hbandOpen : IsOpen band :=
    isOpen_univ.prod isOpen_Ioo
  have hgoodOpen : IsOpen good := by
    exact (K.reflectedBoundaryFlow_continuousOn c).isOpen_inter_preimage
      hbandOpen (K.isOpen_componentDisjointNeighborhood c)
  have hzero :
      (univ : Set (K.BoundaryComponentType c)) ×ˢ ({0} : Set ℝ) ⊆ good := by
    rintro ⟨z, t⟩ ⟨_hz, ht⟩
    have ht0 : t = 0 := by simpa using ht
    subst t
    refine ⟨⟨mem_univ z, ?_⟩, ?_⟩
    · simpa only [mem_Ioo, neg_lt_zero] using
        ⟨K.boundaryComponentCollarRadius_pos c,
          K.boundaryComponentCollarRadius_pos c⟩
    · change K.reflectedBoundaryFlow c (z, 0) ∈
        K.componentDisjointNeighborhood c
      rw [K.reflectedBoundaryFlow_zero c z]
      apply K.ambientBoundaryComponent_subset_componentDisjointNeighborhood c
      rw [← K.range_boundaryComponentInclusion c]
      exact mem_range_self z
  obtain ⟨U, V, _hUOpen, hVOpen, _hUniv, hzeroV, hUV⟩ :=
    generalized_tube_lemma
      (isCompact_univ : IsCompact (univ : Set (K.BoundaryComponentType c)))
      (isCompact_singleton : IsCompact ({0} : Set ℝ)) hgoodOpen hzero
  have h0V : (0 : ℝ) ∈ V := hzeroV (mem_singleton 0)
  obtain ⟨δ, hδpos, hballV⟩ := Metric.isOpen_iff.mp hVOpen 0 h0V
  let r := min δ (K.openEmbeddingCollarRadius c) / 2
  have hrpos : 0 < r := by
    dsimp only [r]
    exact half_pos (lt_min hδpos (K.openEmbeddingCollarRadius_pos c))
  have hrδ : r < δ := by
    calc
      r ≤ δ / 2 := div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two
      _ < δ := half_lt_self hδpos
  have hrOpen : r < K.openEmbeddingCollarRadius c := by
    calc
      r ≤ K.openEmbeddingCollarRadius c / 2 :=
        div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two
      _ < K.openEmbeddingCollarRadius c :=
        half_lt_self (K.openEmbeddingCollarRadius_pos c)
  refine ⟨r, hrpos, hrOpen, ?_⟩
  intro z t ht
  have htBall : t ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    exact (abs_lt.mpr ht).trans hrδ
  have htV : t ∈ V := hballV htBall
  have hzU : z ∈ U := by
    exact _hUniv (mem_univ z)
  exact (hUV ⟨hzU, htV⟩).2

noncomputable def separatedCollarRadius
    (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier)) : ℝ :=
  Classical.choose (K.exists_separatedCollarRadius c)

omit [ConnectedSpace X] in
theorem separatedCollarRadius_pos
    (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier)) :
    0 < K.separatedCollarRadius c :=
  (Classical.choose_spec (K.exists_separatedCollarRadius c)).1

omit [ConnectedSpace X] in
theorem separatedCollarRadius_lt_openEmbedding
    (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier)) :
    K.separatedCollarRadius c < K.openEmbeddingCollarRadius c :=
  (Classical.choose_spec (K.exists_separatedCollarRadius c)).2.1

omit [ConnectedSpace X] in
theorem reflectedBoundaryFlow_mem_componentDisjointNeighborhood
    (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier))
    (z : K.BoundaryComponentType c) {t : ℝ}
    (ht : t ∈ Ioo (-K.separatedCollarRadius c)
      (K.separatedCollarRadius c)) :
    K.reflectedBoundaryFlow c (z, t) ∈
      K.componentDisjointNeighborhood c :=
  (Classical.choose_spec (K.exists_separatedCollarRadius c)).2.2 z ht

/-- A fixed finite indexing of the compact frontier components. -/
@[instance_reducible]
noncomputable def boundaryComponentFintype
    (K : AmbientC1CompactSurface X) :
    Fintype (ConnectedComponents (frontier K.carrier)) :=
  let _ : Finite (ConnectedComponents (frontier K.carrier)) :=
    K.finite_connectedComponents_frontier
  Fintype.ofFinite _

/-- One positive collar radius common to every frontier component.  The empty-frontier branch is
assigned radius one; all nonempty applications use the finite minimum of the separated radii. -/
noncomputable def commonBoundaryCollarRadius
    (K : AmbientC1CompactSurface X) : ℝ := by
  classical
  letI : Fintype (ConnectedComponents (frontier K.carrier)) :=
    K.boundaryComponentFintype
  exact if h : Nonempty (ConnectedComponents (frontier K.carrier)) then
    Finset.univ.inf' (Finset.univ_nonempty) K.separatedCollarRadius / 2
  else 1

omit [ConnectedSpace X] in
theorem commonBoundaryCollarRadius_pos
    (K : AmbientC1CompactSurface X) :
    0 < K.commonBoundaryCollarRadius := by
  classical
  let _ : Fintype (ConnectedComponents (frontier K.carrier)) :=
    K.boundaryComponentFintype
  rw [commonBoundaryCollarRadius]
  split_ifs with h
  · apply half_pos
    rw [Finset.lt_inf'_iff]
    intro c _hc
    exact K.separatedCollarRadius_pos c
  · norm_num

omit [ConnectedSpace X] in
theorem commonBoundaryCollarRadius_lt_separated
    (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier)) :
    K.commonBoundaryCollarRadius < K.separatedCollarRadius c := by
  classical
  let _ : Fintype (ConnectedComponents (frontier K.carrier)) :=
    K.boundaryComponentFintype
  rw [commonBoundaryCollarRadius]
  split_ifs with h
  · calc
      Finset.univ.inf' Finset.univ_nonempty K.separatedCollarRadius / 2 ≤
          K.separatedCollarRadius c / 2 := by
        exact div_le_div_of_nonneg_right
          (Finset.inf'_le _ (Finset.mem_univ c)) zero_le_two
      _ < K.separatedCollarRadius c :=
        half_lt_self (K.separatedCollarRadius_pos c)
  · exact (h ⟨c⟩).elim

omit [ConnectedSpace X] in
theorem commonBoundaryCollarRadius_lt_openEmbedding
    (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier)) :
    K.commonBoundaryCollarRadius < K.openEmbeddingCollarRadius c :=
  (K.commonBoundaryCollarRadius_lt_separated c).trans
    (K.separatedCollarRadius_lt_openEmbedding c)

/-- The common open product band for one indexed frontier component. -/
def commonBoundaryCollarSet
    (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier)) :
    Set (K.BoundaryComponentType c × ℝ) :=
  univ ×ˢ Ioo (-K.commonBoundaryCollarRadius)
    K.commonBoundaryCollarRadius

noncomputable def commonBoundaryCollarOpens
    (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier)) :
    Opens (K.BoundaryComponentType c × ℝ) :=
  ⟨K.commonBoundaryCollarSet c, isOpen_univ.prod isOpen_Ioo⟩

abbrev CommonBoundaryCollarDomain
    (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier)) :=
  K.commonBoundaryCollarOpens c

omit [ConnectedSpace X] in
theorem commonBoundaryCollarSet_subset_openEmbeddingCollarSet
    (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier)) :
    K.commonBoundaryCollarSet c ⊆ K.openEmbeddingCollarSet c := by
  rintro ⟨z, t⟩ ⟨_hz, ht⟩
  have hr := K.commonBoundaryCollarRadius_lt_openEmbedding c
  exact ⟨mem_univ z, ⟨(neg_lt_neg hr).trans ht.1, ht.2.trans hr⟩⟩

/-- Inclusion of the common band into the previously verified componentwise open collar. -/
def commonBoundaryCollarInclusion
    (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier)) :
    K.CommonBoundaryCollarDomain c → K.OpenEmbeddingCollarDomain c :=
  Opens.inclusion (K.commonBoundaryCollarSet_subset_openEmbeddingCollarSet c)

/-- The component collar restricted to the one radius common to the finite family. -/
noncomputable def commonBoundaryCollarMap
    (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier)) :
    K.CommonBoundaryCollarDomain c → X :=
  K.boundaryComponentOpenCollarMap c ∘ K.commonBoundaryCollarInclusion c

omit [ConnectedSpace X] in
theorem commonBoundaryCollarMap_eq_reflectedBoundaryFlow
    (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier))
    (q : K.CommonBoundaryCollarDomain c) :
    K.commonBoundaryCollarMap c q = K.reflectedBoundaryFlow c q.1 :=
  rfl

omit [ConnectedSpace X] in
theorem commonBoundaryCollarMap_contMDiff
    (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier)) :
    ContMDiff ((modelWithCornersSelf ℝ ℝ).prod (modelWithCornersSelf ℝ ℝ))
      (modelWithCornersSelf ℝ ℂ) 1 (K.commonBoundaryCollarMap c) := by
  exact (K.boundaryComponentOpenCollarMap_contMDiff c).comp
    (contMDiff_inclusion
      (K.commonBoundaryCollarSet_subset_openEmbeddingCollarSet c))

omit [ConnectedSpace X] in
theorem commonBoundaryCollarMap_isOpenEmbedding
    (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier)) :
    IsOpenEmbedding (K.commonBoundaryCollarMap c) := by
  exact (K.boundaryComponentOpenCollarMap_isOpenEmbedding c).comp
    (Opens.isOpenEmbedding_of_le
      (K.commonBoundaryCollarSet_subset_openEmbeddingCollarSet c))

omit [ConnectedSpace X] in
theorem commonBoundaryCollarMap_zero
    (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier))
    (z : K.BoundaryComponentType c)
    (hz : (z, (0 : ℝ)) ∈ K.commonBoundaryCollarSet c) :
    K.commonBoundaryCollarMap c ⟨(z, 0), hz⟩ =
      K.boundaryComponentInclusion c z := by
  rw [K.commonBoundaryCollarMap_eq_reflectedBoundaryFlow c,
    K.reflectedBoundaryFlow_zero c z]

omit [ConnectedSpace X] in
theorem commonBoundaryCollarMap_mem_interior_of_neg
    (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier))
    (q : K.CommonBoundaryCollarDomain c) (hneg : q.1.2 < 0) :
    K.commonBoundaryCollarMap c q ∈ interior K.carrier := by
  rw [K.commonBoundaryCollarMap_eq_reflectedBoundaryFlow c]
  apply K.reflectedBoundaryFlow_mem_interior_of_neg c q.1.1
  have hr := (K.commonBoundaryCollarRadius_lt_openEmbedding c).trans
    ((K.openEmbeddingCollarRadius_lt_global c).trans
      (K.globalBoundaryCollarRadius_lt_componentRadius c))
  exact ⟨(neg_lt_neg hr).trans q.2.2.1, hneg⟩

omit [ConnectedSpace X] in
theorem commonBoundaryCollarMap_not_mem_carrier_of_pos
    (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier))
    (q : K.CommonBoundaryCollarDomain c) (hpos : 0 < q.1.2) :
    K.commonBoundaryCollarMap c q ∉ K.carrier := by
  rw [K.commonBoundaryCollarMap_eq_reflectedBoundaryFlow c]
  apply K.reflectedBoundaryFlow_not_mem_carrier_of_pos c q.1.1
  have hr := (K.commonBoundaryCollarRadius_lt_openEmbedding c).trans
    ((K.openEmbeddingCollarRadius_lt_global c).trans
      (K.globalBoundaryCollarRadius_lt_componentRadius c))
  exact ⟨hpos, q.2.2.2.trans hr⟩

omit [ConnectedSpace X] in
theorem range_commonBoundaryCollarMap_subset_componentDisjointNeighborhood
    (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier)) :
    range (K.commonBoundaryCollarMap c) ⊆
      K.componentDisjointNeighborhood c := by
  rintro y ⟨q, rfl⟩
  rw [K.commonBoundaryCollarMap_eq_reflectedBoundaryFlow c]
  apply K.reflectedBoundaryFlow_mem_componentDisjointNeighborhood c
  have hr := K.commonBoundaryCollarRadius_lt_separated c
  exact ⟨(neg_lt_neg hr).trans q.2.2.1, q.2.2.2.trans hr⟩

omit [ConnectedSpace X] in
theorem pairwise_disjoint_range_commonBoundaryCollarMap
    (K : AmbientC1CompactSurface X) :
    Pairwise (fun c d : ConnectedComponents (frontier K.carrier) =>
      Disjoint (range (K.commonBoundaryCollarMap c))
        (range (K.commonBoundaryCollarMap d))) := by
  intro c d hcd
  exact (K.pairwise_disjoint_componentDisjointNeighborhood hcd).mono
    (K.range_commonBoundaryCollarMap_subset_componentDisjointNeighborhood c)
    (K.range_commonBoundaryCollarMap_subset_componentDisjointNeighborhood d)

/-- Simultaneously chosen collars for all finitely many boundary components.  Every map uses the
same positive radius, is a C¹ open embedding with the accepted sign convention, and different
component images are disjoint. -/
structure BoundaryCollarFamily (K : AmbientC1CompactSurface X) where
  radius : ℝ
  radius_pos : 0 < radius
  collarOpens : ∀ c : ConnectedComponents (frontier K.carrier),
    Opens (K.BoundaryComponentType c × ℝ)
  collarOpens_eq : ∀ c,
    (collarOpens c : Set (K.BoundaryComponentType c × ℝ)) =
      (univ : Set (K.BoundaryComponentType c)) ×ˢ Ioo (-radius) radius
  toFun : ∀ c, collarOpens c → X
  contMDiff_toFun : ∀ c, ContMDiff
    ((modelWithCornersSelf ℝ ℝ).prod (modelWithCornersSelf ℝ ℝ))
      (modelWithCornersSelf ℝ ℂ) 1 (toFun c)
  isOpenEmbedding_toFun : ∀ c, IsOpenEmbedding (toFun c)
  zero : ∀ c (z : K.BoundaryComponentType c)
    (hz : (z, (0 : ℝ)) ∈ collarOpens c),
      toFun c ⟨(z, 0), hz⟩ = K.boundaryComponentInclusion c z
  inside_of_neg : ∀ c (q : collarOpens c), q.1.2 < 0 →
    toFun c q ∈ interior K.carrier
  outside_of_pos : ∀ c (q : collarOpens c), 0 < q.1.2 →
    toFun c q ∉ K.carrier
  pairwise_disjoint_ranges : Pairwise
    (fun c d : ConnectedComponents (frontier K.carrier) =>
      Disjoint (range (toFun c)) (range (toFun d)))

noncomputable def boundaryCollarFamily
    (K : AmbientC1CompactSurface X) : BoundaryCollarFamily K where
  radius := K.commonBoundaryCollarRadius
  radius_pos := K.commonBoundaryCollarRadius_pos
  collarOpens := K.commonBoundaryCollarOpens
  collarOpens_eq := fun _ => rfl
  toFun := K.commonBoundaryCollarMap
  contMDiff_toFun := K.commonBoundaryCollarMap_contMDiff
  isOpenEmbedding_toFun := K.commonBoundaryCollarMap_isOpenEmbedding
  zero := K.commonBoundaryCollarMap_zero
  inside_of_neg := K.commonBoundaryCollarMap_mem_interior_of_neg
  outside_of_pos := K.commonBoundaryCollarMap_not_mem_carrier_of_pos
  pairwise_disjoint_ranges := K.pairwise_disjoint_range_commonBoundaryCollarMap

end AmbientC1CompactSurface

end

end Submission
