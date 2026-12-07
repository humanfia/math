-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Manifold/CylinderCollar/AttachedSlab.lean, DifferentialGeometry/Topology/Manifold/CylinderCollar/CoreAtlas.lean, DifferentialGeometry/Geometry/Neck/SpatialCapFilling.lean, DifferentialGeometry/Geometry/Neck/SpatialCapEnd.lean, DifferentialGeometry/Geometry/Neck/SmoothSavedEnd.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.OpenPartialHomeomorph.GraphOrientation
import Submission.DG.Geometry.Neck.CrossSectionGraph
import Submission.DG.Topology.Manifold.PartialDiffeomorph.Opens
import Submission.DG.Topology.Manifold.FiniteCollarBoundaryAtlas
import Submission.DG.Geometry.Neck.SpatialComponentCollar
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCapConnectedInterior
import Submission.DG.Topology.Connected.InteriorUnion
import Batteries.Tactic.OpenPrivate
import Submission.DG.Geometry.Neck.FiniteFrontierEnd
import Submission.DG.Geometry.Neck.SpatialNormalization

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Manifold/CylinderCollar/AttachedSlab.lean ======
section


set_option autoImplicit false
noncomputable section

open Set Topology
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
    {M : Type*} [TopologicalSpace M] [ChartedSpace G M]

theorem exists_smoothTwoSidedCollar_of_attached_slab
    [CompactSpace N] [PreconnectedSpace N]
    (P : _root_.PartialDiffeomorph (I.prod 𝓘(ℝ)) J (N × ℝ) M ∞)
    (hsource : univ ×ˢ Icc (0 : ℝ) 1 ⊆ P.source) {K S : Set M}
    (hregular : closure (interior K) = K) (hS : IsClosed S)
    (hfront : frontier K = range (fun q : N => P (q, 0)) ∪ S)
    (hdisjoint : Disjoint (range (fun q : N => P (q, 0))) S)
    (hinter : P '' (univ ×ˢ Icc (0 : ℝ) 1) ∩ K = range (fun q : N => P (q, 0))) :
    ∃ c : SmoothTwoSidedCollar I J (fun q => P (q, 0)),
      c.radius < 1 ∧
      (∀ q t, t ∈ Icc (-c.radius) c.radius → (q, t) ∈ P.source) ∧
      (∀ z : N × symmetricOpenInterval c.radius, c.toFun z = P (z.1, z.2.val)) ∧
      (∀ z : N × symmetricOpenInterval c.radius, c.toFun z ∈ K ↔ z.2.val ≤ 0) ∧
      ∀ z : N × symmetricOpenInterval c.radius,
        z.2.val < 0 → c.toFun z ∈ interior K := by
  classical
  have hzero (q : N) : (q, (0 : ℝ)) ∈ P.source :=
    hsource ⟨mem_univ _, le_rfl, zero_le_one⟩
  obtain ⟨r, hr, horient⟩ := exists_cylinder_orientation_of_frontier_eq_union
    P.toOpenPartialHomeomorph hzero hregular hS hfront hdisjoint
  have hout (q : N) (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) : P (q, t) ∉ K := by
    intro hin
    have hmem : P (q, t) ∈ P '' (univ ×ˢ Icc (0 : ℝ) 1) ∩ K :=
      ⟨⟨(q, t), ⟨mem_univ _, ht.1.le, ht.2⟩, rfl⟩, hin⟩
    obtain ⟨q', hq'⟩ := hinter ▸ hmem
    have heq := P.toOpenPartialHomeomorph.injOn (hzero q')
      (hsource ⟨mem_univ _, ht.1.le, ht.2⟩) hq'
    exact ht.1.ne (congrArg Prod.snd heq)
  have hside : ∀ q : N, ∀ t ∈ Ioo (0 : ℝ) r,
      P (q, t) ∉ K ∧ P (q, -t) ∈ interior K := by
    rcases horient with h | h
    · exact h
    · intro q t ht
      let a : ℝ := min r 1 / 2
      have ha : 0 < a := by dsimp [a]; positivity
      have har : a < r := by dsimp [a]; have := min_le_left r 1; linarith
      have haone : a ≤ 1 := by dsimp [a]; have := min_le_right r 1; linarith
      exact False.elim (hout q a ⟨ha, haone⟩ (interior_subset ((h q a ⟨ha, har⟩).2)))
  let O : TopologicalSpace.Opens (N × ℝ) := ⟨P.source, P.open_source⟩
  let Φ := DifferentialGeometry.PartialDiffeomorph.toOpensDiffeo P
    (U := O) (Subset.rfl)
  obtain ⟨c, hcr, hstrip, hmap⟩ :=
    exists_smoothTwoSidedCollar_of_product_chart_graph O _ Φ (fun _ => 0)
      contMDiff_const hzero (lt_min hr zero_lt_one)
  change SmoothTwoSidedCollar I J (fun q => P (q, 0)) at c
  have hcmap (z : N × symmetricOpenInterval c.radius) : c.toFun z = P (z.1, z.2.val) := by
    obtain ⟨_, hz⟩ := hmap z
    change c.toFun z = P (z.1, 0 + z.2.val) at hz
    simpa only [zero_add] using hz
  refine ⟨c, hcr.trans_le (min_le_right _ _), ?_, hcmap, ?_, ?_⟩
  · intro q t ht
    have hs := hstrip q t ht
    change (q, 0 + t) ∈ P.source at hs
    simpa only [zero_add] using hs
  · intro z
    rw [hcmap]
    constructor
    · intro hz
      by_contra h
      have ht : z.2.val ∈ Ioo (0 : ℝ) r :=
        ⟨lt_of_not_ge h, z.2.property.2.trans (hcr.trans_le (min_le_left _ _))⟩
      exact (hside z.1 z.2.val ht).1 hz
    · intro ht
      rcases lt_or_eq_of_le ht with ht | ht
      · have hn : -z.2.val ∈ Ioo (0 : ℝ) r := by
          constructor
          · exact neg_pos.mpr ht
          · have := z.2.property.1
            have := hcr.trans_le (min_le_left _ _)
            linarith
        simpa only [neg_neg] using interior_subset ((hside z.1 (-z.2.val) hn).2)
      · rw [ht]
        have hK : IsClosed K := hregular ▸ isClosed_closure
        apply hK.frontier_subset
        rw [hfront]
        exact Or.inl (mem_range_self z.1)
  · intro z ht
    rw [hcmap]
    have hn : -z.2.val ∈ Ioo (0 : ℝ) r := by
      constructor
      · exact neg_pos.mpr ht
      · have := z.2.property.1
        have := hcr.trans_le (min_le_left _ _)
        linarith
    simpa only [neg_neg] using (hside z.1 (-z.2.val) hn).2


theorem exists_smoothTwoSidedCollar_of_half_cylinder_first_slab
    [CompactSpace N] [PreconnectedSpace N]
    (P : _root_.PartialDiffeomorph (I.prod 𝓘(ℝ)) J (N × ℝ) M ∞)
    (hsource : univ ×ˢ Icc (0 : ℝ) 1 ⊆ P.source)
    (Θ : N × ℝ → M) (hfirst : ∀ q t, t ∈ Icc (0 : ℝ) 1 → Θ (q, t) = P (q, t))
    {K S : Set M} (hregular : closure (interior K) = K) (hS : IsClosed S)
    (hfront : frontier K = range (fun q : N => Θ (q, 0)) ∪ S)
    (hdisjoint : Disjoint (range (fun q : N => Θ (q, 0))) S)
    (hinter : Θ '' (univ ×ˢ Ici (0 : ℝ)) ∩ K = range (fun q : N => Θ (q, 0))) :
    ∃ c : SmoothTwoSidedCollar I J (fun q => Θ (q, 0)),
      c.radius < 1 ∧
      (∀ q t, t ∈ Icc (-c.radius) c.radius → (q, t) ∈ P.source) ∧
      (∀ z : N × symmetricOpenInterval c.radius, c.toFun z = P (z.1, z.2.val)) ∧
      (∀ z : N × symmetricOpenInterval c.radius, c.toFun z ∈ K ↔ z.2.val ≤ 0) ∧
      (∀ z : N × symmetricOpenInterval c.radius,
        z.2.val < 0 → c.toFun z ∈ interior K) ∧
      ∀ z : N × symmetricOpenInterval c.radius,
        0 ≤ z.2.val → c.toFun z = Θ (z.1, z.2.val) := by
  have hzero (q : N) : Θ (q, 0) = P (q, 0) := hfirst q 0 ⟨le_rfl, zero_le_one⟩
  have hbase : (fun q => Θ (q, 0)) = (fun q => P (q, 0)) := funext hzero
  have hslab : P '' (univ ×ˢ Icc (0 : ℝ) 1) ∩ K = range (fun q : N => P (q, 0)) := by
    ext x
    constructor
    · rintro ⟨⟨⟨q, t⟩, ht, rfl⟩, hxK⟩
      have hx : P (q, t) ∈ Θ '' (univ ×ˢ Ici (0 : ℝ)) ∩ K :=
        ⟨⟨(q, t), ⟨mem_univ _, ht.2.1⟩, hfirst q t ht.2⟩, hxK⟩
      rw [hinter, hbase] at hx
      exact hx
    · rintro ⟨q, rfl⟩
      refine ⟨⟨(q, 0), ⟨mem_univ _, le_rfl, zero_le_one⟩, rfl⟩, ?_⟩
      have hx : P (q, 0) ∈ range (fun q : N => Θ (q, 0)) := ⟨q, hzero q⟩
      rw [← hinter] at hx
      exact hx.2
  obtain ⟨c, hc, hs, hmap, hcore, hnegative⟩ :=
    exists_smoothTwoSidedCollar_of_attached_slab P hsource hregular hS
      (hbase ▸ hfront) (hbase ▸ hdisjoint) hslab
  rw [hbase]
  refine ⟨c, hc, hs, hmap, hcore, hnegative, ?_⟩
  intro z ht
  exact (hmap z).trans (hfirst z.1 z.2.val ⟨ht, (z.2.property.2.trans hc).le⟩).symm

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/CylinderCollar/AttachedSlab.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/CylinderCollar/CoreAtlas.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology

universe u v w

theorem exists_isManifold_of_finite_half_cylinders
    {n : ℕ} {N : Type u} {M : Type v} {ι : Type w}
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    [IsManifold (𝓡 n) ∞ N] [CompactSpace N] [PreconnectedSpace N]
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M]
    [IsManifold (𝓡 (n + 1)) ∞ M] [T2Space M] [Finite ι]
    (Θ : ι → N × ℝ → M)
    (P : ι → PartialDiffeomorph ((𝓡 n).prod 𝓘(ℝ)) (𝓡 (n + 1)) (N × ℝ) M ∞)
    (hsource : ∀ i, univ ×ˢ Icc (0 : ℝ) 1 ⊆ (P i).source)
    (hfirst : ∀ i q t, t ∈ Icc (0 : ℝ) 1 → Θ i (q, t) = P i (q, t))
    (hdisjoint : Pairwise (fun i j => Disjoint
      (Θ i '' (univ ×ˢ Ici (0 : ℝ))) (Θ j '' (univ ×ˢ Ici (0 : ℝ)))))
    {K : Set M} (hregular : closure (interior K) = K)
    (hfrontier : frontier K = ⋃ i, range (fun q : N => Θ i (q, 0)))
    (hinter : ∀ i, Θ i '' (univ ×ˢ Ici (0 : ℝ)) ∩ K = range (fun q : N => Θ i (q, 0))) :
    ∃ (charts : ChartedSpace (EuclideanHalfSpace (n + 1)) K)
      (c : ∀ i, SmoothTwoSidedCollar (𝓡 n) (𝓡 (n + 1)) (fun q => Θ i (q, 0))),
      (let _ := charts
       IsManifold (𝓡∂ (n + 1)) ∞ K ∧
         IsSmoothEmbedding (𝓡∂ (n + 1)) (𝓡 (n + 1)) ∞ (Subtype.val : K → M) ∧
         (∀ x : K, (𝓡∂ (n + 1)).IsBoundaryPoint x ↔ x.val ∈ frontier K) ∧
         (∀ x : K, (𝓡∂ (n + 1)).IsInteriorPoint x ↔ x.val ∈ interior K) ∧
         Subtype.val '' ((𝓡∂ (n + 1)).boundary K) = frontier K ∧
         Subtype.val '' ((𝓡∂ (n + 1)).interior K) = interior K) ∧
      ∀ i, (c i).radius < 1 ∧
        (∀ q t, t ∈ Icc (-(c i).radius) (c i).radius → (q, t) ∈ (P i).source) ∧
        (∀ z : N × symmetricOpenInterval (c i).radius,
          (c i).toFun z = P i (z.1, z.2.val)) ∧
        (∀ z : N × symmetricOpenInterval (c i).radius,
          (c i).toFun z ∈ K ↔ z.2.val ≤ 0) ∧
        (∀ z : N × symmetricOpenInterval (c i).radius,
          z.2.val < 0 → (c i).toFun z ∈ interior K) ∧
        ∀ z : N × symmetricOpenInterval (c i).radius,
          0 ≤ z.2.val → (c i).toFun z = Θ i (z.1, z.2.val) := by
  classical
  have hzero (i : ι) (q : N) : Θ i (q, 0) = P i (q, 0) :=
    hfirst i q 0 ⟨le_rfl, zero_le_one⟩
  have hsource₀ (i : ι) (q : N) : (q, (0 : ℝ)) ∈ (P i).source :=
    hsource i ⟨mem_univ _, le_rfl, zero_le_one⟩
  have hcompact (i : ι) : IsCompact (range (fun q : N => Θ i (q, 0))) := by
    have heq : (fun q : N => Θ i (q, 0)) = (fun q : N => P i (q, 0)) := funext (hzero i)
    rw [heq]
    exact isCompact_range ((P i).contMDiffOn_toFun.continuousOn.comp_continuous
      (continuous_id.prodMk continuous_const) (hsource₀ i))
  have hbase (i : ι) : range (fun q : N => Θ i (q, 0)) ⊆ Θ i '' (univ ×ˢ Ici (0 : ℝ)) := by
    rintro x ⟨q, rfl⟩
    exact ⟨(q, (0 : ℝ)), ⟨mem_univ _, by change (0 : ℝ) ≤ 0; exact le_rfl⟩, rfl⟩
  have hbasedisjoint : Pairwise (fun i j => Disjoint
      (range (fun q : N => Θ i (q, 0))) (range (fun q : N => Θ j (q, 0)))) :=
    fun _ _ hij => (hdisjoint hij).mono (hbase _) (hbase _)
  let S : ι → Set M := fun i => ⋃ j ∈ ({i}ᶜ : Set ι), range (fun q : N => Θ j (q, 0))
  have hSclosed (i : ι) : IsClosed (S i) :=
    Set.toFinite {i}ᶜ |>.isClosed_biUnion (fun j _ => (hcompact j).isClosed)
  have hsplit (i : ι) : frontier K = range (fun q : N => Θ i (q, 0)) ∪ S i := by
    rw [hfrontier]
    ext x
    simp only [S, mem_iUnion, mem_compl_iff, mem_singleton_iff, mem_union, exists_prop]
    constructor
    · rintro ⟨j, hj⟩
      by_cases hji : j = i
      · exact Or.inl (hji ▸ hj)
      · exact Or.inr ⟨j, hji, hj⟩
    · rintro (hi | ⟨j, _, hj⟩)
      · exact ⟨i, hi⟩
      · exact ⟨j, hj⟩
  have hsplitdisjoint (i : ι) : Disjoint (range (fun q : N => Θ i (q, 0))) (S i) := by
    rw [disjoint_left]
    intro x hx hxs
    obtain ⟨j, hji, hxj⟩ := mem_iUnion₂.mp hxs
    exact disjoint_left.mp (hbasedisjoint (Ne.symm hji)) hx hxj
  have hcollars (i : ι) := exists_smoothTwoSidedCollar_of_half_cylinder_first_slab
    (P i) (hsource i) (Θ i) (hfirst i) hregular (hSclosed i)
      (hsplit i) (hsplitdisjoint i) (hinter i)
  choose c hrad hsrc hmap hK hnegative hΘ using hcollars
  have hdisjointP : Pairwise (fun i j => Disjoint
      (range (fun q : N => P i (q, 0))) (range (fun q : N => P j (q, 0)))) := by
    simpa only [← hzero] using hbasedisjoint
  have hfrontierP : frontier K ⊆ ⋃ i, range (fun q : N => P i (q, 0)) := by
    simpa only [← hzero] using hfrontier.le
  obtain ⟨C, hC⟩ := exists_smoothBoundaryAtlas_of_finite_disjoint_collars
    P hsource₀ hdisjointP hregular hfrontierP
  refine ⟨C.toChartedSpace, c, ?_, fun i => ⟨hrad i, hsrc i, hmap i, hK i, hnegative i, hΘ i⟩⟩
  exact ⟨C.isManifold, C.isSmoothEmbedding_subtype_val,
    C.isBoundaryPoint_iff_mem_frontier hC, C.isInteriorPoint_iff_mem_interior hC,
    C.image_boundary_subtype_val (hregular ▸ isClosed_closure) hC, C.image_interior_subtype_val hC⟩

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/CylinderCollar/CoreAtlas.lean ======

-- ====== begin DifferentialGeometry/Geometry/Neck/SpatialCapFilling.lean ======
section


noncomputable section
open Set Metric Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold I3 ∞ M] [T2Space M] [PreconnectedSpace M]

open scoped Classical in
theorem exists_cap_filling_on_finite_spatial_neck_frontier_of_componentwise_avoidance
    {g : SmoothRiemannianMetric I3 M} {eps : ℝ}
    {ι : Type*} (alive : Finset ι) (point : ι → M)
    (neck : ∀ i, SpatialNeck g eps (point i)) (level : ι → ℝ)
    (hlevel : ∀ i ∈ alive, |level i| ≤ 4)
    (hpair : (alive : Set ι).Pairwise (fun i j =>
      Disjoint (range (fun q : Sphere 2 => (neck i).map (q, level i)))
        (range (fun q : Sphere 2 => (neck j).map (q, level j)))))
    (i : ι) (hi : i ∈ alive) {U : Set M} (cap : CapCore U)
    (hinside : range (fun z : Sphere 2 => (neck i).map (z, level i)) ⊆ interior U)
    {W : Set M} (hWcompact : IsCompact W) (hW : closure (interior W) = W)
    (hfront : frontier W = ⋃ j ∈ alive, range (fun z : Sphere 2 => (neck j).map (z, level j)))
    (hanchor : ∀ x ∈ interior W, ∃ a ∈ connectedComponentIn (interior W) x,
      a ∉ interior U) :
    ∃ K : Set M, IsCompact K ∧ closure (interior K) = K ∧
      K ⊆ interior U ∧
      frontier K = range (fun z : Sphere 2 => (neck i).map (z, level i)) ∧
      K ∩ W = range (fun z : Sphere 2 => (neck i).map (z, level i)) ∧
      IsCompact (W ∪ K) ∧ closure (interior (W ∪ K)) = W ∪ K ∧
      frontier (W ∪ K) = ⋃ j ∈ alive.erase i, range (fun z : Sphere 2 => (neck j).map (z, level j)) ∧
      range (fun z : Sphere 2 => (neck i).map (z, level i)) ⊆ interior (W ∪ K) ∧
      (∀ z ∈ K, connectedComponentIn (interior W)ᶜ z = K) ∧
      K ⊆ interior (W ∪ K) ∧
      ∀ x ∈ interior (W ∪ K),
        (connectedComponentIn (interior (W ∪ K)) x ∩ interior W).Nonempty := by
  classical
  let F (j : ι) := range (fun z : Sphere 2 => (neck j).map (z, level j))
  let R := ⋃ j ∈ alive.erase i, F j
  have hFclosed (j : ι) (hj : j ∈ alive) : IsClosed (F j) := by
    have hlen : (4 : ℝ) < eps⁻¹ :=
      (lt_inv_comm₀ (by norm_num) (neck j).eps_pos).mpr (by linarith [(neck j).eps_small])
    apply IsCompact.isClosed
    apply isCompact_range
    exact (neck j).map.contMDiffOn_toFun.continuousOn.comp_continuous
      (continuous_id.prodMk continuous_const)
      (fun z => (neck j).domain ⟨mem_univ _, by constructor <;>
        linarith [(abs_le.mp (hlevel j hj)).1, (abs_le.mp (hlevel j hj)).2]⟩)
  have hR : IsClosed R := by
    apply Set.Finite.isClosed_biUnion (alive.erase i).finite_toSet
    exact fun j hj => hFclosed j (Finset.mem_of_mem_erase hj)
  have hfront' : frontier W = F i ∪ R := by
    rw [hfront]
    ext z
    simp only [F, R, mem_union, mem_iUnion, Finset.mem_erase]
    constructor
    · rintro ⟨j, hj, hz⟩
      by_cases hji : j = i
      · subst j; exact Or.inl hz
      · exact Or.inr ⟨j, ⟨hji, hj⟩, hz⟩
    · rintro (hz | ⟨j, hj, hz⟩)
      · exact ⟨i, hi, hz⟩
      · exact ⟨j, hj.2, hz⟩
  have hdis : Disjoint (F i) R := by
    apply disjoint_iUnion_right.mpr
    intro j
    apply disjoint_iUnion_right.mpr
    intro hj
    exact hpair hi (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj).symm
  obtain ⟨K, hK, hKr, hKf, hKin⟩ := cap.exists_compact_side_of_sphere_embedding
    (fun z : Sphere 2 => (neck i).map (z, level i))
    ((neck i).isSmoothEmbedding_level ((hlevel i hi).trans_lt
      ((lt_inv_comm₀ (by norm_num) (neck i).eps_pos).mpr (by linarith [(neck i).eps_small]))))
    hinside
  have havoid : W ⊆ (interior K)ᶜ := by
    apply DifferentialGeometry.Topology.subset_compl_interior_of_frontier_subset_of_components_meet_compl
      hW.symm.subset (by rw [hKf, hfront']; exact subset_union_left)
    intro x hx
    obtain ⟨a, ha, haU⟩ := hanchor x hx
    exact ⟨a, ha, fun haK => haU (hKin haK)⟩
  let translate : Cylinder ≃ₜ Cylinder :=
    { toFun := fun z => (z.1, level i + z.2)
      invFun := fun z => (z.1, z.2 - level i)
      left_inv := by intro z; ext <;> simp
      right_inv := by intro z; ext <;> simp
      continuous_toFun := continuous_fst.prodMk (continuous_const.add continuous_snd)
      continuous_invFun := continuous_fst.prodMk (continuous_snd.sub continuous_const) }
  let T := translate.transOpenPartialHomeomorph (neck i).map.toOpenPartialHomeomorph
  have hzero (z : Sphere 2) : T (z, 0) = (neck i).map (z, level i) := by
    change (neck i).map (z, level i + 0) = _
    rw [add_zero]
  have hsrc (z : Sphere 2) : (z, 0) ∈ T.source := by
    change (z, level i + 0) ∈ (neck i).map.source
    rw [add_zero]
    have hlen : (4 : ℝ) < eps⁻¹ :=
      (lt_inv_comm₀ (by norm_num) (neck i).eps_pos).mpr (by linarith [(neck i).eps_small])
    exact (neck i).domain ⟨mem_univ _, by constructor <;>
      linarith [(abs_le.mp (hlevel i hi)).1, (abs_le.mp (hlevel i hi)).2]⟩
  let _ : ConnectedSpace (Sphere 2) := isConnected_iff_connectedSpace.mp
    (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp [ThreeSpace]))
      (0 : ThreeSpace) zero_le_one)
  obtain ⟨hinter, hregular, hnewfront, hfill⟩ :=
    DifferentialGeometry.Topology.fill_of_shared_cylinder_boundary_of_disjoint_interiors T hsrc hW hKr
      (disjoint_left.mpr (fun z hzW hzK => havoid (interior_subset hzW) hzK)) hR
      (by simpa only [hzero] using hfront') (by simpa only [hzero] using hKf)
      (by simpa only [hzero] using hdis)
  simp only [hzero] at hinter hfill
  have hKavoid : K ⊆ (interior W)ᶜ := by
    have hd : Disjoint (interior K) (interior W) :=
      disjoint_left.mpr (fun z hzK hzW => havoid (interior_subset hzW) hzK)
    rw [← hKr]
    exact (hd.closure_left isOpen_interior).subset_compl_right
  have hKconn : IsPreconnected K := by
    rw [← hKr]
    exact (isConnected_interior_of_compact_regular_neck_boundary (neck i) (hlevel i hi)
      hK hKr hKf).isPreconnected.closure
  have hfrontDis : Disjoint K (frontier (W ∪ K)) := by
    rw [hnewfront, disjoint_left]
    intro z hzK hzR
    have hzW := hWcompact.isClosed.frontier_subset (hfront'.symm ▸ (show z ∈ F i ∪ R from Or.inr hzR))
    exact disjoint_left.mp hdis ((Set.ext_iff.mp hinter z).mp ⟨hzK, hzW⟩) hzR
  have hKfill : K ⊆ interior (W ∪ K) := by
    intro z hz
    by_cases hzint : z ∈ interior K
    · exact interior_mono subset_union_right hzint
    · exact hfill (hKf ▸ ⟨subset_closure hz, hzint⟩)
  have hmeet : (K ∩ W).Nonempty := by
    rw [hinter]
    exact ⟨(neck i).map ((neck i).center, level i), mem_range_self _⟩
  let _ : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace ThreeSpace M
  refine ⟨K, hK, hKr, hKin, hKf, hinter, hWcompact.union hK, hregular,
    hnewfront, hfill, ?_, hKfill, ?_⟩
  · intro z hz
    exact DifferentialGeometry.Topology.connectedComponentIn_closed_exterior_eq_of_disjoint_frontier_union
      hK.isClosed hKconn hKavoid hfrontDis hz
  · intro x hx
    exact DifferentialGeometry.Topology.connectedComponentIn_interior_union_inter_interior_nonempty
      hW.symm.subset hK.isClosed hKconn hKfill hmeet hx

omit [PreconnectedSpace M] in
theorem exists_cap_union_on_finite_spatial_neck_frontier
    {g : SmoothRiemannianMetric I3 M} {eps : ℝ}
    {ι : Type*} (alive : Finset ι) (point : ι → M)
    (neck : ∀ i, SpatialNeck g eps (point i)) (level : ι → ℝ)
    (hlevel : ∀ i ∈ alive, |level i| < eps⁻¹)
    (hpair : (alive : Set ι).Pairwise (fun i j =>
      Disjoint (range (fun q : Sphere 2 => (neck i).map (q, level i)))
        (range (fun q : Sphere 2 => (neck j).map (q, level j)))))
    (i : ι) (hi : i ∈ alive) {U : Set M} (cap : CapCore U)
    (hinside : range (fun z : Sphere 2 => (neck i).map (z, level i)) ⊆ interior U)
    {W : Set M} (hWcompact : IsCompact W) (hW : closure (interior W) = W)
    (hfront : frontier W = ⋃ j ∈ alive, range (fun z : Sphere 2 => (neck j).map (z, level j))) :
    ∃ (K : Set M) (remaining : Finset ι),
      IsCompact K ∧ closure (interior K) = K ∧ K ⊆ interior U ∧
      frontier K = range (fun z : Sphere 2 => (neck i).map (z, level i)) ∧
      IsCompact (W ∪ K) ∧ closure (interior (W ∪ K)) = W ∪ K ∧
      remaining ⊆ alive ∧
      frontier (W ∪ K) = ⋃ j ∈ remaining, range (fun z : Sphere 2 => (neck j).map (z, level j)) ∧
      (∀ j ∈ alive, j ≠ i → (j ∈ remaining ↔
        Disjoint (range (fun z : Sphere 2 => (neck j).map (z, level j))) K)) ∧
      (∀ j ∈ alive, j ∉ remaining →
        range (fun z : Sphere 2 => (neck j).map (z, level j)) ⊆ interior (W ∪ K)) ∧
      ((range (fun z : Sphere 2 => (neck i).map (z, level i)) ∩
        closure (W \ K)).Nonempty → i ∉ remaining) ∧
      ((i ∈ remaining ∧
          range (fun z : Sphere 2 => (neck i).map (z, level i)) ⊆ frontier (W ∪ K)) ∨
        (i ∉ remaining ∧ remaining.card < alive.card ∧ K ⊆ interior (W ∪ K))) := by
  classical
  let F (j : ι) := range (fun z : Sphere 2 => (neck j).map (z, level j))
  let R := ⋃ j ∈ alive.erase i, F j
  have hcontinuous (j : ι) (hj : j ∈ alive) :
      Continuous (fun z : Sphere 2 => (neck j).map (z, level j)) := by
    exact (neck j).map.contMDiffOn_toFun.continuousOn.comp_continuous
      (continuous_id.prodMk continuous_const)
      (fun z => (neck j).domain ⟨mem_univ _, abs_lt.mp (hlevel j hj)⟩)
  have hR : IsClosed R := by
    apply Set.Finite.isClosed_biUnion (alive.erase i).finite_toSet
    intro j hj
    exact (isCompact_range (hcontinuous j (Finset.mem_of_mem_erase hj))).isClosed
  have hfront' : frontier W = F i ∪ R := by
    rw [hfront]
    ext z
    simp only [F, R, mem_union, mem_iUnion, Finset.mem_erase]
    constructor
    · rintro ⟨j, hj, hz⟩
      by_cases hji : j = i
      · subst j; exact Or.inl hz
      · exact Or.inr ⟨j, ⟨hji, hj⟩, hz⟩
    · rintro (hz | ⟨j, hj, hz⟩)
      · exact ⟨i, hi, hz⟩
      · exact ⟨j, hj.2, hz⟩
  have hdis : Disjoint (F i) R := by
    apply disjoint_iUnion_right.mpr
    intro j
    apply disjoint_iUnion_right.mpr
    intro hj
    exact hpair hi (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj).symm
  obtain ⟨K, hK, hKr, hKf, hKin⟩ := cap.exists_compact_side_of_sphere_embedding
    (fun z : Sphere 2 => (neck i).map (z, level i))
    ((neck i).isSmoothEmbedding_level (hlevel i hi))
    hinside
  let translate : Cylinder ≃ₜ Cylinder :=
    { toFun := fun z => (z.1, level i + z.2)
      invFun := fun z => (z.1, z.2 - level i)
      left_inv := by intro z; ext <;> simp
      right_inv := by intro z; ext <;> simp
      continuous_toFun := continuous_fst.prodMk (continuous_const.add continuous_snd)
      continuous_invFun := continuous_fst.prodMk (continuous_snd.sub continuous_const) }
  let T := translate.transOpenPartialHomeomorph (neck i).map.toOpenPartialHomeomorph
  have hzero (z : Sphere 2) : T (z, 0) = (neck i).map (z, level i) := by
    change (neck i).map (z, level i + 0) = _
    rw [add_zero]
  have hsrc (z : Sphere 2) : (z, 0) ∈ T.source := by
    change (z, level i + 0) ∈ (neck i).map.source
    rw [add_zero]
    exact (neck i).domain ⟨mem_univ _, abs_lt.mp (hlevel i hi)⟩
  let _ : ConnectedSpace (Sphere 2) := isConnected_iff_connectedSpace.mp
    (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp [ThreeSpace]))
      (0 : ThreeSpace) zero_le_one)
  let outside := (alive.erase i).filter (fun j => Disjoint (F j) K)
  have houtside : outside ⊆ alive := fun j hj =>
    Finset.mem_of_mem_erase (Finset.mem_filter.mp hj).1
  have hnoti : i ∉ outside := by simp [outside]
  have hFavoid (j : ι) (hj : j ∈ alive) (hji : j ≠ i) :
      Disjoint (F j) (frontier K) := by
    rw [hKf]
    exact hpair hj hi hji
  have hFin (j : ι) (hj : j ∈ alive) (hji : j ≠ i)
      (hnot : ¬ Disjoint (F j) K) : F j ⊆ interior K := by
    obtain ⟨z, hzF, hzK⟩ := Set.not_disjoint_iff.mp hnot
    have hzint : z ∈ interior K := by
      by_contra hn
      exact disjoint_left.mp (hFavoid j hj hji) hzF ⟨subset_closure hzK, hn⟩
    exact DifferentialGeometry.Topology.subset_interior_of_isPreconnected_of_disjoint_frontier
      (isPreconnected_range (hcontinuous j hj)) (hFavoid j hj hji) ⟨z, hzF, hzint⟩
  have houtfront : R \ K = ⋃ j ∈ outside, F j := by
    ext z
    constructor
    · rintro ⟨hzR, hzK⟩
      obtain ⟨j, hj, hzF⟩ := mem_iUnion₂.mp hzR
      have hjdis : Disjoint (F j) K := by
        by_contra hn
        exact hzK (interior_subset
          (hFin j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj) hn hzF))
      exact mem_iUnion₂.mpr ⟨j, Finset.mem_filter.mpr ⟨hj, hjdis⟩, hzF⟩
    · intro hz
      obtain ⟨j, hj, hzF⟩ := mem_iUnion₂.mp hz
      obtain ⟨hj, hjdis⟩ := Finset.mem_filter.mp hj
      exact ⟨mem_iUnion₂.mpr ⟨j, hj, hzF⟩, fun hzK => disjoint_left.mp hjdis hzF hzK⟩
  obtain ⟨hregular, hcases⟩ :=
    DifferentialGeometry.Topology.frontier_union_of_shared_cylinder_boundary T hsrc hW hKr
      hR (by simpa only [hzero] using hfront') (by simpa only [hzero] using hKf)
      (by simpa only [hzero] using hdis)
  simp only [hzero] at hcases
  have haccum (ht : (F i ∩ closure (W \ K)).Nonempty) : F i ⊆ interior (W ∪ K) := by
    obtain ⟨_, _, hfill⟩ :=
      DifferentialGeometry.Topology.fill_of_shared_cylinder_boundary_of_exterior_accumulation
        T hsrc hW hKr hR (by simpa only [hzero] using hfront')
        (by simpa only [hzero] using hKf) (by simpa only [hzero] using hdis)
        (by simpa only [hzero] using ht)
    simpa only [hzero] using hfill
  rcases hcases with ⟨hfrontV, hfill⟩ | ⟨hfrontV, hkeep⟩
  · refine ⟨K, outside, hK, hKr, hKin, hKf, hWcompact.union hK, hregular, houtside,
      hfrontV.trans houtfront, ?_, ?_, fun _ => hnoti, Or.inr ⟨hnoti, ?_, ?_⟩⟩
    · intro j hj hji
      simp [outside, hj, hji, F]
    · intro j hj hjout
      by_cases hji : j = i
      · subst j; exact hfill
      · exact (hFin j hj hji (by simpa [outside, hj, hji] using hjout)).trans
          (interior_mono subset_union_right)
    · exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨houtside, fun he => hnoti (he ▸ hi)⟩)
    · intro z hzK
      by_cases hzint : z ∈ interior K
      · exact interior_mono subset_union_right hzint
      · exact hfill (hKf ▸ ⟨subset_closure hzK, hzint⟩)
  · refine ⟨K, insert i outside, hK, hKr, hKin, hKf, hWcompact.union hK, hregular,
      Finset.insert_subset hi houtside, ?_, ?_, ?_, ?_, Or.inl ⟨Finset.mem_insert_self _ _, hkeep⟩⟩
    · rw [hfrontV, houtfront]
      ext z
      simp only [Finset.mem_insert, mem_iUnion, mem_union]
      aesop
    · intro j hj hji
      simp [outside, hj, hji, F]
    · intro j hj hjout
      have hji : j ≠ i := fun he => hjout (he ▸ Finset.mem_insert_self i outside)
      have hn : ¬ Disjoint (F j) K := by
        intro hd
        exact hjout (Finset.mem_insert_of_mem (Finset.mem_filter.mpr
          ⟨Finset.mem_erase.mpr ⟨hji, hj⟩, hd⟩))
      exact (hFin j hj hji hn).trans (interior_mono subset_union_right)
    · intro ht _
      exact (hkeep (mem_range_self (neck i).center)).2 (haccum ht (mem_range_self _))

omit [PreconnectedSpace M] in
theorem exists_cap_filling_on_finite_spatial_neck_frontier_of_incident_component_avoidance
    {g : SmoothRiemannianMetric I3 M} {eps : ℝ}
    {ι : Type*} (alive : Finset ι) (point : ι → M)
    (neck : ∀ i, SpatialNeck g eps (point i)) (level : ι → ℝ)
    (hlevel : ∀ i ∈ alive, |level i| < eps⁻¹)
    (hpair : (alive : Set ι).Pairwise (fun i j =>
      Disjoint (range (fun q : Sphere 2 => (neck i).map (q, level i)))
        (range (fun q : Sphere 2 => (neck j).map (q, level j)))))
    (i : ι) (hi : i ∈ alive) {U : Set M} (cap : CapCore U)
    (hinside : range (fun z : Sphere 2 => (neck i).map (z, level i)) ⊆ interior U)
    {W : Set M} (hWcompact : IsCompact W) (hW : closure (interior W) = W)
    (hfront : frontier W = ⋃ j ∈ alive, range (fun z : Sphere 2 => (neck j).map (z, level j)))
    (x : M)
    (hincident : (range (fun z : Sphere 2 => (neck i).map (z, level i)) ∩
      closure (connectedComponentIn (interior W) x)).Nonempty)
    (hanchor : ∃ a ∈ connectedComponentIn (interior W) x, a ∉ interior U) :
    ∃ (K : Set M) (remaining : Finset ι),
      IsCompact K ∧ closure (interior K) = K ∧ K ⊆ interior U ∧
      frontier K = range (fun z : Sphere 2 => (neck i).map (z, level i)) ∧
      IsCompact (W ∪ K) ∧ closure (interior (W ∪ K)) = W ∪ K ∧
      remaining ⊆ alive ∧
      frontier (W ∪ K) = ⋃ j ∈ remaining, range (fun z : Sphere 2 => (neck j).map (z, level j)) ∧
      (∀ j ∈ alive, j ≠ i → (j ∈ remaining ↔
        Disjoint (range (fun z : Sphere 2 => (neck j).map (z, level j))) K)) ∧
      (∀ j ∈ alive, j ∉ remaining →
        range (fun z : Sphere 2 => (neck j).map (z, level j)) ⊆ interior (W ∪ K)) ∧
      i ∉ remaining ∧ remaining.card < alive.card ∧ K ⊆ interior (W ∪ K) := by
  obtain ⟨K, remaining, hK, hKr, hKin, hKf, hV, hVr, hremaining,
    hfrontV, hother, hremoved, haccum, hcases⟩ :=
    exists_cap_union_on_finite_spatial_neck_frontier alive point neck level hlevel hpair
      i hi cap hinside hWcompact hW hfront
  have havoid : connectedComponentIn (interior W) x ⊆ (frontier K)ᶜ := by
    intro y hy hyK
    have hyF : y ∈ frontier W := hfront.symm ▸ mem_iUnion₂.mpr ⟨i, hi, hKf ▸ hyK⟩
    exact hyF.2 (connectedComponentIn_subset (interior W) x hy)
  have hsplit : (frontier K)ᶜ = interior K ∪ Kᶜ := by
    rw [compl_frontier_eq_union_interior, hK.isClosed.isOpen_compl.interior_eq]
  have hout : connectedComponentIn (interior W) x ⊆ Kᶜ := by
    rcases isPreconnected_connectedComponentIn.subset_or_subset isOpen_interior
      hK.isClosed.isOpen_compl (disjoint_compl_right.mono_left interior_subset)
      (havoid.trans hsplit.subset) with hin | hout
    · obtain ⟨a, ha, haU⟩ := hanchor
      exact (haU (hKin (interior_subset (hin ha)))).elim
    · exact hout
  have hiout : i ∉ remaining := by
    apply haccum
    obtain ⟨y, hyS, hyC⟩ := hincident
    refine ⟨y, hyS, closure_mono ?_ hyC⟩
    intro z hz
    exact ⟨interior_subset (connectedComponentIn_subset (interior W) x hz), hout hz⟩
  rcases hcases with ⟨hikeep, _⟩ | ⟨_, hcard, hfill⟩
  · exact (hiout hikeep).elim
  · exact ⟨K, remaining, hK, hKr, hKin, hKf, hV, hVr, hremaining,
      hfrontV, hother, hremoved, hiout, hcard, hfill⟩

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Neck/SpatialCapFilling.lean ======

-- ====== begin DifferentialGeometry/Geometry/Neck/SpatialCapEnd.lean ======
section


noncomputable section
open Set Manifold
open scoped Manifold ContDiff Topology NNReal

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

open private RecordedNeckSphere RecordedNeckSphere.map RecordedNeckSphere.range_map
  RecordedNeckSphere.point RecordedNeckSphere.neck RecordedNeckSphere.level
  RecordedNeckSphere.bound RecordedNeckSphere.param RecordedNeckSphere.mk
  RecordedNeckSphere.isPreconnected_range
  NeckFrontierState.region NeckFrontierState.compact NeckFrontierState.nonempty
  NeckFrontierState.regular NeckFrontierState.alive NeckFrontierState.sphere
  NeckFrontierState.frontier NeckFrontierState.disjoint NeckFrontierState.mk
  NeckFrontierState OrdinaryNeckMoveAtCentral OrdinaryNeckMoveAt OrdinaryNeckMove
  NeckFrontierState.exists_step_at_of_neck_central
  NeckFrontierState.exists_step_at_of_neck_preserving_incident_components NeckFrontierState.alive_nonempty
  NeckFrontierState.exists_saved_end_family_of_fair_process
  NeckFrontierState.exists_scheduled_process_of_transition
  NeckFrontierState.exists_proper_end_of_process from Submission.DG.Geometry.Neck.FiniteFrontierEnd

universe u v
variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold I3 ∞ M] [T2Space M] [PreconnectedSpace M]
  (g : SmoothRiemannianMetric I3 M) (eps : ℝ) (ι : Type v)

omit [PreconnectedSpace M] in
private theorem spatial_cap_frontier_step_of_incident_anchor
    (W : NeckFrontierState g eps ι)
    (i : ι) (hi : i ∈ NeckFrontierState.alive W)
    {U : Set M} (cap : CapCore U)
    (hinside : range (RecordedNeckSphere.map g eps (NeckFrontierState.sphere W i)) ⊆
      interior U)
    (x : M)
    (hincident : (range (RecordedNeckSphere.map g eps (NeckFrontierState.sphere W i)) ∩
      closure (connectedComponentIn (interior (NeckFrontierState.region W)) x)).Nonempty)
    (hanchor : x ∉ interior U) :
    ∃ V : NeckFrontierState g eps ι,
      NeckFrontierState.region W ⊆ NeckFrontierState.region V ∧
      (∀ (k : ι) (a : M),
        (range (RecordedNeckSphere.map g eps (NeckFrontierState.sphere W k)) ∩
          closure (connectedComponentIn (interior (NeckFrontierState.region W)) a)).Nonempty →
        a ∈ interior (NeckFrontierState.region V) ∧
        (range (RecordedNeckSphere.map g eps (NeckFrontierState.sphere V k)) ∩
          closure (connectedComponentIn (interior (NeckFrontierState.region V)) a)).Nonempty) ∧
      NeckFrontierState.alive V ⊂ NeckFrontierState.alive W ∧
      NeckFrontierState.sphere V = NeckFrontierState.sphere W ∧
      i ∉ NeckFrontierState.alive V := by
  classical
  have hfront : frontier (NeckFrontierState.region W) = ⋃ j ∈ NeckFrontierState.alive W,
      range (fun z : Sphere 2 => (RecordedNeckSphere.neck (NeckFrontierState.sphere W j)).map
        (z, RecordedNeckSphere.level (NeckFrontierState.sphere W j))) := by
    simpa only [RecordedNeckSphere.range_map] using NeckFrontierState.frontier W
  have hpair : (NeckFrontierState.alive W : Set ι).Pairwise (fun j k =>
      Disjoint (range (fun z : Sphere 2 => (RecordedNeckSphere.neck (NeckFrontierState.sphere W j)).map
        (z, RecordedNeckSphere.level (NeckFrontierState.sphere W j))))
        (range (fun z : Sphere 2 => (RecordedNeckSphere.neck (NeckFrontierState.sphere W k)).map
          (z, RecordedNeckSphere.level (NeckFrontierState.sphere W k))))) := by
    simpa only [RecordedNeckSphere.range_map] using NeckFrontierState.disjoint W
  have hlevel (j : ι) : |RecordedNeckSphere.level (NeckFrontierState.sphere W j)| < eps⁻¹ := by
    have hlen : (4 : ℝ) < eps⁻¹ :=
      (lt_inv_comm₀ (by norm_num)
        (RecordedNeckSphere.neck (NeckFrontierState.sphere W j)).eps_pos).mpr
        (by linarith [(RecordedNeckSphere.neck (NeckFrontierState.sphere W j)).eps_small])
    exact (RecordedNeckSphere.bound (NeckFrontierState.sphere W j)).trans_lt hlen
  have hx : x ∈ interior (NeckFrontierState.region W) :=
    connectedComponentIn_nonempty_iff.mp (closure_nonempty_iff.mp
      ⟨hincident.choose, hincident.choose_spec.2⟩)
  obtain ⟨K, remaining, _, _, _, _, hVK, hVR, hremaining,
      hVF, _, _, hiout, _, _⟩ :=
    exists_cap_filling_on_finite_spatial_neck_frontier_of_incident_component_avoidance
      (NeckFrontierState.alive W)
      (fun j => RecordedNeckSphere.point (NeckFrontierState.sphere W j))
      (fun j => RecordedNeckSphere.neck (NeckFrontierState.sphere W j))
      (fun j => RecordedNeckSphere.level (NeckFrontierState.sphere W j))
      (fun j _ => hlevel j) hpair i hi cap
      (by simpa only [RecordedNeckSphere.range_map] using hinside)
      (NeckFrontierState.compact W) (NeckFrontierState.regular W) hfront x
      (by simpa only [RecordedNeckSphere.range_map] using hincident)
      ⟨x, mem_connectedComponentIn hx, hanchor⟩
  let V : NeckFrontierState g eps ι :=
    NeckFrontierState.mk (NeckFrontierState.region W ∪ K) hVK
      ((NeckFrontierState.nonempty W).mono subset_union_left) hVR
      remaining (NeckFrontierState.sphere W)
      (by simpa only [RecordedNeckSphere.range_map] using hVF)
      (fun j hj k hk hjk => NeckFrontierState.disjoint W
        (hremaining hj) (hremaining hk) hjk)
  refine ⟨V, subset_union_left, ?_, ?_, rfl, hiout⟩
  · intro k a ha
    have haW : a ∈ interior (NeckFrontierState.region W) :=
      connectedComponentIn_nonempty_iff.mp (closure_nonempty_iff.mp
        ⟨ha.choose, ha.choose_spec.2⟩)
    refine ⟨interior_mono subset_union_left haW, ?_⟩
    obtain ⟨z, hzF, hzC⟩ := ha
    exact ⟨z, hzF,
      closure_mono (connectedComponentIn_mono a (interior_mono subset_union_left)) hzC⟩
  · change remaining ⊂ NeckFrontierState.alive W
    exact Finset.ssubset_iff_subset_ne.mpr
      ⟨hremaining, fun he => hiout (he ▸ hi)⟩


omit [PreconnectedSpace M] in
private theorem spatial_neck_or_cap_frontier_step_of_incident_anchor
    (W : NeckFrontierState g eps ι)
    (heps : eps ≤ Classical.choose (exists_spatial_neck_level_graph_tolerance.{u}))
    (hepsstep : eps ≤ Classical.choose (exists_spatial_neck_finite_frontier_step_tolerance.{u, v}))
    (i : ι) (hi : i ∈ NeckFrontierState.alive W)
    (A : ℝ) (x : M) (hx : metricScalarAt g x ≤ A)
    (hincident : (range (RecordedNeckSphere.map g eps (NeckFrontierState.sphere W i)) ∩
      closure (connectedComponentIn (interior (NeckFrontierState.region W)) x)).Nonempty)
    (halternative :
      Nonempty (SpatialNeck g eps ((RecordedNeckSphere.neck (NeckFrontierState.sphere W i)).map
        ((RecordedNeckSphere.neck (NeckFrontierState.sphere W i)).center,
          RecordedNeckSphere.level (NeckFrontierState.sphere W i)))) ∨
      ∃ U : CompactDomain M, Nonempty (CapCore U.carrier) ∧
        range (RecordedNeckSphere.map g eps (NeckFrontierState.sphere W i)) ⊆ interior U.carrier ∧
        ∀ a : M, metricScalarAt g a ≤ A → a ∉ interior U.carrier) :
    ∃ V : NeckFrontierState g eps ι,
      NeckFrontierState.region W ⊆ NeckFrontierState.region V ∧
      (∀ k a, (range (RecordedNeckSphere.map g eps (NeckFrontierState.sphere W k)) ∩
        closure (connectedComponentIn (interior (NeckFrontierState.region W)) a)).Nonempty →
        a ∈ interior (NeckFrontierState.region V) ∧
          (range (RecordedNeckSphere.map g eps (NeckFrontierState.sphere V k)) ∩
            closure (connectedComponentIn (interior (NeckFrontierState.region V)) a)).Nonempty) ∧
      (OrdinaryNeckMoveAt g eps ι W V i ∨
        (NeckFrontierState.alive V ⊂ NeckFrontierState.alive W ∧
          NeckFrontierState.sphere V = NeckFrontierState.sphere W)) := by
  rcases halternative with hneck | ⟨U, ⟨cap⟩, hinside, hlow⟩
  · obtain ⟨V, hWV, hpreserve, hordinary | hreturn⟩ :=
      NeckFrontierState.exists_step_at_of_neck_preserving_incident_components
        g eps ι W i hi heps hepsstep hneck
    · rcases hordinary with ⟨halive, hi', p, nk, P, hsource, hregion, hP0, hP1, hother,
        hinter, hfill, hcontrolled, hband, hpoint, hcentral⟩
      exact ⟨V, hWV, hpreserve, Or.inl ⟨halive, hi', p, nk, P, hsource, hregion,
        hP0, hP1, hother, hinter, hfill, hcontrolled, hband, hpoint, hcentral⟩⟩
    · exact ⟨V, hWV, hpreserve, Or.inr hreturn⟩
  · obtain ⟨V, hWV, hpreserve, hlt, hsphere, _⟩ :=
      spatial_cap_frontier_step_of_incident_anchor g eps ι W i hi cap hinside x hincident (hlow x hx)
    exact ⟨V, hWV, hpreserve, Or.inr ⟨hlt, hsphere⟩⟩


private theorem spatial_cap_frontier_step
    (W : NeckFrontierState g eps ι)
    (heps : eps ≤ Classical.choose (exists_spatial_neck_level_graph_tolerance.{u}))
    (hepsstep : eps ≤ Classical.choose (exists_spatial_neck_finite_frontier_step_tolerance.{u, v}))
    (i : ι) (hi : i ∈ NeckFrontierState.alive W)
    (A : ℝ)
    (hanchor : ∀ x ∈ interior (NeckFrontierState.region W),
      ∃ a ∈ connectedComponentIn (interior (NeckFrontierState.region W)) x,
        metricScalarAt g a ≤ A)
    (halternative :
      Nonempty (SpatialNeck g eps ((RecordedNeckSphere.neck (NeckFrontierState.sphere W i)).map
        ((RecordedNeckSphere.neck (NeckFrontierState.sphere W i)).center,
          RecordedNeckSphere.level (NeckFrontierState.sphere W i)))) ∨
      ∃ (U : CompactDomain M), Nonempty (CapCore U.carrier) ∧
        range (RecordedNeckSphere.map g eps (NeckFrontierState.sphere W i)) ⊆ interior U.carrier ∧
        ∀ a : M, metricScalarAt g a ≤ A → a ∉ interior U.carrier) :
    ∃ V : NeckFrontierState g eps ι,
      NeckFrontierState.region W ⊆ NeckFrontierState.region V ∧
      (∀ x ∈ interior (NeckFrontierState.region V),
        ∃ a ∈ connectedComponentIn (interior (NeckFrontierState.region V)) x,
          metricScalarAt g a ≤ A) ∧
      (OrdinaryNeckMoveAt g eps ι W V i ∨
        (NeckFrontierState.alive V ⊂ NeckFrontierState.alive W ∧
          NeckFrontierState.sphere V = NeckFrontierState.sphere W)) := by
  classical
  have htransfer {V : NeckFrontierState g eps ι}
      (hWV : NeckFrontierState.region W ⊆ NeckFrontierState.region V)
      (hcomponents : ∀ x ∈ interior (NeckFrontierState.region V),
        (connectedComponentIn (interior (NeckFrontierState.region V)) x ∩
          interior (NeckFrontierState.region W)).Nonempty) :
      ∀ x ∈ interior (NeckFrontierState.region V),
        ∃ a ∈ connectedComponentIn (interior (NeckFrontierState.region V)) x,
          metricScalarAt g a ≤ A := by
    intro x hx
    obtain ⟨z, hzC, hzW⟩ := hcomponents x hx
    obtain ⟨a, haC, haA⟩ := hanchor z hzW
    refine ⟨a, ?_, haA⟩
    rw [connectedComponentIn_eq hzC]
    exact connectedComponentIn_mono z (interior_mono hWV) haC
  rcases halternative with hn | ⟨U, ⟨cap⟩, hinside, hlow⟩
  · obtain ⟨V, hWV, _, _, hcomponents, hm | hr⟩ :=
      NeckFrontierState.exists_step_at_of_neck_central g eps ι W i hi heps hepsstep hn
    · rcases hm with ⟨halive, hia, p, nk, P, hsource, hregion, hP0, hP1, hother,
        hinter, hfill, hcontrolled, hband, hpoint, hcentral⟩
      exact ⟨V, hWV, htransfer hWV hcomponents, Or.inl ⟨halive, hia, p, nk, P, hsource,
        hregion, hP0, hP1, hother, hinter, hfill, hcontrolled, hband, hpoint, hcentral⟩⟩
    · exact ⟨V, hWV, htransfer hWV hcomponents, Or.inr hr⟩
  · have hfront : frontier (NeckFrontierState.region W) = ⋃ j ∈ NeckFrontierState.alive W,
        range (fun z : Sphere 2 => (RecordedNeckSphere.neck (NeckFrontierState.sphere W j)).map
          (z, RecordedNeckSphere.level (NeckFrontierState.sphere W j))) := by
      simpa only [RecordedNeckSphere.range_map] using NeckFrontierState.frontier W
    have hpair : (NeckFrontierState.alive W : Set ι).Pairwise (fun i j =>
        Disjoint (range (fun z : Sphere 2 => (RecordedNeckSphere.neck (NeckFrontierState.sphere W i)).map
          (z, RecordedNeckSphere.level (NeckFrontierState.sphere W i))))
          (range (fun z : Sphere 2 => (RecordedNeckSphere.neck (NeckFrontierState.sphere W j)).map
            (z, RecordedNeckSphere.level (NeckFrontierState.sphere W j))))) := by
      simpa only [RecordedNeckSphere.range_map] using NeckFrontierState.disjoint W
    obtain ⟨K, _, _, _, _, _, hVK, hVR, hVF, _, _, _, hcomponents⟩ :=
      exists_cap_filling_on_finite_spatial_neck_frontier_of_componentwise_avoidance
        (NeckFrontierState.alive W)
        (fun j => RecordedNeckSphere.point (NeckFrontierState.sphere W j))
        (fun j => RecordedNeckSphere.neck (NeckFrontierState.sphere W j))
        (fun j => RecordedNeckSphere.level (NeckFrontierState.sphere W j))
        (fun j _ => RecordedNeckSphere.bound (NeckFrontierState.sphere W j)) hpair i hi cap
        (by simpa only [RecordedNeckSphere.range_map] using hinside)
        (NeckFrontierState.compact W) (NeckFrontierState.regular W) hfront
        (by
          intro x hx
          obtain ⟨a, haC, haA⟩ := hanchor x hx
          exact ⟨a, haC, hlow a haA⟩)
    let V : NeckFrontierState g eps ι :=
      NeckFrontierState.mk (NeckFrontierState.region W ∪ K) hVK
        ((NeckFrontierState.nonempty W).mono subset_union_left) hVR
        ((NeckFrontierState.alive W).erase i) (NeckFrontierState.sphere W)
        (by simpa only [RecordedNeckSphere.range_map] using hVF)
        (fun j hj k hk hjk => (NeckFrontierState.disjoint W)
          (Finset.mem_of_mem_erase hj) (Finset.mem_of_mem_erase hk) hjk)
    exact ⟨V, subset_union_left, htransfer subset_union_left hcomponents,
      Or.inr ⟨Finset.erase_ssubset hi, rfl⟩⟩

private theorem spatial_cap_fair_frontier_process [NoncompactSpace M]
    (W₀ : NeckFrontierState g eps ι)
    (heps : eps ≤ Classical.choose (exists_spatial_neck_level_graph_tolerance.{u}))
    (hepsstep : eps ≤ Classical.choose (exists_spatial_neck_finite_frontier_step_tolerance.{u, v}))
    (A : ℝ)
    (hanchor : ∀ x ∈ interior (NeckFrontierState.region W₀),
      ∃ a ∈ connectedComponentIn (interior (NeckFrontierState.region W₀)) x,
        metricScalarAt g a ≤ A)
    (hmodels : ∀ (p : M) (nk : SpatialNeck g eps p) (level : ℝ), |level| ≤ 4 →
      nk.map (nk.center, level) ∉ interior (NeckFrontierState.region W₀) →
      Nonempty (SpatialNeck g eps (nk.map (nk.center, level))) ∨
      ∃ U : CompactDomain M, Nonempty (CapCore U.carrier) ∧
        range (fun z : Sphere 2 => nk.map (z, level)) ⊆ interior U.carrier ∧
        ∀ a : M, metricScalarAt g a ≤ A → a ∉ interior U.carrier) :
    ∃ (seq : ℕ → NeckFrontierState g eps ι) (selected : ℕ → ι),
      seq 0 = W₀ ∧ Monotone (fun n => NeckFrontierState.region (seq n)) ∧
      Antitone (fun n => NeckFrontierState.alive (seq n)) ∧
      (∀ n, selected n ∈ NeckFrontierState.alive (seq n)) ∧
      (∀ n, OrdinaryNeckMoveAt g eps ι (seq n) (seq (n + 1)) (selected n) ∨
        (NeckFrontierState.alive (seq (n + 1)) ⊂ NeckFrontierState.alive (seq n) ∧
          NeckFrontierState.sphere (seq (n + 1)) = NeckFrontierState.sphere (seq n))) ∧
      ∃ N : ℕ, (NeckFrontierState.alive (seq N)).Nonempty ∧
        (∀ n, N ≤ n → NeckFrontierState.alive (seq n) = NeckFrontierState.alive (seq N)) ∧
        (∀ n, N ≤ n → OrdinaryNeckMoveAt g eps ι (seq n) (seq (n + 1)) (selected n)) ∧
        ∀ i ∈ NeckFrontierState.alive (seq N), {n | selected n = i}.Infinite := by
  classical
  let P (W : NeckFrontierState g eps ι) : Prop :=
    NeckFrontierState.region W₀ ⊆ NeckFrontierState.region W ∧
      ∀ x ∈ interior (NeckFrontierState.region W),
        ∃ a ∈ connectedComponentIn (interior (NeckFrontierState.region W)) x,
          metricScalarAt g a ≤ A
  have hstep : ∀ W, P W → ∀ i ∈ NeckFrontierState.alive W,
      ∃ V : NeckFrontierState g eps ι,
        NeckFrontierState.region W ⊆ NeckFrontierState.region V ∧ P V ∧
        (OrdinaryNeckMoveAt g eps ι W V i ∨
          (NeckFrontierState.alive V ⊂ NeckFrontierState.alive W ∧
            NeckFrontierState.sphere V = NeckFrontierState.sphere W)) := by
    intro W hW i hi
    let f := NeckFrontierState.sphere W i
    have hx : (RecordedNeckSphere.neck f).map
        ((RecordedNeckSphere.neck f).center, RecordedNeckSphere.level f) ∈
        frontier (NeckFrontierState.region W) := by
      rw [NeckFrontierState.frontier W]
      refine mem_iUnion₂.mpr ⟨i, hi, ?_⟩
      rw [RecordedNeckSphere.range_map]
      exact mem_range_self _
    have hlocal := hmodels (RecordedNeckSphere.point f) (RecordedNeckSphere.neck f)
      (RecordedNeckSphere.level f) (RecordedNeckSphere.bound f)
      (fun h => hx.2 (interior_mono hW.1 h))
    have halternative : Nonempty (SpatialNeck g eps
        ((RecordedNeckSphere.neck f).map ((RecordedNeckSphere.neck f).center,
          RecordedNeckSphere.level f))) ∨
        ∃ U : CompactDomain M, Nonempty (CapCore U.carrier) ∧
          range (RecordedNeckSphere.map g eps f) ⊆ interior U.carrier ∧
          ∀ a : M, metricScalarAt g a ≤ A → a ∉ interior U.carrier := by
      simpa only [RecordedNeckSphere.range_map] using hlocal
    obtain ⟨V, hWV, hVA, hmove⟩ :=
      spatial_cap_frontier_step g eps ι W heps hepsstep i hi A hW.2 halternative
    exact ⟨V, hWV, ⟨hW.1.trans hWV, hVA⟩, hmove⟩
  obtain ⟨schedule, _, hfair⟩ :=
    (NeckFrontierState.alive W₀).finite_toSet.countable.exists_sequence_cofinal_fibers
      (NeckFrontierState.alive_nonempty g eps ι W₀)
  obtain ⟨seq, selected, hzero, hmono, hanti, _, hselected, hschedule, hsteps, N, hN⟩ :=
    NeckFrontierState.exists_scheduled_process_of_transition g eps ι W₀ schedule P
      ⟨Subset.rfl, hanchor⟩ hstep
  have hstable (n : ℕ) (hn : N ≤ n) :
      NeckFrontierState.alive (seq n) = NeckFrontierState.alive (seq N) := by
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih => exact (hN n hn).1.trans ih
  refine ⟨seq, selected, hzero, hmono, hanti, hselected, hsteps, N,
    NeckFrontierState.alive_nonempty g eps ι (seq N), hstable, hN, ?_⟩
  intro i hi
  apply Set.infinite_of_forall_exists_gt
  intro a
  have hi0 : i ∈ NeckFrontierState.alive W₀ := by
    simpa only [hzero] using hanti (Nat.zero_le N) hi
  obtain ⟨n, hn, hsi⟩ := hfair i hi0 (max N (a + 1))
  have hNn : N ≤ n := (le_max_left _ _).trans hn
  have hin : i ∈ NeckFrontierState.alive (seq n) := (hstable n hNn).symm ▸ hi
  have hselectedi : selected n = i := (hschedule n (hsi.symm ▸ hin)).trans hsi
  exact ⟨n, hselectedi, lt_of_lt_of_le (Nat.lt_succ_self a) ((le_max_right _ _).trans hn)⟩

section
omit [PreconnectedSpace M]

open scoped Classical in
private def NeckFrontierState.anchoredLabels (S : NeckFrontierState g eps ι) (A : ℝ) : Finset ι :=
  (NeckFrontierState.alive S).filter fun i => ∃ a : M,
    metricScalarAt g a ≤ A ∧
      (range (RecordedNeckSphere.map g eps (NeckFrontierState.sphere S i)) ∩
        closure (connectedComponentIn (interior (NeckFrontierState.region S)) a)).Nonempty

omit [T2Space M] in
private theorem NeckFrontierState.anchoredLabels_nonempty [PreconnectedSpace M] [NoncompactSpace M]
    (S : NeckFrontierState g eps ι) (A : ℝ)
    (ha : ∃ a ∈ interior (NeckFrontierState.region S), metricScalarAt g a ≤ A) :
    (S.anchoredLabels g eps ι A).Nonempty := by
  classical
  obtain ⟨a, ha, haA⟩ := ha
  let _ : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace ThreeSpace M
  have hproper : NeckFrontierState.region S ≠ univ := by
    intro h
    exact noncompact_univ (X := M) (h ▸ NeckFrontierState.compact S)
  obtain ⟨x, hxF, hxC⟩ :=
    DifferentialGeometry.Topology.frontier_inter_closure_interior_component_nonempty hproper ha
  rw [NeckFrontierState.frontier S] at hxF
  obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hxF
  exact ⟨i, Finset.mem_filter.mpr ⟨hi, a, haA, x, hxi, hxC⟩⟩

private theorem spatial_cap_fair_anchored_frontier_process [PreconnectedSpace M] [NoncompactSpace M]
    (W₀ : NeckFrontierState g eps ι)
    (heps : eps ≤ Classical.choose (exists_spatial_neck_level_graph_tolerance.{u}))
    (hepsstep : eps ≤ Classical.choose (exists_spatial_neck_finite_frontier_step_tolerance.{u, v}))
    (A : ℝ)
    (hanchor : ∃ a ∈ interior (NeckFrontierState.region W₀), metricScalarAt g a ≤ A)
    (hmodels : ∀ (p : M) (nk : SpatialNeck g eps p) (level : ℝ), |level| ≤ 4 →
      nk.map (nk.center, level) ∉ interior (NeckFrontierState.region W₀) →
      Nonempty (SpatialNeck g eps (nk.map (nk.center, level))) ∨
      ∃ U : CompactDomain M, Nonempty (CapCore U.carrier) ∧
        range (fun z : Sphere 2 => nk.map (z, level)) ⊆ interior U.carrier ∧
        ∀ a : M, metricScalarAt g a ≤ A → a ∉ interior U.carrier) :
    ∃ (seq : ℕ → NeckFrontierState g eps ι) (selected : ℕ → ι),
      seq 0 = W₀ ∧ Monotone (fun n => NeckFrontierState.region (seq n)) ∧
      Antitone (fun n => NeckFrontierState.alive (seq n)) ∧
      (∀ n, selected n ∈ (seq n).anchoredLabels g eps ι A) ∧
      (∀ n, OrdinaryNeckMoveAt g eps ι (seq n) (seq (n + 1)) (selected n) ∨
        (NeckFrontierState.alive (seq (n + 1)) ⊂ NeckFrontierState.alive (seq n) ∧
          NeckFrontierState.sphere (seq (n + 1)) = NeckFrontierState.sphere (seq n))) ∧
      (∀ n j, j ∈ (seq n).anchoredLabels g eps ι A →
        j ∈ NeckFrontierState.alive (seq (n + 1)) →
        j ∈ (seq (n + 1)).anchoredLabels g eps ι A) ∧
      (∀ n j, selected n ≠ j →
        NeckFrontierState.sphere (seq (n + 1)) j = NeckFrontierState.sphere (seq n) j) ∧
      (∀ n, NeckFrontierState.alive (seq n) ⊆ NeckFrontierState.alive W₀) ∧
      (∀ n j, (∀ k, k < n → selected k ≠ j) →
        NeckFrontierState.sphere (seq n) j = NeckFrontierState.sphere W₀ j) ∧
      ∃ N : ℕ, ((seq N).anchoredLabels g eps ι A).Nonempty ∧
        (∀ n, N ≤ n → NeckFrontierState.alive (seq n) = NeckFrontierState.alive (seq N)) ∧
        (∀ n, N ≤ n → (seq n).anchoredLabels g eps ι A = (seq N).anchoredLabels g eps ι A) ∧
        (∀ n, N ≤ n → OrdinaryNeckMoveAt g eps ι (seq n) (seq (n + 1)) (selected n)) ∧
        ∀ i ∈ (seq N).anchoredLabels g eps ι A, {n | selected n = i}.Infinite := by
  classical
  let State := {W : NeckFrontierState g eps ι //
    NeckFrontierState.region W₀ ⊆ NeckFrontierState.region W}
  have hanchorW (W : State) :
      ∃ a ∈ interior (NeckFrontierState.region W.val), metricScalarAt g a ≤ A := by
    obtain ⟨a, ha, haA⟩ := hanchor
    exact ⟨a, interior_mono W.property ha, haA⟩
  have hne (W : State) : (W.val.anchoredLabels g eps ι A).Nonempty :=
    NeckFrontierState.anchoredLabels_nonempty g eps ι W.val A (hanchorW W)
  have hne₀ : (NeckFrontierState.alive W₀).Nonempty :=
    (NeckFrontierState.anchoredLabels_nonempty g eps ι W₀ A hanchor).mono
      (Finset.filter_subset _ _)
  obtain ⟨schedule, _, hfair⟩ :=
    (NeckFrontierState.alive W₀).finite_toSet.countable.exists_sequence_cofinal_fibers hne₀
  let pick (n : ℕ) (W : State) : ι :=
    if schedule n ∈ W.val.anchoredLabels g eps ι A then schedule n else (hne W).choose
  have hpick (n : ℕ) (W : State) : pick n W ∈ W.val.anchoredLabels g eps ι A := by
    dsimp only [pick]
    split
    · assumption
    · exact (hne W).choose_spec
  have hnext (n : ℕ) (W : State) : ∃ V : State,
      NeckFrontierState.region W.val ⊆ NeckFrontierState.region V.val ∧
      (∀ j, j ∈ W.val.anchoredLabels g eps ι A → j ∈ NeckFrontierState.alive V.val →
        j ∈ V.val.anchoredLabels g eps ι A) ∧
      (OrdinaryNeckMoveAt g eps ι W.val V.val (pick n W) ∨
        (NeckFrontierState.alive V.val ⊂ NeckFrontierState.alive W.val ∧
          NeckFrontierState.sphere V.val = NeckFrontierState.sphere W.val)) := by
    obtain ⟨hi, a, haA, hincident⟩ := Finset.mem_filter.mp (hpick n W)
    let f := NeckFrontierState.sphere W.val (pick n W)
    have hxfront : (RecordedNeckSphere.neck f).map
        ((RecordedNeckSphere.neck f).center, RecordedNeckSphere.level f) ∈
        frontier (NeckFrontierState.region W.val) := by
      rw [NeckFrontierState.frontier W.val]
      refine mem_iUnion₂.mpr ⟨pick n W, hi, ?_⟩
      rw [RecordedNeckSphere.range_map]
      exact mem_range_self _
    have halt := hmodels (RecordedNeckSphere.point f) (RecordedNeckSphere.neck f)
      (RecordedNeckSphere.level f) (RecordedNeckSphere.bound f)
      (fun h => hxfront.2 (interior_mono W.property h))
    have halt' : Nonempty (SpatialNeck g eps ((RecordedNeckSphere.neck f).map
        ((RecordedNeckSphere.neck f).center, RecordedNeckSphere.level f))) ∨
        ∃ U : CompactDomain M, Nonempty (CapCore U.carrier) ∧
          range (RecordedNeckSphere.map g eps f) ⊆ interior U.carrier ∧
          ∀ a : M, metricScalarAt g a ≤ A → a ∉ interior U.carrier := by
      simpa only [RecordedNeckSphere.range_map] using halt
    obtain ⟨V, hWV, hpreserve, hmove⟩ :=
      spatial_neck_or_cap_frontier_step_of_incident_anchor g eps ι W.val heps hepsstep
        (pick n W) hi A a haA hincident halt'
    refine ⟨⟨V, W.property.trans hWV⟩, hWV, ?_, hmove⟩
    intro j hj hjV
    obtain ⟨_, b, hbA, hb⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_filter.mpr ⟨hjV, b, hbA, (hpreserve j b hb).2⟩
  choose next hnext using hnext
  let states : ℕ → State := Nat.rec ⟨W₀, Subset.rfl⟩ (fun n W => next n W)
  let seq (n) := (states n).val
  let selected (n) := pick n (states n)
  have hmono : Monotone (fun n => NeckFrontierState.region (seq n)) :=
    monotone_nat_of_le_succ (fun n => (hnext n (states n)).1)
  have hsteps (n) : OrdinaryNeckMoveAt g eps ι (seq n) (seq (n + 1)) (selected n) ∨
      (NeckFrontierState.alive (seq (n + 1)) ⊂ NeckFrontierState.alive (seq n) ∧
        NeckFrontierState.sphere (seq (n + 1)) = NeckFrontierState.sphere (seq n)) :=
    (hnext n (states n)).2.2
  have hanti : Antitone (fun n => NeckFrontierState.alive (seq n)) := by
    apply antitone_nat_of_succ_le
    intro n
    rcases hsteps n with hn | hd
    · exact hn.1.le
    · exact hd.1.le
  have hsurvive (n j) (hj : j ∈ (seq n).anchoredLabels g eps ι A)
      (halive : j ∈ NeckFrontierState.alive (seq (n + 1))) :
      j ∈ (seq (n + 1)).anchoredLabels g eps ι A :=
    (hnext n (states n)).2.1 j hj halive
  obtain ⟨N, hN⟩ := DifferentialGeometry.Topology.exists_eventually_eq_of_antitone_surviving
    (alive := fun n => (NeckFrontierState.alive (seq n) : Set ι))
    (active := fun n => ((seq n).anchoredLabels g eps ι A : Set ι))
    (NeckFrontierState.alive W₀).finite_toSet hanti
    (fun _ => Finset.filter_subset _ _) (fun n j hj => hsurvive n j hj.1 hj.2)
  have hstable (n) (hn : N ≤ n) :
      NeckFrontierState.alive (seq n) = NeckFrontierState.alive (seq N) :=
    Finset.coe_injective (hN n hn).1
  have hactive (n) (hn : N ≤ n) :
      (seq n).anchoredLabels g eps ι A = (seq N).anchoredLabels g eps ι A :=
    Finset.coe_injective (hN n hn).2
  have hordinary (n) (hn : N ≤ n) :
      OrdinaryNeckMoveAt g eps ι (seq n) (seq (n + 1)) (selected n) := by
    rcases hsteps n with ho | hd
    · exact ho
    · have heq : NeckFrontierState.alive (seq (n + 1)) = NeckFrontierState.alive (seq n) :=
        (hstable (n + 1) (hn.trans (Nat.le_succ n))).trans (hstable n hn).symm
      exact ((heq ▸ hd.1).ne rfl).elim
  have hunchanged (n j) (hne : selected n ≠ j) :
      NeckFrontierState.sphere (seq (n + 1)) j = NeckFrontierState.sphere (seq n) j := by
    rcases hsteps n with ho | hd
    · obtain ⟨_, _, _, _, _, _, _, _, _, hother, _⟩ := ho
      exact hother j (Ne.symm hne)
    · exact congrFun hd.2 j
  have hinitial (n j) (hnot : ∀ k, k < n → selected k ≠ j) :
      NeckFrontierState.sphere (seq n) j = NeckFrontierState.sphere W₀ j := by
    induction n with
    | zero => rfl
    | succ n ih =>
      exact (hunchanged n j (hnot n (Nat.lt_succ_self n))).trans
        (ih (fun k hk => hnot k (hk.trans (Nat.lt_succ_self n))))
  refine ⟨seq, selected, rfl, hmono, hanti, fun n => hpick n (states n),
    hsteps, hsurvive, hunchanged, fun n => hanti (Nat.zero_le n), hinitial,
    N, hne (states N), hstable, hactive, hordinary, ?_⟩
  intro i hi
  apply Set.infinite_of_forall_exists_gt
  intro k
  have hiN : i ∈ NeckFrontierState.alive (seq N) := (Finset.mem_filter.mp hi).1
  have hi₀ : i ∈ NeckFrontierState.alive W₀ := hanti (Nat.zero_le N) hiN
  obtain ⟨n, hn, hsi⟩ := hfair i hi₀ (max N (k + 1))
  have hNn : N ≤ n := (le_max_left _ _).trans hn
  have hin : i ∈ (seq n).anchoredLabels g eps ι A := (hactive n hNn).symm ▸ hi
  have hselect : selected n = i := (ite_eq_left (hsi.symm ▸ hin)).trans hsi
  exact ⟨n, hselect, lt_of_lt_of_le (Nat.lt_succ_self k) ((le_max_right _ _).trans hn)⟩



private theorem NeckFrontierState.exists_boundaryAtlas (S : NeckFrontierState g eps ι) :
    Nonempty (DifferentialGeometry.Topology.SmoothBoundaryAtlas I3 3 (NeckFrontierState.region S)) := by
  let J := {i // i ∈ (NeckFrontierState.alive S)}
  let _ : Finite J := (NeckFrontierState.alive S).finite_toSet.to_subtype
  have hlevel (i : J) : |(RecordedNeckSphere.level (NeckFrontierState.sphere S i.val))| < eps⁻¹ := by
    have hlen : (4 : ℝ) < eps⁻¹ :=
      (lt_inv_comm₀ (by norm_num) (RecordedNeckSphere.neck (NeckFrontierState.sphere S i.val)).eps_pos).mpr
        (by linarith [(RecordedNeckSphere.neck (NeckFrontierState.sphere S i.val)).eps_small])
    exact (RecordedNeckSphere.bound (NeckFrontierState.sphere S i.val)).trans_lt hlen
  obtain ⟨C, _⟩ := exists_smoothBoundaryAtlas_of_finite_spatial_neck_levels g
    (fun i : J => (RecordedNeckSphere.point (NeckFrontierState.sphere S i.val))) (fun i => (RecordedNeckSphere.neck (NeckFrontierState.sphere S i.val)))
    (fun i => (RecordedNeckSphere.level (NeckFrontierState.sphere S i.val))) hlevel (fun i => (RecordedNeckSphere.param (NeckFrontierState.sphere S i.val)))
    (fun i j hij => (NeckFrontierState.disjoint S) i.property j.property (fun h => hij (Subtype.ext h)))
    (NeckFrontierState.regular S) (by
      intro x hx
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp ((NeckFrontierState.frontier S) ▸ hx)
      exact mem_iUnion.mpr ⟨⟨i, hi⟩, hxi⟩)
  exact ⟨C⟩

private theorem NeckFrontierState.locallyConnectedSpace (S : NeckFrontierState g eps ι) :
    LocallyConnectedSpace (NeckFrontierState.region S) := by
  obtain ⟨C⟩ := NeckFrontierState.exists_boundaryAtlas g eps ι S
  let _ := C.toChartedSpace
  let _ := C.isManifold
  exact ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 3) (NeckFrontierState.region S)

private theorem NeckFrontierState.discrete_connectedComponents (S : NeckFrontierState g eps ι) :
    DiscreteTopology (ConnectedComponents (NeckFrontierState.region S)) := by
  let _ := NeckFrontierState.locallyConnectedSpace g eps ι S
  infer_instance

private theorem NeckFrontierState.closure_component_interior
    (S : NeckFrontierState g eps ι) {a : M} (ha : a ∈ interior (NeckFrontierState.region S)) :
    closure (connectedComponentIn (interior (NeckFrontierState.region S)) a) = connectedComponentIn (NeckFrontierState.region S) a := by
  obtain ⟨C⟩ := NeckFrontierState.exists_boundaryAtlas g eps ι S
  let _ := NeckFrontierState.locallyConnectedSpace g eps ι S
  rw [C.connectedComponentIn_interior_eq_interior_connectedComponentIn ha]
  exact DifferentialGeometry.Topology.closure_interior_connectedComponentIn (NeckFrontierState.regular S) a

private theorem NeckFrontierState.mem_anchoredLabels_iff
    (S : NeckFrontierState g eps ι) (A : ℝ)
    (hlow : {a | metricScalarAt g a ≤ A} ⊆ interior (NeckFrontierState.region S)) (i : ι) :
    i ∈ NeckFrontierState.anchoredLabels g eps ι S A ↔ i ∈ (NeckFrontierState.alive S) ∧
      (range (RecordedNeckSphere.map g eps (NeckFrontierState.sphere S i)) ∩
        ⋃ a ∈ {a | metricScalarAt g a ≤ A}, connectedComponentIn (NeckFrontierState.region S) a).Nonempty := by
  classical
  simp only [NeckFrontierState.anchoredLabels, Finset.mem_filter]
  constructor
  · rintro ⟨hi, a, ha, x, hxF, hxC⟩
    rw [NeckFrontierState.closure_component_interior g eps ι S (hlow ha)] at hxC
    exact ⟨hi, x, hxF, mem_iUnion₂.mpr ⟨a, ha, hxC⟩⟩
  · rintro ⟨hi, x, hxF, hxR⟩
    obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.mp hxR
    refine ⟨hi, a, ha, x, hxF, ?_⟩
    rw [NeckFrontierState.closure_component_interior g eps ι S (hlow ha)]
    exact hxa

private theorem NeckFrontierState.anchored_sphere_subset
    (S : NeckFrontierState g eps ι) (A : ℝ) {i : ι}
    (hi : i ∈ NeckFrontierState.anchoredLabels g eps ι S A) :
    range (RecordedNeckSphere.map g eps (NeckFrontierState.sphere S i)) ⊆
      ⋃ a ∈ {a | metricScalarAt g a ≤ A}, connectedComponentIn (NeckFrontierState.region S) a := by
  classical
  obtain ⟨hi, a, ha, x, hxF, hxC⟩ := Finset.mem_filter.mp hi
  have hxCa : x ∈ connectedComponentIn (NeckFrontierState.region S) a :=
    closure_connectedComponentIn_subset (NeckFrontierState.compact S).isClosed
      interior_subset a hxC
  have hFW : range (RecordedNeckSphere.map g eps (NeckFrontierState.sphere S i)) ⊆ (NeckFrontierState.region S) := by
    intro y hy
    exact (NeckFrontierState.compact S).isClosed.frontier_subset
      ((NeckFrontierState.frontier S).symm ▸ mem_iUnion₂.mpr ⟨i, hi, hy⟩)
  have hFC : range (RecordedNeckSphere.map g eps (NeckFrontierState.sphere S i)) ⊆ connectedComponentIn (NeckFrontierState.region S) a := by
    rw [connectedComponentIn_eq hxCa]
    exact (RecordedNeckSphere.isPreconnected_range g eps (NeckFrontierState.sphere S i)).subset_connectedComponentIn hxF hFW
  exact hFC.trans (subset_iUnion₂_of_subset a ha subset_rfl)

private theorem NeckFrontierState.component_union_inter_interior_subset
    (S : NeckFrontierState g eps ι) (L : Set M) :
    (⋃ a ∈ L, connectedComponentIn (NeckFrontierState.region S) a) ∩ interior (NeckFrontierState.region S) ⊆
      interior (⋃ a ∈ L, connectedComponentIn (NeckFrontierState.region S) a) := by
  let _ := NeckFrontierState.discrete_connectedComponents g eps ι S
  rintro x ⟨hxR, hxint⟩
  obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.mp hxR
  have hx : x ∈ interior (connectedComponentIn (NeckFrontierState.region S) a) := by
    rw [DifferentialGeometry.Topology.interior_connectedComponentIn_eq_inter]
    exact ⟨hxint, hxa⟩
  exact interior_mono (subset_iUnion₂_of_subset a ha subset_rfl) hx


private theorem NeckFrontierState.exists_proper_attachment_ends
    (seq : ℕ → NeckFrontierState g eps ι) (label : ℕ → ι)
    (heps : eps ≤ 1 / 156000)
    (hcompact : ∀ B : ℝ, IsCompact {x : M | metricScalarAt g x ≤ B})
    (hmove : ∀ n, OrdinaryNeckMoveAt g eps ι (seq n) (seq (n + 1)) (label n))
    (J : Finset ι) (hfair : ∀ i ∈ J, {n | label n = i}.Infinite) :
    ∃ B : ℕ → Set M,
      (∀ n, IsClosed (B n)) ∧ (∀ n, IsPreconnected (B n)) ∧
      (∀ n, NeckFrontierState.region (seq (n + 1)) = NeckFrontierState.region (seq n) ∪ B n) ∧
      (∀ n, B n ∩ NeckFrontierState.region (seq n) =
        range (RecordedNeckSphere.map g eps (NeckFrontierState.sphere (seq n) (label n)))) ∧
      (∀ n, range (RecordedNeckSphere.map g eps (NeckFrontierState.sphere (seq n) (label n))) ⊆
        interior (NeckFrontierState.region (seq (n + 1)))) ∧
      ∃ ends : {i // i ∈ J} → Sphere 2 × ℝ≥0 → M,
        (∀ i, IsProperMap (ends i)) ∧
        ∀ i, range (ends i) = ⋃ n, ⋃ (_ : label n = i.val), B n := by
  classical
  have hchoice (n) := (hmove n).2.2
  choose point neck P hsource hregion hlower hupper hother hinter hfilled hcontrolled
    hband hpoint using hchoice
  let B (n) := P n '' (univ ×ˢ Icc (0 : ℝ) 1)
  let sphere (n i) := RecordedNeckSphere.map g eps (NeckFrontierState.sphere (seq n) i)
  have hmono : Monotone (fun n => NeckFrontierState.region (seq n)) := by
    apply monotone_nat_of_le_succ
    intro n
    rw [hregion n]
    exact subset_union_left
  have hcontained (n) : B n ⊆ NeckFrontierState.region (seq (n + 1)) := by
    rw [hregion n]
    exact subset_union_right
  have hsphere (n) : range (sphere n (label n)) ⊆ frontier (NeckFrontierState.region (seq n)) := by
    intro x hx
    rw [NeckFrontierState.frontier (seq n)]
    exact mem_iUnion₂.mpr ⟨label n, (hmove n).2.1, hx⟩
  have hend (i : {i // i ∈ J}) := exists_proper_neck_end_of_infinite_updates
    g heps hcompact label i.val (hfair i.val i.property) sphere
    (fun n hn => congrArg (RecordedNeckSphere.map g eps) (hother n i.val (Ne.symm hn)))
    P hsource (fun _ => Diffeomorph.refl I2 (Sphere 2) ∞) hlower hupper
    (fun n => NeckFrontierState.region (seq n)) hmono hcontained hinter hsphere hfilled
    point neck hcontrolled hband
  choose select hselect hlabel hcover Θ hsm hinj hproper hembed hwhole hinitial hfirst hbase hscalar
    using hend
  refine ⟨B, ?_, ?_, hregion, hinter, hfilled,
    (fun i z => Θ i (z.1, z.2.val)), hproper, ?_⟩
  · intro n
    exact ((isCompact_univ.prod isCompact_Icc).image_of_continuousOn
      ((P n).contMDiffOn_toFun.continuousOn.mono (hsource n))).isClosed
  · intro n
    let _ : ConnectedSpace (Sphere 2) := isConnected_iff_connectedSpace.mp
      (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp [ThreeSpace]))
        (0 : ThreeSpace) zero_le_one)
    exact (isPreconnected_univ.prod isPreconnected_Icc).image (P n)
      ((P n).contMDiffOn_toFun.continuousOn.mono (hsource n))
  · intro i
    have hrange : range (fun z : Sphere 2 × ℝ≥0 => Θ i (z.1, z.2.val)) =
        Θ i '' (univ ×ˢ Ici (0 : ℝ)) := by
      ext x
      constructor
      · rintro ⟨⟨z, t⟩, hx⟩
        exact ⟨(z, t.val), ⟨mem_univ _, t.property⟩, hx⟩
      · rintro ⟨⟨z, t⟩, ⟨_, ht⟩, hx⟩
        exact ⟨(z, ⟨t, ht⟩), hx⟩
    rw [hrange, hwhole i]
    apply subset_antisymm
    · intro x hx
      obtain ⟨n, hxn⟩ := mem_iUnion.mp hx
      exact mem_iUnion₂.mpr ⟨select i n, hlabel i n, hxn⟩
    · intro x hx
      obtain ⟨n, hn, hxn⟩ := mem_iUnion₂.mp hx
      obtain ⟨k, hk⟩ := (hcover i n).mp hn
      exact mem_iUnion.mpr ⟨k, hk.symm ▸ hxn⟩


private theorem NeckFrontierState.alive_eq_anchored_of_recurrent_ordinary_moves
    [PreconnectedSpace M]
    (seq : ℕ → NeckFrontierState g eps ι) (label : ℕ → ι)
    (heps : eps ≤ 1 / 156000)
    (hcompact : ∀ B : ℝ, IsCompact {x : M | metricScalarAt g x ≤ B})
    (hmove : ∀ n, OrdinaryNeckMoveAt g eps ι (seq n) (seq (n + 1)) (label n))
    (A : ℝ)
    (hlow : ∀ n, {a | metricScalarAt g a ≤ A} ⊆ interior (NeckFrontierState.region (seq n)))
    (hselected : ∀ n, label n ∈ (NeckFrontierState.anchoredLabels g eps ι (seq n) A))
    (hactive : ∀ n, (NeckFrontierState.anchoredLabels g eps ι (seq n) A) = (NeckFrontierState.anchoredLabels g eps ι (seq 0) A))
    (hfair : ∀ i ∈ (NeckFrontierState.anchoredLabels g eps ι (seq 0) A), {n | label n = i}.Infinite) :
    ∀ n, NeckFrontierState.alive (seq n) = (NeckFrontierState.anchoredLabels g eps ι (seq n) A) := by
  classical
  obtain ⟨B, hBclosed, hBconnected, hstep, hinter, hfilled, ends, hproper, hrange⟩ :=
    NeckFrontierState.exists_proper_attachment_ends g eps ι seq label heps hcompact hmove
      ((NeckFrontierState.anchoredLabels g eps ι (seq 0) A)) hfair
  let L := {a | metricScalarAt g a ≤ A}
  let W (n) := NeckFrontierState.region (seq n)
  let R (n) := ⋃ a ∈ L, connectedComponentIn (W n) a
  let Ind := {i // i ∈ (NeckFrontierState.anchoredLabels g eps ι (seq 0) A)}
  let _ : Finite Ind := ((NeckFrontierState.anchoredLabels g eps ι (seq 0) A)).finite_toSet.to_subtype
  let _ (n) : DiscreteTopology (ConnectedComponents (W n)) :=
    NeckFrontierState.discrete_connectedComponents g eps ι (seq n)
  let face (n) (i : Ind) :=
    range (RecordedNeckSphere.map g eps (NeckFrontierState.sphere (seq n) i.val))
  let selected (n) : Ind := ⟨label n, hactive n ▸ hselected n⟩
  have hcontact (n) : B n ∩ W n ⊆ R n := by
    rw [hinter n]
    exact NeckFrontierState.anchored_sphere_subset g eps ι (seq n) A (hselected n)
  have hmeet (n) : (B n ∩ R n).Nonempty := by
    let q := (RecordedNeckSphere.neck (NeckFrontierState.sphere (seq n) (label n))).center
    let x := RecordedNeckSphere.map g eps (NeckFrontierState.sphere (seq n) (label n)) q
    have hx : x ∈ B n ∩ W n := (hinter n).symm ▸ mem_range_self q
    exact ⟨x, hx.1, hcontact n hx⟩
  have hfrontier (n) : frontier (R n) ⊆ ⋃ i, face n i := by
    let J := {i // i ∈ NeckFrontierState.alive (seq n)}
    let F (i : J) := range (RecordedNeckSphere.map g eps
      (NeckFrontierState.sphere (seq n) i.val))
    have hF (i : J) : IsPreconnected (F i) :=
      RecordedNeckSphere.isPreconnected_range g eps (NeckFrontierState.sphere (seq n) i.val)
    have hFW : frontier (W n) = ⋃ i : J, F i := by
      rw [NeckFrontierState.frontier (seq n)]
      ext x
      exact ⟨fun hx => by
        obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
        exact mem_iUnion.mpr ⟨⟨i, hi⟩, hxi⟩,
        fun hx => by
          obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
          exact mem_iUnion₂.mpr ⟨i.val, i.property, hxi⟩⟩
    have hRF := DifferentialGeometry.Topology.frontier_component_union_meeting_eq_iUnion
      (L := L) (NeckFrontierState.compact (seq n)).isClosed F hF hFW
    intro x hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hRF ▸ hx)
    have hiA : i.val ∈ (NeckFrontierState.anchoredLabels g eps ι (seq n) A) :=
      (NeckFrontierState.mem_anchoredLabels_iff g eps ι (seq n) A (hlow n) i.val).mpr
        ⟨i.property, hi⟩
    exact mem_iUnion.mpr ⟨⟨i.val, hactive n ▸ hiA⟩, hxi⟩
  have hunchanged (n) (i : Ind) (hne : selected n ≠ i) : face (n + 1) i = face n i := by
    rcases hmove n with ⟨_, _, p, nk, P, _, _, _, _, hother, _⟩
    exact congrArg (fun s => range (RecordedNeckSphere.map g eps s))
      (hother i.val (fun h => hne (Subtype.ext h.symm)))
  have hfillR (n) : face n (selected n) ⊆ interior (R (n + 1)) := by
    intro x hx
    apply NeckFrontierState.component_union_inter_interior_subset g eps ι (seq (n + 1)) L
    refine ⟨?_, hfilled n hx⟩
    have hxR := NeckFrontierState.anchored_sphere_subset g eps ι (seq n) A (hselected n) hx
    obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.mp hxR
    exact mem_iUnion₂.mpr ⟨a, ha, connectedComponentIn_mono a
      (by rw [hstep n]; exact subset_union_left) hxa⟩
  have hrecurrent (i : Ind) (k : ℕ) : ∃ n, k ≤ n ∧ selected n = i := by
    obtain ⟨n, hn, hkn⟩ := (hfair i.val i.property).exists_gt k
    exact ⟨n, hkn.le, Subtype.ext hn⟩
  have hranges (i : Ind) : range (ends i) = ⋃ n, ⋃ (_ : selected n = i), B n := by
    rw [hrange i]
    ext x
    simp only [mem_iUnion]
    exact ⟨fun ⟨n, hn, hx⟩ => ⟨n, Subtype.ext hn, hx⟩,
      fun ⟨n, hn, hx⟩ => ⟨n, congrArg Subtype.val hn, hx⟩⟩
  obtain ⟨_, _, hWR⟩ := DifferentialGeometry.Topology.component_union_exhaustion_of_recurrent_attachments
    W B L (fun n => (NeckFrontierState.compact (seq n)).isClosed) hBclosed hBconnected
    hstep hcontact hmeet face selected hfrontier hunchanged hfillR hrecurrent ends hproper hranges
  intro n
  apply Finset.Subset.antisymm
  · intro i hi
    apply (NeckFrontierState.mem_anchoredLabels_iff g eps ι (seq n) A (hlow n) i).mpr
    refine ⟨hi, ?_⟩
    let q := (RecordedNeckSphere.neck (NeckFrontierState.sphere (seq n) i)).center
    refine ⟨RecordedNeckSphere.map g eps (NeckFrontierState.sphere (seq n) i) q, mem_range_self q, ?_⟩
    change RecordedNeckSphere.map g eps (NeckFrontierState.sphere (seq n) i) q ∈ R n
    change ∀ n, W n = R n at hWR
    rw [← hWR n]
    apply (NeckFrontierState.compact (seq n)).isClosed.frontier_subset
    rw [NeckFrontierState.frontier (seq n)]
    exact mem_iUnion₂.mpr ⟨i, hi, mem_range_self q⟩
  · exact Finset.filter_subset _ _


private theorem NeckFrontierState.fair_of_eventually_constant_anchored_process
    [PreconnectedSpace M]
    (process : ℕ → NeckFrontierState g eps ι) (selected : ℕ → ι)
    (heps : eps ≤ 1 / 156000)
    (hcompact : ∀ B : ℝ, IsCompact {x : M | metricScalarAt g x ≤ B})
    (hmono : Monotone (fun n => NeckFrontierState.region (process n)))
    (A : ℝ)
    (hlow : {a | metricScalarAt g a ≤ A} ⊆ interior (NeckFrontierState.region (process 0)))
    (hselected : ∀ n, selected n ∈ (NeckFrontierState.anchoredLabels g eps ι (process n) A))
    (N : ℕ)
    (hactive : ∀ n, N ≤ n →
      (NeckFrontierState.anchoredLabels g eps ι (process n) A) = (NeckFrontierState.anchoredLabels g eps ι (process N) A))
    (hmove : ∀ n, N ≤ n →
      OrdinaryNeckMoveAt g eps ι (process n) (process (n + 1)) (selected n))
    (hfair : ∀ i ∈ (NeckFrontierState.anchoredLabels g eps ι (process N) A), {n | selected n = i}.Infinite) :
    (∀ n, N ≤ n → NeckFrontierState.alive (process n) = (NeckFrontierState.anchoredLabels g eps ι (process n) A)) ∧
      ∀ i ∈ NeckFrontierState.alive (process N), {n | selected n = i}.Infinite := by
  have htailfair (i : ι) (hi : i ∈ (NeckFrontierState.anchoredLabels g eps ι (process (N + 0)) A)) :
      {n | selected (N + n) = i}.Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro k
    obtain ⟨n, hn, hkn⟩ := (hfair i hi).exists_gt (N + k)
    refine ⟨n - N, ?_, by omega⟩
    change selected (N + (n - N)) = i
    rwa [Nat.add_sub_of_le (by omega)]
  have hall := NeckFrontierState.alive_eq_anchored_of_recurrent_ordinary_moves g eps ι
    (fun n => process (N + n)) (fun n => selected (N + n)) heps hcompact
    (fun n => by simpa only [Nat.add_assoc] using hmove (N + n) (Nat.le_add_right N n))
    A (fun n => hlow.trans (interior_mono (hmono (Nat.zero_le _))))
    (fun n => hselected (N + n)) (fun n => hactive (N + n) (Nat.le_add_right N n)) htailfair
  have hall' (n : ℕ) (hn : N ≤ n) :
      NeckFrontierState.alive (process n) = (NeckFrontierState.anchoredLabels g eps ι (process n) A) := by
    simpa only [Nat.add_sub_of_le hn] using hall (n - N)
  exact ⟨hall', fun i hi => hfair i (hall' N le_rfl ▸ hi)⟩


private theorem spatial_cap_fair_frontier_process_of_low_sublevel
    [PreconnectedSpace M] [NoncompactSpace M]
    (W₀ : NeckFrontierState g eps ι)
    (heps : eps ≤ Classical.choose (exists_spatial_neck_level_graph_tolerance.{u}))
    (hepsstep : eps ≤ Classical.choose (exists_spatial_neck_finite_frontier_step_tolerance.{u, v}))
    (hepsrec : eps ≤ 1 / 156000)
    (hcompact : ∀ B : ℝ, IsCompact {x : M | metricScalarAt g x ≤ B})
    (A : ℝ)
    (hlow : {a | metricScalarAt g a ≤ A} ⊆ interior (NeckFrontierState.region W₀))
    (hne : {a | metricScalarAt g a ≤ A}.Nonempty)
    (hmodels : ∀ (p : M) (nk : SpatialNeck g eps p) (level : ℝ), |level| ≤ 4 →
      nk.map (nk.center, level) ∉ interior (NeckFrontierState.region W₀) →
      Nonempty (SpatialNeck g eps (nk.map (nk.center, level))) ∨
      ∃ U : CompactDomain M, Nonempty (CapCore U.carrier) ∧
        range (fun z : Sphere 2 => nk.map (z, level)) ⊆ interior U.carrier ∧
        ∀ a : M, metricScalarAt g a ≤ A → a ∉ interior U.carrier) :
    ∃ (seq : ℕ → NeckFrontierState g eps ι) (selected : ℕ → ι),
      seq 0 = W₀ ∧ Monotone (fun n => NeckFrontierState.region (seq n)) ∧
      Antitone (fun n => NeckFrontierState.alive (seq n)) ∧
      (∀ n, selected n ∈ NeckFrontierState.alive (seq n)) ∧
      (∀ n, OrdinaryNeckMoveAt g eps ι (seq n) (seq (n + 1)) (selected n) ∨
        (NeckFrontierState.alive (seq (n + 1)) ⊂ NeckFrontierState.alive (seq n) ∧
          NeckFrontierState.sphere (seq (n + 1)) = NeckFrontierState.sphere (seq n))) ∧
      ∃ N : ℕ, (NeckFrontierState.alive (seq N)).Nonempty ∧
        (∀ n, N ≤ n → NeckFrontierState.alive (seq n) = NeckFrontierState.alive (seq N)) ∧
        (∀ n, N ≤ n → OrdinaryNeckMoveAt g eps ι (seq n) (seq (n + 1)) (selected n)) ∧
        ∀ i ∈ NeckFrontierState.alive (seq N), {n | selected n = i}.Infinite := by
  classical
  have hanchor : ∃ a ∈ interior (NeckFrontierState.region W₀), metricScalarAt g a ≤ A :=
    ⟨hne.choose, hlow hne.choose_spec, hne.choose_spec⟩
  obtain ⟨seq, selected, hzero, hmono, hanti, hselected, hsteps, _, _, _, _, N, hactiveNe,
    hstable, hactive, hmove, hfair⟩ :=
    spatial_cap_fair_anchored_frontier_process g eps ι W₀ heps hepsstep A hanchor hmodels
  have hlow0 : {a | metricScalarAt g a ≤ A} ⊆ interior (NeckFrontierState.region (seq 0)) :=
    hzero.symm ▸ hlow
  have hfairall := (NeckFrontierState.fair_of_eventually_constant_anchored_process
    g eps ι seq selected hepsrec hcompact hmono A hlow0 hselected N hactive hmove hfair).2
  exact ⟨seq, selected, hzero, hmono, hanti,
    (fun n => (Finset.mem_filter.mp (hselected n)).1), hsteps,
    N, hactiveNe.mono (Finset.filter_subset _ _), hstable, hmove, hfairall⟩

end

private theorem exists_saved_end_decomposition_of_anchors :
    ∃ eta : ℝ, 0 < eta ∧
      ∀ eps : ℝ, eps ≤ eta →
        ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
          [IsManifold I3 ∞ M] [T2Space M] [PreconnectedSpace M] [NoncompactSpace M]
          (g : SmoothRiemannianMetric I3 M) (W : Set M),
          IsCompact W → W.Nonempty → closure (interior W) = W →
          ∀ (ι : Type v) [Finite ι] (point : ι → M) (neck : ∀ i, SpatialNeck g eps (point i))
          (level : ι → ℝ), (∀ i, |level i| ≤ 4) →
          Pairwise (fun i j => Disjoint (range (fun q => (neck i).map (q, level i)))
            (range (fun q => (neck j).map (q, level j)))) →
          frontier W = ⋃ i, range (fun q => (neck i).map (q, level i)) →
          ∀ A : ℝ,
          ((∀ x ∈ interior W, ∃ a ∈ connectedComponentIn (interior W) x,
            metricScalarAt g a ≤ A) ∨
            ({a : M | metricScalarAt g a ≤ A} ⊆ interior W ∧
              {a : M | metricScalarAt g a ≤ A}.Nonempty)) →
          (∀ (p : M) (nk : SpatialNeck g eps p) (level : ℝ), |level| ≤ 4 →
            nk.map (nk.center, level) ∉ interior W →
            Nonempty (SpatialNeck g eps (nk.map (nk.center, level))) ∨
            ∃ U : CompactDomain M, Nonempty (CapCore U.carrier) ∧
              range (fun z : Sphere 2 => nk.map (z, level)) ⊆ interior U.carrier ∧
              ∀ a ∈ U.carrier, A < metricScalarAt g a) →
          (∀ B : ℝ, IsCompact {x : M | metricScalarAt g x ≤ B}) →
          ∃ (K : Set M) (m : ℕ) (origin : Fin m → ι) (Θ : Fin m → Cylinder → M),
            W ⊆ K ∧ IsCompact K ∧ IsConnected K ∧ closure (interior K) = K ∧ 0 < m ∧
            Function.Injective origin ∧ frontier K ⊆ frontier W ∧
            (∀ i z, Θ i (z, 0) = (neck (origin i)).map (z, level (origin i))) ∧
            (∀ i, ContMDiffOn IC I3 ∞ (Θ i) (univ ×ˢ Ici (0 : ℝ)) ∧
              InjOn (Θ i) (univ ×ˢ Ici (0 : ℝ)) ∧
              IsProperMap (fun z : Sphere 2 × ℝ≥0 => Θ i (z.1, z.2.val)) ∧
              (let U : TopologicalSpace.Opens Cylinder :=
                ⟨univ ×ˢ Ioi (0 : ℝ), isOpen_univ.prod isOpen_Ioi⟩
               IsSmoothEmbedding IC I3 ∞ (fun z : U => Θ i z)) ∧
              Θ i '' (univ ×ˢ Ici (0 : ℝ)) ∩ K = range (fun z => Θ i (z, 0)) ∧
              (∀ B : ℝ, ∃ T : ℝ≥0, ∀ (z : Sphere 2) (s : ℝ≥0),
                T ≤ s → B < metricScalarAt g (Θ i (z, s.val))) ∧
              ∃ (p : M) (nk : SpatialNeck g eps p)
                (P : PartialDiffeomorph IC I3 Cylinder M ∞),
                p ∈ range (fun z => Θ i (z, 0)) ∧
                univ ×ˢ Icc (0 : ℝ) 1 ⊆ P.source ∧
                (∀ z t, t ∈ Icc (0 : ℝ) 1 → Θ i (z, t) = P (z, t)) ∧
                P '' (univ ×ˢ Icc (0 : ℝ) 1) ⊆ nk.map '' (univ ×ˢ Ioo (-eps⁻¹) eps⁻¹)) ∧
            Pairwise (fun i j => Disjoint (Θ i '' (univ ×ˢ Ici (0 : ℝ)))
              (Θ j '' (univ ×ˢ Ici (0 : ℝ)))) ∧
            frontier K = ⋃ i, range (fun z => Θ i (z, 0)) ∧
            K ∪ (⋃ i, Θ i '' (univ ×ˢ Ici (0 : ℝ))) = univ ∧
            ∀ alpha : ℝ, alpha < 1 / 11 → 13000 * eps ≤ alpha →
              ∀ i x, x ∈ Θ i '' (univ ×ˢ Ici (0 : ℝ)) →
                Nonempty (SpatialNeck g alpha x) := by
  classical
  let eta₁ := Classical.choose (exists_spatial_neck_level_graph_tolerance.{u})
  let eta₂ := Classical.choose (exists_spatial_neck_finite_frontier_step_tolerance.{u, v})
  have heta₁ : 0 < eta₁ :=
    (Classical.choose_spec (exists_spatial_neck_level_graph_tolerance.{u})).1
  have heta₂ : 0 < eta₂ :=
    (Classical.choose_spec (exists_spatial_neck_finite_frontier_step_tolerance.{u, v})).1
  refine ⟨min eta₁ (min eta₂ (1 / 156000)),
    lt_min heta₁ (lt_min heta₂ (by norm_num)), ?_⟩
  intro eps heps M _ _ _ _ _ _ g W hW hne hreg ι _ point neck level
    hlevel hpair hfront A hanchor hmodels hcompact
  let _ : Fintype ι := Fintype.ofFinite ι
  let sphere : ι → RecordedNeckSphere g eps := fun i =>
    RecordedNeckSphere.mk (point i) (neck i) (level i) (hlevel i)
      (Diffeomorph.refl I2 (Sphere 2) ∞)
  let W₀ : NeckFrontierState g eps ι :=
    NeckFrontierState.mk W hW hne hreg Finset.univ sphere
      (by
        change frontier W = ⋃ i ∈ Finset.univ, range (fun q => (neck i).map (q, level i))
        simpa only [Finset.mem_univ, iUnion_true] using hfront)
      (fun i _ j _ hij => hpair hij)
  have hrec : eps ≤ 1 / 156000 :=
    heps.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hmodels' (p : M) (nk : SpatialNeck g eps p) (level : ℝ)
      (hlevel : |level| ≤ 4) (hout : nk.map (nk.center, level) ∉ interior W) :
      Nonempty (SpatialNeck g eps (nk.map (nk.center, level))) ∨
      ∃ U : CompactDomain M, Nonempty (CapCore U.carrier) ∧
        range (fun z : Sphere 2 => nk.map (z, level)) ⊆ interior U.carrier ∧
        ∀ a : M, metricScalarAt g a ≤ A → a ∉ interior U.carrier := by
    rcases hmodels p nk level hlevel hout with hn | ⟨U, hU, hinside, hscalar⟩
    · exact Or.inl hn
    · exact Or.inr ⟨U, hU, hinside,
        fun a ha hint => (hscalar a (interior_subset hint)).not_ge ha⟩
  have hprocess :
    ∃ (seq : ℕ → NeckFrontierState g eps ι) (selected : ℕ → ι),
      seq 0 = W₀ ∧ Monotone (fun n => NeckFrontierState.region (seq n)) ∧
      Antitone (fun n => NeckFrontierState.alive (seq n)) ∧
      (∀ n, selected n ∈ NeckFrontierState.alive (seq n)) ∧
      (∀ n, OrdinaryNeckMoveAt g eps ι (seq n) (seq (n + 1)) (selected n) ∨
        (NeckFrontierState.alive (seq (n + 1)) ⊂ NeckFrontierState.alive (seq n) ∧
          NeckFrontierState.sphere (seq (n + 1)) = NeckFrontierState.sphere (seq n))) ∧
      ∃ N : ℕ, (NeckFrontierState.alive (seq N)).Nonempty ∧
        (∀ n, N ≤ n → NeckFrontierState.alive (seq n) = NeckFrontierState.alive (seq N)) ∧
        (∀ n, N ≤ n → OrdinaryNeckMoveAt g eps ι (seq n) (seq (n + 1)) (selected n)) ∧
        ∀ i ∈ NeckFrontierState.alive (seq N), {n | selected n = i}.Infinite := by
    rcases hanchor with hanchor | ⟨hlow, hlowne⟩
    · exact spatial_cap_fair_frontier_process g eps ι W₀
        (heps.trans (min_le_left _ _))
        (heps.trans ((min_le_right _ _).trans (min_le_left _ _))) A hanchor hmodels'
    · exact spatial_cap_fair_frontier_process_of_low_sublevel g eps ι W₀
        (heps.trans (min_le_left _ _))
        (heps.trans ((min_le_right _ _).trans (min_le_left _ _)))
        hrec hcompact A hlow hlowne hmodels'
  obtain ⟨seq, selected, hzero, hmono, hanti, hselected, hsteps, N, hne, hstable, hN, hfair⟩ :=
    hprocess
  obtain ⟨T, hsub, halive, hspheres, hconnect, Θ, hends, hdisjoint, hfull, hpointwise⟩ :=
    NeckFrontierState.exists_saved_end_family_of_fair_process g eps ι W₀
      hrec hcompact seq selected hzero hmono hanti hselected hsteps N hne hstable hN hfair
  let Ind := {i // i ∈ (NeckFrontierState.alive T)}
  let _ : Fintype Ind := (NeckFrontierState.alive T).fintypeCoeSort
  let e : Ind ≃ Fin (Fintype.card Ind) := Fintype.equivFin Ind
  let ends (i : Fin (Fintype.card Ind)) := Θ (e.symm i)
  have hneI : Nonempty Ind := (NeckFrontierState.alive_nonempty g eps ι T).to_subtype
  let _ : Nonempty Ind := hneI
  have hbase (i : Ind) : range (fun z => Θ i (z, 0)) = range (RecordedNeckSphere.map g eps (NeckFrontierState.sphere T i.val)) := by
    rw [hspheres]
    exact congrArg range (funext (hends i).2.2.2.2.2.1)
  have hindices : (⋃ i : Fin (Fintype.card Ind), ends i '' (univ ×ˢ Ici (0 : ℝ))) =
      ⋃ i : Ind, Θ i '' (univ ×ˢ Ici (0 : ℝ)) := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨e.symm i, hxi⟩
    · intro hx
      obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
      refine mem_iUnion.mpr ⟨e i, ?_⟩
      simpa only [ends, Equiv.symm_apply_apply] using hxi
  let origin (i : Fin (Fintype.card Ind)) := (e.symm i).val
  have horigin : Function.Injective origin := fun i j h => e.symm.injective (Subtype.ext h)
  have hfrontsub : frontier (NeckFrontierState.region T) ⊆ frontier W := by
    rw [(NeckFrontierState.frontier T)]
    intro x hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
    rw [hspheres] at hxi
    exact (NeckFrontierState.frontier W₀).symm ▸ mem_iUnion₂.mpr ⟨i, halive hi, hxi⟩
  have hbaseorigin (i z) : ends i (z, 0) = (neck (origin i)).map (z, level (origin i)) :=
    (hends (e.symm i)).2.2.2.2.2.1 z
  refine ⟨(NeckFrontierState.region T), Fintype.card Ind, origin, ends, hsub, (NeckFrontierState.compact T), hconnect, (NeckFrontierState.regular T),
    Fintype.card_pos, horigin, hfrontsub, hbaseorigin, ?_, ?_, ?_, ?_,
      fun alpha hsmall hreserve i x hx => hpointwise alpha hsmall hreserve (e.symm i) x hx⟩
  · intro i
    obtain ⟨hsm, hinj, hp, he, hi, hb, hd, p, nk, P, hpoint, hsource, hfirst, hcontrolled⟩ :=
      hends (e.symm i)
    refine ⟨hsm, hinj, hp, he, hi.trans (by rw [hspheres] at hbase; exact (hbase _).symm),
      hd, p, nk, P, ?_,
      hsource, hfirst, hcontrolled⟩
    have hbaseS : range (fun z => Θ (e.symm i) (z, 0)) = range (RecordedNeckSphere.map g eps (NeckFrontierState.sphere W₀ (e.symm i).val)) := by
      simpa only [hspheres] using hbase (e.symm i)
    exact hbaseS.symm ▸ hpoint
  · intro i j hij
    exact hdisjoint (fun h => hij (e.symm.injective h))
  · rw [(NeckFrontierState.frontier T)]
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
      let j : Ind := ⟨i, hi⟩
      refine mem_iUnion.mpr ⟨e j, ?_⟩
      change x ∈ range (fun z => Θ (e.symm (e j)) (z, 0))
      rw [e.symm_apply_apply, hbase j]
      exact hxi
    · intro hx
      obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
      rw [show range (fun z => ends i (z, 0)) = range (RecordedNeckSphere.map g eps (NeckFrontierState.sphere T (e.symm i).val)) from
        hbase (e.symm i)] at hxi
      exact mem_iUnion₂.mpr ⟨(e.symm i).val, (e.symm i).property, hxi⟩
  · rw [hindices]
    exact hfull

theorem exists_spatial_neck_saved_end_decomposition_with_pointwise_necks_of_neck_or_cap_core_tolerance :
    ∃ eta : ℝ, 0 < eta ∧
      ∀ eps : ℝ, eps ≤ eta →
        ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
          [IsManifold I3 ∞ M] [T2Space M] [PreconnectedSpace M] [NoncompactSpace M]
          (g : SmoothRiemannianMetric I3 M) (W : Set M),
          IsCompact W → W.Nonempty → closure (interior W) = W →
          ∀ (ι : Type v) [Finite ι] (point : ι → M) (neck : ∀ i, SpatialNeck g eps (point i))
          (level : ι → ℝ), (∀ i, |level i| ≤ 4) →
          Pairwise (fun i j => Disjoint (range (fun q => (neck i).map (q, level i)))
            (range (fun q => (neck j).map (q, level j)))) →
          frontier W = ⋃ i, range (fun q => (neck i).map (q, level i)) →
          ∀ A : ℝ,
          (∀ x ∈ interior W, ∃ a ∈ connectedComponentIn (interior W) x,
            metricScalarAt g a ≤ A) →
          (∀ (p : M) (nk : SpatialNeck g eps p) (level : ℝ), |level| ≤ 4 →
            nk.map (nk.center, level) ∉ interior W →
            Nonempty (SpatialNeck g eps (nk.map (nk.center, level))) ∨
            ∃ U : CompactDomain M, Nonempty (CapCore U.carrier) ∧
              range (fun z : Sphere 2 => nk.map (z, level)) ⊆ interior U.carrier ∧
              ∀ a ∈ U.carrier, A < metricScalarAt g a) →
          (∀ B : ℝ, IsCompact {x : M | metricScalarAt g x ≤ B}) →
          ∃ (K : Set M) (m : ℕ) (origin : Fin m → ι) (Θ : Fin m → Cylinder → M),
            W ⊆ K ∧ IsCompact K ∧ IsConnected K ∧ closure (interior K) = K ∧ 0 < m ∧
            Function.Injective origin ∧ frontier K ⊆ frontier W ∧
            (∀ i z, Θ i (z, 0) = (neck (origin i)).map (z, level (origin i))) ∧
            (∀ i, ContMDiffOn IC I3 ∞ (Θ i) (univ ×ˢ Ici (0 : ℝ)) ∧
              InjOn (Θ i) (univ ×ˢ Ici (0 : ℝ)) ∧
              IsProperMap (fun z : Sphere 2 × ℝ≥0 => Θ i (z.1, z.2.val)) ∧
              (let U : TopologicalSpace.Opens Cylinder :=
                ⟨univ ×ˢ Ioi (0 : ℝ), isOpen_univ.prod isOpen_Ioi⟩
               IsSmoothEmbedding IC I3 ∞ (fun z : U => Θ i z)) ∧
              Θ i '' (univ ×ˢ Ici (0 : ℝ)) ∩ K = range (fun z => Θ i (z, 0)) ∧
              (∀ B : ℝ, ∃ T : ℝ≥0, ∀ (z : Sphere 2) (s : ℝ≥0),
                T ≤ s → B < metricScalarAt g (Θ i (z, s.val))) ∧
              ∃ (p : M) (nk : SpatialNeck g eps p)
                (P : PartialDiffeomorph IC I3 Cylinder M ∞),
                p ∈ range (fun z => Θ i (z, 0)) ∧
                univ ×ˢ Icc (0 : ℝ) 1 ⊆ P.source ∧
                (∀ z t, t ∈ Icc (0 : ℝ) 1 → Θ i (z, t) = P (z, t)) ∧
                P '' (univ ×ˢ Icc (0 : ℝ) 1) ⊆ nk.map '' (univ ×ˢ Ioo (-eps⁻¹) eps⁻¹)) ∧
            Pairwise (fun i j => Disjoint (Θ i '' (univ ×ˢ Ici (0 : ℝ)))
              (Θ j '' (univ ×ˢ Ici (0 : ℝ)))) ∧
            frontier K = ⋃ i, range (fun z => Θ i (z, 0)) ∧
            K ∪ (⋃ i, Θ i '' (univ ×ˢ Ici (0 : ℝ))) = univ ∧
            ∀ alpha : ℝ, alpha < 1 / 11 → 13000 * eps ≤ alpha →
              ∀ i x, x ∈ Θ i '' (univ ×ˢ Ici (0 : ℝ)) →
                Nonempty (SpatialNeck g alpha x) := by
  obtain ⟨eta, heta, hproduce⟩ := exists_saved_end_decomposition_of_anchors.{u, v}
  refine ⟨eta, heta, ?_⟩
  intro eps heps M _ _ _ _ _ _ g W hW hne hreg ι _ point neck level
    hlevel hpair hfront A hanchor hmodels hcompact
  exact hproduce eps heps M g W hW hne hreg ι point neck level
    hlevel hpair hfront A (Or.inl hanchor) hmodels hcompact

theorem exists_spatial_neck_saved_end_decomposition_of_neck_or_cap_core_tolerance :
    ∃ eta : ℝ, 0 < eta ∧
      ∀ eps : ℝ, eps ≤ eta →
        ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
          [IsManifold I3 ∞ M] [T2Space M] [PreconnectedSpace M] [NoncompactSpace M]
          (g : SmoothRiemannianMetric I3 M) (W : Set M),
          IsCompact W → W.Nonempty → closure (interior W) = W →
          ∀ (ι : Type v) [Finite ι] (point : ι → M) (neck : ∀ i, SpatialNeck g eps (point i))
          (level : ι → ℝ), (∀ i, |level i| ≤ 4) →
          Pairwise (fun i j => Disjoint (range (fun q => (neck i).map (q, level i)))
            (range (fun q => (neck j).map (q, level j)))) →
          frontier W = ⋃ i, range (fun q => (neck i).map (q, level i)) →
          ∀ A : ℝ,
          (∀ x ∈ interior W, ∃ a ∈ connectedComponentIn (interior W) x,
            metricScalarAt g a ≤ A) →
          (∀ (p : M) (nk : SpatialNeck g eps p) (level : ℝ), |level| ≤ 4 →
            nk.map (nk.center, level) ∉ interior W →
            Nonempty (SpatialNeck g eps (nk.map (nk.center, level))) ∨
            ∃ U : CompactDomain M, Nonempty (CapCore U.carrier) ∧
              range (fun z : Sphere 2 => nk.map (z, level)) ⊆ interior U.carrier ∧
              ∀ a ∈ U.carrier, A < metricScalarAt g a) →
          (∀ B : ℝ, IsCompact {x : M | metricScalarAt g x ≤ B}) →
          ∃ (K : Set M) (m : ℕ) (origin : Fin m → ι) (Θ : Fin m → Cylinder → M),
            W ⊆ K ∧ IsCompact K ∧ IsConnected K ∧ closure (interior K) = K ∧ 0 < m ∧
            Function.Injective origin ∧ frontier K ⊆ frontier W ∧
            (∀ i z, Θ i (z, 0) = (neck (origin i)).map (z, level (origin i))) ∧
            (∀ i, ContMDiffOn IC I3 ∞ (Θ i) (univ ×ˢ Ici (0 : ℝ)) ∧
              InjOn (Θ i) (univ ×ˢ Ici (0 : ℝ)) ∧
              IsProperMap (fun z : Sphere 2 × ℝ≥0 => Θ i (z.1, z.2.val)) ∧
              (let U : TopologicalSpace.Opens Cylinder :=
                ⟨univ ×ˢ Ioi (0 : ℝ), isOpen_univ.prod isOpen_Ioi⟩
               IsSmoothEmbedding IC I3 ∞ (fun z : U => Θ i z)) ∧
              Θ i '' (univ ×ˢ Ici (0 : ℝ)) ∩ K = range (fun z => Θ i (z, 0)) ∧
              (∀ B : ℝ, ∃ T : ℝ≥0, ∀ (z : Sphere 2) (s : ℝ≥0),
                T ≤ s → B < metricScalarAt g (Θ i (z, s.val))) ∧
              ∃ (p : M) (nk : SpatialNeck g eps p)
                (P : PartialDiffeomorph IC I3 Cylinder M ∞),
                p ∈ range (fun z => Θ i (z, 0)) ∧
                univ ×ˢ Icc (0 : ℝ) 1 ⊆ P.source ∧
                (∀ z t, t ∈ Icc (0 : ℝ) 1 → Θ i (z, t) = P (z, t)) ∧
                P '' (univ ×ˢ Icc (0 : ℝ) 1) ⊆ nk.map '' (univ ×ˢ Ioo (-eps⁻¹) eps⁻¹)) ∧
            Pairwise (fun i j => Disjoint (Θ i '' (univ ×ˢ Ici (0 : ℝ)))
              (Θ j '' (univ ×ˢ Ici (0 : ℝ)))) ∧
            frontier K = ⋃ i, range (fun z => Θ i (z, 0)) ∧
            K ∪ (⋃ i, Θ i '' (univ ×ˢ Ici (0 : ℝ))) = univ := by
  obtain ⟨eta, heta, hproduce⟩ :=
    exists_spatial_neck_saved_end_decomposition_with_pointwise_necks_of_neck_or_cap_core_tolerance.{u, v}
  refine ⟨eta, heta, ?_⟩
  intro eps heps M _ _ _ _ _ _ g W hW hne hreg ι _ point neck level
    hlevel hpair hfront A hanchor hmodels hcompact
  obtain ⟨K, m, origin, Θ, hWK, hK, hconn, hregK, hm, horigin, hfrontW, hbase,
    hends, hdisjoint, hfrontK, hcover, _⟩ :=
    hproduce eps heps M g W hW hne hreg ι point neck level hlevel hpair hfront
      A hanchor hmodels hcompact
  exact ⟨K, m, origin, Θ, hWK, hK, hconn, hregK, hm, horigin, hfrontW, hbase,
    hends, hdisjoint, hfrontK, hcover⟩

theorem exists_spatial_neck_saved_end_decomposition_covering_scalar_sublevel_tolerance :
    ∃ eta : ℝ, 0 < eta ∧
      ∀ eps : ℝ, eps ≤ eta →
        ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
          [IsManifold I3 ∞ M] [T2Space M] [PreconnectedSpace M] [NoncompactSpace M]
          (g : SmoothRiemannianMetric I3 M) (W : Set M),
          IsCompact W → closure (interior W) = W →
          ∀ (ι : Type v) [Finite ι] (point : ι → M) (neck : ∀ i, SpatialNeck g eps (point i))
          (level : ι → ℝ), (∀ i, |level i| ≤ 4) →
          Pairwise (fun i j => Disjoint (range (fun q => (neck i).map (q, level i)))
            (range (fun q => (neck j).map (q, level j)))) →
          frontier W = ⋃ i, range (fun q => (neck i).map (q, level i)) →
          ∀ A : ℝ,
          {a : M | metricScalarAt g a ≤ A} ⊆ interior W →
          {a : M | metricScalarAt g a ≤ A}.Nonempty →
          (∀ (p : M) (nk : SpatialNeck g eps p) (level : ℝ), |level| ≤ 4 →
            nk.map (nk.center, level) ∉ interior W →
            Nonempty (SpatialNeck g eps (nk.map (nk.center, level))) ∨
            ∃ U : CompactDomain M, Nonempty (CapCore U.carrier) ∧
              range (fun z : Sphere 2 => nk.map (z, level)) ⊆ interior U.carrier ∧
              ∀ a ∈ U.carrier, A < metricScalarAt g a) →
          (∀ B : ℝ, IsCompact {x : M | metricScalarAt g x ≤ B}) →
          ∃ (K : Set M) (m : ℕ) (origin : Fin m → ι) (Θ : Fin m → Cylinder → M),
            W ⊆ K ∧ IsCompact K ∧ IsConnected K ∧ closure (interior K) = K ∧ 0 < m ∧
            Function.Injective origin ∧ frontier K ⊆ frontier W ∧
            (∀ i z, Θ i (z, 0) = (neck (origin i)).map (z, level (origin i))) ∧
            (∀ i, ContMDiffOn IC I3 ∞ (Θ i) (univ ×ˢ Ici (0 : ℝ)) ∧
              InjOn (Θ i) (univ ×ˢ Ici (0 : ℝ)) ∧
              IsProperMap (fun z : Sphere 2 × ℝ≥0 => Θ i (z.1, z.2.val)) ∧
              (let U : TopologicalSpace.Opens Cylinder :=
                ⟨univ ×ˢ Ioi (0 : ℝ), isOpen_univ.prod isOpen_Ioi⟩
               IsSmoothEmbedding IC I3 ∞ (fun z : U => Θ i z)) ∧
              Θ i '' (univ ×ˢ Ici (0 : ℝ)) ∩ K = range (fun z => Θ i (z, 0)) ∧
              (∀ B : ℝ, ∃ T : ℝ≥0, ∀ (z : Sphere 2) (s : ℝ≥0),
                T ≤ s → B < metricScalarAt g (Θ i (z, s.val))) ∧
              ∃ (p : M) (nk : SpatialNeck g eps p)
                (P : PartialDiffeomorph IC I3 Cylinder M ∞),
                p ∈ range (fun z => Θ i (z, 0)) ∧
                univ ×ˢ Icc (0 : ℝ) 1 ⊆ P.source ∧
                (∀ z t, t ∈ Icc (0 : ℝ) 1 → Θ i (z, t) = P (z, t)) ∧
                P '' (univ ×ˢ Icc (0 : ℝ) 1) ⊆ nk.map '' (univ ×ˢ Ioo (-eps⁻¹) eps⁻¹)) ∧
            Pairwise (fun i j => Disjoint (Θ i '' (univ ×ˢ Ici (0 : ℝ)))
              (Θ j '' (univ ×ˢ Ici (0 : ℝ)))) ∧
            frontier K = ⋃ i, range (fun z => Θ i (z, 0)) ∧
            K ∪ (⋃ i, Θ i '' (univ ×ˢ Ici (0 : ℝ))) = univ ∧
            ∀ alpha : ℝ, alpha < 1 / 11 → 13000 * eps ≤ alpha →
              ∀ i x, x ∈ Θ i '' (univ ×ˢ Ici (0 : ℝ)) →
                Nonempty (SpatialNeck g alpha x) := by
  obtain ⟨eta, heta, hproduce⟩ := exists_saved_end_decomposition_of_anchors.{u, v}
  refine ⟨eta, heta, ?_⟩
  intro eps heps M _ _ _ _ _ _ g W hW hreg ι _ point neck level
    hlevel hpair hfront A hlow hlowne hmodels hcompact
  have hne : W.Nonempty := hlowne.mono (hlow.trans interior_subset)
  exact hproduce eps heps M g W hW hne hreg ι point neck level
    hlevel hpair hfront A (Or.inr ⟨hlow, hlowne⟩) hmodels hcompact

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Neck/SpatialCapEnd.lean ======

-- ====== begin DifferentialGeometry/Geometry/Neck/SmoothSavedEnd.lean ======
section


noncomputable section
open Set Manifold
open scoped Manifold ContDiff NNReal

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u v

private theorem exists_smooth_saved_end_charts
    {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [IsManifold I3 ∞ M] [T2Space M]
    (g : SmoothRiemannianMetric I3 M) (eps : ℝ) (K : Set M) (m : ℕ)
    (Θ : Fin m → Cylinder → M) (hKreg : closure (interior K) = K)
    (hends : (∀ i, ContMDiffOn IC I3 ∞ (Θ i) (univ ×ˢ Ici (0 : ℝ)) ∧
              InjOn (Θ i) (univ ×ˢ Ici (0 : ℝ)) ∧
              IsProperMap (fun z : Sphere 2 × ℝ≥0 => Θ i (z.1, z.2.val)) ∧
              (let U : TopologicalSpace.Opens Cylinder :=
                ⟨univ ×ˢ Ioi (0 : ℝ), isOpen_univ.prod isOpen_Ioi⟩
               IsSmoothEmbedding IC I3 ∞ (fun z : U => Θ i z)) ∧
              Θ i '' (univ ×ˢ Ici (0 : ℝ)) ∩ K = range (fun z => Θ i (z, 0)) ∧
              (∀ B : ℝ, ∃ T : ℝ≥0, ∀ (z : Sphere 2) (t : ℝ≥0),
                T ≤ t → B < Geometry.Curvature.metricScalarAt g (Θ i (z, t.val))) ∧
              ∃ (p : M) (nk : SpatialNeck g eps p)
                (P : PartialDiffeomorph IC I3 Cylinder M ∞),
                p ∈ range (fun z => Θ i (z, 0)) ∧
                univ ×ˢ Icc (0 : ℝ) 1 ⊆ P.source ∧
                (∀ z t, t ∈ Icc (0 : ℝ) 1 → Θ i (z, t) = P (z, t)) ∧
                P '' (univ ×ˢ Icc (0 : ℝ) 1) ⊆ nk.map '' (univ ×ˢ Ioo (-eps⁻¹) eps⁻¹)))
    (hdisjoint : Pairwise (fun i j => Disjoint (Θ i '' (univ ×ˢ Ici (0 : ℝ)))
      (Θ j '' (univ ×ˢ Ici (0 : ℝ)))))
    (hfrontK : frontier K = ⋃ i, range (fun z => Θ i (z, 0))) :
    ∃ (charts : ChartedSpace (EuclideanHalfSpace 3) K)
      (collar : ∀ i, DifferentialGeometry.Topology.SmoothTwoSidedCollar I2 I3
        (fun z => Θ i (z, 0))),
      (∀ i, ContMDiffOn IC I3 ∞ (Θ i) (univ ×ˢ Ici (0 : ℝ)) ∧
              InjOn (Θ i) (univ ×ˢ Ici (0 : ℝ)) ∧
              IsProperMap (fun z : Sphere 2 × ℝ≥0 => Θ i (z.1, z.2.val)) ∧
              (let U : TopologicalSpace.Opens Cylinder :=
                ⟨univ ×ˢ Ioi (0 : ℝ), isOpen_univ.prod isOpen_Ioi⟩
               IsSmoothEmbedding IC I3 ∞ (fun z : U => Θ i z)) ∧
              Θ i '' (univ ×ˢ Ici (0 : ℝ)) ∩ K = range (fun z => Θ i (z, 0)) ∧
              (∀ B : ℝ, ∃ T : ℝ≥0, ∀ (z : Sphere 2) (t : ℝ≥0),
                T ≤ t → B < Geometry.Curvature.metricScalarAt g (Θ i (z, t.val))) ∧
              ∃ (p : M) (nk : SpatialNeck g eps p)
                (P : PartialDiffeomorph IC I3 Cylinder M ∞),
                p ∈ range (fun z => Θ i (z, 0)) ∧
                univ ×ˢ Icc (0 : ℝ) 1 ⊆ P.source ∧
                (∀ z t, t ∈ Icc (0 : ℝ) 1 → Θ i (z, t) = P (z, t)) ∧
                P '' (univ ×ˢ Icc (0 : ℝ) 1) ⊆ nk.map '' (univ ×ˢ Ioo (-eps⁻¹) eps⁻¹) ∧
                (∀ z t, t ∈ Icc (-(collar i).radius) (collar i).radius → (z, t) ∈ P.source) ∧
                ∀ z : Sphere 2 ×
                    DifferentialGeometry.Topology.symmetricOpenInterval (collar i).radius,
                  (collar i).toFun z = P (z.1, z.2.val)) ∧
      (let _ := charts; IsManifold (𝓡∂ 3) ∞ K ∧
               IsSmoothEmbedding (𝓡∂ 3) I3 ∞ (Subtype.val : K → M) ∧
               (∀ x : K, (𝓡∂ 3).IsBoundaryPoint x ↔ x.val ∈ frontier K) ∧
               (∀ x : K, (𝓡∂ 3).IsInteriorPoint x ↔ x.val ∈ interior K) ∧
               Subtype.val '' ((𝓡∂ 3).boundary K) = frontier K ∧
               Subtype.val '' ((𝓡∂ 3).interior K) = interior K) ∧
            ∀ i, (collar i).radius < 1 ∧
              (∀ z : Sphere 2 ×
                  DifferentialGeometry.Topology.symmetricOpenInterval (collar i).radius,
                (collar i).toFun z ∈ K ↔ z.2.val ≤ 0) ∧
              (∀ z : Sphere 2 ×
                  DifferentialGeometry.Topology.symmetricOpenInterval (collar i).radius,
                z.2.val < 0 → (collar i).toFun z ∈ interior K) ∧
              ∀ z : Sphere 2 ×
                  DifferentialGeometry.Topology.symmetricOpenInterval (collar i).radius,
                0 ≤ z.2.val → (collar i).toFun z = Θ i (z.1, z.2.val) := by
  have hfirst (i : Fin m) := (hends i).2.2.2.2.2.2
  choose center neck₀ P hcenter hsource hfirst hcontrolled using hfirst
  let _ : ConnectedSpace (Sphere 2) := isConnected_iff_connectedSpace.mp
    (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp [ThreeSpace]))
      (0 : ThreeSpace) (by norm_num : (0 : ℝ) ≤ 1))
  obtain ⟨charts, collar, hcharts, hcollar⟩ :=
    DifferentialGeometry.Topology.exists_isManifold_of_finite_half_cylinders (n := 2)
      Θ P hsource hfirst hdisjoint hKreg hfrontK (fun i => (hends i).2.2.2.2.1)
  refine ⟨charts, collar, ?_, hcharts, ?_⟩
  · intro i
    obtain ⟨hsm, hinj, hproper, hembed, hinter, hdiverge, _⟩ := hends i
    exact ⟨hsm, hinj, hproper, hembed, hinter, hdiverge, center i, neck₀ i, P i,
      hcenter i, hsource i, hfirst i, hcontrolled i, (hcollar i).2.1, (hcollar i).2.2.1⟩
  intro i
  obtain ⟨hr, _, _, hside, hnegative, hpositive⟩ := hcollar i
  exact ⟨hr, hside, hnegative, hpositive⟩


theorem exists_spatial_neck_smooth_saved_end_decomposition_tolerance :
    ∃ eta : ℝ, 0 < eta ∧
      ∀ eps : ℝ, eps ≤ eta →
        ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
          [IsManifold I3 ∞ M] [T2Space M] [PreconnectedSpace M] [NoncompactSpace M]
          (g : SmoothRiemannianMetric I3 M) (W : Set M),
          IsCompact W → W.Nonempty → closure (interior W) = W →
          ∀ (ι : Type v) [Finite ι] (point : ι → M) (neck : ∀ i, SpatialNeck g eps (point i))
          (level : ι → ℝ), (∀ i, |level i| ≤ 4) →
          Pairwise (fun i j => Disjoint (range (fun q => (neck i).map (q, level i)))
            (range (fun q => (neck j).map (q, level j)))) →
          frontier W = ⋃ i, range (fun q => (neck i).map (q, level i)) →
          (∀ x : M, x ∉ interior W → Nonempty (SpatialNeck g eps x)) →
          (∀ B : ℝ, IsCompact {x : M | Geometry.Curvature.metricScalarAt g x ≤ B}) →
          ∃ (K : Set M) (m : ℕ) (origin : Fin m → ι) (Θ : Fin m → Cylinder → M)
            (charts : ChartedSpace (EuclideanHalfSpace 3) K)
            (collar : ∀ i, DifferentialGeometry.Topology.SmoothTwoSidedCollar I2 I3
              (fun z => Θ i (z, 0))),
            W ⊆ K ∧ IsCompact K ∧ IsConnected K ∧ closure (interior K) = K ∧ 0 < m ∧
            Function.Injective origin ∧ frontier K ⊆ frontier W ∧
            (∀ i z, Θ i (z, 0) = (neck (origin i)).map (z, level (origin i))) ∧
            (∀ i, ContMDiffOn IC I3 ∞ (Θ i) (univ ×ˢ Ici (0 : ℝ)) ∧
              InjOn (Θ i) (univ ×ˢ Ici (0 : ℝ)) ∧
              IsProperMap (fun z : Sphere 2 × ℝ≥0 => Θ i (z.1, z.2.val)) ∧
              (let U : TopologicalSpace.Opens Cylinder :=
                ⟨univ ×ˢ Ioi (0 : ℝ), isOpen_univ.prod isOpen_Ioi⟩
               IsSmoothEmbedding IC I3 ∞ (fun z : U => Θ i z)) ∧
              Θ i '' (univ ×ˢ Ici (0 : ℝ)) ∩ K = range (fun z => Θ i (z, 0)) ∧
              (∀ B : ℝ, ∃ T : ℝ≥0, ∀ (z : Sphere 2) (t : ℝ≥0),
                T ≤ t → B < Geometry.Curvature.metricScalarAt g (Θ i (z, t.val))) ∧
              ∃ (p : M) (nk : SpatialNeck g eps p)
                (P : PartialDiffeomorph IC I3 Cylinder M ∞),
                p ∈ range (fun z => Θ i (z, 0)) ∧
                univ ×ˢ Icc (0 : ℝ) 1 ⊆ P.source ∧
                (∀ z t, t ∈ Icc (0 : ℝ) 1 → Θ i (z, t) = P (z, t)) ∧
                P '' (univ ×ˢ Icc (0 : ℝ) 1) ⊆ nk.map '' (univ ×ˢ Ioo (-eps⁻¹) eps⁻¹) ∧
                (∀ z t, t ∈ Icc (-(collar i).radius) (collar i).radius → (z, t) ∈ P.source) ∧
                ∀ z : Sphere 2 ×
                    DifferentialGeometry.Topology.symmetricOpenInterval (collar i).radius,
                  (collar i).toFun z = P (z.1, z.2.val)) ∧
            Pairwise (fun i j => Disjoint (Θ i '' (univ ×ˢ Ici (0 : ℝ)))
              (Θ j '' (univ ×ˢ Ici (0 : ℝ)))) ∧
            frontier K = ⋃ i, range (fun z => Θ i (z, 0)) ∧
            K ∪ (⋃ i, Θ i '' (univ ×ˢ Ici (0 : ℝ))) = univ ∧
            (let _ := charts
             IsManifold (𝓡∂ 3) ∞ K ∧
               IsSmoothEmbedding (𝓡∂ 3) I3 ∞ (Subtype.val : K → M) ∧
               (∀ x : K, (𝓡∂ 3).IsBoundaryPoint x ↔ x.val ∈ frontier K) ∧
               (∀ x : K, (𝓡∂ 3).IsInteriorPoint x ↔ x.val ∈ interior K) ∧
               Subtype.val '' ((𝓡∂ 3).boundary K) = frontier K ∧
               Subtype.val '' ((𝓡∂ 3).interior K) = interior K) ∧
            ∀ i, (collar i).radius < 1 ∧
              (∀ z : Sphere 2 ×
                  DifferentialGeometry.Topology.symmetricOpenInterval (collar i).radius,
                (collar i).toFun z ∈ K ↔ z.2.val ≤ 0) ∧
              (∀ z : Sphere 2 ×
                  DifferentialGeometry.Topology.symmetricOpenInterval (collar i).radius,
                z.2.val < 0 → (collar i).toFun z ∈ interior K) ∧
              ∀ z : Sphere 2 ×
                  DifferentialGeometry.Topology.symmetricOpenInterval (collar i).radius,
                0 ≤ z.2.val → (collar i).toFun z = Θ i (z.1, z.2.val) := by
  obtain ⟨eta, heta, hproduce⟩ := exists_spatial_neck_saved_end_decomposition_tolerance.{u, v}
  refine ⟨eta, heta, ?_⟩
  intro eps heps M _ _ _ _ _ _ g W hW hne hreg ι _ point neck level hlevel hpair
    hfront hneck hscalar
  obtain ⟨K, m, origin, Θ, hWK, hK, hKconn, hKreg, hm, horigin, hfrontW, hzero,
    hends, hdisjoint, hfrontK, hcover⟩ :=
    hproduce eps heps M g W hW hne hreg ι point neck level hlevel hpair hfront hneck hscalar
  obtain ⟨charts, collar, hends', hcharts, hcollar⟩ :=
    exists_smooth_saved_end_charts g eps K m Θ hKreg hends hdisjoint hfrontK
  exact ⟨K, m, origin, Θ, charts, collar, hWK, hK, hKconn, hKreg, hm, horigin,
    hfrontW, hzero, hends', hdisjoint, hfrontK, hcover, hcharts, hcollar⟩

open DifferentialGeometry.Geometry.Curvature in
theorem exists_spatial_neck_smooth_saved_end_decomposition_with_pointwise_necks_of_neck_or_cap_core_tolerance :
    ∃ eta : ℝ, 0 < eta ∧
      ∀ eps : ℝ, eps ≤ eta →
        ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
          [IsManifold I3 ∞ M] [T2Space M] [PreconnectedSpace M] [NoncompactSpace M]
          (g : SmoothRiemannianMetric I3 M) (W : Set M),
          IsCompact W → W.Nonempty → closure (interior W) = W →
          ∀ (ι : Type v) [Finite ι] (point : ι → M) (neck : ∀ i, SpatialNeck g eps (point i))
          (level : ι → ℝ), (∀ i, |level i| ≤ 4) →
          Pairwise (fun i j => Disjoint (range (fun q => (neck i).map (q, level i)))
            (range (fun q => (neck j).map (q, level j)))) →
          frontier W = ⋃ i, range (fun q => (neck i).map (q, level i)) →
          ∀ A : ℝ,
          (∀ x ∈ interior W, ∃ a ∈ connectedComponentIn (interior W) x,
            metricScalarAt g a ≤ A) →
          (∀ (p : M) (nk : SpatialNeck g eps p) (level : ℝ), |level| ≤ 4 →
            nk.map (nk.center, level) ∉ interior W →
            Nonempty (SpatialNeck g eps (nk.map (nk.center, level))) ∨
            ∃ U : CompactDomain M, Nonempty (CapCore U.carrier) ∧
              range (fun z : Sphere 2 => nk.map (z, level)) ⊆ interior U.carrier ∧
              ∀ a ∈ U.carrier, A < metricScalarAt g a) →
          (∀ B : ℝ, IsCompact {x : M | metricScalarAt g x ≤ B}) →
          ∃ (K : Set M) (m : ℕ) (origin : Fin m → ι) (Θ : Fin m → Cylinder → M)
            (charts : ChartedSpace (EuclideanHalfSpace 3) K)
            (collar : ∀ i, DifferentialGeometry.Topology.SmoothTwoSidedCollar I2 I3
              (fun z => Θ i (z, 0))),
            W ⊆ K ∧ IsCompact K ∧ IsConnected K ∧ closure (interior K) = K ∧ 0 < m ∧
            Function.Injective origin ∧ frontier K ⊆ frontier W ∧
            (∀ i z, Θ i (z, 0) = (neck (origin i)).map (z, level (origin i))) ∧
            (∀ i, ContMDiffOn IC I3 ∞ (Θ i) (univ ×ˢ Ici (0 : ℝ)) ∧
              InjOn (Θ i) (univ ×ˢ Ici (0 : ℝ)) ∧
              IsProperMap (fun z : Sphere 2 × ℝ≥0 => Θ i (z.1, z.2.val)) ∧
              (let U : TopologicalSpace.Opens Cylinder :=
                ⟨univ ×ˢ Ioi (0 : ℝ), isOpen_univ.prod isOpen_Ioi⟩
               IsSmoothEmbedding IC I3 ∞ (fun z : U => Θ i z)) ∧
              Θ i '' (univ ×ˢ Ici (0 : ℝ)) ∩ K = range (fun z => Θ i (z, 0)) ∧
              (∀ B : ℝ, ∃ T : ℝ≥0, ∀ (z : Sphere 2) (t : ℝ≥0),
                T ≤ t → B < Geometry.Curvature.metricScalarAt g (Θ i (z, t.val))) ∧
              ∃ (p : M) (nk : SpatialNeck g eps p)
                (P : PartialDiffeomorph IC I3 Cylinder M ∞),
                p ∈ range (fun z => Θ i (z, 0)) ∧
                univ ×ˢ Icc (0 : ℝ) 1 ⊆ P.source ∧
                (∀ z t, t ∈ Icc (0 : ℝ) 1 → Θ i (z, t) = P (z, t)) ∧
                P '' (univ ×ˢ Icc (0 : ℝ) 1) ⊆ nk.map '' (univ ×ˢ Ioo (-eps⁻¹) eps⁻¹) ∧
                (∀ z t, t ∈ Icc (-(collar i).radius) (collar i).radius → (z, t) ∈ P.source) ∧
                ∀ z : Sphere 2 ×
                    DifferentialGeometry.Topology.symmetricOpenInterval (collar i).radius,
                  (collar i).toFun z = P (z.1, z.2.val)) ∧
            Pairwise (fun i j => Disjoint (Θ i '' (univ ×ˢ Ici (0 : ℝ)))
              (Θ j '' (univ ×ˢ Ici (0 : ℝ)))) ∧
            frontier K = ⋃ i, range (fun z => Θ i (z, 0)) ∧
            K ∪ (⋃ i, Θ i '' (univ ×ˢ Ici (0 : ℝ))) = univ ∧
            (let _ := charts
             IsManifold (𝓡∂ 3) ∞ K ∧
               IsSmoothEmbedding (𝓡∂ 3) I3 ∞ (Subtype.val : K → M) ∧
               (∀ x : K, (𝓡∂ 3).IsBoundaryPoint x ↔ x.val ∈ frontier K) ∧
               (∀ x : K, (𝓡∂ 3).IsInteriorPoint x ↔ x.val ∈ interior K) ∧
               Subtype.val '' ((𝓡∂ 3).boundary K) = frontier K ∧
               Subtype.val '' ((𝓡∂ 3).interior K) = interior K) ∧
            ∀ i, (collar i).radius < 1 ∧
              (∀ z : Sphere 2 ×
                  DifferentialGeometry.Topology.symmetricOpenInterval (collar i).radius,
                (collar i).toFun z ∈ K ↔ z.2.val ≤ 0) ∧
              (∀ z : Sphere 2 ×
                  DifferentialGeometry.Topology.symmetricOpenInterval (collar i).radius,
                z.2.val < 0 → (collar i).toFun z ∈ interior K) ∧
              (∀ z : Sphere 2 ×
                  DifferentialGeometry.Topology.symmetricOpenInterval (collar i).radius,
                0 ≤ z.2.val → (collar i).toFun z = Θ i (z.1, z.2.val)) ∧
              (∀ alpha : ℝ, alpha < 1 / 11 → 13000 * eps ≤ alpha →
                ∀ x, x ∈ Θ i '' (univ ×ˢ Ici (0 : ℝ)) →
                  Nonempty (SpatialNeck g alpha x)) ∧
              ∀ ε : ℝ, 26000 * eps ≤ ε →
                ∀ x, x ∈ Θ i '' (univ ×ˢ Ici (0 : ℝ)) →
                  ∃ (δ : ℝ) (k : ℕ) (N : NormalizedNeck g δ k),
                    N.center = x ∧ δ ≤ ε ∧ ⌊ε⁻¹⌋₊ + 1 ≤ k := by
  obtain ⟨eta, heta, hproduce⟩ :=
    exists_spatial_neck_saved_end_decomposition_with_pointwise_necks_of_neck_or_cap_core_tolerance.{u, v}
  refine ⟨min eta (1 / 156000), lt_min heta (by norm_num), ?_⟩
  intro eps heps M _ _ _ _ _ _ g W hW hne hreg ι _ point neck level hlevel hpair
    hfront A hanchor hmodels hscalar
  obtain ⟨K, m, origin, Θ, hWK, hK, hKconn, hKreg, hm, horigin, hfrontW, hzero,
    hends, hdisjoint, hfrontK, hcover, hpointwise⟩ :=
    hproduce eps (heps.trans (min_le_left _ _)) M g W hW hne hreg ι point neck level hlevel hpair
      hfront A hanchor hmodels hscalar
  obtain ⟨charts, collar, hends', hcharts, hcollar⟩ :=
    exists_smooth_saved_end_charts g eps K m Θ hKreg hends hdisjoint hfrontK
  refine ⟨K, m, origin, Θ, charts, collar, hWK, hK, hKconn, hKreg, hm, horigin,
    hfrontW, hzero, hends', hdisjoint, hfrontK, hcover, hcharts, ?_⟩
  intro i
  obtain ⟨hr, hside, hneg, hpos⟩ := hcollar i
  refine ⟨hr, hside, hneg, hpos,
    fun alpha hsmall hreserve => hpointwise alpha hsmall hreserve i, ?_⟩
  intro ε hε x hx
  have hepsrec : eps ≤ 1 / 156000 := by
    exact heps.trans (min_le_right _ _)
  obtain ⟨nk⟩ := hpointwise (13000 * eps) (by linarith) le_rfl i x hx
  have hreserve : 2 * (13000 * eps) ≤ ε := by linarith
  obtain ⟨N, hcenter, _, _⟩ := nk.exists_normalizedNeck_of_two_mul_le hreserve
  exact ⟨2 * (13000 * eps), ⌊ε⁻¹⌋₊ + 1, N, hcenter, hreserve, le_rfl⟩


open DifferentialGeometry.Geometry.Curvature in
theorem exists_spatial_neck_smooth_saved_end_decomposition_of_neck_or_cap_core_tolerance :
    ∃ eta : ℝ, 0 < eta ∧
      ∀ eps : ℝ, eps ≤ eta →
        ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
          [IsManifold I3 ∞ M] [T2Space M] [PreconnectedSpace M] [NoncompactSpace M]
          (g : SmoothRiemannianMetric I3 M) (W : Set M),
          IsCompact W → W.Nonempty → closure (interior W) = W →
          ∀ (ι : Type v) [Finite ι] (point : ι → M) (neck : ∀ i, SpatialNeck g eps (point i))
          (level : ι → ℝ), (∀ i, |level i| ≤ 4) →
          Pairwise (fun i j => Disjoint (range (fun q => (neck i).map (q, level i)))
            (range (fun q => (neck j).map (q, level j)))) →
          frontier W = ⋃ i, range (fun q => (neck i).map (q, level i)) →
          ∀ A : ℝ,
          (∀ x ∈ interior W, ∃ a ∈ connectedComponentIn (interior W) x,
            metricScalarAt g a ≤ A) →
          (∀ (p : M) (nk : SpatialNeck g eps p) (level : ℝ), |level| ≤ 4 →
            nk.map (nk.center, level) ∉ interior W →
            Nonempty (SpatialNeck g eps (nk.map (nk.center, level))) ∨
            ∃ U : CompactDomain M, Nonempty (CapCore U.carrier) ∧
              range (fun z : Sphere 2 => nk.map (z, level)) ⊆ interior U.carrier ∧
              ∀ a ∈ U.carrier, A < metricScalarAt g a) →
          (∀ B : ℝ, IsCompact {x : M | metricScalarAt g x ≤ B}) →
          ∃ (K : Set M) (m : ℕ) (origin : Fin m → ι) (Θ : Fin m → Cylinder → M)
            (charts : ChartedSpace (EuclideanHalfSpace 3) K)
            (collar : ∀ i, DifferentialGeometry.Topology.SmoothTwoSidedCollar I2 I3
              (fun z => Θ i (z, 0))),
            W ⊆ K ∧ IsCompact K ∧ IsConnected K ∧ closure (interior K) = K ∧ 0 < m ∧
            Function.Injective origin ∧ frontier K ⊆ frontier W ∧
            (∀ i z, Θ i (z, 0) = (neck (origin i)).map (z, level (origin i))) ∧
            (∀ i, ContMDiffOn IC I3 ∞ (Θ i) (univ ×ˢ Ici (0 : ℝ)) ∧
              InjOn (Θ i) (univ ×ˢ Ici (0 : ℝ)) ∧
              IsProperMap (fun z : Sphere 2 × ℝ≥0 => Θ i (z.1, z.2.val)) ∧
              (let U : TopologicalSpace.Opens Cylinder :=
                ⟨univ ×ˢ Ioi (0 : ℝ), isOpen_univ.prod isOpen_Ioi⟩
               IsSmoothEmbedding IC I3 ∞ (fun z : U => Θ i z)) ∧
              Θ i '' (univ ×ˢ Ici (0 : ℝ)) ∩ K = range (fun z => Θ i (z, 0)) ∧
              (∀ B : ℝ, ∃ T : ℝ≥0, ∀ (z : Sphere 2) (t : ℝ≥0),
                T ≤ t → B < Geometry.Curvature.metricScalarAt g (Θ i (z, t.val))) ∧
              ∃ (p : M) (nk : SpatialNeck g eps p)
                (P : PartialDiffeomorph IC I3 Cylinder M ∞),
                p ∈ range (fun z => Θ i (z, 0)) ∧
                univ ×ˢ Icc (0 : ℝ) 1 ⊆ P.source ∧
                (∀ z t, t ∈ Icc (0 : ℝ) 1 → Θ i (z, t) = P (z, t)) ∧
                P '' (univ ×ˢ Icc (0 : ℝ) 1) ⊆ nk.map '' (univ ×ˢ Ioo (-eps⁻¹) eps⁻¹) ∧
                (∀ z t, t ∈ Icc (-(collar i).radius) (collar i).radius → (z, t) ∈ P.source) ∧
                ∀ z : Sphere 2 ×
                    DifferentialGeometry.Topology.symmetricOpenInterval (collar i).radius,
                  (collar i).toFun z = P (z.1, z.2.val)) ∧
            Pairwise (fun i j => Disjoint (Θ i '' (univ ×ˢ Ici (0 : ℝ)))
              (Θ j '' (univ ×ˢ Ici (0 : ℝ)))) ∧
            frontier K = ⋃ i, range (fun z => Θ i (z, 0)) ∧
            K ∪ (⋃ i, Θ i '' (univ ×ˢ Ici (0 : ℝ))) = univ ∧
            (let _ := charts
             IsManifold (𝓡∂ 3) ∞ K ∧
               IsSmoothEmbedding (𝓡∂ 3) I3 ∞ (Subtype.val : K → M) ∧
               (∀ x : K, (𝓡∂ 3).IsBoundaryPoint x ↔ x.val ∈ frontier K) ∧
               (∀ x : K, (𝓡∂ 3).IsInteriorPoint x ↔ x.val ∈ interior K) ∧
               Subtype.val '' ((𝓡∂ 3).boundary K) = frontier K ∧
               Subtype.val '' ((𝓡∂ 3).interior K) = interior K) ∧
            ∀ i, (collar i).radius < 1 ∧
              (∀ z : Sphere 2 ×
                  DifferentialGeometry.Topology.symmetricOpenInterval (collar i).radius,
                (collar i).toFun z ∈ K ↔ z.2.val ≤ 0) ∧
              (∀ z : Sphere 2 ×
                  DifferentialGeometry.Topology.symmetricOpenInterval (collar i).radius,
                z.2.val < 0 → (collar i).toFun z ∈ interior K) ∧
              ∀ z : Sphere 2 ×
                  DifferentialGeometry.Topology.symmetricOpenInterval (collar i).radius,
                0 ≤ z.2.val → (collar i).toFun z = Θ i (z.1, z.2.val) := by
  obtain ⟨eta, heta, hproduce⟩ :=
    exists_spatial_neck_smooth_saved_end_decomposition_with_pointwise_necks_of_neck_or_cap_core_tolerance.{u, v}
  refine ⟨eta, heta, ?_⟩
  intro eps heps M _ _ _ _ _ _ g W hW hne hreg ι _ point neck level hlevel hpair
    hfront A hanchor hmodels hscalar
  obtain ⟨K, m, origin, Θ, charts, collar, hWK, hK, hKconn, hKreg, hm, horigin,
    hfrontW, hzero, hends, hdisjoint, hfrontK, hcover, hcharts, hcollar⟩ :=
    hproduce eps heps M g W hW hne hreg ι point neck level hlevel hpair
      hfront A hanchor hmodels hscalar
  refine ⟨K, m, origin, Θ, charts, collar, hWK, hK, hKconn, hKreg, hm, horigin,
    hfrontW, hzero, hends, hdisjoint, hfrontK, hcover, hcharts, ?_⟩
  intro i
  obtain ⟨hr, hside, hneg, hpos, _⟩ := hcollar i
  exact ⟨hr, hside, hneg, hpos⟩

open DifferentialGeometry.Geometry.Curvature in
theorem exists_spatial_neck_smooth_saved_end_decomposition_covering_scalar_sublevel_tolerance :
    ∃ eta : ℝ, 0 < eta ∧
      ∀ eps : ℝ, eps ≤ eta →
        ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
          [IsManifold I3 ∞ M] [T2Space M] [PreconnectedSpace M] [NoncompactSpace M]
          (g : SmoothRiemannianMetric I3 M) (W : Set M),
          IsCompact W → closure (interior W) = W →
          ∀ (ι : Type v) [Finite ι] (point : ι → M) (neck : ∀ i, SpatialNeck g eps (point i))
          (level : ι → ℝ), (∀ i, |level i| ≤ 4) →
          Pairwise (fun i j => Disjoint (range (fun q => (neck i).map (q, level i)))
            (range (fun q => (neck j).map (q, level j)))) →
          frontier W = ⋃ i, range (fun q => (neck i).map (q, level i)) →
          ∀ A : ℝ,
          {a : M | metricScalarAt g a ≤ A} ⊆ interior W →
          {a : M | metricScalarAt g a ≤ A}.Nonempty →
          (∀ (p : M) (nk : SpatialNeck g eps p) (level : ℝ), |level| ≤ 4 →
            nk.map (nk.center, level) ∉ interior W →
            Nonempty (SpatialNeck g eps (nk.map (nk.center, level))) ∨
            ∃ U : CompactDomain M, Nonempty (CapCore U.carrier) ∧
              range (fun z : Sphere 2 => nk.map (z, level)) ⊆ interior U.carrier ∧
              ∀ a ∈ U.carrier, A < metricScalarAt g a) →
          (∀ B : ℝ, IsCompact {x : M | metricScalarAt g x ≤ B}) →
          ∃ (K : Set M) (m : ℕ) (origin : Fin m → ι) (Θ : Fin m → Cylinder → M)
            (charts : ChartedSpace (EuclideanHalfSpace 3) K)
            (collar : ∀ i, DifferentialGeometry.Topology.SmoothTwoSidedCollar I2 I3
              (fun z => Θ i (z, 0))),
            W ⊆ K ∧ IsCompact K ∧ IsConnected K ∧ closure (interior K) = K ∧ 0 < m ∧
            Function.Injective origin ∧ frontier K ⊆ frontier W ∧
            (∀ i z, Θ i (z, 0) = (neck (origin i)).map (z, level (origin i))) ∧
            (∀ i, ContMDiffOn IC I3 ∞ (Θ i) (univ ×ˢ Ici (0 : ℝ)) ∧
              InjOn (Θ i) (univ ×ˢ Ici (0 : ℝ)) ∧
              IsProperMap (fun z : Sphere 2 × ℝ≥0 => Θ i (z.1, z.2.val)) ∧
              (let U : TopologicalSpace.Opens Cylinder :=
                ⟨univ ×ˢ Ioi (0 : ℝ), isOpen_univ.prod isOpen_Ioi⟩
               IsSmoothEmbedding IC I3 ∞ (fun z : U => Θ i z)) ∧
              Θ i '' (univ ×ˢ Ici (0 : ℝ)) ∩ K = range (fun z => Θ i (z, 0)) ∧
              (∀ B : ℝ, ∃ T : ℝ≥0, ∀ (z : Sphere 2) (t : ℝ≥0),
                T ≤ t → B < Geometry.Curvature.metricScalarAt g (Θ i (z, t.val))) ∧
              ∃ (p : M) (nk : SpatialNeck g eps p)
                (P : PartialDiffeomorph IC I3 Cylinder M ∞),
                p ∈ range (fun z => Θ i (z, 0)) ∧
                univ ×ˢ Icc (0 : ℝ) 1 ⊆ P.source ∧
                (∀ z t, t ∈ Icc (0 : ℝ) 1 → Θ i (z, t) = P (z, t)) ∧
                P '' (univ ×ˢ Icc (0 : ℝ) 1) ⊆ nk.map '' (univ ×ˢ Ioo (-eps⁻¹) eps⁻¹) ∧
                (∀ z t, t ∈ Icc (-(collar i).radius) (collar i).radius → (z, t) ∈ P.source) ∧
                ∀ z : Sphere 2 ×
                    DifferentialGeometry.Topology.symmetricOpenInterval (collar i).radius,
                  (collar i).toFun z = P (z.1, z.2.val)) ∧
            Pairwise (fun i j => Disjoint (Θ i '' (univ ×ˢ Ici (0 : ℝ)))
              (Θ j '' (univ ×ˢ Ici (0 : ℝ)))) ∧
            frontier K = ⋃ i, range (fun z => Θ i (z, 0)) ∧
            K ∪ (⋃ i, Θ i '' (univ ×ˢ Ici (0 : ℝ))) = univ ∧
            (let _ := charts
             IsManifold (𝓡∂ 3) ∞ K ∧
               IsSmoothEmbedding (𝓡∂ 3) I3 ∞ (Subtype.val : K → M) ∧
               (∀ x : K, (𝓡∂ 3).IsBoundaryPoint x ↔ x.val ∈ frontier K) ∧
               (∀ x : K, (𝓡∂ 3).IsInteriorPoint x ↔ x.val ∈ interior K) ∧
               Subtype.val '' ((𝓡∂ 3).boundary K) = frontier K ∧
               Subtype.val '' ((𝓡∂ 3).interior K) = interior K) ∧
            ∀ i, (collar i).radius < 1 ∧
              (∀ z : Sphere 2 ×
                  DifferentialGeometry.Topology.symmetricOpenInterval (collar i).radius,
                (collar i).toFun z ∈ K ↔ z.2.val ≤ 0) ∧
              (∀ z : Sphere 2 ×
                  DifferentialGeometry.Topology.symmetricOpenInterval (collar i).radius,
                z.2.val < 0 → (collar i).toFun z ∈ interior K) ∧
              (∀ z : Sphere 2 ×
                  DifferentialGeometry.Topology.symmetricOpenInterval (collar i).radius,
                0 ≤ z.2.val → (collar i).toFun z = Θ i (z.1, z.2.val)) ∧
              (∀ alpha : ℝ, alpha < 1 / 11 → 13000 * eps ≤ alpha →
                ∀ x, x ∈ Θ i '' (univ ×ˢ Ici (0 : ℝ)) →
                  Nonempty (SpatialNeck g alpha x)) ∧
              ∀ ε : ℝ, 26000 * eps ≤ ε →
                ∀ x, x ∈ Θ i '' (univ ×ˢ Ici (0 : ℝ)) →
                  ∃ (δ : ℝ) (k : ℕ) (N : NormalizedNeck g δ k),
                    N.center = x ∧ δ ≤ ε ∧ ⌊ε⁻¹⌋₊ + 1 ≤ k := by
  obtain ⟨eta, heta, hproduce⟩ :=
    exists_spatial_neck_saved_end_decomposition_covering_scalar_sublevel_tolerance.{u, v}
  refine ⟨min eta (1 / 156000), lt_min heta (by norm_num), ?_⟩
  intro eps heps M _ _ _ _ _ _ g W hW hreg ι _ point neck level hlevel hpair
    hfront A hlow hlowne hmodels hscalar
  obtain ⟨K, m, origin, Θ, hWK, hK, hKconn, hKreg, hm, horigin, hfrontW, hzero,
    hends, hdisjoint, hfrontK, hcover, hpointwise⟩ :=
    hproduce eps (heps.trans (min_le_left _ _)) M g W hW hreg ι point neck level hlevel hpair
      hfront A hlow hlowne hmodels hscalar
  obtain ⟨charts, collar, hends', hcharts, hcollar⟩ :=
    exists_smooth_saved_end_charts g eps K m Θ hKreg hends hdisjoint hfrontK
  refine ⟨K, m, origin, Θ, charts, collar, hWK, hK, hKconn, hKreg, hm, horigin,
    hfrontW, hzero, hends', hdisjoint, hfrontK, hcover, hcharts, ?_⟩
  intro i
  obtain ⟨hr, hside, hneg, hpos⟩ := hcollar i
  refine ⟨hr, hside, hneg, hpos,
    fun alpha hsmall hreserve => hpointwise alpha hsmall hreserve i, ?_⟩
  intro ε hε x hx
  have hepsrec : eps ≤ 1 / 156000 := by
    exact heps.trans (min_le_right _ _)
  obtain ⟨nk⟩ := hpointwise (13000 * eps) (by linarith) le_rfl i x hx
  have hreserve : 2 * (13000 * eps) ≤ ε := by linarith
  obtain ⟨N, hcenter, _, _⟩ := nk.exists_normalizedNeck_of_two_mul_le hreserve
  exact ⟨2 * (13000 * eps), ⌊ε⁻¹⌋₊ + 1, N, hcenter, hreserve, le_rfl⟩

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Neck/SmoothSavedEnd.lean ======
