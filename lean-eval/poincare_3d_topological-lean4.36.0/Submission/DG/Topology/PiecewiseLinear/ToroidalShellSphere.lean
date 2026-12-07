-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Connected/RelativeClosedCover.lean, DifferentialGeometry/Topology/FundamentalGroup/CommutativeCover.lean, DifferentialGeometry/Topology/FundamentalGroup/CollaredCut.lean, DifferentialGeometry/Topology/Manifold/CylinderImage.lean, DifferentialGeometry/Topology/PiecewiseLinear/ToroidalShell.lean, DifferentialGeometry/Topology/PiecewiseLinear/ToroidalShellFundamentalGroup.lean, DifferentialGeometry/Topology/PiecewiseLinear/ToroidalShellSphere.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Topology.Constructions
import Submission.DG.Topology.FundamentalGroup.SimplyConnected
import Submission.DG.Topology.FundamentalGroup.CollaredClosedCover
import Submission.DG.Topology.VanKampen.FreeProduct
import Submission.DG.Topology.VanKampen.TwoSidedCollarCover
import Submission.DG.Topology.VanKampen.BoundaryCollarRestriction
import Mathlib.Topology.UnitInterval
import Submission.DG.Topology.InvarianceOfDomainManifold
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Geometry.Manifold.Instances.Sphere
import Submission.DG.Topology.PiecewiseLinear.MoiseChain
import Submission.DG.Topology.PiecewiseLinear.SeparatingSurface
import Submission.DG.Topology.FundamentalGroup.Torus
import Submission.DG.Topology.FundamentalGroup.Retraction
import Submission.DG.Topology.Homotopy.ConvexProduct
import Submission.DG.Topology.PiecewiseLinear.BicollarEmbedding
import Submission.DG.Topology.PiecewiseLinear.LoopTheorem.BoundaryGeneration
import Submission.DG.Topology.PiecewiseLinear.SphereComplement
import Submission.DG.Topology.PiecewiseLinear.SurfaceSimplyConnected

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Connected/RelativeClosedCover.lean ======
section


open Set

namespace DifferentialGeometry.Topology

theorem closure_preimage_subtype_val_of_frontier_subset
    {X : Type*} [TopologicalSpace X] {A Y : Set X} (h : frontier A ⊆ interior Y) :
    closure (((↑) : Y → X) ⁻¹' A) = ((↑) : Y → X) ⁻¹' closure A := by
  rw [_root_.Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image,
    Subtype.image_preimage_coe]
  apply Subset.antisymm (preimage_mono (closure_mono inter_subset_right))
  intro x hx
  by_cases hxA : (x : X) ∈ A
  · exact subset_closure ⟨x.property, hxA⟩
  · exact closure_mono (inter_subset_inter_left _ interior_subset)
      (isOpen_interior.inter_closure ⟨h ⟨hx, fun hi => hxA (interior_subset hi)⟩, hx⟩)

end DifferentialGeometry.Topology
end
-- ====== end DifferentialGeometry/Topology/Connected/RelativeClosedCover.lean ======

-- ====== begin DifferentialGeometry/Topology/FundamentalGroup/CommutativeCover.lean ======
section


namespace DifferentialGeometry.Topology

open Set VanKampen

theorem simplyConnectedSpace_or_of_open_cover_of_isMulCommutative
    {X : Type*} [TopologicalSpace X] (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = univ)
    [PathConnectedSpace U] [PathConnectedSpace V] [SimplyConnectedSpace (↑(U ∩ V))]
    (x : X) (hx : x ∈ U ∩ V) (hcomm : IsMulCommutative (FundamentalGroup X x)) :
    SimplyConnectedSpace U ∨ SimplyConnectedSpace V := by
  classical
  by_contra hn
  obtain ⟨hUn, hVn⟩ := not_or.mp hn
  obtain ⟨a, ha⟩ := exists_fundamentalGroup_ne_one_of_not_simplyConnectedSpace
    hUn (leftBasepoint U x hx.1)
  obtain ⟨b, hb⟩ := exists_fundamentalGroup_ne_one_of_not_simplyConnectedSpace
    hVn (rightBasepoint V x hx.2)
  let G := fundamentalGroupFactor U V x hx
  let wa : Monoid.CoprodI.Word G := Monoid.CoprodI.Word.cons (i := false) a
    .empty (by simp [Monoid.CoprodI.Word.fstIdx, Monoid.CoprodI.Word.empty]) ha
  let wb : Monoid.CoprodI.Word G := Monoid.CoprodI.Word.cons (i := true) b
    .empty (by simp [Monoid.CoprodI.Word.fstIdx, Monoid.CoprodI.Word.empty]) hb
  let wab : Monoid.CoprodI.Word G := Monoid.CoprodI.Word.cons (i := false) a wb
    (by change some true ≠ some false; decide) ha
  let wba : Monoid.CoprodI.Word G := Monoid.CoprodI.Word.cons (i := true) b wa
    (by change some false ≠ some true; decide) hb
  let e := fundamentalGroupEquivFreeProduct U V hU hV hcover x hx
  have hprod : wab.prod = wba.prod := by
    apply e.injective
    simp only [wab, wba, wa, wb, Monoid.CoprodI.Word.prod_cons, map_mul]
    exact isMulCommutative_iff.mp hcomm _ _
  have hw : wab = wba := (Monoid.CoprodI.Word.equiv (M := G)).symm.injective hprod
  have hi := congrArg Monoid.CoprodI.Word.fstIdx hw
  simp only [wab, wba, Monoid.CoprodI.Word.fstIdx_cons, Option.some.injEq,
    Bool.false_eq_true] at hi

theorem ThreeManifold.TwoSidedCollar.simplyConnectedSpace_or_of_closed_cover_of_isMulCommutative
    {S X : Type*} [TopologicalSpace S] [TopologicalSpace X] [SimplyConnectedSpace S]
    {e : S → X} (c : ThreeManifold.TwoSidedCollar e) {P Q : Set X}
    [PathConnectedSpace P] [PathConnectedSpace Q]
    (hcover : P ∪ Q = univ) (hmeet : P ∩ Q = Set.range e)
    (hPcl : closure (P \ Q) = P) (hQcl : closure (Q \ P) = Q)
    (s : S) (hcomm : IsMulCommutative (FundamentalGroup X (e s))) :
    SimplyConnectedSpace P ∨ SimplyConnectedSpace Q := by
  have hP : IsClosed P := hPcl ▸ isClosed_closure
  have hQ : IsClosed Q := hQcl ▸ isClosed_closure
  have hQP : Q ∪ P = univ := (union_comm Q P).trans hcover
  have hPf : frontier P = Set.range e :=
    (frontier_eq_inter_of_closure_sdiff_eq hcover hPcl hQcl).trans hmeet
  have hQf : frontier Q = Set.range e :=
    (frontier_eq_inter_of_closure_sdiff_eq hQP hQcl hPcl).trans
      ((inter_comm Q P).trans hmeet)
  obtain ⟨d, _, hdP, hdrQ, hUV, hUVinter⟩ :=
    c.exists_open_cover_of_closed_cover hcover hmeet hPcl hQcl
  let U := d.domainNeighborhood P
  let V := d.reverse.domainNeighborhood Q
  let _ : PathConnectedSpace U := d.pathConnectedSpace_domainNeighborhood hP hPf.subset hdP
  let _ : PathConnectedSpace V := d.reverse.pathConnectedSpace_domainNeighborhood hQ hQf.subset hdrQ
  let j : d.range ≃ₜ ↑(U ∩ V) := (Homeomorph.setCongr hUVinter).symm
  let _ : SimplyConnectedSpace (↑(U ∩ V)) :=
    (j.symm.toHomotopyEquiv.trans d.rangeHomotopyEquiv).simplyConnectedSpace
  have hx : e s ∈ U ∩ V := hUVinter.symm.subset ⟨(s, 0), d.zero_eq s⟩
  rcases simplyConnectedSpace_or_of_open_cover_of_isMulCommutative U V
      (d.isOpen_domainNeighborhood P) (d.reverse.isOpen_domainNeighborhood Q)
      hUV (e s) hx hcomm with hU | hV
  · let _ := hU
    exact Or.inl (ThreeManifold.TwoSidedCollar.simplyConnectedSpace_of_retract
      (d.domainInclusion hP hPf.subset) (d.domainRetraction hdP)
      (ContinuousMap.ext (d.domainRetraction_leftInverse hP hPf.subset hdP)))
  · let _ := hV
    exact Or.inr (ThreeManifold.TwoSidedCollar.simplyConnectedSpace_of_retract
      (d.reverse.domainInclusion hQ hQf.subset) (d.reverse.domainRetraction hdrQ)
      (ContinuousMap.ext (d.reverse.domainRetraction_leftInverse hQ hQf.subset hdrQ)))

end DifferentialGeometry.Topology
end
-- ====== end DifferentialGeometry/Topology/FundamentalGroup/CommutativeCover.lean ======

-- ====== begin DifferentialGeometry/Topology/FundamentalGroup/CollaredCut.lean ======
section


open Set

namespace DifferentialGeometry.Topology.ThreeManifold.TwoSidedCollar

theorem simplyConnectedSpace_or_preimage_of_isMulCommutative
    {X : Type*} [TopologicalSpace X] {D S Y : Set X}
    [CompactSpace S] [SimplyConnectedSpace S] [ConnectedSpace Y] [LocallyPathConnectedSpace Y]
    (c : TwoSidedCollar ((↑) : S → X)) (hD : IsClosed D)
    (hreg : closure (interior D) = D) (hfront : frontier D = S)
    (hSY : S ⊆ interior Y) (s : S)
    (hcomm : IsMulCommutative (FundamentalGroup Y ⟨s, interior_subset (hSY s.property)⟩)) :
    SimplyConnectedSpace (((↑) : Y → X) ⁻¹' D) ∨
      SimplyConnectedSpace (((↑) : Y → X) ⁻¹' (interior D)ᶜ) := by
  obtain ⟨d, hdY, _⟩ := c.exists_subcollar_subset_open isOpen_interior
    (by simpa only [Subtype.range_coe] using hSY)
  let e : S → Y := Set.inclusion (hSY.trans interior_subset)
  let k : TwoSidedCollar e := {
    toFun := fun p => ⟨d.toFun p, interior_subset (hdY ⟨p, rfl⟩)⟩
    isOpenEmbedding_toFun :=
      _root_.Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
        (d.isOpenEmbedding_toFun.continuous.subtype_mk _)
        (fun p q hpq => d.isOpenEmbedding_toFun.injective (congrArg Subtype.val hpq))
        (d.isOpenEmbedding_toFun.isOpenMap.subtype_mk _)
    zero_eq := fun t => Subtype.ext (d.zero_eq t) }
  let P := ((↑) : Y → X) ⁻¹' D
  let Q := ((↑) : Y → X) ⁻¹' (interior D)ᶜ
  have hcover : P ∪ Q = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases hx : (x : X) ∈ interior D
    · exact Or.inl (interior_subset hx : (x : X) ∈ D)
    · exact Or.inr hx
  have hmeet : P ∩ Q = Set.range e := by
    ext x
    constructor
    · intro hx
      have hxS : (x : X) ∈ S := hfront.subset ⟨hD.closure_eq.symm ▸ hx.1, hx.2⟩
      exact ⟨⟨x, hxS⟩, rfl⟩
    · rintro ⟨t, rfl⟩
      exact ⟨hD.frontier_subset (hfront.symm.subset t.property),
        (hfront.symm.subset t.property).2⟩
  have hPQ : P \ Q = ((↑) : Y → X) ⁻¹' interior D := by
    ext x
    change ((x : X) ∈ D ∧ ¬ (x : X) ∉ interior D) ↔ (x : X) ∈ interior D
    exact ⟨fun h => not_not.mp h.2, fun h => ⟨interior_subset h, not_not.mpr h⟩⟩
  have hQP : Q \ P = ((↑) : Y → X) ⁻¹' Dᶜ := by
    ext x
    change ((x : X) ∉ interior D ∧ (x : X) ∉ D) ↔ (x : X) ∉ D
    exact ⟨And.right, fun h => ⟨fun hi => h (interior_subset hi), h⟩⟩
  have hPi : frontier (interior D) = S := by
    rw [frontier, hreg, interior_interior, ← hD.frontier_eq, hfront]
  have hPcl : closure (P \ Q) = P := by
    rw [hPQ, closure_preimage_subtype_val_of_frontier_subset (hPi.subset.trans hSY), hreg]
  have hQcl : closure (Q \ P) = Q := by
    rw [hQP, closure_preimage_subtype_val_of_frontier_subset
      ((frontier_compl D).trans hfront |>.subset.trans hSY), closure_compl]
  let _ : PathConnectedSpace P := k.pathConnectedSpace_left_of_closed_cover hcover hmeet hPcl hQcl
  let _ : PathConnectedSpace Q := k.pathConnectedSpace_left_of_closed_cover
    ((union_comm Q P).trans hcover) ((inter_comm Q P).trans hmeet) hQcl hPcl
  exact k.simplyConnectedSpace_or_of_closed_cover_of_isMulCommutative
    hcover hmeet hPcl hQcl s hcomm

end DifferentialGeometry.Topology.ThreeManifold.TwoSidedCollar
end
-- ====== end DifferentialGeometry/Topology/FundamentalGroup/CollaredCut.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/CylinderImage.lean ======
section


open Set

namespace DifferentialGeometry.Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem isOpen_range_from_open_chartedSpace
    {M N : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [TopologicalSpace N] [ChartedSpace E N] {U : Set M} (hU : IsOpen U)
    (f : U → N) (hf : Continuous f) (hinj : Function.Injective f) : IsOpen (range f) := by
  classical
  rw [isOpen_iff_mem_nhds]
  rintro y ⟨x, rfl⟩
  let f₀ : M → N := Function.extend Subtype.val f (fun _ => f x)
  have heq (z : U) : f₀ z.val = f z :=
    Function.Injective.extend_apply Subtype.val_injective f (fun _ => f x) z
  have hc : ContinuousOn f₀ U := by
    rw [continuousOn_iff_continuous_domRestrict]
    convert hf using 1
    funext z
    exact heq z
  have hi : InjOn f₀ U := by
    intro z hz w hw hzw
    exact congrArg (fun p : U => (p : M))
      (hinj ((heq ⟨z, hz⟩).symm.trans (hzw.trans (heq ⟨w, hw⟩))))
  have hopen := isOpen_image_of_continuousOn_injOn (E := E) hU hc hi
  apply Filter.mem_of_superset (hopen.mem_nhds ⟨x.val, x.property, heq x⟩)
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨⟨z, hz⟩, (heq ⟨z, hz⟩).symm⟩

variable {M : Type*} [TopologicalSpace M] [CompactSpace M] [ChartedSpace E (M × ℝ)]

theorem interior_range_prod_unitInterval
    (g : M × unitInterval → E) (hg : Continuous g) (hinj : Function.Injective g) :
    interior (range g) = g '' {p | (p.2 : ℝ) ∈ Ioo (0 : ℝ) 1} := by
  let j : M × unitInterval → M × ℝ := fun p => (p.1, (p.2 : ℝ))
  have hj : _root_.Topology.IsEmbedding j :=
    _root_.Topology.IsEmbedding.id.prodMap _root_.Topology.IsEmbedding.subtypeVal
  have hemb : _root_.Topology.IsEmbedding g := (hg.isClosedEmbedding hinj).isEmbedding
  apply Subset.antisymm
  · intro y hy
    obtain ⟨a, rfl⟩ := interior_subset hy
    let F : interior (range g) → M × ℝ :=
      fun w => j (hemb.toHomeomorph.symm ⟨w.val, interior_subset w.property⟩)
    have hFc : Continuous F := hj.continuous.comp
      (hemb.toHomeomorph.symm.continuous.comp (continuous_subtype_val.subtype_mk _))
    have hFi : Function.Injective F := by
      intro v w hvw
      have h := hemb.toHomeomorph.symm.injective (hj.injective hvw)
      exact Subtype.ext (congrArg (fun p : range g => (p : E)) h)
    have hFo : IsOpen (range F) :=
      isOpen_range_from_open_chartedSpace (E := E) isOpen_interior F hFc hFi
    have hFsub : range F ⊆ (univ : Set M) ×ˢ Icc (0 : ℝ) 1 := by
      rintro _ ⟨w, rfl⟩
      exact ⟨mem_univ _, (hemb.toHomeomorph.symm ⟨w.val, interior_subset w.property⟩).2.property⟩
    have hmem : j a ∈ range F := by
      refine ⟨⟨g a, hy⟩, ?_⟩
      change j (hemb.toHomeomorph.symm ⟨g a, interior_subset hy⟩) = j a
      have hga : hemb.toHomeomorph a = ⟨g a, interior_subset hy⟩ :=
        Subtype.ext (hemb.toHomeomorph_apply_coe a)
      rw [← hga, hemb.toHomeomorph.symm_apply_apply]
    have ha := interior_maximal hFsub hFo hmem
    refine ⟨a, ?_, rfl⟩
    change (a.2 : ℝ) ∈ Ioo (0 : ℝ) 1
    simpa only [interior_prod_eq, interior_univ, interior_Icc, mem_prod,
      mem_univ, true_and, j] using ha
  · rintro _ ⟨a, ha, rfl⟩
    let U : Set (M × ℝ) := univ ×ˢ Ioo (0 : ℝ) 1
    let k : U → M × unitInterval := fun p =>
      (p.val.1, ⟨p.val.2, Ioo_subset_Icc_self p.property.2⟩)
    have hkc : Continuous k := (continuous_fst.comp continuous_subtype_val).prodMk
      ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
    have hki : Function.Injective k := by
      intro p q hpq
      apply Subtype.ext
      exact congrArg j hpq
    have hopen : IsOpen (range (g ∘ k)) :=
      isOpen_range_from_open_chartedSpace (E := E) (isOpen_univ.prod isOpen_Ioo)
        (g ∘ k) (hg.comp hkc) (hinj.comp hki)
    have hsub : range (g ∘ k) ⊆ range g := by
      rintro _ ⟨p, rfl⟩
      exact ⟨k p, rfl⟩
    exact interior_maximal hsub hopen ⟨⟨(a.1, (a.2 : ℝ)), mem_univ _, ha⟩, rfl⟩

theorem frontier_range_prod_unitInterval
    (g : M × unitInterval → E) (hg : Continuous g) (hinj : Function.Injective g) :
    frontier (range g) =
      g '' {p | (p.2 : ℝ) = 0} ∪ g '' {p | (p.2 : ℝ) = 1} := by
  have heq : (univ : Set (M × unitInterval)) \ {p | (p.2 : ℝ) ∈ Ioo (0 : ℝ) 1} =
      {p | (p.2 : ℝ) = 0} ∪ {p | (p.2 : ℝ) = 1} := by
    ext p
    simp only [mem_sdiff, mem_univ, true_and, mem_ofPred_eq, mem_Ioo, mem_union]
    constructor
    · intro h
      rcases le_or_gt (p.2 : ℝ) 0 with h₀ | h₀
      · exact Or.inl (le_antisymm h₀ p.2.property.1)
      · exact Or.inr (le_antisymm p.2.property.2 (not_lt.mp (fun h₁ => h ⟨h₀, h₁⟩)))
    · rintro (h | h) <;> simp [h]
  rw [(isCompact_range hg).isClosed.frontier_eq, interior_range_prod_unitInterval g hg hinj,
    ← image_univ, ← image_sdiff hinj, heq, image_union]

noncomputable def prodIooHomeomorphInteriorRange
    (g : M × unitInterval → E) (hg : Continuous g) (hinj : Function.Injective g) :
    (M × Ioo (0 : ℝ) 1) ≃ₜ interior (range g) := by
  let j : M × Ioo (0 : ℝ) 1 → M × unitInterval :=
    Prod.map id (Set.inclusion Ioo_subset_Icc_self)
  have hj : _root_.Topology.IsEmbedding j :=
    _root_.Topology.IsEmbedding.id.prodMap (_root_.Topology.IsEmbedding.inclusion _)
  have hemb : _root_.Topology.IsEmbedding g := (hg.isClosedEmbedding hinj).isEmbedding
  have hrange : range (g ∘ j) = interior (range g) := by
    rw [interior_range_prod_unitInterval g hg hinj]
    ext y
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨j p, p.2.property, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(p.1, ⟨(p.2 : ℝ), hp⟩), rfl⟩
  exact (hemb.comp hj).toHomeomorph.trans (Homeomorph.setCongr hrange)

end DifferentialGeometry.Topology
end
-- ====== end DifferentialGeometry/Topology/Manifold/CylinderImage.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/ToroidalShell.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "TorusModel" =>
  (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)

private instance connectedSpaceCircle :
    ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  isConnected_iff_connectedSpace.mp (isConnected_sphere
    (by rw [← Module.finrank_eq_rank']; norm_num) 0 zero_le_one)

private noncomputable instance torusProductChartedSpace :
    ChartedSpace (EuclideanSpace ℝ (Fin 3)) (TorusModel × ℝ) := by
  let H := (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) × ℝ
  let e : H ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [H, Module.finrank_prod])
  let _ : ChartedSpace H (TorusModel × ℝ) := inferInstanceAs
    (ChartedSpace (ModelProd (ModelProd (EuclideanSpace ℝ (Fin 1))
      (EuclideanSpace ℝ (Fin 1))) ℝ) (TorusModel × ℝ))
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) H := e.symm.toHomeomorph.chartedSpace
  exact ChartedSpace.comp (EuclideanSpace ℝ (Fin 3)) H (TorusModel × ℝ)

variable {E : Type*} [TopologicalSpace E] {X B₀ B₁ : Set E}

private theorem image_toroidal_shell_slice
    (φ : (TorusModel × unitInterval) ≃ₜ X) (t : unitInterval) :
    Subtype.val '' (φ '' {p | (p.2 : ℝ) = t}) =
      range (fun s : TorusModel => (φ (s, t) : E)) := by
  ext x
  constructor
  · rintro ⟨y, ⟨⟨s, u⟩, hu, rfl⟩, rfl⟩
    have hut : u = t := Subtype.ext hu
    subst u
    exact ⟨s, rfl⟩
  · rintro ⟨s, rfl⟩
    exact ⟨φ (s, t), ⟨(s, t), rfl, rfl⟩, rfl⟩

theorem IsToroidalShell.isCompact (h : IsToroidalShell X B₀ B₁) : IsCompact X := by
  obtain ⟨φ, -, -⟩ := h
  let _ : CompactSpace X := φ.compactSpace
  exact isCompact_iff_compactSpace.mpr inferInstance

theorem IsToroidalShell.locallyPathConnectedSpace (h : IsToroidalShell X B₀ B₁) :
    LocallyPathConnectedSpace X := by
  obtain ⟨φ, _, _⟩ := h
  let _ : LocallyPathConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 1)) _
  let _ : LocallyPathConnectedSpace unitInterval := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  exact φ.symm.isOpenEmbedding.locallyPathConnectedSpace

theorem IsToroidalShell.isConnected (h : IsToroidalShell X B₀ B₁) : IsConnected X := by
  obtain ⟨φ, -, -⟩ := h
  have hrange : range (fun p : TorusModel × unitInterval => (φ p : E)) = X := by
    rw [← Function.comp_def, range_comp, φ.surjective.range_eq, image_univ, Subtype.range_val]
  rw [← hrange]
  exact isConnected_range (continuous_subtype_val.comp φ.continuous)

theorem IsToroidalShell.isCompact_left (h : IsToroidalShell X B₀ B₁) : IsCompact B₀ := by
  obtain ⟨φ, rfl, -⟩ := h
  rw [show {p : TorusModel × unitInterval | (p.2 : ℝ) = 0} =
    {p | (p.2 : ℝ) = (0 : unitInterval)} from rfl, image_toroidal_shell_slice]
  exact isCompact_range (continuous_subtype_val.comp
    (φ.continuous.comp (continuous_id.prodMk continuous_const)))

theorem IsToroidalShell.isCompact_right (h : IsToroidalShell X B₀ B₁) : IsCompact B₁ := by
  obtain ⟨φ, -, rfl⟩ := h
  rw [show {p : TorusModel × unitInterval | (p.2 : ℝ) = 1} =
    {p | (p.2 : ℝ) = (1 : unitInterval)} from rfl, image_toroidal_shell_slice]
  exact isCompact_range (continuous_subtype_val.comp
    (φ.continuous.comp (continuous_id.prodMk continuous_const)))

theorem IsToroidalShell.isConnected_left (h : IsToroidalShell X B₀ B₁) :
    IsConnected B₀ := by
  obtain ⟨φ, rfl, -⟩ := h
  rw [show {p : TorusModel × unitInterval | (p.2 : ℝ) = 0} =
    {p | (p.2 : ℝ) = (0 : unitInterval)} from rfl, image_toroidal_shell_slice]
  exact isConnected_range (continuous_subtype_val.comp
    (φ.continuous.comp (continuous_id.prodMk continuous_const)))

theorem IsToroidalShell.isConnected_right (h : IsToroidalShell X B₀ B₁) :
    IsConnected B₁ := by
  obtain ⟨φ, -, rfl⟩ := h
  rw [show {p : TorusModel × unitInterval | (p.2 : ℝ) = 1} =
    {p | (p.2 : ℝ) = (1 : unitInterval)} from rfl, image_toroidal_shell_slice]
  exact isConnected_range (continuous_subtype_val.comp
    (φ.continuous.comp (continuous_id.prodMk continuous_const)))

theorem IsToroidalShell.left_subset (h : IsToroidalShell X B₀ B₁) : B₀ ⊆ X := by
  obtain ⟨φ, rfl, -⟩ := h
  rintro x ⟨y, -, rfl⟩
  exact y.property

theorem IsToroidalShell.right_subset (h : IsToroidalShell X B₀ B₁) : B₁ ⊆ X := by
  obtain ⟨φ, -, rfl⟩ := h
  rintro x ⟨y, -, rfl⟩
  exact y.property

theorem IsToroidalShell.disjoint (h : IsToroidalShell X B₀ B₁) : Disjoint B₀ B₁ := by
  obtain ⟨φ, rfl, rfl⟩ := h
  apply disjoint_left.mpr
  rintro x ⟨y, ⟨p, hp, rfl⟩, hpx⟩ ⟨z, ⟨q, hq, rfl⟩, hqx⟩
  have hpq : p = q := φ.injective (Subtype.ext (hpx.trans hqx.symm))
  subst q
  have : (0 : ℝ) = 1 := hp.symm.trans hq
  exact zero_ne_one this

theorem IsToroidalShell.frontier_eq
    {X B₀ B₁ : Set (EuclideanSpace ℝ (Fin 3))} (h : IsToroidalShell X B₀ B₁) :
    frontier X = B₀ ∪ B₁ := by
  obtain ⟨φ, rfl, rfl⟩ := h
  let g : TorusModel × unitInterval → EuclideanSpace ℝ (Fin 3) :=
    fun p => (φ p : EuclideanSpace ℝ (Fin 3))
  have hrange : range g = X := by
    change range (Subtype.val ∘ φ) = X
    rw [range_comp, φ.surjective.range_eq, image_univ, Subtype.range_val]
  have hi : Function.Injective g := Subtype.val_injective.comp φ.injective
  have hc : Continuous g := continuous_subtype_val.comp φ.continuous
  have hf := frontier_range_prod_unitInterval g hc hi
  rw [hrange] at hf
  simpa only [← image_comp, g, Function.comp_def] using hf

theorem IsToroidalShell.nonempty_homeomorph_interior
    {X B₀ B₁ : Set (EuclideanSpace ℝ (Fin 3))} (h : IsToroidalShell X B₀ B₁) :
    Nonempty ((TorusModel × Ioo (0 : ℝ) 1) ≃ₜ interior X) := by
  obtain ⟨φ, -, -⟩ := h
  let g : TorusModel × unitInterval → EuclideanSpace ℝ (Fin 3) :=
    fun p => (φ p : EuclideanSpace ℝ (Fin 3))
  have hrange : range g = X := by
    change range (Subtype.val ∘ φ) = X
    rw [range_comp, φ.surjective.range_eq, image_univ, Subtype.range_val]
  have hi : Function.Injective g := Subtype.val_injective.comp φ.injective
  have hc : Continuous g := continuous_subtype_val.comp φ.continuous
  exact ⟨(prodIooHomeomorphInteriorRange g hc hi).trans
    (Homeomorph.setCongr (congrArg interior hrange))⟩

theorem IsToroidalShell.subset_interior_of_separates
    {X B₀ B₁ C : Set (EuclideanSpace ℝ (Fin 3))} (h : IsToroidalShell X B₀ B₁)
    (hC : IsPreconnected C) (hsep : Separates C B₀ B₁) : C ⊆ interior X := by
  apply hsep.subset_interior_of_disjoint_frontier hC h.isConnected.isPreconnected
  · obtain ⟨x, hx⟩ := h.isConnected_left.nonempty
    exact ⟨x, hx, h.left_subset hx⟩
  · obtain ⟨x, hx⟩ := h.isConnected_right.nonempty
    exact ⟨x, hx, h.right_subset hx⟩
  · rw [h.frontier_eq]
    exact disjoint_left.mpr fun x hx hxB => hxB.elim
      (fun hx₀ => hsep.left_subset_compl hx₀ hx)
      (fun hx₁ => hsep.right_subset_compl hx₁ hx)

open Classical in
theorem IsToroidalShell.exists_connected_separating_surface
    {X B₀ B₁ : Set (EuclideanSpace ℝ (Fin 3))} (h : IsToroidalShell X B₀ B₁) :
    ∃ (L : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))) (hLfin : L.faces.Finite),
      letI := hLfin.to_subtype
      IsCombinatorialManifold 2 L ∧ IsConnected L.space ∧ IsOrientable 2 L ∧
      IsTwoSided L.space ∧ L.space ⊆ interior X ∧ Separates L.space B₀ B₁ := by
  obtain ⟨L, hfin, hL, hc, ho, ht, -, hsep⟩ :=
    PiecewiseLinear.exists_connected_separating_surface (by simp :
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3)
      h.isCompact_left h.isConnected_left h.isCompact_right.isClosed h.isConnected_right
      h.disjoint isOpen_univ (subset_univ _)
  let _ := hfin.to_subtype
  refine ⟨L, hfin, hL, hc, ho, ht, ?_, hsep⟩
  exact h.subset_interior_of_separates hc.isPreconnected hsep

open Classical in
theorem IsToroidalShell.exists_connected_separating_surface_bettiOne_min
    {X B₀ B₁ : Set (EuclideanSpace ℝ (Fin 3))} (h : IsToroidalShell X B₀ B₁) :
    ∃ (L : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))) (hLfin : L.faces.Finite),
      letI := hLfin.to_subtype
      IsCombinatorialManifold 2 L ∧ IsConnected L.space ∧ IsOrientable 2 L ∧
      IsTwoSided L.space ∧ L.space ⊆ interior X ∧ Separates L.space B₀ B₁ ∧
      ∀ (M : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))), M.faces.Finite →
        IsCombinatorialManifold 2 M → IsConnected M.space → Separates M.space B₀ B₁ →
        Homology.bettiOne L.space ≤ Homology.bettiOne M.space := by
  obtain ⟨L, hfin, hL, hc, ho, ht, -, hsep, hmin⟩ :=
    PiecewiseLinear.exists_connected_separating_surface_bettiOne_min (by simp :
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3)
      h.isCompact_left h.isConnected_left h.isCompact_right.isClosed h.isConnected_right
      h.disjoint isOpen_univ (subset_univ _)
  let _ : Finite L.faces := hfin.to_subtype
  refine ⟨L, hfin, hL, hc, ho, ht, h.subset_interior_of_separates hc.isPreconnected hsep,
    hsep, ?_⟩
  intro M hMfin hM hMc hMsep
  exact hmin M hMfin hM hMc (subset_univ _) hMsep

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/ToroidalShell.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/ToroidalShellFundamentalGroup.lean ======
section


namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [TopologicalSpace E] {Y T₀ T₁ : Set E}

private theorem fundamentalGroup_map_slice_bijective
    {M : Type*} [TopologicalSpace M] (φ : (M × unitInterval) ≃ₜ Y)
    (t : unitInterval) {T : Set E}
    (hT : T = Subtype.val '' (φ '' {p | (p.2 : ℝ) = t})) (hTY : T ⊆ Y) (x : T) :
    Function.Bijective (FundamentalGroup.map
      (⟨Set.inclusion hTY, continuous_inclusion hTY⟩ : C(T, Y)) x) := by
  let f : M → E := fun p => (φ (p, t) : E)
  have hf : _root_.Topology.IsEmbedding f :=
    _root_.Topology.IsEmbedding.subtypeVal.comp (φ.isEmbedding.comp (isEmbedding_prodMkLeft t))
  have hrange : Set.range f = T := by
    rw [hT]
    ext z
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨φ (p, t), ⟨(p, t), rfl, rfl⟩, rfl⟩
    · rintro ⟨y, ⟨p, hp, rfl⟩, rfl⟩
      have ht : p.2 = t := Subtype.ext hp
      exact ⟨p.1, by simp only [f, ← ht]⟩
  let eT := hf.toHomeomorph.trans (Homeomorph.setCongr hrange)
  let e := (φ.symm.toHomotopyEquiv.trans
    (DifferentialGeometry.HomotopyEquiv.productConvex M (convex_Icc (0 : ℝ) 1) t)).trans
    eT.toHomotopyEquiv
  apply bijective_fundamentalGroup_map_of_homotopyEquiv_leftInverse e
  intro z
  apply Subtype.ext
  have hz : (z : E) ∈ Subtype.val '' (φ '' {p | (p.2 : ℝ) = t}) := by
    simpa only [← hT] using z.property
  obtain ⟨y, ⟨p, hp, rfl⟩, hpz⟩ := hz
  have hiz : Set.inclusion hTY z = φ p := Subtype.ext hpz.symm
  change (φ ((φ.symm (Set.inclusion hTY z)).1, t) : E) = z
  rw [hiz, φ.symm_apply_apply]
  have ht : p.2 = t := Subtype.ext hp
  simpa only [← ht, Prod.mk.eta] using hpz

theorem IsToroidalShell.fundamentalGroup_map_left_bijective
    (hY : IsToroidalShell Y T₀ T₁) (x : T₀) :
    Function.Bijective (FundamentalGroup.map
      (⟨Set.inclusion hY.left_subset, continuous_inclusion hY.left_subset⟩ : C(T₀, Y)) x) := by
  obtain ⟨φ, h₀, _⟩ := hY
  exact fundamentalGroup_map_slice_bijective φ 0 h₀ _ x

theorem IsToroidalShell.fundamentalGroup_map_right_bijective
    (hY : IsToroidalShell Y T₀ T₁) (x : T₁) :
    Function.Bijective (FundamentalGroup.map
      (⟨Set.inclusion hY.right_subset, continuous_inclusion hY.right_subset⟩ : C(T₁, Y)) x) := by
  obtain ⟨φ, _, h₁⟩ := hY
  exact fundamentalGroup_map_slice_bijective φ 1 h₁ _ x

theorem IsToroidalShell.nonempty_fundamentalGroup_mulEquiv_intProd
    (hY : IsToroidalShell Y T₀ T₁) (x : Y) :
    Nonempty (FundamentalGroup Y x ≃* Multiplicative ℤ × Multiplicative ℤ) := by
  obtain ⟨φ, _, _⟩ := hY
  let p := φ.symm x
  let e := φ.symm.toHomotopyEquiv.trans
    (DifferentialGeometry.HomotopyEquiv.productConvex _ (convex_Icc (0 : ℝ) 1) p.2)
  exact ⟨(fundamentalGroupMulEquivOfHomotopyEquiv e x p.1 rfl).trans
    (fundamentalGroupTorusEquivIntProd p.1)⟩

theorem IsToroidalShell.isMulCommutative_fundamentalGroup
    (hY : IsToroidalShell Y T₀ T₁) (x : Y) : IsMulCommutative (FundamentalGroup Y x) := by
  obtain ⟨e⟩ := hY.nonempty_fundamentalGroup_mulEquiv_intProd x
  apply isMulCommutative_iff.mpr
  intro a b
  apply e.injective
  simp only [map_mul, mul_comm]

theorem IsToroidalShell.nonempty_fundamentalGroup_interior_mulEquiv_intProd
    {Y T₀ T₁ : Set (EuclideanSpace ℝ (Fin 3))} (hY : IsToroidalShell Y T₀ T₁)
    (x : interior Y) :
    Nonempty (FundamentalGroup (interior Y) x ≃* Multiplicative ℤ × Multiplicative ℤ) := by
  obtain ⟨φ⟩ := hY.nonempty_homeomorph_interior
  let p := φ.symm x
  let e := φ.symm.toHomotopyEquiv.trans
    (DifferentialGeometry.HomotopyEquiv.productConvex _ (convex_Ioo (0 : ℝ) 1) p.2)
  exact ⟨(fundamentalGroupMulEquivOfHomotopyEquiv e x p.1 rfl).trans
    (fundamentalGroupTorusEquivIntProd p.1)⟩

theorem IsToroidalShell.isMulCommutative_fundamentalGroup_interior
    {Y T₀ T₁ : Set (EuclideanSpace ℝ (Fin 3))} (hY : IsToroidalShell Y T₀ T₁)
    (x : interior Y) : IsMulCommutative (FundamentalGroup (interior Y) x) := by
  obtain ⟨e⟩ := hY.nonempty_fundamentalGroup_interior_mulEquiv_intProd x
  apply isMulCommutative_iff.mpr
  intro a b
  apply e.injective
  simp only [map_mul, mul_comm]

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/ToroidalShellFundamentalGroup.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/ToroidalShellSphere.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsToroidalShell.not_separates_of_isPLSphere
    {Y T₀ T₁ S : Set (EuclideanSpace ℝ (Fin 3))} (hY : IsToroidalShell Y T₀ T₁)
    (hS : IsPLSphere 2 S) (hSY : S ⊆ interior Y) : ¬ Separates S T₀ T₁ := by
  intro hsep
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp hS.isPolyhedron.isCompact
  let _ : SimplyConnectedSpace S := hS.twoSimplyConnectedSpace
  let _ : ConnectedSpace Y := isConnected_iff_connectedSpace.mp hY.isConnected
  let _ : LocallyPathConnectedSpace Y := hY.locallyPathConnectedSpace
  obtain ⟨D, hD, hfront, _, hcover, hdisj, hDi, hDo, _⟩ :=
    hS.exists_isPLBall_complement_components
  have hDc : IsClosed D := hD.isPolyhedron.isCompact.isClosed
  obtain ⟨x₀, hx₀⟩ := hY.isConnected_left.nonempty
  obtain ⟨x₁, hx₁⟩ := hY.isConnected_right.nonempty
  have hsides : (T₀ ⊆ interior D ∧ T₁ ⊆ Dᶜ) ∨ (T₀ ⊆ Dᶜ ∧ T₁ ⊆ interior D) := by
    rcases hY.isConnected_left.isPreconnected.subset_or_subset isOpen_interior
        hDc.isOpen_compl hdisj (hsep.left_subset_compl.trans hcover.subset) with h₀ | h₀ <;>
      rcases hY.isConnected_right.isPreconnected.subset_or_subset isOpen_interior
        hDc.isOpen_compl hdisj (hsep.right_subset_compl.trans hcover.subset) with h₁ | h₁
    · exact False.elim (hsep.not_mem_connectedComponentIn hx₀ hx₁
        (hDi.isPreconnected.subset_connectedComponentIn (h₀ hx₀)
          (subset_union_left.trans hcover.symm.subset) (h₁ hx₁)))
    · exact Or.inl ⟨h₀, h₁⟩
    · exact Or.inr ⟨h₀, h₁⟩
    · exact False.elim (hsep.not_mem_connectedComponentIn hx₀ hx₁
        (hDo.isPreconnected.subset_connectedComponentIn (h₀ hx₀)
          (subset_union_right.trans hcover.symm.subset) (h₁ hx₁)))
  have impossible {T A : Set (EuclideanSpace ℝ (Fin 3))} (hTY : T ⊆ Y) (x : T)
      (hsurj : Function.Surjective (FundamentalGroup.map
        (⟨Set.inclusion hTY, continuous_inclusion hTY⟩ : C(T, Y)) x))
      (hTA : T ⊆ A) (hA : SimplyConnectedSpace (((↑) : Y → _) ⁻¹' A)) : False := by
    let _ := hA
    let P := ((↑) : Y → EuclideanSpace ℝ (Fin 3)) ⁻¹' A
    let f : C(T, P) := ⟨fun t => ⟨⟨t, hTY t.property⟩, hTA t.property⟩,
      (continuous_subtype_val.subtype_mk _).subtype_mk _⟩
    let i : C(P, Y) := ⟨Subtype.val, continuous_subtype_val⟩
    have hfac : i.comp f = (⟨Set.inclusion hTY, continuous_inclusion hTY⟩ : C(T, Y)) := rfl
    have hnull (a : FundamentalGroup T x) :
        FundamentalGroup.map (⟨Set.inclusion hTY, continuous_inclusion hTY⟩ : C(T, Y)) x a = 1 := by
      rw [← hfac]
      change FundamentalGroup.fromPath (Path.Homotopic.Quotient.map a.asHom _) = 1
      rw [Path.Homotopic.Quotient.map_comp]
      change FundamentalGroup.map i (f x) (FundamentalGroup.map f x a) = 1
      rw [Subsingleton.elim (FundamentalGroup.map f x a) 1, map_one]
    obtain ⟨e⟩ := hY.nonempty_fundamentalGroup_mulEquiv_intProd (Set.inclusion hTY x)
    obtain ⟨a, ha⟩ := hsurj (e.symm (Multiplicative.ofAdd (1 : ℤ), 1))
    have he := congrArg e (ha.symm.trans (hnull a))
    have hne : (Multiplicative.ofAdd (1 : ℤ), (1 : Multiplicative ℤ)) ≠ 1 := by decide
    exact hne (by simpa only [e.apply_symm_apply, map_one] using he)
  obtain ⟨c⟩ := hS.isBicollared
  obtain ⟨s, hs⟩ := hS.isConnected.nonempty
  have hc := c.simplyConnectedSpace_or_preimage_of_isMulCommutative hDc hD.closure_interior
    hfront hSY ⟨s, hs⟩ (hY.isMulCommutative_fundamentalGroup _)
  rcases hsides with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩ <;> rcases hc with hP | hQ
  · exact impossible hY.left_subset ⟨x₀, hx₀⟩
      (hY.fundamentalGroup_map_left_bijective _).2 (h₀.trans interior_subset) hP
  · exact impossible hY.right_subset ⟨x₁, hx₁⟩
      (hY.fundamentalGroup_map_right_bijective _).2
      (h₁.trans (compl_subset_compl.mpr interior_subset)) hQ
  · exact impossible hY.right_subset ⟨x₁, hx₁⟩
      (hY.fundamentalGroup_map_right_bijective _).2 (h₁.trans interior_subset) hP
  · exact impossible hY.left_subset ⟨x₀, hx₀⟩
      (hY.fundamentalGroup_map_left_bijective _).2
      (h₀.trans (compl_subset_compl.mpr interior_subset)) hQ

theorem IsToroidalShell.not_simplyConnectedSpace_of_separates
    {Y T₀ T₁ : Set (EuclideanSpace ℝ (Fin 3))} (hY : IsToroidalShell Y T₀ T₁)
    (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))) [Finite K.faces]
    (hK : IsCombinatorialManifold 2 K) (hKY : K.space ⊆ interior Y)
    (hsep : Separates K.space T₀ T₁) : ¬ SimplyConnectedSpace K.space := by
  intro h
  let _ := h
  exact hY.not_separates_of_isPLSphere (hK.isPLSphere_two_of_simplyConnectedSpace K) hKY hsep

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/ToroidalShellSphere.lean ======
