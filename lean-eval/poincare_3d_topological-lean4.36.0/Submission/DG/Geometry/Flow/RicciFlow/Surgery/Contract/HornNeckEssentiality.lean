-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Contract/HornComponents.lean, DifferentialGeometry/Topology/SphereSeparation/OpenEmbeddingSides.lean, DifferentialGeometry/Geometry/Neck/OpenImageCompactSide.lean, DifferentialGeometry/Topology/SphereSeparation/ProductEnds.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Contract/HornNeckEssentiality.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Topology.Connected.LocallyConnected
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Contract.Terminal
import Submission.DG.Topology.Manifold.ImmersionRange
import Mathlib.Topology.Separation.Hausdorff
import Submission.DG.Topology.SphereSeparation.ComplementPair
import Submission.DG.Topology.SphereSeparation.BicollarComponents
import Submission.DG.Geometry.Neck.CompactSide
import Submission.DG.Geometry.Neck.SpatialRestriction
import Submission.DG.Topology.Manifold.ConnectedComponent
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Instances.Real.Lemmas
import Submission.DG.Topology.SphereSeparation.Transport
import Submission.DG.Topology.Covering.CylindricalModel
import Submission.DG.Topology.SphereSeparation.BicollarLineReparametrization
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Contract.HornNeckCoordinates
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.NeckSpatialBridge

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Contract/HornComponents.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Manifold
open DifferentialGeometry.Topology
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.TerminalCorePresentation

universe u
variable {D : OneStepIncoming.{u}} {ε Λ : ℝ} (P : TerminalCorePresentation D ε Λ)

theorem isOpen_positive_horn
    (c : ConnectedComponents D.slab.terminalRegularOpen) (e : P.hornIndex c) :
    IsOpen (P.horn c e '' (univ ×ˢ Ioi (0 : ℝ))) := by
  let V : TopologicalSpace.Opens NeckCylinder :=
    ⟨univ ×ˢ Ioi (0 : ℝ), isOpen_univ.prod isOpen_Ioi⟩
  have h := Manifold.isOpen_range_of_isSmoothEmbedding
    (by simp [ThreeSpace, Module.finrank_prod]) (P.horn_interior_embedding c e)
  have heq : range (fun x : V => P.horn c e x.val) = P.horn c e '' (univ ×ˢ Ioi (0 : ℝ)) := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨y.val, y.property, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨y, hy⟩, rfl⟩
  rwa [heq] at h

theorem isConnected_positive_horn
    (c : ConnectedComponents D.slab.terminalRegularOpen) (e : P.hornIndex c) :
    IsConnected (P.horn c e '' (univ ×ˢ Ioi (0 : ℝ))) := by
  let : ConnectedSpace (Sphere 2) := isConnected_iff_connectedSpace.mp
    (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp [ThreeSpace]))
      (0 : ThreeSpace) (by norm_num : (0 : ℝ) ≤ 1))
  apply (isConnected_univ.prod isConnected_Ioi).image (P.horn c e)
  exact (P.horn_smooth c e).continuousOn.mono fun z hx => ⟨hx.1, (show 0 < z.2 from hx.2).le⟩

theorem positive_horn_eq_half_range_sdiff_base
    (c : ConnectedComponents D.slab.terminalRegularOpen) (e : P.hornIndex c) :
    P.horn c e '' (univ ×ˢ Ioi (0 : ℝ)) =
      (range fun x : HalfNeckCylinder => P.horn c e x.val) \
        range (fun y : Sphere 2 => P.horn c e (y, 0)) := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨⟨⟨z, hz.2.le⟩, rfl⟩, ?_⟩
    rintro ⟨y, hy⟩
    have heq := P.horn_injOn c e (show (y, (0 : ℝ)) ∈ univ ×ˢ Ici (0 : ℝ) from
      ⟨mem_univ _, by change (0 : ℝ) ≤ 0; rfl⟩) ⟨hz.1, (show 0 < z.2 from hz.2).le⟩ hy
    exact hz.2.ne' (congrArg Prod.snd heq).symm
  · rintro ⟨⟨z, rfl⟩, hnot⟩
    refine ⟨z.val, ⟨mem_univ _, ?_⟩, rfl⟩
    apply lt_of_le_of_ne z.property
    intro hz
    exact hnot ⟨z.val.1, congrArg (P.horn c e) (Prod.ext rfl hz)⟩

theorem closure_positive_horn_subset_half_range
    (c : ConnectedComponents D.slab.terminalRegularOpen) (e : P.hornIndex c) :
    closure (P.horn c e '' (univ ×ˢ Ioi (0 : ℝ))) ⊆
      range (fun x : HalfNeckCylinder => P.horn c e x.val) := by
  apply closure_minimal _ (P.horn_proper c e).isClosed_range
  rintro x ⟨z,hz,rfl⟩
  exact ⟨⟨z,hz.2.le⟩,rfl⟩

theorem positive_horn_eq_connectedComponentIn_compl_base
    (c : ConnectedComponents D.slab.terminalRegularOpen) (e : P.hornIndex c)
    (y : Sphere 2) {t : ℝ} (ht : 0 < t) :
    connectedComponentIn (range (fun q : Sphere 2 => P.horn c e (q,0)))ᶜ
      (P.horn c e (y,t)) = P.horn c e '' (univ ×ˢ Ioi (0 : ℝ)) := by
  let T := P.horn c e '' (univ ×ˢ Ioi (0 : ℝ))
  let S := range (fun q : Sphere 2 => P.horn c e (q,0))
  have hTS : T ⊆ Sᶜ := by
    intro x hx
    change x ∈ P.horn c e '' (univ ×ˢ Ioi (0 : ℝ)) at hx
    rw [P.positive_horn_eq_half_range_sdiff_base] at hx
    exact hx.2
  have hx : P.horn c e (y,t) ∈ T := ⟨(y,t),⟨mem_univ _,ht⟩,rfl⟩
  apply Subset.antisymm _
    ((P.isConnected_positive_horn c e).isPreconnected.subset_connectedComponentIn hx hTS)
  apply isPreconnected_connectedComponentIn.subset_of_closure_inter_subset
    (P.isOpen_positive_horn c e)
    ⟨P.horn c e (y,t),mem_connectedComponentIn (hTS hx),hx⟩
  intro x hx
  rw [P.positive_horn_eq_half_range_sdiff_base]
  exact ⟨P.closure_positive_horn_subset_half_range c e hx.1,
    connectedComponentIn_subset Sᶜ _ hx.2⟩

theorem closure_positive_horn_eq_half_range
    (c : ConnectedComponents D.slab.terminalRegularOpen) (e : P.hornIndex c) :
    closure (P.horn c e '' (univ ×ˢ Ioi (0 : ℝ))) =
      range (fun x : HalfNeckCylinder => P.horn c e x.val) := by
  apply Subset.antisymm (P.closure_positive_horn_subset_half_range c e)
  rintro x ⟨z, rfl⟩
  by_cases hz : 0 < z.val.2
  · exact subset_closure ⟨z.val, ⟨mem_univ _,hz⟩,rfl⟩
  · have hz0 : z.val.2 = 0 := le_antisymm (le_of_not_gt hz) z.property
    have hf : ContinuousOn (fun t : ℝ => P.horn c e (z.val.1,t)) (closure (Ioi (0 : ℝ))) := by
      rw [closure_Ioi]
      exact (P.horn_smooth c e).continuousOn.comp
        (continuous_const.prodMk continuous_id).continuousOn (fun t ht => ⟨mem_univ _,ht⟩)
    have hm : P.horn c e (z.val.1,0) ∈ closure ((fun t : ℝ => P.horn c e (z.val.1,t)) '' Ioi 0) :=
      hf.image_closure ⟨(0 : ℝ), by simp, rfl⟩
    have hsub : (fun t : ℝ => P.horn c e (z.val.1,t)) '' Ioi 0 ⊆
        P.horn c e '' (univ ×ˢ Ioi (0 : ℝ)) := by
      rintro x ⟨t,ht,rfl⟩
      exact ⟨(z.val.1,t),⟨mem_univ _,ht⟩,rfl⟩
    have heq : z.val = (z.val.1, (0 : ℝ)) := Prod.ext rfl hz0
    change P.horn c e z.val ∈ _
    exact (congrArg (P.horn c e) heq).symm ▸ closure_mono hsub hm

theorem frontier_positive_horn_eq_base
    (c : ConnectedComponents D.slab.terminalRegularOpen) (e : P.hornIndex c) :
    frontier (P.horn c e '' (univ ×ˢ Ioi (0 : ℝ))) =
      range (fun q : Sphere 2 => P.horn c e (q,0)) := by
  rw [frontier, P.closure_positive_horn_eq_half_range,
    (P.isOpen_positive_horn c e).interior_eq, P.positive_horn_eq_half_range_sdiff_base]
  have hbase : range (fun q : Sphere 2 => P.horn c e (q,0)) ⊆
      range (fun x : HalfNeckCylinder => P.horn c e x.val) := by
    rintro x ⟨q,rfl⟩
    exact ⟨⟨(q,0),le_rfl⟩,rfl⟩
  exact sdiff_sdiff_cancel_left hbase

theorem horn_collar_mem_positive_horn_iff
    (c : ConnectedComponents D.slab.terminalRegularOpen) (e : P.hornIndex c)
    (x : Sphere 2 × symmetricOpenInterval (P.hornCollar c e).radius) :
    (P.hornCollar c e).toFun x ∈ P.horn c e '' (univ ×ˢ Ioi (0 : ℝ)) ↔ 0 < (x.2 : ℝ) := by
  constructor
  · intro hx
    by_contra hnot
    have hcore := (P.horn_collar_core_side c e x).mpr (le_of_not_gt hnot)
    obtain ⟨z,hz,heq⟩ := hx
    exact P.horn_pos_notMem_core c e z.1 (show 0 < z.2 from hz.2) (heq.symm ▸ hcore)
  · intro hx
    rw [P.horn_collar_eq c e x hx.le]
    exact ⟨(x.1,x.2),⟨mem_univ _,hx⟩,rfl⟩

theorem not_isCompact_closure_positive_horn
    (c : ConnectedComponents D.slab.terminalRegularOpen) (e : P.hornIndex c) :
    ¬ IsCompact (closure (P.horn c e '' (univ ×ˢ Ioi (0 : ℝ)))) := by
  intro hcompact
  rw [P.closure_positive_horn_eq_half_range] at hcompact
  obtain ⟨B,hB⟩ := hcompact.bddAbove_image
    (metricScalar_smooth D.terminal.metric).continuous.continuousOn
  obtain ⟨r,hr⟩ := P.horn_scalar_diverges c e B
  let t := max r 0 + 1
  have ht : 0 ≤ t := by dsimp only [t]; positivity
  have hrt : r ≤ t := (le_max_left r 0).trans (le_add_of_nonneg_right zero_le_one)
  have hx : P.horn c e (DifferentialGeometry.Topology.sphereTwoNorth,t) ∈
      range (fun x : HalfNeckCylinder => P.horn c e x.val) :=
    ⟨⟨(DifferentialGeometry.Topology.sphereTwoNorth,t),ht⟩,rfl⟩
  exact (not_lt_of_ge (hB (mem_image_of_mem _ hx))) (hr _ _ hrt)

theorem horn_collar_mem_complement_component_iff
    (c : ConnectedComponents D.slab.terminalRegularOpen) (e : P.hornIndex c)
    (y : Sphere 2) {t : ℝ} (ht : 0 < t)
    (x : Sphere 2 × symmetricOpenInterval (P.hornCollar c e).radius) :
    (P.hornCollar c e).toFun x ∈
        connectedComponentIn (range (fun q : Sphere 2 => P.horn c e (q,0)))ᶜ
          (P.horn c e (y,t)) ↔ 0 < (x.2 : ℝ) := by
  rw [P.positive_horn_eq_connectedComponentIn_compl_base c e y ht]
  exact P.horn_collar_mem_positive_horn_iff c e x

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.TerminalCorePresentation
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Contract/HornComponents.lean ======

-- ====== begin DifferentialGeometry/Topology/SphereSeparation/OpenEmbeddingSides.lean ======
section


set_option autoImplicit false
noncomputable section
open Set

namespace DifferentialGeometry.Topology.SphereSeparation

theorem SphereSides.exists_image_openEmbedding
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    [ConnectedSpace Y] [LocallyConnectedSpace Y] [NoncompactSpace Y]
    {S : Set X} (d : SphereSides S) {f : X → Y} (hf : _root_.Topology.IsOpenEmbedding f) :
    ∃ e : SphereSides (f '' S), e.compactSide = f '' d.compactSide := by
  let B := f '' d.compactSide
  let E := f '' d.endSide
  let T := f '' S
  have hBop : IsOpen B := hf.isOpenMap _ d.isOpen_compactSide
  have hBconn : IsConnected B := d.isConnected_compactSide.image f hf.continuous.continuousOn
  have hEconn : IsConnected E := d.isConnected_endSide.image f hf.continuous.continuousOn
  have hBE : Disjoint B E := by
    dsimp [B,E]
    exact Set.disjoint_image_of_injective hf.injective d.disjoint
  have hBcl : closure B = B ∪ T := by
    rw [← image_closure_of_isCompact d.isCompact_closure_compactSide hf.continuous.continuousOn,
      d.closure_compactSide, image_union]
  have hBc : IsCompact (closure B) := by
    rw [← image_closure_of_isCompact d.isCompact_closure_compactSide hf.continuous.continuousOn]
    exact d.isCompact_closure_compactSide.image hf.continuous
  have hBT : Disjoint B T := by
    dsimp [B,T]
    exact Set.disjoint_image_of_injective hf.injective d.compactSide_disjoint_sphere
  have hTcl : T ⊆ closure B := hBcl.symm ▸ subset_union_right
  have hTc : IsCompact T := hBc.of_isClosed_subset
    (by
      have hT : T = frontier B := by
        rw [hBop.frontier_eq, hBcl]
        exact (union_sdiff_cancel_left hBT.le_bot).symm
      rw [hT]
      exact isClosed_frontier) hTcl
  have hTne : T.Nonempty := by
    have hBuniv : B ≠ univ := by
      intro hh
      obtain ⟨x,hx⟩ := hEconn.nonempty
      exact hBE.le_bot ⟨hh ▸ mem_univ x,hx⟩
    have hh := nonempty_frontier_iff.mpr ⟨hBconn.nonempty,hBuniv⟩
    obtain ⟨x,hx⟩ := hh
    refine ⟨x,?_⟩
    rw [hBop.frontier_eq,hBcl] at hx
    exact hx.1.resolve_left hx.2
  have hlocal : range f \ T = B ∪ E := by
    rw [← image_univ, ← image_sdiff hf.injective]
    have hh : (univ \ S : Set X) = Sᶜ := by ext x; simp only [mem_sdiff,mem_univ,true_and,mem_compl_iff]
    rw [hh]
    rw [← d.union_eq_compl, image_union]
  obtain ⟨b,hb⟩ := hBconn.nonempty
  obtain ⟨e,he⟩ := hEconn.nonempty
  obtain ⟨hunion, heq, hBC, hEC⟩ :=
    DifferentialGeometry.Topology.complement_eq_union_components_of_two_local_sides
      hTc.isClosed hTne hf.isOpen_range (image_subset_range _ _) hlocal
      hBconn.isPreconnected hEconn.isPreconnected hb he
  have hBcom : B = connectedComponentIn Tᶜ b := by
    apply Subset.antisymm hBC
    apply isPreconnected_connectedComponentIn.subset_of_closure_inter_subset hBop
      ⟨b,mem_connectedComponentIn (show b ∈ Tᶜ from fun h => hBT.le_bot ⟨hb,h⟩),hb⟩
    intro x hx
    rw [hBcl] at hx
    exact hx.1.resolve_right (connectedComponentIn_subset Tᶜ b hx.2)
  have hcompdisj : Disjoint (connectedComponentIn Tᶜ b) (connectedComponentIn Tᶜ e) := by
    rcases heq with heq | hd
    · have heB : e ∈ B := hBcom.symm ▸ (heq.symm ▸ hEC he)
      exact False.elim (hBE.le_bot ⟨heB,he⟩)
    · exact hd
  have heT : e ∈ Tᶜ := connectedComponentIn_subset Tᶜ e (hEC he)
  let p : ComplementPair T := {
    left := B
    right := connectedComponentIn Tᶜ e
    isOpen_left := hBop
    isOpen_right := hTc.isClosed.isOpen_compl.connectedComponentIn
    isConnected_left := hBconn
    isConnected_right := isConnected_connectedComponentIn_iff.mpr heT
    disjoint := hBcom.symm ▸ hcompdisj
    union_eq_compl := hBcom.symm ▸ hunion }
  have hTr : T ⊆ closure p.right := by
    rintro y ⟨x,hx,rfl⟩
    have hxcl : x ∈ closure d.endSide := d.closure_endSide.symm ▸ Or.inr hx
    have hycl : f x ∈ closure E := image_closure_subset_closure_image hf.continuous ⟨x,hxcl,rfl⟩
    exact closure_mono hEC hycl
  have hRnc : ¬ IsCompact (closure p.right) := by
    intro hR
    have hcover : closure B ∪ closure p.right = univ := by
      apply eq_univ_of_forall
      intro x
      by_cases hx : x ∈ T
      · exact Or.inl (hTcl hx)
      · have hh : x ∈ p.left ∪ p.right := p.union_eq_compl.symm ▸ hx
        exact hh.elim (fun h => Or.inl (subset_closure h))
          (fun h => Or.inr (subset_closure h))
    exact noncompact_univ Y (hcover ▸ hBc.union hR)
  exact ⟨p.toSphereSides hBc hRnc hTcl hTr,rfl⟩

end DifferentialGeometry.Topology.SphereSeparation
end
end
-- ====== end DifferentialGeometry/Topology/SphereSeparation/OpenEmbeddingSides.lean ======

-- ====== begin DifferentialGeometry/Geometry/Neck/OpenImageCompactSide.lean ======
section


set_option autoImplicit false
noncomputable section
open Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open DifferentialGeometry.Topology.SphereSeparation

private theorem compactSide_cast
    {X : Type*} [TopologicalSpace X] {S T : Set X} (h : S = T) (d : SphereSides S) :
    (h ▸ d).compactSide = d.compactSide := by
  cases h
  rfl

theorem exists_spatial_neck_open_image_side_exclusion_tolerance :
    ∃ eta : ℝ, 0 < eta ∧
      ∀ eps : ℝ, eps ≤ eta →
        ∀ (X M : Type*) [TopologicalSpace X] [ConnectedSpace X]
          [TopologicalSpace M] [ChartedSpace ThreeSpace M]
          [IsManifold I3 ∞ M] [T2Space M]
          (g : SmoothRiemannianMetric I3 M) (p : M) (nk : SpatialNeck g eps p)
          (f : X → M), _root_.Topology.IsOpenEmbedding f →
          (∀ x ∈ range f, Nonempty (SpatialNeck g eps x)) →
          ¬ IsCompact (connectedComponent p) →
          ∀ S : Set X, f '' S = range (fun q : Sphere 2 => nk.map (q, 0)) →
            ¬ Nonempty (SphereSides S) := by
  obtain ⟨eta,heta,hexclude⟩ := exists_spatial_neck_compact_side_exclusion_tolerance
  refine ⟨eta,heta,?_⟩
  intro eps heps X M _ _ _ _ _ _ g p nk f hf hall hnoncompact S hS ⟨d⟩
  let U := DifferentialGeometry.connectedComponentOpen (I := I3) p
  let : LocallyConnectedSpace U := ChartedSpace.locallyConnectedSpace ThreeSpace U
  let : ConnectedSpace U := DifferentialGeometry.connectedComponentOpen_connectedSpace p
  let : NoncompactSpace U := ⟨by
    intro hc
    have h := hc.image continuous_subtype_val
    rw [image_univ, Subtype.range_coe_subtype] at h
    exact hnoncompact h⟩
  have hpc : p ∈ range f := by
    have hpS : p ∈ f '' S := hS.symm ▸ ⟨nk.center,nk.center_eq⟩
    exact image_subset_range _ _ hpS
  have hfc : range f ⊆ U := (isConnected_range hf.continuous).isPreconnected.subset_connectedComponent hpc
  let F : X → U := fun x => ⟨f x,hfc ⟨x,rfl⟩⟩
  have hF : _root_.Topology.IsOpenEmbedding F :=
    _root_.Topology.IsOpenEmbedding.of_comp F U.isOpen.isOpenEmbedding_subtypeVal hf
  obtain ⟨hp,out,_,hmap,_,_,_⟩ := nk.exists_restrict_target U
    nk.controlled_range_subset_connectedComponent
  obtain ⟨e,he⟩ := d.exists_image_openEmbedding hF
  have hzero (q : Sphere 2) : (q, (0:ℝ)) ∈ univ ×ˢ Ioo (-eps⁻¹) eps⁻¹ :=
    ⟨mem_univ _,neg_lt_zero.mpr (inv_pos.mpr nk.eps_pos),inv_pos.mpr nk.eps_pos⟩
  have hs : F '' S = range (fun q : Sphere 2 => out.map (q, 0)) := by
    apply (image_injective.mpr Subtype.val_injective)
    rw [image_image]
    change f '' S = (Subtype.val : U → M) '' range (fun q : Sphere 2 => out.map (q,0))
    rw [← range_comp]
    rw [hS]
    congr 1
    funext q
    exact (hmap _ (hzero q)).symm
  let e' : SphereSides (range (fun q : Sphere 2 => out.map (q,0))) := hs ▸ e
  have he' : e'.compactSide = F '' d.compactSide := (compactSide_cast hs e).trans he
  apply hexclude eps heps U (g.restrictOpen U) ⟨p,hp⟩ out e'
  intro x hx
  obtain ⟨y,_,hy⟩ := he' ▸ hx
  have hxrange : (x : M) ∈ range f := ⟨y, congrArg Subtype.val hy⟩
  obtain ⟨nx⟩ := hall x hxrange
  have hcapture : nx.map '' (univ ×ˢ Ioo (-eps⁻¹) eps⁻¹) ⊆ U := by
    rw [show (U : Set M) = connectedComponent (x : M) from connectedComponent_eq x.property]
    exact nx.controlled_range_subset_connectedComponent
  obtain ⟨hxU,nxU,_⟩ := nx.exists_restrict_target U hcapture
  exact ⟨nxU⟩

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Neck/OpenImageCompactSide.lean ======

-- ====== begin DifferentialGeometry/Topology/SphereSeparation/ProductEnds.lean ======
section


set_option autoImplicit false
noncomputable section
open Set

namespace DifferentialGeometry.Topology.SphereSeparation

private theorem not_isCompact_closure_of_product_upper_tail_subset
    {A : Type*} [TopologicalSpace A] [Nonempty A] {C : Set (A × ℝ)}
    (R : ℝ) (h : univ ×ˢ Ioi R ⊆ C) : ¬ IsCompact (closure C) := by
  intro hc
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp
    (hc.image continuous_snd).isBounded
  let a : A := Classical.arbitrary A
  let t := max R r + 1
  have ht : (a, t) ∈ C := h ⟨mem_univ _, by change R < t; dsimp [t]; linarith [le_max_left R r]⟩
  have hb := hr (show t ∈ Prod.snd '' closure C from ⟨(a,t), subset_closure ht, rfl⟩)
  have habs : |t| ≤ r := by simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero] using hb
  have htr : r < t := by dsimp [t]; linarith [le_max_right R r]
  exact (not_lt_of_ge ((le_abs_self t).trans habs)) htr

private theorem compact_closure_of_avoiding_product_tails
    {A : Type*} [TopologicalSpace A] [CompactSpace A]
    {C D : Set (A × ℝ)} (hCD : Disjoint C D) (R : ℝ)
    (hlo : univ ×ˢ Iio (-R) ⊆ D) (hhi : univ ×ˢ Ioi R ⊆ D) :
    IsCompact (closure C) := by
  have hsub : C ⊆ univ ×ˢ Icc (-R) R := by
    intro x hx
    refine ⟨mem_univ _, ?_, ?_⟩
    · by_contra h
      exact hCD.le_bot ⟨hx, hlo ⟨mem_univ _, lt_of_not_ge h⟩⟩
    · by_contra h
      exact hCD.le_bot ⟨hx, hhi ⟨mem_univ _, lt_of_not_ge h⟩⟩
  exact (isCompact_univ.prod isCompact_Icc).of_isClosed_subset isClosed_closure
    (closure_minimal hsub (isClosed_univ.prod isClosed_Icc))

theorem ComplementPair.compact_side_or_separates_product_ends
    {A : Type*} [TopologicalSpace A] [CompactSpace A] [ConnectedSpace A]
    {S : Set (A × ℝ)} (p : ComplementPair S) (hS : IsCompact S)
    (hSL : S ⊆ closure p.left) (hSR : S ⊆ closure p.right) :
    Nonempty (SphereSides S) ∨
      ∃ R : ℝ, 0 < R ∧ S ⊆ univ ×ˢ Ioo (-R) R ∧
        ((univ ×ˢ Iio (-R) ⊆ p.left ∧ univ ×ˢ Ioi R ⊆ p.right) ∨
         (univ ×ˢ Iio (-R) ⊆ p.right ∧ univ ×ˢ Ioi R ⊆ p.left)) := by
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp
    (hS.image continuous_snd).isBounded
  let R := max r 0 + 1
  have hR : 0 < R := by dsimp [R]; linarith [le_max_right r 0]
  have hsub : S ⊆ univ ×ˢ Ioo (-R) R := by
    intro x hx
    have hb := hr (mem_image_of_mem Prod.snd hx)
    have habs : |x.2| ≤ r := by simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero] using hb
    have hrR : r < R := by dsimp [R]; linarith [le_max_left r 0]
    exact ⟨mem_univ _, by linarith [neg_abs_le x.2], by linarith [le_abs_self x.2]⟩
  have hlo : univ ×ˢ Iio (-R) ⊆ Sᶜ := by
    intro x hx hs
    exact (not_lt_of_ge (hsub hs).2.1.le) hx.2
  have hhi : univ ×ˢ Ioi R ⊆ Sᶜ := by
    intro x hx hs
    exact (not_lt_of_ge (hsub hs).2.2.le) hx.2
  rcases p.subset_left_or_subset_right
    (isPreconnected_univ.prod isPreconnected_Iio) hlo with hlo | hlo <;>
    rcases p.subset_left_or_subset_right
      (isPreconnected_univ.prod isPreconnected_Ioi) hhi with hhi | hhi
  · exact Or.inl ⟨p.swap.toSphereSides
      (compact_closure_of_avoiding_product_tails p.disjoint.symm R hlo hhi)
      (not_isCompact_closure_of_product_upper_tail_subset R hhi) hSR hSL⟩
  · exact Or.inr ⟨R, hR, hsub, Or.inl ⟨hlo,hhi⟩⟩
  · exact Or.inr ⟨R, hR, hsub, Or.inr ⟨hlo,hhi⟩⟩
  · exact Or.inl ⟨p.toSphereSides
      (compact_closure_of_avoiding_product_tails p.disjoint R hlo hhi)
      (not_isCompact_closure_of_product_upper_tail_subset R hhi) hSL hSR⟩

end DifferentialGeometry.Topology.SphereSeparation
end
end
-- ====== end DifferentialGeometry/Topology/SphereSeparation/ProductEnds.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Contract/HornNeckEssentiality.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.Topology.SphereSeparation

universe u

private theorem positiveHornMap_range
    {D : OneStepIncoming.{u}} {ε Λ : ℝ} (P : TerminalCorePresentation D ε Λ)
    (c : ConnectedComponents D.slab.terminalRegularOpen) (e : P.hornIndex c) :
    range (P.positiveHornMap c e) = P.horn c e '' (univ ×ˢ Ioi (0:ℝ)) := by
  ext x
  constructor
  · rintro ⟨q,rfl⟩
    exact ⟨q.val,q.property,rfl⟩
  · rintro ⟨q,hq,rfl⟩
    exact ⟨⟨q,hq⟩,rfl⟩

theorem exists_horn_normalized_neck_compact_side_exclusion_tolerance :
    ∃ eta : ℝ, 0 < eta ∧
      ∀ {D : OneStepIncoming.{u}} {ε Λ : ℝ} (P : TerminalCorePresentation D ε Λ),
        ε ≤ eta → ∀ (c : ConnectedComponents D.slab.terminalRegularOpen) (e : P.hornIndex c)
          {δ : ℝ} {k : ℕ} (N : NormalizedNeck D.terminal.metric δ k),
          δ ≤ ε → ⌈ε⁻¹⌉₊ ≤ k →
          ∀ S : Set positiveHornDomain,
            P.positiveHornMap c e '' S = range (fun q : Sphere 2 => N.chart ⟨(q,0),by
              have hp := inv_pos.mpr N.delta_pos
              constructor <;> linarith⟩) →
            ¬ Nonempty (SphereSides S) := by
  obtain ⟨eta,heta,hexclude⟩ := exists_spatial_neck_open_image_side_exclusion_tolerance
  refine ⟨min eta (1/12),lt_min heta (by norm_num),?_⟩
  intro D ε Λ P hε c e δ k N hδ hk S hS
  have hsmall : ε < 1/11 := lt_of_le_of_lt (hε.trans (min_le_right _ _)) (by norm_num)
  obtain ⟨nk,_,hmap⟩ := N.exists_spatialNeck hδ hsmall hk
  have hzero (q : Sphere 2) : (q,(0:ℝ)) ∈ neckBuffer δ := by
    have hp := inv_pos.mpr N.delta_pos
    constructor <;> linarith
  have hcenters : range (fun q : Sphere 2 => nk.map (q,0)) =
      range (fun q : Sphere 2 => N.chart ⟨(q,0),hzero q⟩) := by
    congr 1
    funext q
    exact hmap ⟨(q,0),hzero q⟩
  let : ConnectedSpace (Sphere 2) := isConnected_iff_connectedSpace.mp
    (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp [ThreeSpace]))
      (0 : ThreeSpace) (by norm_num : (0 : ℝ) ≤ 1))
  let : ConnectedSpace positiveHornDomain :=
    Subtype.connectedSpace (isConnected_univ.prod isConnected_Ioi)
  have hf : _root_.Topology.IsOpenEmbedding (P.positiveHornMap c e) :=
    .of_continuous_injective_isOpenMap (P.horn_interior_embedding c e).contMDiff.continuous
      (P.horn_interior_embedding c e).isEmbedding.injective (P.positiveHornMap_local c e).isOpenMap
  have hall : ∀ x ∈ range (P.positiveHornMap c e), Nonempty (SpatialNeck D.terminal.metric ε x) := by
    intro x hx
    have hxpos : x ∈ P.horn c e '' (univ ×ˢ Ioi (0:ℝ)) := positiveHornMap_range P c e ▸ hx
    have hin : x ∈ interior (range (fun q : HalfNeckCylinder => P.horn c e q.val)) := by
      apply (P.isOpen_positive_horn c e).subset_interior_iff.mpr ?_ hxpos
      rintro y ⟨q,hq,rfl⟩
      exact ⟨⟨q,hq.2.le⟩,rfl⟩
    obtain ⟨δ',k',N',hc,hδ',hk'⟩ := P.horn_spatial_neck c e x hin
    obtain ⟨nx,_,_⟩ := N'.exists_spatialNeck hδ' hsmall
      ((Nat.ceil_le_floor_add_one ε⁻¹).trans hk')
    exact hc ▸ ⟨nx⟩
  have hpc : N.center ∈ range (P.positiveHornMap c e) := by
    apply image_subset_range (P.positiveHornMap c e) S
    rw [hS,← hcenters]
    exact ⟨nk.center,nk.center_eq⟩
  have hrange := (isConnected_range hf.continuous).isPreconnected.subset_connectedComponent hpc
  have hnc : ¬ IsCompact (connectedComponent N.center) := by
    intro hc
    apply P.not_isCompact_closure_positive_horn c e
    rw [← positiveHornMap_range P c e]
    exact hc.of_isClosed_subset isClosed_closure (closure_minimal hrange isClosed_connectedComponent)
  exact hexclude ε (hε.trans (min_le_left _ _)) positiveHornDomain D.slab.terminalRegularOpen
    D.terminal.metric N.center nk (P.positiveHornMap c e) hf hall hnc S (hS.trans hcenters.symm)

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

end

set_option autoImplicit false
noncomputable section
open Set Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

open DifferentialGeometry.Topology.SphereSeparation
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

private def hornLineHomeomorph : NeckCylinder ≃ₜ positiveHornDomain where
  toFun q := ⟨(q.1,Real.exp q.2),mem_univ _,Real.exp_pos _⟩
  invFun q := (q.val.1,Real.log q.val.2)
  left_inv q := by simp only [Real.log_exp]
  right_inv q := by apply Subtype.ext; simp only [Real.exp_log q.property.2]
  continuous_toFun := (continuous_fst.prodMk (Real.continuous_exp.comp continuous_snd)).subtype_mk _
  continuous_invFun := (continuous_fst.comp continuous_subtype_val).prodMk
    ((continuous_snd.comp continuous_subtype_val).log (fun q => ne_of_gt q.property.2))

private def neckLineHomeomorph (δ : ℝ) (hδ : 0 < δ) : NeckCylinder ≃ₜ neckCentralOpen δ :=
  (bicollarLineHomeomorph δ⁻¹ (inv_pos.mpr hδ)).trans
    (Homeomorph.setCongr (s := {q : NeckCylinder | -δ⁻¹ < q.2 ∧ q.2 < δ⁻¹})
      (t := (neckCentralOpen δ : Set NeckCylinder)) (by ext q; simp only [neckCentralOpen,
      TopologicalSpace.Opens.coe_mk, mem_prod, mem_univ, true_and, mem_Ioo]; rfl))

private theorem neckLineHomeomorph_center (δ : ℝ) (hδ : 0 < δ) (q : Sphere 2) :
    (neckLineHomeomorph δ hδ (q,0)).val = (q,0) :=
  bicollarLineHomeomorph_center δ⁻¹ (inv_pos.mpr hδ) q

universe u

theorem exists_horn_neck_end_separation_tolerance :
    ∃ eta : ℝ, 0 < eta ∧
      ∀ {D : OneStepIncoming.{u}} {ε Λ : ℝ} (P : TerminalCorePresentation D ε Λ),
        ε ≤ eta → ∀ (c : ConnectedComponents D.slab.terminalRegularOpen) (e : P.hornIndex c)
          {δ : ℝ} {k : ℕ} (N : NormalizedNeck D.terminal.metric δ k),
          δ ≤ ε → ⌈ε⁻¹⌉₊ ≤ k →
          ∀ Θ : neckCentralOpen δ → positiveHornDomain,
            IsSmoothEmbedding NeckCylinderModel NeckCylinderModel ∞ Θ →
            (∀ z, P.horn c e (Θ z).val =
              N.chart (TopologicalSpace.Opens.inclusion (neckCentralOpen_le_buffer δ) z)) →
            ∃ (p : ComplementPair (range (fun q : Sphere 2 => Θ ⟨(q,0),mem_univ _,
                neg_lt_zero.mpr (inv_pos.mpr N.delta_pos),inv_pos.mpr N.delta_pos⟩)))
              (R : ℝ), 0 < R ∧
              (frontier p.left = range (fun q : Sphere 2 => Θ ⟨(q,0),mem_univ _,
                neg_lt_zero.mpr (inv_pos.mpr N.delta_pos),inv_pos.mpr N.delta_pos⟩)) ∧
              (frontier p.right = range (fun q : Sphere 2 => Θ ⟨(q,0),mem_univ _,
                neg_lt_zero.mpr (inv_pos.mpr N.delta_pos),inv_pos.mpr N.delta_pos⟩)) ∧
              (closure p.left = p.left ∪ range (fun q : Sphere 2 => Θ ⟨(q,0),mem_univ _,
                neg_lt_zero.mpr (inv_pos.mpr N.delta_pos),inv_pos.mpr N.delta_pos⟩)) ∧
              (closure p.right = p.right ∪ range (fun q : Sphere 2 => Θ ⟨(q,0),mem_univ _,
                neg_lt_zero.mpr (inv_pos.mpr N.delta_pos),inv_pos.mpr N.delta_pos⟩)) ∧
              IsCompact (closure ((Subtype.val : positiveHornDomain → NeckCylinder) '' p.left)) ∧
              (∀ a : ℝ, 0 < a → IsCompact
                (closure p.left ∩ {q : positiveHornDomain | a ≤ q.val.2})) ∧
              (∀ q : positiveHornDomain, q.val.2 < Real.exp (-R) → q ∈ p.left) ∧
              (∀ q : positiveHornDomain, Real.exp R < q.val.2 → q ∈ p.right) ∧
              (∀ q : Sphere 2, Real.exp (-R) <
                (Θ ⟨(q,0),mem_univ _,neg_lt_zero.mpr (inv_pos.mpr N.delta_pos),
                  inv_pos.mpr N.delta_pos⟩).val.2 ∧
                (Θ ⟨(q,0),mem_univ _,neg_lt_zero.mpr (inv_pos.mpr N.delta_pos),
                  inv_pos.mpr N.delta_pos⟩).val.2 < Real.exp R) := by
  obtain ⟨eta,heta,hexclude⟩ := exists_horn_normalized_neck_compact_side_exclusion_tolerance
  refine ⟨eta,heta,?_⟩
  intro D ε Λ P hε c e δ k N hδ hk Θ hΘ hmap
  let H := hornLineHomeomorph
  let B := neckLineHomeomorph δ N.delta_pos
  let φ : NeckCylinder → NeckCylinder := H.symm ∘ Θ ∘ B
  have hΘopen : _root_.Topology.IsOpenEmbedding Θ :=
    ⟨hΘ.isEmbedding, Manifold.isOpen_range_of_isSmoothEmbedding (by rfl) hΘ⟩
  have hφ : _root_.Topology.IsOpenEmbedding φ :=
    H.symm.isOpenEmbedding.comp (hΘopen.comp B.isOpenEmbedding)
  let : SimplyConnectedSpace NeckCylinder := DifferentialGeometry.Topology.simplyConnectedSpace_sphereTwo_prod_real
  let : LocallyPathConnectedSpace (Sphere 2) := ChartedSpace.locallyPathConnectedSpace
    (EuclideanSpace ℝ (Fin 2)) (Sphere 2)
  let : ConnectedSpace (Sphere 2) := isConnected_iff_connectedSpace.mp
    (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp [ThreeSpace]))
      (0 : ThreeSpace) (by norm_num : (0 : ℝ) ≤ 1))
  obtain ⟨L,U,hL,hU,hLop,hUop,hLU,hcover,_,_,hLcl,hUcl,_,_,_⟩ :=
    bicollar_complement_components φ hφ
  let T := range (fun q : Sphere 2 => φ (q,0))
  let p : ComplementPair T := ⟨L,U,hLop,hUop,hL,hU,hLU,hcover⟩
  have hTc : IsCompact T := isCompact_range (hφ.continuous.comp (continuous_id.prodMk continuous_const))
  have hTL : T ⊆ closure p.left := by rw [show p.left = L from rfl,hLcl]; exact subset_union_right
  have hTU : T ⊆ closure p.right := by rw [show p.right = U from rfl,hUcl]; exact subset_union_right
  let S := range (fun q : Sphere 2 => Θ ⟨(q,0),mem_univ _,
    neg_lt_zero.mpr (inv_pos.mpr N.delta_pos),inv_pos.mpr N.delta_pos⟩)
  have hHT : H '' T = S := by
    rw [← range_comp]
    congr 1
    funext q
    change H (H.symm (Θ (B (q,0)))) = _
    rw [H.apply_symm_apply]
    congr 1
    apply Subtype.ext
    exact neckLineHomeomorph_center δ N.delta_pos q
  have hS : P.positiveHornMap c e '' S = range (fun q : Sphere 2 => N.chart ⟨(q,0),by
      have hp := inv_pos.mpr N.delta_pos
      constructor <;> linarith⟩) := by
    rw [← range_comp]
    congr 1
    funext q
    exact hmap ⟨(q,0),mem_univ _,neg_lt_zero.mpr (inv_pos.mpr N.delta_pos),inv_pos.mpr N.delta_pos⟩
  have hnot : ¬ Nonempty (SphereSides T) := by
    rintro ⟨d⟩
    exact hexclude P hε c e N hδ hk S hS ⟨hHT ▸ d.image H⟩
  obtain ⟨R,hR,hband,htails⟩ := (p.compact_side_or_separates_product_ends hTc hTL hTU).resolve_left hnot
  have orient : ∃ p' : ComplementPair T,
      (univ ×ˢ Iio (-R) ⊆ p'.left ∧ univ ×ˢ Ioi R ⊆ p'.right) ∧
        T ⊆ closure p'.left ∧ T ⊆ closure p'.right := by
    rcases htails with h | h
    · exact ⟨p,h,hTL,hTU⟩
    · exact ⟨p.swap,h,hTU,hTL⟩
  obtain ⟨p',⟨hlo,hhi⟩,hTleft,hTright⟩ := orient
  let d : ComplementPair S := {
    left := H '' p'.left
    right := H '' p'.right
    isOpen_left := H.isOpenMap _ p'.isOpen_left
    isOpen_right := H.isOpenMap _ p'.isOpen_right
    isConnected_left := H.isConnected_image.mpr p'.isConnected_left
    isConnected_right := H.isConnected_image.mpr p'.isConnected_right
    disjoint := Set.disjoint_image_of_injective H.injective p'.disjoint
    union_eq_compl := by rw [← image_union,p'.union_eq_compl,H.image_compl,hHT] }
  have hSl : S ⊆ closure d.left := by
    change S ⊆ closure (H '' p'.left)
    rw [← hHT,← H.image_closure]
    exact image_mono hTleft
  have hSr : S ⊆ closure d.right := by
    change S ⊆ closure (H '' p'.right)
    rw [← hHT,← H.image_closure]
    exact image_mono hTright
  have hlo' : ∀ q : positiveHornDomain, q.val.2 < Real.exp (-R) → q ∈ d.left := by
    intro q hq
    refine ⟨H.symm q,hlo ⟨mem_univ _,?_⟩,H.apply_symm_apply q⟩
    change Real.log q.val.2 < -R
    rw [← Real.exp_lt_exp,Real.exp_log q.property.2]
    exact hq
  have hhi' : ∀ q : positiveHornDomain, Real.exp R < q.val.2 → q ∈ d.right := by
    intro q hq
    refine ⟨H.symm q,hhi ⟨mem_univ _,?_⟩,H.apply_symm_apply q⟩
    change R < Real.log q.val.2
    rw [← Real.exp_lt_exp,Real.exp_log q.property.2]
    exact hq
  have hfullcompact : IsCompact (closure ((Subtype.val : positiveHornDomain → NeckCylinder) '' d.left)) := by
    have hbound : (Subtype.val : positiveHornDomain → NeckCylinder) '' d.left ⊆
        univ ×ˢ Icc (0:ℝ) (Real.exp R) := by
      rintro q ⟨z,hz,rfl⟩
      refine ⟨mem_univ _,z.property.2.le,?_⟩
      by_contra hn
      exact d.disjoint.le_bot ⟨hz,hhi' z (lt_of_not_ge hn)⟩
    exact (isCompact_univ.prod isCompact_Icc).of_isClosed_subset isClosed_closure
      (closure_minimal hbound (isClosed_univ.prod isClosed_Icc))
  have hcompact : ∀ a : ℝ, 0 < a → IsCompact
      (closure d.left ∩ {q : positiveHornDomain | a ≤ q.val.2}) := by
    intro a ha
    have hbound : closure d.left ∩ {q : positiveHornDomain | a ≤ q.val.2} ⊆
        H '' (univ ×ˢ Icc (Real.log a) R) := by
      intro q hq
      refine ⟨H.symm q,⟨mem_univ _,?_,?_⟩,H.apply_symm_apply q⟩
      · change Real.log a ≤ Real.log q.val.2
        exact Real.log_le_log ha hq.2
      · change Real.log q.val.2 ≤ R
        by_contra hn
        have hqr : Real.exp R < q.val.2 := by
          simpa only [Real.exp_log q.property.2] using Real.exp_lt_exp.mpr (lt_of_not_ge hn)
        exact (d.disjoint.closure_left d.isOpen_right).le_bot ⟨hq.1,hhi' q hqr⟩
    exact ((isCompact_univ.prod isCompact_Icc).image H.continuous).of_isClosed_subset
      (isClosed_closure.inter (isClosed_le continuous_const continuous_subtype_val.snd)) hbound
  refine ⟨d,R,hR,d.frontier_left_eq hSl,d.frontier_right_eq hSr,
    d.closure_left_eq hSl,d.closure_right_eq hSr,hfullcompact,hcompact,hlo',hhi',?_⟩
  · intro q
    have h := (hband ⟨q,rfl⟩).2
    have heq : φ (q,0) = H.symm (Θ ⟨(q,0),mem_univ _,
        neg_lt_zero.mpr (inv_pos.mpr N.delta_pos),inv_pos.mpr N.delta_pos⟩) := by
      change H.symm (Θ (B (q,0))) = _
      congr 2
      apply Subtype.ext
      exact neckLineHomeomorph_center δ N.delta_pos q
    change -R < (φ (q,0)).2 ∧ (φ (q,0)).2 < R at h
    rw [heq] at h
    change -R < Real.log _ ∧ Real.log _ < R at h
    constructor
    · simpa only [Real.exp_log (Θ _).property.2] using Real.exp_lt_exp.mpr h.1
    · simpa only [Real.exp_log (Θ _).property.2] using Real.exp_lt_exp.mpr h.2


theorem exists_deep_horn_neck_end_separation_tolerance :
    ∃ eta : ℝ, 0 < eta ∧
      ∀ {D : OneStepIncoming.{u}} {ε Λ : ℝ} (P : TerminalCorePresentation D ε Λ),
        ε ≤ eta → ∀ (c : ConnectedComponents D.slab.terminalRegularOpen) (_ : c ∈ P.component)
          (e : P.hornIndex c) (r : ℝ),
          ∃ Q : ℝ, 0 < Q ∧ ∀ {δ : ℝ} {k : ℕ} (N : NormalizedNeck D.terminal.metric δ k),
            δ ≤ ε → ⌊ε⁻¹⌋₊ + 1 ≤ k → N.center ∈ TerminalCorePresentation.hornHalfRange P c e → Q < N.scale →
            ∃ Θ : neckCentralOpen δ → positiveHornDomain,
              IsSmoothEmbedding NeckCylinderModel NeckCylinderModel ∞ Θ ∧
              (∀ z, P.horn c e (Θ z).val =
                N.chart (TopologicalSpace.Opens.inclusion (neckCentralOpen_le_buffer δ) z)) ∧
              (∀ z, r < (Θ z).val.2) ∧
              ∃ (p : ComplementPair (range (fun q : Sphere 2 => Θ ⟨(q,0),mem_univ _,
                  neg_lt_zero.mpr (inv_pos.mpr N.delta_pos),inv_pos.mpr N.delta_pos⟩)))
                (R : ℝ), 0 < R ∧
              (frontier p.left = range (fun q : Sphere 2 => Θ ⟨(q,0),mem_univ _,
                neg_lt_zero.mpr (inv_pos.mpr N.delta_pos),inv_pos.mpr N.delta_pos⟩)) ∧
              (frontier p.right = range (fun q : Sphere 2 => Θ ⟨(q,0),mem_univ _,
                neg_lt_zero.mpr (inv_pos.mpr N.delta_pos),inv_pos.mpr N.delta_pos⟩)) ∧
              (closure p.left = p.left ∪ range (fun q : Sphere 2 => Θ ⟨(q,0),mem_univ _,
                neg_lt_zero.mpr (inv_pos.mpr N.delta_pos),inv_pos.mpr N.delta_pos⟩)) ∧
              (closure p.right = p.right ∪ range (fun q : Sphere 2 => Θ ⟨(q,0),mem_univ _,
                neg_lt_zero.mpr (inv_pos.mpr N.delta_pos),inv_pos.mpr N.delta_pos⟩)) ∧
              IsCompact (closure ((Subtype.val : positiveHornDomain → NeckCylinder) '' p.left)) ∧
              (∀ a : ℝ, 0 < a → IsCompact
                (closure p.left ∩ {q : positiveHornDomain | a ≤ q.val.2})) ∧
                (∀ q : positiveHornDomain, q.val.2 < Real.exp (-R) → q ∈ p.left) ∧
                (∀ q : positiveHornDomain, Real.exp R < q.val.2 → q ∈ p.right) ∧
                (∀ q : Sphere 2, Real.exp (-R) <
                  (Θ ⟨(q,0),mem_univ _,neg_lt_zero.mpr (inv_pos.mpr N.delta_pos),
                    inv_pos.mpr N.delta_pos⟩).val.2 ∧
                  (Θ ⟨(q,0),mem_univ _,neg_lt_zero.mpr (inv_pos.mpr N.delta_pos),
                    inv_pos.mpr N.delta_pos⟩).val.2 < Real.exp R) := by
  obtain ⟨eta,heta,hseparate⟩ := exists_horn_neck_end_separation_tolerance
  refine ⟨min eta (1/8646),lt_min heta (by norm_num),?_⟩
  intro D ε Λ P hε c hc e r
  obtain ⟨Q,hQ,hcoords⟩ := P.exists_scale_threshold_neck_coordinates_beyond_depth c hc e r
  refine ⟨Q,hQ,?_⟩
  intro δ k N hδ hk hcenter hscale
  have hεsmall : ε ≤ 1/8646 := hε.trans (min_le_right _ _)
  have hεpos : 0 < ε := N.delta_pos.trans_le hδ
  have hlarge : (1:ℝ) ≤ ε⁻¹ := (le_inv_comm₀ (by norm_num) hεpos).mpr (by linarith)
  have hfloor : 1 ≤ ⌊ε⁻¹⌋₊ := (Nat.le_floor_iff (by positivity)).mpr (by exact_mod_cast hlarge)
  have hk2 : 2 ≤ k := by omega
  obtain ⟨Θ,hΘ,hmap,hdepth⟩ := hcoords N hk2 (hδ.trans hεsmall) hcenter hscale
  obtain ⟨p,R,hR,hfrontl,hfrontr,hcll,hclr,hfullcompact,hcompact,hlo,hhi,hband⟩ := hseparate P (hε.trans (min_le_left _ _)) c e N hδ
    ((Nat.ceil_le_floor_add_one ε⁻¹).trans hk) Θ hΘ hmap
  exact ⟨Θ,hΘ,hmap,hdepth,p,R,hR,hfrontl,hfrontr,hcll,hclr,hfullcompact,hcompact,hlo,hhi,hband⟩

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Contract/HornNeckEssentiality.lean ======
