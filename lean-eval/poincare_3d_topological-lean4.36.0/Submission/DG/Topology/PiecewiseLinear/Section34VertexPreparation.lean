-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/Section34AnnularGenerators.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34SplitDiskNeighborhoods.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34LocalMargins.lean, DifferentialGeometry/Topology/PiecewiseLinear/PLCellOnStabilityScales.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34ChartLocalEnlargements.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34PiercingCircleNeighborhoods.lean, DifferentialGeometry/Topology/PiecewiseLinear/DisjointSupportedPLEmbeddings.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34VertexEdgePasting.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34PiercedVertexCells.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34VertexPreparation.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.Section34Frame
import Submission.DG.Topology.PiecewiseLinear.AnnularChainRimTransfer
import Submission.DG.Topology.Homotopy.ConvexProduct
import Submission.DG.Topology.PiecewiseLinear.LocallyFiniteSplittingDisks
import Submission.DG.Topology.PiecewiseLinear.Section34VertexCellIntersections
import Mathlib.Topology.MetricSpace.Thickening
import Submission.DG.Topology.PiecewiseLinear.IsAnnulusOnCompact
import Submission.DG.Topology.PiecewiseLinear.PLCellOnStability
import Mathlib.Geometry.Manifold.Metrizable
import Submission.DG.Topology.PiecewiseLinear.PLCellEnlargement
import Submission.DG.Topology.PiecewiseLinear.Section34GraphCoveringEdgeCells
import Submission.DG.Topology.PiecewiseLinear.PLCellOnBoundary
import Submission.DG.Topology.PiecewiseLinear.CompactEmbeddingApproximation
import Submission.DG.Topology.PiecewiseLinear.PLCellOnPolyhedralBall
import Submission.DG.Topology.PiecewiseLinear.LocallyFiniteLocalModel
import Submission.DG.Topology.PiecewiseLinear.Section34SeparationMargins
import Submission.DG.Topology.PiecewiseLinear.Section34MarkedNestedAnnuli

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34AnnularGenerators.lean ======
section


open Set Topology
open scoped ContinuousMap

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsLocallyFiniteRegularNeighborhoodOf.carriesFundamentalGroupOnto
    {n : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] {N J U : Set X}
    (hN : IsLocallyFiniteRegularNeighborhoodOf (n := n) N J U) :
    CarriesFundamentalGroupOnto J N := by
  have hJN : J ⊆ N := subset_interior_iff_mem_nhdsSet.mpr hN.mem_nhdsSet |>.trans
    interior_subset
  let r := hN.strongDeformationRetract
  let e : J ≃ₜ {x : N | (x : X) ∈ J} :=
    { toFun := fun x => ⟨⟨x, hJN x.2⟩, x.2⟩
      invFun := fun x => ⟨x.1.1, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let H : N ≃ₕ J := r.toHomotopyEquiv.trans e.symm.toHomotopyEquiv
  refine ⟨hJN, fun hsub b => ?_⟩
  apply (bijective_fundamentalGroup_map_of_homotopyEquiv_leftInverse H
    (⟨inclusion hsub, continuous_inclusion hsub⟩ : C(J, N)) ?_ b).2
  intro x
  apply Subtype.ext
  change ((r.retraction (inclusion hsub x) : N) : X) = (x : X)
  exact congrArg Subtype.val (r.retraction_eq (x := inclusion hsub x) x.2)

private theorem annulus_level_carries_of_core
    {X : Type*} [TopologicalSpace X] {A J T : Set X}
    (φ : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × Icc (0 : ℝ) 1) ≃ₜ A)
    (hJT : CarriesFundamentalGroupOnto J T) (hJ : J.Nonempty)
    (hJA : J ⊆ A) (hAT : A ⊆ T) (t : Icc (0 : ℝ) 1) :
    CarriesFundamentalGroupOnto (range fun x => ((φ (x, t) : A) : X)) T := by
  let C := Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [← Module.finrank_eq_rank']
    norm_num
  have : PathConnectedSpace C := isPathConnected_iff_pathConnectedSpace.mp
    (isPathConnected_sphere hrank 0 zero_le_one)
  have : PathConnectedSpace (Icc (0 : ℝ) 1) :=
    isPathConnected_iff_pathConnectedSpace.mp
      ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, by norm_num⟩)
  have : PathConnectedSpace A := φ.surjective.pathConnectedSpace φ.continuous
  let a : C(J, A) := ⟨inclusion hJA, continuous_inclusion hJA⟩
  let f : C(A, T) := ⟨inclusion hAT, continuous_inclusion hAT⟩
  let g : C(C, A) := ⟨fun x => φ (x, t),
    φ.continuous.comp (continuous_id.prodMk continuous_const)⟩
  let H : A ≃ₕ C := φ.symm.toHomotopyEquiv.trans
    (DifferentialGeometry.HomotopyEquiv.productConvex C (convex_Icc 0 1) t)
  have hleft : Function.LeftInverse H g := fun x => congrArg Prod.fst (φ.symm_apply_apply _)
  obtain ⟨j, hj⟩ := hJ
  have hfa : Function.Surjective (FundamentalGroup.map (f.comp a) ⟨j, hj⟩) :=
    hJT.2 (hJA.trans hAT) ⟨j, hj⟩
  let E := range fun x => ((φ (x, t) : A) : X)
  have hET : E ⊆ T := by
    rintro x ⟨y, rfl⟩
    exact hAT (φ (y, t)).2
  let k : C(C, E) := ⟨fun x => ⟨φ (x, t), x, rfl⟩,
    (continuous_subtype_val.comp g.continuous).subtype_mk _⟩
  refine ⟨hET, ?_⟩
  rintro hsub ⟨b, y, rfl⟩ γ
  have hg := (bijective_fundamentalGroup_map_of_homotopyEquiv_leftInverse H g hleft y).2
  obtain ⟨ℓ, hℓ⟩ := surjective_fundamentalGroup_map_comp_of_surjective_comp
    a g f ⟨j, hj⟩ y hfa hg γ
  refine ⟨FundamentalGroup.map k y ℓ, ?_⟩
  rw [← hℓ]
  exact (DFunLike.congr_fun (fundamentalGroup_map_continuousMap_comp k
    (⟨inclusion hsub, continuous_inclusion hsub⟩ : C(E, T)) y) ℓ).symm

theorem IsAnnulusOn.boundaries_carry_of_core
    {X : Type*} [TopologicalSpace X] {A A₀ A₁ J T : Set X}
    (hann : IsAnnulusOn A A₀ A₁) (hJT : CarriesFundamentalGroupOnto J T)
    (hJ : J.Nonempty) (hJA : J ⊆ A) (hAT : A ⊆ T) :
    CarriesFundamentalGroupOnto A₀ T ∧ CarriesFundamentalGroupOnto A₁ T := by
  obtain ⟨φ, h₀, h₁⟩ := hann
  have heq (t : Icc (0 : ℝ) 1) :
      Subtype.val '' (φ '' {p | (p.2 : ℝ) = t}) =
        range (fun x => ((φ (x, t) : A) : X)) := by
    ext x
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      have ht : p.2 = t := Subtype.ext hp
      exact ⟨p.1, by rw [← ht]⟩
    · rintro ⟨y, rfl⟩
      exact ⟨φ (y, t), ⟨(y, t), rfl, rfl⟩, rfl⟩
  rw [h₀, h₁, heq ⟨0, by norm_num⟩, heq ⟨1, by norm_num⟩]
  exact ⟨annulus_level_carries_of_core φ hJT hJ hJA hAT _,
    annulus_level_carries_of_core φ hJT hJ hJA hAT _⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34AnnularGenerators.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34SplitDiskNeighborhoods.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]
  {M₁ : Type u} [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
  {U : Set M₁} {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {src srcBd : Section34CutLabelOf 𝒦 𝒦' → Set M₁}

theorem section34_splitDisks_pairwise_disjoint
    (hframe : Section34CutFrame U 𝒦 𝒦' src srcBd) :
    Pairwise fun e d : Section34EdgeIndex 𝒦 𝒦' =>
      Disjoint (src (.splitDisk e)) (src (.splitDisk d)) := by
  obtain ⟨ends, hends⟩ := exists_section34_edge_ends hframe
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hinc, -⟩ :=
    hframe
  intro e d hed
  apply Set.disjoint_left.mpr
  intro x hxe hxd
  have hxab := (hends e).2.2.subset hxe
  have ha := hinc (ends e).1 d ⟨x, hxab.1, hxd⟩
  have hb := hinc (ends e).2 d ⟨x, hxab.2, hxd⟩
  have hesub : e.1 ⊆ d.1 := by
    intro z hz
    have hz' : z ∈ ((ends e).1.1 : Set Ea) ∪ ((ends e).2.1 : Set Ea) :=
      (hends e).2.1 ▸ hz
    exact hz'.elim (fun h => ha h) (fun h => hb h)
  apply hed
  apply Subtype.ext
  exact Finset.eq_of_subset_of_card_le hesub (by rw [e.2.2.1, d.2.2.1])

theorem exists_section34_splitDisk_neighborhoods [T2Space M₁]
    {M₂ : Type*} [MetricSpace M₂] {h : M₁ → M₂}
    (hU : IsOpen U) (hh : IsEmbedding (U.domRestrict h))
    (hframe : Section34CutFrame U 𝒦 𝒦' src srcBd) :
    ∃ O : Section34EdgeIndex 𝒦 𝒦' → Set M₁,
      (∀ e, IsOpen (O e)) ∧
      (∀ e, src (.splitDisk e) ⊆ O e) ∧
      (∀ e, O e ⊆ U) ∧
      (LocallyFinite fun e => {x : U | (x : M₁) ∈ O e}) ∧
      Pairwise fun e d => Disjoint (O e) (O d) := by
  have : TopologicalSpace.MetrizableSpace U := hh.metrizableSpace
  let : MetricSpace U := TopologicalSpace.metrizableSpaceMetric U
  have hdis := section34_splitDisks_pairwise_disjoint hframe
  obtain ⟨-, -, -, hcell, -, -, -, hLF, hcover, -⟩ := hframe
  have hsrcU : ∀ l, src l ⊆ U := fun l => (subset_iUnion src l).trans hcover.subset
  let F : Section34CutLabelOf 𝒦 𝒦' → Set U := fun l =>
    (Subtype.val : U → M₁) ⁻¹' src l
  have hFlf : LocallyFinite F := by
    intro x
    obtain ⟨V, hV, hfin⟩ := hLF x x.2
    refine ⟨Subtype.val ⁻¹' V, continuous_subtype_val.continuousAt hV, hfin.subset ?_⟩
    rintro l ⟨y, hyl, hyV⟩
    exact ⟨y, hyl, hyV⟩
  let D : Section34EdgeIndex 𝒦 𝒦' → Set U := fun e => F (.splitDisk e)
  have hDlf : LocallyFinite D :=
    hFlf.comp_injective (fun _ _ heq => Section34Label.splitDisk.inj heq)
  have hDclosed (e) : IsClosed (D e) :=
    (hcell (.splitDisk e)).isCompact.isClosed.preimage continuous_subtype_val
  have hDdis : Pairwise fun e d => Disjoint (D e) (D d) :=
    fun e d hed => (hdis hed).preimage Subtype.val
  obtain ⟨V, hVo, hDV, -, hVlf, hVdis⟩ :=
    DifferentialGeometry.Topology.exists_locallyFinite_pairwise_disjoint_open_supersets
      D hDclosed hDlf hDdis isOpen_univ (fun _ => subset_univ _)
  refine ⟨fun e => Subtype.val '' V e, fun e => hU.isOpenMap_subtype_val _ (hVo e),
    ?_, ?_, ?_, ?_⟩
  · intro e x hx
    exact ⟨⟨x, hsrcU _ hx⟩, hDV e hx, rfl⟩
  · rintro e x ⟨y, -, rfl⟩
    exact y.2
  · change LocallyFinite fun e => Subtype.val ⁻¹' (Subtype.val '' V e)
    simpa only [preimage_image_eq _ Subtype.val_injective] using hVlf
  · intro e d hed
    exact (Set.disjoint_image_iff Subtype.val_injective).mpr (hVdis hed)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34SplitDiskNeighborhoods.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34LocalMargins.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

private theorem exists_image_separation_radius {X Y : Type*} [TopologicalSpace X]
    [MetricSpace Y] {U A B : Set X} {h : X → Y}
    (hh : Topology.IsEmbedding (U.domRestrict h)) (hA : IsCompact A) (hB : IsCompact B)
    (hAU : A ⊆ U) (hBU : B ⊆ U) (hd : Disjoint A B) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ A, ∀ y ∈ B, r < dist (h x) (h y) := by
  have hc : ContinuousOn h U := continuousOn_iff_continuous_domRestrict.mpr hh.continuous
  have hi : InjOn h U := fun x hx y hy hxy =>
    congrArg Subtype.val (@hh.injective ⟨x, hx⟩ ⟨y, hy⟩ hxy)
  have hdisj : Disjoint (h '' A) (h '' B) := by
    refine Set.disjoint_left.mpr ?_
    rintro z ⟨x, hx, hxz⟩ ⟨y, hy, hyz⟩
    have hxy := hi (hAU hx) (hBU hy) (hxz.trans hyz.symm)
    exact Set.disjoint_left.mp hd hx (hxy.symm ▸ hy)
  obtain ⟨r, hr, hdist⟩ := Metric.exists_pos_forall_lt_edist
    (hA.image_of_continuousOn (hc.mono hAU))
    (hB.image_of_continuousOn (hc.mono hBU)).isClosed hdisj
  refine ⟨r, by exact_mod_cast hr, fun x hx y hy => ?_⟩
  have hd := hdist (h x) (mem_image_of_mem h hx) (h y) (mem_image_of_mem h hy)
  rw [edist_dist, ← ENNReal.ofReal_coe_nnreal] at hd
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg r.coe_nonneg).mp hd

private theorem isCompact_of_solid_torus {X : Type*} [TopologicalSpace X]
    {S : Set X} (hS : IsTopologicalSolidTorus S) : IsCompact S := by
  obtain ⟨φ⟩ := hS
  have : CompactSpace S := φ.symm.compactSpace
  exact isCompact_iff_compactSpace.mpr inferInstance

universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [T2Space M₁]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁] [MetricSpace M₂]
  {U : Set M₁} {h : M₁ → M₂} {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {Q : Section34VertexIndex 𝒦 𝒦' → Set M₂}
  {Cp CpBd Cc CcBd : Section34VertexIndex 𝒦 𝒦' → Set M₁}
  {ends : Section34EdgeIndex 𝒦 𝒦' →
    Section34VertexIndex 𝒦 𝒦' × Section34VertexIndex 𝒦 𝒦'}
  {Sn Tn Aa Ab₀ Ab₁ Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ : Section34EdgeIndex 𝒦 𝒦' → Set M₁}

theorem exists_section34_local_margins
    (hh : Topology.IsEmbedding (U.domRestrict h))
    (hcc : ∀ w, IsPLCellOn 3 (Cc w) (CcBd w))
    (hcp : ∀ w, IsPLCellOn 3 (Cp w) (CpBd w)) (hCcU : ∀ w, Cc w ⊆ U)
    (hCpCc : ∀ w, Cp w ⊆ interior (Cc w))
    (hvertex : ∀ w, simplexBody 𝒦' w.1 ⊆ interior (Cp w))
    (hQ : ∀ w, h '' Cc w ⊆ interior (Q w))
    (hSn : ∀ e, IsTopologicalSolidTorus (Sn e))
    (hTn : ∀ e, IsTopologicalSolidTorus (Tn e))
    (hTS : ∀ e, Tn e ⊆ interior (Sn e))
    (hincident : ∀ e w, w = (ends e).1 ∨ w = (ends e).2 → Sn e ⊆ Cc w)
    (haa : ∀ e, Aa e = CpBd (ends e).1 ∩ Tn e ∧ IsAnnulusOn (Aa e) (Ab₀ e) (Ab₁ e))
    (hbb : ∀ e, Bb e ⊆ CpBd (ends e).2 ∧ IsAnnulusOn (Bb e) (Bb₀ e) (Bb₁ e))
    (htb : ∀ e, Tn e ∩ CpBd (ends e).2 ⊆ Bb e \ (Bb₀ e ∪ Bb₁ e))
    (hbs : ∀ e, Bb e ⊆ interior (Sn e) ∧ Bb₀ e ∪ Bb₁ e ⊆ Sn e \ Tn e)
    (hbc : ∀ e, IsAnnulusOn (Bc e) (Bc₀ e) (Bc₁ e) ∧
      Bc e ⊆ Bb e ∩ interior (Tn e))
    (hcircle : ∀ e, CpBd (ends e).1 ∩ CpBd (ends e).2 ⊆ Bc e \ (Bc₀ e ∪ Bc₁ e))
    (hab : ∀ e, Ab₀ e ⊆ interior (Cp (ends e).2) ∧ Ab₁ e ∩ Cp (ends e).2 = ∅) :
    ∃ (cap : Section34VertexIndex 𝒦 𝒦' → ℝ)
      (margin : Section34EdgeIndex 𝒦 𝒦' → ℝ),
      (∀ w, 0 < cap w) ∧ (∀ e, 0 < margin e) ∧
      (∀ w, ∀ x ∈ Cc w, Metric.ball (h x) (cap w) ⊆ interior (Q w)) ∧
      (∀ e, ∀ x ∈ Sn e, Metric.ball (h x) (margin e) ⊆
        interior (Q (ends e).1) ∩ interior (Q (ends e).2)) ∧
      (∀ w, ∀ x ∈ CcBd w, ∀ y ∈ h '' simplexBody 𝒦' w.1, cap w < dist (h x) y) ∧
      (∀ w, ∀ x ∈ CpBd w, ∀ y ∈ h '' simplexBody 𝒦' w.1, cap w < dist (h x) y) ∧
      (∀ e, ∀ x ∈ Bb₀ e ∪ Bb₁ e, ∀ y ∈ Tn e, margin e < dist (h x) (h y)) ∧
      (∀ e, ∀ x ∈ CpBd (ends e).1 \ (Aa e \ (Ab₀ e ∪ Ab₁ e)),
        ∀ y ∈ CpBd (ends e).2, margin e < dist (h x) (h y)) ∧
      (∀ e, ∀ x ∈ CpBd (ends e).1,
        ∀ y ∈ CpBd (ends e).2 \ (Bb e \ (Bb₀ e ∪ Bb₁ e)),
        margin e < dist (h x) (h y)) ∧
      (∀ e, ∀ x ∈ Ab₁ e, ∀ y ∈ Cp (ends e).2, margin e < dist (h x) (h y)) ∧
      (∀ e, ∀ x ∈ Bb e, ∀ y ∈ Cc (ends e).1 \ interior (Sn e),
        margin e < dist (h x) (h y)) ∧
      ∀ e, ∀ x ∈ Bc₀ e ∪ Bc₁ e, ∀ y ∈ Sn e \ interior (Tn e),
        margin e < dist (h x) (h y) := by
  have hCpU (w) : Cp w ⊆ U := (hCpCc w).trans (interior_subset.trans (hCcU w))
  have hBdU (w) : CpBd w ⊆ U := (hcp w).boundary_subset.trans (hCpU w)
  have hCBdU (w) : CcBd w ⊆ U := (hcc w).boundary_subset.trans (hCcU w)
  have hSU (e) : Sn e ⊆ U := (hincident e _ (Or.inl rfl)).trans (hCcU _)
  have hTU (e) : Tn e ⊆ U := (hTS e).trans (interior_subset.trans (hSU e))
  have hAaU (e) : Aa e ⊆ U := by
    rw [(haa e).1]
    exact inter_subset_left.trans (hBdU _)
  have hBbU (e) : Bb e ⊆ U := (hbb e).1.trans (hBdU _)
  have hBcU (e) : Bc e ⊆ U := (hbc e).2.trans (inter_subset_left.trans (hBbU e))
  have hBdc (w) : IsCompact (CpBd w) := by
    rw [(hcp w).boundary_eq_frontier]
    exact (hcp w).isCompact.of_isClosed_subset isClosed_frontier
      (frontier_subset_closure.trans (hcp w).isCompact.isClosed.closure_subset)
  have hCBdc (w) : IsCompact (CcBd w) := by
    rw [(hcc w).boundary_eq_frontier]
    exact (hcc w).isCompact.of_isClosed_subset isClosed_frontier
      (frontier_subset_closure.trans (hcc w).isCompact.isClosed.closure_subset)
  have hPc (w : Section34VertexIndex 𝒦 𝒦') : IsCompact (simplexBody 𝒦' w.1) :=
    (w.1.finite_toSet.isCompact_convexHull ℝ).image_of_continuousOn
      (𝒦'.continuousOn.mono (𝒦'.complex.convexHull_subset_space w.2.1))
  have hPU (w : Section34VertexIndex 𝒦 𝒦') : simplexBody 𝒦' w.1 ⊆ U :=
    (hvertex w).trans (interior_subset.trans (hCpU w))
  have hboundary (w) : Disjoint (CcBd w ∪ CpBd w) (simplexBody 𝒦' w.1) := by
    refine Set.disjoint_left.mpr ?_
    intro x hx hy
    rcases hx with hx | hx
    · have hi := hCpCc w (interior_subset (hvertex w hy))
      rw [(hcc w).boundary_eq_frontier] at hx
      exact Set.disjoint_left.mp disjoint_interior_frontier hi hx
    · rw [(hcp w).boundary_eq_frontier] at hx
      exact Set.disjoint_left.mp disjoint_interior_frontier (hvertex w hy) hx
  have hv := fun w => exists_image_separation_radius hh ((hCBdc w).union (hBdc w))
    (hPc w) (union_subset (hCBdU w) (hBdU w)) (hPU w) (hboundary w)
  choose v hv hvdist using hv
  have hc : ContinuousOn h U := continuousOn_iff_continuous_domRestrict.mpr hh.continuous
  have hq (w : Section34VertexIndex 𝒦 𝒦') :
      ∃ q : ℝ, 0 < q ∧ ∀ x ∈ Cc w, Metric.ball (h x) q ⊆ interior (Q w) := by
    obtain ⟨q, hq, hqQ⟩ := ((hcc w).isCompact.image_of_continuousOn
      (hc.mono (hCcU w))).exists_thickening_subset_open isOpen_interior (hQ w)
    exact ⟨q, hq, fun x hx =>
      (Metric.ball_subset_thickening (mem_image_of_mem h hx) q).trans hqQ⟩
  choose q hq hqQ using hq
  let A (e : Section34EdgeIndex 𝒦 𝒦') : Fin 6 → Set M₁ :=
    ![Bb₀ e ∪ Bb₁ e, (CpBd (ends e).1 \ interior (Tn e)) ∪ (Ab₀ e ∪ Ab₁ e),
      CpBd (ends e).1, Ab₁ e, Bb e, Bc₀ e ∪ Bc₁ e]
  let B (e : Section34EdgeIndex 𝒦 𝒦') : Fin 6 → Set M₁ :=
    ![Tn e, CpBd (ends e).2, CpBd (ends e).2 \ interior (Tn e), Cp (ends e).2,
      Cc (ends e).1 \ interior (Sn e), Sn e \ interior (Tn e)]
  have hAc (e) (i : Fin 6) : IsCompact (A e i) := by
    fin_cases i <;> dsimp [A]
    · exact (hbb e).2.isCompact_first.union (hbb e).2.isCompact_second
    · exact ((hBdc _).diff isOpen_interior).union
        ((haa e).2.isCompact_first.union (haa e).2.isCompact_second)
    · exact hBdc _
    · exact (haa e).2.isCompact_second
    · exact (hbb e).2.isCompact
    · exact (hbc e).1.isCompact_first.union (hbc e).1.isCompact_second
  have hBc (e) (i : Fin 6) : IsCompact (B e i) := by
    fin_cases i <;> dsimp [B]
    · exact isCompact_of_solid_torus (hTn e)
    · exact hBdc _
    · exact (hBdc _).diff isOpen_interior
    · exact (hcp _).isCompact
    · exact (hcc _).isCompact.diff isOpen_interior
    · exact (isCompact_of_solid_torus (hSn e)).diff isOpen_interior
  have hAU (e) (i : Fin 6) : A e i ⊆ U := by
    fin_cases i <;> dsimp [A]
    · exact union_subset ((hbb e).2.first_subset.trans (hBbU e))
        ((hbb e).2.second_subset.trans (hBbU e))
    · exact union_subset (sdiff_subset.trans (hBdU _))
        (union_subset ((haa e).2.first_subset.trans (hAaU e))
          ((haa e).2.second_subset.trans (hAaU e)))
    · exact hBdU _
    · exact (haa e).2.second_subset.trans (hAaU e)
    · exact hBbU e
    · exact union_subset ((hbc e).1.first_subset.trans (hBcU e))
        ((hbc e).1.second_subset.trans (hBcU e))
  have hBU (e) (i : Fin 6) : B e i ⊆ U := by
    fin_cases i <;> dsimp [B]
    · exact hTU e
    · exact hBdU _
    · exact sdiff_subset.trans (hBdU _)
    · exact hCpU _
    · exact sdiff_subset.trans (hCcU _)
    · exact sdiff_subset.trans (hSU e)
  have hcircleT (e) : CpBd (ends e).1 ∩ CpBd (ends e).2 ⊆ interior (Tn e) :=
    (hcircle e).trans (sdiff_subset.trans ((hbc e).2.trans inter_subset_right))
  have hdisj (e) (i : Fin 6) : Disjoint (A e i) (B e i) := by
    fin_cases i <;> dsimp [A, B] <;> apply Set.disjoint_left.mpr
    · exact fun x hx hy => (hbs e).2 hx |>.2 hy
    · intro x hx hy
      rcases hx with hx | hx | hx
      · exact hx.2 (hcircleT e ⟨hx.1, hy⟩)
      · rw [(hcp _).boundary_eq_frontier] at hy
        exact Set.disjoint_left.mp disjoint_interior_frontier ((hab e).1 hx) hy
      · have hmem : x ∈ Ab₁ e ∩ Cp (ends e).2 := ⟨hx, (hcp _).boundary_subset hy⟩
        rw [(hab e).2] at hmem
        exact hmem
    · exact fun x hx hy => hy.2 (hcircleT e ⟨hx, hy.1⟩)
    · intro x hx hy
      have hmem : x ∈ Ab₁ e ∩ Cp (ends e).2 := ⟨hx, hy⟩
      rw [(hab e).2] at hmem
      exact hmem
    · exact fun x hx hy => hy.2 ((hbs e).1 hx)
    · intro x hx hy
      have hxBc : x ∈ Bc e := hx.elim
        (fun hx => (hbc e).1.first_subset hx) (fun hx => (hbc e).1.second_subset hx)
      exact hy.2 ((hbc e).2 hxBc).2
  have hedge := fun e i => exists_image_separation_radius hh (hAc e i) (hBc e i)
    (hAU e i) (hBU e i) (hdisj e i)
  choose d hd hdist using hedge
  have hm (e) : ∃ m : ℝ, 0 < m ∧ ∀ i, m ≤ d e i := by
    obtain ⟨i, hi⟩ := Finite.exists_min (d e)
    exact ⟨d e i, hd e i, hi⟩
  choose m hm hmd using hm
  let cap (w : Section34VertexIndex 𝒦 𝒦') := min (q w) (v w)
  let margin (e : Section34EdgeIndex 𝒦 𝒦') := min (q (ends e).1) (min (q (ends e).2) (m e))
  have hmargin (e) : margin e ≤ m e :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hbound (e) (i : Fin 6) {x y : M₁} (hx : x ∈ A e i) (hy : y ∈ B e i) :
      margin e < dist (h x) (h y) :=
    ((hmargin e).trans (hmd e i)).trans_lt (hdist e i x hx y hy)
  refine ⟨cap, margin, fun w => lt_min (hq w) (hv w),
    fun e => lt_min (hq _) (lt_min (hq _) (hm e)), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w x hx
    exact (Metric.ball_subset_ball (min_le_left _ _)).trans (hqQ w x hx)
  · intro e x hx y hy
    exact ⟨hqQ _ x (hincident e _ (Or.inl rfl) hx)
        (Metric.ball_subset_ball (min_le_left _ _) hy),
      hqQ _ x (hincident e _ (Or.inr rfl) hx)
        (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hy)⟩
  · rintro w x hx y ⟨z, hz, rfl⟩
    exact (min_le_right _ _).trans_lt (hvdist w x (Or.inl hx) z hz)
  · rintro w x hx y ⟨z, hz, rfl⟩
    exact (min_le_right _ _).trans_lt (hvdist w x (Or.inr hx) z hz)
  · intro e x hx y hy
    exact hbound e 0 hx hy
  · intro e x hx y hy
    apply hbound e 1 ?_ hy
    by_cases hxT : x ∈ Tn e
    · apply Or.inr
      by_contra hxAb
      apply hx.2
      refine ⟨?_, hxAb⟩
      rw [(haa e).1]
      exact ⟨hx.1, hxT⟩
    · exact Or.inl ⟨hx.1, fun hi => hxT (interior_subset hi)⟩
  · intro e x hx y hy
    exact hbound e 2 hx ⟨hy.1, fun hi => hy.2 (htb e ⟨interior_subset hi, hy.1⟩)⟩
  · intro e x hx y hy
    exact hbound e 3 hx hy
  · intro e x hx y hy
    exact hbound e 4 hx hy
  · intro e x hx y hy
    exact hbound e 5 hx hy

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34LocalMargins.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/PLCellOnStabilityScales.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem exists_core_stability_scales_lt {M₁ M₂ ι : Type*} [TopologicalSpace M₁]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁] [MetricSpace M₂]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂] {U : Set M₁} {h : M₁ → M₂}
    (hh : Topology.IsEmbedding (U.domRestrict h)) {C B K : ι → Set M₁}
    (hC : ∀ i, IsPLCellOn 3 (C i) (B i)) (hCU : ∀ i, C i ⊆ U)
    (hK : ∀ i, IsCompact (K i)) (hKC : ∀ i, K i ⊆ C i \ B i)
    {cap : ι → ℝ} (hcap : ∀ i, 0 < cap i) :
    ∃ ε : ι → ℝ, (∀ i, 0 < ε i) ∧ (∀ i, ε i < cap i) ∧
      ∀ i, ∀ F : M₁ → M₂, IsPLHomeomorphInto 3 F (C i) →
        (∀ x ∈ C i, dist (h x) (F x) < ε i) → h '' K i ⊆ interior (F '' C i) := by
  have hc : ContinuousOn h U :=
    continuousOn_iff_continuous_domRestrict.mpr hh.continuous
  have hi : InjOn h U := by
    intro x hx y hy hxy
    exact congrArg Subtype.val (hh.injective (show U.domRestrict h ⟨x, hx⟩ =
      U.domRestrict h ⟨y, hy⟩ from hxy))
  have hscale := fun i => exists_dist_lt_image_interior_stable_of_isPLCellOn
    (hC i) (hc.mono (hCU i)) (hi.mono (hCU i)) (hK i) (hKC i)
  choose δ hδ hstable using hscale
  refine ⟨fun i => min (cap i / 2) (δ i), fun i =>
    lt_min (half_pos (hcap i)) (hδ i), fun i => ?_, ?_⟩
  · exact (min_le_left _ _).trans_lt (half_lt_self (hcap i))
  · intro i F hF hdist
    exact hstable i F hF fun x hx => (hdist x hx).trans_le (min_le_right _ _)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/PLCellOnStabilityScales.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34ChartLocalEnlargements.lean ======
section


open Set Topology
open scoped Manifold

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem exists_section34_chart_local_enlargements
    {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]
    {M₁ M₂ : Type*} [TopologicalSpace M₁] [T2Space M₁] [SecondCountableTopology M₁]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁] [HasGroupoid M₁ (plGroupoid 3)]
    [TopologicalSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂]
    {U : Set M₁} {h : M₁ → M₂} {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
    {src srcBd : Section34CutLabelOf 𝒦 𝒦' → Set M₁}
    {Q : Section34VertexIndex 𝒦 𝒦' → Set M₂}
    (hU : IsOpen U) (hcont : ContinuousOn h U)
    (hframe : Section34CutFrame U 𝒦 𝒦' src srcBd)
    (hQ : ∀ w, h '' src (.vertexBall w) ⊆ interior (Q w))
    (hchart : ∀ w : Section34VertexIndex 𝒦 𝒦', ∃ c ∈ (plGroupoid 3).maximalAtlas M₂,
      h '' src (.vertexBall w) ⊆ c.source) :
    ∃ Cc : Section34VertexIndex 𝒦 𝒦' → Set M₁,
      (∀ w, IsPLCellOn 3 (Cc w) (frontier (Cc w))) ∧
      (∀ w, src (.vertexBall w) ⊆ interior (Cc w)) ∧ (∀ w, Cc w ⊆ U) ∧
      (∀ w, h '' Cc w ⊆ interior (Q w)) ∧
      (∀ w, ∃ c ∈ (plGroupoid 3).maximalAtlas M₂, h '' Cc w ⊆ c.source) ∧
      ∀ x ∈ U, ∃ V ∈ 𝓝 x, {w | (Cc w ∩ V).Nonempty}.Finite := by
  have : LocallyCompactSpace M₁ :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) M₁
  have : TopologicalSpace.MetrizableSpace M₁ :=
    Manifold.metrizableSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M₁
  choose c hc hsrcchart using hchart
  obtain ⟨-, -, -, hcell, -, -, -, hLF, hcover, -⟩ := hframe
  have hsrcU : ∀ l, src l ⊆ U := fun l => (subset_iUnion src l).trans hcover.subset
  let F : Section34CutLabelOf 𝒦 𝒦' → Set U := fun l => Subtype.val ⁻¹' src l
  have hFLF : LocallyFinite F := by
    intro x
    obtain ⟨V, hV, hfin⟩ := hLF x x.2
    refine ⟨Subtype.val ⁻¹' V, continuous_subtype_val.continuousAt hV, hfin.subset ?_⟩
    rintro l ⟨y, hyl, hyV⟩
    exact ⟨y, hyl, hyV⟩
  have hvertexLF : LocallyFinite fun w : Section34VertexIndex 𝒦 𝒦' =>
      (Subtype.val : U → M₁) ⁻¹' src (.vertexBall w) :=
    hFLF.comp_injective fun _ _ heq => Section34Label.vertexBall.inj heq
  let A : Section34VertexIndex 𝒦 𝒦' → Set U := fun w =>
    (U.domRestrict h) ⁻¹' (interior (Q w) ∩ (c w).source)
  have hA : ∀ w, IsOpen (A w) := fun w =>
    (isOpen_interior.inter (c w).open_source).preimage hcont.domRestrict
  have hCO (w) : src (.vertexBall w) ⊆ Subtype.val '' A w := by
    intro x hx
    exact ⟨⟨x, hsrcU _ hx⟩, ⟨hQ w ⟨x, hx, rfl⟩, hsrcchart w ⟨x, hx, rfl⟩⟩, rfl⟩
  obtain ⟨Cc, hCc, hsrcCc, hCcA, hCcLF⟩ := exists_locallyFinite_isPLCellOn_enlargements hU
    (fun w => hcell (.vertexBall w)) (fun w => hsrcU (.vertexBall w)) hvertexLF
    (fun w => hU.isOpenMap_subtype_val _ (hA w)) hCO
  refine ⟨Cc, hCc, hsrcCc, fun w => (hCcA w).trans inter_subset_left, ?_, ?_, ?_⟩
  · rintro w y ⟨x, hx, rfl⟩
    obtain ⟨z, hz, rfl⟩ := (hCcA w hx).2
    exact hz.1
  · refine fun w => ⟨c w, hc w, ?_⟩
    rintro y ⟨x, hx, rfl⟩
    obtain ⟨z, hz, rfl⟩ := (hCcA w hx).2
    exact hz.2
  · intro x hx
    obtain ⟨V, hV, hfin⟩ := hCcLF ⟨x, hx⟩
    obtain ⟨N, hN, hNV⟩ := (mem_nhds_subtype U ⟨x, hx⟩ V).mp hV
    refine ⟨N ∩ U, Filter.inter_mem hN (hU.mem_nhds hx), hfin.subset ?_⟩
    rintro w ⟨y, hy, hyN, hyU⟩
    exact ⟨⟨y, hyU⟩, hy, hNV hyN⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34ChartLocalEnlargements.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34PiercingCircleNeighborhoods.lean ======
section


open Set Topology Function

namespace DifferentialGeometry.Topology.PiecewiseLinear

private theorem lens_disjoint_nonincident {X V E : Type*} (C : V → Set X) (ends : E → V × V)
    (hnonadj : ∀ w w', w ≠ w' → (¬ ∃ e,
      (w = (ends e).1 ∧ w' = (ends e).2) ∨ (w = (ends e).2 ∧ w' = (ends e).1)) →
      Disjoint (C w) (C w'))
    (hdisj : Pairwise (Disjoint on fun e => C (ends e).1 ∩ C (ends e).2))
    (e : E) (w : V) (hw₀ : w ≠ (ends e).1) (hw₁ : w ≠ (ends e).2) :
    Disjoint (C (ends e).1 ∩ C (ends e).2) (C w) := by
  classical
  apply Set.disjoint_left.mpr
  intro x hx hxw
  have hadj : ∃ d, ((ends e).1 = (ends d).1 ∧ w = (ends d).2) ∨
      ((ends e).1 = (ends d).2 ∧ w = (ends d).1) := by
    by_contra hn
    exact Set.disjoint_left.mp (hnonadj _ w hw₀.symm hn) hx.1 hxw
  obtain ⟨d, hd⟩ := hadj
  have hde : d ≠ e := by
    intro he
    subst d
    exact hd.elim (fun h => hw₁ h.2) (fun h => hw₀ h.2)
  have hxd : x ∈ C (ends d).1 ∩ C (ends d).2 := by
    rcases hd with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact ⟨ha ▸ hx.1, hb ▸ hxw⟩
    · exact ⟨hb ▸ hxw, ha ▸ hx.1⟩
  exact Set.disjoint_left.mp (hdisj hde) hxd hx

theorem exists_section34_piercing_circle_neighborhoods
    {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {U : Set M} {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M U}
    (hU : IsOpen U)
    (ends : Section34EdgeIndex 𝒦 𝒦' →
      Section34VertexIndex 𝒦 𝒦' × Section34VertexIndex 𝒦 𝒦')
    (Cp CpBd Cc Kcore : Section34VertexIndex 𝒦 𝒦' → Set M)
    (hCp : ∀ w, IsPLCellOn 3 (Cp w) (CpBd w)) (hCpU : ∀ w, Cp w ⊆ U)
    (hCc : ∀ w, Cp w ⊆ interior (Cc w))
    (hcover : graphSkeletonSpace 𝒦 ⊆ ⋃ w, interior (Cp w))
    (hLF : LocallyFinite fun w => {x : U | (x : M) ∈ Cp w})
    (hcore : ∀ w, IsCompact (Kcore w) ∧ Kcore w ⊆ interior (Cp w))
    (hnonadj : ∀ w w', w ≠ w' → (¬ ∃ e : Section34EdgeIndex 𝒦 𝒦',
      (w = (ends e).1 ∧ w' = (ends e).2) ∨ (w = (ends e).2 ∧ w' = (ends e).1)) →
      Disjoint (Cp w) (Cp w'))
    (O : Section34EdgeIndex 𝒦 𝒦' → Set M) (hO : ∀ e, IsOpen (O e))
    (hOLF : LocallyFinite fun e => {x : U | (x : M) ∈ O e})
    (hdisj : Pairwise (Disjoint on O))
    (hlens : ∀ e, Cp (ends e).1 ∩ Cp (ends e).2 ⊆ O e) :
    ∃ V : Section34EdgeIndex 𝒦 𝒦' → Set M,
      (∀ e, IsOpen (V e)) ∧ (∀ e, CpBd (ends e).1 ∩ CpBd (ends e).2 ⊆ V e) ∧
      (∀ e, V e ⊆ O e ∩ (interior (Cc (ends e).1) ∩ interior (Cc (ends e).2))) ∧
      (∀ e, V e ⊆ U) ∧ (LocallyFinite fun e => {x : U | (x : M) ∈ V e}) ∧
      Pairwise (Disjoint on V) ∧ (∀ e, Disjoint (V e) (graphSkeletonSpace 𝒦)) ∧
      (∀ e w, Disjoint (V e) (Kcore w)) ∧
      ∀ e w, w ≠ (ends e).1 → w ≠ (ends e).2 → Disjoint (V e) (Cp w) := by
  have hCpClosed (w) := (hCp w).isCompact.isClosed
  have hBd (w) : CpBd w = frontier (Cp w) := (hCp w).boundary_eq_frontier
  let J := fun e => CpBd (ends e).1 ∩ CpBd (ends e).2
  have hJL (e) : J e ⊆ Cp (ends e).1 ∩ Cp (ends e).2 := by
    dsimp only [J]
    rw [hBd, hBd]
    exact inter_subset_inter (hCpClosed _).frontier_subset (hCpClosed _).frontier_subset
  have hpair : Pairwise (Disjoint on fun e => Cp (ends e).1 ∩ Cp (ends e).2) :=
    fun e d hed => (hdisj hed).mono (hlens e) (hlens d)
  have hforeign (e w) (hw₀ : w ≠ (ends e).1) (hw₁ : w ≠ (ends e).2) :
      Disjoint (J e) (Cp w) :=
    (lens_disjoint_nonincident Cp ends hnonadj hpair e w hw₀ hw₁).mono_left (hJL e)
  have hJI (e w) : Disjoint (J e) (interior (Cp w)) := by
    apply Set.disjoint_left.mpr
    intro x hx hxi
    by_cases hw₀ : w = (ends e).1
    · exact ((hBd _).subset hx.1).2 (hw₀ ▸ hxi)
    · by_cases hw₁ : w = (ends e).2
      · exact ((hBd _).subset hx.2).2 (hw₁ ▸ hxi)
      · exact Set.disjoint_left.mp (hforeign e w hw₀ hw₁) hx (interior_subset hxi)
  have hJG (e) : Disjoint (J e) (graphSkeletonSpace 𝒦) := by
    apply Set.disjoint_left.mpr
    intro x hx hxg
    obtain ⟨w, hw⟩ := mem_iUnion.mp (hcover hxg)
    exact Set.disjoint_left.mp (hJI e w) hx hw
  let F : Set U := ⋃ w, (Subtype.val : U → M) ⁻¹' Kcore w
  have hF : IsClosed F :=
    (hLF.subset (fun w _ hx =>
      (interior_subset : interior (Cp w) ⊆ Cp w) ((hcore w).2 hx))).isClosed_iUnion
      (fun w => (hcore w).1.isClosed.preimage continuous_subtype_val)
  let B := fun e => ⋃ w : {w // w ≠ (ends e).1 ∧ w ≠ (ends e).2},
    (Subtype.val : U → M) ⁻¹' Cp w.1
  have hB (e) : IsClosed (B e) :=
    (hLF.comp_injective Subtype.val_injective).isClosed_iUnion
      (fun w => (hCpClosed w.1).preimage continuous_subtype_val)
  let W := fun e => Subtype.val ''
    ({x : U | (x : M) ∈ graphSkeletonSpace 𝒦} ∪ F ∪ B e)ᶜ
  have hW (e) : IsOpen (W e) := hU.isOpenMap_subtype_val _
    (((isClosed_graphSkeletonSpace_in_domain 𝒦).union hF).union (hB e)).isOpen_compl
  let V := fun e => W e ∩ (O e ∩ (interior (Cc (ends e).1) ∩ interior (Cc (ends e).2)))
  have hVO (e) : V e ⊆ O e := fun _ hx => hx.2.1
  refine ⟨V, fun e => (hW e).inter ((hO e).inter (isOpen_interior.inter isOpen_interior)),
    ?_, fun _ => inter_subset_right, ?_, hOLF.subset (fun e _ hx => hVO e hx),
    fun e d hed => (hdisj hed).mono (hVO e) (hVO d), ?_, ?_, ?_⟩
  · intro e x hx
    refine ⟨⟨⟨x, hCpU _ (hJL e hx).1⟩, ?_, rfl⟩,
      hlens e (hJL e hx), hCc _ (hJL e hx).1, hCc _ (hJL e hx).2⟩
    rintro ((hxG | hxF) | hxB)
    · exact Set.disjoint_left.mp (hJG e) hx hxG
    · obtain ⟨w, hw⟩ := mem_iUnion.mp hxF
      exact Set.disjoint_left.mp (hJI e w) hx ((hcore w).2 hw)
    · obtain ⟨w, hw⟩ := mem_iUnion.mp hxB
      exact Set.disjoint_left.mp (hforeign e w.1 w.2.1 w.2.2) hx hw
  · rintro e x ⟨⟨y, -, rfl⟩, -⟩
    exact y.2
  · intro e
    apply Set.disjoint_left.mpr
    rintro x ⟨⟨y, hy, rfl⟩, -⟩ hxG
    exact hy (Or.inl (Or.inl hxG))
  · intro e w
    apply Set.disjoint_left.mpr
    rintro x ⟨⟨y, hy, rfl⟩, -⟩ hxK
    exact hy (Or.inl (Or.inr (mem_iUnion.mpr ⟨w, hxK⟩)))
  · intro e w hw₀ hw₁
    apply Set.disjoint_left.mpr
    rintro x ⟨⟨y, hy, rfl⟩, -⟩ hxC
    exact hy (Or.inr (mem_iUnion.mpr ⟨⟨w, hw₀, hw₁⟩, hxC⟩))

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34PiercingCircleNeighborhoods.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/DisjointSupportedPLEmbeddings.lean ======
section


open Set Function Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

private theorem mapsTo_of_equiv_eqOn_compl {X : Type*} (f : X ≃ X)
    {S : Set X} (hfix : EqOn f id Sᶜ) : MapsTo f S S := by
  intro x hx
  by_contra hnot
  have heq : f x = x := f.injective (hfix hnot)
  exact hnot (heq.symm ▸ hx)

private theorem image_eq_of_equiv_eqOn_compl {X : Type*} (f : X ≃ X)
    {S : Set X} (hfix : EqOn f id Sᶜ) : f '' S = S := by
  refine Subset.antisymm (mapsTo_of_equiv_eqOn_compl f hfix).image_subset ?_
  intro y hy
  obtain ⟨x, rfl⟩ := f.surjective y
  refine ⟨x, ?_, rfl⟩
  by_contra hx
  exact hx (by simpa only [hfix hx, id_eq] using hy)

private theorem exists_equiv_of_finite_disjoint_support {ι X : Type*}
    (s : Finset ι) (Ω : ι → Set X) (φ : ι → X ≃ X) (hdis : Pairwise (Disjoint on Ω))
    (hfix : ∀ i ∈ s, EqOn (φ i) id (Ω i)ᶜ) :
    ∃ Φ : X ≃ X, (∀ i ∈ s, EqOn Φ (φ i) (Ω i)) ∧ EqOn Φ id (⋃ i ∈ s, Ω i)ᶜ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨Equiv.refl X, ?_, fun _ _ => rfl⟩
    simp
  | @insert i s hi ih =>
    obtain ⟨Φ, hΦeq, hΦfix⟩ := ih (fun j hj => hfix j (Finset.mem_insert_of_mem hj))
    refine ⟨Φ.trans (φ i), ?_, ?_⟩
    · intro j hj x hx
      rcases Finset.mem_insert.mp hj with hji | hj
      · subst j
        have hxout : x ∉ ⋃ j ∈ s, Ω j := by
          intro hxU
          obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hxU
          exact Set.disjoint_left.mp (hdis (show i ≠ j from fun heq => hi (heq.symm ▸ hj))) hx hxj
        change φ i (Φ x) = φ i x
        rw [hΦfix hxout, id_eq]
      · have hji : j ≠ i := fun heq => hi (heq ▸ hj)
        have hy : φ j x ∈ Ω j := mapsTo_of_equiv_eqOn_compl (φ j)
          (hfix j (Finset.mem_insert_of_mem hj)) hx
        change φ i (Φ x) = φ j x
        rw [hΦeq j hj hx]
        exact hfix i (Finset.mem_insert_self _ _) (Set.disjoint_left.mp (hdis hji) hy)
    · intro x hx
      have hxi : x ∉ Ω i := fun hxi => hx (mem_iUnion₂.mpr
        ⟨i, Finset.mem_insert_self _ _, hxi⟩)
      have hxs : x ∉ ⋃ j ∈ s, Ω j := by
        intro hxU
        obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hxU
        exact hx (mem_iUnion₂.mpr ⟨j, Finset.mem_insert_of_mem hj, hxj⟩)
      change φ i (Φ x) = x
      rw [hΦfix hxs, id_eq, hfix i (Finset.mem_insert_self _ _) hxi, id_eq]

theorem exists_isPL_embedding_of_finite_disjoint_support {ι M : Type*}
    [TopologicalSpace M] [T2Space M] {n : ℕ}
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [HasGroupoid M (plGroupoid n)]
    {C : Set M} (hC : IsCompact C) (hid : IsPLOn n n (id : M → M) C)
    (s : Finset ι) (Ω K : ι → Set M) (φ : ι → M ≃ M)
    (hΩ : ∀ i ∈ s, IsOpen (Ω i)) (hK : ∀ i ∈ s, IsClosed (K i))
    (hKΩ : ∀ i ∈ s, K i ⊆ Ω i) (hdis : Pairwise (Disjoint on Ω))
    (hPL : ∀ i ∈ s, IsPLOn n n (φ i) C) (hfix : ∀ i ∈ s, EqOn (φ i) id (K i)ᶜ) :
    ∃ Φ : M ≃ M, IsPLHomeomorphInto n Φ C ∧
      (∀ i ∈ s, EqOn Φ (φ i) (Ω i)) ∧
      (∀ i ∈ s, Φ '' C ∩ Ω i = φ i '' C ∩ Ω i) ∧ EqOn Φ id (⋃ i ∈ s, K i)ᶜ := by
  obtain ⟨Φ, hΦeq, hΦfix⟩ := exists_equiv_of_finite_disjoint_support s Ω φ hdis
    (fun i hi x hx => hfix i hi fun hxK => hx (hKΩ i hi hxK))
  have hΦK : EqOn Φ id (⋃ i ∈ s, K i)ᶜ := by
    intro x hx
    by_cases hxΩ : x ∈ ⋃ i ∈ s, Ω i
    · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hxΩ
      exact (hΦeq i hi hxi).trans (hfix i hi fun hxK => hx (mem_iUnion₂.mpr ⟨i, hi, hxK⟩))
    · exact hΦfix hxΩ
  have hPLΦ : IsPLOn n n Φ C := by
    intro x hx
    by_cases hxΩ : x ∈ ⋃ i ∈ s, Ω i
    · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hxΩ
      apply piecewiseAffineProperty_localInvariantProp.liftPropWithinAt_congr_of_eventuallyEq_of_mem
        (hPL i hi x hx) _ hx
      filter_upwards [mem_nhdsWithin_of_mem_nhds ((hΩ i hi).mem_nhds hxi)] with y hy
      exact hΦeq i hi hy
    · have hxK : x ∉ ⋃ i ∈ s, K i := by
        intro hxK
        obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hxK
        exact hxΩ (mem_iUnion₂.mpr ⟨i, hi, hKΩ i hi hxi⟩)
      have hclosed : IsClosed (⋃ i ∈ s, K i) := isClosed_biUnion_finset hK
      apply piecewiseAffineProperty_localInvariantProp.liftPropWithinAt_congr_of_eventuallyEq_of_mem
        (hid x hx) _ hx
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hclosed.isOpen_compl.mem_nhds hxK)] with y hy
      exact hΦK hy
  refine ⟨Φ, hPLΦ.isPLHomeomorphInto hC Φ.injective.injOn, hΦeq, ?_, hΦK⟩
  intro i hi
  have hφΩ : φ i '' Ω i = Ω i := image_eq_of_equiv_eqOn_compl (φ i)
    (fun x hx => hfix i hi fun hxK => hx (hKΩ i hi hxK))
  have hΦΩ : Φ '' Ω i = Ω i := (image_congr (hΦeq i hi)).trans hφΩ
  calc
    Φ '' C ∩ Ω i = Φ '' (C ∩ Ω i) := by rw [image_inter Φ.injective, hΦΩ]
    _ = φ i '' (C ∩ Ω i) := image_congr ((hΦeq i hi).mono inter_subset_right)
    _ = φ i '' C ∩ Ω i := by rw [image_inter (φ i).injective, hφΩ]

theorem IsPLCellOn.exists_image_of_finite_disjoint_support {ι M : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [HasGroupoid M (plGroupoid 3)] {d : ℕ} {C B : Set M} (hC : IsPLCellOn d C B)
    (s : Finset ι) (Ω K : ι → Set M) (φ : ι → M ≃ M)
    (hΩ : ∀ i ∈ s, IsOpen (Ω i)) (hK : ∀ i ∈ s, IsClosed (K i))
    (hKΩ : ∀ i ∈ s, K i ⊆ Ω i) (hdis : Pairwise (Disjoint on Ω))
    (hPL : ∀ i ∈ s, IsPLOn 3 3 (φ i) C) (hfix : ∀ i ∈ s, EqOn (φ i) id (K i)ᶜ) :
    ∃ Φ : M ≃ M, IsPLCellOn d (Φ '' C) (Φ '' B) ∧
      (∀ i ∈ s, EqOn Φ (φ i) (Ω i)) ∧
      (∀ i ∈ s, Φ '' C ∩ Ω i = φ i '' C ∩ Ω i) ∧
      EqOn Φ id (⋃ i ∈ s, K i)ᶜ ∧ Φ '' C \ (⋃ i ∈ s, K i) = C \ (⋃ i ∈ s, K i) := by
  obtain ⟨T, -⟩ := hC.isPolyhedralBall
  obtain ⟨Φ, hΦ, heq, himage, hΦfix⟩ := exists_isPL_embedding_of_finite_disjoint_support
    hC.isCompact T.isPLOn_id
    s Ω K φ hΩ hK hKΩ hdis hPL hfix
  refine ⟨Φ, hC.image hΦ, heq, himage, hΦfix, ?_⟩
  apply Subset.antisymm
  · rintro y ⟨⟨x, hx, hxy⟩, hy⟩
    have he : x = y := Φ.injective (hxy.trans (hΦfix hy).symm)
    exact ⟨he ▸ hx, hy⟩
  · rintro x ⟨hx, hn⟩
    exact ⟨⟨x, hx, hΦfix hn⟩, hn⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/DisjointSupportedPLEmbeddings.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34VertexEdgePasting.lean ======
section


open Set Topology Function

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem exists_section34_vertex_embeddings
    {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [HasGroupoid M (plGroupoid 3)]
    {U : Set M} {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M U}
    {src srcBd : Section34CutLabelOf 𝒦 𝒦' → Set M}
    (hframe : Section34CutFrame U 𝒦 𝒦' src srcBd)
    (ends : Section34EdgeIndex 𝒦 𝒦' →
      Section34VertexIndex 𝒦 𝒦' × Section34VertexIndex 𝒦 𝒦')
    (hne : ∀ e, (ends e).1 ≠ (ends e).2)
    (hD : ∀ e, src (.splitDisk e) =
      src (.vertexBall (ends e).1) ∩ src (.vertexBall (ends e).2))
    (V K : Section34EdgeIndex 𝒦 𝒦' → Set M)
    (φ₀ φ₁ : Section34EdgeIndex 𝒦 𝒦' → M ≃ M)
    (hV : ∀ e, IsOpen (V e)) (hK : ∀ e, IsClosed (K e)) (hKV : ∀ e, K e ⊆ V e)
    (hdisj : Pairwise (Disjoint on V))
    (hφ₀ : ∀ e, IsPLHomeomorphInto 3 (φ₀ e) (src (.vertexBall (ends e).1)))
    (hφ₁ : ∀ e, IsPLHomeomorphInto 3 (φ₁ e) (src (.vertexBall (ends e).2)))
    (hfix₀ : ∀ e, EqOn (φ₀ e) id (K e)ᶜ) (hfix₁ : ∀ e, EqOn (φ₁ e) id (K e)ᶜ) :
    ∃ Φ : Section34VertexIndex 𝒦 𝒦' → M ≃ M,
      (∀ w, IsPLHomeomorphInto 3 (Φ w) (src (.vertexBall w))) ∧
      (∀ e, EqOn (Φ (ends e).1) (φ₀ e) (V e) ∧
        EqOn (Φ (ends e).2) (φ₁ e) (V e)) ∧
      (∀ e, Φ (ends e).1 '' src (.vertexBall (ends e).1) ∩ V e =
          φ₀ e '' src (.vertexBall (ends e).1) ∩ V e ∧
        Φ (ends e).2 '' src (.vertexBall (ends e).2) ∩ V e =
          φ₁ e '' src (.vertexBall (ends e).2) ∩ V e) ∧
      (∀ e w, w ≠ (ends e).1 → w ≠ (ends e).2 → EqOn (Φ w) id (V e)) ∧
      ∀ w, EqOn (Φ w) id (⋃ (e) (_ : w = (ends e).1 ∨ w = (ends e).2), K e)ᶜ := by
  classical
  have hfin (w : Section34VertexIndex 𝒦 𝒦') :
      {e | w = (ends e).1 ∨ w = (ends e).2}.Finite := by
    have h₀ := finite_splitDisk_of_section34CutFrame hframe (fun e => (ends e).1)
      (fun e => (hD e).subset.trans inter_subset_left) w
    have h₁ := finite_splitDisk_of_section34CutFrame hframe (fun e => (ends e).2)
      (fun e => (hD e).subset.trans inter_subset_right) w
    convert h₀.union h₁ using 1
    ext e
    simp only [mem_ofPred_eq, mem_union, eq_comm]
  let s := fun w => (hfin w).toFinset
  have hs (w : Section34VertexIndex 𝒦 𝒦') (e : Section34EdgeIndex 𝒦 𝒦') :
      e ∈ s w ↔ w = (ends e).1 ∨ w = (ends e).2 := (hfin w).mem_toFinset
  let ψ := fun (w : Section34VertexIndex 𝒦 𝒦') (e : Section34EdgeIndex 𝒦 𝒦') =>
    if w = (ends e).1 then φ₀ e else φ₁ e
  have hψ (w) (e) (he : e ∈ s w) : IsPLOn 3 3 (ψ w e) (src (.vertexBall w)) := by
    by_cases hw : w = (ends e).1
    · dsimp only [ψ]
      rw [ite_eq_left hw, hw]
      exact (hφ₀ e).isPLOn
    · have hw' := ((hs w e).mp he).resolve_left hw
      dsimp only [ψ]
      rw [ite_eq_right hw, hw']
      exact (hφ₁ e).isPLOn
  have hψfix (w) (e) : EqOn (ψ w e) id (K e)ᶜ := by
    dsimp [ψ]
    split_ifs
    · exact hfix₀ e
    · exact hfix₁ e
  have hconstruct (w : Section34VertexIndex 𝒦 𝒦') :
      ∃ Φ : M ≃ M, IsPLHomeomorphInto 3 Φ (src (.vertexBall w)) ∧
        (∀ e ∈ s w, EqOn Φ (ψ w e) (V e)) ∧
        (∀ e ∈ s w, Φ '' src (.vertexBall w) ∩ V e = ψ w e '' src (.vertexBall w) ∩ V e) ∧
        EqOn Φ id (⋃ e ∈ s w, K e)ᶜ := by
    have hC : IsPLCellOn 3 (src (.vertexBall w)) (srcBd (.vertexBall w)) :=
      hframe.2.2.2.1 (.vertexBall w)
    obtain ⟨T, -⟩ := hC.isPolyhedralBall
    exact exists_isPL_embedding_of_finite_disjoint_support hC.isCompact T.isPLOn_id
      (s w) V K (ψ w) (fun e _ => hV e) (fun e _ => hK e) (fun e _ => hKV e)
      hdisj (hψ w) (fun e _ => hψfix w e)
  choose Φ hΦ hΦeq hΦimage hΦfix using hconstruct
  refine ⟨Φ, hΦ, ?_, ?_, ?_, ?_⟩
  · intro e
    have h₀ := hΦeq (ends e).1 e ((hs _ _).mpr (Or.inl rfl))
    have h₁ := hΦeq (ends e).2 e ((hs _ _).mpr (Or.inr rfl))
    exact ⟨by simpa only [ψ, ite_eq_left rfl] using h₀,
      by simpa only [ψ, ite_eq_right (hne e).symm] using h₁⟩
  · intro e
    have h₀ := hΦimage (ends e).1 e ((hs _ _).mpr (Or.inl rfl))
    have h₁ := hΦimage (ends e).2 e ((hs _ _).mpr (Or.inr rfl))
    exact ⟨by simpa only [ψ, ite_eq_left rfl] using h₀,
      by simpa only [ψ, ite_eq_right (hne e).symm] using h₁⟩
  · intro e w hw₀ hw₁ x hx
    apply hΦfix w
    intro hxK
    obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hxK
    have hje : j ≠ e := by
      intro he
      exact ((hs w e).mp (he ▸ hj)).elim hw₀ hw₁
    exact Set.disjoint_left.mp (hdisj hje) (hKV j hxj) hx
  · intro w x hx
    apply hΦfix w
    intro hxK
    obtain ⟨e, he, hxe⟩ := mem_iUnion₂.mp hxK
    exact hx (mem_iUnion₂.mpr ⟨e, (hs w e).mp he, hxe⟩)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34VertexEdgePasting.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34PiercedVertexCells.lean ======
section


open Set Topology Function

namespace DifferentialGeometry.Topology.PiecewiseLinear

private theorem exists_vertex_points
    {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {U : Set M} (𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M U) :
    ∃ p : Section34VertexIndex 𝒦 𝒦' → M, Function.Injective p ∧
      ∀ w, simplexBody 𝒦' w.1 = {p w} := by
  classical
  choose v hv using fun w : Section34VertexIndex 𝒦 𝒦' => Finset.card_eq_one.mp w.2.2.1
  let p := fun w => 𝒦'.map (v w)
  have hbody (w) : simplexBody 𝒦' w.1 = {p w} := by
    simp only [simplexBody, hv w, Finset.coe_singleton, convexHull_singleton, image_singleton, p]
  refine ⟨p, ?_, hbody⟩
  have hmem (w) : v w ∈ 𝒦'.complex.space := by
    apply 𝒦'.complex.convexHull_subset_space w.2.1
    rw [hv w, Finset.coe_singleton, convexHull_singleton]
    exact mem_singleton _
  intro w z he
  have hvz : v w = v z := 𝒦'.bijOn.injOn (hmem w) (hmem z) he
  apply Subtype.ext
  rw [hv w, hv z, hvz]

theorem exists_section34_crossing_pierced_vertex_cells
    {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [HasGroupoid M (plGroupoid 3)]
    {U : Set M} {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M U}
    {src srcBd : Section34CutLabelOf 𝒦 𝒦' → Set M}
    (hU : IsOpen U) (hframe : Section34CutFrame U 𝒦 𝒦' src srcBd)
    (hN : IsLocallyFiniteRegularNeighborhoodOf (n := 3)
      (section34CutNeighborhood src) (graphSkeletonSpace 𝒦) U)
    (ends : Section34EdgeIndex 𝒦 𝒦' →
      Section34VertexIndex 𝒦 𝒦' × Section34VertexIndex 𝒦 𝒦')
    (hends : ∀ e, (ends e).1 ≠ (ends e).2 ∧
      (e.1 : Set Ea) = ((ends e).1.1 : Set Ea) ∪ ((ends e).2.1 : Set Ea) ∧
      src (.splitDisk e) = src (.vertexBall (ends e).1) ∩ src (.vertexBall (ends e).2))
    (Cc : Section34VertexIndex 𝒦 𝒦' → Set M)
    (hCc : ∀ w, src (.vertexBall w) ⊆ interior (Cc w))
    (hCcLF : LocallyFinite fun w => {x : U | (x : M) ∈ Cc w})
    (O : Section34EdgeIndex 𝒦 𝒦' → Set M)
    (hO : ∀ e, IsOpen (O e)) (hDO : ∀ e, src (.splitDisk e) ⊆ O e)
    (hdisj : Pairwise (Disjoint on O)) :
    ∃ Cp : Section34VertexIndex 𝒦 𝒦' → Set M,
      (∀ w, IsPLCellOn 3 (Cp w) (frontier (Cp w))) ∧
      (∀ e, IsPolyhedralSphere (n := 3) 1
          (frontier (Cp (ends e).1) ∩ frontier (Cp (ends e).2)) ∧
        frontier (Cp (ends e).1) ∩ frontier (Cp (ends e).2) ⊆ src (.splitDisk e)) ∧
      (∀ w w', w ≠ w' → (¬ ∃ e : Section34EdgeIndex 𝒦 𝒦',
          (w = (ends e).1 ∧ w' = (ends e).2) ∨ (w = (ends e).2 ∧ w' = (ends e).1)) →
        Disjoint (Cp w) (Cp w')) ∧
      (∀ w, Cp w ⊆ interior (Cc w)) ∧
      graphSkeletonSpace 𝒦 ⊆ ⋃ w, interior (Cp w) ∧
      (LocallyFinite fun w => {x : U | (x : M) ∈ Cp w}) ∧
      (∀ e, Cp (ends e).1 ∩ Cp (ends e).2 ⊆ O e) ∧
      (∀ e, (interior (Cp (ends e).1) ∩ interior (Cp (ends e).2)).Nonempty) ∧
      (∀ e, (frontier (Cp (ends e).1) ∩ frontier (Cp (ends e).2) ⊆
          closure (frontier (Cp (ends e).1) ∩ interior (Cp (ends e).2))) ∧
        (frontier (Cp (ends e).1) ∩ frontier (Cp (ends e).2) ⊆
          closure (frontier (Cp (ends e).1) \ Cp (ends e).2)) ∧
        (frontier (Cp (ends e).1) ∩ frontier (Cp (ends e).2) ⊆
          closure (frontier (Cp (ends e).2) ∩ interior (Cp (ends e).1))) ∧
        frontier (Cp (ends e).1) ∩ frontier (Cp (ends e).2) ⊆
          closure (frontier (Cp (ends e).2) \ Cp (ends e).1)) ∧
      (∀ w, simplexBody 𝒦' w.1 ⊆ interior (Cp w)) ∧
      ∀ w w', w ≠ w' → Disjoint (Cp w') (simplexBody 𝒦' w.1) := by
  classical
  obtain ⟨p, hpinj, hpbody⟩ := exists_vertex_points 𝒦 𝒦'
  have hpbodyMem (w) : p w ∈ simplexBody 𝒦' w.1 := (hpbody w).symm ▸ mem_singleton _
  have hpg (w) : p w ∈ graphSkeletonSpace 𝒦 := w.2.2.2 (hpbodyMem w)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hver, -⟩ := id hframe
  have hp (w) : p w ∈ src (.vertexBall w) := hver w (hpbodyMem w)
  let O' := fun e => O e ∩ (interior (Cc (ends e).1) ∩ interior (Cc (ends e).2))
  have hO' (e) : IsOpen (O' e) := (hO e).inter (isOpen_interior.inter isOpen_interior)
  have hDO' (e) : src (.splitDisk e) ⊆ O' e := by
    intro x hx
    have hp := (hends e).2.2.subset hx
    exact ⟨hDO e hx, hCc _ hp.1, hCc _ hp.2⟩
  choose V A B hV hDV hVO hforeign hA hB hmeet hcircle hcircleD hlens hpair hgraph
    hdiffA hdiffB hmark₀ hmark₁ hinA houtA hinB houtB
    K φ₀ φ₁ hK hKV hφ₀ hφ₁ himage₀ himage₁ hfix₀ hfix₁ using
    fun e => exists_section34_crossing_marked_edge_cells hU hframe hN ends
      (fun e => (hends e).2) p hpinj hp hpg (fun e => (hends e).1) e (hO' e) (hDO' e)
  have hVO' (e) : V e ⊆ O e := fun x hx => (hVO e hx).1.1
  have hdisV : Pairwise (Disjoint on V) := fun e d hed =>
    (hdisj hed).mono (hVO' e) (hVO' d)
  obtain ⟨Φ, hΦ, -, himage, hforeignFix, hfix⟩ := exists_section34_vertex_embeddings
    hframe ends (fun e => (hends e).1) (fun e => (hends e).2.2)
    V K φ₀ φ₁ hV (fun e => (hK e).isClosed) hKV hdisV hφ₀ hφ₁ hfix₀ hfix₁
  let Cp := fun w => Φ w '' src (.vertexBall w)
  have hCp (w) : IsPLCellOn 3 (Cp w) (frontier (Cp w)) := by
    have hc : IsPLCellOn 3 (src (.vertexBall w)) (srcBd (.vertexBall w)) :=
      hframe.2.2.2.1 (.vertexBall w)
    have hc' := hc.image (hΦ w)
    rwa [hc'.boundary_eq_frontier] at hc'
  have hlocal (e) : Cp (ends e).1 ∩ V e = A e ∩ V e ∧
      Cp (ends e).2 ∩ V e = B e ∩ V e := by
    simpa only [himage₀ e, himage₁ e, Cp] using himage e
  have hlocalI (e) : interior (Cp (ends e).1) ∩ V e = interior (A e) ∩ V e ∧
      interior (Cp (ends e).2) ∩ V e = interior (B e) ∩ V e :=
    ⟨interior_inter_eq_of_inter_eq (hV e) (hlocal e).1,
      interior_inter_eq_of_inter_eq (hV e) (hlocal e).2⟩
  have hlocalF (e) : frontier (Cp (ends e).1) ∩ V e = frontier (A e) ∩ V e ∧
      frontier (Cp (ends e).2) ∩ V e = frontier (B e) ∩ V e :=
    ⟨frontier_inter_eq_of_isClosed_of_inter_eq (hCp _).isCompact.isClosed (hA e).isCompact.isClosed
        (hV e) (hlocal e).1,
      frontier_inter_eq_of_isClosed_of_inter_eq (hCp _).isCompact.isClosed (hB e).isCompact.isClosed
        (hV e) (hlocal e).2⟩
  have hforeignCp (e w) (hw₀ : w ≠ (ends e).1) (hw₁ : w ≠ (ends e).2) :
      Disjoint (V e) (Cp w) := by
    apply Set.disjoint_left.mpr
    rintro x hx ⟨y, hy, heq⟩
    have hyx : y = x := (Φ w).injective (heq.trans (hforeignFix e w hw₀ hw₁ hx).symm)
    exact Set.disjoint_left.mp (hforeign e w hw₀ hw₁) hx (hyx ▸ hy)
  have hout (w) {x} (hx : x ∉ ⋃ e, V e) :
      x ∈ Cp w ↔ x ∈ src (.vertexBall w) := by
    have hf : Φ w x = x := hfix w fun hxK => by
      obtain ⟨e, -, he⟩ := mem_iUnion₂.mp hxK
      exact hx (mem_iUnion.mpr ⟨e, hKV e he⟩)
    constructor
    · rintro ⟨y, hy, he⟩
      exact (Φ w).injective (he.trans hf.symm) ▸ hy
    · intro hy
      exact ⟨x, hy, hf⟩
  have hend (e w) {x} (hxV : x ∈ V e) (hx : x ∈ Cp w) :
      w = (ends e).1 ∨ w = (ends e).2 := by
    by_contra hn
    push Not at hn
    exact Set.disjoint_left.mp (hforeignCp e w hn.1 hn.2) hxV hx
  have hedge (e d) (ha : (ends e).1 = (ends d).1 ∨ (ends e).1 = (ends d).2)
      (hb : (ends e).2 = (ends d).1 ∨ (ends e).2 = (ends d).2) : e = d := by
    apply Subtype.ext
    apply Finset.coe_injective
    rw [(hends e).2.1, (hends d).2.1]
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact ((hends e).1 (ha.trans hb.symm)).elim
    · rw [ha, hb]
    · rw [ha, hb, union_comm]
    · exact ((hends e).1 (ha.trans hb.symm)).elim
  have hlensV (e) : Cp (ends e).1 ∩ Cp (ends e).2 ⊆ V e := by
    intro x hx
    by_cases hv : x ∈ ⋃ d, V d
    · obtain ⟨d, hd⟩ := mem_iUnion.mp hv
      exact hedge e d (hend d _ hd hx.1) (hend d _ hd hx.2) ▸ hd
    · exact hDV e ((hends e).2.2.symm ▸ ⟨(hout _ hv).mp hx.1, (hout _ hv).mp hx.2⟩)
  have hCpCc (w) : Cp w ⊆ interior (Cc w) := by
    rintro x ⟨y, hy, rfl⟩
    by_contra hx
    have hxf : Φ w (Φ w y) = Φ w y := hfix w fun hxK => by
      obtain ⟨e, he, hxe⟩ := mem_iUnion₂.mp hxK
      have hC := (hVO e (hKV e hxe)).1.2
      exact hx (he.elim (fun he => he.symm ▸ hC.1) (fun he => he.symm ▸ hC.2))
    exact hx (((Φ w).injective hxf).symm ▸ hCc w hy)
  have hmarked (w w') (hne : w ≠ w') : p w ∉ Cp w' := by
    intro hx
    by_cases hv : p w ∈ ⋃ e, V e
    · obtain ⟨e, he⟩ := mem_iUnion.mp hv
      have hw : w = (ends e).1 ∨ w = (ends e).2 := by
        by_contra hn
        push Not at hn
        exact Set.disjoint_left.mp (hforeign e w hn.1 hn.2) he (hp w)
      rcases hw with hw | hw <;> rcases hend e w' he hx with hw' | hw'
      · exact hne (hw.trans hw'.symm)
      · exact hmark₀ e (hw ▸ ((hlocal e).2.subset ⟨hw' ▸ hx, he⟩).1)
      · exact hmark₁ e (hw ▸ ((hlocal e).1.subset ⟨hw' ▸ hx, he⟩).1)
      · exact hne (hw.trans hw'.symm)
    · obtain ⟨e, -, heq⟩ := section34_vertex_cells_intersection_of_ne hframe ends
        (fun e => (hends e).2) hne ⟨p w, hp w, (hout w' hv).mp hx⟩
      exact hv (mem_iUnion.mpr ⟨e, hDV e (heq.subset ⟨hp w, (hout w' hv).mp hx⟩)⟩)
  have hcircleEq (e) : frontier (Cp (ends e).1) ∩ frontier (Cp (ends e).2) =
      frontier (A e) ∩ frontier (B e) := by
    ext x
    constructor
    · intro hx
      have hv := hlensV e ⟨(hCp _).isCompact.isClosed.frontier_subset hx.1,
        (hCp _).isCompact.isClosed.frontier_subset hx.2⟩
      exact ⟨((hlocalF e).1.subset ⟨hx.1, hv⟩).1,
        ((hlocalF e).2.subset ⟨hx.2, hv⟩).1⟩
    · intro hx
      have hv := hDV e (hcircleD e hx)
      exact ⟨((hlocalF e).1.symm.subset ⟨hx.1, hv⟩).1,
        ((hlocalF e).2.symm.subset ⟨hx.2, hv⟩).1⟩
  suffices hcover : graphSkeletonSpace 𝒦 ⊆ ⋃ w, interior (Cp w) by
    refine ⟨Cp, hCp, ?_, ?_, hCpCc, hcover, ?_,
      fun e => (hlensV e).trans (hVO' e), ?_, ?_, ?_, ?_⟩
    · intro e
      rw [hcircleEq e]
      exact ⟨hcircle e, hcircleD e⟩
    · intro w w' hne hn
      apply Set.disjoint_left.mpr
      intro x hx hx'
      by_cases hv : x ∈ ⋃ e, V e
      · obtain ⟨e, he⟩ := mem_iUnion.mp hv
        apply hn
        refine ⟨e, ?_⟩
        rcases hend e w he hx with hw | hw <;> rcases hend e w' he hx' with hw' | hw'
        · exact (hne (hw.trans hw'.symm)).elim
        · exact Or.inl ⟨hw, hw'⟩
        · exact Or.inr ⟨hw, hw'⟩
        · exact (hne (hw.trans hw'.symm)).elim
      · exact Set.disjoint_left.mp
          (section34_vertex_cells_disjoint_of_nonadjacent hframe ends (fun e => (hends e).2)
            hne hn) ((hout w hv).mp hx) ((hout w' hv).mp hx')
    · exact hCcLF.subset (fun w x hx =>
        (interior_subset : interior (Cc w) ⊆ Cc w) (hCpCc w hx))
    · intro e
      obtain ⟨x, hxA, hxB⟩ := hmeet e
      have hv := hlens e ⟨interior_subset hxA, interior_subset hxB⟩
      exact ⟨x, ((hlocalI e).1.symm.subset ⟨hxA, hv⟩).1,
        ((hlocalI e).2.symm.subset ⟨hxB, hv⟩).1⟩
    · intro e
      have hCV := (hcircleD e).trans (hDV e)
      have hcA := frontier_sides_of_inter_eq (hA e).isCompact.isClosed
        (hCp _).isCompact.isClosed (hV e) hCV (hlocal e).1.symm (hlocal e).2.symm
        (hinA e) (houtA e)
      have hcB := frontier_sides_of_inter_eq (hB e).isCompact.isClosed
        (hCp _).isCompact.isClosed (hV e) hCV (hlocal e).2.symm (hlocal e).1.symm
        (hinB e) (houtB e)
      exact ⟨(hcircleEq e).subset.trans hcA.1, (hcircleEq e).subset.trans hcA.2,
        (hcircleEq e).subset.trans hcB.1, (hcircleEq e).subset.trans hcB.2⟩
    · intro w x hx
      have hxp : x = p w := mem_singleton_iff.mp ((hpbody w).subset hx)
      subst x
      obtain ⟨v, hv⟩ := mem_iUnion.mp (hcover (hpg w))
      have hvw : v = w := by
        by_contra hne
        exact hmarked w v (fun he => hne he.symm) (interior_subset hv)
      exact hvw ▸ hv
    · intro w w' hne
      apply Set.disjoint_left.mpr
      intro x hx hxw
      have hxp : x = p w := mem_singleton_iff.mp ((hpbody w).subset hxw)
      exact hmarked w w' hne (hxp ▸ hx)
  intro x hx
  by_cases hv : x ∈ ⋃ e, V e
  · obtain ⟨e, he⟩ := mem_iUnion.mp hv
    rcases hgraph e ⟨hx, he⟩ with ha | hb
    · exact mem_iUnion.mpr ⟨(ends e).1, ((hlocalI e).1.symm.subset ⟨ha, he⟩).1⟩
    · exact mem_iUnion.mpr ⟨(ends e).2, ((hlocalI e).2.symm.subset ⟨hb, he⟩).1⟩
  · have hnotD : x ∉ ⋃ e, src (.splitDisk e) := by
      intro hxD
      obtain ⟨e, he⟩ := mem_iUnion.mp hxD
      exact hv (mem_iUnion.mpr ⟨e, hDV e he⟩)
    obtain ⟨w, hw⟩ := mem_iUnion.mp
      ((section34_graph_subset_vertex_interiors_union_splitDisks hU hframe hN hx).resolve_right
        hnotD)
    have hfin : {e | w = (ends e).1 ∨ w = (ends e).2}.Finite := by
      have h₀ := finite_splitDisk_of_section34CutFrame hframe (fun e => (ends e).1)
        (fun e => (hends e).2.2.subset.trans inter_subset_left) w
      have h₁ := finite_splitDisk_of_section34CutFrame hframe (fun e => (ends e).2)
        (fun e => (hends e).2.2.subset.trans inter_subset_right) w
      convert h₀.union h₁ using 1
      ext e
      simp only [mem_ofPred_eq, mem_union, eq_comm]
    let L := ⋃ (e) (_ : w = (ends e).1 ∨ w = (ends e).2), K e
    have hL : IsClosed L := hfin.isClosed_biUnion (fun e _ => (hK e).isClosed)
    have hxL : x ∉ L := by
      intro hxL
      obtain ⟨e, -, he⟩ := mem_iUnion₂.mp hxL
      exact hv (mem_iUnion.mpr ⟨e, hKV e he⟩)
    refine mem_iUnion.mpr ⟨w, interior_maximal ?_
      (isOpen_interior.inter hL.isOpen_compl) ⟨hw, hxL⟩⟩
    rintro y ⟨hy, hyL⟩
    exact ⟨y, interior_subset hy, hfix w hyL⟩

theorem exists_section34_pierced_vertex_cells
    {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [HasGroupoid M (plGroupoid 3)]
    {U : Set M} {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M U}
    {src srcBd : Section34CutLabelOf 𝒦 𝒦' → Set M}
    (hU : IsOpen U) (hframe : Section34CutFrame U 𝒦 𝒦' src srcBd)
    (hN : IsLocallyFiniteRegularNeighborhoodOf (n := 3)
      (section34CutNeighborhood src) (graphSkeletonSpace 𝒦) U)
    (ends : Section34EdgeIndex 𝒦 𝒦' →
      Section34VertexIndex 𝒦 𝒦' × Section34VertexIndex 𝒦 𝒦')
    (hends : ∀ e, (ends e).1 ≠ (ends e).2 ∧
      (e.1 : Set Ea) = ((ends e).1.1 : Set Ea) ∪ ((ends e).2.1 : Set Ea) ∧
      src (.splitDisk e) = src (.vertexBall (ends e).1) ∩ src (.vertexBall (ends e).2))
    (Cc : Section34VertexIndex 𝒦 𝒦' → Set M)
    (hCc : ∀ w, src (.vertexBall w) ⊆ interior (Cc w))
    (hCcLF : LocallyFinite fun w => {x : U | (x : M) ∈ Cc w})
    (O : Section34EdgeIndex 𝒦 𝒦' → Set M)
    (hO : ∀ e, IsOpen (O e)) (hDO : ∀ e, src (.splitDisk e) ⊆ O e)
    (hdisj : Pairwise (Disjoint on O)) :
    ∃ Cp : Section34VertexIndex 𝒦 𝒦' → Set M,
      (∀ w, IsPLCellOn 3 (Cp w) (frontier (Cp w))) ∧
      (∀ e, IsPolyhedralSphere (n := 3) 1
          (frontier (Cp (ends e).1) ∩ frontier (Cp (ends e).2)) ∧
        frontier (Cp (ends e).1) ∩ frontier (Cp (ends e).2) ⊆ src (.splitDisk e)) ∧
      (∀ w w', w ≠ w' → (¬ ∃ e : Section34EdgeIndex 𝒦 𝒦',
          (w = (ends e).1 ∧ w' = (ends e).2) ∨ (w = (ends e).2 ∧ w' = (ends e).1)) →
        Disjoint (Cp w) (Cp w')) ∧
      (∀ w, Cp w ⊆ interior (Cc w)) ∧
      graphSkeletonSpace 𝒦 ⊆ ⋃ w, interior (Cp w) ∧
      (LocallyFinite fun w => {x : U | (x : M) ∈ Cp w}) ∧
      (∀ e, Cp (ends e).1 ∩ Cp (ends e).2 ⊆ O e) ∧
      (∀ e, (interior (Cp (ends e).1) ∩ interior (Cp (ends e).2)).Nonempty) ∧
      (∀ w, simplexBody 𝒦' w.1 ⊆ interior (Cp w)) ∧
      ∀ w w', w ≠ w' → Disjoint (Cp w') (simplexBody 𝒦' w.1) := by
  obtain ⟨Cp, hCp, hc, hn, hC, hg, hLF, hl, hm, -, hp, hforeign⟩ :=
    exists_section34_crossing_pierced_vertex_cells hU hframe hN ends hends Cc hCc hCcLF
      O hO hDO hdisj
  exact ⟨Cp, hCp, hc, hn, hC, hg, hLF, hl, hm, hp, hforeign⟩

theorem exists_section34_unmarked_vertex_cells
    {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [HasGroupoid M (plGroupoid 3)]
    {U : Set M} {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M U}
    {src srcBd : Section34CutLabelOf 𝒦 𝒦' → Set M}
    (hU : IsOpen U) (hframe : Section34CutFrame U 𝒦 𝒦' src srcBd)
    (hN : IsLocallyFiniteRegularNeighborhoodOf (n := 3)
      (section34CutNeighborhood src) (graphSkeletonSpace 𝒦) U)
    (ends : Section34EdgeIndex 𝒦 𝒦' →
      Section34VertexIndex 𝒦 𝒦' × Section34VertexIndex 𝒦 𝒦')
    (hends : ∀ e, (ends e).1 ≠ (ends e).2 ∧
      (e.1 : Set Ea) = ((ends e).1.1 : Set Ea) ∪ ((ends e).2.1 : Set Ea) ∧
      src (.splitDisk e) = src (.vertexBall (ends e).1) ∩ src (.vertexBall (ends e).2))
    (Cc : Section34VertexIndex 𝒦 𝒦' → Set M)
    (hCc : ∀ w, src (.vertexBall w) ⊆ interior (Cc w))
    (hCcLF : LocallyFinite fun w => {x : U | (x : M) ∈ Cc w})
    (O : Section34EdgeIndex 𝒦 𝒦' → Set M)
    (hO : ∀ e, IsOpen (O e)) (hDO : ∀ e, src (.splitDisk e) ⊆ O e)
    (hdisj : Pairwise (Disjoint on O)) :
    ∃ Cp : Section34VertexIndex 𝒦 𝒦' → Set M,
      (∀ w, IsPLCellOn 3 (Cp w) (frontier (Cp w))) ∧
      (∀ e, IsPolyhedralSphere (n := 3) 1
          (frontier (Cp (ends e).1) ∩ frontier (Cp (ends e).2)) ∧
        frontier (Cp (ends e).1) ∩ frontier (Cp (ends e).2) ⊆ src (.splitDisk e)) ∧
      (∀ w w', w ≠ w' → (¬ ∃ e : Section34EdgeIndex 𝒦 𝒦',
          (w = (ends e).1 ∧ w' = (ends e).2) ∨ (w = (ends e).2 ∧ w' = (ends e).1)) →
        Disjoint (Cp w) (Cp w')) ∧
      (∀ w, Cp w ⊆ interior (Cc w)) ∧
      graphSkeletonSpace 𝒦 ⊆ ⋃ w, interior (Cp w) ∧
      (LocallyFinite fun w => {x : U | (x : M) ∈ Cp w}) ∧
      (∀ e, Cp (ends e).1 ∩ Cp (ends e).2 ⊆ O e) ∧
      ∀ e, (interior (Cp (ends e).1) ∩ interior (Cp (ends e).2)).Nonempty := by
  obtain ⟨Cp, hCp, hc, hn, hC, hg, hLF, hl, hm, -, -⟩ :=
    exists_section34_pierced_vertex_cells hU hframe hN ends hends Cc hCc hCcLF O hO hDO hdisj
  exact ⟨Cp, hCp, hc, hn, hC, hg, hLF, hl, hm⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34PiercedVertexCells.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34VertexPreparation.lean ======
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

theorem exists_section34VertexPreparation [T2Space M₁] [SecondCountableTopology M₁]
    [SecondCountableTopology M₂] [HasGroupoid M₁ (plGroupoid 3)] [HasGroupoid M₂ (plGroupoid 3)]
    (hU : IsOpen U) (hh : Topology.IsEmbedding (U.domRestrict h))
    (hframe : Section34CutFrame U 𝒦 𝒦' src srcBd)
    (hN : IsLocallyFiniteRegularNeighborhoodOf (n := 3) (section34CutNeighborhood src)
      (graphSkeletonSpace 𝒦) U)
    (hQint : ∀ w, h '' src (Section34Label.vertexBall w) ⊆ interior (Q w))
    (hCchart : ∀ w : Section34VertexIndex 𝒦 𝒦', ∃ c ∈ (plGroupoid 3).maximalAtlas M₂,
      h '' src (Section34Label.vertexBall w) ⊆ c.source) :
    ∃ (Cp CpBd Cc CcBd Kcore : Section34VertexIndex 𝒦 𝒦' → Set M₁)
      (ends : Section34EdgeIndex 𝒦 𝒦' →
        Section34VertexIndex 𝒦 𝒦' × Section34VertexIndex 𝒦 𝒦')
      (Sn Tn Aa Ab₀ Ab₁ Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ : Section34EdgeIndex 𝒦 𝒦' → Set M₁)
      (ε : Section34VertexIndex 𝒦 𝒦' → ℝ),
      Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
        Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε := by
  let _ := (inferInstance : SecondCountableTopology M₂)
  let _ := (inferInstance : HasGroupoid M₂ (plGroupoid 3))
  let _ := (inferInstance : FiniteDimensional ℝ Ea)
  obtain ⟨ends, hends⟩ := exists_section34_edge_ends hframe
  obtain ⟨diskO, hdiskO⟩ := exists_section34_splitDisk_neighborhoods hU hh hframe
  obtain ⟨Cc, hcc, hsrcCc, hCcU, hQ, hchart, hLFU⟩ :=
    exists_section34_chart_local_enlargements hU
      (continuousOn_iff_continuous_domRestrict.mpr hh.continuous) hframe hQint hCchart
  let CcBd := fun w => frontier (Cc w)
  have hLF : ∀ x ∈ ⋃ w, Cc w, ∃ V ∈ 𝓝 x, {w | (Cc w ∩ V).Nonempty}.Finite := by
    intro x hx
    obtain ⟨w, hw⟩ := mem_iUnion.mp hx
    exact hLFU x (hCcU w hw)
  have hCcLF : LocallyFinite fun w => {x : U | (x : M₁) ∈ Cc w} := by
    intro x
    obtain ⟨V, hV, hfin⟩ := hLFU x x.2
    refine ⟨Subtype.val ⁻¹' V, continuous_subtype_val.continuousAt hV, hfin.subset ?_⟩
    rintro w ⟨y, hyC, hyV⟩
    exact ⟨y, hyC, hyV⟩
  obtain ⟨Cp, hcp, hcircle, hnonadj, hCpCc, hcover, hCpLF, hlensO, -, hcross, hvertex, hvdisj⟩ :=
    exists_section34_crossing_pierced_vertex_cells hU hframe hN ends hends Cc hsrcCc hCcLF
      diskO hdiskO.1 hdiskO.2.1 hdiskO.2.2.2.2
  let CpBd := fun w => frontier (Cp w)
  have hsub : ∀ w, src (.vertexBall w) ⊆ Cc w ∧ Cp w ⊆ Cc w ∧ Cc w ⊆ U :=
    fun w => ⟨(hsrcCc w).trans interior_subset, (hCpCc w).trans interior_subset, hCcU w⟩
  have hlens (e d) (hed : e ≠ d) : Disjoint (Cp (ends e).1 ∩ Cp (ends e).2)
      (Cp (ends d).1 ∩ Cp (ends d).2) :=
    (hdiskO.2.2.2.2 hed).mono (hlensO e) (hlensO d)
  have hCpU : ∀ w, Cp w ⊆ U := fun w => (hsub w).2.1.trans (hsub w).2.2
  obtain ⟨Kcore, hcore, hcoreCover⟩ :=
    exists_section34_graph_cores_of_isPLCellOn hcp hCpU hvertex hcover
  have hcoreI (w) : IsCompact (Kcore w) ∧ Kcore w ⊆ interior (Cp w) := by
    refine ⟨(hcore w).1, ?_⟩
    rw [← (hcp w).sdiff_boundary_eq_interior]
    exact (hcore w).2.2
  obtain ⟨tubeO, htubeOpen, hcircleO, htubeCc, htubeU, htubeLF, htubeDisj,
    htubeGraph, htubeCore, htubeForeign⟩ := exists_section34_piercing_circle_neighborhoods
      hU ends Cp CpBd Cc Kcore hcp hCpU hCpCc hcover hCpLF hcoreI hnonadj
      diskO hdiskO.1 hdiskO.2.2.2.1 hdiskO.2.2.2.2 hlensO
  have exists_marked_nested_piercing_annuli :
      ∃ (Sn Tn Aa Ab₀ Ab₁ Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ : Section34EdgeIndex 𝒦 𝒦' → Set M₁),
      (∀ e, IsLocallyFiniteRegularNeighborhoodOf (n := 3) (Sn e)
            (CpBd (ends e).1 ∩ CpBd (ends e).2) U ∧
          IsLocallyFiniteRegularNeighborhoodOf (n := 3) (Tn e)
            (CpBd (ends e).1 ∩ CpBd (ends e).2) U) ∧
      (∀ e, Tn e ⊆ interior (Sn e) ∧ IsTopologicalSolidTorus (Sn e) ∧
          IsTopologicalSolidTorus (Tn e)) ∧
      (∀ e, Sn e ⊆ tubeO e) ∧
      (∀ e, Aa e = CpBd (ends e).1 ∩ Tn e ∧ IsAnnulusOn (Aa e) (Ab₀ e) (Ab₁ e)) ∧
      (∀ e, Bb e ⊆ CpBd (ends e).2 ∧ IsAnnulusOn (Bb e) (Bb₀ e) (Bb₁ e)) ∧
      (∀ e, Tn e ∩ CpBd (ends e).2 ⊆ Bb e \ (Bb₀ e ∪ Bb₁ e)) ∧
      (∀ e, Bb e ⊆ interior (Sn e) ∧ Bb₀ e ∪ Bb₁ e ⊆ Sn e \ Tn e) ∧
      (∀ e, IsAnnulusOn (Bc e) (Bc₀ e) (Bc₁ e) ∧ Bc e ⊆ Bb e ∩ interior (Tn e)) ∧
      (∀ e, CpBd (ends e).1 ∩ CpBd (ends e).2 ⊆ Bc e \ (Bc₀ e ∪ Bc₁ e)) ∧
      (∀ e, Ab₀ e ⊆ interior (Cp (ends e).2) ∧ Ab₁ e ∩ Cp (ends e).2 = ∅) ∧
      (∀ e, (∃ y₀ ∈ Bb e ∩ Cp (ends e).1, ∀ z ∈ Bb e ∩ Cp (ends e).1, z ∉ Tn e →
            z ∈ connectedComponentIn (Bb e ∩ Cp (ends e).1) y₀) ∧
          ∃ y₀ ∈ Bb e \ Cp (ends e).1, ∀ z ∈ Bb e \ Cp (ends e).1, z ∉ Tn e →
            z ∈ connectedComponentIn (Bb e \ Cp (ends e).1) y₀) := by
    have hex (e) := hN.1.exists_marked_nested_piercing_annuli hU (hcircle e).1
      (hcc (ends e).1).isPolyhedralBall (hCcU (ends e).1)
      ((hcircle e).2.trans (((hends e).2.2.subset.trans inter_subset_left).trans (hsrcCc _)))
      (htubeOpen e) (hcircleO e)
      (hcp (ends e).1).isPolyhedralSphere_boundary (hcp (ends e).2).isPolyhedralSphere_boundary
      ((hcp (ends e).1).boundary_subset.trans (hCpU _))
      ((hcp (ends e).2).boundary_subset.trans (hCpU _))
      inter_subset_left inter_subset_right (hcp (ends e).1).isCompact.isClosed
      (hcp (ends e).2).isCompact.isClosed rfl (inter_comm _ _)
      (hcross e).1 (hcross e).2.1 (hcross e).2.2.1 (hcross e).2.2.2
    choose Sn Tn Aa Ab₀ Ab₁ Bb Bb₀ Bb₁ Bc Bc₀ Bc₁
      hS hT hTS htS htT hSO hAa hBb htb hbs hbc hcirclebc hab hcompIn hcompOut using hex
    refine ⟨Sn, Tn, Aa, Ab₀, Ab₁, Bb, Bb₀, Bb₁, Bc, Bc₀, Bc₁,
      fun e => ⟨hS e, hT e⟩, fun e => ⟨hTS e, htS e, htT e⟩, hSO,
      fun e => ⟨(hAa e).1, (hAa e).2.1⟩, hBb, htb, hbs, hbc, hcirclebc, hab, ?_⟩
    intro e
    obtain ⟨y₀, hy₀⟩ := (hcompIn e).nonempty
    obtain ⟨y₁, hy₁⟩ := (hcompOut e).nonempty
    exact ⟨⟨y₀, hy₀, fun _ hz _ =>
      (hcompIn e).isPreconnected.subset_connectedComponentIn hy₀ Subset.rfl hz⟩,
      ⟨y₁, hy₁, fun _ hz _ =>
        (hcompOut e).isPreconnected.subset_connectedComponentIn hy₁ Subset.rfl hz⟩⟩
  obtain ⟨Sn, Tn, Aa, Ab₀, Ab₁, Bb, Bb₀, Bb₁, Bc, Bc₀, Bc₁,
    hreg, htorus', hSnO, haa, hbb, htb, hbs, hbc, hcirclebc, hab, hcomp⟩ :=
    exists_marked_nested_piercing_annuli
  have htorus (e) : Tn e ⊆ interior (Sn e) ∧ IsTopologicalSolidTorus (Sn e) ∧
      IsTopologicalSolidTorus (Tn e) ∧ Disjoint (Sn e) (graphSkeletonSpace 𝒦) :=
    ⟨(htorus' e).1, (htorus' e).2.1, (htorus' e).2.2,
      (htubeGraph e).mono_left (hSnO e)⟩
  have hincident (e) (w) (hw : w = (ends e).1 ∨ w = (ends e).2) : Sn e ⊆ Cc w := by
    intro x hx
    have hC := (htubeCc e (hSnO e hx)).2
    rcases hw with rfl | rfl
    · exact interior_subset hC.1
    · exact interior_subset hC.2
  have htubes (e d) (hed : e ≠ d) : Disjoint (Sn e) (Sn d) :=
    (htubeDisj hed).mono (hSnO e) (hSnO d)
  have hSnLF : LocallyFinite fun e => {x : U | (x : M₁) ∈ Sn e} :=
    htubeLF.subset (fun e _ hx => hSnO e hx)
  have hSnK (e w) : Disjoint (Sn e) (Kcore w) := (htubeCore e w).mono_left (hSnO e)
  have hSnBd (e w) (hw₀ : w ≠ (ends e).1) (hw₁ : w ≠ (ends e).2) :
      Disjoint (Sn e) (CpBd w) :=
    (htubeForeign e w hw₀ hw₁).mono (hSnO e) (hcp w).boundary_subset
  have hgen (e) : CarriesFundamentalGroupOnto (Ab₀ e) (Tn e) ∧
      CarriesFundamentalGroupOnto (Ab₁ e) (Tn e) ∧
      CarriesFundamentalGroupOnto (Ab₀ e) (Sn e) := by
    have hJ : (CpBd (ends e).1 ∩ CpBd (ends e).2).Nonempty := by
      obtain ⟨P, hP⟩ := (hcircle e).1
      obtain ⟨x, hx⟩ := hP.nonempty
      exact ⟨P.piece.map x, P.piece.bijOn.mapsTo hx⟩
    have hTgen := (hreg e).2.carriesFundamentalGroupOnto
    have hSgen := (hreg e).1.carriesFundamentalGroupOnto
    have hJA : CpBd (ends e).1 ∩ CpBd (ends e).2 ⊆ Aa e := by
      rw [(haa e).1]
      exact fun x hx => ⟨hx.1, hTgen.1 hx⟩
    have hAT : Aa e ⊆ Tn e := by
      rw [(haa e).1]
      exact inter_subset_right
    obtain ⟨hzero, hone⟩ := (haa e).2.boundaries_carry_of_core hTgen hJ hJA hAT
    exact ⟨hzero, hone, ((haa e).2.boundaries_carry_of_core hSgen hJ hJA
      (hAT.trans ((htorus e).1.trans interior_subset))).1⟩
  have exists_vertex_scales_with_sum_margins :
      ∃ μ : Section34VertexIndex 𝒦 𝒦' → ℝ,
      (∀ w, 0 < μ w) ∧
      (∀ w, ∀ x ∈ Cc w, Metric.ball (h x) (μ w) ⊆ interior (Q w)) ∧
      (∀ e, ∀ x ∈ Sn e, Metric.ball (h x) (μ (ends e).1 + μ (ends e).2) ⊆
          interior (Q (ends e).1) ∩ interior (Q (ends e).2)) ∧
      (∀ w, ∀ x ∈ CcBd w, ∀ y ∈ h '' simplexBody 𝒦' w.1, μ w < dist (h x) y) ∧
      (∀ w, ∀ x ∈ CpBd w, ∀ y ∈ h '' simplexBody 𝒦' w.1, μ w < dist (h x) y) ∧
      (∀ e, ∀ x ∈ Bb₀ e ∪ Bb₁ e, ∀ y ∈ Tn e,
          μ (ends e).1 + μ (ends e).2 < dist (h x) (h y)) ∧
      (∀ e, ∀ x ∈ CpBd (ends e).1 \ (Aa e \ (Ab₀ e ∪ Ab₁ e)), ∀ y ∈ CpBd (ends e).2,
          μ (ends e).1 + μ (ends e).2 < dist (h x) (h y)) ∧
      (∀ e, ∀ x ∈ CpBd (ends e).1, ∀ y ∈ CpBd (ends e).2 \ (Bb e \ (Bb₀ e ∪ Bb₁ e)),
          μ (ends e).1 + μ (ends e).2 < dist (h x) (h y)) ∧
      (∀ e, ∀ x ∈ Ab₁ e, ∀ y ∈ Cp (ends e).2,
          μ (ends e).1 + μ (ends e).2 < dist (h x) (h y)) ∧
      (∀ e, ∀ x ∈ Bb e, ∀ y ∈ Cc (ends e).1 \ interior (Sn e),
          μ (ends e).1 + μ (ends e).2 < dist (h x) (h y)) ∧
      (∀ e, ∀ x ∈ Bc₀ e ∪ Bc₁ e, ∀ y ∈ Sn e \ interior (Tn e),
          μ (ends e).1 + μ (ends e).2 < dist (h x) (h y)) ∧
      (∀ e, ∀ w, w = (ends e).1 ∨ w = (ends e).2 →
          ∀ x ∈ Sn e, ∀ y ∈ graphSkeletonSpace 𝒦, μ w < dist (h x) (h y)) ∧
      (∀ e w, ∀ x ∈ Sn e, ∀ y ∈ simplexBody 𝒦' w.1,
          μ (ends e).1 + μ w < dist (h x) (h y)) ∧
      (∀ e w, w ≠ (ends e).1 → w ≠ (ends e).2 → ∀ x ∈ Sn e, ∀ y ∈ CpBd w,
          μ (ends e).1 + μ w < dist (h x) (h y)) ∧
      (∀ w w', Disjoint (Cp w) (Cp w') → ∀ x ∈ Cp w, ∀ y ∈ Cp w',
          μ w + μ w' < dist (h x) (h y)) ∧
      (∀ e d, e ≠ d → ∀ x ∈ Sn e, ∀ y ∈ Sn d,
          μ (ends e).1 + μ (ends d).1 < dist (h x) (h y)) ∧
      (∀ e w, ∀ x ∈ Sn e, ∀ y ∈ Kcore w, μ (ends e).1 + μ w < dist (h x) (h y)) ∧
      (∀ w w', w ≠ w' → ∀ x ∈ Cp w', ∀ y ∈ simplexBody 𝒦' w.1, μ w' < dist (h x) (h y)) := by
    obtain ⟨cap, margin, hcap, hmargin, hball, hballSum, hccDist, hcpDist, hbbDist,
      haaDist, hbbDist', habDist, hbccDist, hbcsDist⟩ := exists_section34_local_margins
      hh hcc hcp (fun w => (hsub w).2.2) hCpCc hvertex hQ
      (fun e => (htorus e).2.1) (fun e => (htorus e).2.2.1)
      (fun e => (htorus e).1) hincident haa hbb htb hbs hbc hcirclebc hab
    have hSnCompact (e) : IsCompact (Sn e) := by
      obtain ⟨φ⟩ := (htorus e).2.1
      have : CompactSpace (Sn e) := φ.symm.compactSpace
      exact isCompact_iff_compactSpace.mpr inferInstance
    have hSnU (e) : Sn e ⊆ U :=
      (hincident e _ (Or.inl rfl)).trans (hsub _).2.2
    obtain ⟨μ, hμ, hμcap, hμmargin, hgraph, hmarks, hforeign, hcells, htubedist,
      hcoredist, hvertexdist⟩ := exists_section34_separation_margins hh
      (fun e => (hends e).2.1) hcp hCpU hCpLF hSnCompact hSnU hSnLF hcore hcoreCover
      hSnK hSnBd htubes hvdisj cap hcap margin hmargin
    refine ⟨μ, hμ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hgraph, hmarks,
      hforeign, hcells, htubedist, hcoredist, hvertexdist⟩
    · intro w x hx
      exact (Metric.ball_subset_ball (hμcap w).le).trans (hball w x hx)
    · intro e x hx
      exact (Metric.ball_subset_ball (hμmargin e).le).trans (hballSum e x hx)
    · intro w x hx y hy
      exact (hμcap w).trans (hccDist w x hx y hy)
    · intro w x hx y hy
      exact (hμcap w).trans (hcpDist w x hx y hy)
    · intro e x hx y hy
      exact (hμmargin e).trans (hbbDist e x hx y hy)
    · intro e x hx y hy
      exact (hμmargin e).trans (haaDist e x hx y hy)
    · intro e x hx y hy
      exact (hμmargin e).trans (hbbDist' e x hx y hy)
    · intro e x hx y hy
      exact (hμmargin e).trans (habDist e x hx y hy)
    · intro e x hx y hy
      exact (hμmargin e).trans (hbccDist e x hx y hy)
    · intro e x hx y hy
      exact (hμmargin e).trans (hbcsDist e x hx y hy)
  obtain ⟨μ, hμ, hball, hballSum, hccDist, hcpDist, hbbDist, haaDist, hbbDist', habDist,
    hbccDist, hbcsDist, hgraphDist, hmarkDist, hforeignDist, hdisjDist, hsnDist,
    hcoreDist, hvertexDist⟩ := exists_vertex_scales_with_sum_margins
  obtain ⟨δ, hδ, hδμ, hstable⟩ := exists_core_stability_scales_lt hh hcp hCpU
    (fun w => (hcore w).1) (fun w => (hcore w).2.2) hμ
  obtain ⟨ε, hε, hεδ, hoverlap⟩ :=
    exists_section34_overlap_isolation_scales hU hh (fun e => (hends e).2.1)
      (fun w => (hcp w).isCompact) hCpU hCpLF hlens δ hδ
  have hεμ (w : Section34VertexIndex 𝒦 𝒦') : ε w ≤ μ w :=
    (hεδ w).le.trans (hδμ w).le
  have hsum (v w : Section34VertexIndex 𝒦 𝒦') : ε v + ε w ≤ μ v + μ w :=
    add_le_add (hεμ v) (hεμ w)
  refine ⟨Cp, CpBd, Cc, CcBd, Kcore, ends, Sn, Tn, Aa, Ab₀, Ab₁, Bb, Bb₀, Bb₁,
    Bc, Bc₀, Bc₁, ε, hε, hcc, hsub, hchart, hcp, hvertex, hQ, hLF, hends, hcircle,
    hreg, htorus, hincident, htubes, haa, hbb, htb, hbs, hbc, hcirclebc, hab, hcomp, hgen,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hcore, hcoreCover,
    ?_, ?_, ?_, hnonadj, hoverlap⟩
  · intro w x hx
    exact (Metric.ball_subset_ball (hεμ w)).trans (hball w x hx)
  · intro e x hx
    exact (Metric.ball_subset_ball (hsum _ _)).trans (hballSum e x hx)
  · intro w x hx y hy
    exact (hεμ w).trans_lt (hccDist w x hx y hy)
  · intro w x hx y hy
    exact (hεμ w).trans_lt (hcpDist w x hx y hy)
  · intro e x hx y hy
    exact (hsum _ _).trans_lt (hbbDist e x hx y hy)
  · intro e x hx y hy
    exact (hsum _ _).trans_lt (haaDist e x hx y hy)
  · intro e x hx y hy
    exact (hsum _ _).trans_lt (hbbDist' e x hx y hy)
  · intro e x hx y hy
    exact (hsum _ _).trans_lt (habDist e x hx y hy)
  · intro e x hx y hy
    exact (hsum _ _).trans_lt (hbccDist e x hx y hy)
  · intro e x hx y hy
    exact (hsum _ _).trans_lt (hbcsDist e x hx y hy)
  · intro e w hw x hx y hy
    exact (hεμ w).trans_lt (hgraphDist e w hw x hx y hy)
  · intro e w x hx y hy
    exact (hsum _ _).trans_lt (hmarkDist e w x hx y hy)
  · intro e w hwa hwb x hx y hy
    exact (hsum _ _).trans_lt (hforeignDist e w hwa hwb x hx y hy)
  · intro w w' hw x hx y hy
    exact (hsum _ _).trans_lt (hdisjDist w w' hw x hx y hy)
  · intro e d hed x hx y hy
    exact (hsum _ _).trans_lt (hsnDist e d hed x hx y hy)
  · intro w F hF hclose
    exact hstable w F hF fun x hx => (hclose x hx).trans (hεδ w)
  · intro e w x hx y hy
    exact (hsum _ _).trans_lt (hcoreDist e w x hx y hy)
  · intro w w' hww x hx y hy
    exact (hεμ w').trans_lt (hvertexDist w w' hww x hx y hy)

end Leaves

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34VertexPreparation.lean ======
