-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/CircleMarkedArcs.lean, DifferentialGeometry/Topology/PiecewiseLinear/TorusMixedAnnulus.lean, DifferentialGeometry/Topology/PiecewiseLinear/SolidTorusSeparatingSubsurface.lean, DifferentialGeometry/Topology/PiecewiseLinear/CompactSubsurfaceNeighborhood.lean, DifferentialGeometry/Topology/PiecewiseLinear/PolygonCycleResolution.lean, DifferentialGeometry/Topology/PiecewiseLinear/MaximalPolygonHomologyImage.lean, DifferentialGeometry/Topology/PiecewiseLinear/FrontierCycleCut.lean, DifferentialGeometry/Topology/PiecewiseLinear/PolygonCarrierOfSpine.lean, DifferentialGeometry/Topology/PiecewiseLinear/CanonicalTowerPolygonCarriers.lean, DifferentialGeometry/Topology/PiecewiseLinear/CanonicalTowerEssentialSeams.lean, DifferentialGeometry/Topology/PiecewiseLinear/CanonicalTowerMixedAnnulus.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.CircleArcs
import Submission.DG.Topology.PiecewiseLinear.IntervalHomeomorph
import Submission.DG.Topology.PiecewiseLinear.EssentialPolygonProductCoordinates
import Submission.DG.Topology.PiecewiseLinear.CanonicalTowerSeams
import Submission.DG.Topology.PiecewiseLinear.BallHomotopy
import Submission.DG.Topology.PiecewiseLinear.DisjointRimDiskFamily
import Submission.DG.Topology.PiecewiseLinear.GlobalSolidTorusLongitude
import Submission.DG.Topology.PiecewiseLinear.SurfaceDiskDisplacement
import Submission.DG.Topology.PiecewiseLinear.TorusSubsurfaceHomologyRange
import Submission.DG.Topology.PiecewiseLinear.ComponentComplex
import Submission.DG.Topology.PiecewiseLinear.Exhaustion
import Submission.DG.Topology.PiecewiseLinear.ManifoldSubcomplexBoundary
import Submission.DG.Topology.PiecewiseLinear.OneManifoldClassification
import Submission.DG.Topology.PiecewiseLinear.SurfaceSpanningTrees
import Submission.DG.Topology.Homology.CompactChainSupport
import Submission.DG.Topology.PiecewiseLinear.NonseparatingPolygonHomologySummand
import Submission.DG.Topology.PiecewiseLinear.ExistsGeneralPositionSolidTorusRelative
import Submission.DG.Topology.PiecewiseLinear.TorusSubsurfaceCarrier
import Submission.DG.Topology.PiecewiseLinear.FirstHomologyCarrying
import Submission.DG.Topology.PiecewiseLinear.GeneralPosition
import Submission.DG.Topology.PiecewiseLinear.MayerVietorisSubcomplexDifference
import Submission.DG.Topology.PiecewiseLinear.SubcomplexComplement
import Submission.DG.Topology.PiecewiseLinear.SolidTorusHurewiczOne
import Submission.DG.Topology.PiecewiseLinear.SolidTorusInteriorHomology
import Submission.DG.Topology.PiecewiseLinear.CanonicalTowerFiniteWindow
import Submission.DG.Topology.PiecewiseLinear.IsSpineRevolutionOfOfMemCellInterior
import Submission.DG.Topology.PiecewiseLinear.Section34OuterTorusTransport
import Submission.DG.Topology.PiecewiseLinear.TorusTraceCircles
import Submission.DG.Topology.PiecewiseLinear.PLAnnulusReversal
import Submission.DG.Topology.PiecewiseLinear.SurfaceSeamDeletion

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/CircleMarkedArcs.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem IsPLSphere.exists_arc_between_marks_of_ne_colors
    {Q : Set E} (hQ : IsPLSphere 1 Q) {ι κ : Type*} [Finite ι]
    (q : ι → E) (hq : ∀ i, q i ∈ Q) (hinj : Function.Injective q) (c : ι → κ)
    {i₀ j₀ : ι} (hc : c i₀ ≠ c j₀) :
    ∃ (i j : ι) (β : ℝ → E), c i ≠ c j ∧
      IsPLHomeomorphOn β (Icc 0 1) (β '' Icc 0 1) ∧
      β 0 = q i ∧ β 1 = q j ∧ β '' Icc 0 1 ⊆ Q ∧
      (∀ k, q k ∉ β '' Ioo 0 1) ∧ IsClosed (Q \ β '' Ioo 0 1) := by
  have hij₀ : i₀ ≠ j₀ := fun h => hc (congrArg c h)
  obtain ⟨A, B, γ, δ, hγ, hδ, hγ₀, hγ₁, -, -, hAB, hAiB⟩ :=
    exists_arc_decomposition_of_isPLSphere_one hQ (hq i₀) (hq j₀) (hinj.ne hij₀)
  have hγinj := hγ.bijOn.injOn
  let T : Set ℝ := {t | t ∈ Icc (0 : ℝ) 1 ∧ ∃ k, q k = γ t}
  have hTfin : T.Finite := by
    refine Set.Finite.of_finite_image ((Set.finite_range q).subset ?_)
      (hγinj.mono fun t ht => ht.1)
    rintro _ ⟨t, ⟨-, k, hk⟩, rfl⟩
    exact ⟨k, hk⟩
  have h0T : (0 : ℝ) ∈ T := ⟨⟨le_rfl, zero_le_one⟩, i₀, hγ₀.symm⟩
  have h1T : (1 : ℝ) ∈ T := ⟨⟨zero_le_one, le_rfl⟩, j₀, hγ₁.symm⟩
  obtain ⟨b, ⟨hbT, j, hj, hjc⟩, hbmin⟩ :=
    Set.exists_min_image {t | t ∈ T ∧ ∃ k, q k = γ t ∧ c k ≠ c i₀} id
      (hTfin.subset fun _ ht => ht.1) ⟨1, h1T, j₀, hγ₁.symm, hc.symm⟩
  have hb0 : 0 < b := by
    by_contra h
    have hb : b = 0 := le_antisymm (not_lt.mp h) hbT.1.1
    exact hjc (congrArg c (hinj (hj.trans (hb ▸ hγ₀))))
  obtain ⟨a, ⟨haT, hab⟩, hamax⟩ :=
    Set.exists_max_image {t | t ∈ T ∧ t < b} id
      (hTfin.subset fun _ ht => ht.1) ⟨0, h0T, hb0⟩
  obtain ⟨i, hi⟩ := haT.2
  have hic : c i = c i₀ := by
    by_contra h
    have hba : b ≤ a := hbmin a ⟨haT, i, hi, h⟩
    exact (not_le_of_gt hab) hba
  have hcolors : c i ≠ c j := fun hij => hjc (hij.symm.trans hic)
  have hsubI : Icc a b ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc haT.1.1 hbT.1.2
  obtain ⟨σ, hσ, hσ₀, hσ₁⟩ :=
    exists_isPLHomeomorphOn_Icc_map_endpoints (by norm_num : (0 : ℝ) < 1) hab
  have hγab := hγ.restrict (isHPolytope_Icc (a := a) (b := b)).isPolyhedron hsubI
  have hβ := hσ.trans hγab
  have hβIoo : (γ ∘ σ) '' Ioo 0 1 = γ '' Ioo a b := by
    rw [hβ.image_Ioo_eq_sdiff_endpoints (by norm_num : (0 : ℝ) < 1),
      hγab.image_Ioo_eq_sdiff_endpoints hab]
    simp only [Function.comp_apply, hσ₀, hσ₁]
  refine ⟨i, j, γ ∘ σ, hcolors, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hβ.image_eq]
    exact hβ
  · simpa only [Function.comp_apply, hσ₀] using hi.symm
  · simpa only [Function.comp_apply, hσ₁] using hj.symm
  · rw [hβ.image_eq, ← hAB]
    exact (image_mono hsubI).trans (hγ.image_eq.subset.trans subset_union_left)
  · intro k hk
    rw [hβIoo] at hk
    obtain ⟨t, ht, hkt⟩ := hk
    have htT : t ∈ T := ⟨hsubI (Ioo_subset_Icc_self ht), k, hkt.symm⟩
    have hta : t ≤ a := hamax t ⟨htT, ht.2⟩
    exact (not_le_of_gt ht.1) hta
  · have heq : Q \ (γ ∘ σ) '' Ioo 0 1 = B ∪ γ '' Icc 0 a ∪ γ '' Icc b 1 := by
      rw [hβIoo]
      ext z
      constructor
      · rintro ⟨hzQ, hzn⟩
        rw [← hAB] at hzQ
        rcases hzQ with hzA | hzB
        · obtain ⟨t, ht, rfl⟩ := hγ.bijOn.surjOn hzA
          by_cases hta : t ≤ a
          · exact Or.inl (Or.inr ⟨t, ⟨ht.1, hta⟩, rfl⟩)
          · by_cases htb : b ≤ t
            · exact Or.inr ⟨t, ⟨htb, ht.2⟩, rfl⟩
            · exact (hzn ⟨t, ⟨lt_of_not_ge hta, lt_of_not_ge htb⟩, rfl⟩).elim
        · exact Or.inl (Or.inl hzB)
      · rintro ((hzB | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩)
        · refine ⟨by rw [← hAB]; exact Or.inr hzB, ?_⟩
          rintro ⟨t, ht, rfl⟩
          have htI : t ∈ Icc (0 : ℝ) 1 := hsubI (Ioo_subset_Icc_self ht)
          have hmem : γ t ∈ A ∩ B := ⟨hγ.bijOn.mapsTo htI, hzB⟩
          rw [hAiB, ← hγ₀, ← hγ₁] at hmem
          rcases hmem with h0 | h1
          · have ht0 : t = 0 := hγinj htI ⟨le_rfl, zero_le_one⟩ h0
            linarith [ht.1, haT.1.1]
          · have ht1 : t = 1 := hγinj htI ⟨zero_le_one, le_rfl⟩ h1
            linarith [ht.2, hbT.1.2]
        · have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans haT.1.2⟩
          refine ⟨by rw [← hAB]; exact Or.inl (hγ.bijOn.mapsTo htI), ?_⟩
          rintro ⟨t', ht', hγt⟩
          have htt : t' = t := hγinj (hsubI (Ioo_subset_Icc_self ht')) htI hγt
          linarith [ht'.1, ht.2]
        · have htI : t ∈ Icc (0 : ℝ) 1 := ⟨hbT.1.1.trans ht.1, ht.2⟩
          refine ⟨by rw [← hAB]; exact Or.inl (hγ.bijOn.mapsTo htI), ?_⟩
          rintro ⟨t', ht', hγt⟩
          have htt : t' = t := hγinj (hsubI (Ioo_subset_Icc_self ht')) htI hγt
          linarith [ht'.2, ht.1]
    rw [heq]
    have hBc : IsClosed B :=
      ((isPLBall_Icc (by norm_num : (0 : ℝ) < 1)).of_isPLHomeomorphOn hδ).isPolyhedron.isClosed
    refine (hBc.union ?_).union ?_
    · exact (isCompact_Icc.image_of_continuousOn
        (hγ.isPiecewiseAffineOn.continuousOn.mono (Icc_subset_Icc le_rfl haT.1.2))).isClosed
    · exact (isCompact_Icc.image_of_continuousOn
        (hγ.isPiecewiseAffineOn.continuousOn.mono (Icc_subset_Icc hbT.1.1 le_rfl))).isClosed

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/CircleMarkedArcs.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/TorusMixedAnnulus.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem IsCombinatorialSolidTorus.exists_annulus_between_essential_circles_of_ne_colors
    {S : Set E3} (hS : IsCombinatorialSolidTorus S) {ι κ : Type*} [Finite ι]
    (G : ι → Set E3) (hG : ∀ i, IsPLSphere 1 (G i))
    (hGS : ∀ i, G i ⊆ frontier S) (hdisj : Pairwise fun i j => Disjoint (G i) (G j))
    (hess : ∀ i, ¬ boundsDiskIn (G i) (frontier S)) (c : ι → κ)
    {i₀ j₀ : ι} (hc : c i₀ ≠ c j₀) :
    ∃ (i j : ι) (B : Set E3), c i ≠ c j ∧ IsPLAnnulusWithEnds B (G i) (G j) ∧
      B ⊆ frontier S ∧ Disjoint (B \ (G i ∪ G j)) (⋃ k, G k) ∧
      IsClosed (frontier S \ (B \ (G i ∪ G j))) ∧ closure (B \ (G i ∪ G j)) = B ∧
      ∀ x ∈ B \ (G i ∪ G j),
        connectedComponentIn (frontier S \ ⋃ k, G k) x = B \ (G i ∪ G j) := by
  classical
  let _ := Fintype.ofFinite ι
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have hn : 1 < Fintype.card ι :=
    Fintype.one_lt_card_iff.mpr ⟨i₀, j₀, fun h => hc (congrArg c h)⟩
  obtain ⟨J, Q, f, q₀, hJ, hQ, hf, hq₀, hq₀inj, hlabel₀⟩ :=
    exists_product_coordinates_for_disjoint_essential_polygons hS (G ∘ e) hn
      (fun i => hG (e i)) (fun i => hGS (e i))
      (fun i j hij => hdisj (e.injective.ne hij)) (fun i => hess (e i))
  let q : ι → E3 := q₀ ∘ e.symm
  have hq : ∀ i, q i ∈ Q := fun i => hq₀ (e.symm i)
  have hqinj : Function.Injective q := hq₀inj.comp e.symm.injective
  have hlabel : ∀ i, G i = f '' (J ×ˢ {q i}) := fun i => by
    simpa only [q, Function.comp_apply, Equiv.apply_symm_apply] using hlabel₀ (e.symm i)
  obtain ⟨i, j, β, hcolors, hβ, hβ₀, hβ₁, hβQ, hmarks, hclosed⟩ :=
    hQ.exists_arc_between_marks_of_ne_colors q hq hqinj c hc
  let B := f '' (J ×ˢ (β '' Icc 0 1))
  let U := f '' (J ×ˢ (β '' Ioo 0 1))
  have hβpoly : IsPolyhedron (β '' Icc 0 1) :=
    ((isPLBall_Icc (by norm_num : (0 : ℝ) < 1)).of_isPLHomeomorphOn hβ).isPolyhedron
  have hρ : IsPLHomeomorphOn (f ∘ Prod.map id β) (J ×ˢ Icc 0 1) B :=
    (hJ.isPolyhedron.isPLHomeomorphOn_id.prodMap hβ).trans
      (hf.restrict (hJ.isPolyhedron.prod hβpoly) (prod_mono Subset.rfl hβQ))
  have hBann : IsPLAnnulusWithEnds B (G i) (G j) := by
    refine ⟨J, f ∘ Prod.map id β, hJ, hρ, ?_, ?_⟩
    · rw [image_comp, prodMap_image_prod, image_id, image_singleton, hβ₀, hlabel i]
    · rw [image_comp, prodMap_image_prod, image_id, image_singleton, hβ₁, hlabel j]
  have hBsub : B ⊆ frontier S :=
    (image_mono (prod_mono Subset.rfl hβQ)).trans hf.image_eq.subset
  have hUsub : U ⊆ B := image_mono (prod_mono Subset.rfl (image_mono Ioo_subset_Icc_self))
  have hinterior : B \ (G i ∪ G j) = U := by
    have hends : J ×ˢ {q i} ∪ J ×ˢ {q j} ⊆ J ×ˢ (β '' Icc 0 1) := by
      refine union_subset (prod_mono Subset.rfl ?_) (prod_mono Subset.rfl ?_)
      · exact singleton_subset_iff.mpr ⟨0, ⟨le_rfl, zero_le_one⟩, hβ₀⟩
      · exact singleton_subset_iff.mpr ⟨1, ⟨zero_le_one, le_rfl⟩, hβ₁⟩
    have hprod : J ×ˢ (β '' Ioo 0 1) =
        (J ×ˢ (β '' Icc 0 1)) \ (J ×ˢ {q i} ∪ J ×ˢ {q j}) := by
      rw [hβ.image_Ioo_eq_sdiff_endpoints (by norm_num : (0 : ℝ) < 1), hβ₀, hβ₁]
      ext p
      simp only [mem_prod, mem_sdiff, mem_union, mem_insert_iff, mem_singleton_iff]
      tauto
    change f '' (J ×ˢ (β '' Icc 0 1)) \ (G i ∪ G j) = _
    rw [hlabel i, hlabel j, ← image_union,
      ← (hf.bijOn.injOn.mono (prod_mono Subset.rfl hβQ)).image_sdiff_subset hends]
    exact congrArg (fun V => f '' V) hprod.symm
  have hUdis : Disjoint U (⋃ k, G k) := by
    apply disjoint_left.mpr
    rintro x ⟨p, hp, hpx⟩ hx
    obtain ⟨k, hk⟩ := mem_iUnion.mp hx
    rw [hlabel k] at hk
    obtain ⟨z, hz, hzx⟩ := hk
    have hpQ : p ∈ J ×ˢ Q := ⟨hp.1, hβQ ((image_mono Ioo_subset_Icc_self) hp.2)⟩
    have hzQ : z ∈ J ×ˢ Q := ⟨hz.1, (mem_singleton_iff.mp hz.2) ▸ hq k⟩
    have hzp := hf.bijOn.injOn hzQ hpQ (hzx.trans hpx.symm)
    exact hmarks k (by simpa only [← hzp, mem_singleton_iff.mp hz.2] using hp.2)
  have hUclosed : IsClosed (frontier S \ U) := by
    have hopenQ : β '' Ioo 0 1 ⊆ Q := (image_mono Ioo_subset_Icc_self).trans hβQ
    have heq : frontier S \ U = f '' (J ×ˢ (Q \ β '' Ioo 0 1)) := by
      rw [← hf.image_eq]
      change f '' (J ×ˢ Q) \ f '' (J ×ˢ (β '' Ioo 0 1)) = _
      rw [← hf.bijOn.injOn.image_sdiff_subset (prod_mono Subset.rfl hopenQ)]
      congr 1
      ext p
      simp only [mem_sdiff, mem_prod]
      tauto
    rw [heq]
    exact ((hJ.isPolyhedron.isCompact.prod
      (hQ.isPolyhedron.isCompact.of_isClosed_subset hclosed sdiff_subset)).image_of_continuousOn
      (hf.isPiecewiseAffineOn.continuousOn.mono (prod_mono Subset.rfl sdiff_subset))).isClosed
  have hρopen : (f ∘ Prod.map id β) '' (J ×ˢ Ioo 0 1) = U := by
    rw [image_comp, prodMap_image_prod, image_id]
  have hUconn : IsConnected U := by
    rw [← hρopen]
    exact (hJ.isConnected.prod (isConnected_Ioo (by norm_num : (0 : ℝ) < 1))).image _
      (hρ.isPiecewiseAffineOn.continuousOn.mono (prod_mono Subset.rfl Ioo_subset_Icc_self))
  have hclosure : closure U = B := by
    rw [← hρopen, ← hρ.image_closure (hJ.isPolyhedron.isCompact.prod isCompact_Icc)
      (prod_mono Subset.rfl Ioo_subset_Icc_self), closure_prod_eq,
      hJ.isPolyhedron.isClosed.closure_eq, closure_Ioo (by norm_num : (0 : ℝ) ≠ 1), hρ.image_eq]
  refine ⟨i, j, B, hcolors, hBann, hBsub, hinterior.symm ▸ hUdis,
    hinterior.symm ▸ hUclosed, ?_, ?_⟩
  · rwa [hinterior]
  · rw [hinterior]
    intro x hx
    have hUcut : U ⊆ frontier S \ ⋃ k, G k := fun y hy =>
      ⟨hBsub (hUsub hy), disjoint_left.mp hUdis hy⟩
    have hCcut := connectedComponentIn_subset (frontier S \ ⋃ k, G k) x
    have hendsUnion : G i ∪ G j ⊆ ⋃ k, G k :=
      union_subset (subset_iUnion G i) (subset_iUnion G j)
    apply Subset.antisymm ?_ (hUconn.isPreconnected.subset_connectedComponentIn hx hUcut)
    have hcover : connectedComponentIn (frontier S \ ⋃ k, G k) x ⊆
        B ∪ (frontier S \ U) := by
      intro y hy
      by_cases hyU : y ∈ U
      · exact Or.inl (hUsub hyU)
      · exact Or.inr ⟨(hCcut hy).1, hyU⟩
    have hmeet : connectedComponentIn (frontier S \ ⋃ k, G k) x ∩
        (B ∩ (frontier S \ U)) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro y ⟨hyC, hyB, -, hynU⟩
      apply hynU
      rw [← hinterior]
      exact ⟨hyB, fun hyends => (hCcut hyC).2 (hendsUnion hyends)⟩
    have hBclosed : IsClosed B := hclosure ▸ isClosed_closure
    rcases isPreconnected_iff_subset_of_disjoint_closed.mp isPreconnected_connectedComponentIn
      B (frontier S \ U) hBclosed hUclosed hcover hmeet with hCB | hCR
    · intro y hy
      rw [← hinterior]
      exact ⟨hCB hy, fun hyends => (hCcut hy).2 (hendsUnion hyends)⟩
    · exact (hCR (mem_connectedComponentIn (hUcut hx))).2 hx |>.elim

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/TorusMixedAnnulus.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/SolidTorusSeparatingSubsurface.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

private theorem disk_firstHomology_subsingleton {D : Set E3} (hD : IsPLBall 2 D) :
    Subsingleton (integralSingularHomology 1 D) := by
  let _ := hD.contractibleSpace
  exact integralSingularHomology_subsingleton_of_contractible 1 one_ne_zero D

private theorem separating_subsurface_dichotomy {S W J : Set E3}
    {ι : Type*} [Finite ι] {C : ι → Set E3} (hS : IsCombinatorialSolidTorus S)
    (hJ : IsPLSphere 1 J) (hJT : J ⊆ frontier S) (hJS : CarriesFirstHomologyOnto J S)
    (hW : W ⊆ frontier S) (hWc : IsClosed W) (hC : ∀ i, IsPLSphere 1 (C i))
    (hCW : ∀ i, C i ⊆ W) (hCd : Pairwise fun i j => Disjoint (C i) (C j))
    (hfr : W ∩ closure (frontier S \ W) ⊆ ⋃ i, C i)
    (hsep : ∀ i, ¬ IsPreconnected (frontier S \ C i)) :
    (∃ G, IsPLSphere 1 G ∧ G ⊆ W ∧ CarriesFirstHomologyOnto G S) ∨
      LinearMap.range (integralSingularHomologyMap 1
        (⟨inclusion (hW.trans hS.isPolyhedron.isClosed.frontier_subset),
          continuous_inclusion _⟩ : C(W, S))) = ⊥ := by
  classical
  by_cases hsing : Subsingleton (integralSingularHomology 1 S)
  · right
    apply le_antisymm _ bot_le
    intro a _
    rw [Submodule.mem_bot]
    exact hsing.elim _ _
  have hT := hS.isPLTorus_frontier
  have hTS := hS.isPolyhedron.isClosed.frontier_subset
  obtain ⟨K, hKfin, hK, hKc, hKT⟩ := hT.exists_combinatorial_triangulation
  let _ : Finite K.faces := hKfin.to_subtype
  have hKS : K.space ⊆ S := hKT.subset.trans hTS
  have hJK : J ⊆ K.space := hJT.trans hKT.symm.subset
  choose D r hr hDT hCr using fun i =>
    hT.exists_isPLHomeomorphOn_disk_of_not_isPreconnected_sdiff (hC i)
      ((hCW i).trans hW) (hsep i)
  have hD : ∀ i, IsPLBall 2 (D i) := fun i => ⟨r i, hr i⟩
  have hDK : ∀ i, D i ⊆ K.space := fun i => (hDT i).trans hKT.symm.subset
  have hpair : ∀ i j, (K.space \ (D i ∪ D j)).Nonempty := by
    intro i j
    by_contra hne
    have hcover : K.space ⊆ D i ∪ D j := sdiff_eq_empty.mp (not_nonempty_iff_eq_empty.mp hne)
    obtain ⟨J', -, hJ'K, hJ'D, -, hJ'S⟩ :=
      hK.exists_isPLSphere_one_avoiding_disk (hD i) (hDK i) hJ hJK hKS hJS
        isOpen_univ (subset_univ _)
    have hJ'Dj : J' ⊆ D j := fun x hx =>
      (hcover (hJ'K hx)).resolve_left (disjoint_left.mp hJ'D hx)
    exact hsing ((hJ'S.mono hJ'Dj ((hDT j).trans hTS)).subsingleton
      (disk_firstHomology_subsingleton (hD j)))
  have hdisr : Pairwise fun i j => Disjoint (r i '' stdSimplexBoundary 2)
      (r j '' stdSimplexBoundary 2) := by
    intro i j hij
    rw [← hCr i, ← hCr j]
    exact hCd hij
  obtain ⟨κ, hκ, B, hBD, hBd, hBunion⟩ :=
    hK.exists_disjoint_disk_subfamily_of_disjoint_boundaries hKc hr hDK hdisr hpair
  let _ : Finite κ := hκ
  have hB : ∀ b, IsPLBall 2 (B b) := fun b => by
    obtain ⟨i, hi⟩ := hBD b
    exact hi ▸ hD i
  have hBK : ∀ b, B b ⊆ K.space := fun b => by
    obtain ⟨i, hi⟩ := hBD b
    exact hi ▸ hDK i
  have hBU : (⋃ b, B b) ⊆ S := (iUnion_subset hBK).trans hKS
  have hCB : (⋃ i, C i) ⊆ ⋃ b, B b := by
    rw [hBunion]
    refine iUnion_mono fun i => ?_
    rw [hCr i, ← (hr i).image_eq]
    exact image_mono fun x hx => hx.1
  have hQ := hK.isConnected_sdiff_iUnion_of_isPLBall_two hKc hB hBK hBd
  have hcov : K.space \ ⋃ b, B b ⊆ (closure (frontier S \ W))ᶜ ∪ Wᶜ := by
    intro x hx
    by_cases hxW : x ∈ W
    · exact Or.inl fun hcl => hx.2 (hCB (hfr ⟨hxW, hcl⟩))
    · exact Or.inr hxW
  have hemp : (K.space \ ⋃ b, B b) ∩ ((closure (frontier S \ W))ᶜ ∩ Wᶜ) = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun x hx =>
      hx.2.1 (subset_closure ⟨hKT.subset hx.1.1, hx.2.2⟩)
  rcases isPreconnected_iff_subset_of_disjoint.mp hQ.isPreconnected _ _
    isClosed_closure.isOpen_compl hWc.isOpen_compl hcov hemp with hinside | houtside
  · left
    obtain ⟨G, hG, hGK, hGdis, hGS⟩ :=
      hK.exists_isPLSphere_one_avoiding_disjoint_disks B hB hBK hBd hJ hJK hKS hJS
    refine ⟨G, hG, ?_, hGS⟩
    intro x hx
    by_contra hxW
    exact hinside ⟨hGK hx, disjoint_left.mp hGdis hx⟩
      (subset_closure ⟨hKT.subset (hGK hx), hxW⟩)
  · right
    have hWB : W ⊆ ⋃ b, B b := by
      intro x hx
      by_contra hxB
      exact houtside ⟨hKT.symm.subset (hW hx), hxB⟩ hx
    have hzero : Subsingleton (integralSingularHomology 1 (⋃ b, B b)) :=
      (carriesFirstHomologyOnto_self _).subsingleton_of_iUnion
        (fun b => (hB b).isPolyhedron.isClosed) hBd
        (fun b => disk_firstHomology_subsingleton (hB b))
    have hle := range_integralSingularHomologyMap_inclusion_mono (hW.trans hTS) hBU hWB
    refine le_antisymm (hle.trans ?_) bot_le
    rintro _ ⟨a, rfl⟩
    rw [hzero.elim a 0, map_zero]
    exact Submodule.zero_mem _

theorem IsCombinatorialSolidTorus.exists_polygon_carrier_or_range_eq_bot_of_separating_boundary
    {S W : Set E3} {ι : Type*} [Finite ι] {C : ι → Set E3}
    (hS : IsCombinatorialSolidTorus S) (hW : W ⊆ frontier S) (hWc : IsClosed W)
    (hC : ∀ i, IsPLSphere 1 (C i)) (hCW : ∀ i, C i ⊆ W)
    (hCd : Pairwise fun i j => Disjoint (C i) (C j))
    (hfr : W ∩ closure (frontier S \ W) ⊆ ⋃ i, C i)
    (hsep : ∀ i, ¬ IsPreconnected (frontier S \ C i)) :
    (∃ G, IsPLSphere 1 G ∧ G ⊆ W ∧ CarriesFirstHomologyOnto G S) ∨
      LinearMap.range (integralSingularHomologyMap 1
        (⟨inclusion (hW.trans hS.isPolyhedron.isClosed.frontier_subset),
          continuous_inclusion _⟩ : C(W, S))) = ⊥ := by
  obtain ⟨J, hJ, hJT, hJS⟩ := hS.exists_isPLSphere_one_carriesFirstHomologyOnto_frontier
  exact separating_subsurface_dichotomy hS hJ hJT hJS hW hWc hC hCW hCd hfr hsep

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/SolidTorusSeparatingSubsurface.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/CompactSubsurfaceNeighborhood.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem IsCombinatorialManifold.exists_iUnion_isPLSphere_one
    {K : Geometry.SimplicialComplex ℝ E} [Finite K.faces]
    (hK : IsCombinatorialManifold 1 K) :
    ∃ (n : ℕ) (C : Fin n → Set E), (∀ i, IsPLSphere 1 (C i)) ∧
      (Pairwise fun i j => Disjoint (C i) (C j)) ∧ K.space = ⋃ i, C i := by
  classical
  let _ : Finite (ConnectedComponents K.space) := finite_connectedComponents_space K
  let _ := Fintype.ofFinite (ConnectedComponents K.space)
  let e := (Fintype.equivFin (ConnectedComponents K.space)).symm
  refine ⟨_, fun i => (PiecewiseLinear.connectedComponentComplex K (e i)).space, ?_, ?_, ?_⟩
  · intro i
    let _ : Finite (PiecewiseLinear.connectedComponentComplex K (e i)).faces :=
      (connectedComponentComplex_faces_finite K (e i)).to_subtype
    exact isPLSphere_one_of_edgeGraph_connected _ (hK.connectedComponentComplex (e i))
      (edgeGraph_connected_of_isConnected_space _
        (isConnected_connectedComponentComplex_space K (e i)))
  · intro i j hij
    exact pairwise_disjoint_connectedComponentComplex_space K
      (fun heq => hij (e.injective heq))
  · change K.space = ⋃ i, (PiecewiseLinear.connectedComponentComplex K (e i)).space
    exact (iUnion_connectedComponentComplex_space K).symm.trans
      (e.surjective.iUnion_comp
        (fun c => (PiecewiseLinear.connectedComponentComplex K c).space)).symm

theorem IsCombinatorialManifold.exists_compact_subsurface_neighborhood
    {K : Geometry.SimplicialComplex ℝ E} [Finite K.faces]
    (hK : IsCombinatorialManifold 2 K) {C U : Set E}
    (hC : IsCompact C) (hCK : C ⊆ K.space) (hU : IsOpen U) (hCU : C ⊆ U) :
    ∃ (L : Geometry.SimplicialComplex ℝ E) (_ : L.faces.Finite)
      (n : ℕ) (G : Fin n → Set E), IsCombinatorialManifoldWithBoundary 2 L ∧
      L.space ⊆ K.space ∩ U ∧ (∀ x ∈ C, L.space ∈ 𝓝[K.space] x) ∧
      (∀ i, IsPLSphere 1 (G i)) ∧ (Pairwise fun i j => Disjoint (G i) (G j)) ∧
      L.space ∩ closure (K.space \ L.space) = ⋃ i, G i := by
  classical
  obtain ⟨K', L, hK', hK'fin, hLK', hL, hLU, hLC⟩ :=
    hK.isCombinatorialManifoldWithBoundary.exists_isSubdivision_neighborhood hC hCK hU hCU
  let _ : Finite K'.faces := hK'fin.to_subtype
  have hLfin := hK'fin.subset hLK'
  let _ : Finite L.faces := hLfin.to_subtype
  let _ : Finite (boundaryComplex 2 L).faces := (boundaryComplex_faces_finite 2 L).to_subtype
  obtain ⟨n, G, hG, hGdis, hGeq⟩ :=
    (isCombinatorialManifold_boundaryComplex L hL).exists_iUnion_isPLSphere_one
  refine ⟨L, hLfin, n, G, hL, ?_, hLC, hG, hGdis, ?_⟩
  · refine subset_inter ?_ hLU
    rw [← hK'.space_eq]
    exact space_mono_of_faces_subset hLK'
  · rw [← hK'.space_eq,
      inter_closure_sdiff_space_eq_boundaryComplex_of_isCombinatorialManifold K' L
        (hK.of_isSubdivision hK') hL hLK', hGeq]

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/CompactSubsurfaceNeighborhood.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/PolygonCycleResolution.lean ======
section


open Set Topology
open scoped BigOperators ContinuousMap

namespace DifferentialGeometry.Topology.PiecewiseLinear.SpineCarrier

local notation "E3" => EuclideanSpace ℝ (Fin 3)

private noncomputable def firstHomologyInclusion {A B : Set E3} (h : A ⊆ B) :
    integralSingularHomology 1 A →ₗ[ℤ] integralSingularHomology 1 B :=
  integralSingularHomologyMap 1 ⟨inclusion h, continuous_inclusion h⟩

private theorem firstHomologyInclusion_comp {A B C : Set E3} (hAB : A ⊆ B) (hBC : B ⊆ C)
    (a : integralSingularHomology 1 A) :
    firstHomologyInclusion hBC (firstHomologyInclusion hAB a) =
      firstHomologyInclusion (hAB.trans hBC) a := by
  rw [firstHomologyInclusion, firstHomologyInclusion, ← LinearMap.comp_apply,
    ← integralSingularHomologyMap_comp]
  rfl

private theorem exists_compact_firstHomology_preimage {A : Set E3}
    (a : integralSingularHomology 1 A) :
    ∃ C : Set E3, IsCompact C ∧ ∃ hCA : C ⊆ A,
      ∃ b : integralSingularHomology 1 C, firstHomologyInclusion hCA b = a := by
  obtain ⟨c, rfl⟩ := integralOneCycleClass_surjective a
  let z := (integralSingularChainMap (singularSubspaceInclusion A)).f 1 c.val
  have hz : z ∈ integralSingularChainsIn 1 A := by
    rw [integralSingularChainsIn_eq_range]
    exact ⟨c.val, rfl⟩
  obtain ⟨C, hC, hCA, hzC⟩ := exists_isCompact_support_of_mem_integralSingularChainsIn 1 hz
  rw [integralSingularChainsIn_eq_range] at hzC
  obtain ⟨d, hd⟩ := hzC
  have hdc : (integralSingularChains C).d 1 0 d = 0 :=
    integralSingularChains_d_eq_zero_of_inclusion (by
      rw [hd]
      exact integralSingularChains_d_inclusion_eq_zero c.property)
  let dC : integralSingularCycles 0 C := ⟨d, hdc⟩
  refine ⟨C, hC, hCA, integralOneCycleClass dC, ?_⟩
  apply integralOneCycleClass_map
  apply integralSingularChainInclusion_injective 1 A
  rw [integralSingularChainMap_inclusion_apply]
  exact hd

private theorem exists_oriented_cycle_multiple {G : Set E3} (hG : IsPLSphere 1 G)
    (a : integralSingularHomology 1 G) :
    ∃ c : integralSingularCycles 0 G,
      AddSubgroup.zmultiples (integralOneCycleClass c) = ⊤ ∧
        ∃ m : ℤ, a = m • integralOneCycleClass c := by
  obtain ⟨e⟩ := hG.nonempty_integralSingularHomologyOne_equiv_int
  obtain ⟨c, hc⟩ := integralOneCycleClass_surjective (e.symm 1)
  have hmul (b : integralSingularHomology 1 G) : b = e b • integralOneCycleClass c := by
    apply e.injective
    simp [hc]
  refine ⟨c, ?_, e a, hmul a⟩
  apply top_unique
  intro b _
  exact AddSubgroup.mem_zmultiples_iff.mpr ⟨e b, (hmul b).symm⟩

private theorem not_mem_closure_sdiff_of_mem_nhdsWithin {T W : Set E3} {x : E3}
    (hx : W ∈ 𝓝[T] x) : x ∉ closure (T \ W) := by
  obtain ⟨V, hV, hxV, hVT⟩ := mem_nhdsWithin.mp hx
  intro hcl
  obtain ⟨y, hyV, hyT, hyW⟩ := mem_closure_iff.mp hcl V hV hxV
  exact hyW (hVT ⟨hyV, hyT⟩)

private theorem firstHomologyInclusion_range_eq_of_eq {A B S : Set E3}
    (hAB : A = B) (hAS : A ⊆ S) (hBS : B ⊆ S) :
    LinearMap.range (firstHomologyInclusion hAS) =
      LinearMap.range (firstHomologyInclusion hBS) := by
  subst B
  rfl

private theorem exists_polygon_of_annular_compact_support {S U C K : Set E3}
    (hS : IsCombinatorialSolidTorus S) (hU : IsOpen U) (hTS : frontier S ∩ U ⊆ S)
    (hC : IsCompact C) (hCTU : C ⊆ frontier S ∩ U)
    (a : integralSingularHomology 1 S)
    (haC : a ∈ LinearMap.range (firstHomologyInclusion (hCTU.trans hTS))) (haz : a ≠ 0)
    (hK : IsPLSphere 1 K) (hKT : K ⊆ frontier S)
    (hKsep : IsPreconnected (frontier S \ K)) (hCK : Disjoint C K) :
    ∃ (G : Set E3) (_ : IsPLSphere 1 G) (hGU : G ⊆ frontier S ∩ U),
      a ∈ LinearMap.range (firstHomologyInclusion (hGU.trans hTS)) := by
  have hT : IsPLTorus (frontier S) := hS.isPLTorus_frontier
  obtain ⟨L, hLfin, hL, -, hLT⟩ := hT.exists_combinatorial_triangulation
  let _ : Finite L.faces := hLfin.to_subtype
  have hCL : C ⊆ L.space := hLT.symm ▸ (hCTU.trans inter_subset_left)
  have hCUK : C ⊆ U \ K := fun x hx =>
    ⟨(hCTU hx).2, disjoint_left.mp hCK hx⟩
  obtain ⟨W, hWfin, n, G, -, hWU, hCW, hG, hGdis, hfr⟩ :=
    hL.exists_compact_subsurface_neighborhood hC hCL (hU.sdiff hK.isPolyhedron.isClosed) hCUK
  let _ : Finite W.faces := hWfin.to_subtype
  have hCWsub : C ⊆ W.space := fun x hx => mem_of_mem_nhdsWithin (hCL hx) (hCW x hx)
  rw [hLT] at hWU hfr
  have hWT : W.space ⊆ frontier S := hWU.trans inter_subset_left
  have hWTU : W.space ⊆ frontier S ∩ U := fun x hx => ⟨(hWU hx).1, (hWU hx).2.1⟩
  have hGW : ∀ i, G i ⊆ W.space := fun i x hx =>
    ((hfr.symm ▸ (mem_iUnion.mpr ⟨i, hx⟩)) : x ∈ W.space ∩ closure
      (frontier S \ W.space)).1
  have hGT : ∀ i, G i ⊆ frontier S := fun i => (hGW i).trans hWT
  have hGKU : ∀ i, G i ⊆ frontier S ∩ U := fun i => (hGW i).trans hWTU
  have hWK : Disjoint W.space K := disjoint_left.mpr fun x hx hxK => (hWU hx).2.2 hxK
  have hGK : ∀ i, Disjoint (G i) K := fun i => hWK.mono_left (hGW i)
  have himage : id '' frontier S ⊆ S := by
    simpa only [image_id] using hS.isPolyhedron.isClosed.frontier_subset
  have hWr : LinearMap.range (integralSingularHomologyMap 1
      (⟨inclusion ((image_mono hWT).trans himage), continuous_inclusion _⟩ :
        C(id '' W.space, S))) =
      LinearMap.range (firstHomologyInclusion (hWTU.trans hTS)) :=
    firstHomologyInclusion_range_eq_of_eq (image_id W.space) _ _
  have hGr (i : Fin n) : LinearMap.range (integralSingularHomologyMap 1
      (⟨inclusion ((image_mono (hGT i)).trans himage), continuous_inclusion _⟩ :
        C(id '' G i, S))) =
      LinearMap.range (firstHomologyInclusion ((hGKU i).trans hTS)) :=
    firstHomologyInclusion_range_eq_of_eq (image_id (G i)) _ _
  have haW : a ∈ LinearMap.range (firstHomologyInclusion (hWTU.trans hTS)) := by
    obtain ⟨b, rfl⟩ := haC
    refine ⟨firstHomologyInclusion hCWsub b, ?_⟩
    exact firstHomologyInclusion_comp hCWsub (hWTU.trans hTS) b
  rcases hT.range_integralSingularHomologyMap_le_or_eq_bot_of_disjoint hK hKT hKsep
    hG hGT hGdis hGK hWT (isPolyhedron_space W).isClosed hWK hfr.subset
    (φ := id) continuousOn_id (fun _ _ _ _ h => h) himage with ⟨i, hi⟩ | hbot
  · rw [hWr, hGr i] at hi
    exact ⟨G i, hG i, hGKU i, hi haW⟩
  · rw [hWr] at hbot
    rw [hbot] at haW
    exact (haz haW).elim

theorem exists_disjoint_oriented_polygons_of_nonzero_cycle {S U : Set E3}
    (hS : IsCombinatorialSolidTorus S) (hU : IsOpen U)
    (hTS : frontier S ∩ U ⊆ S) (c : integralSingularCycles 0 (frontier S ∩ U : Set E3))
    (hcnz : firstHomologyInclusion hTS (integralOneCycleClass c) ≠ 0) :
    ∃ (n : ℕ) (G : Fin (n + 1) → Set E3) (_hG : ∀ i, IsPLSphere 1 (G i))
      (hGU : ∀ i, G i ⊆ frontier S ∩ U)
      (cG : ∀ i, integralSingularCycles 0 (G i)) (m : Fin (n + 1) → ℤ),
      Pairwise (fun i j => Disjoint (G i) (G j)) ∧
        (∀ i, AddSubgroup.zmultiples (integralOneCycleClass (cG i)) = ⊤) ∧
          firstHomologyInclusion hTS (integralOneCycleClass c) =
            ∑ i, m i • firstHomologyInclusion ((hGU i).trans hTS)
              (integralOneCycleClass (cG i)) := by
  classical
  let a := firstHomologyInclusion hTS (integralOneCycleClass c)
  obtain ⟨C, hC, hCTU, b, hb⟩ := exists_compact_firstHomology_preimage (integralOneCycleClass c)
  have hab : firstHomologyInclusion (hCTU.trans hTS) b = a := by
    rw [← firstHomologyInclusion_comp hCTU hTS, hb]
  have haC : a ∈ LinearMap.range (firstHomologyInclusion (hCTU.trans hTS)) := ⟨b, hab⟩
  have haz : a ≠ 0 := hcnz
  have hT : IsPLTorus (frontier S) := hS.isPLTorus_frontier
  obtain ⟨L, hLfin, hL, -, hLT⟩ := hT.exists_combinatorial_triangulation
  let _ : Finite L.faces := hLfin.to_subtype
  have hCL : C ⊆ L.space := hLT.symm ▸ (hCTU.trans inter_subset_left)
  obtain ⟨W, hWfin, k, B, -, hWU, hCW, hB, hBdis, hfr⟩ :=
    hL.exists_compact_subsurface_neighborhood hC hCL hU (hCTU.trans inter_subset_right)
  let _ : Finite W.faces := hWfin.to_subtype
  rw [hLT] at hWU hCW hfr
  have hCWsub : C ⊆ W.space := fun x hx => mem_of_mem_nhdsWithin (hCTU hx).1 (hCW x hx)
  have hBW : ∀ i, B i ⊆ W.space := fun i x hx =>
    ((hfr.symm ▸ (mem_iUnion.mpr ⟨i, hx⟩)) : x ∈ W.space ∩ closure
      (frontier S \ W.space)).1
  have hWT : W.space ⊆ frontier S := hWU.trans inter_subset_left
  have hBT : ∀ i, B i ⊆ frontier S := fun i => (hBW i).trans hWT
  have hpolygon : ∃ (G : Set E3) (_ : IsPLSphere 1 G) (hGU : G ⊆ frontier S ∩ U),
      a ∈ LinearMap.range (firstHomologyInclusion (hGU.trans hTS)) := by
    by_cases hex : ∃ i, IsPreconnected (frontier S \ B i)
    · obtain ⟨i, hi⟩ := hex
      have hCB : Disjoint C (B i) := by
        apply disjoint_left.mpr
        intro x hxC hxB
        have hxfr : x ∈ W.space ∩ closure (frontier S \ W.space) :=
          hfr.symm ▸ mem_iUnion.mpr ⟨i, hxB⟩
        exact not_mem_closure_sdiff_of_mem_nhdsWithin (hCW x hxC) hxfr.2
      exact exists_polygon_of_annular_compact_support hS hU hTS hC hCTU a haC haz
        (hB i) (hBT i) hi hCB
    · have hsep : ∀ i, ¬ IsPreconnected (frontier S \ B i) := fun i hi => hex ⟨i, hi⟩
      rcases hS.exists_polygon_carrier_or_range_eq_bot_of_separating_boundary
        hWT (isPolyhedron_space W).isClosed hB hBW hBdis hfr.subset hsep with
        ⟨G, hG, hGW, hGS⟩ | hzero
      · have hGU : G ⊆ frontier S ∩ U := hGW.trans hWU
        exact ⟨G, hG, hGU, hGS.2 (hGU.trans hTS) a⟩
      · have haW : a ∈ LinearMap.range (firstHomologyInclusion (hWU.trans hTS)) := by
          refine ⟨firstHomologyInclusion hCWsub b, ?_⟩
          exact (firstHomologyInclusion_comp hCWsub (hWU.trans hTS) b).trans hab
        change LinearMap.range (firstHomologyInclusion (hWU.trans hTS)) = ⊥ at hzero
        rw [hzero] at haW
        exact (haz haW).elim
  obtain ⟨G, hG, hGU, d, hd⟩ := hpolygon
  obtain ⟨cG, hgen, m, hm⟩ := exists_oriented_cycle_multiple hG d
  refine ⟨0, fun _ => G, fun _ => hG, fun _ => hGU, fun _ => cG, fun _ => m, ?_,
    fun _ => hgen, ?_⟩
  · intro i j hij
    exact (hij (Fin.ext (by omega))).elim
  · change a = ∑ _i : Fin 1,
      m • firstHomologyInclusion (hGU.trans hTS) (integralOneCycleClass cG)
    rw [Fin.sum_univ_one, ← hd, hm]
    exact map_zsmul (firstHomologyInclusion (hGU.trans hTS)).toAddMonoidHom m _

end DifferentialGeometry.Topology.PiecewiseLinear.SpineCarrier
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/PolygonCycleResolution.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/MaximalPolygonHomologyImage.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem exists_maximal_firstHomology_image_of_disjoint_polygons {S : Set E3}
    (hS : IsCombinatorialSolidTorus S) {n : ℕ} (G : Fin (n + 1) → Set E3)
    (hG : ∀ i, IsPLSphere 1 (G i)) (hGS : ∀ i, G i ⊆ frontier S)
    (hGT : ∀ i, G i ⊆ S) (hdisj : Pairwise (fun i j => Disjoint (G i) (G j))) :
    ∃ i, ∀ j,
      LinearMap.range (integralSingularHomologyMap 1
        (⟨inclusion (hGT j), continuous_inclusion (hGT j)⟩ : C(G j, S))) ≤
      LinearMap.range (integralSingularHomologyMap 1
        (⟨inclusion (hGT i), continuous_inclusion (hGT i)⟩ : C(G i, S))) := by
  classical
  let Θ := frontier S
  have hΘ : IsPLTorus Θ := hS.isPLTorus_frontier
  have hΘS : Θ ⊆ S := hS.isPolyhedron.isClosed.frontier_subset
  have hImageΘ : id '' Θ ⊆ S := by simpa only [Set.image_id] using hΘS
  have hImageG (i : Fin (n + 1)) : id '' G i ⊆ S :=
    (image_mono (hGS i)).trans hImageΘ
  have range_eq_of_eq {A B : Set E3} (hAB : A = B)
      (hAS : A ⊆ S) (hBS : B ⊆ S) :
      LinearMap.range (integralSingularHomologyMap 1
        (⟨inclusion hAS, continuous_inclusion hAS⟩ : C(A, S))) =
      LinearMap.range (integralSingularHomologyMap 1
        (⟨inclusion hBS, continuous_inclusion hBS⟩ : C(B, S))) := by
    subst B
    rfl
  have hmap (i : Fin (n + 1)) :
      LinearMap.range (integralSingularHomologyMap 1
        (⟨inclusion (hImageG i), continuous_inclusion (hImageG i)⟩ : C(id '' G i, S))) =
      LinearMap.range (integralSingularHomologyMap 1
        (⟨inclusion (hGT i), continuous_inclusion (hGT i)⟩ : C(G i, S))) := by
    exact range_eq_of_eq (Set.image_id (G i)) (hImageG i) (hGT i)
  by_cases hex : ∃ i, IsPreconnected (Θ \ G i)
  · obtain ⟨i, hi⟩ := hex
    refine ⟨i, fun j => ?_⟩
    by_cases hij : j = i
    · subst hij
      exact le_rfl
    by_cases hj : IsPreconnected (Θ \ G j)
    · have heq := hΘ.range_integralSingularHomologyMap_eq_of_disjoint
        (hG j) (hGS j) (hG i) (hGS i) (hdisj (fun h => hij h.symm)) hj hi
        (φ := id) (S := S) continuousOn_id (fun _ _ _ _ h => h)
        hImageΘ
      change LinearMap.range (integralSingularHomologyMap 1
        (⟨inclusion (hImageG j), continuous_inclusion (hImageG j)⟩ : C(id '' G j, S))) =
        LinearMap.range (integralSingularHomologyMap 1
          (⟨inclusion (hImageG i), continuous_inclusion (hImageG i)⟩ : C(id '' G i, S))) at heq
      rw [hmap j, hmap i] at heq
      exact heq.le
    · have hbot := hΘ.range_integralSingularHomologyMap_eq_bot_of_not_isPreconnected
        (hG j) (hGS j) hj (φ := id) (S := S) continuousOn_id
        (fun _ _ _ _ h => h) hImageΘ
      change LinearMap.range (integralSingularHomologyMap 1
        (⟨inclusion (hImageG j), continuous_inclusion (hImageG j)⟩ : C(id '' G j, S))) =
        (⊥ : Submodule ℤ (integralSingularHomology 1 S)) at hbot
      rw [hmap j] at hbot
      exact hbot.le.trans bot_le
  · refine ⟨0, fun j => ?_⟩
    have hbot := hΘ.range_integralSingularHomologyMap_eq_bot_of_not_isPreconnected
      (hG j) (hGS j) (fun hj => hex ⟨j, hj⟩) (φ := id) (S := S)
      continuousOn_id (fun _ _ _ _ h => h) hImageΘ
    change LinearMap.range (integralSingularHomologyMap 1
      (⟨inclusion (hImageG j), continuous_inclusion (hImageG j)⟩ : C(id '' G j, S))) =
      (⊥ : Submodule ℤ (integralSingularHomology 1 S)) at hbot
    rw [hmap j] at hbot
    exact hbot.le.trans bot_le

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/MaximalPolygonHomologyImage.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/FrontierCycleCut.lean ======
section


open Set Topology CategoryTheory

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem exists_cycle_inter_of_boundary_difference
    {K L M : Geometry.SimplicialComplex ℝ E} [Finite K.faces]
    (hL : L.faces ⊆ K.faces) (hM : M.faces ⊆ K.faces)
    (hcover : K.faces ⊆ L.faces ∪ M.faces)
    (z w : (integralSingularChains E).X 1) (b : (integralSingularChains E).X 2)
    (hz : z ∈ integralSingularChainsIn 1 L.space)
    (hzc : (integralSingularChains E).d 1 0 z = 0)
    (hw : w ∈ integralSingularChainsIn 1 M.space)
    (hwc : (integralSingularChains E).d 1 0 w = 0)
    (hb : b ∈ integralSingularChainsIn 2 K.space)
    (hbd : (integralSingularChains E).d 2 1 b = z - w) :
    ∃ v ∈ integralSingularChainsIn 1 (intersectionComplex L M).space,
      (integralSingularChains E).d 1 0 v = 0 ∧
        ∃ d ∈ integralSingularChainsIn 2 L.space,
          (integralSingularChains E).d 2 1 d = z - v := by
  rw [integralSingularChainsIn_eq_range] at hz hw hb
  obtain ⟨zL, hzL⟩ := hz
  obtain ⟨wM, hwM⟩ := hw
  obtain ⟨bK, hbK⟩ := hb
  let cz : integralSingularCycles 0 L.space :=
    ⟨zL, integralSingularChains_d_eq_zero_of_inclusion (by rw [hzL]; exact hzc)⟩
  let cw : integralSingularCycles 0 M.space :=
    ⟨wM, integralSingularChains_d_eq_zero_of_inclusion (by rw [hwM]; exact hwc)⟩
  let iz := subcomplexInclusion hL
  let iw := subcomplexInclusion hM
  let czK : integralSingularCycles 0 K.space :=
    ⟨_, integralSingularChainMap_mem_integralSingularCycles iz cz⟩
  let cwK : integralSingularCycles 0 K.space :=
    ⟨_, integralSingularChainMap_mem_integralSingularCycles iw cw⟩
  have heq : integralSingularHomologyMap 1 iz (integralOneCycleClass cz) =
      integralSingularHomologyMap 1 iw (integralOneCycleClass cw) := by
    rw [integralOneCycleClass_map iz cz czK rfl, integralOneCycleClass_map iw cw cwK rfl,
      integralOneCycleClass_eq_iff]
    refine ⟨bK, integralSingularChainInclusion_injective 1 K.space ?_⟩
    rw [integralSingularChainMap_boundary, hbK, hbd, map_sub]
    change z - w =
      (integralSingularChainMap (singularSubspaceInclusion K.space)).f 1
        ((integralSingularChainMap
          ⟨inclusion (space_mono_of_faces_subset hL),
            continuous_inclusion (space_mono_of_faces_subset hL)⟩).f 1 zL) -
      (integralSingularChainMap (singularSubspaceInclusion K.space)).f 1
        ((integralSingularChainMap
          ⟨inclusion (space_mono_of_faces_subset hM),
            continuous_inclusion (space_mono_of_faces_subset hM)⟩).f 1 wM)
    rw [integralSingularChainMap_inclusion_apply, integralSingularChainMap_inclusion_apply,
      hzL, hwM]
  obtain ⟨a, ha, _⟩ := exists_mem_inter_of_maps_eq integralSingularCoefficients
    hL hM hcover 1 (integralOneCycleClass cz) (integralOneCycleClass cw) heq
  obtain ⟨cv, rfl⟩ := integralOneCycleClass_surjective a
  let iv := subcomplexInclusion (K := L) (L := intersectionComplex L M) (fun _ hs => hs.1)
  have hJL : (intersectionComplex L M).space ⊆ L.space :=
    space_mono_of_faces_subset (K := L) (L := intersectionComplex L M) (fun _ hs => hs.1)
  let cvL : integralSingularCycles 0 L.space :=
    ⟨_, integralSingularChainMap_mem_integralSingularCycles iv cv⟩
  have hvz : integralOneCycleClass cvL = integralOneCycleClass cz :=
    (integralOneCycleClass_map iv cv cvL rfl).symm.trans ha
  obtain ⟨dL, hdL⟩ := (integralOneCycleClass_eq_iff cz cvL).mp hvz.symm
  refine ⟨(integralSingularChainMap
    (singularSubspaceInclusion (intersectionComplex L M).space)).f 1 cv.val, ?_,
    integralSingularChains_d_inclusion_eq_zero cv.property,
    (integralSingularChainMap (singularSubspaceInclusion L.space)).f 2 dL, ?_, ?_⟩
  · rw [integralSingularChainsIn_eq_range]
    exact ⟨cv.val, rfl⟩
  · rw [integralSingularChainsIn_eq_range]
    exact ⟨dL, rfl⟩
  · rw [← integralSingularChainMap_boundary, hdL, map_sub]
    change (integralSingularChainMap (singularSubspaceInclusion L.space)).f 1 zL -
      (integralSingularChainMap (singularSubspaceInclusion L.space)).f 1
        ((integralSingularChainMap
          ⟨inclusion hJL, continuous_inclusion hJL⟩).f 1 cv.val) = _
    rw [integralSingularChainMap_inclusion_apply, hzL]

theorem exists_cycle_frontier_of_boundary_difference {S A : Set E}
    (hS : IsPolyhedron S) (hA : IsOpen A)
    (z w : (integralSingularChains E).X 1) (b : (integralSingularChains E).X 2)
    (hz : z ∈ integralSingularChainsIn 1 (A ∩ S))
    (hzc : (integralSingularChains E).d 1 0 z = 0)
    (hw : w ∈ integralSingularChainsIn 1 (A \ S))
    (hwc : (integralSingularChains E).d 1 0 w = 0)
    (hb : b ∈ integralSingularChainsIn 2 A)
    (hbd : (integralSingularChains E).d 2 1 b = z - w) :
    ∃ v ∈ integralSingularChainsIn 1 (frontier S ∩ A),
      (integralSingularChains E).d 1 0 v = 0 ∧
        ∃ d ∈ integralSingularChainsIn 2 S, (integralSingularChains E).d 2 1 d = z - v := by
  classical
  obtain ⟨Cz, hCz, hCzA, hzC⟩ := exists_isCompact_support_of_mem_integralSingularChainsIn 1 hz
  obtain ⟨Cw, hCw, hCwA, hwC⟩ := exists_isCompact_support_of_mem_integralSingularChainsIn 1 hw
  obtain ⟨Cb, hCb, hCbA, hbC⟩ := exists_isCompact_support_of_mem_integralSingularChainsIn 2 hb
  obtain ⟨P, hP, hCP, hPA⟩ := exists_isPolyhedron_neighborhood ((hCz.union hCw).union hCb) hA
    (union_subset (union_subset (hCzA.trans inter_subset_left)
      (hCwA.trans sdiff_subset)) hCbA)
  have hzP : Cz ⊆ P := (subset_union_left.trans subset_union_left).trans
    (hCP.trans interior_subset)
  have hwP : Cw ⊆ P := (subset_union_right.trans subset_union_left).trans
    (hCP.trans interior_subset)
  have hbP : Cb ⊆ P := subset_union_right.trans (hCP.trans interior_subset)
  obtain ⟨K, hKfin, hKP⟩ := hP.exists_simplicialComplex
  let _ : Finite K.faces := hKfin.to_subtype
  obtain ⟨R, hR, hRfin, hRL⟩ := exists_isSubdivision_restrict_space K (hP.inter hS)
    (inter_subset_left.trans hKP.ge)
  let _ : Finite R.faces := hRfin.to_subtype
  have hRP : R.space = P := hR.space_eq.trans hKP
  let L := restrict R (P ∩ S)
  let M := subcomplexGeneratedBy R L.facesᶜ
  have hL : L.faces ⊆ R.faces := restrict_faces_subset R _
  have hM : M.faces ⊆ R.faces := subcomplexGeneratedBy_faces_subset R _
  have hLS : L.space ⊆ S := hRL.le.trans inter_subset_right
  have hMC : M.space = closure (P \ S) := by
    rw [← closure_space_sdiff_space_eq_subcomplexGeneratedBy R R L subset_rfl hL,
      hRP, hRL]
    congr 1
    exact Set.ext fun x => by simp only [mem_sdiff, mem_inter_iff]; tauto
  have hcover : R.faces ⊆ L.faces ∪ M.faces := by
    intro s hs
    by_cases hsL : s ∈ L.faces
    · exact Or.inl hsL
    · exact Or.inr ⟨s, ⟨hs, hsL⟩, Subset.rfl, R.nonempty_of_mem_faces hs⟩
  have hzL : z ∈ integralSingularChainsIn 1 L.space := by
    apply integralSingularChainsIn_mono 1 _ hzC
    intro x hx
    rw [hRL]
    exact ⟨hzP hx, (hCzA hx).2⟩
  have hwM : w ∈ integralSingularChainsIn 1 M.space := by
    apply integralSingularChainsIn_mono 1 _ hwC
    intro x hx
    rw [hMC]
    exact subset_closure ⟨hwP hx, (hCwA hx).2⟩
  have hbR : b ∈ integralSingularChainsIn 2 R.space := by
    rw [hRP]
    exact integralSingularChainsIn_mono 2 hbP hbC
  obtain ⟨v, hv, hvc, d, hd, hbd⟩ := exists_cycle_inter_of_boundary_difference
    hL hM hcover z w b hzL hzc hwM hwc hbR hbd
  refine ⟨v, integralSingularChainsIn_mono 1 ?_ hv, hvc,
    d, integralSingularChainsIn_mono 2 hLS hd, hbd⟩
  intro x hx
  have hxL := space_mono_of_faces_subset (K := L) (L := intersectionComplex L M)
    (fun _ hs => hs.1) hx
  have hxM := space_mono_of_faces_subset (K := M) (L := intersectionComplex L M)
    (fun _ hs => hs.2) hx
  have hxP : x ∈ P := (hRL.le hxL).1
  refine ⟨?_, hPA hxP⟩
  rw [frontier_eq_closure_inter_closure]
  refine ⟨subset_closure (hLS hxL), ?_⟩
  rw [hMC] at hxM
  exact closure_mono (s := P \ S) (t := Sᶜ) (fun _ hy => hy.2) hxM

namespace SpineCarrier

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem exists_frontier_cycle_of_homologous_cycles {S A : Set E3}
    (hS : IsCombinatorialSolidTorus S) (hA : IsOpen A)
    (z w : (integralSingularChains E3).X 1) (b : (integralSingularChains E3).X 2)
    (hz : z ∈ integralSingularChainsIn 1 (A ∩ interior S))
    (hzc : (integralSingularChains E3).d 1 0 z = 0)
    (hw : w ∈ integralSingularChainsIn 1 (A \ S))
    (hwc : (integralSingularChains E3).d 1 0 w = 0)
    (hb : b ∈ integralSingularChainsIn 2 A)
    (hbd : (integralSingularChains E3).d 2 1 b = z - w) :
    ∃ v ∈ integralSingularChainsIn 1 (frontier S ∩ A),
      (integralSingularChains E3).d 1 0 v = 0 ∧
        ∃ d ∈ integralSingularChainsIn 2 S, (integralSingularChains E3).d 2 1 d = z - v := by
  exact exists_cycle_frontier_of_boundary_difference hS.isPolyhedron hA z w b
    (integralSingularChainsIn_mono 1 (inter_subset_inter_right A interior_subset) hz)
    hzc hw hwc hb hbd

end SpineCarrier

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/FrontierCycleCut.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/PolygonCarrierOfSpine.lean ======
section


open Set Topology
open scoped BigOperators ContinuousMap

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

private noncomputable def spineCarrierHomologyInclusion {A B : Set E3} (h : A ⊆ B) :
    integralSingularHomology 1 A →ₗ[ℤ] integralSingularHomology 1 B :=
  integralSingularHomologyMap 1 ⟨inclusion h, continuous_inclusion h⟩

private theorem nonempty_integralFirstHomology_equiv_int {S : Set E3}
    (hS : IsTopologicalSolidTorus S) : Nonempty (integralSingularHomology 1 S ≃+ ℤ) := by
  obtain ⟨φ⟩ := hS
  let D := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
  let C := Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1
  let p : D := ⟨0, by simp [D]⟩
  let e : S ≃ₕ C := φ.toHomotopyEquiv.trans
    ((Homeomorph.prodComm D C).toHomotopyEquiv.trans
      (DifferentialGeometry.HomotopyEquiv.productConvex C (convex_closedBall _ _) p))
  exact ⟨((integralSingularHomologyHomotopyEquiv 1 e).trans
    (integralSphereTopHomologyEquiv 0 (EuclideanSpace ℝ (Fin 2)) (by simp))).toAddEquiv⟩

private theorem carriesFirstHomologyOnto_subset_of_injective {P A S : Set E3}
    (hPS : CarriesFirstHomologyOnto P S) (hPA : P ⊆ A) (hAS : A ⊆ S)
    (hi : Function.Injective (spineCarrierHomologyInclusion hAS)) :
    CarriesFirstHomologyOnto P A := by
  refine ⟨hPA, fun hsub a => ?_⟩
  obtain ⟨p, hp⟩ := hPS.2 (hPA.trans hAS) (spineCarrierHomologyInclusion hAS a)
  refine ⟨p, hi ?_⟩
  change spineCarrierHomologyInclusion hAS (spineCarrierHomologyInclusion hsub p) = _
  rw [spineCarrierHomologyInclusion, spineCarrierHomologyInclusion, ← LinearMap.comp_apply,
    ← integralSingularHomologyMap_comp]
  exact hp

private theorem carriesFirstHomologyOnto_frontier_inter_of_cutting {S A P Q : Set E3}
    (hS : IsCombinatorialSolidTorus S) (hA : IsOpen A)
    (hP : CarriesFirstHomologyOnto P A) (hPS : Disjoint P S)
    (hQ : CarriesFirstHomologyOnto Q S) (hQA : Q ⊆ A ∩ interior S) :
    CarriesFirstHomologyOnto (frontier S ∩ A) S := by
  refine carriesFirstHomologyOnto_of_forall_cycle
    (inter_subset_left.trans hS.isPolyhedron.isClosed.frontier_subset) fun z hz hzc => ?_
  obtain ⟨q, hq, hqc, d, hd, hdq⟩ := hQ.exists_cycle hz hzc
  have hqA := integralSingularChainsIn_mono 1 (hQA.trans inter_subset_left) hq
  obtain ⟨p, hp, hpc, b, hb, hbp⟩ := hP.exists_cycle hqA hqc
  have hPA : P ⊆ A \ S := fun x hx =>
    ⟨hP.1 hx, fun hxS => Set.disjoint_left.mp hPS hx hxS⟩
  obtain ⟨v, hv, hvc, e, he, hev⟩ :=
    SpineCarrier.exists_frontier_cycle_of_homologous_cycles hS hA q p b
    (integralSingularChainsIn_mono 1 hQA hq) hqc
    (integralSingularChainsIn_mono 1 hPA hp) hpc hb hbp
  refine ⟨v, hv, hvc, d + e, Submodule.add_mem _ hd he, ?_⟩
  rw [map_add, hdq, hev]
  abel

private theorem carriesFundamentalGroupOnto_of_firstHomology {S G : Set E3}
    (hS : IsTopologicalSolidTorus S) (hG : IsPathConnected G)
    (hH : CarriesFirstHomologyOnto G S) : CarriesFundamentalGroupOnto G S := by
  refine ⟨hH.1, fun hGS x γ => ?_⟩
  let i : C(G, S) := ⟨inclusion hGS, continuous_inclusion hGS⟩
  let _ : PathConnectedSpace G := isPathConnected_iff_pathConnectedSpace.mp hG
  obtain ⟨a, ha⟩ := hH.2 hGS (hurewiczOne (i x) γ).toAdd
  obtain ⟨β, hβ⟩ := hurewiczOne_surjective x (Multiplicative.ofAdd a)
  refine ⟨β, hS.hurewiczOne_injective (i x) ?_⟩
  apply Multiplicative.toAdd.injective
  rw [hurewiczOne_map, hβ]
  exact ha

private theorem exists_polygon_carrier_of_firstHomology {S U : Set E3}
    (hS : IsCombinatorialSolidTorus S) (hU : IsOpen U)
    (hcarry : CarriesFirstHomologyOnto (frontier S ∩ U) S) :
    ∃ K : Set E3, IsPLSphere 1 K ∧ K ⊆ frontier S ∩ U ∧
      CarriesFundamentalGroupOnto K S := by
  classical
  obtain ⟨e⟩ := nonempty_integralFirstHomology_equiv_int hS.1
  obtain ⟨a, ha⟩ := hcarry.2 hcarry.1 (e.symm 1)
  obtain ⟨c, rfl⟩ := integralOneCycleClass_surjective a
  have hc : spineCarrierHomologyInclusion hcarry.1 (integralOneCycleClass c) = e.symm 1 := ha
  have hcnz : spineCarrierHomologyInclusion hcarry.1 (integralOneCycleClass c) ≠ 0 := by
    rw [hc]
    intro hz
    have hh := congrArg e hz
    simp at hh
  obtain ⟨n, G, hG, hGU, cG, m, hdisj, _horient, hsum⟩ :=
    SpineCarrier.exists_disjoint_oriented_polygons_of_nonzero_cycle hS hU hcarry.1 c hcnz
  change spineCarrierHomologyInclusion hcarry.1 (integralOneCycleClass c) =
    ∑ j, m j • spineCarrierHomologyInclusion ((hGU j).trans hcarry.1)
      (integralOneCycleClass (cG j)) at hsum
  obtain ⟨i, hi⟩ := exists_maximal_firstHomology_image_of_disjoint_polygons hS G hG
    (fun j => (hGU j).trans inter_subset_left) (fun j => (hGU j).trans hcarry.1) hdisj
  have hone : e.symm 1 ∈
      LinearMap.range (spineCarrierHomologyInclusion ((hGU i).trans hcarry.1)) := by
    rw [← hc, hsum]
    apply Submodule.sum_mem
    intro j _hj
    exact (LinearMap.range
      (spineCarrierHomologyInclusion ((hGU i).trans hcarry.1))).toAddSubgroup.zsmul_mem
      (hi j ⟨integralOneCycleClass (cG j), rfl⟩) (m j)
  have hH : CarriesFirstHomologyOnto (G i) S := by
    refine ⟨(hGU i).trans hcarry.1, fun hGS x => ?_⟩
    have hmul : (e x) • e.symm 1 = x := by
      apply e.injective
      simp
    have hx := (LinearMap.range
      (spineCarrierHomologyInclusion ((hGU i).trans hcarry.1))).toAddSubgroup.zsmul_mem hone (e x)
    rw [hmul] at hx
    exact hx
  exact ⟨G i, hG i, hGU i,
    carriesFundamentalGroupOnto_of_firstHomology hS.1 (hG i).isPathConnected_one hH⟩

private theorem isSpine_nonempty {T Z : Set E3} (h : IsSpine T Z) (hT : T.Nonempty) :
    Z.Nonempty := by
  obtain ⟨φ, p, hp, hZ⟩ := h
  obtain ⟨t, ht⟩ := hT
  let q := (φ.symm ⟨t, ht⟩).2
  let p' : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := ⟨p, interior_subset hp⟩
  refine ⟨φ (p', q), ?_⟩
  rw [hZ]
  exact ⟨φ (p', q), ⟨(p', q), rfl, rfl⟩, rfl⟩

theorem exists_polygon_carrier_of_spine {S₁ S₂ T₁ T₂ Z₀ Z₁ : Set (EuclideanSpace ℝ (Fin 3))}
    (hS₁ : IsCombinatorialSolidTorus S₁) (hS₂ : IsCombinatorialSolidTorus S₂)
    (hT₁ : IsTopologicalSolidTorus T₁) (hT₂ : IsTopologicalSolidTorus T₂)
    (hS₁T₁ : S₁ ⊆ interior T₁) (hS₂T₂ : S₂ ⊆ interior T₂)
    (hZ₁T₁ : IsSpine T₁ Z₁) (hZ₁T₂ : IsSpine T₂ Z₁) (hZ₁S₁ : Z₁ ⊆ interior S₁)
    (hZ₁S₂ : Z₁ ⊆ interior S₂) (hZ₀ : Z₀.Nonempty) (hZ₀S₁ : Z₀ ⊆ interior S₁)
    (hZ₀S₂ : Disjoint Z₀ S₂) (hZ₀gen : CarriesFundamentalGroupOnto Z₀ S₁) :
    ∃ K : Set (EuclideanSpace ℝ (Fin 3)), IsPLSphere 1 K ∧ K ⊆ frontier S₂ ∩ interior S₁ ∧
      CarriesFundamentalGroupOnto K S₂ := by
  have hZ₁gen₁ : CarriesFundamentalGroupOnto Z₁ S₁ :=
    ⟨hZ₁S₁.trans interior_subset, fun hsub x =>
      (fundamentalGroup_map_inclusion_bijective_of_isSpine_of_isTopologicalSolidTorus
        hS₁.1 hT₁ hS₁T₁ hZ₁T₁ hsub x).2⟩
  let _ := hZ₁gen₁
  have hZ₁gen₂ : CarriesFundamentalGroupOnto Z₁ S₂ :=
    ⟨hZ₁S₂.trans interior_subset, fun hsub x =>
      (fundamentalGroup_map_inclusion_bijective_of_isSpine_of_isTopologicalSolidTorus
        hS₂.1 hT₂ hS₂T₂ hZ₁T₂ hsub x).2⟩
  have hZ₁ne : Z₁.Nonempty := isSpine_nonempty hZ₁T₂
    (hS₂.1.isPathConnected.nonempty.mono (hS₂T₂.trans interior_subset))
  have hZ₀H := hZ₀gen.carriesFirstHomologyOnto hZ₀ hS₁.1.isPathConnected
  have hZ₀int := carriesFirstHomologyOnto_subset_of_injective hZ₀H hZ₀S₁ interior_subset
    (hS₁.1.integralSingularHomologyMap_interior_injective)
  have htrace := carriesFirstHomologyOnto_frontier_inter_of_cutting hS₂ isOpen_interior
    hZ₀int hZ₀S₂ (hZ₁gen₂.carriesFirstHomologyOnto hZ₁ne hS₂.1.isPathConnected)
    (fun _ hx => ⟨hZ₁S₁ hx, hZ₁S₂ hx⟩)
  exact exists_polygon_carrier_of_firstHomology hS₂ isOpen_interior htrace

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/PolygonCarrierOfSpine.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/CanonicalTowerPolygonCarriers.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem IsCanonicalConfiguration.isSpine_image_solid
    {P : Fin 4 → E3} {D Dint : Fin 3 → Set E3} {J : Fin 4 → Set E3}
    {A S T : Fin 3 → Set E3} {N : Set E3} {φ : E3 → E3}
    {S'' T'' : Fin 3 → Set E3}
    (hc : IsCanonicalConfiguration P D Dint J A S T N φ S'' T'')
    (j : Fin 3) (k : Fin 4) (hk : k = j.castSucc ∨ k = j.succ) :
    IsSpine (φ '' S j) (φ '' J k) := by
  have hSN : S j ⊆ N := hc.unionEq.symm ▸ subset_iUnion S j
  have hp : P k ∈ Dint j := by
    rcases hk with rfl | rfl
    · exact hc.base.chain.segmentSubset j (left_mem_segment ℝ _ _)
    · exact hc.base.chain.segmentSubset j (right_mem_segment ℝ _ _)
  have hsp : IsSpine (S j) (J k) := by
    rw [hc.base.solidEq j, hc.base.circleEq k]
    exact isSpine_revolutionOf_of_mem_cellInterior (hc.base.chain.cell j)
      (hc.base.chain.halfPlane j) hp
  exact hsp.image_of_isEmbedding (hc.isEmbedding.comp (IsEmbedding.inclusion hSN))

variable {φ : E3 → E3} {Pt : ℤ → E3} {Dp Dpint J A S T S'' T'' : ℤ → Set E3}
  {Dimg Dbdimg W I : Set E3} {P' : E3}

theorem IsCanonicalTower.isSpine_outer
    (htw : IsCanonicalTower φ Pt Dp Dpint J A S T S'' T'' Dimg Dbdimg W I P')
    (i k : ℤ) (hk : k = i ∨ k = i + 1) :
    IsSpine (φ '' S i) (φ '' J k) := by
  rcases hk with hk | hk
  · subst k
    simpa using (htw.config i).isSpine_image_solid 0 0 (Or.inl rfl)
  · subst k
    simpa using (htw.config i).isSpine_image_solid 0 1 (Or.inr rfl)

theorem IsCanonicalTower.circle_subset_interior
    (htw : IsCanonicalTower φ Pt Dp Dpint J A S T S'' T'' Dimg Dbdimg W I P')
    (i k : ℤ) (hk : k = i ∨ k = i + 1) : φ '' J k ⊆ interior (S'' i) := by
  have h := htw.config i
  rcases hk with rfl | rfl
  · simpa using (image_mono (h.base.circle_subset_annulus 0 0 (Or.inl rfl))).trans
      (h.annulusImageSubset 0)
  · simpa using (image_mono (h.base.circle_subset_annulus 0 1 (Or.inr rfl))).trans
      (h.annulusImageSubset 0)

theorem IsCanonicalTower.circle_carriesFundamentalGroupOnto
    (htw : IsCanonicalTower φ Pt Dp Dpint J A S T S'' T'' Dimg Dbdimg W I P')
    (i k : ℤ) (hk : k = i ∨ k = i + 1) :
    CarriesFundamentalGroupOnto (φ '' J k) (S'' i) := by
  have hsolid : IsCombinatorialSolidTorus (S'' i) := by
    simpa using (htw.config i).isPolyhedralSolidTorus 0
  have hinner : S'' i ⊆ interior (φ '' S i) := by
    simpa using (htw.config i).innerSubset 0
  have hsp := htw.isSpine_outer i k hk
  exact ⟨(htw.circle_subset_interior i k hk).trans interior_subset, fun hsub x =>
    (fundamentalGroup_map_inclusion_bijective_of_isSpine_of_isTopologicalSolidTorus
      hsolid.1 hsp.isTopologicalSolidTorus hinner hsp hsub x).2⟩

theorem IsCanonicalTower.exists_polygon_carrier_lower
    (htw : IsCanonicalTower φ Pt Dp Dpint J A S T S'' T'' Dimg Dbdimg W I P') (i : ℤ) :
    ∃ K : Set E3, IsPLSphere 1 K ∧ K ⊆ T'' (i + 1) ∩ interior (S'' i) ∧
      CarriesFundamentalGroupOnto K (S'' (i + 1)) := by
  have hsolid : ∀ j, IsCombinatorialSolidTorus (S'' j) := fun j => by
    simpa using (htw.config j).isPolyhedralSolidTorus 0
  have hinner : ∀ j, S'' j ⊆ interior (φ '' S j) := fun j => by
    simpa using (htw.config j).innerSubset 0
  have hsp₁ := htw.isSpine_outer i (i + 1) (Or.inr rfl)
  have hsp₂ := htw.isSpine_outer (i + 1) (i + 1) (Or.inl rfl)
  have hsp₀ := htw.isSpine_outer i i (Or.inl rfl)
  have hother : φ '' J i ⊆ φ '' S (i - 1) :=
    (htw.circle_subset_interior (i - 1) i (Or.inr (by omega))).trans
      (interior_subset.trans (htw.solid_subset_outer (i - 1)))
  have hdis : Disjoint (φ '' J i) (S'' (i + 1)) :=
    (htw.apart (i - 1) (i + 1) (by rw [le_abs]; omega)).mono hother
      (htw.solid_subset_outer (i + 1))
  obtain ⟨K, hK, hsub, hgen⟩ := exists_polygon_carrier_of_spine
    (hsolid i) (hsolid (i + 1)) hsp₁.isTopologicalSolidTorus
    hsp₂.isTopologicalSolidTorus (hinner i) (hinner (i + 1)) hsp₁ hsp₂
    (htw.circle_subset_interior i (i + 1) (Or.inr rfl))
    (htw.circle_subset_interior (i + 1) (i + 1) (Or.inl rfl)) hsp₀.nonempty
    (htw.circle_subset_interior i i (Or.inl rfl)) hdis
    (htw.circle_carriesFundamentalGroupOnto i i (Or.inl rfl))
  exact ⟨K, hK, by rwa [htw.boundary_eq], hgen⟩

theorem IsCanonicalTower.exists_polygon_carrier_upper
    (htw : IsCanonicalTower φ Pt Dp Dpint J A S T S'' T'' Dimg Dbdimg W I P') (i : ℤ) :
    ∃ K : Set E3, IsPLSphere 1 K ∧ K ⊆ T'' i ∩ interior (S'' (i + 1)) ∧
      CarriesFundamentalGroupOnto K (S'' i) := by
  have hsolid : ∀ j, IsCombinatorialSolidTorus (S'' j) := fun j => by
    simpa using (htw.config j).isPolyhedralSolidTorus 0
  have hinner : ∀ j, S'' j ⊆ interior (φ '' S j) := fun j => by
    simpa using (htw.config j).innerSubset 0
  have hsp₁ := htw.isSpine_outer (i + 1) (i + 1) (Or.inl rfl)
  have hsp₂ := htw.isSpine_outer i (i + 1) (Or.inr rfl)
  have hsp₀ := htw.isSpine_outer (i + 1) (i + 2) (Or.inr (by omega))
  have hother : φ '' J (i + 2) ⊆ φ '' S (i + 2) :=
    (htw.circle_subset_interior (i + 2) (i + 2) (Or.inl rfl)).trans
      (interior_subset.trans (htw.solid_subset_outer (i + 2)))
  have hdis : Disjoint (φ '' J (i + 2)) (S'' i) :=
    (htw.apart (i + 2) i (by rw [le_abs]; omega)).mono hother
      (htw.solid_subset_outer i)
  obtain ⟨K, hK, hsub, hgen⟩ := exists_polygon_carrier_of_spine
    (hsolid (i + 1)) (hsolid i) hsp₁.isTopologicalSolidTorus
    hsp₂.isTopologicalSolidTorus (hinner (i + 1)) (hinner i) hsp₁ hsp₂
    (htw.circle_subset_interior (i + 1) (i + 1) (Or.inl rfl))
    (htw.circle_subset_interior i (i + 1) (Or.inr rfl)) hsp₀.nonempty
    (htw.circle_subset_interior (i + 1) (i + 2) (Or.inr (by omega))) hdis
    (htw.circle_carriesFundamentalGroupOnto (i + 1) (i + 2) (Or.inr (by omega)))
  exact ⟨K, hK, by rwa [htw.boundary_eq], hgen⟩

theorem IsCanonicalTower.exists_disjoint_polygon_carriers
    (htw : IsCanonicalTower φ Pt Dp Dpint J A S T S'' T'' Dimg Dbdimg W I P') (i : ℤ) :
    ∃ Klo Khi : Set E3, IsPLSphere 1 Klo ∧ IsPLSphere 1 Khi ∧
      Klo ⊆ T'' i ∩ interior (S'' (i - 1)) ∧
      Khi ⊆ T'' i ∩ interior (S'' (i + 1)) ∧ Disjoint Klo Khi ∧
      CarriesFundamentalGroupOnto Klo (S'' i) ∧
      CarriesFundamentalGroupOnto Khi (S'' i) := by
  obtain ⟨Klo, hlo, hlosub, hlogen⟩ := htw.exists_polygon_carrier_lower (i - 1)
  obtain ⟨Khi, hhi, hhisub, hhigen⟩ := htw.exists_polygon_carrier_upper i
  have hlosub' : Klo ⊆ T'' i ∩ interior (S'' (i - 1)) := by simpa using hlosub
  have hlogen' : CarriesFundamentalGroupOnto Klo (S'' i) := by simpa using hlogen
  refine ⟨Klo, Khi, hlo, hhi, hlosub', hhisub, ?_, hlogen', hhigen⟩
  exact (htw.solid_disjoint (i := i - 1) (k := i + 1) (by rw [le_abs]; omega)).mono
    (hlosub'.trans inter_subset_right |>.trans interior_subset)
    (hhisub.trans inter_subset_right |>.trans interior_subset)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/CanonicalTowerPolygonCarriers.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/CanonicalTowerEssentialSeams.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

private theorem not_boundsDiskIn_of_carriesFundamentalGroupOnto {S G : Set E3}
    (hS : IsCombinatorialSolidTorus S) (hG : G.Nonempty)
    (hgen : CarriesFundamentalGroupOnto G S) : ¬ boundsDiskIn G (frontier S) := by
  rintro ⟨D, r, hr, hD, hrG⟩
  have hGD : G ⊆ D := by
    rw [hrG, ← hr.image_eq]
    exact image_mono fun x hx => hx.1
  exact hS.1.not_carriesFundamentalGroupOnto_of_subset_isPLBall ⟨r, hr⟩
    (hD.trans hS.isPolyhedron.isClosed.frontier_subset) hG hGD hgen

private theorem exists_carrying_trace_circle {ι : Type*} [Finite ι]
    {S R K₀ K₁ : Set E3} {C : ι → Set E3}
    (hS : IsCombinatorialSolidTorus S) (hR : IsClosed R)
    (hK₀ : K₀.Nonempty) (h₀ : K₀ ⊆ frontier S ∩ R)
    (hgen₀ : CarriesFundamentalGroupOnto K₀ S)
    (hK₁ : IsPLSphere 1 K₁) (h₁ : K₁ ⊆ frontier S)
    (hgen₁ : CarriesFundamentalGroupOnto K₁ S) (hdis : Disjoint R K₁)
    (hC : ∀ k, IsPLSphere 1 (C k)) (hCd : Pairwise fun k l => Disjoint (C k) (C l))
    (hcover : frontier S ∩ frontier R = ⋃ k, C k) :
    ∃ k, ¬ boundsDiskIn (C k) (frontier S) ∧ CarriesFundamentalGroupOnto (C k) S := by
  have hΘ := hS.isPLTorus_frontier
  have hTS : frontier S ⊆ S := hS.isPolyhedron.isClosed.frontier_subset
  have hKsep : IsPreconnected (frontier S \ K₁) := by
    by_contra hsep
    exact not_boundsDiskIn_of_carriesFundamentalGroupOnto hS hK₁.nonempty hgen₁
      (hΘ.exists_isPLHomeomorphOn_disk_of_not_isPreconnected_sdiff hK₁ h₁ hsep)
  have hCΘ : ∀ k, C k ⊆ frontier S := fun k =>
    (subset_iUnion C k).trans (hcover.symm.subset.trans inter_subset_left)
  have hCR : ∀ k, C k ⊆ R := fun k =>
    (subset_iUnion C k).trans
      (hcover.symm.subset.trans (inter_subset_right.trans hR.frontier_subset))
  have hCK : ∀ k, Disjoint (C k) K₁ := fun k => hdis.mono (hCR k) Subset.rfl
  let W := frontier S ∩ R
  have hWfr : W ∩ closure (frontier S \ W) ⊆ ⋃ k, C k := by
    have hcl : closure (frontier S \ W) ⊆ (interior R)ᶜ :=
      closure_minimal (fun x hx hxi => hx.2 ⟨hx.1, interior_subset hxi⟩)
        isOpen_interior.isClosed_compl
    intro x hx
    rw [← hcover]
    exact ⟨hx.1.1, subset_closure hx.1.2, hcl hx.2⟩
  have hWS : CarriesFirstHomologyOnto W S :=
    (hgen₀.carriesFirstHomologyOnto hK₀ hS.1.isPathConnected).mono h₀
      (inter_subset_left.trans hTS)
  have hcarry : CarriesFirstHomologyOnto (⋃ k, C k) S := by
    have ht := hΘ.carriesFirstHomologyOnto_iUnion_of_disjoint
      hK₁ h₁ hKsep hC hCΘ hCd hCK inter_subset_left (isClosed_frontier.inter hR)
      (hdis.mono inter_subset_right Subset.rfl) hWfr
      continuous_id.continuousOn (fun _ _ _ _ heq => heq)
      (by simpa only [image_id] using hTS)
      (by simpa only [image_id] using hWS)
    simpa only [image_id] using ht
  obtain ⟨k, hk, -⟩ := exists_surjective_trace_circle hS hC hCΘ hCd hcarry
  have hgen := hS.carriesFundamentalGroupOnto_of_isPreconnected_sdiff
    hK₁ h₁ hgen₁ (hC k) (hCΘ k) (hCK k) hk
  exact ⟨k, not_boundsDiskIn_of_carriesFundamentalGroupOnto hS (hC k).nonempty hgen, hgen⟩

variable {φ : E3 → E3} {Pt : ℤ → E3} {Dp Dpint J A S T S'' T'' : ℤ → Set E3}
  {Dimg Dbdimg W I : Set E3} {P' : E3}

theorem IsCanonicalTower.exists_essential_seam_lower
    (htw : IsCanonicalTower φ Pt Dp Dpint J A S T S'' T'' Dimg Dbdimg W I P') (i : ℤ) :
    ∃ G ∈ traceCircles (T'' (i - 1)) (T'' i), ¬ boundsDiskIn G (T'' i) ∧
      CarriesFundamentalGroupOnto G (S'' i) := by
  obtain ⟨Klo, Khi, hlo, hhi, hlosub, hhisub, -, hlogen, hhigen⟩ :=
    htw.exists_disjoint_polygon_carriers i
  obtain ⟨ι, hι, G, hG, hGdis, hcover⟩ := (htw.config (i - 1)).polygons 0
  let _ := hι
  have hcover' : T'' (i - 1) ∩ T'' i = ⋃ k, G k := by simpa using hcover
  have hcover'' : frontier (S'' i) ∩ frontier (S'' (i - 1)) = ⋃ k, G k := by
    rw [← htw.boundary_eq, ← htw.boundary_eq, inter_comm]
    exact hcover'
  have hsolid : IsCombinatorialSolidTorus (S'' i) := by
    simpa using (htw.config i).isPolyhedralSolidTorus 0
  have hlo' : Klo ⊆ frontier (S'' i) ∩ S'' (i - 1) := by
    rw [← htw.boundary_eq]
    exact hlosub.trans (inter_subset_inter_right _ interior_subset)
  have hhi' : Khi ⊆ frontier (S'' i) := by
    rw [← htw.boundary_eq]
    exact hhisub.trans inter_subset_left
  have hdis : Disjoint (S'' (i - 1)) Khi :=
    (htw.solid_disjoint (i := i - 1) (k := i + 1) (by rw [le_abs]; omega)).mono
      Subset.rfl (hhisub.trans (inter_subset_right.trans interior_subset))
  obtain ⟨k, hk, hgen⟩ := exists_carrying_trace_circle hsolid
    (htw.solid_isPolyhedron (i - 1)).isClosed hlo.nonempty hlo' hlogen
    hhi hhi' hhigen hdis hG hGdis hcover''
  refine ⟨G k, ?_, ?_, hgen⟩
  · rw [traceCircles_eq_range_of_finite_circle_union hG hGdis hcover']
    exact mem_range_self k
  · rwa [htw.boundary_eq]

theorem IsCanonicalTower.exists_essential_seam_upper
    (htw : IsCanonicalTower φ Pt Dp Dpint J A S T S'' T'' Dimg Dbdimg W I P') (i : ℤ) :
    ∃ G ∈ traceCircles (T'' i) (T'' (i + 1)), ¬ boundsDiskIn G (T'' i) ∧
      CarriesFundamentalGroupOnto G (S'' i) := by
  obtain ⟨Klo, Khi, hlo, hhi, hlosub, hhisub, -, hlogen, hhigen⟩ :=
    htw.exists_disjoint_polygon_carriers i
  obtain ⟨ι, hι, G, hG, hGdis, hcover⟩ := (htw.config i).polygons 0
  let _ := hι
  have hcover' : T'' i ∩ T'' (i + 1) = ⋃ k, G k := by simpa using hcover
  have hcover'' : frontier (S'' i) ∩ frontier (S'' (i + 1)) = ⋃ k, G k := by
    rw [← htw.boundary_eq, ← htw.boundary_eq]
    exact hcover'
  have hsolid : IsCombinatorialSolidTorus (S'' i) := by
    simpa using (htw.config i).isPolyhedralSolidTorus 0
  have hhi' : Khi ⊆ frontier (S'' i) ∩ S'' (i + 1) := by
    rw [← htw.boundary_eq]
    exact hhisub.trans (inter_subset_inter_right _ interior_subset)
  have hlo' : Klo ⊆ frontier (S'' i) := by
    rw [← htw.boundary_eq]
    exact hlosub.trans inter_subset_left
  have hdis : Disjoint (S'' (i + 1)) Klo :=
    (htw.solid_disjoint (i := i + 1) (k := i - 1) (by rw [le_abs]; omega)).mono
      Subset.rfl (hlosub.trans (inter_subset_right.trans interior_subset))
  obtain ⟨k, hk, hgen⟩ := exists_carrying_trace_circle hsolid
    (htw.solid_isPolyhedron (i + 1)).isClosed hhi.nonempty hhi' hhigen
    hlo hlo' hlogen hdis hG hGdis hcover''
  refine ⟨G k, ?_, ?_, hgen⟩
  · rw [traceCircles_eq_range_of_finite_circle_union hG hGdis hcover']
    exact mem_range_self k
  · rwa [htw.boundary_eq]

theorem IsCanonicalTower.exists_essential_oddPiece_seams
    (htw : IsCanonicalTower φ Pt Dp Dpint J A S T S'' T'' Dimg Dbdimg W I P') (i : ℤ) :
    ∃ Glo Ghi : Set E3,
      Glo ∈ traceCircles (canonicalOddPiece S'' T'' i) (T'' (2 * i)) ∧
      Ghi ∈ traceCircles (canonicalOddPiece S'' T'' i) (T'' (2 * (i + 1))) ∧
      ¬ boundsDiskIn Glo (T'' (2 * i + 1)) ∧
      ¬ boundsDiskIn Ghi (T'' (2 * i + 1)) ∧ Disjoint Glo Ghi ∧
      CarriesFundamentalGroupOnto Glo (S'' (2 * i + 1)) ∧
      CarriesFundamentalGroupOnto Ghi (S'' (2 * i + 1)) := by
  obtain ⟨Glo, hlo, hloe, hlogen⟩ := htw.exists_essential_seam_lower (2 * i + 1)
  obtain ⟨Ghi, hhi, hhie, hhigen⟩ := htw.exists_essential_seam_upper (2 * i + 1)
  have hlo' : Glo ∈ traceCircles (T'' (2 * i)) (T'' (2 * i + 1)) := by simpa using hlo
  have hhi' : Ghi ∈ traceCircles (T'' (2 * i + 1)) (T'' (2 * (i + 1))) := by
    simpa only [show 2 * i + 1 + 1 = 2 * (i + 1) by omega] using hhi
  refine ⟨Glo, Ghi, ?_, ?_, hloe, hhie, ?_, hlogen, hhigen⟩
  · simpa only [traceCircles, htw.oddPiece_inter_even, inter_comm] using hlo'
  · simpa only [traceCircles, htw.oddPiece_inter_even] using hhi'
  · apply (htw.solid_disjoint (i := 2 * i) (k := 2 * (i + 1))
      (by rw [le_abs]; omega)).mono
    · exact (traceCircles_subset hlo').trans
        (inter_subset_left.trans (htw.boundary_subset_solid _))
    · exact (traceCircles_subset hhi').trans
        (inter_subset_right.trans (htw.boundary_subset_solid _))

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/CanonicalTowerEssentialSeams.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/CanonicalTowerMixedAnnulus.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

def oddTorusSeams (T'' : ℤ → Set E3) (i : ℤ) : Set (Set E3) :=
  traceCircles (T'' (2 * i)) (T'' (2 * i + 1)) ∪
    traceCircles (T'' (2 * i + 1)) (T'' (2 * (i + 1)))

variable {φ : E3 → E3} {Pt : ℤ → E3} {Dp Dpint J A S T S'' T'' : ℤ → Set E3}
  {Dimg Dbdimg W I : Set E3} {P' : E3}

theorem IsCanonicalTower.finite_oddTorusSeams
    (htw : IsCanonicalTower φ Pt Dp Dpint J A S T S'' T'' Dimg Dbdimg W I P') (i : ℤ) :
    (oddTorusSeams T'' i).Finite := by
  apply (htw.finite_traceCircles (2 * i)).union
  simpa only [show 2 * i + 1 + 1 = 2 * (i + 1) by omega] using
    htw.finite_traceCircles (2 * i + 1)

theorem IsCanonicalTower.oddTorusSeams_pairwiseDisjoint
    (htw : IsCanonicalTower φ Pt Dp Dpint J A S T S'' T'' Dimg Dbdimg W I P') (i : ℤ) :
    (oddTorusSeams T'' i).PairwiseDisjoint id := by
  have hTdis : Disjoint (T'' (2 * i)) (T'' (2 * (i + 1))) :=
    (htw.apart (2 * i) (2 * (i + 1)) (by rw [le_abs]; omega)).mono
      (htw.boundary_subset_outer _) (htw.boundary_subset_outer _)
  intro G hG H hH hGH
  rcases hG with hG | hG <;> rcases hH with hH | hH
  · exact pairwiseDisjoint_traceCircles _ _ hG hH hGH
  · exact hTdis.mono ((traceCircles_subset hG).trans inter_subset_left)
      ((traceCircles_subset hH).trans inter_subset_right)
  · exact hTdis.symm.mono ((traceCircles_subset hG).trans inter_subset_right)
      ((traceCircles_subset hH).trans inter_subset_left)
  · exact pairwiseDisjoint_traceCircles _ _ hG hH hGH

theorem IsCanonicalTower.exists_mixed_oddPiece_annulus
    (htw : IsCanonicalTower φ Pt Dp Dpint J A S T S'' T'' Dimg Dbdimg W I P') (i : ℤ) :
    ∃ Glo Ghi B : Set E3,
      Glo ∈ traceCircles (canonicalOddPiece S'' T'' i) (T'' (2 * i)) ∧
      Ghi ∈ traceCircles (canonicalOddPiece S'' T'' i) (T'' (2 * (i + 1))) ∧
      ¬ boundsDiskIn Glo (T'' (2 * i + 1)) ∧
      ¬ boundsDiskIn Ghi (T'' (2 * i + 1)) ∧
      IsPLAnnulusWithEnds B Glo Ghi ∧ B ⊆ T'' (2 * i + 1) ∧
      Disjoint (B \ (Glo ∪ Ghi))
        (⋃ G ∈ {G ∈ oddTorusSeams T'' i | ¬ boundsDiskIn G (T'' (2 * i + 1))}, G) ∧
      IsClosed (T'' (2 * i + 1) \ (B \ (Glo ∪ Ghi))) ∧
      closure (B \ (Glo ∪ Ghi)) = B ∧
      ∀ x ∈ B \ (Glo ∪ Ghi), connectedComponentIn
        (T'' (2 * i + 1) \
          ⋃ G ∈ {G ∈ oddTorusSeams T'' i | ¬ boundsDiskIn G (T'' (2 * i + 1))}, G) x =
        B \ (Glo ∪ Ghi) := by
  classical
  let L := traceCircles (T'' (2 * i)) (T'' (2 * i + 1))
  let H := traceCircles (T'' (2 * i + 1)) (T'' (2 * (i + 1)))
  let Γ := {G ∈ oddTorusSeams T'' i | ¬ boundsDiskIn G (T'' (2 * i + 1))}
  have hΓfin : Γ.Finite := (htw.finite_oddTorusSeams i).subset fun _ hG => hG.1
  let _ := hΓfin.to_subtype
  have hΓsphere : ∀ G : Γ, IsPLSphere 1 (G : Set E3) := by
    intro G
    rcases G.property.1 with hG | hG
    · exact traceCircles_isPLSphere hG
    · exact traceCircles_isPLSphere hG
  have hΓsub : ∀ G : Γ, (G : Set E3) ⊆ T'' (2 * i + 1) := by
    intro G
    rcases G.property.1 with hG | hG
    · exact (traceCircles_subset hG).trans inter_subset_right
    · exact (traceCircles_subset hG).trans inter_subset_left
  have hΓdis : Pairwise fun G H : Γ => Disjoint (G : Set E3) (H : Set E3) := by
    intro G H hne
    exact htw.oddTorusSeams_pairwiseDisjoint i G.property.1 H.property.1
      (fun heq => hne (Subtype.ext heq))
  have hLH : Disjoint L H := by
    apply disjoint_left.mpr
    intro G hL hH
    obtain ⟨x, hx⟩ := (traceCircles_isPLSphere hL).nonempty
    have hlow := (traceCircles_subset hL hx).1
    have hhigh := (traceCircles_subset hH hx).2
    exact disjoint_left.mp
      (htw.apart (2 * i) (2 * (i + 1)) (by rw [le_abs]; omega))
      (htw.boundary_subset_outer _ hlow) (htw.boundary_subset_outer _ hhigh)
  obtain ⟨Glo, Ghi, hlo, hhi, hloe, hhie, -, -, -⟩ := htw.exists_essential_oddPiece_seams i
  have hlo' : Glo ∈ L := by
    simpa only [L, traceCircles, htw.oddPiece_inter_even, inter_comm] using hlo
  have hhi' : Ghi ∈ H := by
    simpa only [H, traceCircles, htw.oddPiece_inter_even] using hhi
  let lo : Γ := ⟨Glo, Or.inl hlo', hloe⟩
  let hi : Γ := ⟨Ghi, Or.inr hhi', hhie⟩
  let color : Γ → Bool := fun G => decide ((G : Set E3) ∈ L)
  have hcolors : color lo ≠ color hi := by
    have hhinL : Ghi ∉ L := fun h => disjoint_left.mp hLH h hhi'
    simp only [color, lo, hi, hlo', hhinL, decide_true, decide_false, ne_eq,
      Bool.true_eq_false, not_false_eq_true]
  have hsolid : IsCombinatorialSolidTorus (S'' (2 * i + 1)) := by
    simpa using (htw.config (2 * i + 1)).isPolyhedralSolidTorus 0
  obtain ⟨a, b, B, hab, hB, hBT, hBdis, hBclosed, hBcl, hBcomp⟩ :=
    hsolid.exists_annulus_between_essential_circles_of_ne_colors
      (fun G : Γ => (G : Set E3)) hΓsphere
      (fun G => by rw [← htw.boundary_eq]; exact hΓsub G) hΓdis
      (fun G => by rw [← htw.boundary_eq]; exact G.property.2) color hcolors
  have hunion : (⋃ G : Γ, (G : Set E3)) = ⋃ G ∈ Γ, G := by
    ext x
    simp only [mem_iUnion, Subtype.exists, exists_prop]
  rw [hunion] at hBdis hBcomp
  rw [← htw.boundary_eq] at hBT hBclosed hBcomp
  have hreverse : ∀ G ∈ L, G ∈ traceCircles (canonicalOddPiece S'' T'' i) (T'' (2 * i)) :=
    fun G hG => by
      simpa only [L, traceCircles, htw.oddPiece_inter_even, inter_comm] using hG
  have hforward : ∀ G ∈ H, G ∈ traceCircles (canonicalOddPiece S'' T'' i)
      (T'' (2 * (i + 1))) := fun G hG => by
    simpa only [H, traceCircles, htw.oddPiece_inter_even] using hG
  by_cases haL : (a : Set E3) ∈ L
  · have hbnL : (b : Set E3) ∉ L := by
      intro hbL
      exact hab (by simp only [color, haL, hbL])
    have hbH : (b : Set E3) ∈ H := b.property.1.resolve_left hbnL
    exact ⟨a, b, B, hreverse a haL, hforward b hbH, a.property.2, b.property.2,
      hB, hBT, hBdis, hBclosed, hBcl, hBcomp⟩
  · have hbL : (b : Set E3) ∈ L := by
      by_contra hbnL
      exact hab (by simp only [color, haL, hbnL])
    have haH : (a : Set E3) ∈ H := a.property.1.resolve_left haL
    refine ⟨b, a, B, hreverse b hbL, hforward a haH, b.property.2, a.property.2,
      hB.symm, hBT, ?_, ?_, ?_, ?_⟩
    · simpa only [union_comm] using hBdis
    · simpa only [union_comm] using hBclosed
    · simpa only [union_comm] using hBcl
    · simpa only [union_comm] using hBcomp

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/CanonicalTowerMixedAnnulus.lean ======
