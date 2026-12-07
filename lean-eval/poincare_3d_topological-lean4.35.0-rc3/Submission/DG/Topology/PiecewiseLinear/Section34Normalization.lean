-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/ChartCellConjugation.lean, DifferentialGeometry/Topology/PiecewiseLinear/ChartCrossingConjugation.lean, DifferentialGeometry/Topology/PiecewiseLinear/ChartSupportedHomology.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34Compact.lean, DifferentialGeometry/Topology/PiecewiseLinear/Moise341Producer.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34DeletedBalls.lean, DifferentialGeometry/Topology/PiecewiseLinear/ControlledGraphNeighborhood.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34TraceAssembly.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34IntrinsicTraceCarrying.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34IntrinsicTraceNonseparating.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34IntrinsicTraceMeetsMeridians.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34IntrinsicTraceCircleModel.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34TraceNormalization.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CompressionLeaf.lean, DifferentialGeometry/Topology/PiecewiseLinear/SupportedCurveCrossings.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34BigonModelUpdate.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34BigonTrace.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34BigonNeighborhood.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34BigonSupport.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34BigonChart.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34BigonSlide.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34Normalization.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.Homeomorph.Conjugate
import Submission.DG.Topology.PiecewiseLinear.ChartImagePLCell
import Submission.DG.Topology.PiecewiseLinear.ChartTameNestedCells
import Submission.DG.Topology.PiecewiseLinear.Section34FaceBallUpdate
import Submission.DG.Topology.PiecewiseLinear.SlabWedgeConjugation
import Submission.DG.Topology.Homeomorph.ConjugateFamily
import Submission.DG.Topology.PiecewiseLinear.BranchSlideEndpoint
import Submission.DG.Topology.PiecewiseLinear.FirstHomologyCarrying
import Submission.DG.External.CanonicalTopology.Topology.Homology.Integral
import Submission.DG.Topology.PiecewiseLinear.CellMapTriangulation
import Submission.DG.Topology.PiecewiseLinear.ControlledInwardPush
import Submission.DG.Topology.PiecewiseLinear.ManifoldInvariance
import Submission.DG.Topology.PiecewiseLinear.MoiseChain
import Submission.DG.Topology.PiecewiseLinear.Section34Frame
import Submission.DG.Topology.PiecewiseLinear.TameNestedCells
import Submission.DG.Topology.PiecewiseLinear.Section34CompactVocabulary
import Submission.DG.Topology.PiecewiseLinear.Section34CompactFaceEnvelopes
import Submission.DG.Topology.PiecewiseLinear.Section34CompactGeneralPosition
import Submission.DG.Topology.PiecewiseLinear.Section34CompactCompressionLeaf
import Submission.DG.Topology.PiecewiseLinear.Section34CompactSplitDiskIntersection
import Submission.DG.Topology.PiecewiseLinear.Section34CompactFaceDisks
import Submission.DG.Topology.PiecewiseLinear.Section34CompactTargetRecognition
import Submission.DG.Topology.PiecewiseLinear.Section34CompactSourceFaceOrder
import Submission.DG.Topology.PiecewiseLinear.Section34CompactGraphApproximation
import Submission.DG.Topology.PiecewiseLinear.Section34CompactBigonSlide
import Submission.DG.Topology.PiecewiseLinear.Section34CompactResidualBalls
import Submission.DG.Topology.PiecewiseLinear.Section34CompactCutAndGraph
import Submission.DG.Topology.PiecewiseLinear.Section34CompactTraceNormalization
import Submission.DG.Topology.PiecewiseLinear.Section30Torus
import Submission.DG.Topology.PiecewiseLinear.Section32PseudoCell
import Submission.DG.Topology.PiecewiseLinear.Section34CapDeletion
import Submission.DG.Topology.PiecewiseLinear.Section34ConfinedTubePiercingConditions
import Submission.DG.Topology.PiecewiseLinear.LabelledCellAssembly
import Submission.DG.Topology.PiecewiseLinear.PLCellOnStability
import Submission.DG.Topology.PiecewiseLinear.Section34Control
import Submission.DG.Topology.PiecewiseLinear.Section34ConfinedTubeCircleRemoval
import Submission.DG.Topology.PiecewiseLinear.Section34EdgeMatchingLeaf
import Submission.DG.Topology.PiecewiseLinear.Section34PiercingPackage
import Submission.DG.Topology.PiecewiseLinear.Section34VertexPreparation
import Submission.DG.Topology.PiecewiseLinear.ControlledGraphCutFrame
import Submission.DG.Topology.PiecewiseLinear.Section34FaceBallVocabulary
import Submission.DG.Topology.PiecewiseLinear.ModelTorusTraceCarrying
import Submission.DG.Topology.PiecewiseLinear.Section34IntrinsicTraceCrossing
import Submission.DG.Topology.PiecewiseLinear.CirclePartition
import Submission.DG.Topology.PiecewiseLinear.Section34IntrinsicExcessCrossings
import Submission.DG.Topology.PiecewiseLinear.Section34IntrinsicSeparatingReturn
import Submission.DG.Topology.PiecewiseLinear.Section34IntrinsicTraceLongitude
import Submission.DG.Topology.PiecewiseLinear.CurveCrossingGeneralPosition
import Submission.DG.Topology.PiecewiseLinear.Section34BigonInvariantUpdate
import Submission.DG.Topology.PiecewiseLinear.CrossingTraceArcNeighborhood
import Submission.DG.Topology.PiecewiseLinear.BigonBoundaryCrossing
import Submission.DG.Topology.PiecewiseLinear.LoopTheoremDiskArcSide
import Submission.DG.Topology.PiecewiseLinear.Section34TargetCells
import Submission.DG.Topology.PiecewiseLinear.Section34BigonCarrier
import Submission.DG.Topology.PiecewiseLinear.Section34FaceTorusCycle
import Submission.DG.Topology.PiecewiseLinear.PlanarBigonNeighborhood
import Submission.DG.Topology.PiecewiseLinear.Section34VertexBallStar
import Submission.DG.Topology.PiecewiseLinear.Section34FaceBalls
import Submission.DG.Topology.PiecewiseLinear.BallUnionFrontier
import Submission.DG.Topology.Homeomorph.SubsetImage
import Submission.DG.Topology.PiecewiseLinear.SphericalDiskPlaneChart
import Submission.DG.Topology.PiecewiseLinear.ChartBigonRemoval
import Submission.DG.Topology.PiecewiseLinear.IsPLHomeomorphIntoMonoOfIsPLCellOn

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/ChartCellConjugation.lean ======
section


open Set Topology
open scoped Manifold

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsPLCellOn.image_conjugateHomeomorph {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {d : ℕ} {S B : Set M}
    (hS : IsPLCellOn d S B) {c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    (hc : c ∈ (plGroupoid 3).maximalAtlas M) (hSc : S ⊆ c.source)
    (Φ : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3))
    (hΦ : IsPLHomeomorphOn Φ univ univ) {K : Set (EuclideanSpace ℝ (Fin 3))}
    (hK : IsCompact K) (hKc : K ⊆ c.target) (hfix : EqOn Φ id Kᶜ) :
    IsPLCellOn d ((c.conjugateHomeomorph Φ hK hKc hfix) '' S)
      ((c.conjugateHomeomorph Φ hK hKc hfix) '' B) := by
  have hmaps : MapsTo Φ c.target c.target := by
    intro x hx
    by_contra hn
    have hnK : Φ x ∉ K := fun hxK => hn (hKc hxK)
    have heq : Φ x = x := Φ.injective (hfix hnK)
    exact hn (by rwa [heq])
  obtain ⟨q, hq, hB⟩ := hS.exists_isPLHomeomorphOn_image_chart hc hSc
  have hball : IsPLBall d (c '' S) := ⟨q, hq⟩
  have hr := hq.trans (hΦ.restrict hball.isPolyhedron (subset_univ _))
  have hR : IsPolyhedron (Φ '' (c '' S)) := (IsPLBall.isPolyhedron ⟨Φ ∘ q, hr⟩)
  have hRc : Φ '' (c '' S) ⊆ c.target := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact hmaps (c.map_source (hSc hx))
  have himg : ∀ A ⊆ S,
      (c.conjugateHomeomorph Φ hK hKc hfix) '' A = c.symm '' (Φ '' (c '' A)) := by
    intro A hAS
    rw [← image_comp, ← image_comp]
    apply image_congr
    intro x hx
    exact c.conjugateMap_of_mem Φ (hSc (hAS hx))
  refine ⟨Φ '' (c '' S), Φ ∘ q, c.symm, hr,
    isPLHomeomorphInto_symm_of_mem_maximalAtlas hc hR hRc, himg S Subset.rfl, ?_⟩
  rw [himg B hS.boundary_subset, image_comp, ← hB]

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/ChartCellConjugation.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/ChartCrossingConjugation.lean ======
section


open Set Topology

namespace OpenPartialHomeomorph

theorem image_conjugateMap_inter_source {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (c : OpenPartialHomeomorph X Y)
    {f : Y → Y} (hmap : MapsTo f c.target c.target) (A : Set X) :
    c '' (c.conjugateMap f '' A ∩ c.source) = f '' (c '' (A ∩ c.source)) := by
  have hsrc : ∀ x, c.conjugateMap f x ∈ c.source ↔ x ∈ c.source := fun x =>
    c.conjugateMap_mem_iff hmap (fun _ hx => iff_of_true hx (c.map_source hx))
      (fun _ hy => iff_of_true (hmap hy) hy) x
  have hcoord : ∀ x ∈ c.source, c (c.conjugateMap f x) = f (c x) := by
    intro x hx
    rw [c.conjugateMap_of_mem f hx, c.right_inv (hmap (c.map_source hx))]
  ext y
  constructor
  · rintro ⟨x, ⟨⟨a, ha, rfl⟩, has⟩, rfl⟩
    have hac := (hsrc a).mp has
    exact ⟨c a, ⟨a, ⟨ha, hac⟩, rfl⟩, (hcoord a hac).symm⟩
  · rintro ⟨x, ⟨a, ⟨ha, has⟩, rfl⟩, rfl⟩
    exact ⟨c.conjugateMap f a, ⟨⟨a, ha, rfl⟩, (hsrc a).mpr has⟩, hcoord a has⟩

end OpenPartialHomeomorph

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem exists_chart_hasPLCrossingAt_conjugate_image
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    (hc : c ∈ (plGroupoid 3).maximalAtlas M) {B Sf : Set M} (hBc : B ⊆ c.source)
    (Φ : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3))
    (hΦ : IsPLHomeomorphOn Φ univ univ) {K : Set (EuclideanSpace ℝ (Fin 3))}
    (hK : IsCompact K) (hKc : K ⊆ c.target) (hfix : EqOn Φ id Kᶜ)
    (hSf : (c.conjugateHomeomorph Φ hK hKc hfix) '' Sf = Sf)
    (hcross : ∀ y ∈ B ∩ Sf, ∃ d ∈ (plGroupoid 3).maximalAtlas M, y ∈ d.source ∧
      HasPLCrossingAt (d '' (B ∩ d.source)) (d '' (Sf ∩ d.source)) (d y)) :
    ∀ y ∈ (c.conjugateHomeomorph Φ hK hKc hfix) '' B ∩ Sf,
      ∃ d ∈ (plGroupoid 3).maximalAtlas M, y ∈ d.source ∧
        HasPLCrossingAt
          (d '' ((c.conjugateHomeomorph Φ hK hKc hfix) '' B ∩ d.source))
          (d '' (Sf ∩ d.source)) (d y) := by
  let Ψ := c.conjugateHomeomorph Φ hK hKc hfix
  have hmap : MapsTo Φ c.target c.target := mapsTo_of_injective_eqOn_compl Φ.injective
    (hfix.mono (compl_subset_compl.mpr hKc))
  have hcoord : ∀ x ∈ c.source, c (Ψ x) = Φ (c x) := by
    intro x hx
    change c (c.conjugateMap Φ x) = Φ (c x)
    rw [c.conjugateMap_of_mem Φ hx, c.right_inv (hmap (c.map_source hx))]
  have himg : ∀ A : Set M,
      c '' (Ψ '' A ∩ c.source) = Φ '' (c '' (A ∩ c.source)) :=
    c.image_conjugateMap_inter_source hmap
  rintro y ⟨⟨x, hxB, rfl⟩, hxSf⟩
  have hxs : x ∈ c.source := hBc hxB
  have hxSf' : x ∈ Sf := by
    obtain ⟨z, hzSf, hzx⟩ := hSf.symm ▸ hxSf
    exact Ψ.injective hzx ▸ hzSf
  obtain ⟨d, hd, hxd, hxdCross⟩ := hcross x ⟨hxB, hxSf'⟩
  have hcCross := hxdCross.image_chart_of_mem_maximalAtlas hc hd hxs hxd
  have hnew := hcCross.image_openPartialHomeomorph Φ.toOpenPartialHomeomorph
    hΦ.isPiecewiseAffineOn (mem_univ _)
  change HasPLCrossingAt (Φ '' (univ ∩ c '' (B ∩ c.source)))
    (Φ '' (univ ∩ c '' (Sf ∩ c.source))) (Φ (c x)) at hnew
  rw [univ_inter, univ_inter, ← himg B, ← himg Sf, hSf, ← hcoord x hxs] at hnew
  refine ⟨c, hc, ?_, hnew⟩
  change c.conjugateMap Φ x ∈ c.source
  rw [c.conjugateMap_of_mem Φ hxs]
  exact c.map_target (hmap (c.map_source hxs))

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/ChartCrossingConjugation.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/ChartSupportedHomology.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem CarriesFirstHomologyOnto.conjugate_image_of_supported_homotopy
    {M E : Type*} [TopologicalSpace M] [T2Space M] [TopologicalSpace E]
    {J Y : Set M} (hJ : CarriesFirstHomologyOnto J Y) (c : OpenPartialHomeomorph M E)
    (Φ : E ≃ₜ E) {K : Set E} (hK : IsCompact K) (hKc : K ⊆ c.target)
    (hfix : EqOn Φ id Kᶜ) (H : E × unitInterval → E) (hH : Continuous H)
    (hH0 : ∀ z, H (z, 0) = z) (hH1 : ∀ z, H (z, 1) = Φ z)
    (hHfix : ∀ t, EqOn (fun z => H (z, t)) id Kᶜ)
    (hHK : ∀ t, MapsTo (fun z => H (z, t)) K K) {Yc : Set E}
    (hYcoord : ∀ x ∈ c.source, x ∈ Y ↔ c x ∈ Yc)
    (hHY : ∀ z t, z ∈ Yc → H (z, t) ∈ Yc) :
    CarriesFirstHomologyOnto ((c.conjugateHomeomorph Φ hK hKc hfix) '' J) Y := by
  let Ψ := c.conjugateHomeomorph Φ hK hKc hfix
  have hmap : ∀ t, MapsTo (fun z => H (z, t)) c.target c.target := by
    intro t z hz
    by_cases hzK : z ∈ K
    · exact hKc (hHK t hzK)
    · have heq : H (z, t) = z := hHfix t hzK
      change H (z, t) ∈ c.target
      rwa [heq]
  let G : unitInterval × M → M := fun w => c.conjugateMap (fun z => H (z, w.1)) w.2
  have hG : Continuous G := c.continuous_conjugateMap_family
    (hH.comp (continuous_snd.prodMk continuous_fst)) hmap hK hKc hHfix
  have hG0 : ∀ x, G (0, x) = x := by
    intro x
    change c.conjugateMap (fun z => H (z, 0)) x = x
    rw [show (fun z => H (z, 0)) = id from funext hH0]
    by_cases hxs : x ∈ c.source
    · rw [c.conjugateMap_of_mem id hxs, id_eq, c.left_inv hxs]
    · exact c.conjugateMap_of_notMem id hxs
  have hG1 : ∀ x, G (1, x) = Ψ x := by
    intro x
    change c.conjugateMap (fun z => H (z, 1)) x = c.conjugateMap Φ x
    rw [show (fun z => H (z, 1)) = Φ from funext hH1]
  have hGY : ∀ t, MapsTo (fun x => G (t, x)) Y Y := fun t =>
    c.mapsTo_conjugateMap (hmap t) hYcoord (fun z hz => hHY z t hz.2)
  have himage : Ψ '' J ⊆ Y := by
    rintro _ ⟨x, hx, rfl⟩
    rw [← hG1]
    exact hGY 1 (hJ.1 hx)
  let g : C(J, Ψ '' J) :=
    ⟨fun x => ⟨Ψ x, x, x.2, rfl⟩,
      (Ψ.continuous.comp continuous_subtype_val).subtype_mk _⟩
  apply hJ.of_homotopic himage g
  refine ⟨{ toFun := fun q => ⟨G (q.1, q.2.1), hGY q.1 (hJ.1 q.2.2)⟩
            continuous_toFun := ?_
            map_zero_left := fun x => Subtype.ext (hG0 x)
            map_one_left := fun x => Subtype.ext (hG1 x) }⟩
  exact (hG.comp (continuous_fst.prodMk
    (continuous_subtype_val.comp continuous_snd))).subtype_mk _

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/ChartSupportedHomology.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34Compact.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe v

section Leaves

variable {C V : Set (EuclideanSpace ℝ (Fin 3))}
  {h f₁ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {ε : ℝ}
  {K K' : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))}
  {src srcBd : Section34CompactLabelOf K K' → Set (EuclideanSpace ℝ (Fin 3))}
  {H : Finset (EuclideanSpace ℝ (Fin 3)) → Set (EuclideanSpace ℝ (Fin 3))}
  {env : Section34CompactSimplexIndex K 3 → Set (EuclideanSpace ℝ (Fin 3))}

end Leaves

section Descent

variable {K K' : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))}
  {h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
  {H : Finset (EuclideanSpace ℝ (Fin 3)) → Set (EuclideanSpace ℝ (Fin 3))}
  {tgtV tgtVBd : Section34CompactVertexIndex K K' → Set (EuclideanSpace ℝ (Fin 3))}
  {tgtE tgtEBd : Section34CompactEdgeIndex K K' → Set (EuclideanSpace ℝ (Fin 3))}

theorem exists_compactTerminalFaceBalls (hK : K.faces.Finite)
    {fbl fblBd : Section34CompactSimplexIndex K 3 → Set (EuclideanSpace ℝ (Fin 3))}
    (hinv : Section34CompactFaceBallInvariants K K' h H tgtV tgtEBd fbl fblBd)
    (hcomp : ∀ (g gBd : Section34CompactSimplexIndex K 3 → Set (EuclideanSpace ℝ (Fin 3)))
      (s : Section34CompactSimplexIndex K 3),
      Section34CompactFaceBallInvariants K K' h H tgtV tgtEBd g gBd →
      Section34CompactCompression K K' tgtVBd tgtE g gBd s →
      ∃ g' gBd' : Section34CompactSimplexIndex K 3 → Set (EuclideanSpace ℝ (Fin 3)),
        Section34CompactFaceBallInvariants K K' h H tgtV tgtEBd g' gBd' ∧
        (∀ s', s' ≠ s → g' s' = g s' ∧ gBd' s' = gBd s') ∧
        section34CompactFaceBallRank tgtV tgtEBd gBd' s <
          section34CompactFaceBallRank tgtV tgtEBd gBd s)
    (hslide : ∀ (g gBd : Section34CompactSimplexIndex K 3 → Set (EuclideanSpace ℝ (Fin 3)))
      (s : Section34CompactSimplexIndex K 3),
      Section34CompactFaceBallInvariants K K' h H tgtV tgtEBd g gBd →
      Section34CompactBigonSlide K K' tgtV tgtVBd tgtE tgtEBd gBd s →
      ∃ g' gBd' : Section34CompactSimplexIndex K 3 → Set (EuclideanSpace ℝ (Fin 3)),
        Section34CompactFaceBallInvariants K K' h H tgtV tgtEBd g' gBd' ∧
        (∀ s', s' ≠ s → g' s' = g s' ∧ gBd' s' = gBd s') ∧
        section34CompactFaceBallRank tgtV tgtEBd gBd' s <
          section34CompactFaceBallRank tgtV tgtEBd gBd s) :
    ∃ fbl' fblBd' : Section34CompactSimplexIndex K 3 → Set (EuclideanSpace ℝ (Fin 3)),
      Section34CompactFaceBallInvariants K K' h H tgtV tgtEBd fbl' fblBd' ∧
      (∀ s, ¬ Section34CompactCompression K K' tgtVBd tgtE fbl' fblBd' s) ∧
      ∀ s, ¬ Section34CompactBigonSlide K K' tgtV tgtVBd tgtE tgtEBd fblBd' s := by
  classical
  have hfin := finite_section34CompactSimplexIndex hK 3
  let _ : Fintype (Section34CompactSimplexIndex K 3) := Fintype.ofFinite _
  have hdrop : ∀ (gBd gBd' : Section34CompactSimplexIndex K 3 → Set (EuclideanSpace ℝ (Fin 3)))
      (s : Section34CompactSimplexIndex K 3), (∀ s', s' ≠ s → gBd' s' = gBd s') →
      section34CompactFaceBallRank tgtV tgtEBd gBd' s <
        section34CompactFaceBallRank tgtV tgtEBd gBd s →
      ∑ s', section34CompactFaceBallRank tgtV tgtEBd gBd' s' <
        ∑ s', section34CompactFaceBallRank tgtV tgtEBd gBd s' := by
    intro gBd gBd' s hoff hlt
    refine Finset.sum_lt_sum (fun s' _ => ?_) ⟨s, Finset.mem_univ s, hlt⟩
    by_cases hs : s' = s
    · subst hs
      exact hlt.le
    · exact (section34CompactFaceBallRank_congr (hoff s' hs)).le
  suffices key : ∀ n : ℕ,
      ∀ g gBd : Section34CompactSimplexIndex K 3 → Set (EuclideanSpace ℝ (Fin 3)),
        ∑ s', section34CompactFaceBallRank tgtV tgtEBd gBd s' = n →
        Section34CompactFaceBallInvariants K K' h H tgtV tgtEBd g gBd →
        ∃ fbl' fblBd' : Section34CompactSimplexIndex K 3 → Set (EuclideanSpace ℝ (Fin 3)),
          Section34CompactFaceBallInvariants K K' h H tgtV tgtEBd fbl' fblBd' ∧
          (∀ s, ¬ Section34CompactCompression K K' tgtVBd tgtE fbl' fblBd' s) ∧
          ∀ s, ¬ Section34CompactBigonSlide K K' tgtV tgtVBd tgtE tgtEBd fblBd' s from
    key _ fbl fblBd rfl hinv
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro g gBd hn hg
    by_cases hc : ∃ s, Section34CompactCompression K K' tgtVBd tgtE g gBd s
    · obtain ⟨s, hs⟩ := hc
      obtain ⟨g', gBd', hinv', hoff, hlt⟩ := hcomp g gBd s hg hs
      exact ih _ (hn ▸ hdrop gBd gBd' s (fun s' hs' => (hoff s' hs').2) hlt) g' gBd' rfl hinv'
    · by_cases hb : ∃ s, Section34CompactBigonSlide K K' tgtV tgtVBd tgtE tgtEBd gBd s
      · obtain ⟨s, hs⟩ := hb
        obtain ⟨g', gBd', hinv', hoff, hlt⟩ := hslide g gBd s hg hs
        exact ih _ (hn ▸ hdrop gBd gBd' s (fun s' hs' => (hoff s' hs').2) hlt) g' gBd' rfl
          hinv'
      · exact ⟨g, gBd, hg, not_exists.mp hc, not_exists.mp hb⟩

end Descent

section Extension

variable {K K' : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))}
  {src srcBd : Section34CompactLabelOf K K' → Set (EuclideanSpace ℝ (Fin 3))}

theorem exists_compactApproximation_of_cellDiagram (hK : K.faces.Finite)
    (hK' : K'.faces.Finite)
    (hsc : ∀ l, IsPLCellOn (section34BoundedDim l) (src l) (srcBd l))
    (hsbd : ∀ l, srcBd l = ⋃ m ∈ section34Face src l \ {l}, src m)
    (hsinter : ∀ l m, src l ∩ src m = ⋃ k ∈ section34Face src l ∩ section34Face src m, src k)
    (hsdim : ∀ l m, src m ⊆ src l → m = l ∨ section34BoundedDim m < section34BoundedDim l)
    {tc tcBd : Section34CompactLabelOf K K' → Set (EuclideanSpace ℝ (Fin 3))}
    (htcell : ∀ l, IsPLCellOn (section34BoundedDim l) (tc l) (tcBd l))
    (htbd : ∀ l, tcBd l = ⋃ m ∈ section34Face src l \ {l}, tc m)
    (htinter : ∀ l m, tc l ∩ tc m = ⋃ k ∈ section34Face src l ∩ section34Face src m, tc k) :
    ∃ F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      IsPLHomeomorphInto 3 F (⋃ l, src l) ∧ ∀ l, F '' src l = tc l := by
  have hfin := finite_section34CompactLabelOf hK hK'
  choose Pp rr uu hrr huu hsceq hsbdeq using hsc
  choose Qq ss vv hss hvv htceq htbdeq using htcell
  refine exists_isPLHomeomorphInto_of_labelledCells section34BoundedDim (section34Face src) Pp Qq
    rr ss uu vv src tc section34BoundedDim_le_three hrr hss huu hvv hsceq htceq
    (fun l m hm => hsdim l m hm) ?_ ?_ hsinter htinter ?_ ?_
  · intro l
    rw [← hsbdeq l]
    exact hsbd l
  · intro l
    rw [← htbdeq l]
    exact htbd l
  · intro x _
    exact ⟨univ, Filter.univ_mem, Set.toFinite _⟩
  · intro y _
    exact ⟨univ, Filter.univ_mem, Set.toFinite _⟩

end Extension

def Moise341OnNeighborhood : Prop :=
  ∀ (C V : Set (EuclideanSpace ℝ (Fin 3))), IsPLBall 3 C → IsOpen V → C ⊆ V →
    ∀ h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      Topology.IsEmbedding (V.domRestrict h) →
    ∀ ε : ℝ, 0 < ε →
      ∃ f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
        IsPLHomeomorphOn f C (f '' C) ∧ ∀ x ∈ C, dist (f x) (h x) < ε

theorem moise341OnNeighborhood (h331 : Moise331OnTube) :
    Moise341OnNeighborhood := by
  classical
  intro C V hC hV hCV h hh ε hε
  obtain ⟨K, K', src, srcBd, H, f₁, hcut, hcar, hgraph⟩ :=
    exists_compactCutAndGraph h331 hC hV hCV hh hε
  have hgen := hgraph.carriesFundamentalGroupOnto
  obtain ⟨env, henv⟩ := exists_compactFaceEnvelopes hV hCV hh hcut hcar hgraph
  obtain ⟨fbl₀, fblBd₀, hfam₀⟩ := exists_compactFaceShellBalls hV hCV hh hcut henv
  obtain ⟨fbl₁, fblBd₁, hfam₁, hgp₁, hgp₂, hfin₁, hfin₂⟩ :=
    exists_compactFaceBallsGeneralPosition hcut hgraph henv hfam₀
  obtain ⟨-, hKfin, hK'fin, -, -, -, hscell, hsbd, hsinter, hsdim, hscover, -, -, -, -, -, -,
    -, htetra, -, -, -, -, hparent, -, -, hends, -, -⟩ := id hcut
  obtain ⟨hcarS, hcarDiam, -⟩ := id hcar
  obtain ⟨-, hf₁, -, -, -, -, -, -, -, hcarV, -⟩ := id hgraph
  obtain ⟨-, -, henvAvoid, henvOverlap, henvCar, -, henvExt⟩ := id henv
  have hrim : ∀ s : Section34CompactSimplexIndex K 3,
      h '' section34CompactSimplexRim s.1 ⊆ interior (fbl₁ s) := fun s =>
    (image_mono (section34CompactSimplexRim_subset s.1)).trans (hfam₁ s).2.1
  have hinv₁ : Section34CompactFaceBallInvariants K K' h H
      (section34CompactVertexBallImage src f₁) (section34CompactSplitDiskImage srcBd f₁)
      fbl₁ fblBd₁ := by
    refine ⟨fun s => (hfam₁ s).1, hrim, fun s w hw => ?_, fun s s' hss => ?_, hgp₁, hgp₂,
      fun s => ?_, hfin₁, hfin₂, fun s t hst => ?_, ?_⟩
    · exact eq_empty_of_subset_empty
        ((inter_subset_inter_left _ (hfam₁ s).2.2).trans (henvAvoid s w hw).subset)
    · exact (inter_subset_inter (hfam₁ s).2.2 (hfam₁ s').2.2).trans (henvOverlap s s' hss)
    · exact compactTraceHomology hgraph henv s (hgen s) (hfam₁ s).1 (hrim s)
        (hfam₁ s).2.2
    · exact (hfam₁ s).2.2.trans (henvCar s t hst)
    · exact section34CompactExterior_mono (fun s => (hfam₁ s).2.2.trans subset_closure) henvExt
  obtain ⟨fbl, fblBd, hinv, hnc, hnb⟩ :=
    exists_compactTerminalFaceBalls (tgtVBd := section34CompactVertexBallImage srcBd f₁)
      (tgtE := section34CompactSplitDiskImage src f₁) hKfin hinv₁
      (fun _ _ s hg hop => by
        obtain ⟨g', gBd', hinv', hoff, hc, hp⟩ :=
          exists_compactCompression hcut hcar hgraph hg s hop
        exact ⟨g', gBd', hinv', hoff, section34CompactFaceBallRank_lt_of_compression hc hp⟩)
      (fun _ _ s hg hop => by
        obtain ⟨g', gBd', hinv', hoff, hc, hp⟩ :=
          exists_compactBigonSlide hcut hcar hgraph hg s hop
        exact ⟨g', gBd', hinv', hoff, section34CompactFaceBallRank_lt_of_bigonSlide hc hp⟩)
  have htrace := compactTrace_of_noOperation hcut hgraph hinv hnc hnb
  obtain ⟨tgtD, tgtDBd, tgtA, tgtABd, tgtP, hdisk⟩ :=
    exists_compactFaceDisks hcut hgraph hinv htrace
  obtain ⟨tgtR, tgtRBd, tgtX, tgtXBd, tgtI, tgtIBd, tgtO, tgtOBd, tgtQ, tgtQBd, hres⟩ :=
    exists_compactResidualBalls hcut hcar hgraph hinv htrace hdisk
  have hface := compactSourceFace_iff_cutLe hcut
  set tc : Section34CompactLabelOf K K' → Set (EuclideanSpace ℝ (Fin 3)) :=
    section34BoundedCell (section34CompactVertexBallImage src f₁) tgtR
      (section34CompactSplitDiskImage src f₁) tgtD tgtX tgtA tgtI tgtP tgtO tgtQ with htcdef
  set tcBd : Section34CompactLabelOf K K' → Set (EuclideanSpace ℝ (Fin 3)) :=
    section34BoundedCell (section34CompactVertexBallImage srcBd f₁) tgtRBd
      (section34CompactSplitDiskImage srcBd f₁) tgtDBd tgtXBd tgtABd tgtIBd (fun _ => ∅)
      tgtOBd tgtQBd with htcbddef
  obtain ⟨htbd, htinter⟩ :=
    compactTargetRecognition hcut hgraph hdisk hres hface tc tcBd htcdef htcbddef
  obtain ⟨hDcell, -, -, -, -, hAcell, -, -, hPcell, -, -, -⟩ := id hdisk
  obtain ⟨hRcell, hXcell, hIcell, hOcell, hQcell, -, -, -, -, -, -, -, -, -, -, -, -, hresCar,
    -, -, -, -, -, -⟩ := id hres
  have hsubV : ∀ w : Section34CompactVertexIndex K K',
      src (.vertexBall w) ⊆ section34CompactCutNeighborhood src := fun w =>
    subset_iUnion (fun v : Section34CompactVertexIndex K K' => src (.vertexBall v)) w
  have hsubE : ∀ e : Section34CompactEdgeIndex K K',
      src (.splitDisk e) ⊆ section34CompactCutNeighborhood src := by
    intro e
    obtain ⟨w, w', -, -, heq⟩ := hends e
    rw [heq]
    exact inter_subset_left.trans (hsubV w)
  have hVcell : ∀ w, IsPLCellOn 3 (section34CompactVertexBallImage src f₁ w)
      (section34CompactVertexBallImage srcBd f₁ w) := fun w =>
    (hscell (.vertexBall w)).image (isPLHomeomorphInto_of_isPLHomeomorphOn_of_subset hf₁
      (hscell (.vertexBall w)).isPolyhedron (hsubV w))
  have hEcell : ∀ e, IsPLCellOn 2 (section34CompactSplitDiskImage src f₁ e)
      (section34CompactSplitDiskImage srcBd f₁ e) := fun e =>
    (hscell (.splitDisk e)).image (isPLHomeomorphInto_of_isPLHomeomorphOn_of_subset hf₁
      (hscell (.splitDisk e)).isPolyhedron (hsubE e))
  have htcell : ∀ l, IsPLCellOn (section34BoundedDim l) (tc l) (tcBd l) := by
    intro l
    cases l with
    | vertexBall w => exact hVcell w
    | tetraBall t => exact hRcell t
    | splitDisk e => exact hEcell e
    | faceDisk s => exact hDcell s
    | patch x => exact hXcell x
    | faceArc a => exact hAcell a
    | edgeArc i => exact hIcell i
    | markedPoint p => exact hPcell p
    | outerFace o => exact hOcell o
    | outerArc q => exact hQcell q
  obtain ⟨F, hF, hFim⟩ := exists_compactApproximation_of_cellDiagram hKfin hK'fin hscell hsbd
    hsinter hsdim htcell htbd htinter
  have hCsub : C ⊆ ⋃ l, src l := by
    rw [hscover]
    exact subset_union_left
  have hdist : ∀ x ∈ C, dist (F x) (h x) < ε := by
    intro x hx
    obtain ⟨l, hl⟩ := mem_iUnion.mp (hCsub hx)
    obtain ⟨m, hm3, hlm⟩ := hparent l
    have hFx : F x ∈ tc m := by
      have h1 : F x ∈ tc l := hFim l ▸ mem_image_of_mem F hl
      have h2 : tc l ⊆ tc m := by
        intro y hy
        have hmem : y ∈ ⋃ k ∈ section34Face src l ∩ section34Face src m, tc k :=
          mem_iUnion₂.mpr ⟨l, ⟨Subset.rfl, hlm⟩, hy⟩
        rw [← htinter l m] at hmem
        exact hmem.2
      exact h2 h1
    have hhx : h x ∈ h '' src m := ⟨x, hlm hl, rfl⟩
    rcases section34BoundedDim_eq_three hm3 with ⟨w, rfl⟩ | ⟨t, rfl⟩
    · obtain ⟨t₀, ht₀, hwt₀⟩ := exists_face_of_section34CompactVertexIndex w
      have hcarw := hcarV w t₀ ht₀ hwt₀
      exact hcarDiam t₀ ht₀ (F x) (interior_subset (hcarw (Or.inr hFx))) (h x)
        (interior_subset (hcarw (Or.inl hhx)))
    · have hQt : src (.tetraBall t) ⊆ convexHull ℝ (t.1 : Set (EuclideanSpace ℝ (Fin 3))) := by
        rw [htetra t]
        exact closure_minimal sdiff_subset (t.1.finite_toSet.isClosed_convexHull ℝ)
      have hstar : convexHull ℝ (t.1 : Set (EuclideanSpace ℝ (Fin 3))) ⊆
          section34CompactCarrierSupport K t.1 := by
        obtain ⟨w, hw⟩ : ∃ w, w ∈ t.1 := Finset.card_pos.mp (by rw [t.2.2]; norm_num)
        intro y hy
        exact mem_iUnion₂.mpr ⟨w, Finset.mem_coe.mpr hw, mem_iUnion₂.mpr ⟨t.1, ⟨t.2.1, hw⟩, hy⟩⟩
      exact hcarDiam t.1 t.2.1 (F x) (hresCar t hFx) (h x)
        (interior_subset (hcarS t.1 t.2.1 ⟨x, hstar (hQt (hlm hl)), rfl⟩))
  have hpl : IsPiecewiseAffineOn F C :=
    (isPLOn_iff_isPiecewiseAffineOn.mp hF.isPLOn).mono_of_isPolyhedron hC.isPolyhedron hCsub
  exact ⟨F, isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn hC.isPolyhedron hpl
    (hF.injOn.mono hCsub).bijOn_image, hdist⟩

theorem moise341_of_onNeighborhood (h331 : Moise331OnTube) : Moise341 := by
  intro C hC h hcont hinj ε hε
  obtain ⟨p, hp, hpC, hpdist⟩ := exists_isPLBall_subset_interior_dist_lt hC hcont (half_pos hε)
  have hpball : IsPLBall 3 (p '' C) := hC.of_isPLHomeomorphOn hp
  have hemb := isEmbedding_domRestrict_interior_of_continuousOn_injOn
    hC.isPolyhedron.isCompact hcont hinj
  obtain ⟨g, hg, hgdist⟩ := moise341OnNeighborhood h331 (p '' C) (interior C) hpball
    isOpen_interior hpC h hemb (ε / 2) (half_pos hε)
  refine ⟨g ∘ p, ?_, fun x hx => ?_⟩
  · rw [image_comp]
    exact hp.trans hg
  · calc dist ((g ∘ p) x) (h x)
        ≤ dist (g (p x)) (h (p x)) + dist (h (p x)) (h x) := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add (hgdist _ ⟨x, hx, rfl⟩) (hpdist x hx)
      _ = ε := add_halves ε

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34Compact.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Moise341Producer.lean ======
section


namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem moise331OnTube : Moise331OnTube :=
  moise331OnTube_of_moise323_of_moise324_of_moise264Orientable moise323 moise324
    moise264Orientable

theorem moise331 : Moise331 :=
  Moise331OnTube.moise331 moise331OnTube

theorem moise341 : Moise341 :=
  moise341_of_onNeighborhood moise331OnTube

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Moise341Producer.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34DeletedBalls.lean ======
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

theorem exists_section34DeletedBalls [T2Space M₁] [SecondCountableTopology M₁]
    [SecondCountableTopology M₂] [HasGroupoid M₁ (plGroupoid 3)] [HasGroupoid M₂ (plGroupoid 3)]
    (hU : IsOpen U) (hh : Topology.IsEmbedding (U.domRestrict h))
    (hframe : Section34CutFrame U 𝒦 𝒦' src srcBd)
    (hN : IsLocallyFiniteRegularNeighborhoodOf (n := 3) (section34CutNeighborhood src)
      (graphSkeletonSpace 𝒦) U)
    (hQlf : ∀ y ∈ ⋃ w, Q w, ∃ V ∈ 𝓝 y, {w | (Q w ∩ V).Nonempty}.Finite)
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34ConfinedTubePiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀
      Ab₁ Bb Bb₀ Bb₁ Sp Tp cnt Pg G)
    (hone : ∀ e, cnt e = 1)
    (hcore : ∀ w, h '' Kcore w ⊆ interior (G w '' Cp w)) :
    ∃ (Dv DvBd : Section34VertexIndex 𝒦 𝒦' → Set M₂)
      (Dd DdBd : Section34EdgeIndex 𝒦 𝒦' → Set M₂),
      (∀ w, Dv w = G w '' Cp w \
        ⋃ (e : Section34EdgeIndex 𝒦 𝒦') (_ : (ends e).2 = w),
          interior (G (ends e).1 '' Cp (ends e).1)) ∧
        (∀ w, IsPLCellOn 3 (Dv w) (DvBd w)) ∧
        (∀ e, IsPLCellOn 2 (Dd e) (DdBd e)) ∧
        (∀ e, Dv (ends e).1 ∩ Dv (ends e).2 = Dd e) ∧
        (∀ e, Dd e ⊆ DvBd (ends e).1 ∩ DvBd (ends e).2) ∧
        (∀ w, h '' simplexBody 𝒦' w.1 ⊆ interior (Dv w)) ∧
        (⋃ w, Dv w) ∈ nhdsSet (h '' graphSkeletonSpace 𝒦) := by
  let _ := hU
  let _ := hh
  let _ := hN
  let _ := hQlf
  let _ : T2Space M₁ := inferInstance
  let _ : SecondCountableTopology M₁ := inferInstance
  let _ : SecondCountableTopology M₂ := inferInstance
  let _ : HasGroupoid M₁ (plGroupoid 3) := inferInstance
  let _ : FiniteDimensional ℝ Ea := inferInstance
  obtain ⟨-, -, -, -, hCp, -, -, -, hends, -, -, -, -, -, hAa, hBb, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, hKc, hΓ, -⟩ := hprep
  obtain ⟨-, -, -, -, -, -, hbd, hAb, -, -, hGCp, -, -, -, -, -, hcnt, hPg, -, -, hover,
    hbody⟩ := hpack
  have hB : ∀ w, IsPLCellOn 3 (G w '' Cp w) (frontier (G w '' Cp w)) := by
    intro w
    have h1 := (hCp w).image (hGCp w)
    rw [h1.boundary_eq_frontier] at h1
    exact h1
  have hfr : ∀ w, frontier (G w '' Cp w) = G w '' CpBd w := fun w =>
    ((hCp w).image (hGCp w)).boundary_eq_frontier.symm
  have hfin : ∀ w, {e | (ends e).2 = w}.Finite := finite_splitDisk_of_section34CutFrame hframe
    (fun e => (ends e).2) (fun e => by rw [(hends e).2.2]; exact inter_subset_right)
  have hone' : ∀ e, 0 < cnt e := fun e => by rw [hone e]; exact zero_lt_one
  have hBC : ∀ e, frontier (G (ends e).2 '' Cp (ends e).2) ∩
      frontier (G (ends e).1 '' Cp (ends e).1) = Pg e 0 := by
    intro e
    have hAaC : Aa e ⊆ CpBd (ends e).1 := by rw [(hAa e).1]; exact inter_subset_left
    rw [hfr, hfr, inter_comm]
    apply Subset.antisymm
    · intro z hz
      have hz' := (hbd e hz).1
      have hzU : z ∈ ⋃ i < cnt e, Pg e i := by
        rw [← (hcnt e).2]
        exact ⟨image_mono sdiff_subset hz'.1, image_mono sdiff_subset hz'.2⟩
      obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.mp hzU
      rw [hone e, Nat.lt_one_iff] at hi
      subst hi
      exact hzi
    · intro z hz
      obtain ⟨-, hsub⟩ := hPg e 0 (hone' e)
      exact ⟨image_mono (sdiff_subset.trans hAaC) (hsub hz).1,
        image_mono (sdiff_subset.trans (hBb e).1) (hsub hz).2⟩
  obtain ⟨s₀, hs₀⟩ : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1).Nonempty :=
    NormedSpace.sphere_nonempty.mpr zero_le_one
  have hann : ∀ e, (∃ a ∈ Ab₀ e, a ∈ CpBd (ends e).1) ∧ ∃ b ∈ Ab₁ e, b ∈ CpBd (ends e).1 := by
    intro e
    obtain ⟨hAeq, φ, h0, h1⟩ := hAa e
    have hsub : Aa e ⊆ CpBd (ends e).1 := by rw [hAeq]; exact inter_subset_left
    let q₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × Icc (0 : ℝ) 1 :=
      (⟨s₀, hs₀⟩, ⟨0, left_mem_Icc.mpr zero_le_one⟩)
    let q₁ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × Icc (0 : ℝ) 1 :=
      (⟨s₀, hs₀⟩, ⟨1, right_mem_Icc.mpr zero_le_one⟩)
    refine ⟨⟨(φ q₀ : M₁), ?_, hsub (φ q₀).2⟩, ⟨(φ q₁ : M₁), ?_, hsub (φ q₁).2⟩⟩
    · rw [h0]
      exact ⟨φ q₀, ⟨q₀, rfl, rfl⟩, rfl⟩
    · rw [h1]
      exact ⟨φ q₁, ⟨q₁, rfl, rfl⟩, rfl⟩
  have hin : ∀ e, (frontier (G (ends e).1 '' Cp (ends e).1) ∩
      interior (G (ends e).2 '' Cp (ends e).2)).Nonempty := by
    intro e
    obtain ⟨⟨a, ha0, haC⟩, -⟩ := hann e
    refine ⟨G (ends e).1 a, ?_, (hAb e).1 (mem_image_of_mem _ ha0)⟩
    rw [hfr]
    exact mem_image_of_mem _ haC
  have hout : ∀ e, ¬ frontier (G (ends e).1 '' Cp (ends e).1) ⊆
      G (ends e).2 '' Cp (ends e).2 := by
    intro e hsub
    obtain ⟨-, b, hb1, hbC⟩ := hann e
    have hbf : G (ends e).1 b ∈ frontier (G (ends e).1 '' Cp (ends e).1) := by
      rw [hfr]
      exact mem_image_of_mem _ hbC
    exact disjoint_left.mp (hAb e).2 (mem_image_of_mem _ hb1) (hsub hbf)
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := isPLCellOn_sdiff_iUnion_interior_of_caps
    (B := fun w => G w '' Cp w) (C := fun e => Pg e 0)
    (Dv := fun w => G w '' Cp w \ ⋃ (e : Section34EdgeIndex 𝒦 𝒦') (_ : (ends e).2 = w),
      interior (G (ends e).1 '' Cp (ends e).1))
    hB hfin (fun e => (hends e).1) (fun e => (hPg e 0 (hone' e)).1) hBC hin hout hover
    (fun _ => rfl)
  refine ⟨fun w => G w '' Cp w \ ⋃ (e : Section34EdgeIndex 𝒦 𝒦') (_ : (ends e).2 = w),
      interior (G (ends e).1 '' Cp (ends e).1),
    fun w => frontier (G w '' Cp w \ ⋃ (e : Section34EdgeIndex 𝒦 𝒦') (_ : (ends e).2 = w),
      interior (G (ends e).1 '' Cp (ends e).1)),
    fun e => frontier (G (ends e).1 '' Cp (ends e).1) ∩ G (ends e).2 '' Cp (ends e).2,
    fun e => Pg e 0, fun _ => rfl, h1, h2, h3, h4, fun w => ?_, ?_⟩
  · intro y hy
    refine h5 w ⟨hcore w (image_mono (hKc w).2.1 hy), fun hyU => ?_⟩
    obtain ⟨e, he, hye⟩ := mem_iUnion₂.mp hyU
    have hne' : w ≠ (ends e).1 := fun h' => (hends e).1 (h'.symm.trans he.symm)
    exact disjoint_left.mp (hbody w (ends e).1 hne') hy hye
  · rw [mem_nhdsSet_iff_forall]
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨w, hxw⟩ := mem_iUnion.mp (hΓ hx)
    exact Filter.mem_of_superset (isOpen_interior.mem_nhds (hcore w (mem_image_of_mem h hxw)))
      (interior_subset.trans (h6 w))

end Leaves

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34DeletedBalls.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/ControlledGraphNeighborhood.lean ======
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

omit [FiniteDimensional ℝ Ea] in
theorem section34Marker_of_dist_lt
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀
      Ab₁ Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hGp : ∀ w, IsPLHomeomorphInto 3 (G w) (Cp w))
    (hGdist : ∀ w, ∀ x ∈ Cc w, dist (G w x) (h x) < ε w) (w : Section34VertexIndex 𝒦 𝒦') :
    h '' simplexBody 𝒦' w.1 ⊆ interior (G w '' Cp w) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, hkc, -⟩ := id hprep
  exact (image_mono (hkc w).2.1).trans ((section34MarkerConditions hprep hGp hGdist).1 w)

end Leaves

theorem controlledGraphNeighborhood (h341 : Moise341) :
    ControlledGraphNeighborhoodStatement.{u} := by
  intro M₁ M₂ _ _ _ _ _ _ _ _ _ U hU h hh Ea _ _ _ 𝒦 h𝒦 η H hH W hW hΓW hWU ψ hψc hψpos
  obtain ⟨-, hHsub, hHlf, -, -, hHchart⟩ := id hH
  obtain ⟨𝒦', src, srcBd, car, Q, ct, Sd, hframe, hN, hNW, hcarF, hcarS, hcarfib, hQint, hQH,
      hQsmall, hQsep, -, htorus⟩ :=
    exists_section34CutFrame hU hh 𝒦 h𝒦 η H hH hW hΓW hWU ψ hψc hψpos
  have hHfib : ∀ y ∈ h '' U, ∃ V ∈ 𝓝[h '' U] y,
      {t | ∃ w : Section34VertexIndex 𝒦 𝒦', car w = t ∧ (H t ∩ V).Nonempty}.Finite := by
    intro y hy
    obtain ⟨V, hV, hfin⟩ := hHlf y hy
    refine ⟨V, hV, hfin.subset ?_⟩
    rintro t ⟨w, hw, hmem⟩
    exact ⟨hw ▸ hcarF w, hmem⟩
  have hQlf : ∀ y ∈ ⋃ w, Q w, ∃ V ∈ 𝓝 y, {w | (Q w ∩ V).Nonempty}.Finite :=
    exists_nhds_finite_of_subset_carriers (h '' U) Q H car hQH
      (fun w => hHsub _ (hcarF w)) hcarfib hHfib
  have hQsub : ∀ w : Section34VertexIndex 𝒦 𝒦', Q w ⊆ h '' U := fun w =>
    (hQH w).trans (hHsub _ (hcarF w))
  have hQlfU : LocallyFinite fun w : Section34VertexIndex 𝒦 𝒦' =>
      {y : h '' U | (y : M₂) ∈ Q w} :=
    locallyFinite_subtype_of_subset_carriers (h '' U) Q H car hQH hcarfib hHfib
  obtain ⟨Cp, CpBd, Cc, CcBd, Kcore, ends, Sn, Tn, Aa, Ab₀, Ab₁, Bb, Bb₀, Bb₁, Bc, Bc₀, Bc₁, ε,
      hprep⟩ := exists_section34VertexPreparation hU hh hframe hN hQint fun w => by
    obtain ⟨c, hc, hcs⟩ := hHchart _ (hcarF w)
    exact ⟨c, hc, (((hQint w).trans interior_subset).trans (hQH w)).trans hcs⟩
  obtain ⟨-, -, hsubs, -, hcpcell, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hnonadj, -⟩ := id hprep
  obtain ⟨Sp, Tp, cnt, Pg, G₁, hpack, hG₁dist⟩ :=
    exists_section34PiercingPackage h341 hU hh hframe hN hQsub hQlfU hprep
  obtain ⟨-, -, -, hSpdef, -, -, -, -, -, -, hGp₁, -⟩ := id hpack
  obtain ⟨hcore₁, hkdisj₁, -⟩ := section34MarkerConditions hprep hGp₁ hG₁dist
  have hSpK : ∀ w e, Disjoint (h '' Kcore w) (Sp e) := by
    intro w e
    rw [(hSpdef e).1]
    exact hkdisj₁ w e
  obtain ⟨G₂, cnt₂, Pg₂, hpack₂, hone, hoff₂, -⟩ :=
    exists_section34ConfinedTubePiercingConditions_count_eq_one hprep hpack
  obtain ⟨-, hGQ₂, -, -, -, -, -, -, -, -, hGp₂, -, -, hCpdisj₂, -, -, -, -, -, -, hLdisj₂,
    -⟩ := id hpack₂
  have hcore₂ : ∀ w, h '' Kcore w ⊆ interior (G₂ w '' Cp w) :=
    section34Core_of_eqOn_off_support G₂ hcpcell (fun w => (hsubs w).2.1) hGp₁ hGp₂ hcore₁
      hSpK hoff₂
  obtain ⟨Dv, DvBd, Dd, DdBd, hDvdef, hDv, hDd, hDmeet, hDdBd, hDmark, hDnbhd⟩ :=
    exists_section34DeletedBalls hU hh hframe hN hQlf hprep hpack₂ hone hcore₂
  have hDvP : ∀ w, Dv w ⊆ G₂ w '' Cp w := by
    intro w
    rw [hDvdef w]
    exact Set.sdiff_subset
  have hDvQ : ∀ w, Dv w ⊆ Q w := fun w =>
    (hDvP w).trans ((image_mono (hsubs w).2.1).trans (hGQ₂ w))
  have hDadj : ∀ w w', w ≠ w' → (Dv w ∩ Dv w').Nonempty → ∃ e : Section34EdgeIndex 𝒦 𝒦',
      (w = (ends e).1 ∧ w' = (ends e).2) ∨ (w = (ends e).2 ∧ w' = (ends e).1) := by
    intro w w' hne hmeet
    by_contra hcon
    obtain ⟨y, hy₁, hy₂⟩ := hmeet
    exact Set.disjoint_left.mp (hCpdisj₂ w w' (hnonadj w w' hne hcon)) (hDvP w hy₁)
      (hDvP w' hy₂)
  have hDddisj : ∀ e d, e ≠ d → Disjoint (Dd e) (Dd d) := by
    intro e d hne
    rw [← hDmeet e, ← hDmeet d]
    exact (hLdisj₂ e d hne).mono (inter_subset_inter (hDvP _) (hDvP _))
      (inter_subset_inter (hDvP _) (hDvP _))
  obtain ⟨G, hG, hGD, hcompat, hmeet, hrim, hcert⟩ :=
    exists_section34EdgeMatching hU hh hframe hN hQsep hQlf htorus hprep hpack₂ Dv DvBd Dd
      DdBd hDvdef hDv hDd hDmeet hDdBd hDadj hDddisj hDvQ hDnbhd
  have hGQ : ∀ w, G w '' src (Section34Label.vertexBall w) ⊆ Q w := by
    intro w
    rw [hGD w]
    exact hDvQ w
  have hmarker : ∀ w, h '' simplexBody 𝒦' w.1 ⊆
      interior (G w '' src (Section34Label.vertexBall w)) := by
    intro w
    rw [hGD w]
    exact hDmark w
  have hGnbhd : (⋃ w, G w '' src (Section34Label.vertexBall w)) ∈
      nhdsSet (h '' graphSkeletonSpace 𝒦) := by
    have hEq : (⋃ w, G w '' src (Section34Label.vertexBall w)) = ⋃ w, Dv w :=
      iUnion_congr fun w => hGD w
    rw [hEq]
    exact hDnbhd
  obtain ⟨-, -, -, hcell, -, -, -, hLF, hcover, -, -, -, -, -, -, -, -, -, -, -, -, -,
      hsplit, -, -⟩ := id hframe
  obtain ⟨-, -, htor, -, -⟩ := id htorus
  have hCclosed : ∀ w, IsClosed (src (Section34Label.vertexBall w)) := fun w =>
    (hcell _).isCompact.isClosed
  have hDclosed : ∀ w, IsClosed (G w '' src (Section34Label.vertexBall w)) := fun w =>
    ((hcell _).isCompact.image_of_continuousOn (hG w).continuousOn).isClosed
  have hsub : ∀ w, src (Section34Label.vertexBall w) ⊆ U := fun w =>
    (subset_iUnion src (Section34Label.vertexBall w)).trans hcover.subset
  have hsrcLF : ∀ x ∈ ⋃ w, src (Section34Label.vertexBall w), ∃ V ∈ 𝓝 x,
      {w | (src (Section34Label.vertexBall w) ∩ V).Nonempty}.Finite := by
    intro x hx
    obtain ⟨w₀, hw₀⟩ := mem_iUnion.mp hx
    obtain ⟨V, hV, hfin⟩ := hLF x (hsub w₀ hw₀)
    refine ⟨V, hV, Set.Finite.of_finite_image (f := fun w =>
      (Section34Label.vertexBall w : Section34CutLabelOf 𝒦 𝒦'))
      (hfin.subset ?_) ?_⟩
    · rintro _ ⟨w, hw, rfl⟩
      exact hw
    · intro a _ b _ hab
      simpa using hab
  have htgtLF : ∀ y ∈ ⋃ w, G w '' src (Section34Label.vertexBall w), ∃ V ∈ 𝓝 y,
      {w | (G w '' src (Section34Label.vertexBall w) ∩ V).Nonempty}.Finite := by
    refine exists_nhds_finite_of_subset_carriers (h '' U) _ H car
      (fun w => (hGQ w).trans (hQH w)) (fun w => hHsub _ (hcarF w)) hcarfib ?_
    intro y hy
    obtain ⟨V, hV, hfin⟩ := hHlf y hy
    refine ⟨V, hV, hfin.subset ?_⟩
    rintro t ⟨w, hw, hmem⟩
    exact ⟨hw ▸ hcarF w, hmem⟩
  obtain ⟨f₁, hf₁, hf₁G, hf₁im⟩ :=
    exists_isPLHomeomorphInto_dualCellPaste h (fun w => src (.vertexBall w)) G hCclosed
      hDclosed hG hcompat hmeet hsrcLF htgtLF
  have himg : ∀ w, f₁ '' src (Section34Label.vertexBall w) =
      G w '' src (Section34Label.vertexBall w) := fun w => (hf₁G w).image_eq
  have hfun : (fun w => f₁ '' src (Section34Label.vertexBall w)) =
      fun w => G w '' src (Section34Label.vertexBall w) := funext himg
  have hf₁Q : ∀ w, f₁ '' src (Section34Label.vertexBall w) ⊆ Q w := by
    intro w
    rw [himg w]
    exact hGQ w
  have hnbhd : f₁ '' section34CutNeighborhood src ∈ nhdsSet (h '' graphSkeletonSpace 𝒦) := by
    have hrw : f₁ '' section34CutNeighborhood src =
        ⋃ w, G w '' src (Section34Label.vertexBall w) := hf₁im
    rw [hrw]
    exact hGnbhd
  have hmer : ∀ s : Section34SimplexIndex 𝒦 3,
      CarriesFundamentalGroupOnto (h '' simplexRim 𝒦 s.1)
        (section34FaceTorus (fun w => G w '' src (Section34Label.vertexBall w)) s) := by
    intro s
    obtain ⟨S₁, Te, Φ, -, -, hΦ, hS₁, hTe, h₁T, hT₂, hshell, hspine, hJe⟩ := hcert s
    exact carriesFundamentalGroupOnto_of_nestedSolidTorus
      ((hrim s).trans interior_subset) Φ hΦ hS₁ (htor s).1 hTe h₁T hT₂ hshell hspine hJe
  refine ⟨𝒦', src, srcBd, car, f₁, hframe, hN, hNW, hf₁, hnbhd, ?_, ?_, ?_, ?_, ?_, ?_,
    hcarF, hcarS, hcarfib, ?_⟩
  · intro x hx
    obtain ⟨w, hw⟩ := mem_iUnion.mp hx
    refine hQsmall w x hw (f₁ x) (hf₁Q w ⟨x, hw, rfl⟩) (h x) ?_
    exact interior_subset (hQint w ⟨x, hw, rfl⟩)
  · intro w
    rw [himg w]
    exact hmarker w
  · intro e s hne
    obtain ⟨w, w', hww', hunion, hdisk⟩ := hsplit e
    have hwsub : src (Section34Label.splitDisk e) ⊆
        src (Section34Label.vertexBall w) := hdisk ▸ inter_subset_left
    have hw'sub : src (Section34Label.splitDisk e) ⊆
        src (Section34Label.vertexBall w') := hdisk ▸ inter_subset_right
    have hw : Section34Incident w.1 s.1 := by
      refine hQsep w s ?_
      obtain ⟨y, hy₁, hy₂⟩ := hne
      exact ⟨y, hf₁Q w (image_mono hwsub hy₁), hy₂⟩
    have hw' : Section34Incident w'.1 s.1 := by
      refine hQsep w' s ?_
      obtain ⟨y, hy₁, hy₂⟩ := hne
      exact ⟨y, hf₁Q w' (image_mono hw'sub hy₁), hy₂⟩
    have hkey : ((e.1 : Finset Ea) : Set Ea) ⊆ convexHull ℝ ((s.1 : Finset Ea) : Set Ea) := by
      rw [hunion]
      exact union_subset hw hw'
    exact hkey
  · intro w s hne
    obtain ⟨y, hy₁, hy₂⟩ := hne
    exact hQsep w s ⟨y, hf₁Q w hy₁, hy₂⟩
  · intro s
    rw [hfun]
    exact hrim s
  · intro s
    rw [hfun]
    exact hmer s
  · intro w
    refine union_subset ?_ ((hf₁Q w).trans (hQH w))
    exact fun y hy => hQH w (interior_subset (hQint w hy))

theorem controlledGraphNeighborhoodStatement : ControlledGraphNeighborhoodStatement.{u} :=
  controlledGraphNeighborhood moise341

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/ControlledGraphNeighborhood.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34TraceAssembly.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
  [MetricSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂]
  {U : Set M₁} {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {tgtV tgtVBd : Section34VertexIndex 𝒦 𝒦' → Set M₂}
  {tgtE tgtEBd : Section34EdgeIndex 𝒦 𝒦' → Set M₂}
  {fbl fblBd : Section34SimplexIndex 𝒦 3 → Set M₂}

theorem section34_trace_of_intrinsic_operation_dichotomies
    (hcircles : ∀ s : Section34SimplexIndex 𝒦 3, ∃ (r : ℕ) (J : Fin r → Set M₂),
      0 < r ∧ (∀ i, IsPolyhedralSphere (n := 3) 1 (J i)) ∧
      Pairwise (fun i j => Disjoint (J i) (J j)) ∧
      fblBd s ∩ frontier (⋃ w, tgtV w) = ⋃ i, J i ∧
      fblBd s ∩ frontier (section34FaceTorus tgtV s) = ⋃ i, J i)
    (hmeet : ∀ (s : Section34SimplexIndex 𝒦 3) (J : Set M₂),
      IsPolyhedralSphere (n := 3) 1 J → J ⊆ fblBd s ∩ frontier (⋃ w, tgtV w) →
      ∀ e : Section34EdgeIndex 𝒦 𝒦', Section34Incident e.1 s.1 →
        (J ∩ tgtEBd e).Nonempty ∨ ∃ t,
          Section34Compression 𝒦 𝒦' tgtVBd tgtE fbl fblBd t ∨
          Section34BigonSlide 𝒦 𝒦' tgtV tgtVBd tgtE tgtEBd fblBd t)
    (hexcess : ∀ (s : Section34SimplexIndex 𝒦 3) (J : Set M₂),
      IsPolyhedralSphere (n := 3) 1 J → J ⊆ fblBd s ∩ frontier (⋃ w, tgtV w) →
      ∀ e : Section34EdgeIndex 𝒦 𝒦', Section34Incident e.1 s.1 →
        (J ∩ tgtEBd e).Nontrivial → ∃ t,
          Section34Compression 𝒦 𝒦' tgtVBd tgtE fbl fblBd t ∨
          Section34BigonSlide 𝒦 𝒦' tgtV tgtVBd tgtE tgtEBd fblBd t)
    (hnc : ∀ s, ¬ Section34Compression 𝒦 𝒦' tgtVBd tgtE fbl fblBd s)
    (hnb : ∀ s, ¬ Section34BigonSlide 𝒦 𝒦' tgtV tgtVBd tgtE tgtEBd fblBd s) :
    Section34Trace 𝒦 𝒦' tgtV tgtEBd fblBd := by
  classical
  choose r F hr hF hdis hFN hFT using hcircles
  let J := fun s (i : ℕ) => if hi : i < r s then F s ⟨i, hi⟩ else ∅
  have hJi (s) (i : ℕ) (hi : i < r s) : J s i = F s ⟨i, hi⟩ := dite_eq_left hi
  have hU (s) : (⋃ i < r s, J s i) = ⋃ i : Fin (r s), F s i := by
    ext x
    simp only [mem_iUnion]
    constructor
    · rintro ⟨i, hi, hx⟩
      exact ⟨⟨i, hi⟩, by rwa [hJi s i hi] at hx⟩
    · rintro ⟨i, hx⟩
      exact ⟨i, i.isLt, by rwa [hJi s i i.isLt]⟩
  have hsub (s) (i : Fin (r s)) : F s i ⊆ fblBd s ∩ frontier (⋃ w, tgtV w) := by
    intro x hx
    exact (hFN s).symm.subset (mem_iUnion.mpr ⟨i, hx⟩)
  have hop (t) : ¬ (Section34Compression 𝒦 𝒦' tgtVBd tgtE fbl fblBd t ∨
      Section34BigonSlide 𝒦 𝒦' tgtV tgtVBd tgtE tgtEBd fblBd t) :=
    fun h => h.elim (hnc t) (hnb t)
  refine ⟨r, J, hr, ?_, ?_, ?_, ?_, ?_⟩
  · intro s i hi
    rw [hJi s i hi]
    exact hF s ⟨i, hi⟩
  · intro s i hi j hj hij
    rw [hJi s i hi, hJi s j hj]
    exact hdis s (fun h => hij (congrArg Fin.val h))
  · exact fun s => (hFN s).trans (hU s).symm
  · exact fun s => (hFT s).trans (hU s).symm
  · intro s i hi e he
    rw [hJi s i hi]
    have hnon : (F s ⟨i, hi⟩ ∩ tgtEBd e).Nonempty := by
      rcases hmeet s (F s ⟨i, hi⟩) (hF s ⟨i, hi⟩) (hsub s ⟨i, hi⟩) e he with h | ⟨t, h⟩
      · exact h
      · exact (hop t h).elim
    obtain ⟨p, hp⟩ := hnon
    refine ⟨p, Subset.antisymm ?_ (singleton_subset_iff.mpr hp)⟩
    intro x hx
    apply mem_singleton_iff.mpr
    by_contra hxp
    obtain ⟨t, ht⟩ := hexcess s (F s ⟨i, hi⟩) (hF s ⟨i, hi⟩) (hsub s ⟨i, hi⟩)
      e he ⟨x, hx, p, hp, hxp⟩
    exact hop t ht

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34TraceAssembly.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34IntrinsicTraceCarrying.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea] [FiniteDimensional ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [ChartedSpace E3 M₁]
  [MetricSpace M₂] [ChartedSpace E3 M₂]
  {U : Set M₁} {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {src srcBd : Section34CutLabelOf 𝒦 𝒦' → Set M₁} {f₁ h : M₁ → M₂}
  {H : Finset Ea → Set M₂} {fbl fblBd : Section34SimplexIndex 𝒦 3 → Set M₂}

omit [FiniteDimensional ℝ Ea] in
theorem exists_positive_finite_section34Trace_model_circles
    (hcut : Section34CutFrame U 𝒦 𝒦' src srcBd)
    (hf₁ : IsPLHomeomorphInto 3 f₁ (section34CutNeighborhood src))
    (hinv : Section34FaceBallInvariants 𝒦 𝒦' h H (section34VertexBallImage src f₁)
      (section34SplitDiskImage srcBd f₁) fbl fblBd)
    (s : Section34SimplexIndex 𝒦 3) {P : Set E3} {u : E3 → M₂}
    (hP : IsCombinatorialSolidTorus P) (hu : IsPLHomeomorphInto 3 u P)
    (himage : u '' P = section34FaceTorus (section34VertexBallImage src f₁) s)
    (hfront : u '' frontier P =
      frontier (section34FaceTorus (section34VertexBallImage src f₁) s)) :
    ∃ (n : ℕ) (J : Fin n → Set E3), 0 < n ∧
      (∀ i, IsPLSphere 1 (J i)) ∧ (Pairwise fun i j => Disjoint (J i) (J j)) ∧
      frontier P ∩ u ⁻¹' fblBd s = ⋃ i, J i ∧
      (∀ i, IsPolyhedralSphere (n := 3) 1 (u '' J i)) ∧
      (Pairwise fun i j => Disjoint (u '' J i) (u '' J j)) ∧
      fblBd s ∩ frontier (⋃ w, section34VertexBallImage src f₁ w) = ⋃ i, u '' J i ∧
      fblBd s ∩ frontier
        (section34FaceTorus (section34VertexBallImage src f₁) s) = ⋃ i, u '' J i ∧
      CarriesFirstHomologyOnto (⋃ i, u '' J i)
        (section34FaceTorus (section34VertexBallImage src f₁) s) ∧
      ∃ i, IsPreconnected (frontier P \ J i) ∧ CarriesFirstHomologyOnto (u '' J i)
        (section34FaceTorus (section34VertexBallImage src f₁) s) := by
  classical
  let T := section34FaceTorus (section34VertexBallImage src f₁) s
  obtain ⟨ι, hι, J, hJ, hdis, hmodel, hactual, hactualdis, hN, hT⟩ :=
    exists_finite_section34Trace_model_circles hcut hf₁ hinv s hP hu himage hfront
  have htop : IsTopologicalSolidTorus T := by
    change IsTopologicalSolidTorus (section34FaceTorus (section34VertexBallImage src f₁) s)
    rw [← himage]
    exact hP.isTopologicalSolidTorus_image hu
  let eH := htop.integralSingularHomologyOneEquivInt
  let _ : Nontrivial (integralSingularHomology 1 T) :=
    ⟨⟨eH.symm 0, eH.symm 1, fun heq => zero_ne_one (eH.symm.injective heq)⟩⟩
  have hJΘ : ∀ i, J i ⊆ frontier P := fun i x hx =>
    (hmodel.symm.subset (mem_iUnion.mpr ⟨i, hx⟩)).1
  have hΘP := hP.isPolyhedron.isClosed.frontier_subset
  have hΘT : u '' frontier P ⊆ T := (image_mono hΘP).trans himage.subset
  obtain ⟨-, -, -, -, -, -, hcarry, -⟩ := id hinv
  have hcarryJ : CarriesFirstHomologyOnto (⋃ i, u '' J i) T := by
    have hc := hcarry s
    change CarriesFirstHomologyOnto (fblBd s ∩ frontier T) T at hc
    rwa [hT] at hc
  have hcarryImage : CarriesFirstHomologyOnto (u '' ⋃ i, J i) T := by
    rwa [image_iUnion]
  obtain ⟨k, hk, hkc⟩ := hP.isPLTorus_frontier.exists_surjective_circle_image
    hJ hJΘ hdis (hu.continuousOn.mono hΘP) (hu.injOn.mono hΘP) hΘT hcarryImage
  let _ := Fintype.ofFinite ι
  have : Nonempty ι := ⟨k⟩
  let e := Fintype.equivFin ι
  have hU : (⋃ i : Fin (Fintype.card ι), J (e.symm i)) = ⋃ i, J i :=
    e.symm.surjective.iUnion_comp J
  have hUI : (⋃ i : Fin (Fintype.card ι), u '' J (e.symm i)) = ⋃ i, u '' J i :=
    e.symm.surjective.iUnion_comp (fun i => u '' J i)
  refine ⟨Fintype.card ι, fun i => J (e.symm i), Fintype.card_pos,
    fun i => hJ _, fun i j hij => hdis (fun heq => hij (e.symm.injective heq)),
    hmodel.trans hU.symm, fun i => hactual _,
    fun i j hij => hactualdis (fun heq => hij (e.symm.injective heq)),
    hN.trans hUI.symm, hT.trans hUI.symm, ?_, e k, ?_, ?_⟩
  · rwa [hUI]
  · simpa only [e.symm_apply_apply] using hk
  · simpa only [e.symm_apply_apply] using hkc

theorem exists_positive_finite_section34Trace_circles
    {W : Set M₁} {η : M₁ → ℝ} {cr : Section34VertexIndex 𝒦 𝒦' → Finset Ea}
    (hcut : Section34CutFrame U 𝒦 𝒦' src srcBd)
    (hgraph : Section34GraphFrame U W h η H 𝒦 𝒦' src cr f₁)
    (hinv : Section34FaceBallInvariants 𝒦 𝒦' h H (section34VertexBallImage src f₁)
      (section34SplitDiskImage srcBd f₁) fbl fblBd) (s : Section34SimplexIndex 𝒦 3) :
    ∃ (r : ℕ) (J : Fin r → Set M₂), 0 < r ∧
      (∀ i, IsPolyhedralSphere (n := 3) 1 (J i)) ∧
      (Pairwise fun i j => Disjoint (J i) (J j)) ∧
      fblBd s ∩ frontier (⋃ w, section34VertexBallImage src f₁ w) = ⋃ i, J i ∧
      fblBd s ∩ frontier
        (section34FaceTorus (section34VertexBallImage src f₁) s) = ⋃ i, J i := by
  obtain ⟨P, u, hP, hu, hUP, hfront⟩ :=
    exists_section34FaceTorus_intrinsic_model hcut hgraph s
  obtain ⟨r, J, hr, -, -, -, hJ, hdis, hN, hT, -⟩ :=
    exists_positive_finite_section34Trace_model_circles hcut hgraph.2.2.1 hinv
      s hP hu hUP hfront
  exact ⟨r, fun i => u '' J i, hr, hJ, hdis, hN, hT⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34IntrinsicTraceCarrying.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34IntrinsicTraceNonseparating.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea] [FiniteDimensional ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [ChartedSpace E3 M₁]
  [MetricSpace M₂] [ChartedSpace E3 M₂]
  {U W : Set M₁} {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {src srcBd : Section34CutLabelOf 𝒦 𝒦' → Set M₁} {f₁ h : M₁ → M₂}
  {η : M₁ → ℝ} {H : Finset Ea → Set M₂} {cr : Section34VertexIndex 𝒦 𝒦' → Finset Ea}
  {fbl fblBd : Section34SimplexIndex 𝒦 3 → Set M₂}

theorem exists_section34BigonSlide_of_separating_model_trace
    (hcut : Section34CutFrame U 𝒦 𝒦' src srcBd)
    (hgraph : Section34GraphFrame U W h η H 𝒦 𝒦' src cr f₁)
    (hinv : Section34FaceBallInvariants 𝒦 𝒦' h H (section34VertexBallImage src f₁)
      (section34SplitDiskImage srcBd f₁) fbl fblBd)
    (hnc : ∀ t, ¬ Section34Compression 𝒦 𝒦' (section34VertexBallImage srcBd f₁)
      (section34SplitDiskImage src f₁) fbl fblBd t)
    (s : Section34SimplexIndex 𝒦 3) {P J : Set E3} {u : E3 → M₂}
    (hP : IsCombinatorialSolidTorus P) (hu : IsPLHomeomorphInto 3 u P)
    (hUP : u '' P = section34FaceTorus (section34VertexBallImage src f₁) s)
    (hfront : u '' frontier P =
      frontier (section34FaceTorus (section34VertexBallImage src f₁) s))
    (hJ : IsPLSphere 1 J) (hJfr : J ⊆ frontier P) (hJF : J ⊆ u ⁻¹' fblBd s)
    (hsep : ¬ IsPreconnected (frontier P \ J)) :
    ∃ t : Section34SimplexIndex 𝒦 3,
      Section34BigonSlide 𝒦 𝒦' (section34VertexBallImage src f₁)
        (section34VertexBallImage srcBd f₁) (section34SplitDiskImage src f₁)
        (section34SplitDiskImage srcBd f₁) fblBd t := by
  have hf₁ := hgraph.2.2.1
  have hJP : J ⊆ P := hJfr.trans hP.isPolyhedron.isClosed.frontier_subset
  have hactual : u '' J ⊆ fblBd s ∩ frontier (⋃ v, section34VertexBallImage src f₁ v) := by
    rintro _ ⟨x, hx, rfl⟩
    apply (section34Trace_eq_inter_frontier_faceTorus hcut hf₁ hinv s).symm.subset
    exact ⟨hJF hx, hfront.subset ⟨x, hJfr hx, rfl⟩⟩
  obtain ⟨Δ, q, hq, hΔP, hJq⟩ :=
    hP.isPLTorus_frontier.exists_isPLHomeomorphOn_disk_of_not_isPreconnected_sdiff hJ hJfr hsep
  rcases exists_section34_vertex_circle_or_return_arc_of_model_disk hcut hgraph hinv
      s hP hu hUP hfront hJ hJF hq hJq.symm hΔP with hvertex | hreturn
  · obtain ⟨w, -, hJV⟩ := hvertex
    have hJactual : IsPolyhedralSphere (n := 3) 1 (u '' J) :=
      hJ.isPolyhedralSphere_image_of_maximalAtlas_cover hu hJP (by
        intro y hy
        obtain ⟨c, hc, hyc, -⟩ := hinv.2.2.2.2.1 s y (hactual hy)
        exact ⟨c, hc, hyc⟩)
    exact (hinv.not_circle_subset_vertexBall_of_no_compression hcut hgraph hnc
      s w hJactual hactual hJV).elim
  · obtain ⟨w, e, B, β, hws, hβ, hBJ, hBS, hends, hmeet⟩ := hreturn
    have hVP : section34VertexBallImage src f₁ w ⊆ u '' P := by
      rw [hUP]
      exact fun x hx => mem_section34FaceTorus_iff.mpr ⟨w, hws, hx⟩
    exact exists_section34BigonSlide_of_returning_model_trace_arc hcut hgraph hinv hnc
      s w e hu hVP hβ (hBJ.trans hJP) (hBJ.trans hJF) hBS
      (fun x hx => (hactual ⟨x, hBJ hx, rfl⟩).2) hends hmeet

theorem Section34FaceBallInvariants.model_trace_circle_nonseparating_of_no_operation
    (hinv : Section34FaceBallInvariants 𝒦 𝒦' h H (section34VertexBallImage src f₁)
      (section34SplitDiskImage srcBd f₁) fbl fblBd)
    (hcut : Section34CutFrame U 𝒦 𝒦' src srcBd)
    (hgraph : Section34GraphFrame U W h η H 𝒦 𝒦' src cr f₁)
    (hnc : ∀ t, ¬ Section34Compression 𝒦 𝒦' (section34VertexBallImage srcBd f₁)
      (section34SplitDiskImage src f₁) fbl fblBd t)
    (hnb : ∀ t, ¬ Section34BigonSlide 𝒦 𝒦' (section34VertexBallImage src f₁)
      (section34VertexBallImage srcBd f₁) (section34SplitDiskImage src f₁)
      (section34SplitDiskImage srcBd f₁) fblBd t)
    (s : Section34SimplexIndex 𝒦 3) {P J : Set E3} {u : E3 → M₂}
    (hP : IsCombinatorialSolidTorus P) (hu : IsPLHomeomorphInto 3 u P)
    (hUP : u '' P = section34FaceTorus (section34VertexBallImage src f₁) s)
    (hfront : u '' frontier P =
      frontier (section34FaceTorus (section34VertexBallImage src f₁) s))
    (hJ : IsPLSphere 1 J) (hJfr : J ⊆ frontier P) (hJF : J ⊆ u ⁻¹' fblBd s) :
    IsPreconnected (frontier P \ J) := by
  by_contra hsep
  obtain ⟨t, ht⟩ := exists_section34BigonSlide_of_separating_model_trace hcut hgraph hinv
    hnc s hP hu hUP hfront hJ hJfr hJF hsep
  exact hnb t ht

theorem Section34FaceBallInvariants.model_trace_circle_carriesFirstHomologyOnto_of_no_operation
    (hinv : Section34FaceBallInvariants 𝒦 𝒦' h H (section34VertexBallImage src f₁)
      (section34SplitDiskImage srcBd f₁) fbl fblBd)
    (hcut : Section34CutFrame U 𝒦 𝒦' src srcBd)
    (hgraph : Section34GraphFrame U W h η H 𝒦 𝒦' src cr f₁)
    (hnc : ∀ t, ¬ Section34Compression 𝒦 𝒦' (section34VertexBallImage srcBd f₁)
      (section34SplitDiskImage src f₁) fbl fblBd t)
    (hnb : ∀ t, ¬ Section34BigonSlide 𝒦 𝒦' (section34VertexBallImage src f₁)
      (section34VertexBallImage srcBd f₁) (section34SplitDiskImage src f₁)
      (section34SplitDiskImage srcBd f₁) fblBd t)
    (s : Section34SimplexIndex 𝒦 3) {P J : Set E3} {u : E3 → M₂}
    (hP : IsCombinatorialSolidTorus P) (hu : IsPLHomeomorphInto 3 u P)
    (hUP : u '' P = section34FaceTorus (section34VertexBallImage src f₁) s)
    (hfront : u '' frontier P =
      frontier (section34FaceTorus (section34VertexBallImage src f₁) s))
    (hJ : IsPLSphere 1 J) (hJfr : J ⊆ frontier P) (hJF : J ⊆ u ⁻¹' fblBd s) :
    CarriesFirstHomologyOnto (u '' J)
      (section34FaceTorus (section34VertexBallImage src f₁) s) := by
  have hnonsep := hinv.model_trace_circle_nonseparating_of_no_operation hcut hgraph
    hnc hnb s hP hu hUP hfront hJ hJfr hJF
  obtain ⟨n, F, -, hF, hdis, hmodel, -, -, -, -, -, k, hknonsep, hkcarry⟩ :=
    exists_positive_finite_section34Trace_model_circles hcut hgraph.2.2.1 hinv
      s hP hu hUP hfront
  have hJU : J ⊆ ⋃ i, F i := fun x hx => hmodel.subset ⟨hJfr hx, hJF hx⟩
  have hpair : (range F).PairwiseDisjoint id := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
    exact hdis (fun hij => hne (congrArg F hij))
  have hmem : J ∈ range F :=
    (setOf_isPLSphere_one_subset_sUnion_eq (finite_range F)
      (by rintro _ ⟨i, rfl⟩; exact hF i) hpair).subset
        ⟨hJ, by simpa only [sUnion_range] using hJU⟩
  obtain ⟨i, rfl⟩ := hmem
  by_cases hik : i = k
  · simpa only [hik] using hkcarry
  have hFfr : ∀ j, F j ⊆ frontier P := fun j x hx =>
    (hmodel.symm.subset (mem_iUnion.mpr ⟨j, hx⟩)).1
  have hfrP : frontier P ⊆ P := hP.isPolyhedron.isClosed.frontier_subset
  exact hP.isPLTorus_frontier.carriesFirstHomologyOnto_image_of_disjoint
    (hF k) (hFfr k) (hF i) (hFfr i) (hdis hik) hknonsep hnonsep
    (hu.continuousOn.mono hfrP) (hu.injOn.mono hfrP)
    ((image_mono hfrP).trans hUP.subset) hkcarry

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34IntrinsicTraceNonseparating.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34IntrinsicTraceMeetsMeridians.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea] [FiniteDimensional ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [ChartedSpace E3 M₁]
  [MetricSpace M₂] [ChartedSpace E3 M₂]
  {U : Set M₁} {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {src srcBd : Section34CutLabelOf 𝒦 𝒦' → Set M₁} {f₁ : M₁ → M₂}

theorem intrinsic_trace_circle_inter_splitDiskBoundary_nonempty
    (hcut : Section34CutFrame U 𝒦 𝒦' src srcBd)
    (hf₁ : IsPLHomeomorphInto 3 f₁ (section34CutNeighborhood src))
    (s : Section34SimplexIndex 𝒦 3) {P J : Set E3} {u : E3 → M₂}
    (hP : IsCombinatorialSolidTorus P) (hu : IsPLHomeomorphInto 3 u P)
    (hUP : u '' P = section34FaceTorus (section34VertexBallImage src f₁) s)
    (hJ : IsPLSphere 1 J) (hJΘ : J ⊆ frontier P)
    (hcarry : CarriesFirstHomologyOnto (u '' J)
      (section34FaceTorus (section34VertexBallImage src f₁) s))
    (e : Section34EdgeIndex 𝒦 𝒦') (he : Section34Incident e.1 s.1) :
    ((u '' J) ∩ section34SplitDiskImage srcBd f₁ e).Nonempty := by
  obtain ⟨M, Q, f, hf, p, eJ, eQ, -, hQ, -, hmarked, honto, -⟩ :=
    exists_primitive_intrinsic_marked_meridian_coordinates hcut hf₁ s hP hu hUP hJ hJΘ hcarry
  let φ := (Homeomorph.Set.prod M Q).symm.trans hf.homeomorph
  let ρ := ContinuousMap.snd.comp ((φ.symm : C(_, M × Q)).comp
    (⟨inclusion hJΘ, continuous_inclusion hJΘ⟩ : C(J, _)))
  obtain ⟨a, ha⟩ := hJ.nonempty
  have hρ : Function.Surjective ρ :=
    hQ.surjective_of_fundamentalGroup_map_surjective ρ ⟨a, ha⟩ (honto ⟨a, ha⟩)
  obtain ⟨x, hx⟩ := hρ (p ⟨e, he⟩)
  have hxg : (x : E3) ∈ Function.invFunOn u P '' section34SplitDiskImage srcBd f₁ e := by
    rw [hmarked ⟨e, he⟩]
    let z := (⟨(x : E3), hJΘ x.property⟩ : frontier P)
    have hx' : (φ.symm z).2 = p ⟨e, he⟩ := hx
    refine ⟨((φ.symm z).1, p ⟨e, he⟩), ⟨(φ.symm z).1.property, rfl⟩, ?_⟩
    change (φ ((φ.symm z).1, p ⟨e, he⟩) : E3) = (x : E3)
    rw [← hx', Prod.mk.eta, φ.apply_symm_apply]
  obtain ⟨y, hy, hyx⟩ := hxg
  have hyP : y ∈ u '' P := by
    rw [hUP]
    exact hcut.splitDiskImage_subset_faceTorus hf₁ s e he
      ((hcut.isPLCellOn_splitDiskImage hf₁ e).boundary_subset hy)
  refine ⟨u x, mem_image_of_mem u x.property, ?_⟩
  rw [← hyx, hu.injOn.bijOn_image.invOn_invFunOn.2 hyP]
  exact hy

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34IntrinsicTraceMeetsMeridians.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34IntrinsicTraceCircleModel.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea] [FiniteDimensional ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [ChartedSpace E3 M₁]
  [MetricSpace M₂] [ChartedSpace E3 M₂]
  {U W : Set M₁} {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {src srcBd : Section34CutLabelOf 𝒦 𝒦' → Set M₁} {f₁ h : M₁ → M₂}
  {η : M₁ → ℝ} {H : Finset Ea → Set M₂} {cr : Section34VertexIndex 𝒦 𝒦' → Finset Ea}
  {fbl fblBd : Section34SimplexIndex 𝒦 3 → Set M₂}

theorem exists_section34Trace_circle_intrinsic_model
    (hcut : Section34CutFrame U 𝒦 𝒦' src srcBd)
    (hgraph : Section34GraphFrame U W h η H 𝒦 𝒦' src cr f₁)
    (hinv : Section34FaceBallInvariants 𝒦 𝒦' h H (section34VertexBallImage src f₁)
      (section34SplitDiskImage srcBd f₁) fbl fblBd)
    (s : Section34SimplexIndex 𝒦 3) {J : Set M₂}
    (hJ : IsPolyhedralSphere (n := 3) 1 J)
    (hJT : J ⊆ fblBd s ∩ frontier (⋃ v, section34VertexBallImage src f₁ v)) :
    ∃ (P C : Set E3) (u : E3 → M₂), IsCombinatorialSolidTorus P ∧
      IsPLHomeomorphInto 3 u P ∧
      u '' P = section34FaceTorus (section34VertexBallImage src f₁) s ∧
      u '' frontier P = frontier (section34FaceTorus (section34VertexBallImage src f₁) s) ∧
      IsPLSphere 1 C ∧ C ⊆ frontier P ∧ u '' C = J := by
  obtain ⟨P, u, hP, hu, hUP, hfront⟩ :=
    exists_section34FaceTorus_intrinsic_model hcut hgraph s
  have hJT' : J ⊆ u '' P := by
    rw [hUP]
    exact hJT.trans (section34Trace_subset_faceTorus hcut hgraph.2.2.1 hinv s)
  have hJΘ : J ⊆ frontier (section34FaceTorus (section34VertexBallImage src f₁) s) :=
    fun x hx => ((section34Trace_eq_inter_frontier_faceTorus hcut hgraph.2.2.1 hinv s).subset
      (hJT hx)).2
  let g := Function.invFunOn u P
  let C := g '' J
  have hC : IsPLSphere 1 C := hu.isPLSphere_invFunOn_image hJ hJT'
  have hleft : LeftInvOn g u P := hu.injOn.leftInvOn_invFunOn
  have hCΘ : C ⊆ frontier P := by
    rintro x ⟨y, hy, rfl⟩
    obtain ⟨z, hz, hzy⟩ := hfront.symm.subset (hJΘ hy)
    rw [← hzy, hleft (hP.isPolyhedron.isClosed.frontier_subset hz)]
    exact hz
  have hUC : u '' C = J := by
    rw [image_image]
    exact (image_congr fun y hy => hu.injOn.bijOn_image.invOn_invFunOn.2 (hJT' hy)).trans
      (image_id J)
  exact ⟨P, C, u, hP, hu, hUP, hfront, hC, hCΘ, hUC⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34IntrinsicTraceCircleModel.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34TraceNormalization.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

section Leaves

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea] [FiniteDimensional ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
  [MetricSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂]
  {U : Set M₁} {h : M₁ → M₂} {η : M₁ → ℝ} {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {src srcBd : Section34CutLabelOf 𝒦 𝒦' → Set M₁} {H : Finset Ea → Set M₂}
  {cr : Section34VertexIndex 𝒦 𝒦' → Finset Ea} {f₁ : M₁ → M₂}

theorem section34Trace_of_noOperation (hU : IsOpen U)
    (hh : Topology.IsEmbedding (U.domRestrict h))
    (hcut : Section34CutFrame U 𝒦 𝒦' src srcBd)
    (hgraph : Section34GraphFrame U U h η H 𝒦 𝒦' src cr f₁)
    {fbl fblBd : Section34SimplexIndex 𝒦 3 → Set M₂}
    (hinv : Section34FaceBallInvariants 𝒦 𝒦' h H (section34VertexBallImage src f₁)
      (section34SplitDiskImage srcBd f₁) fbl fblBd)
    (hnc : ∀ s, ¬ Section34Compression 𝒦 𝒦' (section34VertexBallImage srcBd f₁)
      (section34SplitDiskImage src f₁) fbl fblBd s)
    (hnb : ∀ s, ¬ Section34BigonSlide 𝒦 𝒦' (section34VertexBallImage src f₁)
      (section34VertexBallImage srcBd f₁) (section34SplitDiskImage src f₁)
      (section34SplitDiskImage srcBd f₁) fblBd s) :
    Section34Trace 𝒦 𝒦' (section34VertexBallImage src f₁)
      (section34SplitDiskImage srcBd f₁) fblBd := by
  let _ := hU
  let _ := hh
  apply section34_trace_of_intrinsic_operation_dichotomies
    (fun s => exists_positive_finite_section34Trace_circles hcut hgraph hinv s) ?_ ?_ hnc hnb
  · intro s J hJ hJT e he
    obtain ⟨P, C, u, hP, hu, hUP, hfront, hC, hCfr, hUC⟩ :=
      exists_section34Trace_circle_intrinsic_model hcut hgraph hinv s hJ hJT
    have hCF : C ⊆ u ⁻¹' fblBd s :=
      fun x hx => (hJT (hUC.subset ⟨x, hx, rfl⟩)).1
    have hcarry := hinv.model_trace_circle_carriesFirstHomologyOnto_of_no_operation
      hcut hgraph hnc hnb s hP hu hUP hfront hC hCfr hCF
    apply Or.inl
    rw [← hUC]
    exact intrinsic_trace_circle_inter_splitDiskBoundary_nonempty hcut hgraph.2.2.1
      s hP hu hUP hC hCfr hcarry e he
  · intro s J hJ hJT e he hmore
    obtain ⟨P, C, u, hP, hu, hUP, hfront, hC, hCfr, hUC⟩ :=
      exists_section34Trace_circle_intrinsic_model hcut hgraph hinv s hJ hJT
    have hCF : C ⊆ u ⁻¹' fblBd s :=
      fun x hx => (hJT (hUC.subset ⟨x, hx, rfl⟩)).1
    have hcarry := hinv.model_trace_circle_carriesFirstHomologyOnto_of_no_operation
      hcut hgraph hnc hnb s hP hu hUP hfront hC hCfr hCF
    obtain ⟨t, ht⟩ := exists_section34BigonSlide_of_excess_meridian_crossings hinv hcut hgraph
      hnc s hP hu hUP hC hCfr (by rwa [hUC]) (by rwa [hUC]) hcarry
        ⟨e, he, by rwa [hUC]⟩
    exact ⟨t, Or.inr ht⟩

end Leaves

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34TraceNormalization.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CompressionLeaf.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

section Disjoint

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea] [FiniteDimensional ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
  [MetricSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂]
  {U W : Set M₁} {h : M₁ → M₂} {η ψ : M₁ → ℝ} {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {src srcBd : Section34CutLabelOf 𝒦 𝒦' → Set M₁} {H : Finset Ea → Set M₂}
  {cr : Section34VertexIndex 𝒦 𝒦' → Finset Ea} {f₁ : M₁ → M₂}

theorem exists_section34Compression_of_disjoint
    (hh : Topology.IsEmbedding (U.domRestrict h))
    (hcut : Section34CutFrame U 𝒦 𝒦' src srcBd)
    (hctrl : Section34CarrierControl U 𝒦 h η H)
    (hgraph : Section34GraphFrame U W h ψ H 𝒦 𝒦' src cr f₁)
    {fbl fblBd : Section34SimplexIndex 𝒦 3 → Set M₂}
    (hinv : Section34FaceBallInvariants 𝒦 𝒦' h H (section34VertexBallImage src f₁)
      (section34SplitDiskImage srcBd f₁) fbl fblBd)
    (s : Section34SimplexIndex 𝒦 3) {w : Section34VertexIndex 𝒦 𝒦'} {Dj Jd : Set M₂}
    (hDcell : IsPLCellOn 2 Dj Jd) (hDw : Dj ⊆ section34VertexBallImage srcBd f₁ w)
    (hDJ : Dj ∩ fblBd s = Jd)
    (hDE : ∀ e : Section34EdgeIndex 𝒦 𝒦', Disjoint Dj (section34SplitDiskImage src f₁ e))
    (hDo : ∀ s' : Section34SimplexIndex 𝒦 3, s' ≠ s → Disjoint (Dj \ Jd) (fbl s'))
    (hout : Disjoint (Dj \ Jd) (fbl s)) :
    ∃ fbl' fblBd' : Section34SimplexIndex 𝒦 3 → Set M₂,
      Section34FaceBallInvariants 𝒦 𝒦' h H (section34VertexBallImage src f₁)
        (section34SplitDiskImage srcBd f₁) fbl' fblBd' ∧
      (∀ s', s' ≠ s → fbl' s' = fbl s' ∧ fblBd' s' = fblBd s') ∧
      section34TraceCount (section34VertexBallImage src f₁) fblBd' s + 1 ≤
        section34TraceCount (section34VertexBallImage src f₁) fblBd s ∧
      section34CrossingCount (section34SplitDiskImage srcBd f₁) fblBd' s ≤
        section34CrossingCount (section34SplitDiskImage srcBd f₁) fblBd s := by
  classical
  obtain ⟨-, -, hfV, -, -, -, -, -, -, hext⟩ := id hinv
  obtain ⟨t₀, hst₀, c, hc, hHc, hfsc, hTc, hTcomp, O₀, hO₀def, hO₀, hfO₀, hSgO₀⟩ :=
    exists_chart_section34FaceBall_tetra hh hcut hctrl hgraph hext s (hfV s)
  by_cases hclean : ∀ Y : Set M₂, IsPLCellOn 3 Y (frontier Y) → frontier Y ⊆ Dj ∪ fblBd s →
      Disjoint (interior (fbl s)) Y → Y ⊆ interior (H t₀.1) →
      Disjoint (interior Y) (frontier (section34FaceTorus (section34VertexBallImage src f₁) s)) ∧
      ∀ u : Section34VertexIndex 𝒦 𝒦', ¬ Section34Incident u.1 s.1 →
        Disjoint Y (section34VertexBallImage src f₁ u)
  · exact exists_section34Compression_of_disjoint_of_cleanPocket hh hcut hctrl hgraph hinv s
      hDcell hDw hDJ hDE hDo hout t₀ hst₀ hc hHc hfsc hTc hTcomp hO₀def hO₀ hfO₀ hSgO₀ hclean
  · obtain ⟨Y, hY⟩ := not_forall.mp hclean
    obtain ⟨hYcell, hY⟩ := Classical.not_imp.mp hY
    obtain ⟨hYfr, hY⟩ := Classical.not_imp.mp hY
    obtain ⟨hYP, hY⟩ := Classical.not_imp.mp hY
    obtain ⟨hYH, hY⟩ := Classical.not_imp.mp hY
    exact exists_section34Compression_of_disjoint_of_uncleanPocket hh hcut hctrl hgraph hinv s
      hDcell hDw hDJ hDE hDo hout t₀ hst₀ hc hHc hfsc hTc hTcomp hO₀def hO₀ hfO₀ hSgO₀ hYcell
      hYfr hYP hYH hY

end Disjoint

section Leaf

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea] [FiniteDimensional ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
  [MetricSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂]
  {U : Set M₁} {h : M₁ → M₂} {η : M₁ → ℝ} {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {src srcBd : Section34CutLabelOf 𝒦 𝒦' → Set M₁} {H : Finset Ea → Set M₂}
  {cr : Section34VertexIndex 𝒦 𝒦' → Finset Ea} {f₁ : M₁ → M₂}

theorem exists_section34Compression (hU : IsOpen U)
    (hh : Topology.IsEmbedding (U.domRestrict h))
    (hcut : Section34CutFrame U 𝒦 𝒦' src srcBd)
    (hctrl : Section34CarrierControl U 𝒦 h η H)
    (hgraph : Section34GraphFrame U U h η H 𝒦 𝒦' src cr f₁)
    {fbl fblBd : Section34SimplexIndex 𝒦 3 → Set M₂}
    (hinv : Section34FaceBallInvariants 𝒦 𝒦' h H (section34VertexBallImage src f₁)
      (section34SplitDiskImage srcBd f₁) fbl fblBd)
    (s : Section34SimplexIndex 𝒦 3)
    (hop : Section34Compression 𝒦 𝒦' (section34VertexBallImage srcBd f₁)
      (section34SplitDiskImage src f₁) fbl fblBd s) :
    ∃ fbl' fblBd' : Section34SimplexIndex 𝒦 3 → Set M₂,
      Section34FaceBallInvariants 𝒦 𝒦' h H (section34VertexBallImage src f₁)
        (section34SplitDiskImage srcBd f₁) fbl' fblBd' ∧
      (∀ s', s' ≠ s → fbl' s' = fbl s' ∧ fblBd' s' = fblBd s') ∧
      section34TraceCount (section34VertexBallImage src f₁) fblBd' s + 1 ≤
        section34TraceCount (section34VertexBallImage src f₁) fblBd s ∧
      section34CrossingCount (section34SplitDiskImage srcBd f₁) fblBd' s ≤
        section34CrossingCount (section34SplitDiskImage srcBd f₁) fblBd s := by
  let _ := hU
  classical
  obtain ⟨w, Dj, Jd, hDcell, hDw, hJdb, hDJ, hDE, hDo⟩ := hop
  obtain ⟨hfcell, -, hfV, -, -, -, -, -, -, hext⟩ := id hinv
  obtain ⟨-, -, -, hcell, -⟩ := id hcut
  obtain ⟨t₀, -, c, hc, -, hfsc, hTc, -⟩ :=
    exists_chart_section34FaceBall_tetra hh hcut hctrl hgraph hext s (hfV s)
  have hfbs : fblBd s ⊆ fbl s := (hfcell s).boundary_subset
  have hJdD : Jd ⊆ Dj := hDcell.boundary_subset
  obtain ⟨yJ, hyJ⟩ : Jd.Nonempty := by
    obtain ⟨P0, r0, u0, -, -, -, hB⟩ := id hDcell
    rw [hB]
    exact ⟨u0 (r0 (Pi.single 0 1)), r0 (Pi.single 0 1),
      ⟨Pi.single 0 1, ⟨Convexity.StdSimplex.single_mem_coordinateSet ℝ 0, 1,
        Pi.single_eq_of_ne (show (1 : Fin 3) ≠ 0 by decide) (1 : ℝ)⟩, rfl⟩, rfl⟩
  have hDwV : Dj ⊆ section34VertexBallImage src f₁ w := fun z hz =>
    image_mono (hcell (.vertexBall w)).boundary_subset (hDw hz)
  have hwinc : Section34Incident w.1 s.1 := by
    by_contra hn
    have hmem : yJ ∈ fbl s ∩ section34VertexBallImage src f₁ w :=
      ⟨hfbs (hJdb hyJ), hDwV (hJdD hyJ)⟩
    rw [hfV s w hn] at hmem
    exact hmem
  have hDjc : Dj ⊆ c.source := fun z hz =>
    hTc (mem_iUnion₂.mpr ⟨⟨(s, w), hwinc⟩, rfl, hDwV hz⟩)
  have hDF : Dj ∩ fblBd s ⊆ Jd := hDJ.subset
  rcases subset_interior_or_disjoint_sdiff_of_isPLCellOn hc (hfcell s) hDcell hfsc hDjc hDF with
    hin | hout
  · refine exists_section34Compression_of_subset hh hcut hctrl hgraph hinv s hDcell hDw hDJ hDE
      fun z hz => ?_
    by_cases hzJ : z ∈ Jd
    · exact hfbs (hJdb hzJ)
    · exact interior_subset (hin ⟨hz, hzJ⟩)
  · exact exists_section34Compression_of_disjoint hh hcut hctrl hgraph hinv s hDcell hDw hDJ hDE
      hDo hout

end Leaf

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CompressionLeaf.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/SupportedCurveCrossings.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

theorem exists_chart_hasPLCurveCrossingOnAt_supported_image
    (Ψ : M ≃ₜ M) {K B Sf C : Set M} (hK : IsClosed K) (hfix : EqOn Ψ id Kᶜ)
    (hnew : Disjoint ((Ψ '' B) ∩ C) K)
    (hcross : ∀ y ∈ B ∩ C,
      ∃ c ∈ (plGroupoid 3).maximalAtlas M, y ∈ c.source ∧
        HasPLCurveCrossingOnAt (c '' (Sf ∩ c.source))
          (c '' (B ∩ Sf ∩ c.source)) (c '' (C ∩ c.source)) (c y)) :
    ∀ y ∈ (Ψ '' B) ∩ C,
      ∃ c ∈ (plGroupoid 3).maximalAtlas M, y ∈ c.source ∧
        HasPLCurveCrossingOnAt (c '' (Sf ∩ c.source))
          (c '' ((Ψ '' B) ∩ Sf ∩ c.source)) (c '' (C ∩ c.source)) (c y) := by
  have hmem : ∀ x ∈ Kᶜ, x ∈ Ψ '' B ↔ x ∈ B := by
    intro x hx
    constructor
    · rintro ⟨z, hz, hzx⟩
      exact Ψ.injective (hzx.trans (hfix hx).symm) ▸ hz
    · intro hxB
      exact ⟨x, hxB, hfix hx⟩
  have htrace : (B ∩ Sf) ∩ Kᶜ = ((Ψ '' B) ∩ Sf) ∩ Kᶜ := by
    ext x
    constructor
    · rintro ⟨⟨hxB, hxS⟩, hxK⟩
      exact ⟨⟨(hmem x hxK).mpr hxB, hxS⟩, hxK⟩
    · rintro ⟨⟨hxB, hxS⟩, hxK⟩
      exact ⟨⟨(hmem x hxK).mp hxB, hxS⟩, hxK⟩
  intro y hy
  have hyK : y ∈ Kᶜ := fun hyK => disjoint_left.mp hnew hy hyK
  obtain ⟨c, hc, hyc, hcy⟩ := hcross y ⟨(hmem y hyK).mp hy.1, hy.2⟩
  refine ⟨c, hc, hyc, hcy.congr (Filter.Eventually.of_forall (fun _ => Iff.rfl)) ?_
    (Filter.Eventually.of_forall (fun _ => Iff.rfl))⟩
  exact eventually_mem_image_inter_source_iff hK.isOpen_compl htrace hyK hyc

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/SupportedCurveCrossings.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34BigonModelUpdate.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
  [MetricSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂]
  {U : Set M₁} {h : M₁ → M₂} {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {H : Finset Ea → Set M₂}

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem exists_section34BigonSlide_of_model_move
    {tgtV : Section34VertexIndex 𝒦 𝒦' → Set M₂}
    {tgtEBd : Section34EdgeIndex 𝒦 𝒦' → Set M₂}
    {fbl fblBd : Section34SimplexIndex 𝒦 3 → Set M₂}
    (hinv : Section34FaceBallInvariants 𝒦 𝒦' h H tgtV tgtEBd fbl fblBd)
    (s : Section34SimplexIndex 𝒦 3) {w v : Section34VertexIndex 𝒦 𝒦'}
    (hwi : Section34Incident w.1 s.1) (hvi : Section34Incident v.1 s.1)
    {c : OpenPartialHomeomorph M₂ E3} (hc : c ∈ (plGroupoid 3).maximalAtlas M₂)
    (hfc : fbl s ⊆ c.source) (hTc : section34FaceTorus tgtV s ⊆ c.source)
    {O : Set M₂} (hOc : O ⊆ c.source)
    (hOV : O ∩ (⋃ z, tgtV z) = O ∩ (tgtV w ∪ tgtV v))
    (hOT : O ∩ section34FaceTorus tgtV s = O ∩ (tgtV w ∪ tgtV v))
    (hOH : ∀ t : Section34SimplexIndex 𝒦 4, Section34Incident s.1 t.1 →
      O ⊆ interior (H t.1))
    (hOf : Disjoint O (⋃ s' ≠ s, fbl s'))
    (hOrim : Disjoint O (h '' simplexRim 𝒦 s.1))
    (hforeign : ∀ z : Section34VertexIndex 𝒦 𝒦', ¬ Section34Incident z.1 s.1 →
      Disjoint O (tgtV z))
    (Φ : E3 ≃ₜ E3) (hΦ : IsPLHomeomorphOn Φ univ univ)
    {K : Set E3} (hK : IsCompact K) (hKO : K ⊆ c '' O) (hfix : EqOn Φ id Kᶜ)
    (hΦT : ∀ z, Φ z ∈ c '' section34FaceTorus tgtV s ↔
      z ∈ c '' section34FaceTorus tgtV s)
    (G : E3 × unitInterval → E3) (hG : Continuous G)
    (hG0 : ∀ z, G (z, 0) = z) (hG1 : ∀ z, G (z, 1) = Φ z)
    (hGfix : ∀ t, EqOn (fun z => G (z, t)) id Kᶜ)
    (hGK : ∀ t, MapsTo (fun z => G (z, t)) K K)
    (hGT : ∀ z t, z ∈ c '' section34FaceTorus tgtV s →
      G (z, t) ∈ c '' section34FaceTorus tgtV s)
    (hdelete : (Φ '' (c '' fblBd s)) ∩ (c '' ((⋃ e, tgtEBd e) ∩ c.source)) =
      ((c '' fblBd s) ∩ (c '' ((⋃ e, tgtEBd e) ∩ c.source))) \ K)
    (hdrop : ((Φ '' (c '' fblBd s)) ∩ (c '' ((⋃ e, tgtEBd e) ∩ c.source))).ncard + 2 =
      ((c '' fblBd s) ∩ (c '' ((⋃ e, tgtEBd e) ∩ c.source))).ncard) :
    ∃ fbl' fblBd' : Section34SimplexIndex 𝒦 3 → Set M₂,
      Section34FaceBallInvariants 𝒦 𝒦' h H tgtV tgtEBd fbl' fblBd' ∧
      (∀ s', s' ≠ s → fbl' s' = fbl s' ∧ fblBd' s' = fblBd s') ∧
      section34TraceCount tgtV fblBd' s = section34TraceCount tgtV fblBd s ∧
      section34CrossingCount tgtEBd fblBd' s + 2 =
        section34CrossingCount tgtEBd fblBd s := by
  classical
  obtain ⟨hf1, -, -, -, hf5, hf6, hf7, hf8, hf9, -⟩ := id hinv
  have hKc : K ⊆ c.target := hKO.trans (by
    rintro _ ⟨x, hx, rfl⟩
    exact c.map_source (hOc hx))
  let Ψ := c.conjugateHomeomorph Φ hK hKc hfix
  have hmap : MapsTo Φ c.target c.target := mapsTo_of_injective_eqOn_compl Φ.injective
    (hfix.mono (compl_subset_compl.mpr hKc))
  have hΨc : MapsTo Ψ c.source c.source := by
    intro x hx
    change c.conjugateMap Φ x ∈ c.source
    rw [c.conjugateMap_of_mem Φ hx]
    exact c.map_target (hmap (c.map_source hx))
  have hKO' : c.symm '' K ⊆ O := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨x, hx, rfl⟩ := hKO hz
    rwa [c.left_inv (hOc hx)]
  have hΨfix : EqOn Ψ id (c.symm '' K)ᶜ := c.conjugateMap_eqOn_compl hfix
  have hΨfixO : EqOn Ψ id Oᶜ := hΨfix.mono (compl_subset_compl.mpr hKO')
  have hTcoord : ∀ x ∈ c.source, x ∈ section34FaceTorus tgtV s ↔
      c x ∈ c '' section34FaceTorus tgtV s :=
    fun _ hx => (c.injOn.mem_image_iff hTc hx).symm
  have hΨT : ∀ x, Ψ x ∈ section34FaceTorus tgtV s ↔ x ∈ section34FaceTorus tgtV s :=
    c.conjugateMap_mem_iff hmap hTcoord (fun z _ => hΦT z)
  have hTimage : Ψ '' section34FaceTorus tgtV s = section34FaceTorus tgtV s := by
    ext x
    rw [Ψ.image_eq_preimage_symm]
    simpa only [mem_preimage, Ψ.apply_symm_apply] using (hΨT (Ψ.symm x)).symm
  have hOimage : Ψ '' O = O :=
    image_eq_of_homeomorph_eqOn_compl_of_subset Ψ hΨfixO Subset.rfl
  have hΨO : ∀ x, Ψ x ∈ O ↔ x ∈ O := by
    intro x
    conv_lhs => rw [← hOimage]
    exact Ψ.injective.mem_set_image
  have hlocal : ∀ x ∈ O, x ∈ (⋃ z, tgtV z) ↔ x ∈ section34FaceTorus tgtV s := by
    intro x hx
    have heq := Set.ext_iff.mp (hOV.trans hOT.symm) x
    exact ⟨fun hxV => (heq.mp ⟨hx, hxV⟩).2, fun hxT => (heq.mpr ⟨hx, hxT⟩).2⟩
  have hΨV : ∀ x, Ψ x ∈ (⋃ z, tgtV z) ↔ x ∈ (⋃ z, tgtV z) := by
    intro x
    by_cases hxO : x ∈ O
    · rw [hlocal _ ((hΨO x).mpr hxO), hlocal _ hxO, hΨT]
    · rw [hΨfixO hxO]
      rfl
  have hV : Ψ '' (⋃ z, tgtV z) = ⋃ z, tgtV z := by
    ext x
    rw [Ψ.image_eq_preimage_symm]
    simpa only [mem_preimage, Ψ.apply_symm_apply] using (hΨV (Ψ.symm x)).symm
  have hSf : Ψ '' frontier (⋃ z, tgtV z) = frontier (⋃ z, tgtV z) := by
    rw [Ψ.image_frontier, hV]
  have hBsrc : fblBd s ⊆ c.source := (hf1 s).boundary_subset.trans hfc
  have hnewsrc : Ψ '' fblBd s ⊆ c.source := by
    rintro _ ⟨x, hx, rfl⟩
    exact hΨc (hBsrc hx)
  have hBimage : c '' (Ψ '' fblBd s) = Φ '' (c '' fblBd s) := by
    have heq := c.image_conjugateMap_inter_source hmap (fblBd s)
    change c '' (Ψ '' fblBd s ∩ c.source) = Φ '' (c '' (fblBd s ∩ c.source)) at heq
    rwa [inter_eq_left.mpr hnewsrc, inter_eq_left.mpr hBsrc] at heq
  have hcrossimg : ∀ A ⊆ c.source,
      c '' (A ∩ ⋃ e, tgtEBd e) = (c '' A) ∩ (c '' ((⋃ e, tgtEBd e) ∩ c.source)) := by
    intro A hAc
    rw [← c.injOn.image_inter hAc inter_subset_right, ← inter_assoc,
      inter_eq_left.mpr (inter_subset_left.trans hAc)]
  have holdimg := hcrossimg (fblBd s) hBsrc
  have hnewimg := hcrossimg (Ψ '' fblBd s) hnewsrc
  rw [hBimage] at hnewimg
  have hnewdisj : Disjoint ((Ψ '' fblBd s) ∩ ⋃ e, tgtEBd e) (c.symm '' K) := by
    refine disjoint_left.mpr ?_
    intro x hx hxK
    have hcx := hnewimg ▸ mem_image_of_mem c hx
    rw [hdelete] at hcx
    apply hcx.2
    obtain ⟨z, hz, rfl⟩ := hxK
    rwa [c.right_inv (hKc hz)]
  have h8 : ((Ψ '' fblBd s) ∩ ⋃ e, tgtEBd e).Finite := by
    apply (finite_image_iff (c.injOn.mono (inter_subset_left.trans hnewsrc))).mp
    rw [hnewimg, hdelete, ← holdimg]
    exact ((hf8 s).image c).subset sdiff_subset
  have hcount : ((Ψ '' fblBd s) ∩ ⋃ e, tgtEBd e).ncard + 2 =
      (fblBd s ∩ ⋃ e, tgtEBd e).ncard := by
    have holdcard : (c '' (fblBd s ∩ ⋃ e, tgtEBd e)).ncard =
        (fblBd s ∩ ⋃ e, tgtEBd e).ncard :=
      (c.injOn.mono (inter_subset_left.trans hBsrc)).ncard_image
    have hnewcard : (c '' ((Ψ '' fblBd s) ∩ ⋃ e, tgtEBd e)).ncard =
        ((Ψ '' fblBd s) ∩ ⋃ e, tgtEBd e).ncard :=
      (c.injOn.mono (inter_subset_left.trans hnewsrc)).ncard_image
    rw [holdimg] at holdcard
    rw [hnewimg] at hnewcard
    rw [← hnewcard, ← holdcard]
    exact hdrop
  have h6 := fun e => exists_chart_hasPLCurveCrossingOnAt_supported_image Ψ
    (B := fblBd s) (Sf := frontier (⋃ z, tgtV z)) (C := tgtEBd e)
    (hK.image_of_continuousOn (c.continuousOn_symm.mono hKc)).isClosed hΨfix
    (Disjoint.mono_left (show (Ψ '' fblBd s) ∩ tgtEBd e ⊆
      (Ψ '' fblBd s) ∩ ⋃ e, tgtEBd e from
        fun _ hx => ⟨hx.1, mem_iUnion.mpr ⟨e, hx.2⟩⟩) hnewdisj) (hf6 s e)
  have h7 := (hf7 s).conjugate_image_of_supported_homotopy c Φ hK hKc hfix
    G hG hG0 hG1 hGfix hGK hTcoord hGT
  rw [image_inter Ψ.injective, Ψ.image_frontier, hTimage] at h7
  have h9 : (section34TraceComponents tgtV
      (Function.update fblBd s (Ψ '' fblBd s)) s).Finite := by
    rw [section34TraceComponents_update_image tgtV fblBd s Ψ hSf]
    exact (hf9 s).image _
  refine ⟨Function.update fbl s (Ψ '' fbl s), Function.update fblBd s (Ψ '' fblBd s),
    section34FaceBallInvariants_update_of_supported_image hinv hwi hvi Ψ hΨfixO hV hOV
      hOH hOf hOrim hforeign ((hf1 s).image_conjugateHomeomorph hc hfc Φ hΦ hK hKc hfix)
      (exists_chart_hasPLCrossingAt_conjugate_image hc hBsrc Φ hΦ hK hKc hfix hSf (hf5 s))
      h6 h7 h8 ?_, ?_, section34TraceCount_update_image tgtV fblBd s Ψ hSf, ?_⟩
  · simpa only [section34TraceComponents, Function.update_self] using h9
  · intro s' hs'
    simp only [Function.update_of_ne hs', and_self]
  · simpa only [section34CrossingCount, Function.update_self] using hcount

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34BigonModelUpdate.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34BigonTrace.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea] [FiniteDimensional ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
  [MetricSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂]
  {U : Set M₁} {h : M₁ → M₂} {η : M₁ → ℝ} {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {src srcBd : Section34CutLabelOf 𝒦 𝒦' → Set M₁} {H : Finset Ea → Set M₂}
  {cr : Section34VertexIndex 𝒦 𝒦' → Finset Ea} {f₁ : M₁ → M₂}

local notation "E3" => EuclideanSpace ℝ (Fin 3)

omit [FiniteDimensional ℝ Ea] in
theorem section34Bigon_inter_faceBall_boundary
    {fbl fblBd : Section34SimplexIndex 𝒦 3 → Set M₂}
    (hinv : Section34FaceBallInvariants 𝒦 𝒦' h H (section34VertexBallImage src f₁)
      (section34SplitDiskImage srcBd f₁) fbl fblBd)
    {s : Section34SimplexIndex 𝒦 3} {e : Section34EdgeIndex 𝒦 𝒦'}
    {B B' Bb Dj Jd : Set M₂} (hB : IsPLCellOn 1 B Bb) (hBf : B ⊆ fblBd s)
    (hB' : IsPLCellOn 1 B' Bb) (hB'e : B' ⊆ section34SplitDiskImage srcBd f₁ e)
    (hBB' : B ∩ B' = Bb) (hD : IsPLCellOn 2 Dj Jd)
    (hDS : Dj ⊆ frontier (⋃ w, section34VertexBallImage src f₁ w))
    (hJ : Jd = B ∪ B') (hclean : Disjoint (Dj \ Jd) (fblBd s))
    {c : OpenPartialHomeomorph M₂ E3} (hc : c ∈ (plGroupoid 3).maximalAtlas M₂)
    (hDc : Dj ⊆ c.source) : Dj ∩ fblBd s = B := by
  classical
  obtain ⟨-, -, -, -, -, hcross, -, -, -, -⟩ := id hinv
  have hBD : B ⊆ Dj := fun x hx => hD.boundary_subset (hJ.symm ▸ Or.inl hx)
  have hB'D : B' ⊆ Dj := fun x hx => hD.boundary_subset (hJ.symm ▸ Or.inr hx)
  have hBc := hBD.trans hDc
  have hB'c := hB'D.trans hDc
  have hBbc := hB'.boundary_subset.trans hB'c
  obtain ⟨q, hq, hqJ⟩ := hD.exists_isPLHomeomorphOn_image_chart hc hDc
  obtain ⟨r, hr, hrBb⟩ := hB'.exists_isPLHomeomorphOn_image_chart hc hB'c
  have hBbi : c '' Bb ⊆ c '' B' := image_mono hB'.boundary_subset
  have hrbd : r '' stdSimplexBoundary 1 = (c '' B') ∩ (c '' Bb) := by
    rw [inter_eq_right.mpr hBbi, hrBb]
  obtain ⟨γ, hγ, hends⟩ := exists_isPLHomeomorphOn_Icc_of_stdSimplex_one hr hrbd
  rw [inter_eq_right.mpr hBbi] at hends
  let S := frontier (⋃ w, section34VertexBallImage src f₁ w)
  let A := fblBd s ∩ S
  have hpair : (c '' (A ∩ c.source)) ∩ (c '' B') ⊆ c '' Bb := by
    rw [← hends]
    refine inter_subset_endpoints_of_disk_boundary_crossing hq
      (S := c '' (S ∩ c.source))
      (B := c '' (section34SplitDiskImage srcBd f₁ e ∩ c.source)) (F := c '' B)
      ?_ hγ ?_ ?_ ?_ ?_ ?_ ?_
    · exact image_mono fun x hx => ⟨hDS hx, hDc hx⟩
    · exact image_mono fun x hx => ⟨hB'e hx, hB'c hx⟩
    · exact (hB.isCompact.image_of_continuousOn (c.continuousOn.mono hBc)).isClosed
    · rw [← c.injOn.image_inter hBc hB'c, hBB', hends]
    · rw [← hqJ, hJ, image_union]
    · refine disjoint_left.mpr ?_
      rintro _ ⟨⟨x, hxD, rfl⟩, hxJ⟩ ⟨y, ⟨⟨hyBd, _⟩, hyc⟩, hyx⟩
      have hy : y = x := c.injOn hyc (hDc hxD) hyx
      subst y
      apply disjoint_left.mp hclean ⟨hxD, ?_⟩ hyBd
      intro hxJd
      exact hxJ (hqJ ▸ ⟨x, hxJd, rfl⟩)
    · rintro _ ⟨⟨x, ⟨⟨hxBd, hxS⟩, hxc⟩, rfl⟩, y, hyB', hyx⟩
      have hy : y = x := c.injOn (hB'c hyB') hxc hyx
      subst y
      obtain ⟨c', hc', hxc', hcross'⟩ := hcross s e x ⟨hxBd, hB'e hyB'⟩
      exact hcross'.image_chart_of_mem_maximalAtlas hc hc' hxc hxc'
  apply subset_antisymm
  · rintro x ⟨hxD, hxBd⟩
    have hxJ : x ∈ Jd := by
      by_contra hxJ
      exact disjoint_left.mp hclean ⟨hxD, hxJ⟩ hxBd
    rw [hJ] at hxJ
    rcases hxJ with hxB | hxB'
    · exact hxB
    · have hxpair : c x ∈ (c '' (A ∩ c.source)) ∩ (c '' B') :=
        ⟨⟨x, ⟨⟨hxBd, hDS hxD⟩, hDc hxD⟩, rfl⟩, x, hxB', rfl⟩
      obtain ⟨y, hyBb, hyx⟩ := hpair hxpair
      have hy : y = x := c.injOn (hBbc hyBb) (hDc hxD) hyx
      exact hy ▸ hB.boundary_subset hyBb
  · exact fun x hx => ⟨hBD hx, hBf hx⟩

theorem section34Bigon_inter_splitDisk_boundary (hh : IsEmbedding (U.domRestrict h))
    (hcut : Section34CutFrame U 𝒦 𝒦' src srcBd)
    (hctrl : Section34CarrierControl U 𝒦 h η H)
    (hgraph : Section34GraphFrame U U h η H 𝒦 𝒦' src cr f₁)
    {w : Section34VertexIndex 𝒦 𝒦'} {e : Section34EdgeIndex 𝒦 𝒦'}
    {B B' Bb Dj Jd : Set M₂}
    (hBsplit : B ∩ (⋃ e', section34SplitDiskImage src f₁ e') = Bb)
    (hB' : IsPLCellOn 1 B' Bb) (hB'e : B' ⊆ section34SplitDiskImage srcBd f₁ e)
    (hD : IsPLCellOn 2 Dj Jd)
    (hDS : Dj ⊆ section34VertexBallImage srcBd f₁ w ∩
      frontier (⋃ w', section34VertexBallImage src f₁ w')) (hJ : Jd = B ∪ B')
    {c : OpenPartialHomeomorph M₂ E3} (hc : c ∈ (plGroupoid 3).maximalAtlas M₂)
    (hwc : section34VertexBallImage src f₁ w ⊆ c.source) :
    Dj ∩ section34SplitDiskImage srcBd f₁ e = B' := by
  classical
  obtain ⟨-, -, -, -, hbd, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hends,
    -, -⟩ := id hcut
  obtain ⟨-, -, hf₁, -, -, -, -, -, -, -, -, -, -, -⟩ := id hgraph
  have hVcell := hcut.isPLCellOn_vertexBallImage hf₁
  have hEcell := hcut.isPLCellOn_splitDiskImage hf₁
  have hDw : Dj ⊆ section34VertexBallImage src f₁ w :=
    fun x hx => (hVcell w).boundary_subset (hDS hx).1
  have hDc := hDw.trans hwc
  obtain ⟨hW, hWbd⟩ := (hVcell w).isPLBall_image_chart hc hwc
  obtain ⟨p, hp, hpb⟩ := hD.exists_isPLHomeomorphOn_image_chart hc hDc
  have hDsurface : c '' Dj ⊆ frontier (c '' section34VertexBallImage src f₁ w) := by
    rw [← hWbd]
    exact image_mono fun x hx => (hDS hx).1
  have hDinter : Dj ∩ section34SplitDiskImage src f₁ e ⊆ Jd := by
    intro x hx
    have hwe := hcut.subset_of_mem_splitDiskImage hf₁.injOn hx.2 (hDw hx.1)
    obtain ⟨a, b, -, heab, hEab⟩ := hends e
    have hEwsrc : src (.splitDisk e) ⊆ src (.vertexBall w) := by
      rcases eq_or_eq_of_section34VertexIndex_subset e heab hwe with rfl | rfl
      · rw [hEab]
        exact inter_subset_left
      · rw [hEab]
        exact inter_subset_right
    have hEw : section34SplitDiskImage src f₁ e ⊆
        section34VertexBallImage srcBd f₁ w := by
      refine image_mono fun y hy => ?_
      rw [hbd (.vertexBall w)]
      exact mem_iUnion₂.mpr ⟨.splitDisk e, ⟨hEwsrc, by simp⟩, hy⟩
    have hEc : section34SplitDiskImage src f₁ e ⊆ c.source :=
      (hEw.trans (hVcell w).boundary_subset).trans hwc
    obtain ⟨q, hq, hqb⟩ := (hEcell e).exists_isPLHomeomorphOn_image_chart hc hEc
    have hcore : c '' section34SplitDiskImage src f₁ e \ q '' stdSimplexBoundary 2 ⊆
        frontier (c '' section34VertexBallImage src f₁ w) \ c '' Dj := by
      rintro _ ⟨⟨y, hy, rfl⟩, hyb⟩
      refine ⟨?_, ?_⟩
      · rw [← hWbd]
        exact mem_image_of_mem c (hEw hy)
      · rintro ⟨z, hz, hzy⟩
        have hzy' : z = y := c.injOn (hDc hz) (hEc hy) hzy
        have hyD : y ∈ Dj := hzy' ▸ hz
        have hynb : y ∉ section34SplitDiskImage srcBd f₁ e := by
          intro hyb'
          exact hyb (hqb ▸ mem_image_of_mem c hyb')
        exact (hDS hyD).2.2
          (hcut.splitDiskImage_sdiff_subset_interior_iUnion hh hctrl hgraph e ⟨hy, hynb⟩)
    have hEcl : c '' section34SplitDiskImage src f₁ e ⊆
        closure (frontier (c '' section34VertexBallImage src f₁ w) \ c '' Dj) := by
      rw [← hq.closure_sdiff_image_stdSimplexBoundary]
      exact closure_mono hcore
    have hcJ : c x ∈ c '' Jd := by
      rw [hpb, ← hW.isPLSphere_frontier.inter_closure_sdiff_eq_image_stdSimplexBoundary
        hp hDsurface]
      exact ⟨mem_image_of_mem c hx.1, hEcl (mem_image_of_mem c hx.2)⟩
    obtain ⟨y, hy, hyx⟩ := hcJ
    exact c.injOn (hDc (hD.boundary_subset hy)) (hDc hx.1) hyx ▸ hy
  apply subset_antisymm
  · rintro x ⟨hxD, hxe⟩
    have hxe' := (hEcell e).boundary_subset hxe
    have hxJ := hDinter ⟨hxD, hxe'⟩
    rw [hJ] at hxJ
    rcases hxJ with hxB | hxB'
    · exact hB'.boundary_subset (hBsplit ▸ ⟨hxB, mem_iUnion.mpr ⟨e, hxe'⟩⟩)
    · exact hxB'
  · exact fun x hx => ⟨hD.boundary_subset (hJ.symm ▸ Or.inr hx), hB'e hx⟩

theorem exists_section34BigonTraceArc (hh : IsEmbedding (U.domRestrict h))
    (hcut : Section34CutFrame U 𝒦 𝒦' src srcBd)
    (hctrl : Section34CarrierControl U 𝒦 h η H)
    (hgraph : Section34GraphFrame U U h η H 𝒦 𝒦' src cr f₁)
    {fbl fblBd : Section34SimplexIndex 𝒦 3 → Set M₂}
    (hinv : Section34FaceBallInvariants 𝒦 𝒦' h H (section34VertexBallImage src f₁)
      (section34SplitDiskImage srcBd f₁) fbl fblBd)
    (s : Section34SimplexIndex 𝒦 3) {B Bb Dj : Set M₂}
    (hB : IsPLCellOn 1 B Bb) (hDB : Dj ∩ fblBd s = B)
    (hDS : Dj ⊆ frontier (⋃ w, section34VertexBallImage src f₁ w))
    {c : OpenPartialHomeomorph M₂ E3} (hc : c ∈ (plGroupoid 3).maximalAtlas M₂)
    (hfc : fbl s ⊆ c.source)
    (hTc : section34FaceTorus (section34VertexBallImage src f₁) s ⊆ c.source)
    (hDc : Dj ⊆ c.source) {V : Set E3} (hV : IsOpen V) (hDV : c '' Dj ⊆ V) :
    ∃ (A : Set E3) (q : (Fin 2 → ℝ) → E3) (O : Set E3),
      IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 2)) A ∧
      A ⊆ (c '' (fblBd s ∩ frontier (⋃ w, section34VertexBallImage src f₁ w))) ∩ V ∧
      (c '' Dj) ∩ A = c '' B ∧ Disjoint (c '' Dj) (q '' stdSimplexBoundary 1) ∧
      IsOpen O ∧ c '' Dj ⊆ O ∧ O ⊆ V ∧
      O ∩ (c '' (fblBd s ∩ frontier (⋃ w, section34VertexBallImage src f₁ w))) = O ∩ A := by
  classical
  obtain ⟨hfcell, -, hfavoid, -, hf5, -, -, -, -, hext⟩ := id hinv
  obtain ⟨-, -, hf₁, -, -, -, -, -, -, -, -, -, -, -⟩ := id hgraph
  obtain ⟨_, _, _, _, hTcomp, O₀, hO₀, hfO₀, hfront₀⟩ :=
    exists_chart_section34FaceBall hh hcut hctrl hgraph hext s (hfavoid s)
  let T := section34FaceTorus (section34VertexBallImage src f₁) s
  let Sg := frontier (⋃ w, section34VertexBallImage src f₁ w)
  let X := c '' T
  let P := c '' fbl s
  have hVX (w : Section34VertexIndex 𝒦 𝒦') (hw : Section34Incident w.1 s.1) :
      section34VertexBallImage src f₁ w ⊆ T := by
    intro y hy
    exact mem_section34FaceTorus_iff.mpr ⟨w, hw, hy⟩
  have hVc (w : Section34VertexIndex 𝒦 𝒦') (hw : Section34Incident w.1 s.1) :
      section34VertexBallImage src f₁ w ⊆ c.source := (hVX w hw).trans hTc
  have hfbc : fblBd s ⊆ c.source := (hfcell s).boundary_subset.trans hfc
  have hfrTc : frontier T ⊆ c.source := hTcomp.isClosed.frontier_subset.trans hTc
  have hXT : c '' frontier T = frontier X := c.image_frontier_of_isCompact hTcomp hTc
  obtain ⟨hP, hPbd⟩ := (hfcell s).isPLBall_image_chart hc hfc
  have hX : IsPolyhedron X :=
    (isCombinatorialSolidTorus_image_section34FaceTorus hcut (hgraph.2.2.1) s hc hTc).isPolyhedron
  have hreg : X ⊆ closure (interior X) := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨w, hw, hyw⟩ := mem_section34FaceTorus_iff.mp hy
    obtain ⟨hW, -⟩ := (hcut.isPLCellOn_vertexBallImage hf₁ w).isPLBall_image_chart hc
      (hVc w hw)
    have hcl : c y ∈ closure (interior (c '' section34VertexBallImage src f₁ w)) := by
      rw [hW.closure_interior_of_finrank (by simp)]
      exact mem_image_of_mem c hyw
    exact closure_mono (interior_mono (image_mono (hVX w hw))) hcl
  have htrace : fblBd s ∩ frontier T = fblBd s ∩ Sg := by
    ext y
    have hlocal : y ∈ fblBd s → (y ∈ frontier T ↔ y ∈ Sg) := by
      intro hy
      have hyO := hfO₀ ((hfcell s).boundary_subset hy)
      exact ⟨fun h => ((hfront₀.symm ▸ ⟨h, hyO⟩ : y ∈ Sg ∩ O₀)).1,
        fun h => ((hfront₀ ▸ ⟨h, hyO⟩ : y ∈ frontier T ∩ O₀)).1⟩
    exact ⟨fun hy => ⟨hy.1, (hlocal hy.1).mp hy.2⟩,
      fun hy => ⟨hy.1, (hlocal hy.1).mpr hy.2⟩⟩
  have hZ : frontier P ∩ frontier X = c '' (fblBd s ∩ Sg) := by
    rw [← hPbd, ← hXT, ← c.injOn.image_inter hfbc hfrTc, htrace]
  have hcross : ∀ x ∈ frontier P ∩ frontier X,
      HasPLCrossingAt (frontier P) (frontier X) x := by
    intro x hx
    rw [hZ] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    have hyc := hfbc hy.1
    have hyO := hfO₀ ((hfcell s).boundary_subset hy.1)
    obtain ⟨c', hc', hyc', hcr⟩ := hf5 s y hy
    have hcr' := hcr.image_chart_of_mem_maximalAtlas hc hc' hyc hyc'
    refine hcr'.congr ?_ ?_
    · rw [inter_eq_left.mpr hfbc, hPbd]
      exact Filter.Eventually.of_forall fun _ => Iff.rfl
    · filter_upwards [eventually_mem_image_inter_source_iff hO₀ hfront₀ hyO hyc] with z hz
      rw [hz, inter_eq_left.mpr hfrTc, hXT]
  have hBD : B ⊆ Dj := fun y hy => (hDB.symm ▸ hy).1
  obtain ⟨b, hb, -⟩ := hB.exists_isPLHomeomorphOn_image_chart hc (hBD.trans hDc)
  have hF : IsPLBall 1 (c '' B) := ⟨b, hb⟩
  have hDF : (c '' Dj) ∩ (frontier P ∩ frontier X) = c '' B := by
    rw [hZ, ← c.injOn.image_inter hDc (inter_subset_left.trans hfbc)]
    congr 1
    rw [← hDB]
    ext y
    exact ⟨fun hy => ⟨hy.1, hy.2.1⟩, fun hy => ⟨hy.1, hy.2, hDS hy.1⟩⟩
  obtain ⟨A, q, O, hq, hA, hDA, hends, hO, hDO, hOV, hOA⟩ :=
    hP.isPLSphere_frontier.exists_arc_neighborhood_of_crossing_trace hX hreg hcross hF hDF
      hV hDV
  rw [hZ] at hA hOA
  exact ⟨A, q, O, hq, hA, hDA, hends, hO, hDO, hOV, hOA⟩

omit [FiniteDimensional ℝ Ea] in
theorem exists_section34BigonSplittingArc
    (hcut : Section34CutFrame U 𝒦 𝒦' src srcBd)
    (hgraph : Section34GraphFrame U U h η H 𝒦 𝒦' src cr f₁)
    {e : Section34EdgeIndex 𝒦 𝒦'} {B' Bb Dj : Set M₂}
    (hB' : IsPLCellOn 1 B' Bb)
    (hDB' : Dj ∩ section34SplitDiskImage srcBd f₁ e = B')
    {c : OpenPartialHomeomorph M₂ E3} (hc : c ∈ (plGroupoid 3).maximalAtlas M₂)
    (hEc : section34SplitDiskImage src f₁ e ⊆ c.source) (hDc : Dj ⊆ c.source)
    {V : Set E3} (hV : IsOpen V) (hDV : c '' Dj ⊆ V) :
    ∃ (A : Set E3) (q : (Fin 2 → ℝ) → E3) (O : Set E3),
      IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 2)) A ∧
      A ⊆ (c '' section34SplitDiskImage srcBd f₁ e) ∩ V ∧
      (c '' Dj) ∩ A = c '' B' ∧ Disjoint (c '' Dj) (q '' stdSimplexBoundary 1) ∧
      IsOpen O ∧ c '' Dj ⊆ O ∧ O ⊆ V ∧
      O ∩ (c '' section34SplitDiskImage srcBd f₁ e) = O ∩ A := by
  obtain ⟨-, -, hf₁, -, -, -, -, -, -, -, -, -, -, -⟩ := id hgraph
  have hE := hcut.isPLCellOn_splitDiskImage hf₁ e
  obtain ⟨r, hr, hrbd⟩ := hE.exists_isPLHomeomorphOn_image_chart hc hEc
  have hcircle : IsPLSphere 1 (c '' section34SplitDiskImage srcBd f₁ e) := by
    rw [hrbd]
    exact hr.isPLSphere_image_stdSimplexBoundary
  have hB'D : B' ⊆ Dj := fun x hx => (hDB'.symm ▸ hx).1
  obtain ⟨b, hb, -⟩ := hB'.exists_isPLHomeomorphOn_image_chart hc (hB'D.trans hDc)
  have hBball : IsPLBall 1 (c '' B') := ⟨b, hb⟩
  have hDF : (c '' Dj) ∩ (⋃ _ : Unit, c '' section34SplitDiskImage srcBd f₁ e) = c '' B' := by
    rw [iUnion_const, ← c.injOn.image_inter hDc (hE.boundary_subset.trans hEc), hDB']
  obtain ⟨A, q, O, hq, hA, hDA, hends, hO, hDO, hOV, hOA⟩ :=
    exists_arc_neighborhood_of_finite_circle_union
      (fun _ : Unit => c '' section34SplitDiskImage srcBd f₁ e) (fun _ => hcircle)
      (fun i j hij => (hij (Subsingleton.elim i j)).elim) hBball hDF hV hDV
  simp only [iUnion_const] at hA hOA
  exact ⟨A, q, O, hq, hA, hDA, hends, hO, hDO, hOV, hOA⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34BigonTrace.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34BigonNeighborhood.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea] [FiniteDimensional ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
  [MetricSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂]
  {U : Set M₁} {h : M₁ → M₂} {η : M₁ → ℝ} {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {src srcBd : Section34CutLabelOf 𝒦 𝒦' → Set M₁} {H : Finset Ea → Set M₂}
  {cr : Section34VertexIndex 𝒦 𝒦' → Finset Ea} {f₁ : M₁ → M₂}

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem exists_section34BigonCrosscutNeighborhood (hh : IsEmbedding (U.domRestrict h))
    (hcut : Section34CutFrame U 𝒦 𝒦' src srcBd)
    (hctrl : Section34CarrierControl U 𝒦 h η H)
    (hgraph : Section34GraphFrame U U h η H 𝒦 𝒦' src cr f₁)
    {fbl fblBd : Section34SimplexIndex 𝒦 3 → Set M₂}
    (hinv : Section34FaceBallInvariants 𝒦 𝒦' h H (section34VertexBallImage src f₁)
      (section34SplitDiskImage srcBd f₁) fbl fblBd)
    (s : Section34SimplexIndex 𝒦 3) {e : Section34EdgeIndex 𝒦 𝒦'}
    {B B' Bb Dj Jd : Set M₂} (hB : IsPLCellOn 1 B Bb) (hB' : IsPLCellOn 1 B' Bb)
    (hD : IsPLCellOn 2 Dj Jd) (hDB : Dj ∩ fblBd s = B)
    (hDB' : Dj ∩ section34SplitDiskImage srcBd f₁ e = B') (hBB' : B ∩ B' = Bb)
    (hDS : Dj ⊆ frontier (⋃ w, section34VertexBallImage src f₁ w))
    {c : OpenPartialHomeomorph M₂ E3} (hc : c ∈ (plGroupoid 3).maximalAtlas M₂)
    (hfc : fbl s ⊆ c.source)
    (hTc : section34FaceTorus (section34VertexBallImage src f₁) s ⊆ c.source)
    (hEc : section34SplitDiskImage src f₁ e ⊆ c.source) (hDc : Dj ⊆ c.source)
    (k : OpenPartialHomeomorph E3 (Plane × ℝ))
    (hk : IsPiecewiseAffineOn k k.source) (hki : IsPiecewiseAffineOn k.symm k.target)
    (hDk : c '' Dj ⊆ k.source)
    (hS : ∀ x ∈ k.source,
      x ∈ c '' (frontier (⋃ w, section34VertexBallImage src f₁ w) ∩ c.source) ↔
        (k x).2 = 0)
    (hEs : ∀ x ∈ (c '' section34SplitDiskImage srcBd f₁ e) ∩ k.source,
      x ∈ c '' (frontier (⋃ w, section34VertexBallImage src f₁ w) ∩ c.source))
    {V : Set Plane} (hV : IsOpen V) (hDV : (fun x => (k x).1) '' (c '' Dj) ⊆ V) :
    ∃ (Q A C : Set Plane) (α β : ℝ → Plane) (p q : Plane),
      IsPLBall 2 Q ∧ (fun x => (k x).1) '' (c '' Dj) ⊆ interior Q ∧ Q ⊆ V ∧
      IsPLHomeomorphOn α (Icc 0 1) (A ∩ Q) ∧
      IsPLHomeomorphOn β (Icc 0 1) (C ∩ Q) ∧
      Schoenflies.IsCrosscut (frontier Q) (A ∩ Q) (α 0) (α 1) ∧
      Schoenflies.IsCrosscut (frontier Q) (C ∩ Q) (β 0) (β 1) ∧
      p ≠ q ∧ (A ∩ Q) ∩ (C ∩ Q) = {p, q} ∧
      p ∈ interior Q ∧ q ∈ interior Q ∧
      HasPLCurveCrossingOnAt univ (A ∩ Q) (C ∩ Q) p ∧
      HasPLCurveCrossingOnAt univ (A ∩ Q) (C ∩ Q) q ∧
      (fun x => (k x).1) '' (c '' Bb) = {p, q} ∧
      ∀ z ∈ Q, (z, (0 : ℝ)) ∈ k.target ∧
        (k.symm (z, 0) ∈ c ''
          (fblBd s ∩ frontier (⋃ w, section34VertexBallImage src f₁ w)) ↔ z ∈ A) ∧
        (k.symm (z, 0) ∈ c '' section34SplitDiskImage srcBd f₁ e ↔ z ∈ C) := by
  classical
  obtain ⟨hfcell, -, -, -, -, hcross, -, hfinite, -, -⟩ := id hinv
  obtain ⟨-, -, hf₁, -, -, -, -, -, -, -, -, -, -, -⟩ := id hgraph
  let S := c '' (frontier (⋃ w, section34VertexBallImage src f₁ w) ∩ c.source)
  let T := c '' (fblBd s ∩ frontier (⋃ w, section34VertexBallImage src f₁ w))
  let E := c '' section34SplitDiskImage srcBd f₁ e
  let D := c '' Dj
  let f : E3 → Plane := fun x => (k x).1
  have hfbc := (hfcell s).boundary_subset.trans hfc
  have hEbc := (hcut.isPLCellOn_splitDiskImage hf₁ e).boundary_subset.trans hEc
  have hBD : B ⊆ Dj := fun x hx => (hDB.symm ▸ hx).1
  have hB'D : B' ⊆ Dj := fun x hx => (hDB'.symm ▸ hx).1
  have hBbD : Bb ⊆ Dj := hB.boundary_subset.trans hBD
  have hBbB : c '' Bb ⊆ c '' B := image_mono hB.boundary_subset
  obtain ⟨d, hd, -⟩ := hD.exists_isPLHomeomorphOn_image_chart hc hDc
  have hDball : IsPLBall 2 D := ⟨d, hd⟩
  obtain ⟨b, hb, hbb⟩ := hB.exists_isPLHomeomorphOn_image_chart hc (hBD.trans hDc)
  obtain ⟨b', hb', -⟩ := hB'.exists_isPLHomeomorphOn_image_chart hc (hB'D.trans hDc)
  have hbb' : b '' stdSimplexBoundary 1 = (c '' B) ∩ (c '' Bb) := by
    rw [inter_eq_right.mpr hBbB]
    exact hbb.symm
  obtain ⟨γ, hγ, hγb⟩ := exists_isPLHomeomorphOn_Icc_of_stdSimplex_one hb hbb'
  rw [inter_eq_right.mpr hBbB] at hγb
  have hγne : γ 0 ≠ γ 1 := fun h => zero_ne_one
    (hγ.bijOn.injOn ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ h)
  obtain ⟨A₀, r, O₁, hr, hA₀, hDA₀, hrends, hO₁, hDO₁, hO₁k, hO₁T⟩ :=
    exists_section34BigonTraceArc hh hcut hctrl hgraph hinv s hB hDB hDS hc hfc hTc hDc
      k.open_source hDk
  obtain ⟨C₀, t, O₂, ht, hC₀, hDC₀, htends, hO₂, hDO₂, hO₂k, hO₂E⟩ :=
    exists_section34BigonSplittingArc hcut hgraph hB' hDB' hc hEc hDc k.open_source hDk
  have hDz : ∀ x ∈ D, (k x).2 = 0 := by
    rintro _ ⟨y, hy, rfl⟩
    exact (hS _ (hDk ⟨y, hy, rfl⟩)).mp ⟨y, ⟨hDS hy, hDc hy⟩, rfl⟩
  have hAz : ∀ x ∈ A₀, (k x).2 = 0 := by
    intro x hx
    obtain ⟨y, hy, hyx⟩ := (hA₀ hx).1
    exact (hS x (hA₀ hx).2).mp ⟨y, ⟨hy.2, hfbc hy.1⟩, hyx⟩
  have hCz : ∀ x ∈ C₀, (k x).2 = 0 :=
    fun x hx => (hS x (hC₀ hx).2).mp (hEs x (hC₀ hx))
  let Z := {x : E3 | x ∈ k.source ∧ (k x).2 = 0}
  have hinj : InjOn f Z := fun x hx y hy hxy =>
    k.injOn hx.1 hy.1 (Prod.ext hxy (hx.2.trans hy.2.symm))
  have hDZ : D ⊆ Z := fun x hx => ⟨hDk hx, hDz x hx⟩
  have hAZ : A₀ ⊆ Z := fun x hx => ⟨(hA₀ hx).2, hAz x hx⟩
  have hCZ : C₀ ⊆ Z := fun x hx => ⟨(hC₀ hx).2, hCz x hx⟩
  have hfD := isPLHomeomorphOn_fst_openPartialHomeomorph k hk hDball.isPolyhedron hDk hDz
  have hAball : IsPLBall 1 A₀ := ⟨r, hr⟩
  have hCball : IsPLBall 1 C₀ := ⟨t, ht⟩
  have hfA := isPLHomeomorphOn_fst_openPartialHomeomorph k hk hAball.isPolyhedron
    (fun _ hx => (hA₀ hx).2) hAz
  have hfC := isPLHomeomorphOn_fst_openPartialHomeomorph k hk hCball.isPolyhedron
    (fun _ hx => (hC₀ hx).2) hCz
  have hDA : IsPLBall 1 ((f '' D) ∩ (f '' A₀)) := by
    rw [← hinj.image_inter hDZ hAZ, hDA₀]
    exact (show IsPLBall 1 (c '' B) from ⟨b, hb⟩).of_isPLHomeomorphOn
      (isPLHomeomorphOn_fst_openPartialHomeomorph k hk
        (show IsPLBall 1 (c '' B) from ⟨b, hb⟩).isPolyhedron
        ((image_mono hBD).trans hDk) (fun x hx => hDz x (image_mono hBD hx)))
  have hDC : IsPLBall 1 ((f '' D) ∩ (f '' C₀)) := by
    rw [← hinj.image_inter hDZ hCZ, hDC₀]
    exact (show IsPLBall 1 (c '' B') from ⟨b', hb'⟩).of_isPLHomeomorphOn
      (isPLHomeomorphOn_fst_openPartialHomeomorph k hk
        (show IsPLBall 1 (c '' B') from ⟨b', hb'⟩).isPolyhedron
        ((image_mono hB'D).trans hDk) (fun x hx => hDz x (image_mono hB'D hx)))
  have hends (R : Set E3) (u : (Fin 2 → ℝ) → E3)
      (hu : IsPLHomeomorphOn u (Convexity.StdSimplex.coordinateSet ℝ (Fin 2)) R) (hRZ : R ⊆ Z)
      (he : Disjoint D (u '' stdSimplexBoundary 1)) :
      Disjoint (f '' D) ((f ∘ u) '' stdSimplexBoundary 1) := by
    refine disjoint_left.mpr ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
    have hxy : u y = x := hinj (hRZ (hu.bijOn.mapsTo hy.1)) (hDZ hx) hyx
    exact disjoint_left.mp he hx ⟨y, hy, hxy⟩
  have hpair₀ : D ∩ (A₀ ∩ C₀) = c '' Bb := by
    rw [← hBB', c.injOn.image_inter (hBD.trans hDc) (hB'D.trans hDc),
      ← hDA₀, ← hDC₀]
    ext x
    simp only [D, mem_inter_iff]
    tauto
  have hpair : (f '' D) ∩ ((f '' A₀) ∩ (f '' C₀)) = {f (γ 0), f (γ 1)} := by
    rw [← hinj.image_inter hAZ hCZ, ← hinj.image_inter hDZ
      (inter_subset_left.trans hAZ), hpair₀, ← hγb, image_pair]
  have hfinite₀ : (A₀ ∩ C₀).Finite := by
    apply ((hfinite s).image c).subset
    rintro x ⟨hxA, hxC⟩
    obtain ⟨y, hy, hyx⟩ := (hA₀ hxA).1
    obtain ⟨z, hz, hzx⟩ := (hC₀ hxC).1
    have hzy : z = y := c.injOn (hEbc hz) (hfbc hy.1) (hzx.trans hyx.symm)
    exact ⟨y, ⟨hy.1, mem_iUnion.mpr ⟨e, hzy ▸ hz⟩⟩, hyx⟩
  have hfinite' : ((f '' A₀) ∩ (f '' C₀)).Finite := by
    rw [← hinj.image_inter hAZ hCZ]
    exact hfinite₀.image f
  have hcross' (x : E3) (hx : x ∈ c '' Bb) :
      HasPLCurveCrossingOnAt univ (f '' A₀) (f '' C₀) (f x) := by
    have hxD : x ∈ D := image_mono hBbD hx
    obtain ⟨y, hy, hyx⟩ := hx
    have hyB := hB.boundary_subset hy
    have hyB' := hB'.boundary_subset hy
    have hyF := (hDB.symm ▸ hyB).2
    have hyE := (hDB'.symm ▸ hyB').2
    obtain ⟨c', hc', hyc', hcr⟩ := hcross s e y ⟨hyF, hyE⟩
    have hcr' := hcr.image_chart_of_mem_maximalAtlas hc hc' (hDc (hBbD hy)) hyc'
    have hTc' : fblBd s ∩ frontier (⋃ w, section34VertexBallImage src f₁ w) ⊆
        c.source := inter_subset_left.trans hfbc
    rw [inter_eq_left.mpr hTc', inter_eq_left.mpr hEbc, hyx] at hcr'
    have hcr'' : HasPLCurveCrossingOnAt S A₀ C₀ x := by
      refine hcr'.congr (Filter.Eventually.of_forall fun _ => Iff.rfl) ?_ ?_
      · filter_upwards [hO₁.mem_nhds (hDO₁ hxD)] with z hz
        exact ⟨fun h => (hO₁T ▸ ⟨hz, h⟩ : z ∈ O₁ ∩ A₀).2,
          fun h => (hO₁T.symm ▸ ⟨hz, h⟩ : z ∈ O₁ ∩ T).2⟩
      · filter_upwards [hO₂.mem_nhds (hDO₂ hxD)] with z hz
        exact ⟨fun h => (hO₂E ▸ ⟨hz, h⟩ : z ∈ O₂ ∩ C₀).2,
          fun h => (hO₂E.symm ▸ ⟨hz, h⟩ : z ∈ O₂ ∩ E).2⟩
    exact hcr''.fst_openPartialHomeomorph (by simp) k hki (hDk hxD) (hDz x hxD)
      hS (fun _ hz => (hA₀ hz).2) (fun _ hz => (hC₀ hz).2) hAz hCz
  have hγ0 : γ 0 ∈ c '' Bb := hγb.subset (Or.inl rfl)
  have hγ1 : γ 1 ∈ c '' Bb := hγb.subset (Or.inr rfl)
  have hpq : f (γ 0) ≠ f (γ 1) := fun hpq => hγne
    (hinj (hDZ (image_mono hBbD hγ0)) (hDZ (image_mono hBbD hγ1)) hpq)
  let W := V ∩ (fun z : Plane => (z, (0 : ℝ))) ⁻¹' (k '' (O₁ ∩ O₂))
  have hW : IsOpen W := hV.inter
    ((k.isOpen_image_of_subset_source (hO₁.inter hO₂)
      (inter_subset_left.trans hO₁k)).preimage (continuous_id.prodMk continuous_const))
  have hDW : f '' D ⊆ W := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨hDV ⟨x, hx, rfl⟩, x, ⟨hDO₁ hx, hDO₂ hx⟩, Prod.ext rfl (hDz x hx)⟩
  obtain ⟨Q, α, β, hQ, hDQ, hQW, hα, hβ, hαc, hβc, hAC, hp, hq, hcp, hcq⟩ :=
    (hDball.of_isPLHomeomorphOn hfD).exists_isPLBall_neighborhood_with_two_crossings
      hW hDW (hr.trans hfA) (ht.trans hfC) hDA hDC
      (hends A₀ r hr hAZ hrends) (hends C₀ t ht hCZ htends)
      hfinite' hpair (hcross' _ hγ0) (hcross' _ hγ1)
  refine ⟨Q, f '' A₀, f '' C₀, α, β, f (γ 0), f (γ 1), hQ, hDQ,
    hQW.trans inter_subset_left, hα, hβ, hαc, hβc, hpq, hAC, hp, hq, hcp, hcq, ?_, ?_⟩
  · rw [← hγb, image_pair]
  · intro z hz
    obtain ⟨x, hxO, hxz⟩ := (hQW hz).2
    change k x = (z, (0 : ℝ)) at hxz
    have hxk := hO₁k hxO.1
    have hzt : (z, (0 : ℝ)) ∈ k.target := hxz ▸ k.map_source hxk
    have hzix : k.symm (z, 0) = x := by rw [← hxz, k.left_inv hxk]
    have hmem (R : Set E3) (hRZ : R ⊆ Z) : x ∈ R ↔ z ∈ f '' R := by
      constructor
      · intro hxR
        exact ⟨x, hxR, congrArg Prod.fst hxz⟩
      · rintro ⟨y, hy, hyz⟩
        have hyx : y = x := k.injOn (hRZ hy).1 hxk
          ((Prod.ext hyz (hRZ hy).2).trans hxz.symm)
        exact hyx ▸ hy
    refine ⟨hzt, ?_, ?_⟩
    · rw [hzix, ← hmem A₀ hAZ]
      exact ⟨fun hx => (hO₁T ▸ ⟨hxO.1, hx⟩ : x ∈ O₁ ∩ A₀).2,
        fun hx => (hO₁T.symm ▸ ⟨hxO.1, hx⟩ : x ∈ O₁ ∩ T).2⟩
    · rw [hzix, ← hmem C₀ hCZ]
      exact ⟨fun hx => (hO₂E ▸ ⟨hxO.2, hx⟩ : x ∈ O₂ ∩ C₀).2,
        fun hx => (hO₂E.symm ▸ ⟨hxO.2, hx⟩ : x ∈ O₂ ∩ E).2⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34BigonNeighborhood.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34BigonSupport.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
  [MetricSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂]
  {U : Set M₁} {h : M₁ → M₂} {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {H : Finset Ea → Set M₂} {tgtV : Section34VertexIndex 𝒦 𝒦' → Set M₂}
  {tgtEBd : Section34EdgeIndex 𝒦 𝒦' → Set M₂}
  {fbl fblBd : Section34SimplexIndex 𝒦 3 → Set M₂}

theorem section34Bigon_disjoint_other_faceBall
    (hinv : Section34FaceBallInvariants 𝒦 𝒦' h H tgtV tgtEBd fbl fblBd)
    {s s' : Section34SimplexIndex 𝒦 3} (hss' : s ≠ s')
    {e : Section34EdgeIndex 𝒦 𝒦'} {B B' Bb Dj Jd : Set M₂}
    (hB : IsPLCellOn 1 B Bb) (hBf : B ⊆ fblBd s)
    (hB' : IsPLCellOn 1 B' Bb) (hB'e : B' ⊆ tgtEBd e) (hBB' : B ∩ B' = Bb)
    (hD : IsPLCellOn 2 Dj Jd) (hDS : Dj ⊆ frontier (⋃ w, tgtV w))
    (hJ : Jd = B ∪ B') (hclean : Disjoint (Dj \ Jd) (fblBd s'))
    {c : OpenPartialHomeomorph M₂ (EuclideanSpace ℝ (Fin 3))}
    (hc : c ∈ (plGroupoid 3).maximalAtlas M₂) (hDc : Dj ⊆ c.source) :
    Disjoint Dj (fbl s') := by
  classical
  obtain ⟨hfcell, -, -, hsep, -, hcross, -, -, -, -⟩ := hinv
  have hBD : B ⊆ Dj := fun x hx => hD.boundary_subset (hJ.symm ▸ Or.inl hx)
  have hB'D : B' ⊆ Dj := fun x hx => hD.boundary_subset (hJ.symm ▸ Or.inr hx)
  have hBc := hBD.trans hDc
  have hB'c := hB'D.trans hDc
  have hBbc := hB'.boundary_subset.trans hB'c
  have hBavoid : Disjoint B (fbl s') := by
    refine disjoint_left.mpr fun x hxB hxf => ?_
    exact (hDS (hBD hxB)).2
      (hsep s s' hss' ⟨(hfcell s).boundary_subset (hBf hxB), hxf⟩)
  obtain ⟨q, hq, hqJ⟩ := hD.exists_isPLHomeomorphOn_image_chart hc hDc
  obtain ⟨r, hr, hrBb⟩ := hB'.exists_isPLHomeomorphOn_image_chart hc hB'c
  have hBbi : c '' Bb ⊆ c '' B' := image_mono hB'.boundary_subset
  have hrbd : r '' stdSimplexBoundary 1 = (c '' B') ∩ (c '' Bb) := by
    rw [inter_eq_right.mpr hBbi, hrBb]
  obtain ⟨γ, hγ, hends⟩ := exists_isPLHomeomorphOn_Icc_of_stdSimplex_one hr hrbd
  rw [inter_eq_right.mpr hBbi] at hends
  let S := frontier (⋃ w, tgtV w)
  let A := fblBd s' ∩ S
  have hpair : (c '' (A ∩ c.source)) ∩ (c '' B') ⊆ c '' Bb := by
    rw [← hends]
    refine inter_subset_endpoints_of_disk_boundary_crossing hq
      (S := c '' (S ∩ c.source)) (B := c '' (tgtEBd e ∩ c.source)) (F := c '' B)
      ?_ hγ ?_ ?_ ?_ ?_ ?_ ?_
    · exact image_mono fun x hx => ⟨hDS hx, hDc hx⟩
    · exact image_mono fun x hx => ⟨hB'e hx, hB'c hx⟩
    · exact (hB.isCompact.image_of_continuousOn (c.continuousOn.mono hBc)).isClosed
    · rw [← c.injOn.image_inter hBc hB'c, hBB', hends]
    · rw [← hqJ, hJ, image_union]
    · refine disjoint_left.mpr ?_
      rintro _ ⟨⟨x, hxD, rfl⟩, hxJ⟩ ⟨y, ⟨⟨hyBd, _⟩, hyc⟩, hyx⟩
      have hy : y = x := c.injOn hyc (hDc hxD) hyx
      subst y
      apply disjoint_left.mp hclean ⟨hxD, ?_⟩ hyBd
      intro hxJd
      exact hxJ (hqJ ▸ ⟨x, hxJd, rfl⟩)
    · rintro _ ⟨⟨x, ⟨⟨hxBd, hxS⟩, hxc⟩, rfl⟩, y, hyB', hyx⟩
      have hy : y = x := c.injOn (hB'c hyB') hxc hyx
      subst y
      obtain ⟨c', hc', hxc', hcross'⟩ := hcross s' e x ⟨hxBd, hB'e hyB'⟩
      exact hcross'.image_chart_of_mem_maximalAtlas hc hc' hxc hxc'
  have hB'avoid : Disjoint B' (fblBd s') := by
    refine disjoint_left.mpr fun x hxB' hxBd => ?_
    have hxpair : c x ∈ (c '' (A ∩ c.source)) ∩ (c '' B') :=
      ⟨⟨x, ⟨⟨hxBd, hDS (hB'D hxB')⟩, hB'c hxB'⟩, rfl⟩, x, hxB', rfl⟩
    obtain ⟨y, hyBb, hyx⟩ := hpair hxpair
    have hy : y = x := c.injOn (hBbc hyBb) (hB'c hxB') hyx
    subst y
    exact disjoint_left.mp hBavoid (hB.boundary_subset hyBb)
      ((hfcell s').boundary_subset hxBd)
  have hDavoid : Disjoint Dj (fblBd s') := by
    refine disjoint_left.mpr fun x hxD hxBd => ?_
    by_cases hxJ : x ∈ Jd
    · rw [hJ] at hxJ
      rcases hxJ with hxB | hxB'
      · exact disjoint_left.mp hBavoid hxB ((hfcell s').boundary_subset hxBd)
      · exact disjoint_left.mp hB'avoid hxB' hxBd
    · exact disjoint_left.mp hclean ⟨hxD, hxJ⟩ hxBd
  have hfr : Disjoint Dj (frontier (fbl s')ᶜ) := by
    rw [frontier_compl, ← (hfcell s').boundary_eq_frontier]
    exact hDavoid
  obtain ⟨x, hxB⟩ := hB.nonempty
  have hsub : Dj ⊆ (fbl s')ᶜ := IsPreconnected.subset_of_disjoint_frontier
    hD.isConnected.isPreconnected
    ⟨x, hBD hxB, fun hxf => disjoint_left.mp hBavoid hxB hxf⟩ hfr
  exact disjoint_left.mpr fun x hxD hxf => hsub hxD hxf

theorem Section34Exterior.locallyFinite_faceBall
    (hext : Section34Exterior 𝒦 𝒦' h H tgtV fbl)
    {src srcBd : Section34CutLabelOf 𝒦 𝒦' → Set M₁} {η : M₁ → ℝ}
    (hcut : Section34CutFrame U 𝒦 𝒦' src srcBd)
    (hctrl : Section34CarrierControl U 𝒦 h η H) :
    (∀ s, fbl s ⊆ h '' U) ∧
      LocallyFinite (fun s => (Subtype.val : h '' U → M₂) ⁻¹' fbl s) := by
  classical
  obtain ⟨hext1, -, -⟩ := hext
  obtain ⟨-, hHU, hHlf, -, -, -⟩ := hctrl
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    hcof⟩ := hcut
  choose ts hts using hcof
  have hsub : ∀ s : Section34SimplexIndex 𝒦 3, fbl s ⊆ H (ts s).1 := by
    intro s x hx
    apply interior_subset (hext1 (ts s) ?_)
    exact Or.inr (mem_iUnion₂.mpr ⟨s, hts s, hx⟩)
  refine ⟨fun s => (hsub s).trans (hHU (ts s).1 (ts s).2.1), ?_⟩
  apply locallyFinite_subtype_of_subset_carriers (h '' U) fbl
    (fun t : Section34SimplexIndex 𝒦 4 => H t.1) ts hsub
  · intro t
    refine (finite_setOf_section34Incident t).subset ?_
    intro s hs
    rw [← hs]
    exact hts s
  · intro y hy
    obtain ⟨V, hV, hfin⟩ := hHlf y hy
    refine ⟨V, hV, (hfin.preimage Subtype.val_injective.injOn).subset ?_⟩
    rintro t ⟨_, _, htV⟩
    exact ⟨t.2.1, htV⟩

theorem exists_isOpen_section34FaceBall_avoiding
    (hinv : Section34FaceBallInvariants 𝒦 𝒦' h H tgtV tgtEBd fbl fblBd)
    {src srcBd : Section34CutLabelOf 𝒦 𝒦' → Set M₁} {η : M₁ → ℝ}
    (hcut : Section34CutFrame U 𝒦 𝒦' src srcBd)
    (hctrl : Section34CarrierControl U 𝒦 h η H)
    (s : Section34SimplexIndex 𝒦 3) {D : Set M₂} (hDU : D ⊆ h '' U)
    (havoid : ∀ s', s' ≠ s → Disjoint D (fbl s')) :
    ∃ O : Set M₂, IsOpen O ∧ D ⊆ O ∧ Disjoint O (⋃ s' ≠ s, fbl s') := by
  obtain ⟨hfcell, -, -, -, -, -, -, -, -, hext⟩ := hinv
  obtain ⟨hfU, hlf⟩ := hext.locallyFinite_faceBall hcut hctrl
  let F : {s' : Section34SimplexIndex 𝒦 3 // s' ≠ s} → Set (h '' U) :=
    fun s' => Subtype.val ⁻¹' fbl s'.1
  have hFc : IsClosed (⋃ s', F s') :=
    (hlf.comp_injective Subtype.val_injective).isClosed_iUnion
      (fun s' => (hfcell s'.1).isCompact.isClosed.preimage continuous_subtype_val)
  obtain ⟨O, hO, hOF⟩ := isOpen_induced_iff.mp hFc.isOpen_compl
  refine ⟨O, hO, ?_, ?_⟩
  · intro x hxD
    have hx : (⟨x, hDU hxD⟩ : h '' U) ∈ (⋃ s', F s')ᶜ := by
      intro hxF
      obtain ⟨s', hxs'⟩ := mem_iUnion.mp hxF
      exact disjoint_left.mp (havoid s'.1 s'.2) hxD hxs'
    exact (Set.ext_iff.mp hOF ⟨x, hDU hxD⟩).mpr hx
  · refine disjoint_left.mpr ?_
    intro x hxO hxf
    obtain ⟨s', hs', hxs'⟩ := mem_iUnion₂.mp hxf
    have hx : (⟨x, hfU s' hxs'⟩ : h '' U) ∈ (⋃ s', F s')ᶜ :=
      (Set.ext_iff.mp hOF ⟨x, hfU s' hxs'⟩).mp hxO
    exact hx (mem_iUnion.mpr ⟨⟨s', hs'⟩, hxs'⟩)

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂] in
private theorem isCompact_image_section34SimplexRim (hh : ContinuousOn h U)
    (s : Section34SimplexIndex 𝒦 3) : IsCompact (h '' simplexRim 𝒦 s.1) := by
  have hfin : {t : Finset Ea | t ⊂ s.1}.Finite :=
    s.1.powerset.finite_toSet.subset fun t ht => Finset.mem_powerset.mpr ht.le
  have hcont : ContinuousOn (h ∘ 𝒦.map) 𝒦.complex.space :=
    hh.comp 𝒦.continuousOn 𝒦.bijOn.mapsTo
  simp only [simplexRim, image_iUnion]
  refine hfin.isCompact_biUnion fun t ht => ?_
  rcases t.eq_empty_or_nonempty with rfl | hne
  · simp [simplexBody]
  · have htf : t ∈ 𝒦.complex.faces := 𝒦.complex.down_closed s.2.1 ht.le hne
    rw [simplexBody, image_image]
    exact (t.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).image_of_continuousOn
      (hcont.mono (𝒦.complex.convexHull_subset_space htf))

theorem exists_isOpen_section34BigonSupport
    (hh : IsEmbedding (U.domRestrict h))
    {src srcBd : Section34CutLabelOf 𝒦 𝒦' → Set M₁} {η : M₁ → ℝ}
    {cr : Section34VertexIndex 𝒦 𝒦' → Finset Ea} {f₁ : M₁ → M₂}
    (hcut : Section34CutFrame U 𝒦 𝒦' src srcBd)
    (hctrl : Section34CarrierControl U 𝒦 h η H)
    (hgraph : Section34GraphFrame U U h η H 𝒦 𝒦' src cr f₁)
    (hinv : Section34FaceBallInvariants 𝒦 𝒦' h H (section34VertexBallImage src f₁)
      (section34SplitDiskImage srcBd f₁) fbl fblBd)
    (s : Section34SimplexIndex 𝒦 3) (w : Section34VertexIndex 𝒦 𝒦')
    {D : Set M₂} (hDw : D ⊆ section34VertexBallImage src f₁ w)
    (hDS : D ⊆ frontier (⋃ v, section34VertexBallImage src f₁ v))
    (havoid : ∀ s', s' ≠ s → Disjoint D (fbl s')) :
    ∃ O : Set M₂, IsOpen O ∧ D ⊆ O ∧ Disjoint O (⋃ s' ≠ s, fbl s') ∧
      Disjoint O (h '' simplexRim 𝒦 s.1) := by
  obtain ⟨-, hHU, -, -, -, -⟩ := id hctrl
  obtain ⟨-, -, -, -, -, -, -, -, hrim, -, hcr, -, -, hcar⟩ := hgraph
  have hDU : D ⊆ h '' U := fun x hx =>
    hHU (cr w) (hcr w) (hcar w (Or.inr (hDw hx)))
  obtain ⟨O, hO, hDO, hOavoid⟩ :=
    exists_isOpen_section34FaceBall_avoiding hinv hcut hctrl s hDU havoid
  have hRclosed : IsClosed (h '' simplexRim 𝒦 s.1) :=
    (isCompact_image_section34SimplexRim
      (continuousOn_iff_continuous_domRestrict.mpr hh.continuous) s).isClosed
  have hTY : section34FaceTorus (section34VertexBallImage src f₁) s ⊆
      ⋃ v, section34VertexBallImage src f₁ v := by
    rintro x hx
    obtain ⟨a, _, hxa⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion.mpr ⟨a.1.2, hxa⟩
  refine ⟨O \ h '' simplexRim 𝒦 s.1, hO.sdiff hRclosed, ?_, ?_, ?_⟩
  · intro x hx
    exact ⟨hDO hx, fun hxR => (hDS hx).2 (interior_mono hTY (hrim s hxR))⟩
  · exact disjoint_left.mpr fun x hx hxf => disjoint_left.mp hOavoid hx.1 hxf
  · exact disjoint_left.mpr fun x hx hxR => hx.2 hxR

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34BigonSupport.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34BigonChart.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea] [FiniteDimensional ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [ChartedSpace E3 M₁]
  [MetricSpace M₂] [ChartedSpace E3 M₂]
  {U : Set M₁} {h : M₁ → M₂} {η : M₁ → ℝ} {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {src srcBd : Section34CutLabelOf 𝒦 𝒦' → Set M₁} {H : Finset Ea → Set M₂}
  {cr : Section34VertexIndex 𝒦 𝒦' → Finset Ea} {f₁ : M₁ → M₂}

theorem exists_section34BigonChart (hh : IsEmbedding (U.domRestrict h))
    (hcut : Section34CutFrame U 𝒦 𝒦' src srcBd)
    (hctrl : Section34CarrierControl U 𝒦 h η H)
    (hgraph : Section34GraphFrame U U h η H 𝒦 𝒦' src cr f₁)
    {fbl fblBd : Section34SimplexIndex 𝒦 3 → Set M₂}
    (hinv : Section34FaceBallInvariants 𝒦 𝒦' h H (section34VertexBallImage src f₁)
      (section34SplitDiskImage srcBd f₁) fbl fblBd)
    (s : Section34SimplexIndex 𝒦 3)
    (hop : Section34BigonSlide 𝒦 𝒦' (section34VertexBallImage src f₁)
      (section34VertexBallImage srcBd f₁) (section34SplitDiskImage src f₁)
      (section34SplitDiskImage srcBd f₁) fblBd s) :
    ∃ (w v : Section34VertexIndex 𝒦 𝒦') (e : Section34EdgeIndex 𝒦 𝒦')
      (B B' Bb Dj Jd : Set M₂) (c : OpenPartialHomeomorph M₂ E3) (O : Set M₂)
      (k : OpenPartialHomeomorph E3 (Plane × ℝ)),
      IsPLCellOn 1 B Bb ∧ B ⊆ fblBd s ∧ B ⊆ section34VertexBallImage srcBd f₁ w ∧
      Bb ⊆ section34SplitDiskImage srcBd f₁ e ∧
      B ∩ (⋃ e', section34SplitDiskImage src f₁ e') = Bb ∧
      IsPLCellOn 1 B' Bb ∧ B' ⊆ section34SplitDiskImage srcBd f₁ e ∧ B ∩ B' = Bb ∧
      IsPLCellOn 2 Dj Jd ∧
      Dj ⊆ section34VertexBallImage srcBd f₁ w ∩
        frontier (⋃ z, section34VertexBallImage src f₁ z) ∧ Jd = B ∪ B' ∧
      (∀ s', Disjoint (Dj \ Jd) (fblBd s')) ∧
      w ≠ v ∧ Section34Incident w.1 s.1 ∧ Section34Incident v.1 s.1 ∧
      Section34Incident e.1 s.1 ∧
      section34SplitDiskImage src f₁ e =
        section34VertexBallImage src f₁ w ∩ section34VertexBallImage src f₁ v ∧
      c ∈ (plGroupoid 3).maximalAtlas M₂ ∧ fbl s ⊆ c.source ∧
      section34FaceTorus (section34VertexBallImage src f₁) s ⊆ c.source ∧
      section34VertexBallImage src f₁ w ∪ section34VertexBallImage src f₁ v ⊆ c.source ∧
      IsPLBall 3 (c '' (section34VertexBallImage src f₁ w ∪
        section34VertexBallImage src f₁ v)) ∧ IsPLBall 2 (c '' Dj) ∧
      c '' Dj ⊆ frontier (c '' (section34VertexBallImage src f₁ w ∪
        section34VertexBallImage src f₁ v)) ∧
      IsOpen O ∧ Dj ⊆ O ∧ O ⊆ c.source ∧
      O ∩ (⋃ z, section34VertexBallImage src f₁ z) =
        O ∩ (section34VertexBallImage src f₁ w ∪ section34VertexBallImage src f₁ v) ∧
      O ∩ section34FaceTorus (section34VertexBallImage src f₁) s =
        O ∩ (section34VertexBallImage src f₁ w ∪ section34VertexBallImage src f₁ v) ∧
      Disjoint O (⋃ s' ≠ s, fbl s') ∧ Disjoint O (h '' simplexRim 𝒦 s.1) ∧
      (∀ e', e' ≠ e → Disjoint O (section34SplitDiskImage src f₁ e')) ∧
      (∀ t : Section34SimplexIndex 𝒦 4, Section34Incident s.1 t.1 →
        O ⊆ interior (H t.1)) ∧
      (∀ z : Section34VertexIndex 𝒦 𝒦', ¬ Section34Incident z.1 s.1 →
        Disjoint O (section34VertexBallImage src f₁ z)) ∧
      c '' Dj ⊆ k.source ∧ k.source ⊆ c '' O ∧ c '' O ⊆ c.target ∧
      IsPiecewiseAffineOn k k.source ∧ IsPiecewiseAffineOn k.symm k.target ∧
      (∀ x ∈ k.source, x ∈ frontier (c '' (section34VertexBallImage src f₁ w ∪
        section34VertexBallImage src f₁ v)) ↔ (k x).2 = 0) ∧
      (∀ x ∈ k.source, x ∈ c '' (section34VertexBallImage src f₁ w ∪
        section34VertexBallImage src f₁ v) ↔ 0 ≤ (k x).2) ∧
      (∀ x ∈ k.source, x ∈ c '' (frontier (⋃ z, section34VertexBallImage src f₁ z) ∩
        c.source) ↔ (k x).2 = 0) ∧
      (∀ x ∈ k.source, x ∈ c '' ((⋃ z, section34VertexBallImage src f₁ z) ∩
        c.source) ↔ 0 ≤ (k x).2) ∧
      (∀ x ∈ k.source, x ∈ c '' section34FaceTorus (section34VertexBallImage src f₁) s ↔
        0 ≤ (k x).2) ∧
      c '' section34SplitDiskImage srcBd f₁ e ⊆
        frontier (c '' (section34VertexBallImage src f₁ w ∪
          section34VertexBallImage src f₁ v)) ∧
      (∀ x ∈ k.source, x ∈ c '' section34SplitDiskImage srcBd f₁ e → (k x).2 = 0) := by
  obtain ⟨w, v, e, B, B', Bb, Dj, Jd, c, hB, hBf, hBw, hBbe, hBsplit, hB', hB'e,
    hBB', hD, hDS, hJ, hclean, hwv, hwi, hvi, hei, hinter, hc, hfc, hTc, hYc, hY,
    hDcBall, hDF⟩ := exists_section34BigonBall hh hcut hctrl hgraph hinv s hop
  obtain ⟨-, -, hf₁, -, -, -, -, -, -, -, -, -, -, -⟩ := id hgraph
  have hWcell := hcut.isPLCellOn_vertexBallImage hf₁ w
  have hVcell := hcut.isPLCellOn_vertexBallImage hf₁ v
  have hwc : section34VertexBallImage src f₁ w ⊆ c.source :=
    subset_union_left.trans hYc
  have hvc : section34VertexBallImage src f₁ v ⊆ c.source :=
    subset_union_right.trans hYc
  have hDw : Dj ⊆ section34VertexBallImage src f₁ w := fun x hx =>
    hWcell.boundary_subset (hDS hx).1
  have hDc : Dj ⊆ c.source := hDw.trans hwc
  have hDSg : Dj ⊆ frontier (⋃ z, section34VertexBallImage src f₁ z) :=
    fun x hx => (hDS hx).2
  obtain ⟨O₁, hO₁, hDO₁, hO₁c, hO₁V, hO₁T, hO₁E⟩ :=
    exists_section34BigonCarrier hh hcut hctrl hgraph hwv hwi hvi hinter hc hwc
      hD hDS hJ hBbe hBsplit hB'e
  have havoid : ∀ s', s' ≠ s → Disjoint Dj (fbl s') := by
    intro s' hs'
    exact section34Bigon_disjoint_other_faceBall hinv (Ne.symm hs') hB hBf hB' hB'e
      hBB' hD hDSg hJ (hclean s') hc hDc
  obtain ⟨O₂, hO₂, hDO₂, hO₂f, hO₂rim⟩ :=
    exists_isOpen_section34BigonSupport hh hcut hctrl hgraph hinv s w hDw hDSg havoid
  obtain ⟨O₃, hO₃, hDO₃, hO₃H⟩ :=
    exists_isOpen_section34BigonCarrierInterior hh hcut hctrl hgraph hwi hDw
  let O := O₁ ∩ (O₂ ∩ O₃)
  have hO : IsOpen O := hO₁.inter (hO₂.inter hO₃)
  have hDO : Dj ⊆ O := fun x hx => ⟨hDO₁ hx, hDO₂ hx, hDO₃ hx⟩
  have hOc : O ⊆ c.source := fun _ hx => hO₁c hx.1
  have hrestrict : ∀ A A' : Set M₂, O₁ ∩ A = O₁ ∩ A' → O ∩ A = O ∩ A' := by
    intro A A' hAA'
    ext x
    exact ⟨fun hx => ⟨hx.1, ((Set.ext_iff.mp hAA' x).mp ⟨hx.1.1, hx.2⟩).2⟩,
      fun hx => ⟨hx.1, ((Set.ext_iff.mp hAA' x).mpr ⟨hx.1.1, hx.2⟩).2⟩⟩
  have hOV := hrestrict _ _ hO₁V
  have hOT := hrestrict _ _ hO₁T
  have hOf : Disjoint O (⋃ s' ≠ s, fbl s') := hO₂f.mono_left (fun _ hx => hx.2.1)
  have hOrim : Disjoint O (h '' simplexRim 𝒦 s.1) :=
    hO₂rim.mono_left (fun _ hx => hx.2.1)
  have hOE : ∀ e', e' ≠ e → Disjoint O (section34SplitDiskImage src f₁ e') :=
    fun e' he' => (hO₁E e' he').mono_left inter_subset_left
  have hOH : ∀ t : Section34SimplexIndex 𝒦 4, Section34Incident s.1 t.1 →
      O ⊆ interior (H t.1) := fun t ht _ hx => hO₃H t ht hx.2.2
  have hforeign := hcut.disjoint_vertexBallImage_of_nonincident_of_local_pair hgraph
    hwi hvi hei hOV hOE
  obtain ⟨k, hDk, hkO, hk, hki, hkS, hkY⟩ :=
    hY.exists_openPartialHomeomorph_boundary_disk_plane hDcBall hDF
      (c.isOpen_image_of_subset_source hO hOc) (image_mono hDO)
  have hOct : c '' O ⊆ c.target := by
    rintro _ ⟨x, hx, rfl⟩
    exact c.map_source (hOc hx)
  let Y := section34VertexBallImage src f₁ w ∪ section34VertexBallImage src f₁ v
  have hYcompact : IsCompact Y := hWcell.isCompact.union hVcell.isCompact
  have hfront : c '' frontier Y = frontier (c '' Y) :=
    c.image_frontier_of_isCompact hYcompact hYc
  have hfrontc : frontier Y ⊆ c.source := hYcompact.isClosed.frontier_subset.trans hYc
  have hlocalfront : frontier (⋃ z, section34VertexBallImage src f₁ z) ∩ O =
      frontier Y ∩ O := by
    have heq : (⋃ z, section34VertexBallImage src f₁ z) ∩ O = Y ∩ O :=
      (inter_comm _ _).trans (hOV.trans (inter_comm _ _))
    calc
      _ = frontier ((⋃ z, section34VertexBallImage src f₁ z) ∩ O) ∩ O :=
        (frontier_inter_open_inter hO).symm
      _ = frontier (Y ∩ O) ∩ O := by rw [heq]
      _ = _ := frontier_inter_open_inter hO
  have hmem (A : Set M₂) (x : M₂) (hx : x ∈ c.source) :
      c x ∈ c '' (A ∩ c.source) ↔ x ∈ A := by
    rw [c.injOn.mem_image_iff inter_subset_right hx]
    exact and_iff_left hx
  have hSfcoord : ∀ x ∈ k.source,
      x ∈ c '' (frontier (⋃ z, section34VertexBallImage src f₁ z) ∩ c.source) ↔
        (k x).2 = 0 := by
    intro z hz
    obtain ⟨x, hxO, rfl⟩ := hkO hz
    rw [hmem _ x (hOc hxO), ← hkS _ hz, ← hfront,
      c.injOn.mem_image_iff hfrontc (hOc hxO)]
    exact ⟨fun hx => ((Set.ext_iff.mp hlocalfront x).mp ⟨hx, hxO⟩).1,
      fun hx => ((Set.ext_iff.mp hlocalfront x).mpr ⟨hx, hxO⟩).1⟩
  have hVcoord : ∀ x ∈ k.source,
      x ∈ c '' ((⋃ z, section34VertexBallImage src f₁ z) ∩ c.source) ↔ 0 ≤ (k x).2 := by
    intro z hz
    obtain ⟨x, hxO, rfl⟩ := hkO hz
    rw [hmem _ x (hOc hxO), ← hkY _ hz, c.injOn.mem_image_iff hYc (hOc hxO)]
    exact ⟨fun hx => ((Set.ext_iff.mp hOV x).mp ⟨hxO, hx⟩).2,
      fun hx => ((Set.ext_iff.mp hOV x).mpr ⟨hxO, hx⟩).2⟩
  have hTcoord : ∀ x ∈ k.source,
      x ∈ c '' section34FaceTorus (section34VertexBallImage src f₁) s ↔ 0 ≤ (k x).2 := by
    intro z hz
    obtain ⟨x, hxO, rfl⟩ := hkO hz
    rw [c.injOn.mem_image_iff hTc (hOc hxO), ← hkY _ hz,
      c.injOn.mem_image_iff hYc (hOc hxO)]
    exact ⟨fun hx => ((Set.ext_iff.mp hOT x).mp ⟨hxO, hx⟩).2,
      fun hx => ((Set.ext_iff.mp hOT x).mpr ⟨hxO, hx⟩).2⟩
  have hEc : section34SplitDiskImage src f₁ e ⊆ c.source :=
    fun x hx => hwc (hinter ▸ hx).1
  obtain ⟨q, hq, hqb⟩ :=
    (hcut.isPLCellOn_splitDiskImage hf₁ e).exists_isPLHomeomorphOn_image_chart hc hEc
  have hEcell : IsPLCellOn 2 (c '' section34SplitDiskImage src f₁ e)
      (c '' section34SplitDiskImage srcBd f₁ e) :=
    hqb.symm ▸ isPLCellOn_id_of_isPLBall hq
  have hEwsrc : src (.splitDisk e) ⊆ src (.vertexBall w) := by
    intro x hx
    have hfx : f₁ x ∈ section34VertexBallImage src f₁ w :=
      (hinter ▸ (show f₁ x ∈ section34SplitDiskImage src f₁ e from
        mem_image_of_mem f₁ hx)).1
    obtain ⟨y, hy, hyx⟩ := hfx
    exact hf₁.injOn (subset_iUnion (fun z => src (.vertexBall z)) w hy)
      (hcut.splitDisk_subset_cutNeighborhood e hx) hyx ▸ hy
  have hEw : section34SplitDiskImage src f₁ e ⊆ section34VertexBallImage srcBd f₁ w := by
    refine image_mono fun x hx => ?_
    rw [hcut.2.2.2.2.1 (.vertexBall w)]
    exact mem_iUnion₂.mpr ⟨.splitDisk e, ⟨hEwsrc, by simp⟩, hx⟩
  obtain ⟨hW, hWbd⟩ := hWcell.isPLBall_image_chart hc hwc
  obtain ⟨hV, -⟩ := hVcell.isPLBall_image_chart hc hvc
  have hci : c '' section34VertexBallImage src f₁ w ∩
      c '' section34VertexBallImage src f₁ v = c '' section34SplitDiskImage src f₁ e := by
    rw [hinter]
    exact (c.injOn.image_inter hwc hvc).symm
  have hEfront : c '' section34SplitDiskImage srcBd f₁ e ⊆ frontier (c '' Y) := by
    rw [image_union]
    exact boundary_subset_frontier_union_of_inter_eq hW hV hEcell hci
      (hWbd ▸ image_mono hEw)
  refine ⟨w, v, e, B, B', Bb, Dj, Jd, c, O, k, hB, hBf, hBw, hBbe, hBsplit,
    hB', hB'e, hBB', hD, hDS, hJ, hclean, hwv, hwi, hvi, hei, hinter, hc, hfc,
    hTc, hYc, hY, hDcBall, hDF, hO, hDO, hOc, hOV, hOT, hOf, hOrim, hOE, hOH,
    hforeign, hDk, hkO, hOct, hk, hki, hkS, hkY, hSfcoord, hVcoord, hTcoord, hEfront, ?_⟩
  exact fun x hx hxe => (hkS x hx).mp (hEfront hxe)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34BigonChart.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34BigonSlide.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea] [FiniteDimensional ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
  [MetricSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂]
  {U : Set M₁} {h : M₁ → M₂} {η : M₁ → ℝ} {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {src srcBd : Section34CutLabelOf 𝒦 𝒦' → Set M₁} {H : Finset Ea → Set M₂}
  {cr : Section34VertexIndex 𝒦 𝒦' → Finset Ea} {f₁ : M₁ → M₂}

theorem exists_section34BigonSlide (hU : IsOpen U)
    (hh : Topology.IsEmbedding (U.domRestrict h))
    (hcut : Section34CutFrame U 𝒦 𝒦' src srcBd)
    (hctrl : Section34CarrierControl U 𝒦 h η H)
    (hgraph : Section34GraphFrame U U h η H 𝒦 𝒦' src cr f₁)
    {fbl fblBd : Section34SimplexIndex 𝒦 3 → Set M₂}
    (hinv : Section34FaceBallInvariants 𝒦 𝒦' h H (section34VertexBallImage src f₁)
      (section34SplitDiskImage srcBd f₁) fbl fblBd)
    (s : Section34SimplexIndex 𝒦 3)
    (hop : Section34BigonSlide 𝒦 𝒦' (section34VertexBallImage src f₁)
      (section34VertexBallImage srcBd f₁) (section34SplitDiskImage src f₁)
      (section34SplitDiskImage srcBd f₁) fblBd s) :
    ∃ fbl' fblBd' : Section34SimplexIndex 𝒦 3 → Set M₂,
      Section34FaceBallInvariants 𝒦 𝒦' h H (section34VertexBallImage src f₁)
        (section34SplitDiskImage srcBd f₁) fbl' fblBd' ∧
      (∀ s', s' ≠ s → fbl' s' = fbl s' ∧ fblBd' s' = fblBd s') ∧
      section34TraceCount (section34VertexBallImage src f₁) fblBd' s =
        section34TraceCount (section34VertexBallImage src f₁) fblBd s ∧
      section34CrossingCount (section34SplitDiskImage srcBd f₁) fblBd' s + 2 =
        section34CrossingCount (section34SplitDiskImage srcBd f₁) fblBd s := by
  let _ := hU
  classical
  obtain ⟨w, v, e, B, B', Bb, Dj, Jd, c, O, k, hB, hBf, hBw, hBbe, hBsplit,
    hB', hB'e, hBB', hD, hDS, hJ, hclean, hwv, hwi, hvi, hei, hinter, hc, hfc,
    hTc, hYc, hY, hDcBall, hDF, hO, hDO, hOc, hOV, hOT, hOf, hOrim, hOE, hOH,
    hforeign, hDk, hkO, hOct, hk, hki, hkS, hkY, hSfcoord, hVcoord, hTcoord,
    hEfront, hEplane⟩ := exists_section34BigonChart hh hcut hctrl hgraph hinv s hop
  obtain ⟨hfcell, -, -, -, -, -, -, hfinite, -, -⟩ := id hinv
  obtain ⟨-, -, hf₁, -, -, -, -, -, -, -, -, -, -, -⟩ := id hgraph
  have hwc : section34VertexBallImage src f₁ w ⊆ c.source :=
    subset_union_left.trans hYc
  have hDc : Dj ⊆ c.source := fun x hx =>
    hwc ((hcut.isPLCellOn_vertexBallImage hf₁ w).boundary_subset (hDS hx).1)
  have hEc : section34SplitDiskImage src f₁ e ⊆ c.source := by
    rw [hinter]
    exact inter_subset_left.trans hwc
  have hEbc := (hcut.isPLCellOn_splitDiskImage hf₁ e).boundary_subset.trans hEc
  have hfbc := (hfcell s).boundary_subset.trans hfc
  have hDSg : Dj ⊆ frontier (⋃ z, section34VertexBallImage src f₁ z) :=
    fun x hx => (hDS hx).2
  have hDB := section34Bigon_inter_faceBall_boundary hinv hB hBf hB' hB'e hBB' hD
    hDSg hJ (hclean s) hc hDc
  have hDB' := section34Bigon_inter_splitDisk_boundary hh hcut hctrl hgraph
    hBsplit hB' hB'e hD hDS hJ hc hwc
  have hEs : ∀ x ∈ (c '' section34SplitDiskImage srcBd f₁ e) ∩ k.source,
      x ∈ c '' (frontier (⋃ z, section34VertexBallImage src f₁ z) ∩ c.source) :=
    fun x hx => (hSfcoord x hx.2).mpr (hEplane x hx.2 hx.1)
  obtain ⟨Q, A, C, α, β, p, q, hQ, hDQ, -, hα, hβ, hαc, hβc,
    hpq, hAC, hp, hq, hcp, hcq, hBb, hlocal⟩ :=
    exists_section34BigonCrosscutNeighborhood hh hcut hctrl hgraph hinv s hB hB' hD
      hDB hDB' hBB' hDSg hc hfc hTc hEc hDc k hk hki hDk hSfcoord hEs
      isOpen_univ (subset_univ _)
  let S := c '' (frontier (⋃ z, section34VertexBallImage src f₁ z) ∩ c.source)
  let T := c '' section34FaceTorus (section34VertexBallImage src f₁) s
  let P := c '' fblBd s
  let E := c '' ((⋃ e', section34SplitDiskImage srcBd f₁ e') ∩ c.source)
  have hQtarget : Q ×ˢ {(0 : ℝ)} ⊆ k.target := by
    rintro ⟨z, t⟩ ⟨hz, ht⟩
    rcases ht with rfl
    exact (hlocal z hz).1
  have hEmem : ∀ x ∈ k.source,
      x ∈ E ↔ x ∈ c '' section34SplitDiskImage srcBd f₁ e := by
    intro x hx
    obtain ⟨y, hyO, hyx⟩ := hkO hx
    constructor
    · rintro ⟨z, ⟨hz, hzc⟩, hzx⟩
      have hzy : z = y := c.injOn hzc (hOc hyO) (hzx.trans hyx.symm)
      subst z
      obtain ⟨e', hye'⟩ := mem_iUnion.mp hz
      have he' : e' = e := by
        by_contra hne
        exact disjoint_left.mp (hOE e' hne) hyO
          ((hcut.isPLCellOn_splitDiskImage hf₁ e').boundary_subset hye')
      exact ⟨y, he' ▸ hye', hyx⟩
    · rintro ⟨z, hz, hzx⟩
      exact ⟨z, ⟨mem_iUnion.mpr ⟨e, hz⟩, hEbc hz⟩, hzx⟩
  have hPmodel : ∀ z ∈ Q, k.symm (z, 0) ∈ P ↔ z ∈ A := by
    intro z hz
    have hzt := (hlocal z hz).1
    have hzs := k.map_target hzt
    have hsz : k.symm (z, 0) ∈ S :=
      (hSfcoord _ hzs).mpr (by rw [k.right_inv hzt])
    have htrace : k.symm (z, 0) ∈
        c '' (fblBd s ∩ frontier (⋃ w, section34VertexBallImage src f₁ w)) ↔
        k.symm (z, 0) ∈ P := by
      constructor
      · rintro ⟨y, hy, hyz⟩
        exact ⟨y, hy.1, hyz⟩
      · rintro ⟨y, hy, hyz⟩
        obtain ⟨x, ⟨hxS, hxc⟩, hxz⟩ := hsz
        have hxy : x = y := c.injOn hxc (hfbc hy) (hxz.trans hyz.symm)
        exact ⟨y, ⟨hy, hxy ▸ hxS⟩, hyz⟩
    exact htrace.symm.trans (hlocal z hz).2.1
  have hEmodel : ∀ z ∈ Q, k.symm (z, 0) ∈ E ↔ z ∈ C := by
    intro z hz
    exact (hEmem _ (k.map_target (hlocal z hz).1)).trans (hlocal z hz).2.2
  have hEflat : ∀ z ∈ k.target, k.symm z ∈ E → z.2 = 0 := by
    intro z hz hzE
    have hflat := hEplane _ (k.map_target hz) ((hEmem _ (k.map_target hz)).mp hzE)
    rwa [k.right_inv hz] at hflat
  have hPE : P ∩ E = c '' (fblBd s ∩ ⋃ e', section34SplitDiskImage srcBd f₁ e') := by
    change (c '' fblBd s) ∩
      (c '' ((⋃ e', section34SplitDiskImage srcBd f₁ e') ∩ c.source)) = _
    rw [← c.injOn.image_inter hfbc inter_subset_right]
    congr 1
    ext x
    exact ⟨fun hx => ⟨hx.1, hx.2.1⟩, fun hx => ⟨hx.1, hx.2, hfbc hx.1⟩⟩
  have hPEfin : (P ∩ E).Finite := by
    rw [hPE]
    exact (hfinite s).image c
  obtain ⟨K, Φ, hK, hKk, hΦ, hfix, -, hΦT, hdelete, hdrop,
    G, hG, hG0, hG1, hGfix, hGK, hGT⟩ :=
    exists_chart_bigon_removal k hk hki hQ hQtarget hαc hβc hAC hpq hp hq hcp hcq
      (S := S) (Y := T) hSfcoord hTcoord hPmodel hEmodel hEflat hPEfin
  exact exists_section34BigonSlide_of_model_move hinv s hwi hvi hc hfc hTc hOc hOV hOT
    hOH hOf hOrim hforeign Φ hΦ hK (hKk.trans hkO) hfix hΦT
    G hG hG0 hG1 hGfix hGK hGT hdelete hdrop

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34BigonSlide.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34Normalization.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

section Leaves

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea] [FiniteDimensional ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
  [MetricSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂]
  {U : Set M₁} {h : M₁ → M₂} {η : M₁ → ℝ} {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {src srcBd : Section34CutLabelOf 𝒦 𝒦' → Set M₁} {H : Finset Ea → Set M₂}
  {cr : Section34VertexIndex 𝒦 𝒦' → Finset Ea} {f₁ : M₁ → M₂}

omit [FiniteDimensional ℝ Ea] in
theorem simplexBody_subset_of_mem_faces {t : Finset Ea} (ht : t ∈ 𝒦.complex.faces) :
    simplexBody 𝒦 t ⊆ U := by
  rintro _ ⟨x, hx, rfl⟩
  exact 𝒦.bijOn.mapsTo (𝒦.complex.convexHull_subset_space ht hx)

omit [FiniteDimensional ℝ Ea] in
theorem graphSkeletonSpace_subset (𝒦 : LocallyFinitePLPieceIn Ea 3 M₁ U) :
    graphSkeletonSpace 𝒦 ⊆ U := by
  simp only [graphSkeletonSpace]
  exact iUnion₂_subset fun _ ht => simplexBody_subset_of_mem_faces ht.1

omit [FiniteDimensional ℝ Ea] in
theorem nonempty_simplexRim {t : Finset Ea} (ht : 2 ≤ t.card) : (simplexRim 𝒦 t).Nonempty := by
  obtain ⟨v, hv⟩ : ∃ v, v ∈ t := Finset.card_pos.mp (by omega)
  have hne : ({v} : Finset Ea) ≠ t := by
    intro hEq
    have hcard := congrArg Finset.card hEq
    simp only [Finset.card_singleton] at hcard
    omega
  refine ⟨𝒦.map v, ?_⟩
  simp only [simplexRim, mem_iUnion₂]
  exact ⟨{v}, lt_of_le_of_ne (Finset.singleton_subset_iff.mpr hv) hne,
    ⟨v, subset_convexHull ℝ _ (by simp), rfl⟩⟩

omit [FiniteDimensional ℝ Ea] in
theorem nonempty_section34FaceTorus
    (hgraph : Section34GraphFrame U U h η H 𝒦 𝒦' src cr f₁) (s : Section34SimplexIndex 𝒦 3) :
    (section34FaceTorus (section34VertexBallImage src f₁) s).Nonempty := by
  obtain ⟨-, -, -, -, -,
    -, -, -, hrim, -,
    -, -, -, -⟩ := id hgraph
  have hcard : 2 ≤ s.1.card := by
    have hc := s.2.2
    omega
  obtain ⟨x, hx⟩ := nonempty_simplexRim (𝒦 := 𝒦) hcard
  exact ⟨h x, interior_subset (hrim s ⟨x, hx, rfl⟩)⟩

end Leaves

def Section34NormalFamilyStatement : Prop :=
  ∀ {M₁ M₂ : Type u} [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
    [MetricSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂] {U : Set M₁} {h : M₁ → M₂}
    {η : M₁ → ℝ} [Nonempty M₁] [T2Space M₁] [SecondCountableTopology M₁]
    [SecondCountableTopology M₂] [HasGroupoid M₁ (plGroupoid 3)]
    [HasGroupoid M₂ (plGroupoid 3)], IsOpen U → Topology.IsEmbedding (U.domRestrict h) →
    ContinuousOn η U → (∀ x ∈ U, 0 < η x) →
    ∃ (N : ℕ) (𝒦 𝒦' : LocallyFinitePLPieceIn (EuclideanSpace ℝ (Fin N)) 3 M₁ U)
      (src srcBd : Section34CutLabelOf 𝒦 𝒦' → Set M₁)
      (H : Finset (EuclideanSpace ℝ (Fin N)) → Set M₂)
      (cr : Section34VertexIndex 𝒦 𝒦' → Finset (EuclideanSpace ℝ (Fin N))) (f₁ : M₁ → M₂)
      (tgtV tgtVBd : Section34VertexIndex 𝒦 𝒦' → Set M₂)
      (tgtE tgtEBd : Section34EdgeIndex 𝒦 𝒦' → Set M₂)
      (fbl fblBd : Section34SimplexIndex 𝒦 3 → Set M₂),
      Section34NormalPlus U h η 𝒦 𝒦' src srcBd H cr f₁ tgtV tgtVBd tgtE tgtEBd fbl fblBd

theorem section34NormalFamily (hP0 : Section34ControlStatement.{u})
    (h351 : ControlledGraphNeighborhoodStatement.{u}) : Section34NormalFamilyStatement.{u} := by
  intro M₁ M₂ _ _ _ _ U h η _ _ _ _ _ _ hU hh hηc hηpos
  obtain ⟨N, 𝒦, H, hcm, hctrl⟩ := hP0 hU hh η hηc hηpos
  obtain ⟨𝒦', src, srcBd, cr, f₁, hcut, hgraph⟩ :=
    h351 hU hh (EuclideanSpace ℝ (Fin N)) 𝒦 hcm η H hctrl hU
      (graphSkeletonSpace_subset 𝒦) Subset.rfl η hηc hηpos
  obtain ⟨-, -, hpl, -, -,
    -, -, -, -, -,
    -, -, -, -⟩ := id hgraph
  obtain ⟨-, -, -, hcell, hbd,
    -, -, -, -, -,
    -, -, -, -, -,
    -, -, -, -, hsupT,
    -, -, hends, -, -⟩ := id hcut
  obtain ⟨hsup, -, -, -, -, -⟩ := id hctrl
  obtain ⟨fbl₀, fblBd₀, hinv₀⟩ := exists_section34FaceBalls hU hh hcut hctrl hgraph
  obtain ⟨fbl, fblBd, hinv, hnc, hnb⟩ :=
    exists_section34TerminalFaceBalls hinv₀
      (fun _ _ s hg hop => by
        obtain ⟨g', gBd', hinv', hoff, hc, hp⟩ :=
          exists_section34Compression hU hh hcut hctrl hgraph hg s hop
        exact ⟨g', gBd', hinv', hoff, section34FaceBallRank_lt_of_compression hc hp⟩)
      (fun _ _ s hg hop => by
        obtain ⟨g', gBd', hinv', hoff, hc, hp⟩ :=
          exists_section34BigonSlide hU hh hcut hctrl hgraph hg s hop
        exact ⟨g', gBd', hinv', hoff, section34FaceBallRank_lt_of_bigonSlide hc hp⟩)
  obtain ⟨hfblcell, -, hfblV, hfblfbl, -, -, -, -, -, hext⟩ := id hinv
  have htrace := section34Trace_of_noOperation hU hh hcut hgraph hinv hnc hnb
  have hsubV : ∀ w : Section34VertexIndex 𝒦 𝒦',
      src (Section34Label.vertexBall w) ⊆ section34CutNeighborhood src := by
    intro w
    simp only [section34CutNeighborhood]
    exact subset_iUnion
      (fun v : Section34VertexIndex 𝒦 𝒦' => src (Section34Label.vertexBall v)) w
  have hsubE : ∀ e : Section34EdgeIndex 𝒦 𝒦',
      src (Section34Label.splitDisk e) ⊆ section34CutNeighborhood src := by
    intro e
    obtain ⟨w, w', -, -, heq⟩ := hends e
    rw [heq]
    exact inter_subset_left.trans (hsubV w)
  have hVcell : ∀ w, IsPLCellOn 3 (section34VertexBallImage src f₁ w)
      (section34VertexBallImage srcBd f₁ w) := fun w =>
    (hcell (Section34Label.vertexBall w)).image
      (hpl.mono_of_isPLCellOn (hcell (Section34Label.vertexBall w)) (hsubV w))
  have hEcell : ∀ e, IsPLCellOn 2 (section34SplitDiskImage src f₁ e)
      (section34SplitDiskImage srcBd f₁ e) := fun e =>
    (hcell (Section34Label.splitDisk e)).image
      (hpl.mono_of_isPLCellOn (hcell (Section34Label.splitDisk e)) (hsubE e))
  have hEV : ∀ (e : Section34EdgeIndex 𝒦 𝒦') (w : Section34VertexIndex 𝒦 𝒦'),
      src (Section34Label.splitDisk e) ⊆ src (Section34Label.vertexBall w) →
        section34SplitDiskImage src f₁ e ⊆ section34VertexBallImage srcBd f₁ w := by
    intro e w hsube
    simp only [section34SplitDiskImage, section34VertexBallImage]
    refine image_mono ?_
    rw [hbd (Section34Label.vertexBall w)]
    exact subset_biUnion_of_mem (u := src)
      (show Section34Label.splitDisk e ∈
        section34Face src (Section34Label.vertexBall w) \ {Section34Label.vertexBall w} from
        ⟨hsube, by simp⟩)
  have hVV : ∀ w w' : Section34VertexIndex 𝒦 𝒦', w ≠ w' →
      section34VertexBallImage src f₁ w ∩ section34VertexBallImage src f₁ w' ⊆
        ⋃ e, section34SplitDiskImage src f₁ e := by
    intro w w' hww
    simp only [section34VertexBallImage, section34SplitDiskImage]
    rintro y ⟨⟨a, ha, rfl⟩, b, hb, hab⟩
    have hEq : b = a := hpl.injOn (hsubV w' hb) (hsubV w ha) hab
    have hb' : a ∈ src (Section34Label.vertexBall w') := hEq ▸ hb
    obtain ⟨e, he⟩ := exists_splitDisk_src_eq_inter_vertexBall hcut hww ⟨a, ha, hb'⟩
    exact mem_iUnion.mpr ⟨e, a, by rw [he]; exact ⟨ha, hb'⟩, rfl⟩
  have htetraH : ∀ t : Section34SimplexIndex 𝒦 4,
      h '' src (Section34Label.tetraBall t) ⊆ H t.1 := fun t =>
    (image_mono (hsupT t)).trans ((hsup t.1 t.2.1).trans interior_subset)
  exact ⟨N, 𝒦, 𝒦', src, srcBd, H, cr, f₁, section34VertexBallImage src f₁,
    section34VertexBallImage srcBd f₁, section34SplitDiskImage src f₁,
    section34SplitDiskImage srcBd f₁, fbl, fblBd, hcut, hctrl, hgraph, hext, htrace,
    fun _ => rfl, fun _ => rfl, hVcell, hEcell, hEV, hVV, htetraH, hfblcell, hfblV, hfblfbl,
    fun s w Dj Jd h1 h2 h3 h4 h5 h6 => hnc s ⟨w, Dj, Jd, h1, h2, h3, h4, h5, h6⟩,
    fun s w e B B' Bb Dj Jd h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 =>
      hnb s ⟨w, e, B, B', Bb, Dj, Jd, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩⟩

theorem section34NormalFamilyStatement : Section34NormalFamilyStatement.{u} :=
  section34NormalFamily section34Control controlledGraphNeighborhoodStatement

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34Normalization.lean ======
