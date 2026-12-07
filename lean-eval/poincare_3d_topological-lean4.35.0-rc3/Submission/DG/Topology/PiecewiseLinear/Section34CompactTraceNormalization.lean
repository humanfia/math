-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/PLCircleSurjectivity.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactTraceMeetsMeridians.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactMeridianReturn.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactExcessCrossings.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactTraceNormalization.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.AnnularChainRimTransfer
import Submission.DG.Topology.PiecewiseLinear.CircleParametrization
import Submission.DG.Topology.PiecewiseLinear.Section34CompactTraceLongitude
import Submission.DG.Topology.PiecewiseLinear.Section34CompactInnermostReturn
import Submission.DG.Topology.PiecewiseLinear.Section34CompactTraceLocalization
import Submission.DG.Topology.PiecewiseLinear.TorusMeridianReturn

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/PLCircleSurjectivity.lean ======
section


namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsPLSphere.surjective_of_fundamentalGroup_map_surjective
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {Q : Set E} (hQ : IsPLSphere 1 Q) {X : Type*} [TopologicalSpace X]
    (f : C(X, Q)) (x : X) (h : Function.Surjective (FundamentalGroup.map f x)) :
    Function.Surjective f := by
  obtain ⟨e⟩ := nonempty_homeomorph_loopCircle_of_isPLSphere_one hQ
  let a : Circle ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    Complex.orthonormalBasisOneI.repr.toHomeomorph.subtype fun z => by
      change z ∈ Metric.sphere (0 : ℂ) 1 ↔
        Complex.orthonormalBasisOneI.repr z ∈ Metric.sphere 0 1
      rw [mem_sphere_zero_iff_norm, mem_sphere_zero_iff_norm,
        Complex.orthonormalBasisOneI.repr.norm_map]
  exact surjective_of_fundamentalGroup_map_surjective_to_homeomorphic_circle
    (e.symm.trans ((AddCircle.homeomorphCircle one_ne_zero).trans a)) f x h

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/PLCircleSurjectivity.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactTraceMeetsMeridians.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {C V : Set E3} {K K' : Geometry.SimplicialComplex ℝ E3}
  {src srcBd : Section34CompactLabelOf K K' → Set E3} {h f₁ : E3 → E3} {ε : ℝ}
  {H : Finset E3 → Set E3} {fbl fblBd : Section34CompactSimplexIndex K 3 → Set E3}

theorem Section34CompactFaceBallInvariants.trace_circle_inter_splitDiskBoundary_nonempty
    (hinv : Section34CompactFaceBallInvariants K K' h H
      (section34CompactVertexBallImage src f₁) (section34CompactSplitDiskImage srcBd f₁)
      fbl fblBd)
    (hcut : Section34CompactCutFrame C K K' src srcBd)
    (hgraph : Section34CompactGraphFrame V h ε K K' src H f₁)
    (hnc : ∀ t, ¬ Section34CompactCompression K K'
      (section34CompactVertexBallImage srcBd f₁)
      (section34CompactSplitDiskImage src f₁) fbl fblBd t)
    (hnb : ∀ t, ¬ Section34CompactBigonSlide K K' (section34CompactVertexBallImage src f₁)
      (section34CompactVertexBallImage srcBd f₁) (section34CompactSplitDiskImage src f₁)
      (section34CompactSplitDiskImage srcBd f₁) fblBd t)
    (s : Section34CompactSimplexIndex K 3) {J : Set E3} (hJ : IsPLSphere 1 J)
    (hJT : J ⊆ fblBd s ∩ frontier (⋃ w, section34CompactVertexBallImage src f₁ w))
    (e : Section34CompactEdgeIndex K K') (he : Section34Incident e.1 s.1) :
    (J ∩ section34CompactSplitDiskImage srcBd f₁ e).Nonempty := by
  obtain ⟨M, Q, f, hf, p, hJΘ, eJ, eQ, -, hQ, -, hmarked, honto, -⟩ :=
    hinv.exists_primitive_marked_meridian_coordinates_of_no_operation
      hcut hgraph hnc hnb s hJ hJT
  let φ := (Homeomorph.Set.prod M Q).symm.trans hf.homeomorph
  let ρ := ContinuousMap.snd.comp ((φ.symm : C(_, M × Q)).comp
    (⟨inclusion hJΘ, continuous_inclusion hJΘ⟩ : C(J, _)))
  obtain ⟨a, ha⟩ := hJ.nonempty
  have hρ : Function.Surjective ρ :=
    hQ.surjective_of_fundamentalGroup_map_surjective ρ ⟨a, ha⟩ (honto ⟨a, ha⟩)
  obtain ⟨x, hx⟩ := hρ (p ⟨e, he⟩)
  refine ⟨x, x.property, ?_⟩
  rw [hmarked ⟨e, he⟩]
  let z := (⟨(x : E3), hJΘ x.property⟩ : frontier
    (section34CompactFaceTorus (section34CompactVertexBallImage src f₁) s))
  have hx' : (φ.symm z).2 = p ⟨e, he⟩ := hx
  refine ⟨((φ.symm z).1, p ⟨e, he⟩), ⟨(φ.symm z).1.property, rfl⟩, ?_⟩
  change (φ ((φ.symm z).1, p ⟨e, he⟩) : E3) = (x : E3)
  rw [← hx', Prod.mk.eta, φ.apply_symm_apply]

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactTraceMeetsMeridians.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactMeridianReturn.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {C V : Set E3} {K K' : Geometry.SimplicialComplex ℝ E3}
  {src srcBd : Section34CompactLabelOf K K' → Set E3} {h f₁ : E3 → E3} {ε : ℝ}
  {H : Finset E3 → Set E3} {fbl fblBd : Section34CompactSimplexIndex K 3 → Set E3}

theorem exists_admissible_bigon_of_returning_meridian_arc
    (hinv : Section34CompactFaceBallInvariants K K' h H
      (section34CompactVertexBallImage src f₁) (section34CompactSplitDiskImage srcBd f₁)
      fbl fblBd)
    (hcut : Section34CompactCutFrame C K K' src srcBd)
    (hgraph : Section34CompactGraphFrame V h ε K K' src H f₁)
    (hnc : ∀ t, ¬ Section34CompactCompression K K'
      (section34CompactVertexBallImage srcBd f₁)
      (section34CompactSplitDiskImage src f₁) fbl fblBd t)
    (s : Section34CompactSimplexIndex K 3)
    (e : {e : Section34CompactEdgeIndex K K' // Section34Incident e.1 s.1})
    {B : Set E3} {η : ℝ → E3} (hη : IsPLHomeomorphOn η (Icc 0 1) B)
    (hB : B ⊆ fblBd s ∩ frontier (⋃ w, section34CompactVertexBallImage src f₁ w))
    (hends : ({η 0, η 1} : Set E3) ⊆ section34CompactSplitDiskImage srcBd f₁ e.1)
    (hmeet : B ∩ (⋃ i : {i : Section34CompactEdgeIndex K K' // Section34Incident i.1 s.1},
      section34CompactSplitDiskImage srcBd f₁ i.1) = {η 0, η 1}) :
    ∃ t : Section34CompactSimplexIndex K 3,
      Section34CompactBigonSlide K K' (section34CompactVertexBallImage src f₁)
        (section34CompactVertexBallImage srcBd f₁) (section34CompactSplitDiskImage src f₁)
        (section34CompactSplitDiskImage srcBd f₁) fblBd t := by
  have hf₁ := hgraph.2.1
  have hBE : B ∩ (⋃ d, section34CompactSplitDiskImage src f₁ d) = {η 0, η 1} := by
    apply Subset.antisymm
    · rintro x ⟨hxB, hxE⟩
      obtain ⟨d, hxd⟩ := mem_iUnion.mp hxE
      have hinc : Section34Incident d.1 s.1 := by
        by_contra hd
        exact Set.disjoint_left.mp
          (hinv.disjoint_splitDiskImage_of_not_incident hcut hf₁ s d hd)
          ((hinv.1 s).boundary_subset (hB hxB).1) hxd
      have hbd : x ∈ section34CompactSplitDiskImage srcBd f₁ d := by
        by_contra hx
        exact (hB hxB).2.2 (hcut.splitDiskImage_sdiff_subset_interior hf₁ d ⟨hxd, hx⟩)
      exact hmeet.subset ⟨hxB, mem_iUnion.mpr ⟨⟨d, hinc⟩, hbd⟩⟩
    · intro x hx
      exact ⟨(pair_subset (hη.bijOn.mapsTo (by norm_num))
        (hη.bijOn.mapsTo (by norm_num))) hx,
        mem_iUnion.mpr ⟨e.1, (hcut.isPLCellOn_splitDiskImage hf₁ e.1).boundary_subset
          (hends hx)⟩⟩
  obtain ⟨w, hw⟩ := hcut.exists_vertex_boundary_of_arc_avoiding_split_disks hf₁ hη
    (fun x hx => (hB hx).2) (by
      intro d
      apply Set.disjoint_left.mpr
      rintro x ⟨hxB, hxends⟩ hxd
      exact hxends (hBE.subset ⟨hxB, mem_iUnion.mpr ⟨d, hxd⟩⟩))
  exact exists_admissible_bigon_of_returning_arc hinv hcut hgraph hnc s w e.1 hη
    (fun x hx => (hB hx).1) hw hends hBE

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactMeridianReturn.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactExcessCrossings.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {C V : Set E3} {K K' : Geometry.SimplicialComplex ℝ E3}
  {src srcBd : Section34CompactLabelOf K K' → Set E3} {h f₁ : E3 → E3} {ε : ℝ}
  {H : Finset E3 → Set E3} {fbl fblBd : Section34CompactSimplexIndex K 3 → Set E3}

theorem exists_admissible_bigon_of_excess_meridian_crossings
    (hinv : Section34CompactFaceBallInvariants K K' h H
      (section34CompactVertexBallImage src f₁) (section34CompactSplitDiskImage srcBd f₁)
      fbl fblBd)
    (hcut : Section34CompactCutFrame C K K' src srcBd)
    (hgraph : Section34CompactGraphFrame V h ε K K' src H f₁)
    (hnc : ∀ t, ¬ Section34CompactCompression K K'
      (section34CompactVertexBallImage srcBd f₁)
      (section34CompactSplitDiskImage src f₁) fbl fblBd t)
    (hnb : ∀ t, ¬ Section34CompactBigonSlide K K' (section34CompactVertexBallImage src f₁)
      (section34CompactVertexBallImage srcBd f₁) (section34CompactSplitDiskImage src f₁)
      (section34CompactSplitDiskImage srcBd f₁) fblBd t)
    (s : Section34CompactSimplexIndex K 3) {J : Set E3} (hJ : IsPLSphere 1 J)
    (hJT : J ⊆ fblBd s ∩ frontier (⋃ w, section34CompactVertexBallImage src f₁ w))
    (hmore : ∃ e : Section34CompactEdgeIndex K K', Section34Incident e.1 s.1 ∧
      (J ∩ section34CompactSplitDiskImage srcBd f₁ e).Nontrivial) :
    ∃ t : Section34CompactSimplexIndex K 3,
      Section34CompactBigonSlide K K' (section34CompactVertexBallImage src f₁)
        (section34CompactVertexBallImage srcBd f₁) (section34CompactSplitDiskImage src f₁)
        (section34CompactSplitDiskImage srcBd f₁) fblBd t := by
  have := finite_section34CompactGraphIndex hcut.2.2.1 (section34CompactGraphSkeleton K) 2
  obtain ⟨M, Q, f, hf, p, hJΘ, eJ, eQ, -, hQ, -, hmarked, honto, -⟩ :=
    hinv.exists_primitive_marked_meridian_coordinates_of_no_operation
      hcut hgraph hnc hnb s hJ hJT
  let φ := (Homeomorph.Set.prod M Q).symm.trans hf.homeomorph
  have hfiber (i : {e : Section34CompactEdgeIndex K K' // Section34Incident e.1 s.1}) :
      range (fun m : M => (φ (m, p i) : E3)) =
        section34CompactSplitDiskImage srcBd f₁ i.1 := by
    rw [hmarked i]
    ext x
    constructor
    · rintro ⟨m, rfl⟩
      exact ⟨((m : E3), (p i : E3)), ⟨m.property, rfl⟩, rfl⟩
    · rintro ⟨⟨m, q⟩, ⟨hm, hq⟩, rfl⟩
      have hq' : q = (p i : E3) := mem_singleton_iff.mp hq
      subst q
      exact ⟨⟨m, hm⟩, rfl⟩
  have hcross : ∀ i, ∀ x ∈ J ∩ range (fun m : M => (φ (m, p i) : E3)),
      HasPLCurveCrossingOnAt
        (frontier (section34CompactFaceTorus (section34CompactVertexBallImage src f₁) s))
        J (range (fun m : M => (φ (m, p i) : E3))) x := by
    intro i x hx
    rw [hfiber i] at hx ⊢
    exact hinv.curve_crossing_on_face_torus hcut hgraph.2.1 s hJ hJT i.1 hx
  have hmore' : ∃ i, (J ∩ range (fun m : M => (φ (m, p i) : E3))).Nontrivial := by
    obtain ⟨e, he, h⟩ := hmore
    exact ⟨⟨e, he⟩, by rwa [hfiber]⟩
  obtain ⟨i, B, η, hη, hBJ, hends, hmeet⟩ :=
    exists_returning_arc_of_primitive_longitude hJ hQ φ hJΘ p hcross honto hmore'
  rw [hfiber i] at hends
  simp_rw [hfiber] at hmeet
  exact exists_admissible_bigon_of_returning_meridian_arc hinv hcut hgraph hnc s i hη
    (hBJ.trans hJT) hends hmeet

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactExcessCrossings.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactTraceNormalization.lean ======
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

theorem compactTrace_of_noOperation (hcut : Section34CompactCutFrame C K K' src srcBd)
    (hgraph : Section34CompactGraphFrame V h ε K K' src H f₁)
    {fbl fblBd : Section34CompactSimplexIndex K 3 → Set (EuclideanSpace ℝ (Fin 3))}
    (hinv : Section34CompactFaceBallInvariants K K' h H
      (section34CompactVertexBallImage src f₁) (section34CompactSplitDiskImage srcBd f₁)
      fbl fblBd)
    (hnc : ∀ s, ¬ Section34CompactCompression K K' (section34CompactVertexBallImage srcBd f₁)
      (section34CompactSplitDiskImage src f₁) fbl fblBd s)
    (hnb : ∀ s, ¬ Section34CompactBigonSlide K K' (section34CompactVertexBallImage src f₁)
      (section34CompactVertexBallImage srcBd f₁) (section34CompactSplitDiskImage src f₁)
      (section34CompactSplitDiskImage srcBd f₁) fblBd s) :
    Section34CompactTrace K K' (section34CompactVertexBallImage src f₁)
      (section34CompactSplitDiskImage srcBd f₁) fblBd := by
  classical
  choose r F hr hF hdis hFN hFΘ hcarry hsurj using
    fun s => exists_positive_finite_compact_trace_circles hcut hgraph hinv s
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
  have hFT (s) (i : Fin (r s)) : F s i ⊆
      fblBd s ∩ frontier (⋃ w, section34CompactVertexBallImage src f₁ w) := by
    intro x hx
    exact (hFN s).symm.subset (mem_iUnion.mpr ⟨i, hx⟩)
  refine ⟨r, J, hr, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s i hi
    rw [hJi s i hi]
    exact hF s ⟨i, hi⟩
  · intro s i hi j hj hij
    rw [hJi s i hi, hJi s j hj]
    exact hdis s (fun h => hij (congrArg Fin.val h))
  · intro s
    exact (hFN s).trans (hU s).symm
  · intro s
    exact (hFΘ s).trans (hU s).symm
  · intro s i hi e he
    rw [hJi s i hi]
    obtain ⟨p, hp⟩ := hinv.trace_circle_inter_splitDiskBoundary_nonempty
      hcut hgraph hnc hnb s (hF s ⟨i, hi⟩) (hFT s ⟨i, hi⟩) e he
    refine ⟨p, Subset.antisymm ?_ (singleton_subset_iff.mpr hp)⟩
    intro x hx
    apply mem_singleton_iff.mpr
    by_contra hxp
    have hmore : (F s ⟨i, hi⟩ ∩ section34CompactSplitDiskImage srcBd f₁ e).Nontrivial :=
      ⟨x, hx, p, hp, hxp⟩
    obtain ⟨t, ht⟩ := exists_admissible_bigon_of_excess_meridian_crossings
      hinv hcut hgraph hnc hnb s (hF s ⟨i, hi⟩) (hFT s ⟨i, hi⟩) ⟨e, he, hmore⟩
    exact hnb t ht
  · intro s i hi hsub
    exact hinv.trace_circle_homologyMap_ne_zero_of_no_operation
      hcut hgraph hnc hnb s (by rw [hJi s i hi]; exact hF s ⟨i, hi⟩)
      (by rw [hJi s i hi]; exact hFT s ⟨i, hi⟩) hsub

end Leaves

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactTraceNormalization.lean ======
