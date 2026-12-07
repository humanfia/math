-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Comparison/Toponogov/CompletionRadialNets.lean, DifferentialGeometry/Topology/Homeomorph/Interior.lean, DifferentialGeometry/Topology/LocallyFinite/Superlevel.lean, DifferentialGeometry/Topology/Homeomorph/CylinderChain.lean, DifferentialGeometry/Topology/DenseEmbedding.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/SpatialNeckCurvatureDistance.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/SpatialNeckLocallyFinite.lean, DifferentialGeometry/Topology/Order/Iteration.lean, DifferentialGeometry/Topology/Connected/FrontierChain.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/SpatialNeckAnnulus.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/SpatialNeckSeparation.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/SpatialNeckSequence.lean, DifferentialGeometry/Topology/Compactness/ConvergentSeparators.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/NeckEndCurvatureDistance.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/SpatialNeckPacking.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/NeckEndDirections.lean, DifferentialGeometry/Geometry/Neck/FiniteEnd.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Comparison.Toponogov.PuncturedConeApproximation
import Submission.DG.Geometry.Metric.Distance.Completion
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.LocallyFinite
import Mathlib.Topology.Semicontinuity.Defs
import Mathlib.Order.Filter.Cofinite
import Mathlib.Order.Filter.AtTopBot.Tendsto
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Submission.DG.Topology.ClosedCover
import Mathlib.Topology.DenseEmbedding
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.MetricSpace.Completion
import Submission.DG.Geometry.Neck.SpatialChart
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.NeckRegionBall
import Submission.DG.Topology.MetricSpace.GeodesicSeparator
import Submission.DG.Geometry.Neck.Spatial
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Dynamics.FixedPoints.Topology
import Mathlib.Order.Iterate
import Mathlib.Topology.ContinuousMap.Algebra
import Submission.DG.Topology.Connected.Frontier
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialNeckOverlap
import Submission.DG.Topology.Manifold.GraphBand
import Submission.DG.Topology.OpenPartialHomeomorph.CollarUnion
import Submission.DG.Topology.FirstExit
import Submission.DG.Topology.Compactness.ConvergentFamily
import Submission.DG.Topology.Embedding.Frontier
import Submission.DG.Geometry.Metric.Distance.Topology
import Submission.DG.Geometry.Comparison.Toponogov.LimitingRadialAngleKernel
import Mathlib.Topology.Compactness.LocallyFinite
import Submission.DG.Geometry.Curvature.RicciRestriction
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialNeckRestriction
import Submission.DG.Geometry.Metric.CurveVariation.Restriction
import Submission.DG.Geometry.Metric.Segment
import Submission.DG.Geometry.Neck.ScalarSeparation
import Submission.DG.Geometry.Neck.SpatialTolerance
import Submission.DG.Topology.Compactness.Cocompact
import Submission.DG.Geometry.Neck.CrossSectionGraph
import Submission.DG.Topology.LocallyFinite.Frontier

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Comparison/Toponogov/CompletionRadialNets.lean ======
section


set_option autoImplicit false
noncomputable section
open Filter Set
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.Toponogov

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type u} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M]

theorem exists_radial_sphere_nets_of_totallyBounded_limiting_directions
    (g : SmoothRiemannianMetric I M)
    (hmetric : ∀ x y : M, edist x y = riemannianEDistOf g x y)
    {q : UniformSpace.Completion M} {r : ℝ} (hr : 0 < r)
    (hcompact : IsCompact (Metric.closedBall q r))
    (hcover : Metric.closedBall q r ⊆ insert q (range (fun x : M => (x : UniformSpace.Completion M))))
    (hdir : ∀ {ι : Type u} (L : ι → ℝ) (gamma : ι → C(ℝ, UniformSpace.Completion M)),
      (∀ i, 0 < L i) → (∀ i, L i < r / 3) → (∀ i, gamma i 0 = q) →
      (∀ i, ∀ s ∈ Icc 0 (L i), ∀ t ∈ Icc 0 (L i), dist (gamma i s) (gamma i t) = |s - t|) →
      ∃ K : AngleKernel ι, (∀ i j, K.angle i j = limitingRadialAngle L (fun i => gamma i) i j) ∧
        let _ := K.metricSpace
        TotallyBounded (univ : Set (Quotient K.setoid)))
    {eps : ℝ} (heps : 0 < eps) :
    ∃ d ∈ Ioo 0 (r / 3), ∃ A : Finset C(ℝ, UniformSpace.Completion M),
      (∀ gamma ∈ A, gamma 0 = q ∧
        ∀ s ∈ Icc 0 d, ∀ t ∈ Icc 0 d, dist (gamma s) (gamma t) = |s - t|) ∧
      ∀ s ∈ Ioc 0 d, ∀ x : M, dist (x : UniformSpace.Completion M) q = s →
        ∃ gamma ∈ A, dist (x : UniformSpace.Completion M) (gamma s) < eps * s := by
  classical
  let Seg := {p : ℝ × C(ℝ, UniformSpace.Completion M) |
    0 < p.1 ∧ p.1 < r / 3 ∧ p.2 0 = q ∧
      ∀ s ∈ Icc 0 p.1, ∀ t ∈ Icc 0 p.1, dist (p.2 s) (p.2 t) = |s - t|}
  let L (i : Seg) := i.val.1
  let gamma (i : Seg) := i.val.2
  have hL (i : Seg) : 0 < L i := i.property.1
  have hLr (i : Seg) : L i < r / 3 := i.property.2.1
  have hzero (i : Seg) : gamma i 0 = q := i.property.2.2.1
  have hmin (i : Seg) : ∀ s ∈ Icc 0 (L i), ∀ t ∈ Icc 0 (L i),
      dist (gamma i s) (gamma i t) = |s - t| := i.property.2.2.2
  have hrad : IsRadialFamily q L (fun i => gamma i) := by
    intro i s hs
    simpa only [hzero, sub_zero, abs_of_pos hs.1, dist_comm q] using
      hmin i s ⟨hs.1.le, hs.2⟩ 0 ⟨le_rfl, (hL i).le⟩
  obtain ⟨K, hK, htb⟩ := hdir L gamma hL hLr hzero hmin
  obtain ⟨B, d0, hd0, hBd, hB, _⟩ := exists_finset_radial_net hrad hL K hK htb heps
  let d := min d0 (r / 6)
  have hd : 0 < d := lt_min hd0 (by positivity)
  have hdr : d < r / 3 := (min_le_right _ _).trans_lt (by linarith)
  refine ⟨d, ⟨hd, hdr⟩, B.image gamma, ?_, ?_⟩
  · intro c hc
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hc
    refine ⟨hzero i, fun s hs t ht => hmin i s ?_ t ?_⟩
    · exact ⟨hs.1, hs.2.trans ((min_le_left _ _).trans (hBd i hi))⟩
    · exact ⟨ht.1, ht.2.trans ((min_le_left _ _).trans (hBd i hi))⟩
  · intro s hs x hx
    have hxr : dist (x : UniformSpace.Completion M) q < r / 3 :=
      hx ▸ hs.2.trans_lt hdr
    obtain ⟨c, hc0, hcx, hcmin⟩ := Geometry.exists_radial_segment_of_punctured_compact_ball
      g hmetric hcompact hcover x (hxr.trans (by linarith))
    let i : Seg := ⟨(dist (x : UniformSpace.Completion M) q, c),
      ⟨by change 0 < dist (x : UniformSpace.Completion M) q; rw [hx]; exact hs.1, hxr, hc0, hcmin⟩⟩
    have hsi : s ≤ L i := by change s ≤ dist (x : UniformSpace.Completion M) q; exact hx.ge
    obtain ⟨j, hj, hdist⟩ := hB s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩ i hsi
    refine ⟨gamma j, Finset.mem_image.mpr ⟨j, hj, rfl⟩, ?_⟩
    have hi : gamma i s = (x : UniformSpace.Completion M) := by
      change c s = x
      simpa only [hx] using hcx
    rwa [hi] at hdist

end DifferentialGeometry.Toponogov
end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/Toponogov/CompletionRadialNets.lean ======

-- ====== begin DifferentialGeometry/Topology/Homeomorph/Interior.lean ======
section


open Set

namespace Homeomorph

variable {N L X : Type*} [TopologicalSpace N] [TopologicalSpace L] [TopologicalSpace X]
  [PartialOrder L] {a : L} {S : Set X}

noncomputable def restrictProdIoi (E : N × Ici a ≃ₜ S)
    (hfront : frontier S = range (fun p => (E (p, ⟨a, le_rfl⟩) : X))) :
    N × Ioi a ≃ₜ interior S := by
  have hboundary (x : N × Ici a) : (E x : X) ∈ frontier S ↔ (x.2 : L) = a := by
    rw [hfront]
    constructor
    · rintro ⟨p, hp⟩
      have hx : (p, (⟨a, le_rfl⟩ : Ici a)) = x := E.injective (Subtype.ext hp)
      exact (congrArg (fun z : N × Ici a => (z.2 : L)) hx).symm
    · intro hx
      have hxeq : x = (x.1, (⟨a, le_rfl⟩ : Ici a)) := Prod.ext rfl (Subtype.ext hx)
      exact ⟨x.1, congrArg (fun z => (E z : X)) hxeq.symm⟩
  have hinterior (x : N × Ici a) : (E x : X) ∈ interior S ↔ a < (x.2 : L) := by
    have hiff : (E x : X) ∈ interior S ↔ (E x : X) ∉ frontier S := by
      rw [frontier]
      simp only [mem_sdiff, subset_closure (E x).property, true_and, not_not]
    rw [hiff, hboundary]
    exact ⟨fun hn => lt_of_le_of_ne x.2.property (Ne.symm hn), fun hp => ne_of_gt hp⟩
  let i : N × Ioi a → N × Ici a := Prod.map id (Set.inclusion Ioi_subset_Ici_self)
  have hi : Topology.IsEmbedding i :=
    Topology.IsEmbedding.id.prodMap (Topology.IsEmbedding.inclusion Ioi_subset_Ici_self)
  have hmap (x : N × Ioi a) : (E (i x) : X) ∈ interior S := (hinterior _).mpr x.2.property
  let f := Set.codRestrict (fun x => (E (i x) : X)) (interior S) hmap
  have hf : Topology.IsEmbedding f :=
    (Topology.IsEmbedding.subtypeVal.comp (E.isEmbedding.comp hi)).codRestrict _ _
  have hsurj : Function.Surjective f := by
    intro y
    let x := E.symm ⟨y, interior_subset y.property⟩
    have hxy : (E x : X) = y := congrArg Subtype.val (E.apply_symm_apply _)
    have hx : a < (x.2 : L) := (hinterior x).mp (hxy.symm ▸ y.property)
    refine ⟨(x.1, ⟨x.2, hx⟩), ?_⟩
    apply Subtype.ext
    exact hxy
  exact hf.toHomeomorphOfSurjective hsurj

@[simp]
theorem restrictProdIoi_apply_coe (E : N × Ici a ≃ₜ S)
    (hfront : frontier S = range (fun p => (E (p, ⟨a, le_rfl⟩) : X)))
    (p : N) (s : Ioi a) :
    (E.restrictProdIoi hfront (p, s) : X) = (E (p, ⟨s, s.property.le⟩) : X) := rfl

@[simp]
theorem restrictProdIoi_symm_apply (E : N × Ici a ≃ₜ S)
    (hfront : frontier S = range (fun p => (E (p, ⟨a, le_rfl⟩) : X))) (y : interior S) :
    Prod.map id (Set.inclusion Ioi_subset_Ici_self) ((E.restrictProdIoi hfront).symm y) =
      E.symm ⟨y, interior_subset y.property⟩ := by
  apply E.injective
  apply Subtype.ext
  rw [E.apply_symm_apply]
  exact (E.restrictProdIoi_apply_coe hfront _ _).symm.trans
    (congrArg Subtype.val ((E.restrictProdIoi hfront).apply_symm_apply y))

end Homeomorph
end
-- ====== end DifferentialGeometry/Topology/Homeomorph/Interior.lean ======

-- ====== begin DifferentialGeometry/Topology/LocallyFinite/Superlevel.lean ======
section


open Set Filter Topology

namespace UpperSemicontinuous

theorem locallyFinite_of_tendsto_lower_bound
    {X L ι : Type*} [TopologicalSpace X] [Preorder L] [NoMaxOrder L]
    {f : X → L} (hf : UpperSemicontinuous f) {a : ι → L}
    (ha : Tendsto a cofinite atTop) (s : ι → Set X)
    (hbound : ∀ i, ∀ x ∈ s i, a i ≤ f x) : LocallyFinite s := by
  intro x
  obtain ⟨b, hb⟩ := exists_gt (f x)
  refine ⟨{y | f y < b}, hf x b hb, ?_⟩
  apply (Filter.eventually_cofinite.mp (ha.eventually_ge_atTop b)).subset
  rintro i ⟨y, hy, hyb⟩ hi
  exact (not_lt_of_ge (hi.trans (hbound i y hy))) hyb

end UpperSemicontinuous
end
-- ====== end DifferentialGeometry/Topology/LocallyFinite/Superlevel.lean ======

-- ====== begin DifferentialGeometry/Topology/Homeomorph/CylinderChain.lean ======
section


open Set Filter
open scoped Topology

namespace DifferentialGeometry.Topology

private def cylinderStripHomeomorph (N : Type*) [TopologicalSpace N] (n : ℕ) :
    N × Icc (0 : ℝ) 1 ≃ₜ
      {x : N × Ici (0 : ℝ) | (x.2 : ℝ) ∈ Icc (n : ℝ) (n + 1)} where
  toFun x := ⟨(x.1, ⟨n + (x.2 : ℝ), add_nonneg (Nat.cast_nonneg n) x.2.property.1⟩),
    ⟨by linarith [x.2.property.1], by linarith [x.2.property.2]⟩⟩
  invFun x := (x.1.1, ⟨(x.1.2 : ℝ) - n,
    ⟨sub_nonneg.mpr x.property.1, by linarith [x.property.2]⟩⟩)
  left_inv x := by ext <;> simp
  right_inv x := by ext <;> simp
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_fst.prodMk ((continuous_const.add
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _)
  continuous_invFun := by
    exact (continuous_fst.comp continuous_subtype_val).prodMk
      (((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).sub
        continuous_const).subtype_mk _)

private theorem exists_homeomorph_iUnion_of_matching_cylinders
    {N M : Type*} [TopologicalSpace N] [TopologicalSpace M]
    (A : ℕ → Set M) (e : ∀ n, N × Icc (0 : ℝ) 1 ≃ₜ A n)
    (hclosed : ∀ n, IsClosed (A n)) (hfinite : LocallyFinite A)
    (hseam : ∀ n p, (e n (p, ⟨1, by simp⟩) : M) =
      e (n + 1) (p, ⟨0, by simp⟩))
    (hinter : ∀ n, A n ∩ A (n + 1) =
      range (fun p => (e n (p, ⟨1, by simp⟩) : M)))
    (hsep : ∀ i j, i + 1 < j → Disjoint (A i) (A j)) :
    ∃ E : N × Ici (0 : ℝ) ≃ₜ (⋃ n, A n),
      ∀ (n : ℕ) (p : N) (s : Icc (0 : ℝ) 1),
        (E (p, ⟨n + (s : ℝ), add_nonneg (Nat.cast_nonneg n) s.property.1⟩) : M) =
          e n (p, s) := by
  let S (n : ℕ) : Set (N × Ici (0 : ℝ)) :=
    {x | (x.2 : ℝ) ∈ Icc (n : ℝ) (n + 1)}
  let T (n : ℕ) : Set (⋃ n, A n) := {y | (y : M) ∈ A n}
  have hS : ⋃ n, S n = univ := by
    apply eq_univ_of_forall
    intro x
    exact mem_iUnion.mpr ⟨Nat.floor (x.2 : ℝ), Nat.floor_le x.2.property,
      (Nat.lt_floor_add_one (x.2 : ℝ)).le⟩
  have hSc (n : ℕ) : IsClosed (S n) :=
    isClosed_Icc.preimage (continuous_subtype_val.comp continuous_snd)
  have hSf : LocallyFinite S := by
    apply (continuous_subtype_val.comp continuous_snd).upperSemicontinuous.locallyFinite_of_tendsto_lower_bound
      (a := fun n : ℕ => (n : ℝ)) _ S (fun _ _ hx => hx.1)
    simpa only [Nat.cofinite_eq_atTop] using
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  have hT : ⋃ n, T n = univ := by
    apply eq_univ_of_forall
    intro y
    exact mem_iUnion.mp y.property |>.elim fun n hn => mem_iUnion.mpr ⟨n, hn⟩
  have hTc (n : ℕ) : IsClosed (T n) := (hclosed n).preimage continuous_subtype_val
  have hTf : LocallyFinite T := hfinite.preimage_continuous continuous_subtype_val
  let h (n : ℕ) : T n ≃ₜ A n :=
    Topology.IsEmbedding.subtypeVal.homeomorphOfSubsetRange
      (fun y hy => ⟨⟨y, mem_iUnion.mpr ⟨n, hy⟩⟩, rfl⟩)
  have hh (n : ℕ) (y : A n) : (((h n).symm y : T n) : (⋃ n, A n)) =
      ⟨y, mem_iUnion.mpr ⟨n, y.property⟩⟩ := by
    apply Subtype.ext
    have hc (z : T n) : ((h n) z : M) = (z.1 : M) :=
      Topology.IsEmbedding.homeomorphOfSubsetRange_apply_coe
        (f := (Subtype.val : (⋃ n, A n) → M)) Topology.IsEmbedding.subtypeVal
        (fun y hy => ⟨⟨y, mem_iUnion.mpr ⟨n, hy⟩⟩, rfl⟩) z
    exact (hc _).symm.trans (congrArg (fun z : A n => (z : M)) ((h n).apply_symm_apply y))
  let d (n : ℕ) : S n ≃ₜ T n :=
    (cylinderStripHomeomorph N n).symm.trans ((e n).trans (h n).symm)
  have hd (n : ℕ) (x : S n) : ((d n x : T n) : (⋃ n, A n)) =
      ⟨e n (x.1.1, ⟨(x.1.2 : ℝ) - n,
        ⟨sub_nonneg.mpr x.property.1, by linarith [x.property.2]⟩⟩),
        mem_iUnion.mpr ⟨n, (e n _).property⟩⟩ := hh n _
  have hforward_le (i j : ℕ) (hij : i ≤ j) (x : N × Ici (0 : ℝ))
      (hxi : x ∈ S i) (hxj : x ∈ S j) :
      (d i ⟨x, hxi⟩ : (⋃ n, A n)) = d j ⟨x, hxj⟩ := by
    rcases eq_or_lt_of_le hij with rfl | hij
    · rfl
    have hji : j ≤ i + 1 := by exact_mod_cast hxj.1.trans hxi.2
    have hjeq : j = i + 1 := by omega
    subst j
    have hx : (x.2 : ℝ) = i + 1 := by
      have hj := hxj.1
      simp only [Nat.cast_add, Nat.cast_one] at hj
      exact le_antisymm hxi.2 hj
    apply Subtype.ext
    rw [hd, hd]
    change (e i (x.1, _) : M) = e (i + 1) (x.1, _)
    have hi : (x.2 : ℝ) - i = 1 := by rw [hx]; ring
    have hj : (x.2 : ℝ) - (i + 1 : ℕ) = 0 := by simp [hx]
    simpa only [hi, hj] using hseam i x.1
  have hforward (i j : ℕ) (x : N × Ici (0 : ℝ)) (hxi : x ∈ S i) (hxj : x ∈ S j) :
      (d i ⟨x, hxi⟩ : (⋃ n, A n)) = d j ⟨x, hxj⟩ := by
    rcases le_total i j with hij | hji
    · exact hforward_le i j hij x hxi hxj
    · exact (hforward_le j i hji x hxj hxi).symm
  have hbackward_le (i j : ℕ) (hij : i ≤ j) (y : (⋃ n, A n))
      (hyi : y ∈ T i) (hyj : y ∈ T j) :
      ((d i).symm ⟨y, hyi⟩ : N × Ici (0 : ℝ)) = (d j).symm ⟨y, hyj⟩ := by
    rcases eq_or_lt_of_le hij with rfl | hij
    · rfl
    have hji : j ≤ i + 1 := by
      by_contra hh'
      exact Set.disjoint_left.mp (hsep i j (by omega)) hyi hyj
    have hjeq : j = i + 1 := by omega
    subst j
    obtain ⟨p, hp⟩ := mem_range.mp ((hinter i) ▸ (show (y : M) ∈ A i ∩ A (i + 1) from ⟨hyi, hyj⟩))
    have hpi : (h i) ⟨y, hyi⟩ = e i (p, ⟨1, by simp⟩) := Subtype.ext hp.symm
    have hpj : (h (i + 1)) ⟨y, hyj⟩ = e (i + 1) (p, ⟨0, by simp⟩) :=
      Subtype.ext (hp.symm.trans (hseam i p))
    change (cylinderStripHomeomorph N i ((e i).symm ((h i) ⟨y, hyi⟩)) :
      N × Ici (0 : ℝ)) =
        (cylinderStripHomeomorph N (i + 1) ((e (i + 1)).symm ((h (i + 1)) ⟨y, hyj⟩)) :
          N × Ici (0 : ℝ))
    rw [hpi, hpj, Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply]
    ext <;> simp [cylinderStripHomeomorph]
  have hbackward (i j : ℕ) (y : (⋃ n, A n)) (hyi : y ∈ T i) (hyj : y ∈ T j) :
      ((d i).symm ⟨y, hyi⟩ : N × Ici (0 : ℝ)) = (d j).symm ⟨y, hyj⟩ := by
    rcases le_total i j with hij | hji
    · exact hbackward_le i j hij y hyi hyj
    · exact (hbackward_le j i hji y hyj hyi).symm
  refine ⟨Homeomorph.liftClosedCover S T d hforward hbackward hS hSc hSf hT hTc hTf, ?_⟩
  intro n p s
  let hx := (cylinderStripHomeomorph N n) (p, s)
  have heq := Homeomorph.liftClosedCover_coe (e := d) (he := hforward) (he' := hbackward)
    (hS := hS) (hSc := hSc) (hSf := hSf) (hT := hT) (hTc := hTc) (hTf := hTf) hx
  have hdeq := hh n (e n (p, s))
  have hd' : (d n hx : (⋃ n, A n)) =
      ⟨e n (p, s), mem_iUnion.mpr ⟨n, (e n (p, s)).property⟩⟩ := by
    simpa only [d, hx, Homeomorph.trans_apply, Homeomorph.symm_apply_apply] using hdeq
  exact congrArg Subtype.val (heq.trans hd')

theorem exists_homeomorph_iUnion_of_cylinder_chain
    {N M : Type*} [TopologicalSpace N] [TopologicalSpace M]
    (A : ℕ → Set M) (e : ∀ n, N × Icc (0 : ℝ) 1 ≃ₜ A n)
    (eta : ℕ → N ≃ₜ N) (hclosed : ∀ n, IsClosed (A n)) (hfinite : LocallyFinite A)
    (hseam : ∀ n p, (e n (p, ⟨1, by simp⟩) : M) =
      e (n + 1) (eta n p, ⟨0, by simp⟩))
    (hinter : ∀ n, A n ∩ A (n + 1) =
      range (fun p => (e n (p, ⟨1, by simp⟩) : M)))
    (hsep : ∀ i j, i + 1 < j → Disjoint (A i) (A j)) :
    ∃ E : N × Ici (0 : ℝ) ≃ₜ (⋃ n, A n), ∃ theta : ℕ → N ≃ₜ N,
      theta 0 = Homeomorph.refl N ∧ (∀ n, theta (n + 1) = (theta n).trans (eta n)) ∧
      ∀ (n : ℕ) (p : N) (s : Icc (0 : ℝ) 1),
        (E (p, ⟨n + (s : ℝ), add_nonneg (Nat.cast_nonneg n) s.property.1⟩) : M) =
          e n (theta n p, s) := by
  let theta : ℕ → N ≃ₜ N := Nat.rec (Homeomorph.refl N) (fun n z => z.trans (eta n))
  let e' (n : ℕ) : N × Icc (0 : ℝ) 1 ≃ₜ A n :=
    ((theta n).prodCongr (Homeomorph.refl _)).trans (e n)
  have hseam' (n : ℕ) (p : N) : (e' n (p, ⟨1, by simp⟩) : M) =
      e' (n + 1) (p, ⟨0, by simp⟩) := hseam n (theta n p)
  have hinter' (n : ℕ) : A n ∩ A (n + 1) =
      range (fun p => (e' n (p, ⟨1, by simp⟩) : M)) := by
    rw [hinter]
    ext y
    constructor
    · rintro ⟨p, hp⟩
      obtain ⟨q, rfl⟩ := (theta n).surjective p
      exact ⟨q, hp⟩
    · rintro ⟨p, hp⟩
      exact ⟨theta n p, hp⟩
  obtain ⟨E, hE⟩ := exists_homeomorph_iUnion_of_matching_cylinders
    A e' hclosed hfinite hseam' hinter' hsep
  exact ⟨E, theta, rfl, fun _ => rfl, hE⟩

end DifferentialGeometry.Topology
end
-- ====== end DifferentialGeometry/Topology/Homeomorph/CylinderChain.lean ======

-- ====== begin DifferentialGeometry/Topology/DenseEmbedding.lean ======
section


set_option autoImplicit false
open Set Filter Topology
open scoped Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [WeaklyLocallyCompactSpace X] [T2Space Y] {f : X → Y}

theorem IsDenseInducing.isOpen_range (hf : IsDenseInducing f) : IsOpen (range f) := by
  rw [isOpen_iff_mem_nhds]
  rintro y ⟨x, rfl⟩
  obtain ⟨K, hK, hxK⟩ := exists_compact_mem_nhds x
  have h := hf.closure_image_mem_nhds hxK
  rw [(hK.image hf.continuous).isClosed.closure_eq] at h
  exact mem_of_superset h (image_subset_range _ _)

theorem IsDenseEmbedding.isOpenEmbedding (hf : IsDenseEmbedding f) : IsOpenEmbedding f :=
  ⟨hf.isEmbedding, hf.isDenseInducing.isOpen_range⟩
end
-- ====== end DifferentialGeometry/Topology/DenseEmbedding.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/SpatialNeckCurvatureDistance.lean ======
section


set_option autoImplicit false
noncomputable section
open Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

variable {M : Type*} [MetricSpace M] [ChartedSpace ThreeSpace M] [IsManifold I3 ∞ M]
  {g : SmoothRiemannianMetric I3 M} {eps : ℝ} {x : M}

theorem SpatialNeck.scalar_distance_lower_bound (nk : SpatialNeck g eps x)
    (hsmall : eps ≤ 1 / 4323) (q : UniformSpace.Completion M)
    {c : ℝ}
    (hquant : c ^ 2 ≤ metricScalarAt g x * dist q (x : UniformSpace.Completion M) ^ 2)
    {y : M} (hy : y ∈ nk.map '' (univ ×ˢ Ioo (-eps⁻¹) eps⁻¹))
    (hnear : dist x y ≤ c / (2 * Real.sqrt (metricScalarAt g x))) :
    (1 - 4323 * eps) * c ^ 2 / 4 ≤
      metricScalarAt g y * dist q (y : UniformSpace.Completion M) ^ 2 := by
  have hc : 0 ≤ c := by
    have h := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2)
      (Real.sqrt_pos.mpr nk.Q_pos))).mp (dist_nonneg.trans hnear)
    simpa only [zero_mul] using h
  have hroot : c ≤ Real.sqrt (metricScalarAt g x) * dist q (x : UniformSpace.Completion M) := by
    apply (sq_le_sq₀ hc (mul_nonneg (Real.sqrt_nonneg _) dist_nonneg)).mp
    rw [mul_pow, Real.sq_sqrt nk.Q_pos.le]
    exact hquant
  have hnear' : dist x y ≤ dist q (x : UniformSpace.Completion M) / 2 := by
    apply hnear.trans
    apply (div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) (Real.sqrt_pos.mpr nk.Q_pos))).mpr
    linarith only [hroot]
  have htriangle := dist_triangle q (y : UniformSpace.Completion M) (x : UniformSpace.Completion M)
  rw [UniformSpace.Completion.dist_eq, dist_comm y x] at htriangle
  have hdist : dist q (x : UniformSpace.Completion M) / 2 ≤
      dist q (y : UniformSpace.Completion M) := by linarith only [htriangle, hnear']
  have hfactor : 0 ≤ 1 - 4323 * eps := by linarith only [hsmall]
  have hlow := (nk.scalar_bounds_on_image_window hy).1
  have hnonneg : 0 ≤ metricScalarAt g y :=
    (mul_nonneg hfactor nk.Q_pos.le).trans hlow
  calc
    (1 - 4323 * eps) * c ^ 2 / 4 ≤
        ((1 - 4323 * eps) * metricScalarAt g x) *
          (dist q (x : UniformSpace.Completion M) / 2) ^ 2 := by
      nlinarith only [mul_le_mul_of_nonneg_left hquant hfactor]
    _ ≤ metricScalarAt g y * dist q (y : UniformSpace.Completion M) ^ 2 :=
      mul_le_mul hlow (pow_le_pow_left₀ (div_nonneg dist_nonneg (by norm_num)) hdist 2)
        (sq_nonneg _) hnonneg

theorem SpatialNeck.central_sphere_dist_lt_endpoint_sum (nk : SpatialNeck g eps x)
    (hmetric : ∀ y z : M, edist y z = riemannianEDistOf g y z)
    (q : UniformSpace.Completion M)
    (hquant : 196 < metricScalarAt g x * dist q (x : UniformSpace.Completion M) ^ 2)
    {y z : M} (hy : y ∈ nk.map '' (univ ×ˢ {(0 : ℝ)}))
    (hz : z ∈ nk.map '' (univ ×ˢ {(0 : ℝ)})) :
    dist (y : UniformSpace.Completion M) (z : UniformSpace.Completion M) <
      dist (y : UniformSpace.Completion M) q + dist q (z : UniformSpace.Completion M) := by
  have hQ := Real.sqrt_pos.mpr nk.Q_pos
  have hroot : 14 < Real.sqrt (metricScalarAt g x) * dist q (x : UniformSpace.Completion M) := by
    apply (sq_lt_sq₀ (by norm_num) (mul_nonneg hQ.le dist_nonneg)).mp
    rw [mul_pow, Real.sq_sqrt nk.Q_pos.le]
    norm_num only [show (14 : ℝ) ^ 2 = 196 by norm_num]
    exact hquant
  have hfar : 2 * (7 / Real.sqrt (metricScalarAt g x)) < dist (x : UniformSpace.Completion M) q := by
    rw [dist_comm, ← mul_div_assoc]
    apply (div_lt_iff₀ hQ).mpr
    linarith only [hroot]
  have hball (w : M) (hw : w ∈ nk.map '' (univ ×ˢ {(0 : ℝ)})) :
      (w : UniformSpace.Completion M) ∈ Metric.closedBall (x : UniformSpace.Completion M)
        (7 / Real.sqrt (metricScalarAt g x)) := by
    have hb := nk.central_sphere_subset_closedBall hw
    change riemannianEDistOf g x w ≤ ENNReal.ofReal (7 / Real.sqrt (metricScalarAt g x)) at hb
    rw [← hmetric, edist_dist] at hb
    rw [Metric.mem_closedBall, UniformSpace.Completion.dist_eq, dist_comm]
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hb
  exact Metric.dist_lt_dist_add_dist_of_mem_closedBall (hball y hy) (hball z hz) hfar


theorem SpatialNeck.exists_distinct_central_sphere_points_same_radius
    (nk : SpatialNeck g eps x) (q : UniformSpace.Completion M) :
    ∃ y z : M, y ∈ nk.map '' (univ ×ˢ {(0 : ℝ)}) ∧
      z ∈ nk.map '' (univ ×ˢ {(0 : ℝ)}) ∧ y ≠ z ∧
        dist (y : UniformSpace.Completion M) q = dist (z : UniformSpace.Completion M) q := by
  let _ : ConnectedSpace (Sphere 2) := isConnected_iff_connectedSpace.mp
    (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank
      (by simp [ThreeSpace] : 1 < Module.finrank ℝ ThreeSpace)) (0 : ThreeSpace)
      (by norm_num : (0 : ℝ) ≤ 1))
  have hsource (p : Sphere 2) : (p, (0 : ℝ)) ∈ nk.map.source :=
    nk.domain ⟨mem_univ _, neg_lt_zero.mpr (inv_pos.mpr nk.eps_pos), inv_pos.mpr nk.eps_pos⟩
  let f : Sphere 2 → ℝ := fun p => dist (nk.map (p, 0) : UniformSpace.Completion M) q
  have hmap : Continuous (fun p : Sphere 2 => nk.map (p, (0 : ℝ))) :=
    nk.map.contMDiffOn_toFun.continuousOn.comp_continuous
      (continuous_id.prodMk continuous_const) hsource
  have hf : Continuous f := ((UniformSpace.Completion.continuous_coe M).comp hmap).dist continuous_const
  have hneg : Continuous (fun p : Sphere 2 => -p) := continuous_neg
  have hex : ∃ p : Sphere 2, f p = f (-p) := by
    let p : Sphere 2 := Classical.arbitrary _
    rcases le_total (f p) (f (-p)) with hp | hp
    · exact intermediate_value_univ₂ (a := p) (b := -p) hf (hf.comp hneg) hp (by simpa using hp)
    · exact intermediate_value_univ₂ (a := -p) (b := p) hf (hf.comp hneg) (by simpa using hp) hp
  obtain ⟨p, hp⟩ := hex
  refine ⟨nk.map (p, 0), nk.map (-p, 0), ⟨(p, 0), ⟨mem_univ _, rfl⟩, rfl⟩,
    ⟨(-p, 0), ⟨mem_univ _, rfl⟩, rfl⟩, ?_, hp⟩
  intro heq
  have hpair := nk.map.toPartialEquiv.injOn (hsource p) (hsource (-p)) heq
  have hvec : (p : ThreeSpace) = -(p : ThreeSpace) := congrArg (fun z : Cylinder => (z.1 : ThreeSpace)) hpair
  have hz : (p : ThreeSpace) = 0 := by
    have hh : (2 : ℝ) • (p : ThreeSpace) = 0 := by
      rw [two_smul]
      calc (p : ThreeSpace) + p = -(p : ThreeSpace) + p := congrArg (fun v : ThreeSpace => v + p) hvec
        _ = 0 := neg_add_cancel _
    exact (smul_eq_zero.mp hh).resolve_left (by norm_num)
  have hnorm : ‖(p : ThreeSpace)‖ = 1 := by simpa only [mem_sphere_zero_iff_norm] using p.property
  rw [hz, norm_zero] at hnorm
  norm_num at hnorm


end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/SpatialNeckCurvatureDistance.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/SpatialNeckLocallyFinite.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold I3 ∞ M] [T2Space M] {g : SmoothRiemannianMetric I3 M}

theorem SpatialNeck.locallyFinite_of_scalar_tendsto_atTop
    {ι : Type*} {eps : ι → ℝ} {x : ι → M}
    (nk : ∀ i, SpatialNeck g (eps i) (x i))
    {eta : ℝ} (hsmall : eta < 1 / 4323) (heps : ∀ i, eps i ≤ eta)
    (hscalar : Tendsto (fun i => metricScalarAt g (x i)) cofinite atTop) :
    LocallyFinite (fun i => (nk i).map '' (univ ×ˢ Ioo (-(eps i)⁻¹) (eps i)⁻¹)) := by
  have hc : 0 < 1 - 4323 * eta := by linarith
  apply (metricScalar_smooth g).continuous.upperSemicontinuous.locallyFinite_of_tendsto_lower_bound
    (hscalar.const_mul_atTop hc)
  rintro i z ⟨p, hp, rfl⟩
  have hratio := (abs_le.mp ((nk i).abs_scalar_ratio_sub_one_le hp)).1
  have hlow : 1 - 4323 * eta ≤
      metricScalarAt g ((nk i).map p) / metricScalarAt g (x i) := by
    linarith [heps i]
  exact (le_div_iff₀ (nk i).Q_pos).mp hlow

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/SpatialNeckLocallyFinite.lean ======

-- ====== begin DifferentialGeometry/Topology/Order/Iteration.lean ======
section


set_option autoImplicit false
open Set Filter Function
open scoped Topology

namespace DifferentialGeometry.Topology

variable {α : Type*} [ConditionallyCompleteLinearOrder α] [TopologicalSpace α]
  [OrderTopology α] {a b : α} {f : α → α}

theorem tendsto_iterate_of_lt_on_Ico (hab : a < b)
    (hcont : ContinuousOn f (Ico a b))
    (hincr : ∀ x ∈ Ico a b, x < f x)
    (hbound : ∀ x ∈ Ico a b, f x < b) :
    Tendsto (fun n : ℕ => f^[n] a) atTop (𝓝 b) := by
  have hmem (n : ℕ) : f^[n] a ∈ Ico a b := by
    induction n with
    | zero => exact ⟨le_rfl, hab⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨ih.1.trans (hincr _ ih).le, hbound _ ih⟩
  have hmono : StrictMono (fun n : ℕ => f^[n] a) := by
    apply strictMono_nat_of_lt_succ
    intro n
    rw [Function.iterate_succ_apply']
    exact hincr _ (hmem n)
  have hbdd : BddAbove (range fun n : ℕ => f^[n] a) :=
    ⟨b, fun _ ⟨n, hn⟩ => hn ▸ (hmem n).2.le⟩
  let c := ⨆ n : ℕ, f^[n] a
  have hc : Tendsto (fun n : ℕ => f^[n] a) atTop (𝓝 c) :=
    tendsto_atTop_ciSup hmono.monotone hbdd
  have hcb : c ≤ b := ciSup_le (fun n => (hmem n).2.le)
  have hac : a < c := by
    have hh := (hincr a ⟨le_rfl, hab⟩).trans_le (le_ciSup hbdd 1)
    simpa using hh
  have heq : c = b := by
    by_contra hne
    have hlt : c < b := lt_of_le_of_ne hcb hne
    have hfixed := isFixedPt_of_tendsto_iterate hc
      ((hcont c ⟨hac.le, hlt⟩).continuousAt (Ico_mem_nhds hac hlt))
    exact (ne_of_lt (hincr c ⟨hac.le, hlt⟩)) hfixed.symm
  rwa [heq] at hc

variable [AddCommGroup α] [IsOrderedAddMonoid α] [ContinuousAdd α]

theorem exists_strictMono_sequence_of_pos_continuous_step
    (hab : a < b) (d : C(Ico a b, α))
    (hd : ∀ t, 0 < d t) (hfit : ∀ t : Ico a b, (t : α) + d t < b) :
    ∃ s : ℕ → Ico a b,
      (s 0 : α) = a ∧ StrictMono (fun n => (s n : α)) ∧
      Tendsto (fun n => (s n : α)) atTop (𝓝 b) ∧
      ∀ n, (s (n + 1) : α) = (s n : α) + d (s n) := by
  classical
  let f : α → α := fun x => if hx : x ∈ Ico a b then x + d ⟨x, hx⟩ else x
  have hf (x : Ico a b) : f x = (x : α) + d x := by simp only [f, dite_eq_left x.property]
  have hcont : ContinuousOn f (Ico a b) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.add d.continuous).congr (fun x => (hf x).symm)
  have hinc (x : α) (hx : x ∈ Ico a b) : x < f x := by
    rw [hf ⟨x, hx⟩]
    exact lt_add_of_pos_right x (hd ⟨x, hx⟩)
  have hb (x : α) (hx : x ∈ Ico a b) : f x < b := by
    rw [hf ⟨x, hx⟩]
    exact hfit ⟨x, hx⟩
  have hmap : MapsTo f (Ico a b) (Ico a b) :=
    fun x hx => ⟨hx.1.trans (hinc x hx).le, hb x hx⟩
  let s : ℕ → Ico a b := fun n => ⟨f^[n] a, hmap.iterate n ⟨le_rfl, hab⟩⟩
  refine ⟨s, rfl, ?_, tendsto_iterate_of_lt_on_Ico hab hcont hinc hb, ?_⟩
  · apply strictMono_nat_of_lt_succ
    intro n
    exact (hinc _ (s n).property).trans_eq (Function.iterate_succ_apply' f n a).symm
  · intro n
    exact (Function.iterate_succ_apply' f n a).trans (hf (s n))

end DifferentialGeometry.Topology
end
-- ====== end DifferentialGeometry/Topology/Order/Iteration.lean ======

-- ====== begin DifferentialGeometry/Topology/Connected/FrontierChain.lean ======
section


open Set

namespace DifferentialGeometry.Topology

theorem pairwise_disjoint_interiors_of_frontier_chain
    {X : Type*} [TopologicalSpace X] (A S : ℕ → Set X)
    (hreg : ∀ n, closure (interior (A n)) = A n)
    (hconn : ∀ n, IsPreconnected (interior (A n)))
    (hfront : ∀ n, frontier (A n) = S n ∪ S (n + 1))
    (hne : ∀ n, (S n).Nonempty) (hS : Pairwise (fun i j => Disjoint (S i) (S j)))
    (hsep : ∀ i j, i + 1 < j → Disjoint (A i) (A j)) :
    Pairwise (fun i j => Disjoint (interior (A (i + 1))) (interior (A (j + 1)))) := by
  have hclosed (n : ℕ) : IsClosed (A n) := hreg n ▸ isClosed_closure
  have hleft (n : ℕ) : S n ⊆ A n := by
    apply Subset.trans _ (hclosed n).frontier_subset
    rw [hfront]
    exact subset_union_left
  have hright (n : ℕ) : S (n + 1) ⊆ A n := by
    apply Subset.trans _ (hclosed n).frontier_subset
    rw [hfront]
    exact subset_union_right
  have hadj (n : ℕ) : Disjoint (interior (A (n + 1))) (interior (A (n + 2))) := by
    have hAB : Disjoint (interior (A (n + 1))) (frontier (A (n + 2))) := by
      rw [hfront, disjoint_union_right]
      constructor
      · apply disjoint_interior_frontier.mono_right
        rw [hfront]
        exact subset_union_right
      · exact (hsep (n + 1) (n + 2 + 1) (by omega)).mono interior_subset (hleft _)
    have hBA : Disjoint (interior (A (n + 2))) (frontier (A (n + 1))) := by
      rw [hfront, disjoint_union_right]
      constructor
      · exact (hsep n (n + 2) (by omega)).symm.mono interior_subset (hright _)
      · apply disjoint_interior_frontier.mono_right
        rw [hfront]
        exact subset_union_left
    by_contra h
    have heq := eq_of_closure_interior_eq_of_disjoint_interior_frontier
      (hreg (n + 1)) (hreg (n + 2)) (hconn (n + 1)) (hconn (n + 2))
      hAB hBA (Set.not_disjoint_iff.mp h)
    obtain ⟨x, hx⟩ := hne (n + 1)
    have hxfront : x ∈ frontier (A (n + 1)) := by
      rw [hfront]
      exact Or.inl hx
    rw [heq, hfront] at hxfront
    rcases hxfront with hx' | hx'
    · exact Set.disjoint_left.mp (hS (by omega : n + 1 ≠ n + 2)) hx hx'
    · exact Set.disjoint_left.mp (hS (by omega : n + 1 ≠ n + 2 + 1)) hx hx'
  have hlt (i j : ℕ) (hij : i < j) :
      Disjoint (interior (A (i + 1))) (interior (A (j + 1))) := by
    by_cases h : j = i + 1
    · subst j
      simpa only [Nat.add_assoc] using hadj i
    · exact (hsep (i + 1) (j + 1) (by omega)).mono interior_subset interior_subset
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact hlt i j h
  · exact (hlt j i h).symm

theorem inter_succ_eq_of_frontier_chain
    {X : Type*} [TopologicalSpace X] (A S : ℕ → Set X)
    (hreg : ∀ n, closure (interior (A n)) = A n)
    (hconn : ∀ n, IsPreconnected (interior (A n)))
    (hfront : ∀ n, frontier (A n) = S n ∪ S (n + 1))
    (hne : ∀ n, (S n).Nonempty) (hS : Pairwise (fun i j => Disjoint (S i) (S j)))
    (hsep : ∀ i j, i + 1 < j → Disjoint (A i) (A j)) :
    ∀ n, A (n + 1) ∩ A (n + 2) = S (n + 2) := by
  have hd := pairwise_disjoint_interiors_of_frontier_chain A S hreg hconn hfront hne hS hsep
  intro n
  have hdn : Disjoint (interior (A (n + 1))) (interior (A (n + 2))) := by
    simpa only [Nat.add_assoc] using hd (by omega : n ≠ n + 1)
  have hleft := hdn.closure_right isOpen_interior
  rw [hreg] at hleft
  have hright := hdn.closure_left isOpen_interior
  rw [hreg] at hright
  have hclosed (n : ℕ) : IsClosed (A n) := hreg n ▸ isClosed_closure
  ext x
  constructor
  · rintro ⟨hx, hx'⟩
    have hf : x ∈ frontier (A (n + 1)) :=
      ⟨subset_closure hx, fun hi => Set.disjoint_left.mp hleft hi hx'⟩
    have hf' : x ∈ frontier (A (n + 2)) :=
      ⟨subset_closure hx', fun hi => Set.disjoint_left.mp hright hx hi⟩
    rw [hfront] at hf hf'
    rcases hf with hf | hf
    · rcases hf' with hf' | hf'
      · exact hf'
      · exact False.elim (Set.disjoint_left.mp (hS (by omega : n + 1 ≠ n + 2 + 1)) hf hf')
    · simpa only [Nat.add_assoc] using hf
  · intro hx
    constructor
    · apply (hclosed (n + 1)).frontier_subset
      rw [hfront]
      exact Or.inr (by simpa only [Nat.add_assoc] using hx)
    · apply (hclosed (n + 2)).frontier_subset
      rw [hfront]
      exact Or.inl hx

end DifferentialGeometry.Topology
end
-- ====== end DifferentialGeometry/Topology/Connected/FrontierChain.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/SpatialNeckAnnulus.lean ======
section


set_option autoImplicit false
noncomputable section
open Set
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold I3 ∞ M]

theorem SpatialNeck.image_graphBand_subset_closedBalls
    {g : SmoothRiemannianMetric I3 M} {eps₀ eps₁ r : ℝ} {x y : M}
    (nk₀ : SpatialNeck g eps₀ x) (nk₁ : SpatialNeck g eps₁ y)
    (eta : Sphere 2 → Sphere 2) (height : Sphere 2 → ℝ)
    (hfit : r < eps₀⁻¹) (hheight : ∀ p, |height p| ≤ r)
    (hgraph : ∀ p, nk₀.map (p, height p) = nk₁.map (eta p, 0)) :
    nk₀.map '' {z : Cylinder | z.2 ∈ uIcc 0 (height z.1)} ⊆
      riemannianClosedBallOf g x
        ((r + 6) * Real.sqrt (1 + eps₀) / Real.sqrt (metricScalarAt g x)) ∩
      riemannianClosedBallOf g y
        (r * Real.sqrt (1 + eps₀) / Real.sqrt (metricScalarAt g x) +
          7 / Real.sqrt (metricScalarAt g y)) := by
  have hr : 0 ≤ r := (abs_nonneg (height nk₀.center)).trans (hheight nk₀.center)
  have hmem (z : ℝ) (hz : z ∈ Icc (-r) r) : z ∈ Ioo (-eps₀⁻¹) eps₀⁻¹ :=
    ⟨by linarith [hz.1], by linarith [hz.2]⟩
  rintro z ⟨⟨p, u⟩, hu, rfl⟩
  change u ∈ uIcc 0 (height p) at hu
  have hp : height p ∈ Icc (-r) r := abs_le.mp (hheight p)
  have hur : u ∈ Icc (-r) r := uIcc_subset_Icc ⟨by linarith, hr⟩ hp hu
  refine ⟨nk₀.image_slab_subset_closedBall hr hfit ⟨(p, u), ⟨mem_univ _, hur⟩, rfl⟩, ?_⟩
  have hgap : |height p - u| ≤ r := by
    rcases le_total 0 (height p) with hh | hh
    · rw [uIcc_of_le hh] at hu
      rw [abs_of_nonneg (sub_nonneg.mpr hu.2)]
      linarith [hp.2, hu.1]
    · rw [uIcc_of_ge hh] at hu
      rw [abs_of_nonpos (sub_nonpos.mpr hu.1)]
      linarith [hp.1, hu.2]
  have haxis := (nk₀.edist_same_fiber_le p (hmem _ hp) (hmem _ hur)).trans
    (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hgap (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)))
  have hcentral : riemannianEDistOf g y (nk₀.map (p, height p)) ≤
      ENNReal.ofReal (7 / Real.sqrt (metricScalarAt g y)) := by
    rw [hgraph]
    exact nk₁.central_sphere_subset_closedBall ⟨(eta p, 0), ⟨mem_univ _, rfl⟩, rfl⟩
  have hh := (riemannianEDistOf_triangle g y (nk₀.map (p, height p)) (nk₀.map (p, u))).trans
    (add_le_add hcentral haxis)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)] at hh
  change riemannianEDistOf g y (nk₀.map (p, u)) ≤ _
  simpa only [mul_comm, add_comm] using hh

variable [T2Space M] {g : SmoothRiemannianMetric I3 M} {eps : ℝ} {x y : M}

theorem SpatialNeck.exists_annulus_in_nearby_neck
    (nk₀ : SpatialNeck g eps x) (nk₁ : SpatialNeck g eps y)
    (hsmall : eps < 1 / 1000000)
    (hy : y ∈ nk₀.map '' (univ ×ˢ Icc (-(eps⁻¹ / 10)) (eps⁻¹ / 10)))
    (hdisjoint : Disjoint (nk₀.map '' (univ ×ˢ ({0} : Set ℝ)))
      (nk₁.map '' (univ ×ˢ ({0} : Set ℝ)))) :
    ∃ eta : Sphere 2 ≃ₘ⟮I2, I2⟯ Sphere 2,
      ∃ Ψ : PartialDiffeomorph IC I3 Cylinder M ∞,
        (univ ×ˢ Icc (0 : ℝ) 1 ⊆ Ψ.source) ∧
        (∀ p, Ψ (p, 0) = nk₀.map (p, 0)) ∧
        (∀ p, Ψ (p, 1) = nk₁.map (eta p, 0)) ∧
        IsCompact (Ψ '' (univ ×ˢ Icc (0 : ℝ) 1)) ∧
        (frontier (Ψ '' (univ ×ˢ Icc (0 : ℝ) 1)) =
          nk₀.map '' (univ ×ˢ ({0} : Set ℝ)) ∪
            nk₁.map '' (univ ×ˢ ({0} : Set ℝ))) ∧
        Ψ '' (univ ×ˢ Icc (0 : ℝ) 1) ⊆
          nk₀.map '' (univ ×ˢ Ioo (-eps⁻¹) eps⁻¹) ∧
        ∃ height : Sphere 2 → ℝ, ContMDiff I2 𝓘(ℝ, ℝ) ∞ height ∧
          (∀ p, height p ∈ Ioo (-eps⁻¹) eps⁻¹) ∧
          ∀ z, Ψ z = nk₀.map (z.1, height z.1 * z.2) := by
  have hi : 0 < eps⁻¹ := inv_pos.mpr nk₀.eps_pos
  obtain ⟨eta, height, hheight, hmem, hgraph⟩ :=
    nk₀.exists_graph_in_nearby_neck nk₁ hsmall hy
      (by constructor <;> linarith : (0 : ℝ) ∈ Icc (-(eps⁻¹ / 10)) (eps⁻¹ / 10))
  have hne (p : Sphere 2) : (0 : ℝ) ≠ height p := by
    intro hp
    apply Set.disjoint_left.mp hdisjoint
      (show nk₀.map (p, 0) ∈ nk₀.map '' (univ ×ˢ ({0} : Set ℝ)) from
        ⟨(p, 0), ⟨mem_univ _, rfl⟩, rfl⟩)
    refine ⟨(eta p, 0), ⟨mem_univ _, rfl⟩, ?_⟩
    have hh := hgraph p
    rw [← hp] at hh
    exact hh.symm
  have hband : {z : Cylinder | z.2 ∈ uIcc 0 (height z.1)} ⊆
      univ ×ˢ Ioo (-eps⁻¹) eps⁻¹ := by
    intro z hz
    exact ⟨mem_univ _, (lt_min (neg_lt_zero.mpr hi) (hmem z.1).1).trans_le hz.1,
      hz.2.trans_lt (max_lt hi (hmem z.1).2)⟩
  obtain ⟨Ψ, hsource, hval, himage, hcompact, hfront⟩ :=
    DifferentialGeometry.Topology.exists_graphBand_partialDiffeomorph nk₀.map
      (fun _ ↦ 0) height contMDiff_const hheight hne (hband.trans nk₀.domain)
  have hrange (f : Cylinder → M) :
      range (fun p : Sphere 2 ↦ f (p, 0)) = f '' (univ ×ˢ ({0} : Set ℝ)) := by
    ext z
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨(p, 0), ⟨mem_univ _, rfl⟩, rfl⟩
    · rintro ⟨⟨p, t⟩, ⟨_, ht⟩, rfl⟩
      have ht0 : t = 0 := ht
      subst t
      exact ⟨p, rfl⟩
  have hupper : range (fun p ↦ nk₀.map (p, height p)) =
      range (fun p : Sphere 2 ↦ nk₁.map (p, 0)) := by
    ext z
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨eta p, (hgraph p).symm⟩
    · rintro ⟨p, rfl⟩
      refine ⟨eta.symm p, ?_⟩
      simpa only [eta.apply_symm_apply] using hgraph (eta.symm p)
  refine ⟨eta, Ψ, hsource, ?_, ?_, hcompact, ?_, ?_, height, hheight, hmem, ?_⟩
  · intro p
    simp [hval]
  · intro p
    simpa only [hval, zero_add, sub_zero, mul_one] using hgraph p
  · rw [hfront, hupper, hrange, hrange]
  · rw [himage]
    exact image_mono hband
  · intro z
    simpa only [zero_add, sub_zero] using hval z

theorem SpatialNeck.exists_annulus_in_intersection_closedBalls
    {g : SmoothRiemannianMetric I3 M} {eps r : ℝ} {x y : M}
    (nk₀ : SpatialNeck g eps x) (nk₁ : SpatialNeck g eps y)
    (hsmall : eps < 1 / 1000000) (hfit : r ≤ eps⁻¹ / 10)
    (hnear : riemannianEDistOf g x y + ENNReal.ofReal (7 / Real.sqrt (metricScalarAt g y)) <
      ENNReal.ofReal (r * Real.sqrt (1 - eps) / Real.sqrt (metricScalarAt g x)))
    (hdisjoint : Disjoint (nk₀.map '' (univ ×ˢ ({0} : Set ℝ)))
      (nk₁.map '' (univ ×ˢ ({0} : Set ℝ)))) :
    ∃ eta : Sphere 2 ≃ₘ⟮I2, I2⟯ Sphere 2,
      ∃ Ψ : PartialDiffeomorph IC I3 Cylinder M ∞,
        (univ ×ˢ Icc (0 : ℝ) 1 ⊆ Ψ.source) ∧
        (∀ p, Ψ (p, 0) = nk₀.map (p, 0)) ∧
        (∀ p, Ψ (p, 1) = nk₁.map (eta p, 0)) ∧
        IsCompact (Ψ '' (univ ×ˢ Icc (0 : ℝ) 1)) ∧
        (frontier (Ψ '' (univ ×ˢ Icc (0 : ℝ) 1)) =
          nk₀.map '' (univ ×ˢ ({0} : Set ℝ)) ∪
            nk₁.map '' (univ ×ˢ ({0} : Set ℝ))) ∧
        (Ψ '' (univ ×ˢ Icc (0 : ℝ) 1) ⊆
          nk₀.map '' (univ ×ˢ Ioo (-eps⁻¹) eps⁻¹)) ∧
        Ψ '' (univ ×ˢ Icc (0 : ℝ) 1) ⊆
          riemannianClosedBallOf g x
            ((r + 6) * Real.sqrt (1 + eps) / Real.sqrt (metricScalarAt g x)) ∩
          riemannianClosedBallOf g y
            (r * Real.sqrt (1 + eps) / Real.sqrt (metricScalarAt g x) +
              7 / Real.sqrt (metricScalarAt g y)) := by
  have hr : 0 < r := by
    have hh := ENNReal.ofReal_pos.mp (lt_of_le_of_lt bot_le hnear)
    have hp : 0 < r * Real.sqrt (1 - eps) :=
      (div_pos_iff_of_pos_right (Real.sqrt_pos.mpr nk₀.Q_pos)).mp hh
    exact pos_of_mul_pos_left hp (Real.sqrt_nonneg _)
  have hi : 0 < eps⁻¹ := inv_pos.mpr nk₀.eps_pos
  have hfit' : r < eps⁻¹ := by linarith
  have hcenter : y ∈ nk₀.map '' (univ ×ˢ Icc (-r) r) := by
    apply nk₀.ball_subset_image_slab hr hfit'
    exact (le_add_right le_rfl).trans_lt hnear
  have hy : y ∈ nk₀.map '' (univ ×ˢ Icc (-(eps⁻¹ / 10)) (eps⁻¹ / 10)) := by
    apply image_mono (s := univ ×ˢ Icc (-r) r) _ hcenter
    intro z hz
    exact ⟨hz.1, by linarith [hz.2.1], hz.2.2.trans hfit⟩
  obtain ⟨eta, Ψ, hsource, hleft, hright, hc, hf, hwindow, height, _hheight, hheightmem, hval⟩ :=
    nk₀.exists_annulus_in_nearby_neck nk₁ hsmall hy hdisjoint
  have hgraph (p : Sphere 2) : nk₀.map (p, height p) = nk₁.map (eta p, 0) := by
    have hh := (hval (p, 1)).symm.trans (hright p)
    simpa only [mul_one] using hh
  have hheight (p : Sphere 2) : |height p| ≤ r := by
    have hc : riemannianEDistOf g y (nk₁.map (eta p, 0)) ≤
        ENNReal.ofReal (7 / Real.sqrt (metricScalarAt g y)) :=
      nk₁.central_sphere_subset_closedBall ⟨(eta p, 0), ⟨mem_univ _, rfl⟩, rfl⟩
    have hd := ((riemannianEDistOf_triangle g x y (nk₁.map (eta p, 0))).trans
      (add_le_add le_rfl hc)).trans_lt hnear
    have hcap := nk₀.ball_subset_image_slab hr hfit' hd
    rw [← hgraph p] at hcap
    obtain ⟨z, hz, heq⟩ := hcap
    have hzsrc : z ∈ nk₀.map.source :=
      nk₀.domain ⟨hz.1, by linarith [hz.2.1], by linarith [hz.2.2]⟩
    have hpsrc : (p, height p) ∈ nk₀.map.source := nk₀.domain ⟨mem_univ _, hheightmem p⟩
    have heq' := nk₀.map.toPartialEquiv.injOn hzsrc hpsrc heq
    have hs : height p ∈ Icc (-r) r := by simpa only [heq'] using hz.2
    exact abs_le.mpr hs
  refine ⟨eta, Ψ, hsource, hleft, hright, hc, hf, hwindow, ?_⟩
  apply Subset.trans _ (nk₀.image_graphBand_subset_closedBalls nk₁ eta height hfit' hheight hgraph)
  rintro y ⟨⟨p, t⟩, ht, rfl⟩
  refine ⟨(p, height p * t), ?_, (hval (p, t)).symm⟩
  change height p * t ∈ uIcc 0 (height p)
  rcases le_total 0 (height p) with hh | hh
  · rw [uIcc_of_le hh]
    constructor <;> nlinarith [mul_nonneg hh ht.2.1,
      mul_nonneg hh (sub_nonneg.mpr ht.2.2)]
  · rw [uIcc_of_ge hh]
    constructor <;> nlinarith [mul_nonneg (neg_nonneg.mpr hh) ht.2.1,
      mul_nonneg (neg_nonneg.mpr hh) (sub_nonneg.mpr ht.2.2)]


end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/SpatialNeckAnnulus.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/SpatialNeckSeparation.lean ======
section


set_option autoImplicit false
noncomputable section
open Set
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold I3 ∞ M] {g : SmoothRiemannianMetric I3 M} {eps : ℝ} {x y : M}

private theorem central_sphere_mem_region (nk : SpatialNeck g eps x)
    {z : M} (hz : z ∈ nk.map '' (univ ×ˢ ({0} : Set ℝ))) :
    z ∈ nk.cylindricalChart.region univ := by
  obtain ⟨q, hq, rfl⟩ := hz
  have hsrc : q ∈ nk.cylindricalChart.domain := by
    have hq0 : q.2 = 0 := hq.2
    have hi := inv_pos.mpr nk.eps_pos
    exact ⟨hq.1, by rw [hq0]; constructor <;> linarith⟩
  exact ⟨nk.cylindricalChart.chart ⟨q, hsrc⟩, ⟨⟨q, hsrc⟩, mem_univ _, rfl⟩, rfl⟩

variable [T2Space M]

theorem SpatialNeck.disjoint_central_spheres_of_edist_gt
    (nk₀ : SpatialNeck g eps x) (nk₁ : SpatialNeck g eps y)
    (hsmall : eps < 1 / 1000000)
    (hfar : ENNReal.ofReal (21 / Real.sqrt (metricScalarAt g x)) < riemannianEDistOf g x y) :
    Disjoint (nk₀.map '' (univ ×ˢ ({0} : Set ℝ)))
      (nk₁.map '' (univ ×ˢ ({0} : Set ℝ))) := by
  apply Set.disjoint_left.mpr
  intro z hz₀ hz₁
  have hratio := nk₀.cylindricalChart.scale_ratio_of_metricCloseOn nk₁.cylindricalChart g
    eps (by linarith) nk₀.cylindricalChart_metricCloseOn nk₁.cylindricalChart_metricCloseOn z
    (central_sphere_mem_region nk₀ hz₀) (central_sphere_mem_region nk₁ hz₁)
  change |metricScalarAt g x / metricScalarAt g y - 1| ≤ 17292 * eps at hratio
  have hQ : metricScalarAt g x ≤ 4 * metricScalarAt g y := by
    have hh : metricScalarAt g x / metricScalarAt g y ≤ 4 := by
      linarith [(abs_le.mp hratio).2]
    exact (div_le_iff₀ nk₁.Q_pos).mp hh
  have hsQ : Real.sqrt (metricScalarAt g x) ≤ 2 * Real.sqrt (metricScalarAt g y) := by
    have hx := Real.sq_sqrt nk₀.Q_pos.le
    have hy := Real.sq_sqrt nk₁.Q_pos.le
    nlinarith [Real.sqrt_nonneg (metricScalarAt g x), Real.sqrt_nonneg (metricScalarAt g y)]
  have hdiv : 7 / Real.sqrt (metricScalarAt g y) ≤ 14 / Real.sqrt (metricScalarAt g x) := by
    apply (div_le_div_iff₀ (Real.sqrt_pos.mpr nk₁.Q_pos) (Real.sqrt_pos.mpr nk₀.Q_pos)).mpr
    linarith
  have hother := (nk₁.central_sphere_subset_closedBall hz₁).trans (ENNReal.ofReal_le_ofReal hdiv)
  rw [riemannianEDistOf_comm g y z] at hother
  have hh := (riemannianEDistOf_triangle g x z y).trans
    (add_le_add (nk₀.central_sphere_subset_closedBall hz₀) hother)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_div] at hh
  norm_num only at hh
  exact (not_lt_of_ge hh) hfar

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/SpatialNeckSeparation.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/SpatialNeckSequence.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold I3 ∞ M] [T2Space M]

theorem exists_spatialNeck_sequence_along_isometric_curve
    (g : SmoothRiemannianMetric I3 M) {a b eps : ℝ} (hab : a < b)
    (hsmall : eps < 1 / 1000000)
    (gamma : C(Ico a b, M))
    (hgamma : ∀ s t, riemannianEDistOf g (gamma s) (gamma t) = edist s t)
    (hnecks : ∀ t, Nonempty (SpatialNeck g eps (gamma t)))
    (hquant : ∀ t : Ico a b,
      (eps⁻¹) ^ 2 ≤ metricScalarAt g (gamma t) * (b - t) ^ 2) :
    ∃ s : ℕ → Ico a b, ∃ nk : ∀ n, SpatialNeck g eps (gamma (s n)),
      (s 0 : ℝ) = a ∧ StrictMono (fun n => (s n : ℝ)) ∧
      Tendsto (fun n => (s n : ℝ)) atTop (𝓝 b) ∧
      (∀ n, (s (n + 1) : ℝ) - s n =
        (eps⁻¹ / 40) / Real.sqrt (metricScalarAt g (gamma (s n)))) ∧
      (∀ n, ∀ t : Ico a b, (s n : ℝ) ≤ t → (t : ℝ) ≤ s (n + 1) →
        gamma t ∈ (nk n).map '' (univ ×ˢ Icc (-(eps⁻¹ / 10)) (eps⁻¹ / 10))) ∧
      (∀ n, ∃ (eta : Sphere 2 ≃ₘ⟮I2, I2⟯ Sphere 2) (height : Sphere 2 → ℝ),
        ContMDiff I2 𝓘(ℝ, ℝ) ∞ height ∧
        (∀ p, height p ∈ Ioo (-eps⁻¹) eps⁻¹) ∧
        ∀ p, (nk n).map (p, height p) = (nk (n + 1)).map (eta p, 0)) ∧
      Pairwise (fun i j => Disjoint ((nk i).map '' (univ ×ˢ ({0} : Set ℝ)))
        ((nk j).map '' (univ ×ˢ ({0} : Set ℝ)))) ∧
      ∃ eta : ℕ → Sphere 2 ≃ₘ⟮I2, I2⟯ Sphere 2,
        ∃ Ψ : ℕ → PartialDiffeomorph IC I3 Cylinder M ∞,
          (∀ n, (univ ×ˢ Icc (0 : ℝ) 1 ⊆ (Ψ n).source) ∧
            (∀ p, Ψ n (p, 0) = (nk n).map (p, 0)) ∧
            (∀ p, Ψ n (p, 1) = (nk (n + 1)).map (eta n p, 0)) ∧
            IsCompact (Ψ n '' (univ ×ˢ Icc (0 : ℝ) 1)) ∧
            (frontier (Ψ n '' (univ ×ˢ Icc (0 : ℝ) 1)) =
              (nk n).map '' (univ ×ˢ ({0} : Set ℝ)) ∪
                (nk (n + 1)).map '' (univ ×ˢ ({0} : Set ℝ))) ∧
            (Ψ n '' (univ ×ˢ Icc (0 : ℝ) 1) ⊆
              (nk n).map '' (univ ×ˢ Ioo (-eps⁻¹) eps⁻¹)) ∧
            Ψ n '' (univ ×ˢ Icc (0 : ℝ) 1) ⊆
              riemannianClosedBallOf g (gamma (s n))
                ((3 * eps⁻¹ / 100) / Real.sqrt (metricScalarAt g (gamma (s n)))) ∩
              riemannianClosedBallOf g (gamma (s (n + 1)))
                ((3 * eps⁻¹ / 100) / Real.sqrt (metricScalarAt g (gamma (s n))))) ∧
          (∀ i j, i + 1 < j → Disjoint (Ψ i '' (univ ×ˢ Icc (0 : ℝ) 1))
            (Ψ j '' (univ ×ˢ Icc (0 : ℝ) 1))) ∧
          Pairwise (fun i j => Disjoint (interior (Ψ (i + 1) '' (univ ×ˢ Icc (0 : ℝ) 1)))
            (interior (Ψ (j + 1) '' (univ ×ˢ Icc (0 : ℝ) 1)))) ∧
          (∀ n, (Ψ (n + 1) '' (univ ×ˢ Icc (0 : ℝ) 1)) ∩
            (Ψ (n + 2) '' (univ ×ˢ Icc (0 : ℝ) 1)) =
              (nk (n + 2)).map '' (univ ×ˢ ({0} : Set ℝ))) ∧
          ∀ n, (nk (n + 2)).map '' (univ ×ˢ ({0} : Set ℝ)) ⊆
            interior ((Ψ (n + 1) '' (univ ×ˢ Icc (0 : ℝ) 1)) ∪
              (Ψ (n + 2) '' (univ ×ˢ Icc (0 : ℝ) 1))) := by
  classical
  have heps : 0 < eps := (Classical.choice (hnecks ⟨a, le_rfl, hab⟩)).eps_pos
  let neck (t : Ico a b) := Classical.choice (hnecks t)
  have hQ (t : Ico a b) : 0 < metricScalarAt g (gamma t) := (neck t).Q_pos
  have hc : Continuous (fun t : Ico a b => metricScalarAt g (gamma t)) :=
    (metricScalar_smooth g).continuous.comp gamma.continuous
  let d : C(Ico a b, ℝ) :=
    ⟨fun t => (eps⁻¹ / 40) / Real.sqrt (metricScalarAt g (gamma t)),
      continuous_const.div hc.sqrt (fun t => (Real.sqrt_pos.mpr (hQ t)).ne')⟩
  have hd (t : Ico a b) : 0 < d t :=
    div_pos (div_pos (inv_pos.mpr heps) (by norm_num)) (Real.sqrt_pos.mpr (hQ t))
  have hfit (t : Ico a b) : (t : ℝ) + d t < b := by
    have hs := Real.sq_sqrt (hQ t).le
    have hg : 0 < b - t := sub_pos.mpr t.property.2
    have hsep : eps⁻¹ ≤ Real.sqrt (metricScalarAt g (gamma t)) * (b - t) := by
      have hh : (eps⁻¹) ^ 2 ≤ (Real.sqrt (metricScalarAt g (gamma t)) * (b - t)) ^ 2 := by
        rw [mul_pow, hs]
        exact hquant t
      exact (sq_le_sq₀ (inv_pos.mpr heps).le
        (mul_nonneg (Real.sqrt_nonneg _) hg.le)).mp hh
    have hh : (eps⁻¹ / 40) / Real.sqrt (metricScalarAt g (gamma t)) < b - t := by
      apply (div_lt_iff₀ (Real.sqrt_pos.mpr (hQ t))).mpr
      nlinarith [inv_pos.mpr heps]
    change (t : ℝ) + (eps⁻¹ / 40) / Real.sqrt (metricScalarAt g (gamma t)) < b
    linarith
  obtain ⟨s, hs0, hmono, hlim, hstep⟩ :=
    DifferentialGeometry.Topology.exists_strictMono_sequence_of_pos_continuous_step hab d hd hfit
  let nk (n : ℕ) := neck (s n)
  have hcover (n : ℕ) (t : Ico a b) (ht0 : (s n : ℝ) ≤ t)
      (ht1 : (t : ℝ) ≤ s (n + 1)) :
      gamma t ∈ (nk n).map '' (univ ×ˢ Icc (-(eps⁻¹ / 10)) (eps⁻¹ / 10)) := by
    have hi : 0 < eps⁻¹ := inv_pos.mpr heps
    apply (nk n).ball_subset_image_slab (by positivity) (by linarith)
    change riemannianEDistOf g (gamma (s n)) (gamma t) < _
    rw [hgamma, edist_dist, Subtype.dist_eq, Real.dist_eq,
      abs_of_nonpos (sub_nonpos.mpr ht0), neg_sub]
    have hsqrt : 1 / 2 < Real.sqrt (1 - eps) := by
      have hh := Real.sq_sqrt (by linarith : 0 ≤ 1 - eps)
      nlinarith [Real.sqrt_nonneg (1 - eps)]
    have hnum : eps⁻¹ / 40 < (eps⁻¹ / 10) * Real.sqrt (1 - eps) := by
      nlinarith [mul_lt_mul_of_pos_left hsqrt (by positivity : 0 < eps⁻¹ / 10)]
    have hgap : (t : ℝ) - s n ≤ d (s n) := by linarith [hstep n]
    apply (ENNReal.ofReal_lt_ofReal_iff
      (div_pos (mul_pos (by positivity) (Real.sqrt_pos.mpr (by linarith)))
        (Real.sqrt_pos.mpr (hQ (s n))))).mpr
    exact hgap.trans_lt (div_lt_div_of_pos_right hnum (Real.sqrt_pos.mpr (hQ (s n))))
  have hdisjoint (i j : ℕ) (hij : i < j) :
      Disjoint ((nk i).map '' (univ ×ˢ ({0} : Set ℝ)))
        ((nk j).map '' (univ ×ˢ ({0} : Set ℝ))) := by
    apply (nk i).disjoint_central_spheres_of_edist_gt (nk j) hsmall
    rw [hgamma, edist_dist, Subtype.dist_eq, Real.dist_eq,
      abs_of_nonpos (sub_nonpos.mpr (hmono hij).le), neg_sub]
    have hi : (1000000 : ℝ) < eps⁻¹ := (lt_inv_comm₀ (by norm_num) heps).mpr
      (by simpa only [one_div] using hsmall)
    have hb := div_lt_div_of_pos_right (by linarith : (21 : ℝ) < eps⁻¹ / 40)
      (Real.sqrt_pos.mpr (hQ (s i)))
    have hs := hstep i
    change (s (i + 1) : ℝ) = (s i : ℝ) +
      (eps⁻¹ / 40) / Real.sqrt (metricScalarAt g (gamma (s i))) at hs
    apply (ENNReal.ofReal_lt_ofReal_iff (sub_pos.mpr (hmono hij))).mpr
    linarith [hmono.monotone (Nat.succ_le_of_lt hij)]
  have hscale (n : ℕ) : Real.sqrt (metricScalarAt g (gamma (s n))) ≤
      2 * Real.sqrt (metricScalarAt g (gamma (s (n + 1)))) ∧
      Real.sqrt (metricScalarAt g (gamma (s (n + 1)))) ≤
        2 * Real.sqrt (metricScalarAt g (gamma (s n))) := by
    have hi : 0 < eps⁻¹ := inv_pos.mpr heps
    have hy := hcover n (s (n + 1)) (hmono.monotone (Nat.le_succ n)) le_rfl
    have hratio : |metricScalarAt g (gamma (s (n + 1))) /
        metricScalarAt g (gamma (s n)) - 1| ≤ 4323 * eps := by
      obtain ⟨z, hz, hzval⟩ := hy
      rw [← hzval]
      exact (nk n).abs_scalar_ratio_sub_one_le
        ⟨hz.1, by linarith [hz.2.1], by linarith [hz.2.2]⟩
    have hQn : metricScalarAt g (gamma (s n)) ≤
        4 * metricScalarAt g (gamma (s (n + 1))) := by
      have hh : (1 : ℝ) / 2 ≤ metricScalarAt g (gamma (s (n + 1))) /
          metricScalarAt g (gamma (s n)) := by linarith [(abs_le.mp hratio).1]
      have hh' := (le_div_iff₀ (hQ (s n))).mp hh
      linarith [hQ (s (n + 1))]
    have hQnext : metricScalarAt g (gamma (s (n + 1))) ≤
        4 * metricScalarAt g (gamma (s n)) := by
      apply (div_le_iff₀ (hQ (s n))).mp
      linarith [(abs_le.mp hratio).2]
    constructor <;>
      nlinarith [Real.sq_sqrt (hQ (s n)).le, Real.sq_sqrt (hQ (s (n + 1))).le,
        Real.sqrt_nonneg (metricScalarAt g (gamma (s n))),
        Real.sqrt_nonneg (metricScalarAt g (gamma (s (n + 1))))]
  refine ⟨s, nk, hs0, hmono, hlim, ?_, hcover, ?_, ?_, ?_⟩
  · intro n
    have hh := hstep n
    change (s (n + 1) : ℝ) = (s n : ℝ) +
      (eps⁻¹ / 40) / Real.sqrt (metricScalarAt g (gamma (s n))) at hh
    linarith
  · intro n
    exact (nk n).exists_graph_in_nearby_neck (nk (n + 1)) hsmall
      (hcover n (s (n + 1)) (hmono.monotone (Nat.le_succ n)) le_rfl)
      (by have hi := inv_pos.mpr heps; constructor <;> linarith)
  · intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hdisjoint i j hlt
    · exact (hdisjoint j i hgt).symm
  · have hannuli : ∀ n, ∃ eta : Sphere 2 ≃ₘ⟮I2, I2⟯ Sphere 2,
        ∃ Ψ : PartialDiffeomorph IC I3 Cylinder M ∞,
          (univ ×ˢ Icc (0 : ℝ) 1 ⊆ Ψ.source) ∧
          (∀ p, Ψ (p, 0) = (nk n).map (p, 0)) ∧
          (∀ p, Ψ (p, 1) = (nk (n + 1)).map (eta p, 0)) ∧
          IsCompact (Ψ '' (univ ×ˢ Icc (0 : ℝ) 1)) ∧
          (frontier (Ψ '' (univ ×ˢ Icc (0 : ℝ) 1)) =
            (nk n).map '' (univ ×ˢ ({0} : Set ℝ)) ∪
              (nk (n + 1)).map '' (univ ×ˢ ({0} : Set ℝ))) ∧
          (Ψ '' (univ ×ˢ Icc (0 : ℝ) 1) ⊆
            (nk n).map '' (univ ×ˢ Ioo (-eps⁻¹) eps⁻¹)) ∧
          Ψ '' (univ ×ˢ Icc (0 : ℝ) 1) ⊆
            riemannianClosedBallOf g (gamma (s n))
              ((3 * eps⁻¹ / 100) / Real.sqrt (metricScalarAt g (gamma (s n)))) ∩
            riemannianClosedBallOf g (gamma (s (n + 1)))
              ((3 * eps⁻¹ / 100) / Real.sqrt (metricScalarAt g (gamma (s n)))) := by
      intro n
      have hi : (1000000 : ℝ) < eps⁻¹ := (lt_inv_comm₀ (by norm_num) heps).mpr
        (by simpa only [one_div] using hsmall)
      have hdiv : 7 / Real.sqrt (metricScalarAt g (gamma (s (n + 1)))) ≤
          14 / Real.sqrt (metricScalarAt g (gamma (s n))) := by
        apply (div_le_div_iff₀ (Real.sqrt_pos.mpr (hQ (s (n + 1))))
          (Real.sqrt_pos.mpr (hQ (s n)))).mpr
        linarith [(hscale n).1]
      have hm : 99 / 100 ≤ Real.sqrt (1 - eps) := by
        nlinarith [Real.sq_sqrt (by linarith : 0 ≤ 1 - eps), Real.sqrt_nonneg (1 - eps)]
      have hp : Real.sqrt (1 + eps) ≤ 101 / 100 := by
        nlinarith [Real.sq_sqrt (by linarith : 0 ≤ 1 + eps), Real.sqrt_nonneg (1 + eps)]
      have hn : eps⁻¹ / 40 + 14 < (eps⁻¹ / 36) * Real.sqrt (1 - eps) := by
        nlinarith [mul_le_mul_of_nonneg_left hm (by linarith : 0 ≤ eps⁻¹ / 36)]
      have hnear : riemannianEDistOf g (gamma (s n)) (gamma (s (n + 1))) +
          ENNReal.ofReal (7 / Real.sqrt (metricScalarAt g (gamma (s (n + 1))))) <
          ENNReal.ofReal ((eps⁻¹ / 36) * Real.sqrt (1 - eps) /
            Real.sqrt (metricScalarAt g (gamma (s n)))) := by
        rw [hgamma, edist_dist, Subtype.dist_eq, Real.dist_eq,
          abs_of_nonpos (sub_nonpos.mpr (hmono (Nat.lt_succ_self n)).le), neg_sub]
        have hs := hstep n
        change (s (n + 1) : ℝ) = (s n : ℝ) +
          (eps⁻¹ / 40) / Real.sqrt (metricScalarAt g (gamma (s n))) at hs
        have hgap : (s (n + 1) : ℝ) - s n =
            (eps⁻¹ / 40) / Real.sqrt (metricScalarAt g (gamma (s n))) := by linarith
        rw [hgap]
        apply lt_of_le_of_lt (add_le_add le_rfl (ENNReal.ofReal_le_ofReal hdiv))
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_div]
        exact (ENNReal.ofReal_lt_ofReal_iff
          (div_pos (lt_of_le_of_lt (by linarith) hn)
            (Real.sqrt_pos.mpr (hQ (s n))))).mpr
          (div_lt_div_of_pos_right hn (Real.sqrt_pos.mpr (hQ (s n))))
      obtain ⟨eta, Ψ, hsource, hleft, hright, hc, hf, hsub, hballs⟩ :=
        (nk n).exists_annulus_in_intersection_closedBalls (nk (n + 1)) hsmall
          (by linarith : eps⁻¹ / 36 ≤ eps⁻¹ / 10) hnear
          (hdisjoint n (n + 1) (Nat.lt_succ_self n))
      refine ⟨eta, Ψ, hsource, hleft, hright, hc, hf, hsub, ?_⟩
      intro z hz
      have hb := hballs hz
      constructor
      · apply hb.1.trans (ENNReal.ofReal_le_ofReal _)
        apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
        nlinarith [mul_le_mul_of_nonneg_left hp (by linarith : 0 ≤ eps⁻¹ / 36 + 6)]
      · apply hb.2.trans (ENNReal.ofReal_le_ofReal _)
        apply (add_le_add le_rfl hdiv).trans
        rw [← add_div]
        apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
        nlinarith [mul_le_mul_of_nonneg_left hp (by linarith : 0 ≤ eps⁻¹ / 36)]
    choose eta Ψ hsource hleft hright hc hf hsub hballs using hannuli
    have hsepAnn : ∀ i j, i + 1 < j →
        Disjoint (Ψ i '' (univ ×ˢ Icc (0 : ℝ) 1))
          (Ψ j '' (univ ×ˢ Icc (0 : ℝ) 1)) := by
      have hspacing (n : ℕ) : d (s n) ≤ 2 * d (s (n + 1)) ∧
          d (s (n + 1)) ≤ 2 * d (s n) := by
        have hs := hscale n
        have hn := Real.sqrt_pos.mpr (hQ (s n))
        have hn' := Real.sqrt_pos.mpr (hQ (s (n + 1)))
        have hi : 0 < eps⁻¹ / 40 := by positivity
        change (eps⁻¹ / 40) / Real.sqrt (metricScalarAt g (gamma (s n))) ≤ _ ∧ _
        constructor
        · change (eps⁻¹ / 40) / Real.sqrt (metricScalarAt g (gamma (s n))) ≤
            2 * ((eps⁻¹ / 40) / Real.sqrt (metricScalarAt g (gamma (s (n + 1)))))
          rw [← mul_div_assoc]
          apply (div_le_div_iff₀ hn hn').mpr
          nlinarith [mul_le_mul_of_nonneg_left hs.2 hi.le]
        · change (eps⁻¹ / 40) / Real.sqrt (metricScalarAt g (gamma (s (n + 1)))) ≤
            2 * ((eps⁻¹ / 40) / Real.sqrt (metricScalarAt g (gamma (s n))))
          rw [← mul_div_assoc]
          apply (div_le_div_iff₀ hn' hn).mpr
          nlinarith [mul_le_mul_of_nonneg_left hs.1 hi.le]
      have hfar (i j : ℕ) (hij : i + 1 < j) :
          (6 : ℝ) / 5 * (d (s i) + d (s j)) < (s (j + 1) : ℝ) - s i := by
        by_cases hj : j = i + 2
        · subst j
          have hh := (hspacing (i + 1)).2
          have hj' : i + 1 + 1 = i + 2 := by omega
          rw [hj'] at hh
          linarith [hd (s i), hd (s (i + 2)), (hspacing i).1,
            hstep i, hstep (i + 1), hstep (i + 2)]
        · have hjpos : 1 ≤ j := by omega
          have hprev : j - 1 + 1 = j := Nat.sub_add_cancel hjpos
          have hc := (hspacing (j - 1)).2
          rw [hprev] at hc
          have hjstep := hstep (j - 1)
          rw [hprev] at hjstep
          have hmiddle := hmono.monotone (show i + 1 + 1 ≤ j - 1 by omega)
          linarith [hd (s i), hd (s j), (hspacing i).1, hstep i, hstep (i + 1), hstep j]
      intro i j hij
      apply Set.disjoint_left.mpr
      intro z hzi hzj
      have hleftDist := (hballs i hzi).1
      have hrightDist := (hballs j hzj).2
      change riemannianEDistOf g (gamma (s i)) z ≤ _ at hleftDist
      change riemannianEDistOf g (gamma (s (j + 1))) z ≤ _ at hrightDist
      rw [riemannianEDistOf_comm] at hrightDist
      have hbound := (riemannianEDistOf_triangle g (gamma (s i)) z (gamma (s (j + 1)))).trans
        (add_le_add hleftDist hrightDist)
      rw [hgamma, edist_dist, Subtype.dist_eq, Real.dist_eq,
        abs_of_nonpos (sub_nonpos.mpr (hmono (by omega : i < j + 1)).le), neg_sub,
        ← ENNReal.ofReal_add (by positivity) (by positivity)] at hbound
      have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hbound
      have hfar' := hfar i j hij
      change 6 / 5 * ((eps⁻¹ / 40) / Real.sqrt (metricScalarAt g (gamma (s i))) +
        (eps⁻¹ / 40) / Real.sqrt (metricScalarAt g (gamma (s j)))) < _ at hfar'
      have heq : 6 / 5 * ((eps⁻¹ / 40) / Real.sqrt (metricScalarAt g (gamma (s i))) +
        (eps⁻¹ / 40) / Real.sqrt (metricScalarAt g (gamma (s j)))) =
        (3 * eps⁻¹ / 100) / Real.sqrt (metricScalarAt g (gamma (s i))) +
        (3 * eps⁻¹ / 100) / Real.sqrt (metricScalarAt g (gamma (s j))) := by ring
      rw [heq] at hfar'
      exact (not_lt_of_ge hreal) hfar'
    let _ : ConnectedSpace (Sphere 2) := isConnected_iff_connectedSpace.mp
      (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank
        (by simp [ThreeSpace] : 1 < Module.finrank ℝ ThreeSpace)) (0 : ThreeSpace)
        (by norm_num : (0 : ℝ) ≤ 1))
    have hreg (n : ℕ) : closure (interior (Ψ n '' (univ ×ˢ Icc (0 : ℝ) 1))) =
        Ψ n '' (univ ×ˢ Icc (0 : ℝ) 1) := by
      apply (Ψ n).toOpenPartialHomeomorph.closure_interior_image_of_subset_source
        (hsource n) _ (hc n).isClosed
      rw [interior_prod_eq, interior_univ, interior_Icc, closure_prod_eq, closure_univ,
        closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
    have hconn (n : ℕ) : IsPreconnected (interior (Ψ n '' (univ ×ˢ Icc (0 : ℝ) 1))) := by
      change IsPreconnected (interior ((Ψ n).toOpenPartialHomeomorph ''
        (univ ×ˢ Icc (0 : ℝ) 1)))
      rw [← (Ψ n).toOpenPartialHomeomorph.image_interior_of_subset_source (hsource n),
        interior_prod_eq, interior_univ, interior_Icc]
      exact (isPreconnected_univ.prod isPreconnected_Ioo).image _
        ((Ψ n).contMDiffOn_toFun.continuousOn.mono
          (fun z hz => hsource n ⟨hz.1, hz.2.1.le, hz.2.2.le⟩))
    have hne (n : ℕ) : ((nk n).map '' (univ ×ˢ ({0} : Set ℝ))).Nonempty :=
      ⟨(nk n).map ((nk n).center, 0), ((nk n).center, 0), ⟨mem_univ _, rfl⟩, rfl⟩
    have hS : Pairwise (fun i j => Disjoint ((nk i).map '' (univ ×ˢ ({0} : Set ℝ)))
        ((nk j).map '' (univ ×ˢ ({0} : Set ℝ)))) := by
      intro i j hij
      rcases lt_or_gt_of_ne hij with h | h
      · exact hdisjoint i j h
      · exact (hdisjoint j i h).symm
    have hpair := DifferentialGeometry.Topology.pairwise_disjoint_interiors_of_frontier_chain
      _ _ hreg hconn hf hne hS hsepAnn
    have hinter := DifferentialGeometry.Topology.inter_succ_eq_of_frontier_chain
      _ _ hreg hconn hf hne hS hsepAnn
    have hupper (n : ℕ) : Ψ n '' (univ ×ˢ ({1} : Set ℝ)) =
        (nk (n + 1)).map '' (univ ×ˢ ({0} : Set ℝ)) := by
      ext z
      constructor
      · rintro ⟨⟨p, t⟩, ht, rfl⟩
        have ht1 : t = 1 := ht.2
        subst t
        exact ⟨(eta n p, 0), ⟨mem_univ _, rfl⟩, (hright n p).symm⟩
      · rintro ⟨⟨p, t⟩, ht, rfl⟩
        have ht0 : t = 0 := ht.2
        subst t
        refine ⟨((eta n).symm p, 1), ⟨mem_univ _, rfl⟩, ?_⟩
        simpa only [(eta n).apply_symm_apply] using hright n ((eta n).symm p)
    have hSclosed (n : ℕ) : IsClosed ((nk n).map '' (univ ×ˢ ({0} : Set ℝ))) := by
      apply IsCompact.isClosed
      apply (isCompact_univ.prod isCompact_singleton).image_of_continuousOn
      apply (nk n).map.contMDiffOn_toFun.continuousOn.mono
      intro z hz
      have hz0 : z.2 = 0 := hz.2
      apply (nk n).domain
      refine ⟨hz.1, ?_⟩
      rw [hz0]
      have hi := inv_pos.mpr heps
      constructor <;> linarith
    have hseam (n : ℕ) : (nk (n + 2)).map '' (univ ×ˢ ({0} : Set ℝ)) ⊆
        interior ((Ψ (n + 1) '' (univ ×ˢ Icc (0 : ℝ) 1)) ∪
          (Ψ (n + 2) '' (univ ×ˢ Icc (0 : ℝ) 1))) := by
      rw [← hupper (n + 1)]
      apply (Ψ (n + 1)).toOpenPartialHomeomorph.image_upper_boundary_subset_interior_union
        (by norm_num : (0 : ℝ) < 1) (hsource (n + 1)) (hreg (n + 2))
        (hSclosed (n + 3)) (hpair (by omega : n ≠ n + 1))
      · change Ψ (n + 1) '' (univ ×ˢ ({1} : Set ℝ)) ⊆ _
        rw [hupper]
        intro z hz
        apply (hc (n + 2)).isClosed.frontier_subset
        rw [hf]
        exact Or.inl hz
      · change frontier (Ψ (n + 2) '' (univ ×ˢ Icc (0 : ℝ) 1)) ⊆
          Ψ (n + 1) '' (univ ×ˢ ({1} : Set ℝ)) ∪ _
        rw [hf, hupper]
      · change Disjoint (Ψ (n + 1) '' (univ ×ˢ ({1} : Set ℝ))) _
        rw [hupper]
        exact hS (by omega : n + 1 + 1 ≠ n + 3)
    exact ⟨eta, Ψ, fun n => ⟨hsource n, hleft n, hright n, hc n, hf n, hsub n, hballs n⟩,
      hsepAnn, hpair, hinter, hseam⟩

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/SpatialNeckSequence.lean ======

-- ====== begin DifferentialGeometry/Topology/Compactness/ConvergentSeparators.lean ======
section


set_option autoImplicit false
open Set Filter
open scoped Topology

namespace DifferentialGeometry.Topology

theorem eventually_exists_frontier_intersection_of_convergent_separators
    {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X] [T2Space X]
    {e : Y → X} (he : _root_.Topology.IsOpenEmbedding e) {q : X} (hq : q ∉ range e)
    {A : ℕ → Set Y} (hA : ∀ n, IsCompact (A n))
    (hlim : ∀ U ∈ 𝓝 q, ∀ᶠ n in atTop, e '' A n ⊆ U)
    (hnhds : insert q (⋃ n, e '' A n) ∈ 𝓝 q)
    {gamma : ℝ → X} {L : ℝ} (hL : 0 < L)
    (hgamma : ContinuousOn gamma (Icc 0 L)) (hzero : gamma 0 = q) (hend : gamma L ≠ q) :
    ∀ᶠ N in atTop, ∃ t ∈ Ioc 0 L, ∃ y ∈ frontier (⋃ n, A (n + N)), gamma t = e y := by
  let T (N : ℕ) : Set X := insert q (⋃ n, e '' A (n + N))
  have hTclosed (N : ℕ) : IsClosed (T N) := by
    apply IsCompact.isClosed
    apply isCompact_insert_iUnion_of_eventually_subset (fun n => (hA (n + N)).image he.continuous)
    intro U hU
    simpa only [Nat.cofinite_eq_atTop] using (tendsto_add_atTop_nat N).eventually (hlim U hU)
  have hTnhds (N : ℕ) : T N ∈ 𝓝 q :=
    insert_iUnion_nat_add_mem_nhds (fun n => ((hA n).image he.continuous).isClosed)
      (fun n hn => hq (image_subset_range e (A n) hn)) hnhds N
  have hTfront (N : ℕ) : frontier (T N) = e '' frontier (⋃ n, A (n + N)) := by
    have hTeq : T N = insert q (e '' (⋃ n, A (n + N))) := by rw [image_iUnion]
    rw [hTeq]
    exact he.frontier_insert_image hq (hTeq ▸ hTclosed N) (hTeq ▸ hTnhds N)
  have hU : ({gamma L} : Set X)ᶜ ∈ 𝓝 q :=
    isClosed_singleton.isOpen_compl.mem_nhds (Ne.symm hend)
  filter_upwards [eventually_insert_iUnion_nat_add_subset hlim hU] with N hN
  obtain ⟨t, ht, _, htF⟩ := exists_first_exit_frontier (hTclosed N) hL hgamma
    (hzero.symm ▸ mem_interior_iff_mem_nhds.mpr (hTnhds N))
    (fun h => hN h (mem_singleton _))
  rw [hTfront N] at htF
  obtain ⟨y, hy, hyt⟩ := htF
  exact ⟨t, ht, y, hy, hyt.symm⟩

end DifferentialGeometry.Topology
end
-- ====== end DifferentialGeometry/Topology/Compactness/ConvergentSeparators.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/NeckEndCurvatureDistance.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Filter Manifold
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open DifferentialGeometry.Toponogov

variable {M : Type*} [MetricSpace M] [ChartedSpace ThreeSpace M] [IsManifold I3 ∞ M]
  [SigmaCompactSpace M]
  (g : SmoothRiemannianMetric I3 M)
  (hmetric : ∀ x y : M, edist x y = riemannianEDistOf g x y)
  (hsec : HasNonnegativeSectionalCurvature g)
  {q : UniformSpace.Completion M} (hq : q ∉ range (fun x : M => (x : UniformSpace.Completion M)))
  {r : ℝ} (hr : 0 < r) (hcompact : IsCompact (Metric.closedBall q r))
  (hcover : Metric.closedBall q r ⊆ insert q (range (fun x : M => (x : UniformSpace.Completion M))))
  (havoid : ∀ (beta : ℝ → UniformSpace.Completion M) (u v w : ℝ), u < v → v < w →
    (∀ s ∈ Icc u w, ∀ t ∈ Icc u w, dist (beta s) (beta t) = |s - t|) → beta v ≠ q)

include hmetric hsec hq hr hcompact hcover havoid in
private theorem exists_separated_radial_segments
    {eps : ℝ} {x : M} (nk : SpatialNeck g eps x)
    (hnear : ∀ y ∈ nk.map '' (univ ×ˢ {(0 : ℝ)}), dist (y : UniformSpace.Completion M) q < r / 3) :
    ∃ L : ℝ, 0 < L ∧ L < r / 3 ∧ ∃ gamma mu : C(ℝ, UniformSpace.Completion M),
      gamma 0 = q ∧ mu 0 = q ∧
      (∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L, dist (gamma s) (gamma t) = |s - t|) ∧
      (∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L, dist (mu s) (mu t) = |s - t|) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ s ∈ Ioc 0 L, ∀ t ∈ Ioc 0 L,
        min s t * c ≤ dist (gamma s) (mu t) := by
  obtain ⟨y, z, hy, hz, hyz, heq⟩ := nk.exists_distinct_central_sphere_points_same_radius q
  have hLy : 0 < dist (y : UniformSpace.Completion M) q := dist_pos.mpr (fun h => hq ⟨y, h⟩)
  obtain ⟨gamma, hg0, hgL, hgd⟩ := exists_radial_segment_of_punctured_compact_ball
    g hmetric hcompact hcover y (by linarith only [hnear y hy, hr])
  obtain ⟨mu, hm0, hmL, hmd⟩ := exists_radial_segment_of_punctured_compact_ball
    g hmetric hcompact hcover z (by linarith only [hnear z hz, hr])
  rw [← heq] at hmL hmd
  let L := dist (y : UniformSpace.Completion M) q
  let paths : Bool → ℝ → UniformSpace.Completion M := fun b => if b then gamma else mu
  have hp0 (b : Bool) : paths b 0 = q := by cases b <;> assumption
  have hpd (b : Bool) : ∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L,
      dist (paths b s) (paths b t) = |s - t| := by
    cases b
    · exact hmd
    · exact hgd
  have hmono := radialComparisonAngle_nonincreasing_of_completion_segments g hmetric hsec
    hq hcompact hcover havoid (L := fun _ : Bool => L)
    (fun _ => hLy) (fun _ => hnear y hy) hp0 hpd true false
  have hrad : IsRadialFamily q (fun _ : Bool => L) paths := by
    intro b s hs
    simpa only [hp0, sub_zero, abs_of_pos hs.1, dist_comm q] using
      hpd b s ⟨hs.1.le, hs.2⟩ 0 ⟨le_rfl, hLy.le⟩
  have hsep : 0 < dist (gamma L) (mu L) := by
    rw [hgL, hmL, UniformSpace.Completion.dist_eq]
    exact dist_pos.mpr hyz
  refine ⟨L, hLy, hnear y hy, gamma, mu, hg0, hm0, hgd, hmd,
    dist (gamma L) (mu L) / L, div_pos hsep hLy, ?_⟩
  intro s hs t ht
  exact min_mul_dist_div_le_dist_of_radialComparisonAngle_nonincreasing hLy hrad hmono hs ht


private theorem radius_div_scale_le_of_two_points
    {r h D c s t d : ℝ} (hh : 0 < h) (hc : 0 < c)
    (hs : r - D * h ≤ s) (ht : r - D * h ≤ t)
    (hd : d ≤ 2 * D * h) (hsep : min s t * c ≤ d) :
    r / h ≤ D + 2 * D / c := by
  have hmin : r - D * h ≤ min s t := le_min hs ht
  have hbound := (mul_le_mul_of_nonneg_right hmin hc.le).trans (hsep.trans hd)
  apply (div_le_iff₀ hh).mpr
  apply (mul_le_mul_iff_left₀ hc).mp
  field_simp at *
  nlinarith only [hbound]

include hmetric hsec hq hr hcompact hcover havoid in
theorem exists_scalar_distance_upper_bound_of_convergent_neck_separators
    {A : ℕ → Set M} (hA : ∀ n, IsCompact (A n))
    (hlim : ∀ U ∈ 𝓝 q, ∀ᶠ n in atTop,
      (fun x : M => (x : UniformSpace.Completion M)) '' A n ⊆ U)
    (hnhds : insert q (⋃ n, (fun x : M => (x : UniformSpace.Completion M)) '' A n) ∈ 𝓝 q)
    {eps : ℝ} {x : ℕ → M}
    (hnecks : ∀ᶠ N in atTop, ∃ nk : SpatialNeck g eps (x N),
      frontier (⋃ n, A (n + N)) ⊆ nk.map '' (univ ×ˢ {(0 : ℝ)}))
    (hx : Tendsto (fun n => (x n : UniformSpace.Completion M)) atTop (𝓝 q))
    (hscalar : Tendsto (fun n => metricScalarAt g (x n)) atTop atTop) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
      metricScalarAt g (x n) * dist q (x n : UniformSpace.Completion M) ^ 2 ≤ C := by
  have hball {n : ℕ} (nk : SpatialNeck g eps (x n)) {y : M}
      (hy : y ∈ nk.map '' (univ ×ˢ {(0 : ℝ)})) :
      dist (y : UniformSpace.Completion M) (x n : UniformSpace.Completion M) ≤
        7 / Real.sqrt (metricScalarAt g (x n)) := by
    have hb := nk.central_sphere_subset_closedBall hy
    change riemannianEDistOf g (x n) y ≤ ENNReal.ofReal _ at hb
    rw [← hmetric, edist_dist] at hb
    rw [UniformSpace.Completion.dist_eq, dist_comm]
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hb
  have hradius : Tendsto (fun n => 7 / Real.sqrt (metricScalarAt g (x n))) atTop (𝓝 (0 : ℝ)) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hscalar)
  have hsmall : Tendsto (fun n => dist (x n : UniformSpace.Completion M) q +
      7 / Real.sqrt (metricScalarAt g (x n))) atTop (𝓝 (0 : ℝ)) := by
    simpa only [zero_add] using (tendsto_iff_dist_tendsto_zero.mp hx).add hradius
  obtain ⟨N, ⟨nk, _⟩, hN⟩ := (hnecks.and
    (hsmall.eventually (eventually_lt_nhds (by linarith only [hr] : (0 : ℝ) < r / 3)))).exists
  obtain ⟨L, hL, _, gamma, mu, hg0, hm0, hgd, hmd, c, hc, hsep⟩ :=
    exists_separated_radial_segments g hmetric hsec hq hr hcompact hcover havoid nk (by
      intro y hy
      have ht := dist_triangle (y : UniformSpace.Completion M) (x N : UniformSpace.Completion M) q
      linarith only [ht, hball nk hy, hN])
  have hradg (s : ℝ) (hs : s ∈ Ioc 0 L) : dist (gamma s) q = s := by
    simpa only [hg0, sub_zero, abs_of_pos hs.1] using hgd s ⟨hs.1.le, hs.2⟩ 0 ⟨le_rfl, hL.le⟩
  have hradm (s : ℝ) (hs : s ∈ Ioc 0 L) : dist (mu s) q = s := by
    simpa only [hm0, sub_zero, abs_of_pos hs.1] using hmd s ⟨hs.1.le, hs.2⟩ 0 ⟨le_rfl, hL.le⟩
  let _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace ThreeSpace M
  have he : _root_.Topology.IsOpenEmbedding (fun x : M => (x : UniformSpace.Completion M)) :=
    UniformSpace.Completion.isDenseEmbedding_coe.isOpenEmbedding
  have hgend : gamma L ≠ q := dist_pos.mp (by rw [hradg L ⟨hL, le_rfl⟩]; exact hL)
  have hmend : mu L ≠ q := dist_pos.mp (by rw [hradm L ⟨hL, le_rfl⟩]; exact hL)
  have hcrossg := DifferentialGeometry.Topology.eventually_exists_frontier_intersection_of_convergent_separators
    he hq hA hlim hnhds hL gamma.continuous.continuousOn hg0 hgend
  have hcrossm := DifferentialGeometry.Topology.eventually_exists_frontier_intersection_of_convergent_separators
    he hq hA hlim hnhds hL mu.continuous.continuousOn hm0 hmend
  refine ⟨(7 + 14 / c) ^ 2, by positivity, ?_⟩
  filter_upwards [hnecks, hcrossg, hcrossm] with n hn hng hnm
  obtain ⟨nk, hfront⟩ := hn
  obtain ⟨s, hs, y, hy, hgy⟩ := hng
  obtain ⟨t, ht, z, hz, hmz⟩ := hnm
  have hyb := hball nk (hfront hy)
  have hzb := hball nk (hfront hz)
  rw [← hgy] at hyb
  rw [← hmz] at hzb
  have hsbound : dist q (x n : UniformSpace.Completion M) -
      7 * (1 / Real.sqrt (metricScalarAt g (x n))) ≤ s := by
    have hh := dist_triangle (x n : UniformSpace.Completion M) (gamma s) q
    rw [dist_comm (x n : UniformSpace.Completion M) (gamma s), dist_comm (x n : UniformSpace.Completion M) q,
      hradg s hs] at hh
    simp only [div_eq_mul_inv, one_mul] at hyb ⊢
    linarith only [hh, hyb]
  have htbound : dist q (x n : UniformSpace.Completion M) -
      7 * (1 / Real.sqrt (metricScalarAt g (x n))) ≤ t := by
    have hh := dist_triangle (x n : UniformSpace.Completion M) (mu t) q
    rw [dist_comm (x n : UniformSpace.Completion M) (mu t), dist_comm (x n : UniformSpace.Completion M) q,
      hradm t ht] at hh
    simp only [div_eq_mul_inv, one_mul] at hzb ⊢
    linarith only [hh, hzb]
  have hdist : dist (gamma s) (mu t) ≤ 2 * 7 * (1 / Real.sqrt (metricScalarAt g (x n))) := by
    have hh := dist_triangle (gamma s) (x n : UniformSpace.Completion M) (mu t)
    rw [dist_comm (x n : UniformSpace.Completion M) (mu t)] at hh
    simp only [div_eq_mul_inv, one_mul] at hyb hzb ⊢
    linarith only [hh, hyb, hzb]
  have hQ : 0 < Real.sqrt (metricScalarAt g (x n)) := Real.sqrt_pos.mpr nk.Q_pos
  have hbound := radius_div_scale_le_of_two_points (one_div_pos.mpr hQ) hc
    hsbound htbound hdist (hsep s hs t ht)
  simp only [one_div, div_inv_eq_mul] at hbound
  have hsq := pow_le_pow_left₀ (mul_nonneg dist_nonneg hQ.le) hbound 2
  rw [mul_pow, Real.sq_sqrt nk.Q_pos.le] at hsq
  nlinarith only [hsq]

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/NeckEndCurvatureDistance.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/SpatialNeckPacking.lean ======
section


set_option autoImplicit false
noncomputable section
open Set
open scoped Manifold ContDiff Topology ENNReal Bundle

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

private instance neckPackingSphereDimension : Fact (Module.finrank ℝ ThreeSpace = 2 + 1) :=
  ⟨by simp [ThreeSpace]⟩

private theorem central_sphere_edist_lt_of_round_edist_lt
    {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold I3 ∞ M]
    {g : SmoothRiemannianMetric I3 M} {eps : ℝ} {x : M}
    (nk : SpatialNeck g eps x) {p q : Sphere 2} {r : ℝ}
    (hpq : riemannianEDistOf (roundMetric (E := ThreeSpace) (n := 2)) p q < ENNReal.ofReal r) :
    riemannianEDistOf (scaleMetric (metricScalarAt g x) nk.Q_pos g)
      (nk.map (p, 0)) (nk.map (q, 0)) < ENNReal.ofReal (4 * r) := by
  obtain ⟨gamma, hstart, hend, hgamma, hlength⟩ :=
    exists_lt_of_edistOf_lt (roundMetric (E := ThreeSpace) (n := 2)) hpq
  have hcyl : ContMDiffOn 𝓘(ℝ, ℝ) IC 1 (fun s => (gamma s, (0 : ℝ))) (Icc (0 : ℝ) 1) :=
    hgamma.prodMk contMDiffOn_const
  have hinside : ∀ s ∈ Icc (0 : ℝ) 1,
      (gamma s, (0 : ℝ)) ∈ univ ×ˢ Ioo (-eps⁻¹) eps⁻¹ := by
    intro s _
    exact ⟨mem_univ _, neg_lt_zero.mpr (inv_pos.mpr nk.eps_pos), inv_pos.mpr nk.eps_pos⟩
  have hcomp : ContMDiffOn 𝓘(ℝ, ℝ) I3 1
      ((nk.map : Cylinder → M) ∘ (fun s => (gamma s, (0 : ℝ)))) (Icc (0 : ℝ) 1) :=
    (nk.map.contMDiffOn_toFun.of_le (by simp)).comp hcyl (fun s hs => nk.domain (hinside s hs))
  have hdist := edistOf_le_metricPathELength
    (scaleMetric (metricScalarAt g x) nk.Q_pos g) (by norm_num : (0 : ℝ) ≤ 1) hcomp
  simp only [Function.comp_apply, hstart, hend] at hdist
  have hupper := (collar_pathELength_bounds nk.cylinder _ nk.map nk.comparison rfl
    nk.eps_pos.le (by linarith [nk.eps_small]) (by norm_num) nk.domain hcyl hinside).2
  have htrans := nk.cylinder.transverse_length_le 0 hgamma
  have hsqrt : Real.sqrt (2 : ℝ) ≤ 2 := (Real.sqrt_le_iff).mpr ⟨by norm_num, by norm_num⟩
  have hsqrt' : Real.sqrt (1 + eps) ≤ 2 :=
    (Real.sqrt_le_iff).mpr ⟨by norm_num, by linarith [nk.eps_small]⟩
  calc
    _ ≤ ENNReal.ofReal (Real.sqrt (1 + eps)) *
        (ENNReal.ofReal (Real.sqrt 2) *
          metricPathELength (roundMetric (E := ThreeSpace) (n := 2)) gamma 0 1) :=
      hdist.trans (hupper.trans (mul_le_mul' le_rfl htrans))
    _ ≤ ENNReal.ofReal (4 : ℝ) *
        metricPathELength (roundMetric (E := ThreeSpace) (n := 2)) gamma 0 1 := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal (by nlinarith [Real.sqrt_nonneg (1 + eps)])) le_rfl
    _ < ENNReal.ofReal (4 : ℝ) * ENNReal.ofReal r :=
      (ENNReal.mul_lt_mul_iff_right (by norm_num) ENNReal.ofReal_ne_top).mpr hlength
    _ = _ := (ENNReal.ofReal_mul (by norm_num)).symm

private theorem exists_round_sphere_net {r : ℝ} (hr : 0 < r) :
    ∃ A : Finset (Sphere 2), ∀ p : Sphere 2, ∃ q ∈ A,
      riemannianEDistOf (roundMetric (E := ThreeSpace) (n := 2)) p q < ENNReal.ofReal r := by
  let _ : ConnectedSpace (Sphere 2) := isConnected_iff_connectedSpace.mp
    (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank
      (by simp [ThreeSpace] : 1 < Module.finrank ℝ ThreeSpace)) (0 : ThreeSpace)
      (by norm_num : (0 : ℝ) ≤ 1))
  let g := roundMetric (E := ThreeSpace) (n := 2)
  let m : MetricSpace (Sphere 2) :=
    let _ : PseudoMetricSpace (Sphere 2) := g.toPseudoMetricSpace
    MetricSpace.ofT0PseudoMetricSpace (Sphere 2)
  let _ : MetricSpace (Sphere 2) := m
  let e : PseudoEMetricSpace (Sphere 2) :=
    @PseudoMetricSpace.toPseudoEMetricSpace (Sphere 2) m.toPseudoMetricSpace
  let _ : PseudoEMetricSpace (Sphere 2) := e
  let _ : WeakPseudoEMetricSpace (Sphere 2) :=
    @PseudoEMetricSpace.toWeakPseudoEMetricSpace (Sphere 2) e
  let _ : EDist (Sphere 2) := e.toEDist
  obtain ⟨A, hA⟩ := (isCompact_univ : IsCompact (univ : Set (Sphere 2))).elim_finite_subcover
    (fun q => Metric.eball q (ENNReal.ofReal r)) (fun _ => Metric.isOpen_eball) (by
      intro p _
      exact mem_iUnion.mpr ⟨p, by simpa only [Metric.mem_eball, edist_self] using ENNReal.ofReal_pos.mpr hr⟩)
  refine ⟨A, fun p => ?_⟩
  obtain ⟨q, hq⟩ := mem_iUnion.mp (hA (mem_univ p))
  obtain ⟨hqA, hpq⟩ := mem_iUnion.mp hq
  exact ⟨q, hqA, hpq⟩

theorem exists_uniform_central_sphere_cover {eta : ℝ} (heta : 0 < eta) :
    ∃ A : Finset (Sphere 2), ∀ {M : Type*} [TopologicalSpace M]
      [ChartedSpace ThreeSpace M] [IsManifold I3 ∞ M]
      {g : SmoothRiemannianMetric I3 M} {eps : ℝ} {x : M}
      (nk : SpatialNeck g eps x) (p : Sphere 2), ∃ q ∈ A,
        riemannianEDistOf (scaleMetric (metricScalarAt g x) nk.Q_pos g)
          (nk.map (p, 0)) (nk.map (q, 0)) < ENNReal.ofReal eta := by
  obtain ⟨A, hA⟩ := exists_round_sphere_net (show 0 < eta / 4 by positivity)
  refine ⟨A, fun {_} _ _ _ {_} {_} {_} nk p => ?_⟩
  obtain ⟨q, hqA, hpq⟩ := hA p
  refine ⟨q, hqA, ?_⟩
  simpa only [mul_div_cancel₀ _ (by norm_num : (4 : ℝ) ≠ 0)] using
    central_sphere_edist_lt_of_round_edist_lt nk hpq

theorem exists_uniform_central_sphere_packing_bound {eta : ℝ} (heta : 0 < eta) :
    ∃ N : ℕ, ∀ {M : Type*} [MetricSpace M] [ChartedSpace ThreeSpace M] [IsManifold I3 ∞ M]
      {g : SmoothRiemannianMetric I3 M} {eps : ℝ} {x : M}
      (nk : SpatialNeck g eps x),
      (∀ y z : M, edist y z = riemannianEDistOf g y z) →
      ∀ S : Finset M, (S : Set M) ⊆ nk.map '' (univ ×ˢ {(0 : ℝ)}) →
        (S : Set M).Pairwise (fun y z => eta ≤ Real.sqrt (metricScalarAt g x) * dist y z) →
        S.card ≤ N := by
  classical
  obtain ⟨A, hA⟩ := exists_uniform_central_sphere_cover (show 0 < eta / 3 by positivity)
  refine ⟨A.card, fun {M} _ _ _ {g} {eps} {x} nk hmetric S hS hsep => ?_⟩
  have hcover (y : S) : ∃ q ∈ A,
      Real.sqrt (metricScalarAt g x) * dist (y : M) (nk.map (q, 0)) < eta / 3 := by
    obtain ⟨⟨p, z⟩, ⟨_, hz⟩, hpy⟩ := hS y.property
    have hz0 : z = 0 := hz
    subst z
    obtain ⟨q, hqA, hpq⟩ := hA nk p
    rw [edistOf_scale, ← hmetric, edist_dist,
      ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), hpy] at hpq
    exact ⟨q, hqA, (ENNReal.ofReal_lt_ofReal_iff_of_nonneg
      (mul_nonneg (Real.sqrt_nonneg _) dist_nonneg)).mp hpq⟩
  choose color hcolor hclose using hcover
  let f : S → A := fun y => ⟨color y, hcolor y⟩
  have hinj : Function.Injective f := by
    intro y z heq
    apply Subtype.ext
    by_contra hyz
    have hcol : color y = color z := congrArg Subtype.val heq
    have hy := hclose y
    have hz := hclose z
    rw [← hcol] at hz
    have ht := mul_le_mul_of_nonneg_left
      (dist_triangle (y : M) (nk.map (color y, 0)) (z : M))
      (Real.sqrt_nonneg (metricScalarAt g x))
    rw [dist_comm (nk.map (color y, 0)) (z : M), mul_add] at ht
    have hl := hsep y.property z.property hyz
    linarith only [hy, hz, ht, hl, heta]
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hinj

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/SpatialNeckPacking.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/NeckEndDirections.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open DifferentialGeometry.Toponogov

variable {M : Type*} [MetricSpace M] [ChartedSpace ThreeSpace M] [IsManifold I3 ∞ M]
  [SigmaCompactSpace M]
  (g : SmoothRiemannianMetric I3 M)
  (hmetric : ∀ x y : M, edist x y = riemannianEDistOf g x y)
  (hsec : HasNonnegativeSectionalCurvature g)
  {q : UniformSpace.Completion M} (hq : q ∉ range (fun x : M => (x : UniformSpace.Completion M)))
  {r : ℝ} (hcompact : IsCompact (Metric.closedBall q r))
  (hcover : Metric.closedBall q r ⊆ insert q (range (fun x : M => (x : UniformSpace.Completion M))))
  (havoid : ∀ (beta : ℝ → UniformSpace.Completion M) (u v w : ℝ), u < v → v < w →
    (∀ s ∈ Icc u w, ∀ t ∈ Icc u w, dist (beta s) (beta t) = |s - t|) → beta v ≠ q)

include hmetric hsec hq hcompact hcover havoid in
theorem exists_card_bound_of_separated_radial_segments
    {A : ℕ → Set M} (hA : ∀ n, IsCompact (A n))
    (hlim : ∀ U ∈ 𝓝 q, ∀ᶠ n in atTop,
      (fun x : M => (x : UniformSpace.Completion M)) '' A n ⊆ U)
    (hnhds : insert q (⋃ n, (fun x : M => (x : UniformSpace.Completion M)) '' A n) ∈ 𝓝 q)
    {eps : ℝ} {x : ℕ → M}
    (hnecks : ∀ᶠ N in atTop, ∃ nk : SpatialNeck g eps (x N),
      frontier (⋃ n, A (n + N)) ⊆ nk.map '' (univ ×ˢ {(0 : ℝ)}))
    (hx : Tendsto (fun n => (x n : UniformSpace.Completion M)) atTop (𝓝 q))
    (hscalar : Tendsto (fun n => metricScalarAt g (x n)) atTop atTop)
    (hquant : ∀ᶠ n in atTop, 196 < metricScalarAt g (x n) * dist q (x n : UniformSpace.Completion M) ^ 2)
    {delta : ℝ} (hdelta : 0 < delta) (hdeltapi : delta ≤ Real.pi) :
    ∃ N : ℕ, ∀ {ι : Type*} [Finite ι] (L : ι → ℝ) (gamma : ι → C(ℝ, UniformSpace.Completion M)),
      (∀ i, 0 < L i) → (∀ i, L i < r / 3) → (∀ i, gamma i 0 = q) →
      (∀ i, ∀ s ∈ Icc 0 (L i), ∀ t ∈ Icc 0 (L i), dist (gamma i s) (gamma i t) = |s - t|) →
      (Pairwise fun i j => delta ≤ limitingRadialAngle L (fun i => gamma i) i j) → Nat.card ι ≤ N := by
  classical
  have hsin : 0 < Real.sin (delta / 4) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  obtain ⟨N, hpack⟩ := exists_uniform_central_sphere_packing_bound
    (show 0 < 14 * Real.sin (delta / 4) by positivity)
  refine ⟨N, fun {ι} _ L gamma hL hLr hzero hdist hsep => ?_⟩
  let _ : Fintype ι := Fintype.ofFinite ι
  have hrad : IsRadialFamily q L (fun i => gamma i) := by
    intro i s hs
    simpa only [hzero, sub_zero, abs_of_pos hs.1, dist_comm q] using
      hdist i s ⟨hs.1.le, hs.2⟩ 0 ⟨le_rfl, (hL i).le⟩
  have hmono (i j : ι) := radialComparisonAngle_nonincreasing_of_completion_segments
    g hmetric hsec hq hcompact hcover havoid hL hLr hzero hdist i j
  let rho (n : ℕ) := dist (x n : UniformSpace.Completion M) q + 7 / Real.sqrt (metricScalarAt g (x n))
  have hrho : Tendsto rho atTop (𝓝 (0 : ℝ)) := by
    simpa only [rho, Function.comp_apply, zero_add] using (tendsto_iff_dist_tendsto_zero.mp hx).add
      ((tendsto_const_nhds (x := (7 : ℝ))).div_atTop (Real.tendsto_sqrt_atTop.comp hscalar))
  have hcmp (i j : ι) : ∀ᶠ n in atTop, i ≠ j →
      ∀ s ∈ Ioc 0 (L i), ∀ t ∈ Ioc 0 (L j), s ≤ rho n → t ≤ rho n →
        delta / 2 < radialComparisonAngle (fun i => gamma i) i j s t := by
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h => False.elim (h hij)
    have hlt : delta / 2 < limitingRadialAngle L (fun i => gamma i) i j :=
      (half_lt_self hdelta).trans_le (hsep hij)
    obtain ⟨v, hv, hvgt⟩ := exists_lt_of_lt_csSup
      (positiveRectangleValues_radial_nonempty (fun i => gamma i) (hL i) (hL j)) hlt
    obtain ⟨s0, hs0, t0, ht0, rfl⟩ := hv
    filter_upwards [hrho.eventually (eventually_lt_nhds (lt_min hs0.1 ht0.1))] with n hn
    intro _ s hs t ht hsn htn
    have hss : s ≤ s0 := hsn.trans (hn.le.trans (min_le_left _ _))
    have htt : t ≤ t0 := htn.trans (hn.le.trans (min_le_right _ _))
    exact hvgt.trans_le (((hmono i j).1 hs hs0 ht0 hss).trans ((hmono i j).2 hs ht ht0 htt))
  let _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace ThreeSpace M
  have he : _root_.Topology.IsOpenEmbedding (fun x : M => (x : UniformSpace.Completion M)) :=
    UniformSpace.Completion.isDenseEmbedding_coe.isOpenEmbedding
  have hcross (i : ι) : ∀ᶠ n in atTop,
      ∃ s ∈ Ioc 0 (L i), ∃ y ∈ frontier (⋃ k, A (k + n)), gamma i s = (y : UniformSpace.Completion M) := by
    apply DifferentialGeometry.Topology.eventually_exists_frontier_intersection_of_convergent_separators
      he hq hA hlim hnhds (hL i) (gamma i).continuous.continuousOn (hzero i)
    intro hz
    have hh := hrad i (L i) ⟨hL i, le_rfl⟩
    change dist q (gamma i (L i)) = L i at hh
    rw [hz, dist_self] at hh
    exact (hL i).ne hh
  have hcrossAll := Filter.eventually_all.mpr hcross
  have hcmpAll := Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr (hcmp i))
  obtain ⟨n, hn, hqn, hxn, hcn⟩ := (hnecks.and (hquant.and (hcrossAll.and hcmpAll))).exists
  obtain ⟨nk, hfront⟩ := hn
  choose t ht y hy hgy using hxn
  have hysphere (i : ι) := hfront (hy i)
  have hQ : 0 < Real.sqrt (metricScalarAt g (x n)) := Real.sqrt_pos.mpr nk.Q_pos
  have hball (i : ι) : dist (y i : UniformSpace.Completion M) (x n : UniformSpace.Completion M) ≤
      7 / Real.sqrt (metricScalarAt g (x n)) := by
    have hb := nk.central_sphere_subset_closedBall (hysphere i)
    change riemannianEDistOf g (x n) (y i) ≤ ENNReal.ofReal _ at hb
    rw [← hmetric, edist_dist] at hb
    rw [UniformSpace.Completion.dist_eq, dist_comm]
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hb
  have hyrad (i : ι) : dist (y i : UniformSpace.Completion M) q = t i := by
    rw [← hgy i, dist_comm]
    exact hrad i (t i) (ht i)
  have hsmall (i : ι) : t i ≤ rho n := by
    have hh := dist_triangle (y i : UniformSpace.Completion M) (x n : UniformSpace.Completion M) q
    rw [hyrad] at hh
    exact hh.trans (by dsimp [rho]; linarith only [hball i])
  have hroot : 14 < Real.sqrt (metricScalarAt g (x n)) * dist q (x n : UniformSpace.Completion M) := by
    apply (sq_lt_sq₀ (by norm_num) (mul_nonneg hQ.le dist_nonneg)).mp
    rw [mul_pow, Real.sq_sqrt nk.Q_pos.le]
    norm_num only [show (14 : ℝ) ^ 2 = 196 by norm_num]
    exact hqn
  have hfar (i : ι) : 7 < Real.sqrt (metricScalarAt g (x n)) * t i := by
    have htri := dist_triangle q (y i : UniformSpace.Completion M) (x n : UniformSpace.Completion M)
    rw [dist_comm q (y i : UniformSpace.Completion M), hyrad] at htri
    have hb := (mul_le_mul_of_nonneg_left (hball i) hQ.le)
    have ht' := mul_le_mul_of_nonneg_left htri hQ.le
    rw [mul_div_cancel₀ _ hQ.ne'] at hb
    rw [mul_add] at ht'
    linarith only [hb, ht', hroot]
  have hseparated (i j : ι) (hij : i ≠ j) :
      14 * Real.sin (delta / 4) ≤ Real.sqrt (metricScalarAt g (x n)) * dist (y i) (y j) := by
    by_contra hnsep
    have hlow := hcn i j hij (t i) (ht i) (t j) (ht j) (hsmall i) (hsmall j)
    have hmin : 7 ≤ Real.sqrt (metricScalarAt g (x n)) * min (t i) (t j) := by
      rcases le_total (t i) (t j) with hij | hji
      · rw [min_eq_left hij]; exact (hfar i).le
      · rw [min_eq_right hji]; exact (hfar j).le
    have hside : dist (y i) (y j) ≤ 2 * Real.sin ((delta / 2) / 2) * min (t i) (t j) := by
      apply (mul_le_mul_iff_left₀ hQ).mp
      have hh := mul_le_mul_of_nonneg_left hmin (show 0 ≤ 2 * Real.sin (delta / 4) by positivity)
      rw [show delta / 2 / 2 = delta / 4 by ring]
      linarith only [hh, lt_of_not_ge hnsep]
    have hup := comparisonAngle_le_of_side_le_sin_mul_min (ht i).1 (ht j).1 dist_nonneg
      (theta := delta / 2) ⟨by positivity, by linarith [Real.pi_pos]⟩ hside
    have heq : radialComparisonAngle (fun i => gamma i) i j (t i) (t j) =
        comparisonAngle (t i) (t j) (dist (y i) (y j)) := by
      simp only [radialComparisonAngle, hgy, UniformSpace.Completion.dist_eq]
    rw [heq] at hlow
    exact (not_lt_of_ge hup) hlow
  have hyinj : Function.Injective y := by
    intro i j heq
    by_contra hij
    have hh := hseparated i j hij
    rw [heq, dist_self, mul_zero] at hh
    exact (not_le.mpr (by positivity : 0 < 14 * Real.sin (delta / 4))) hh
  let S : Finset M := Finset.univ.image y
  have hS : (S : Set M) ⊆ nk.map '' (univ ×ˢ {(0 : ℝ)}) := by
    intro z hz
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
    exact hysphere i
  have hSsep : (S : Set M).Pairwise (fun a b =>
      14 * Real.sin (delta / 4) ≤ Real.sqrt (metricScalarAt g (x n)) * dist a b) := by
    intro a ha b hb hab
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
    exact hseparated i j (fun hij => hab (congrArg y hij))
  have hcard := hpack nk hmetric S hS hSsep
  simpa only [S, Finset.card_image_of_injective _ hyinj, Finset.card_univ, Nat.card_eq_fintype_card] using hcard

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open DifferentialGeometry.Toponogov

theorem totallyBounded_limiting_directions_of_convergent_neck_separators
    {M : Type*} [MetricSpace M] [ChartedSpace ThreeSpace M] [IsManifold I3 ∞ M]
    [SigmaCompactSpace M] (g : SmoothRiemannianMetric I3 M)
    (hmetric : ∀ x y : M, edist x y = riemannianEDistOf g x y)
    (hsec : HasNonnegativeSectionalCurvature g)
    {q : UniformSpace.Completion M} (hq : q ∉ range (fun x : M => (x : UniformSpace.Completion M)))
    {r : ℝ} (hcompact : IsCompact (Metric.closedBall q r))
    (hcover : Metric.closedBall q r ⊆ insert q (range (fun x : M => (x : UniformSpace.Completion M))))
    (havoid : ∀ (beta : ℝ → UniformSpace.Completion M) (u v w : ℝ), u < v → v < w →
      (∀ s ∈ Icc u w, ∀ t ∈ Icc u w, dist (beta s) (beta t) = |s - t|) → beta v ≠ q)
    {A : ℕ → Set M} (hA : ∀ n, IsCompact (A n))
    (hlim : ∀ U ∈ 𝓝 q, ∀ᶠ n in atTop,
      (fun x : M => (x : UniformSpace.Completion M)) '' A n ⊆ U)
    (hnhds : insert q (⋃ n, (fun x : M => (x : UniformSpace.Completion M)) '' A n) ∈ 𝓝 q)
    {eps : ℝ} {x : ℕ → M}
    (hnecks : ∀ᶠ N in atTop, ∃ nk : SpatialNeck g eps (x N),
      frontier (⋃ n, A (n + N)) ⊆ nk.map '' (univ ×ˢ {(0 : ℝ)}))
    (hx : Tendsto (fun n => (x n : UniformSpace.Completion M)) atTop (𝓝 q))
    (hscalar : Tendsto (fun n => metricScalarAt g (x n)) atTop atTop)
    (hquant : ∀ᶠ n in atTop, 196 < metricScalarAt g (x n) * dist q (x n : UniformSpace.Completion M) ^ 2)
    {ι : Type*} (L : ι → ℝ) (gamma : ι → C(ℝ, UniformSpace.Completion M))
    (hL : ∀ i, 0 < L i) (hLr : ∀ i, L i < r / 3) (hzero : ∀ i, gamma i 0 = q)
    (hdist : ∀ i, ∀ s ∈ Icc 0 (L i), ∀ t ∈ Icc 0 (L i), dist (gamma i s) (gamma i t) = |s - t|)
    (K : AngleKernel ι) (hK : ∀ i j, K.angle i j = limitingRadialAngle L (fun i => gamma i) i j) :
    let _ := K.metricSpace
    TotallyBounded (univ : Set (Quotient K.setoid)) := by
  classical
  let _ := K.metricSpace
  apply Metric.totallyBounded_of_finset_card_le
  intro eta heta
  obtain ⟨N, hN⟩ := exists_card_bound_of_separated_radial_segments g hmetric hsec hq hcompact hcover havoid
    hA hlim hnhds hnecks hx hscalar hquant (lt_min heta Real.pi_pos) (min_le_right eta Real.pi)
  refine ⟨N, fun S _ hS => ?_⟩
  choose rep hrep using K.classOf_surjective
  have hsep : Pairwise fun i j : S => min eta Real.pi ≤
      limitingRadialAngle (fun i : S => L (rep i)) (fun i : S => gamma (rep i)) i j := by
    intro i j hij
    have hne : (i : Quotient K.setoid) ≠ j := fun h => hij (Subtype.ext h)
    have hh := hS i.property j.property hne
    have heq : dist (i : Quotient K.setoid) (j : Quotient K.setoid) = K.angle (rep i) (rep j) := by
      change K.dist i j = _
      calc
        _ = K.dist (K.classOf (rep i)) (K.classOf (rep j)) := congrArg₂ K.dist (hrep i).symm (hrep j).symm
        _ = _ := K.dist_mk _ _
    change eta ≤ dist (i : Quotient K.setoid) (j : Quotient K.setoid) at hh
    rw [heq, hK] at hh
    exact (min_le_left eta Real.pi).trans hh
  have hh := hN (fun i : S => L (rep i)) (fun i : S => gamma (rep i))
    (fun i => hL (rep i)) (fun i => hLr (rep i)) (fun i => hzero (rep i))
    (fun i => hdist (rep i)) hsep
  simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using hh

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/NeckEndDirections.lean ======

-- ====== begin DifferentialGeometry/Geometry/Neck/FiniteEnd.lean ======
section

noncomputable section

open Filter Set
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open DifferentialGeometry.Geometry.Riemannian.Geodesic

universe u

private theorem exists_homeomorph_annular_end
    {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [T2Space M]
    (ann : ℕ → PartialDiffeomorph IC I3 Cylinder M ∞)
    (eta : ℕ → Sphere 2 ≃ₘ⟮I2, I2⟯ Sphere 2) (F : ℕ → Cylinder → M)
    (hsource : ∀ n, univ ×ˢ Icc (0 : ℝ) 1 ⊆ (ann n).source)
    (hleft : ∀ n p, ann n (p, 0) = F n (p, 0))
    (hright : ∀ n p, ann n (p, 1) = F (n + 1) (eta n p, 0))
    (hcann : ∀ n, IsCompact (ann n '' (univ ×ˢ Icc (0 : ℝ) 1)))
    (hlocalAnn : LocallyFinite (fun n => ann n '' (univ ×ˢ Icc (0 : ℝ) 1)))
    (hsep : ∀ i j, i + 1 < j → Disjoint (ann i '' (univ ×ˢ Icc (0 : ℝ) 1))
      (ann j '' (univ ×ˢ Icc (0 : ℝ) 1)))
    (hinter : ∀ n, (ann (n + 1) '' (univ ×ˢ Icc (0 : ℝ) 1)) ∩
      (ann (n + 1 + 1) '' (univ ×ˢ Icc (0 : ℝ) 1)) =
        F (n + 1 + 1) '' (univ ×ˢ ({0} : Set ℝ)))
    (hfrontTail : frontier (⋃ n, ann (n + 1) '' (univ ×ˢ Icc (0 : ℝ) 1)) =
      F 1 '' (univ ×ˢ ({0} : Set ℝ))) :
    ∃ E : Sphere 2 × Ici (0 : ℝ) ≃ₜ (⋃ n, ann (n + 1) '' (univ ×ˢ Icc (0 : ℝ) 1)),
      ∃ theta : ℕ → Sphere 2 ≃ₜ Sphere 2,
        theta 0 = Homeomorph.refl (Sphere 2) ∧
        (∀ n, theta (n + 1) = (theta n).trans (eta (n + 1)).toHomeomorph) ∧
        (∀ (n : ℕ) (p : Sphere 2) (s : Icc (0 : ℝ) 1),
          (E (p, ⟨n + (s : ℝ), add_nonneg (Nat.cast_nonneg n) s.property.1⟩) : M) =
            ann (n + 1) (theta n p, s)) ∧
        (∀ s : Ici (0 : ℝ), Nonempty (DifferentialGeometry.Topology.SmoothTwoSidedCollar
          I2 I3 (fun p : Sphere 2 => (E (p, s) : M)))) ∧
        ∃ D : Sphere 2 × Ioi (0 : ℝ) ≃ₜ
            interior (⋃ n, ann (n + 1) '' (univ ×ˢ Icc (0 : ℝ) 1)),
          ∀ (p : Sphere 2) (s : Ioi (0 : ℝ)), (D (p, s) : M) =
            (E (p, ⟨s, (show 0 ≤ (s : ℝ) from s.property.le)⟩) : M) := by
  have hlocalShift (k : ℕ) := hlocalAnn.comp_injective
    (g := fun n : ℕ => n + k) (fun _ _ hij => Nat.add_right_cancel hij)
  let unit : Sphere 2 × Icc (0 : ℝ) 1 ≃ₜ (univ ×ˢ Icc (0 : ℝ) 1 : Set Cylinder) :=
    (((Homeomorph.Set.univ (Sphere 2)).symm).prodCongr (Homeomorph.refl _)).trans
      (Homeomorph.Set.prod univ (Icc (0 : ℝ) 1)).symm
  let e (n : ℕ) : Sphere 2 × Icc (0 : ℝ) 1 ≃ₜ
      (ann (n + 1) '' (univ ×ˢ Icc (0 : ℝ) 1)) :=
    unit.trans ((ann (n + 1)).toOpenPartialHomeomorph.homeomorphOfImageSubsetSource
      (hsource (n + 1)) rfl)
  have he (n : ℕ) (p : Sphere 2) (s : Icc (0 : ℝ) 1) :
      (e n (p, s) : M) = ann (n + 1) (p, s) := rfl
  have hseam' (n : ℕ) (p : Sphere 2) : (e n (p, ⟨1, by simp⟩) : M) =
      e (n + 1) ((eta (n + 1)).toHomeomorph p, ⟨0, by simp⟩) := by
    rw [he, he, hright, hleft]
    rfl
  have hinter' (n : ℕ) :
      (ann (n + 1) '' (univ ×ˢ Icc (0 : ℝ) 1)) ∩
        (ann (n + 1 + 1) '' (univ ×ˢ Icc (0 : ℝ) 1)) =
      range (fun p => (e n (p, ⟨1, by simp⟩) : M)) := by
    rw [hinter n]
    ext x
    constructor
    · rintro ⟨⟨p, z⟩, ⟨_, hz⟩, hp⟩
      have hz' : z = 0 := hz
      subst z
      obtain ⟨w, rfl⟩ := (eta (n + 1)).surjective p
      refine ⟨w, ?_⟩
      change (e n (w, ⟨1, by simp⟩) : M) = x
      rw [he, hright]
      exact hp
    · rintro ⟨p, hp⟩
      change (e n (p, ⟨1, by simp⟩) : M) = x at hp
      rw [he, hright] at hp
      exact ⟨(eta (n + 1) p, 0), ⟨mem_univ _, rfl⟩, hp⟩
  obtain ⟨E, theta, htheta0, htheta, hE⟩ :=
    DifferentialGeometry.Topology.exists_homeomorph_iUnion_of_cylinder_chain
      (fun n => ann (n + 1) '' (univ ×ˢ Icc (0 : ℝ) 1)) e
      (fun n => (eta (n + 1)).toHomeomorph) (fun n => (hcann (n + 1)).isClosed)
      (hlocalShift 1) hseam' hinter' (fun i j hij => hsep (i + 1) (j + 1) (Nat.succ_lt_succ hij))
  have hEzero (p : Sphere 2) : (E (p, ⟨0, by norm_num⟩) : M) = F 1 (p, 0) := by
    have hz := hE 0 p ⟨0, by simp⟩
    rw [htheta0] at hz
    simpa only [Nat.cast_zero, zero_add, Homeomorph.refl_apply, he, hleft, id_eq] using hz
  have hfrontE : frontier (⋃ n, ann (n + 1) '' (univ ×ˢ Icc (0 : ℝ) 1)) =
      range (fun p => (E (p, ⟨0, by norm_num⟩) : M)) := by
    rw [hfrontTail]
    ext x
    constructor
    · rintro ⟨⟨p, z⟩, ⟨_, hz⟩, hp⟩
      have hz' : z = 0 := hz
      subst z
      exact ⟨p, (hEzero p).trans hp⟩
    · rintro ⟨p, hp⟩
      exact ⟨(p, 0), ⟨mem_univ _, rfl⟩, (hEzero p).symm.trans hp⟩
  have hthetaSmooth (n : ℕ) : ContMDiff I2 I2 ∞ (theta n) := by
    induction n with
    | zero => rw [htheta0]; exact contMDiff_id
    | succ n ih =>
      rw [htheta]
      exact (eta (n + 1)).contMDiff.comp ih
  have hthetaInverse (n : ℕ) : ContMDiff I2 I2 ∞ (theta n).symm := by
    induction n with
    | zero => rw [htheta0]; exact contMDiff_id
    | succ n ih =>
      rw [htheta]
      exact ih.comp (eta (n + 1)).symm.contMDiff
  let thetaD (n : ℕ) : Sphere 2 ≃ₘ⟮I2, I2⟯ Sphere 2 :=
    { toEquiv := (theta n).toEquiv
      contMDiff_toFun := hthetaSmooth n
      contMDiff_invFun := hthetaInverse n }
  have hsections (s : Ici (0 : ℝ)) :
      Nonempty (DifferentialGeometry.Topology.SmoothTwoSidedCollar
        I2 I3 (fun p : Sphere 2 => (E (p, s) : M))) := by
    let n := Nat.floor (s : ℝ)
    let t : Icc (0 : ℝ) 1 := ⟨(s : ℝ) - n,
      sub_nonneg.mpr (Nat.floor_le s.property),
      by linarith only [Nat.lt_floor_add_one (s : ℝ)]⟩
    have hst : (⟨n + (t : ℝ), add_nonneg (Nat.cast_nonneg n) t.property.1⟩ :
        Ici (0 : ℝ)) = s := by
      apply Subtype.ext
      change (n : ℝ) + ((s : ℝ) - n) = s
      ring
    have heq : (fun p : Sphere 2 => (E (p, s) : M)) =
        fun p => ann (n + 1) (theta n p, (t : ℝ)) := by
      funext p
      rw [← hst]
      exact (hE n p t).trans (he n (theta n p) t)
    let O : TopologicalSpace.Opens Cylinder := ⟨(ann (n + 1)).source, (ann (n + 1)).open_source⟩
    let Φ := DifferentialGeometry.PartialDiffeomorph.toOpensDiffeo
      (ann (n + 1)) (U := O) (subset_refl _)
    obtain ⟨c, _, _, _⟩ :=
      DifferentialGeometry.Topology.exists_smoothTwoSidedCollar_of_reparametrized_product_chart_graph
        O _ Φ (fun _ => (t : ℝ)) contMDiff_const
        (fun p => hsource (n + 1) ⟨mem_univ _, t.property⟩)
        (fun p : Sphere 2 => (E (p, s) : M)) (thetaD n)
        (fun p => congrFun heq p) (r := 1) zero_lt_one
    exact ⟨c⟩
  let D := E.restrictProdIoi hfrontE
  exact ⟨E, theta, htheta0, htheta,
    (fun n p s => (hE n p s).trans (he n (theta n p) s)), hsections,
    D, fun p s => E.restrictProdIoi_apply_coe hfrontE p s⟩

private theorem pathConnectedSpace_of_cylinder_homeomorph
    {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [ConnectedSpace (Sphere 2)] (W : TopologicalSpace.Opens M)
    (D : Sphere 2 × Ioi (0 : ℝ) ≃ₜ W) : PathConnectedSpace W := by
  let _ : ConnectedSpace (Ioi (0 : ℝ)) := isConnected_iff_connectedSpace.mp isConnected_Ioi
  let _ : ConnectedSpace W := D.surjective.connectedSpace D.continuous
  let _ : LocallyPathConnectedSpace W := ChartedSpace.locallyPathConnectedSpace ThreeSpace W
  exact pathConnectedSpace_iff_connectedSpace.mpr inferInstance

private theorem exists_restricted_neck
    {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [IsManifold I3 ∞ M] [T2Space M]
    (g : SmoothRiemannianMetric I3 M) (W : TopologicalSpace.Opens M)
    {eps : ℝ} (x : W) (nk : SpatialNeck g eps (x : M))
    (hmap : nk.map '' (univ ×ˢ Ioo (-eps⁻¹) eps⁻¹) ⊆ (W : Set M)) :
    ∃ nkW : SpatialNeck (g.restrictOpen W) eps x,
      nkW.map.source = nk.map.source ∩ nk.map ⁻¹' (W : Set M) ∧
      (∀ y ∈ univ ×ˢ Ioo (-eps⁻¹) eps⁻¹, (nkW.map y : M) = nk.map y) ∧
      ∀ y : W, nkW.map.symm y = nk.map.symm (y : M) := by
  refine ⟨nk.restrictOpen (U := W) (x := x) hmap,
    SpatialNeck.restrictOpen_map_source (U := W) (x := x) nk hmap, ?_,
    SpatialNeck.restrictOpen_map_symm (U := W) (x := x) nk hmap⟩
  exact fun y hy => SpatialNeck.restrictOpen_map_coe (U := W) (x := x) nk hmap
    (hmap ⟨y, hy, rfl⟩)

private theorem scalar_distance_lower_bound_of_mem_neck_ball
    {M : Type*} [MetricSpace M] [ChartedSpace ThreeSpace M] [IsManifold I3 ∞ M]
    (g : SmoothRiemannianMetric I3 M)
    (hM : ∀ x y : M, edist x y = riemannianEDistOf g x y)
    {eps : ℝ} {x : M} (nk : SpatialNeck g eps x) (hsmall : eps ≤ 1 / 8646)
    (q : UniformSpace.Completion M)
    (hcenter : eps⁻¹ ^ 2 ≤ metricScalarAt g x * dist q (x : UniformSpace.Completion M) ^ 2)
    {y : M} (hy : y ∈ nk.map '' (univ ×ˢ Ioo (-eps⁻¹) eps⁻¹))
    (hball : y ∈ riemannianClosedBallOf g x
      ((3 * eps⁻¹ / 100) / Real.sqrt (metricScalarAt g x))) :
    eps⁻¹ ^ 2 / 8 ≤ metricScalarAt g y * dist q (y : UniformSpace.Completion M) ^ 2 := by
  have hip : 0 ≤ eps⁻¹ := (inv_pos.mpr nk.eps_pos).le
  change riemannianEDistOf g x y ≤ ENNReal.ofReal
    ((3 * eps⁻¹ / 100) / Real.sqrt (metricScalarAt g x)) at hball
  rw [← hM, edist_dist] at hball
  have hb := (ENNReal.ofReal_le_ofReal_iff (div_nonneg
    (div_nonneg (mul_nonneg (by norm_num) hip) (by norm_num)) (Real.sqrt_nonneg _))).mp hball
  have hnear : dist x y ≤ eps⁻¹ / (2 * Real.sqrt (metricScalarAt g x)) := by
    apply hb.trans
    simpa only [div_div] using div_le_div_of_nonneg_right
      (show 3 * eps⁻¹ / 100 ≤ eps⁻¹ / 2 by linarith only [hip])
      (Real.sqrt_nonneg (metricScalarAt g x))
  have hlow := nk.scalar_distance_lower_bound
    (by linarith only [hsmall] : eps ≤ 1 / 4323) q hcenter hy hnear
  apply le_trans _ hlow
  have hfactor : (1 : ℝ) / 2 ≤ 1 - 4323 * eps := by linarith only [hsmall]
  nlinarith only [mul_le_mul_of_nonneg_right hfactor (sq_nonneg eps⁻¹)]

private theorem axis_mem_interior_of_frontier_eq_central_sphere
    {M : Type*} [MetricSpace M] [ChartedSpace ThreeSpace M] [IsManifold I3 ∞ M]
    (metric : SmoothRiemannianMetric I3 M)
    (hmetric : ∀ x y : M, edist x y = riemannianEDistOf metric x y)
    {r eps : ℝ} (hsmall : eps < 1 / 1000000)
    (gamma : C(Ico 0 r, M)) (hgamma : Isometry gamma)
    (a b : Ico (0 : ℝ) r) (hab : (a : ℝ) < b)
    (nk : SpatialNeck metric eps (gamma a))
    (hstep : (b : ℝ) - a = (eps⁻¹ / 40) / Real.sqrt (metricScalarAt metric (gamma a)))
    {U : Set M} (hfront : frontier U = nk.map '' (univ ×ˢ {(0 : ℝ)}))
    (hstart : gamma b ∈ interior U) :
    ∀ v : Ico (0 : ℝ) r, (b : ℝ) ≤ v → gamma v ∈ interior U := by
  have hI : IsPreconnected (Ici b) := by
    apply Topology.IsInducing.subtypeVal.isPreconnected_image.mp
    have heq : Subtype.val '' Ici b = Ico (b : ℝ) r := by
      ext v
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨hw, w.property.2⟩
      · intro hv
        exact ⟨⟨v, b.property.1.trans hv.1, hv.2⟩, hv.1, rfl⟩
    rw [heq]
    exact isPreconnected_Ico
  have hP : IsPreconnected (gamma '' Ici b) := hI.image _ gamma.continuous.continuousOn
  have havoid : Disjoint (gamma '' Ici b) (frontier U) := by
    apply Set.disjoint_left.mpr
    rintro z ⟨v, hv, rfl⟩ hz
    rw [hfront] at hz
    have hb := nk.central_sphere_subset_closedBall hz
    change riemannianEDistOf metric (gamma a) (gamma v) ≤
      ENNReal.ofReal (7 / Real.sqrt (metricScalarAt metric (gamma a))) at hb
    rw [← hmetric, hgamma.edist_eq, edist_dist, Subtype.dist_eq, Real.dist_eq] at hb
    rw [abs_of_nonpos (sub_nonpos.mpr (hab.le.trans hv)), neg_sub] at hb
    have hreal := (ENNReal.ofReal_le_ofReal_iff
      (div_nonneg (by norm_num : (0 : ℝ) ≤ 7) (Real.sqrt_nonneg _))).mp hb
    have hi : (1000000 : ℝ) < eps⁻¹ :=
      (lt_inv_comm₀ (by norm_num) nk.eps_pos).mpr (by simpa only [one_div] using hsmall)
    have hnum : (7 : ℝ) < eps⁻¹ / 40 := by linarith only [hi]
    have hd := div_lt_div_of_pos_right hnum (Real.sqrt_pos.mpr nk.Q_pos)
    change (v : ℝ) - a ≤ _ at hreal
    have hv' : (b : ℝ) ≤ v := hv
    linarith only [hv', hreal, hd, hstep]
  have hsub := DifferentialGeometry.Topology.subset_interior_of_isPreconnected_of_disjoint_frontier
    hP havoid ⟨gamma b, ⟨b, show b ≤ b from le_rfl, rfl⟩, hstart⟩
  exact fun v hv => hsub ⟨v, hv, rfl⟩

private theorem inv_sq_div_eight_gt_of_small {alpha : ℝ}
    (ha : 0 < alpha) (hsmall : alpha < 1 / 2000000) :
    196 < ((2 * alpha)⁻¹) ^ 2 / 8 := by
  have hlarge : 40 < (2 * alpha)⁻¹ := by
    rw [← one_div]
    apply (lt_div_iff₀ (mul_pos (by norm_num) ha)).mpr
    linarith only [hsmall]
  have hsq := (sq_lt_sq₀ (by norm_num : 0 ≤ (40 : ℝ))
    (by positivity : 0 ≤ (2 * alpha)⁻¹)).mpr hlarge
  norm_num only [show (40 : ℝ) ^ 2 = 1600 by norm_num] at hsq
  linarith only [hsq]

private theorem exists_restricted_completion_endpoint
    {M : Type u} [MetricSpace M] [ChartedSpace ThreeSpace M]
    [IsManifold I3 ∞ M]
    (g : SmoothRiemannianMetric I3 M)
    (hM : ∀ x y : M, edist x y = riemannianEDistOf g x y)
    (hsec : ∀ (x : M) (v w : TangentSpace I3 x), 0 ≤ metricRm04StandardAt g x v w w v)
    (W : TopologicalSpace.Opens M) (D : Sphere 2 × Ioi (0 : ℝ) ≃ₜ W)
    [ConnectedSpace (Sphere 2)]
    {a b : ℝ} (hab : a < b) (γ : C(Ico a b, W))
    (hγ : ∀ v w, riemannianEDistOf (g.restrictOpen W) (γ v) (γ w) = edist v w)
    (q : UniformSpace.Completion M)
    (hq : Tendsto (fun t => ((γ t : M) : UniformSpace.Completion M))
      (comap (Subtype.val : Ico a b → ℝ) (𝓝 b)) (𝓝 q))
    (hmissing : q ∉ range (fun x : M => (x : UniformSpace.Completion M)))
    {eps : ℝ} (hsmall : eps < 1 / 4323) (t : ℕ → Ico a b) (ht : Tendsto (fun n => (t n : ℝ)) atTop (𝓝 b))
    (hscalarAmbient : Tendsto (fun n => metricScalarAt g (γ (t n) : M)) atTop atTop)
    (regions : ℕ → Set M) (hregions : ∀ n, IsCompact (regions n))
    (hregionsW : ∀ n, regions n ⊆ (W : Set M))
    (nk : ∀ n, SpatialNeck g eps (γ (t n) : M))
    (hregionsNeck : ∀ n, regions n ⊆ (nk n).map '' (univ ×ˢ Ioo (-eps⁻¹) eps⁻¹))
    (hwindow : ∀ᶠ n in atTop, (nk n).map '' (univ ×ˢ Ioo (-eps⁻¹) eps⁻¹) ⊆ (W : Set M))
    (B : Set M) (hB : IsCompact B)
    (hBcover : ∀ x : W, (x : M) ∉ ⋃ n, regions n → (x : M) ∈ B)
    (hfrontRegions : ∀ N, frontier (⋃ n, regions (n + N)) ⊆
      (nk N).map '' (univ ×ˢ {(0 : ℝ)}))
    (hcenters : ∀ n, (γ (t n) : M) ∈ regions n)
    {c : ℝ} (hc : 196 < c) (hquant : ∀ n, ∀ x ∈ regions n,
      c ≤ metricScalarAt g x * dist q (x : UniformSpace.Completion M) ^ 2) :
    ∃ hW : PathConnectedSpace W,
    let _ : PathConnectedSpace W := hW
    let A (n : ℕ) : Set W := (Subtype.val : W → M) ⁻¹' regions n
    let mW : MetricSpace W :=
      let _ : PseudoMetricSpace W := (g.restrictOpen W).toPseudoMetricSpace
      MetricSpace.ofT0PseudoMetricSpace W
    let _ : PseudoMetricSpace W := mW.toPseudoMetricSpace
    let _ : UniformSpace W := mW.toPseudoMetricSpace.toUniformSpace
    let eW : PseudoEMetricSpace W :=
      @PseudoMetricSpace.toPseudoEMetricSpace W mW.toPseudoMetricSpace
    let : WeakPseudoEMetricSpace W := @PseudoEMetricSpace.toWeakPseudoEMetricSpace W eW
    ∃ qW : UniformSpace.Completion W,
      Tendsto (fun t => (γ t : UniformSpace.Completion W))
        (comap (Subtype.val : Ico a b → ℝ) (𝓝 b)) (𝓝 qW) ∧
      (∀ t : Ico a b, dist qW (γ t : UniformSpace.Completion W) = b - t) ∧
      qW ∉ range (fun x : W => (x : UniformSpace.Completion W)) ∧
      UniformSpace.Completion.map (Subtype.val : W → M) qW = q ∧
      Topology.IsOpenEmbedding (fun x : W => (x : UniformSpace.Completion W)) ∧
      (∀ U ∈ 𝓝 qW, ∀ᶠ n in atTop, (fun x : W => (x : UniformSpace.Completion W)) '' A n ⊆ U) ∧
      IsCompact (insert qW (⋃ n, (fun x : W => (x : UniformSpace.Completion W)) '' A n)) ∧
      insert qW (⋃ n, (fun x : W => (x : UniformSpace.Completion W)) '' A n) ∈ 𝓝 qW ∧
      Tendsto (fun x : W => metricScalarAt (g.restrictOpen W) x)
        (comap (fun x : W => (x : UniformSpace.Completion W)) (𝓝 qW)) atTop ∧
      (∀ n, ∀ x ∈ A n, c ≤ metricScalarAt (g.restrictOpen W) x *
        dist qW (x : UniformSpace.Completion W) ^ 2) ∧
      (∀ (β : ℝ → UniformSpace.Completion W) (u v w : ℝ), u < v → v < w →
        (∀ s ∈ Icc u w, ∀ t ∈ Icc u w, dist (β s) (β t) = |s - t|) → β v ≠ qW) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
        metricScalarAt g (γ (t n) : M) * (b - (t n : ℝ)) ^ 2 ≤ C) ∧
      ∃ delta : ℝ, 0 < delta ∧ IsCompact (Metric.closedBall qW delta) ∧
        Metric.closedBall qW delta ⊆ insert qW (range (fun x : W => (x : UniformSpace.Completion W))) ∧
        Nonempty (DifferentialGeometry.Toponogov.PuncturedConeApproximation qW delta) ∧
        (∀ eps > 0, ∃ d ∈ Ioo 0 (delta / 3), ∃ A : Finset C(ℝ, UniformSpace.Completion W),
          (∀ ray ∈ A, ray 0 = qW ∧
            ∀ s ∈ Icc 0 d, ∀ t ∈ Icc 0 d, dist (ray s) (ray t) = |s - t|) ∧
          ∀ s ∈ Ioc 0 d, ∀ x : W, dist (x : UniformSpace.Completion W) qW = s →
            ∃ ray ∈ A, dist (x : UniformSpace.Completion W) (ray s) < eps * s) ∧
        ∀ {ι : Type u} (len : ι → ℝ) (ray : ι → C(ℝ, UniformSpace.Completion W)),
          (∀ i, 0 < len i) → (∀ i, len i < delta / 3) → (∀ i, ray i 0 = qW) →
          (∀ i, ∀ s ∈ Icc 0 (len i), ∀ t ∈ Icc 0 (len i),
            dist (ray i s) (ray i t) = |s - t|) →
          ∃ K : DifferentialGeometry.Toponogov.AngleKernel ι,
            (∀ i j, K.angle i j = DifferentialGeometry.Toponogov.limitingRadialAngle
              len (fun i => ray i) i j) ∧
            let _ := K.metricSpace
            TotallyBounded (univ : Set (Quotient K.setoid)) ∧
              CompactSpace (UniformSpace.Completion (Quotient K.setoid)) := by
  let hW := pathConnectedSpace_of_cylinder_homeomorph W D
  let _ : PathConnectedSpace W := hW
  refine ⟨hW, ?_⟩
  let A (n : ℕ) : Set W := (Subtype.val : W → M) ⁻¹' regions n
  have hA (n : ℕ) : IsCompact (A n) := by
    apply Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
    have heq : Subtype.val '' A n = regions n := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact hy
      · intro hx
        exact ⟨⟨x, hregionsW n hx⟩, hx, rfl⟩
    rw [heq]
    exact hregions n
  have hnecks : ∀ᶠ n in atTop, ∃ neck : SpatialNeck (g.restrictOpen W) eps (γ (t n)),
      A n ⊆ neck.map '' (univ ×ˢ Ioo (-eps⁻¹) eps⁻¹) := by
    filter_upwards [hwindow] with n hn
    let neck := (nk n).restrictOpen (U := W) (x := γ (t n)) hn
    refine ⟨neck, ?_⟩
    intro y hy
    obtain ⟨z, hz, hzy⟩ := hregionsNeck n hy
    refine ⟨z, hz, Subtype.ext ?_⟩
    exact (SpatialNeck.restrictOpen_map_coe (U := W) (x := γ (t n)) (nk n) hn
      (hn ⟨z, hz, rfl⟩)).trans hzy
  have hBcover (x : W) (hx : x ∉ ⋃ n, A n) : (x : M) ∈ B := by
    apply hBcover x
    intro hz
    obtain ⟨n, hn⟩ := mem_iUnion.mp hz
    exact hx (mem_iUnion.mpr ⟨n, hn⟩)
  let mW : MetricSpace W :=
    let _ : PseudoMetricSpace W := (g.restrictOpen W).toPseudoMetricSpace
    MetricSpace.ofT0PseudoMetricSpace W
  let _ : PseudoMetricSpace W := mW.toPseudoMetricSpace
  let _ : UniformSpace W := mW.toPseudoMetricSpace.toUniformSpace
  let eW : PseudoEMetricSpace W :=
    @PseudoMetricSpace.toPseudoEMetricSpace W mW.toPseudoMetricSpace
  let : PseudoEMetricSpace W := eW
  let : WeakPseudoEMetricSpace W := @PseudoEMetricSpace.toWeakPseudoEMetricSpace W eW
  let : EDist W := eW.toEDist
  have hscalar : Tendsto (fun n => metricScalarAt (g.restrictOpen W) (γ (t n))) atTop atTop := by
    simpa only [metricScalarAt_restrictOpen] using hscalarAmbient
  have hmetricW (x y : W) : edist x y = riemannianEDistOf (g.restrictOpen W) x y :=
    (g.restrictOpen W).toPseudoMetricSpace_edist x y
  have hγ' : Isometry (γ : Ico a b → W) := by
    intro v w
    rw [hmetricW]
    exact hγ v w
  obtain ⟨qW, hqW, hdistW⟩ := Geometry.exists_completion_endpoint_of_isometry hab hγ'
  have hi : LipschitzWith 1 (Subtype.val : W → M) := by
    intro x y
    rw [ENNReal.coe_one, one_mul, hM, hmetricW]
    exact riemannianEDistOf_le_restrictOpen g W x y
  have hmap : UniformSpace.Completion.map (Subtype.val : W → M) qW = q := by
    let l : Filter (Ico a b) := comap Subtype.val (𝓝 b)
    have hne : NeBot (map (Subtype.val : Ico a b → ℝ) l) := by
      rw [map_comap_setCoe_val]
      exact right_nhdsWithin_Ico_neBot hab
    let _ : NeBot l := hne.of_map
    have hcomp := (UniformSpace.Completion.continuous_map (f := (Subtype.val : W → M))).continuousAt.tendsto.comp hqW
    have heq : Tendsto (fun t => ((γ t : M) : UniformSpace.Completion M)) l
        (𝓝 (UniformSpace.Completion.map (Subtype.val : W → M) qW)) := by
      apply hcomp.congr'
      exact Eventually.of_forall fun t => UniformSpace.Completion.map_coe hi.uniformContinuous (γ t)
    exact tendsto_nhds_unique heq hq
  have hmissingW : qW ∉ range (fun x : W => (x : UniformSpace.Completion W)) := by
    rintro ⟨x, rfl⟩
    rw [UniformSpace.Completion.map_coe hi.uniformContinuous] at hmap
    exact hmissing ⟨x, hmap⟩
  have hquantW (n : ℕ) (x : W) (hx : x ∈ A n) :
      c ≤ metricScalarAt (g.restrictOpen W) x * dist qW (x : UniformSpace.Completion W) ^ 2 := by
    have hnonneg : 0 ≤ metricScalarAt g (x : M) :=
      (mul_nonneg (show 0 ≤ 1 - 4323 * eps by linarith only [hsmall]) (nk n).Q_pos.le).trans
        ((nk n).scalar_bounds_on_image_window (hregionsNeck n hx)).1
    have hdist := hi.completion_map.dist_le_mul qW (x : UniformSpace.Completion W)
    rw [hmap, UniformSpace.Completion.map_coe hi.uniformContinuous, NNReal.coe_one, one_mul] at hdist
    rw [metricScalarAt_restrictOpen]
    exact (hquant n (x : M) hx).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg hdist 2) hnonneg)
  let radius (n : ℕ) := (eps⁻¹ + 6) * Real.sqrt (1 + eps) /
    Real.sqrt (metricScalarAt (g.restrictOpen W) (γ (t n)))
  have hradius : Tendsto radius atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hscalar)
  have hbound : Tendsto (fun n => b - (t n : ℝ) + radius n) atTop (𝓝 0) := by
    simpa only [sub_self, zero_add] using ((tendsto_const_nhds (x := b)).sub ht).add hradius
  have hregion : ∀ U ∈ 𝓝 qW, ∀ᶠ n in atTop,
      (fun x : W => (x : UniformSpace.Completion W)) '' A n ⊆ U := by
    intro U hU
    obtain ⟨delta, hdelta, hball⟩ := Metric.mem_nhds_iff.mp hU
    filter_upwards [hnecks, hbound.eventually (eventually_lt_nhds hdelta)] with n hn hsmall
    obtain ⟨nk, hnk⟩ := hn
    rintro z ⟨y, hy, rfl⟩
    apply hball
    have hb := nk.image_window_subset_ball (hnk hy)
    change riemannianEDistOf (g.restrictOpen W) (γ (t n)) y < ENNReal.ofReal (radius n) at hb
    rw [← hmetricW, edist_dist] at hb
    have hdist : dist (γ (t n)) y < radius n :=
      (ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg).mp hb
    have htri := dist_triangle qW (γ (t n) : UniformSpace.Completion W) (y : UniformSpace.Completion W)
    rw [hdistW, UniformSpace.Completion.dist_eq] at htri
    change dist (y : UniformSpace.Completion W) qW < delta
    rw [dist_comm]
    linarith
  have hcompact := isCompact_insert_iUnion_of_eventually_subset
    (fun n => (hA n).image (UniformSpace.Completion.continuous_coe W))
    (fun U hU => by simpa only [Nat.cofinite_eq_atTop] using hregion U hU)
  let K : Set (UniformSpace.Completion W) :=
    insert qW (⋃ n, (fun x : W => (x : UniformSpace.Completion W)) '' A n)
  let V : Set (UniformSpace.Completion W) :=
    UniformSpace.Completion.map (Subtype.val : W → M) ⁻¹'
      ((fun x : M => (x : UniformSpace.Completion M)) '' B)ᶜ
  have hV : IsOpen V :=
    ((hB.image (UniformSpace.Completion.continuous_coe M)).isClosed.isOpen_compl).preimage
      (UniformSpace.Completion.continuous_map (f := (Subtype.val : W → M)))
  have hqV : qW ∈ V := by
    change UniformSpace.Completion.map (Subtype.val : W → M) qW ∉ _
    rw [hmap]
    rintro ⟨x, _, hx⟩
    exact hmissing ⟨x, hx⟩
  have hVK : V ⊆ K := by
    apply (UniformSpace.Completion.denseRange_coe.open_subset_closure_inter hV).trans
    apply closure_minimal _ hcompact.isClosed
    rintro z ⟨hz, x, rfl⟩
    have hx : x ∈ ⋃ n, A n := by
      by_contra hx
      apply hz
      rw [UniformSpace.Completion.map_coe hi.uniformContinuous]
      exact ⟨(x : M), hBcover x hx, rfl⟩
    obtain ⟨n, hn⟩ := mem_iUnion.mp hx
    exact mem_insert_of_mem _ (mem_iUnion.mpr ⟨n, ⟨x, hn, rfl⟩⟩)
  have hKnhds : K ∈ 𝓝 qW := mem_of_superset (hV.mem_nhds hqV) hVK
  have hcoeOpen : Topology.IsOpenEmbedding (fun x : W => (x : UniformSpace.Completion W)) := by
    let _ : LocallyCompactSpace W := ChartedSpace.locallyCompactSpace ThreeSpace W
    exact (UniformSpace.Completion.isDenseEmbedding_coe).isOpenEmbedding
  have hfrontNecks : ∀ᶠ N in atTop, ∃ neck : SpatialNeck (g.restrictOpen W) eps (γ (t N)),
      frontier (⋃ n, A (n + N)) ⊆ neck.map '' (univ ×ˢ {(0 : ℝ)}) := by
    filter_upwards [hwindow] with N hN
    let neck := (nk N).restrictOpen (U := W) (x := γ (t N)) hN
    have hfrontW (x : W) (hx : x ∈ frontier (⋃ n, A (n + N))) :
        x ∈ neck.map '' (univ ×ˢ {(0 : ℝ)}) := by
      have hxM : (x : M) ∈ frontier (⋃ n, regions (n + N)) := by
        change x ∈ (Subtype.val : W → M) ⁻¹' frontier (⋃ n, regions (n + N))
        rw [W.isOpenEmbedding'.isOpenMap.preimage_frontier_eq_frontier_preimage
          continuous_subtype_val, preimage_iUnion]
        exact hx
      obtain ⟨z, hz, hzx⟩ := hfrontRegions N hxM
      refine ⟨z, hz, Subtype.ext ?_⟩
      exact (SpatialNeck.restrictOpen_map_coe (U := W) (x := γ (t N)) (nk N) hN
        (hzx.symm ▸ x.property)).trans hzx
    exact ⟨neck, hfrontW⟩
  have hshort : ∀ᶠ N in atTop, ∀ x ∈ frontier (⋃ n, A (n + N)),
      ∀ y ∈ frontier (⋃ n, A (n + N)),
        dist (x : UniformSpace.Completion W) (y : UniformSpace.Completion W) <
          dist (x : UniformSpace.Completion W) qW + dist qW (y : UniformSpace.Completion W) := by
    filter_upwards [hfrontNecks] with N hN
    obtain ⟨neck, hfrontW⟩ := hN
    intro x hx y hy
    exact neck.central_sphere_dist_lt_endpoint_sum hmetricW qW
      (hc.trans_le (hquantW N (γ (t N)) (hcenters N))) (hfrontW hx) (hfrontW hy)
  have havoid := Metric.ne_of_minimizing_of_convergent_separators hcoeOpen hmissingW hA
    hregion hKnhds hshort
  have hscalarW : Tendsto (fun x : W => metricScalarAt (g.restrictOpen W) x)
      (comap (fun x : W => (x : UniformSpace.Completion W)) (𝓝 qW)) atTop := by
    have hlower : Tendsto (fun n => (1 - 4323 * eps) *
        metricScalarAt (g.restrictOpen W) (γ (t n))) cofinite atTop := by
      simpa only [Nat.cofinite_eq_atTop] using
        hscalar.const_mul_atTop (show 0 < 1 - 4323 * eps by linarith)
    have hbounds : ∀ᶠ n in cofinite, ∀ x ∈ A n,
        (1 - 4323 * eps) * metricScalarAt (g.restrictOpen W) (γ (t n)) ≤
          metricScalarAt (g.restrictOpen W) x := by
      rw [Nat.cofinite_eq_atTop]
      filter_upwards [hnecks] with n hn
      obtain ⟨nk, hnk⟩ := hn
      exact fun x hx => (nk.scalar_bounds_on_image_window (hnk hx)).1
    have hT := tendsto_atTop_of_compact_cover hA hlower hbounds
    apply hT.mono_left
    apply le_inf ((UniformSpace.Completion.continuous_coe W).comap_nhds_le_cocompact hmissingW)
    apply le_principal_iff.mpr
    filter_upwards [preimage_mem_comap hKnhds] with x hx
    change (x : UniformSpace.Completion W) ∈
      insert qW (⋃ n, (fun y : W => (y : UniformSpace.Completion W)) '' A n) at hx
    rcases hx with hx | hx
    · exact False.elim (hmissingW ⟨x, hx⟩)
    · obtain ⟨n, y, hy, heq⟩ := mem_iUnion.mp hx
      have hxy : y = x := UniformSpace.Completion.coe_injective W heq
      exact mem_iUnion.mpr ⟨n, hxy ▸ hy⟩
  have hball : ∃ delta : ℝ, 0 < delta ∧ IsCompact (Metric.closedBall qW delta) ∧
      Metric.closedBall qW delta ⊆ insert qW
        (range (fun x : W => (x : UniformSpace.Completion W))) := by
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hKnhds
    have hclosedSub : Metric.closedBall qW (r / 2) ⊆ K := by
      intro z hz
      apply hsub
      exact Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hz) (by linarith))
    refine ⟨r / 2, by positivity, hcompact.of_isClosed_subset Metric.isClosed_closedBall hclosedSub, ?_⟩
    intro z hz
    rcases hclosedSub hz with rfl | hz
    · exact Or.inl rfl
    · obtain ⟨n, hn⟩ := mem_iUnion.mp hz
      obtain ⟨x, _, hx⟩ := hn
      exact mem_insert_of_mem _ ⟨x, hx⟩
  let _ : LocallyCompactSpace (Ioi (0 : ℝ)) := isOpen_Ioi.locallyCompactSpace
  let _ : SigmaCompactSpace W := isSigmaCompact_univ_iff.mp (by
    simpa only [D.surjective.range_eq] using isSigmaCompact_range D.continuous)
  have hsecW : DifferentialGeometry.Geometry.HasNonnegativeSectionalCurvature (g.restrictOpen W) := by
    apply (DifferentialGeometry.Geometry.hasNonnegativeSectionalCurvature_iff _).mpr
    intro x v w
    rw [metricRm04StandardAt_restrictOpen]
    exact hsec x _ _
  have hcentersT : Tendsto (fun n => (γ (t n) : UniformSpace.Completion W)) atTop (𝓝 qW) :=
    hqW.comp (tendsto_comap_iff.mpr ht)
  have hupper : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
      metricScalarAt g (γ (t n) : M) * (b - (t n : ℝ)) ^ 2 ≤ C := by
    obtain ⟨delta, hdelta, hcompactBall, hcoverBall⟩ := hball
    obtain ⟨C, hC, hbound⟩ := exists_scalar_distance_upper_bound_of_convergent_neck_separators
      (g.restrictOpen W) hmetricW hsecW hmissingW hdelta hcompactBall hcoverBall havoid
      hA hregion hKnhds hfrontNecks hcentersT hscalar
    refine ⟨C, hC, ?_⟩
    simpa only [metricScalarAt_restrictOpen, hdistW] using hbound
  obtain ⟨delta, hdelta, hcompactBall, hcoverBall⟩ := hball
  have hdir : ∀ {ι : Type u} (len : ι → ℝ) (ray : ι → C(ℝ, UniformSpace.Completion W)),
    (∀ i, 0 < len i) → (∀ i, len i < delta / 3) → (∀ i, ray i 0 = qW) →
    (∀ i, ∀ s ∈ Icc 0 (len i), ∀ t ∈ Icc 0 (len i),
      dist (ray i s) (ray i t) = |s - t|) →
    ∃ K : DifferentialGeometry.Toponogov.AngleKernel ι,
      (∀ i j, K.angle i j = DifferentialGeometry.Toponogov.limitingRadialAngle
        len (fun i => ray i) i j) ∧
      let _ := K.metricSpace
      TotallyBounded (univ : Set (Quotient K.setoid)) ∧
        CompactSpace (UniformSpace.Completion (Quotient K.setoid)) := by
    intro ι len ray hlen hlenr hzero hmin
    have hrad : DifferentialGeometry.Toponogov.IsRadialFamily qW len (fun i => ray i) := by
      intro i s hs
      simpa only [hzero, sub_zero, abs_of_pos hs.1, dist_comm qW] using
        hmin i s ⟨hs.1.le, hs.2⟩ 0 ⟨le_rfl, (hlen i).le⟩
    have hmono (i j : ι) := DifferentialGeometry.Toponogov.radialComparisonAngle_nonincreasing_of_completion_segments
      (g.restrictOpen W) hmetricW hsecW hmissingW hcompactBall hcoverBall havoid
      hlen hlenr hzero hmin i j
    let K := DifferentialGeometry.Toponogov.limitingRadialAngleKernel qW len (fun i => ray i)
      hlen hrad (fun i s hs t ht => hmin i s ⟨hs.1.le, hs.2⟩ t ⟨ht.1.le, ht.2⟩)
      (fun i j _ => hmono i j)
    have hK (i j : ι) : K.angle i j =
        DifferentialGeometry.Toponogov.limitingRadialAngle len (fun i => ray i) i j := rfl
    refine ⟨K, hK, ?_⟩
    let _ := K.metricSpace
    have htb := totallyBounded_limiting_directions_of_convergent_neck_separators
      (g.restrictOpen W) hmetricW hsecW hmissingW hcompactBall hcoverBall havoid
      hA hregion hKnhds hfrontNecks hcentersT hscalar
      (Eventually.of_forall (fun n => hc.trans_le (hquantW n (γ (t n)) (hcenters n))))
      len ray hlen hlenr hzero hmin K hK
    exact ⟨htb, Metric.compactSpace_completion_of_totallyBounded htb⟩
  refine ⟨qW, hqW, hdistW, hmissingW, hmap, hcoeOpen, hregion, hcompact, hKnhds,
    hscalarW, hquantW, havoid, hupper, delta, hdelta, hcompactBall, hcoverBall, ?_, ?_, hdir⟩
  · apply DifferentialGeometry.Toponogov.exists_punctured_annulus_cone_approximation
      (g.restrictOpen W) hmetricW hsecW hmissingW hdelta hcompactBall hcoverBall havoid
    intro ι len ray hlen hlenr hzero hmin
    obtain ⟨K, hK, htb, _⟩ := hdir len ray hlen hlenr hzero hmin
    exact ⟨K, hK, htb⟩
  · intro eps heps
    apply DifferentialGeometry.Toponogov.exists_radial_sphere_nets_of_totallyBounded_limiting_directions
      (g.restrictOpen W) hmetricW hdelta hcompactBall hcoverBall ?_ heps
    intro ι len ray hlen hlenr hzero hmin
    obtain ⟨K, hK, htb, _⟩ := hdir len ray hlen hlenr hzero hmin
    exact ⟨K, hK, htb⟩


theorem exists_spatialNeck_sequence_with_punctured_completion
    {M : Type u} [MetricSpace M] [ChartedSpace ThreeSpace M] [IsManifold I3 ∞ M]
    (metric : SmoothRiemannianMetric I3 M)
    (hmetric : ∀ x y : M, edist x y = riemannianEDistOf metric x y)
    {b alpha : ℝ} (hb : 0 < b) (ha : 0 < alpha) (hsmall : alpha < 1 / 2000000)
    (hsec : ∀ (x : M) (v w : TangentSpace I3 x),
      0 ≤ metricRm04StandardAt metric x v w w v)
    (g : C(Ico 0 b, M)) (hg : Isometry g)
    (hblow : Tendsto (fun t => metricScalarAt metric (g t))
      (comap (Subtype.val : Ico 0 b → ℝ) (𝓝 b)) atTop)
    (q : UniformSpace.Completion M)
    (hq : Tendsto (fun t => (g t : UniformSpace.Completion M))
      (comap (Subtype.val : Ico 0 b → ℝ) (𝓝 b)) (𝓝 q))
    (hnecks : ∀ᶠ tau : Ico 0 b in comap (Subtype.val : Ico 0 b → ℝ) (𝓝 b),
      Nonempty (SpatialNeck metric alpha (g tau))) :
        ∃ t : ℕ → Ico 0 b,
          ∃ nk : ∀ n, SpatialNeck metric (2 * alpha) (g (t n)),
            StrictMono (fun n => (t n : ℝ)) ∧
            Tendsto (fun n => (t n : ℝ)) atTop (𝓝 b) ∧
            (∀ n, (t (n + 1) : ℝ) - t n =
              ((2 * alpha)⁻¹ / 40) /
                Real.sqrt (metricScalarAt metric (g (t n)))) ∧
            (∀ n, ∃ (eta : Sphere 2 ≃ₘ⟮I2, I2⟯ Sphere 2)
              (height : Sphere 2 → ℝ), ContMDiff I2 𝓘(ℝ, ℝ) ∞ height ∧
              (∀ p, height p ∈ Ioo (-(2 * alpha)⁻¹) (2 * alpha)⁻¹) ∧
              ∀ p, (nk n).map (p, height p) = (nk (n + 1)).map (eta p, 0)) ∧
            Pairwise (fun i j =>
              Disjoint ((nk i).map '' (univ ×ˢ ({0} : Set ℝ)))
                ((nk j).map '' (univ ×ˢ ({0} : Set ℝ)))) ∧
            LocallyFinite (fun n =>
              (nk n).map '' (univ ×ˢ Ioo (-(2 * alpha)⁻¹) (2 * alpha)⁻¹)) ∧
            ∃ eta : ℕ → Sphere 2 ≃ₘ⟮I2, I2⟯ Sphere 2,
              ∃ Ψ : ℕ → PartialDiffeomorph IC I3 Cylinder M ∞,
                (∀ n, (univ ×ˢ Icc (0 : ℝ) 1 ⊆ (Ψ n).source) ∧
                  (∀ p, Ψ n (p, 0) = (nk n).map (p, 0)) ∧
                  (∀ p, Ψ n (p, 1) = (nk (n + 1)).map (eta n p, 0)) ∧
                  IsCompact (Ψ n '' (univ ×ˢ Icc (0 : ℝ) 1)) ∧
                  (frontier (Ψ n '' (univ ×ˢ Icc (0 : ℝ) 1)) =
                    (nk n).map '' (univ ×ˢ ({0} : Set ℝ)) ∪
                      (nk (n + 1)).map '' (univ ×ˢ ({0} : Set ℝ))) ∧
                  (Ψ n '' (univ ×ˢ Icc (0 : ℝ) 1) ⊆
                    (nk n).map '' (univ ×ˢ Ioo (-(2 * alpha)⁻¹) (2 * alpha)⁻¹)) ∧
                  Ψ n '' (univ ×ˢ Icc (0 : ℝ) 1) ⊆
                    riemannianClosedBallOf metric (g (t n))
                      ((3 * (2 * alpha)⁻¹ / 100) /
                        Real.sqrt (metricScalarAt metric (g (t n)))) ∩
                    riemannianClosedBallOf metric (g (t (n + 1)))
                      ((3 * (2 * alpha)⁻¹ / 100) /
                        Real.sqrt (metricScalarAt metric (g (t n))))) ∧
                (∀ i j, i + 1 < j →
                  Disjoint (Ψ i '' (univ ×ˢ Icc (0 : ℝ) 1))
                    (Ψ j '' (univ ×ˢ Icc (0 : ℝ) 1))) ∧
                Pairwise (fun i j =>
                  Disjoint (interior (Ψ (i + 1) '' (univ ×ˢ Icc (0 : ℝ) 1)))
                    (interior (Ψ (j + 1) '' (univ ×ˢ Icc (0 : ℝ) 1)))) ∧
                (∀ n, (Ψ (n + 1) '' (univ ×ˢ Icc (0 : ℝ) 1)) ∩
                  (Ψ (n + 2) '' (univ ×ˢ Icc (0 : ℝ) 1)) =
                    (nk (n + 2)).map '' (univ ×ˢ ({0} : Set ℝ))) ∧
                (∀ n, (nk (n + 2)).map '' (univ ×ˢ ({0} : Set ℝ)) ⊆
                  interior ((Ψ (n + 1) '' (univ ×ˢ Icc (0 : ℝ) 1)) ∪
                    (Ψ (n + 2) '' (univ ×ˢ Icc (0 : ℝ) 1)))) ∧
                LocallyFinite (fun n => Ψ n '' (univ ×ˢ Icc (0 : ℝ) 1)) ∧
                IsClosed (⋃ n, Ψ n '' (univ ×ˢ Icc (0 : ℝ) 1)) ∧
                IsConnected (⋃ n, Ψ n '' (univ ×ˢ Icc (0 : ℝ) 1)) ∧
                ¬ IsCompact (⋃ n, Ψ n '' (univ ×ˢ Icc (0 : ℝ) 1)) ∧
                (frontier (⋃ n, Ψ n '' (univ ×ˢ Icc (0 : ℝ) 1)) ⊆
                  ⋃ n, (nk n).map '' (univ ×ˢ ({0} : Set ℝ))) ∧
                IsClosed (⋃ n, Ψ (n + 1) '' (univ ×ˢ Icc (0 : ℝ) 1)) ∧
                IsConnected (⋃ n, Ψ (n + 1) '' (univ ×ˢ Icc (0 : ℝ) 1)) ∧
                ¬ IsCompact (⋃ n, Ψ (n + 1) '' (univ ×ˢ Icc (0 : ℝ) 1)) ∧
                (frontier (⋃ n, Ψ (n + 1) '' (univ ×ˢ Icc (0 : ℝ) 1)) =
                  (nk 1).map '' (univ ×ˢ ({0} : Set ℝ))) ∧
                (∀ v : Ico 0 b, (t 2 : ℝ) ≤ v →
                  g v ∈ interior (⋃ n, Ψ (n + 1) '' (univ ×ˢ Icc (0 : ℝ) 1))) ∧
                (∀ n (x : M), x ∈ Ψ n '' (univ ×ˢ Icc (0 : ℝ) 1) →
                  dist q (x : UniformSpace.Completion M) ≤
                    (11 / 5) * (b - (t n : ℝ))) ∧
                (∀ n (x : M), x ∈ Ψ n '' (univ ×ˢ Icc (0 : ℝ) 1) →
                  ((2 * alpha)⁻¹) ^ 2 / 8 ≤ metricScalarAt metric x *
                    dist q (x : UniformSpace.Completion M) ^ 2) ∧
                (∀ᶠ n in atTop,
                  (nk n).map '' (univ ×ˢ Ioo (-(2 * alpha)⁻¹) (2 * alpha)⁻¹) ⊆
                    interior (⋃ n, Ψ (n + 1) '' (univ ×ˢ Icc (0 : ℝ) 1))) ∧
                ∃ E : Sphere 2 × Ici (0 : ℝ) ≃ₜ
                  (⋃ n, Ψ (n + 1) '' (univ ×ˢ Icc (0 : ℝ) 1)),
                  ∃ theta : ℕ → Sphere 2 ≃ₜ Sphere 2,
                    theta 0 = Homeomorph.refl (Sphere 2) ∧
                    (∀ n, theta (n + 1) =
                      (theta n).trans (eta (n + 1)).toHomeomorph) ∧
                    (∀ (n : ℕ) (p : Sphere 2) (s : Icc (0 : ℝ) 1),
                      (E (p, ⟨n + (s : ℝ),
                        add_nonneg (Nat.cast_nonneg n) s.property.1⟩) : M) =
                          Ψ (n + 1) (theta n p, s)) ∧
                    (∀ s : Ici (0 : ℝ), Nonempty
                      (DifferentialGeometry.Topology.SmoothTwoSidedCollar I2 I3
                        (fun p : Sphere 2 => (E (p, s) : M)))) ∧
                    ∃ D : Sphere 2 × Ioi (0 : ℝ) ≃ₜ
                      interior (⋃ n, Ψ (n + 1) '' (univ ×ˢ Icc (0 : ℝ) 1)),
                      (∀ (p : Sphere 2) (s : Ioi (0 : ℝ)),
                        (D (p, s) : M) =
                          (E (p, Set.inclusion Ioi_subset_Ici_self s) : M)) ∧
                      let W : TopologicalSpace.Opens M :=
                        ⟨interior (⋃ n, Ψ (n + 1) '' (univ ×ˢ Icc (0 : ℝ) 1)),
                          isOpen_interior⟩
                      ∃ gW : C(Ico (t 2 : ℝ) b, W),
                        (∀ v : Ico (t 2 : ℝ) b, (gW v : M) =
                          g ⟨v, (t 2).property.1.trans v.property.1, v.property.2⟩) ∧
                        (∀ v w : Ico (t 2 : ℝ) b,
                          riemannianEDistOf (metric.restrictOpen W) (gW v) (gW w) =
                            edist v w) ∧
                        (∀ᶠ n in atTop, ∃ hn : (t 2 : ℝ) ≤ t n,
                          ∃ nkW : SpatialNeck (metric.restrictOpen W) (2 * alpha)
                            (gW ⟨t n, hn, (t n).property.2⟩),
                            nkW.map.source = (nk n).map.source ∩
                              (nk n).map ⁻¹' (W : Set M) ∧
                            (∀ y ∈ univ ×ˢ Ioo (-(2 * alpha)⁻¹) (2 * alpha)⁻¹,
                              (nkW.map y : M) = (nk n).map y) ∧
                            ∀ y : W, nkW.map.symm y = (nk n).map.symm (y : M)) ∧
                        ∃ hW : PathConnectedSpace W,
                          let _ : PathConnectedSpace W := hW
                          let mW : MetricSpace W :=
                            let _ : PseudoMetricSpace W :=
                              (metric.restrictOpen W).toPseudoMetricSpace
                            MetricSpace.ofT0PseudoMetricSpace W
                          let _ : PseudoMetricSpace W := mW.toPseudoMetricSpace
                          let _ : UniformSpace W := mW.toPseudoMetricSpace.toUniformSpace
                          let eW : PseudoEMetricSpace W :=
                            @PseudoMetricSpace.toPseudoEMetricSpace W mW.toPseudoMetricSpace
                          let _ : WeakPseudoEMetricSpace W :=
                            @PseudoEMetricSpace.toWeakPseudoEMetricSpace W eW
                          ∃ qW : UniformSpace.Completion W,
                            Tendsto (fun v => (gW v : UniformSpace.Completion W))
                              (comap (Subtype.val : Ico (t 2 : ℝ) b → ℝ)
                                (𝓝 b)) (𝓝 qW) ∧
                            (∀ v : Ico (t 2 : ℝ) b,
                              dist qW (gW v : UniformSpace.Completion W) = b - v) ∧
                            qW ∉ range (fun x : W => (x : UniformSpace.Completion W)) ∧
                            UniformSpace.Completion.map (Subtype.val : W → M) qW = q ∧
                            Topology.IsOpenEmbedding
                              (fun x : W => (x : UniformSpace.Completion W)) ∧
                            (∀ U ∈ 𝓝 qW, ∀ᶠ n in atTop,
                              (fun x : W => (x : UniformSpace.Completion W)) ''
                                {x : W | (x : M) ∈ Ψ (n + 2) ''
                                  (univ ×ˢ Icc (0 : ℝ) 1)} ⊆ U) ∧
                            IsCompact (insert qW (⋃ n,
                              (fun x : W => (x : UniformSpace.Completion W)) ''
                                {x : W | (x : M) ∈ Ψ (n + 2) ''
                                  (univ ×ˢ Icc (0 : ℝ) 1)})) ∧
                            insert qW (⋃ n,
                              (fun x : W => (x : UniformSpace.Completion W)) ''
                                {x : W | (x : M) ∈ Ψ (n + 2) ''
                                  (univ ×ˢ Icc (0 : ℝ) 1)}) ∈ 𝓝 qW ∧
                            Tendsto (fun x : W => metricScalarAt (metric.restrictOpen W) x)
                              (comap (fun x : W => (x : UniformSpace.Completion W))
                                (𝓝 qW)) atTop ∧
                            (∀ n (x : W), (x : M) ∈ Ψ (n + 2) ''
                              (univ ×ˢ Icc (0 : ℝ) 1) →
                              ((2 * alpha)⁻¹) ^ 2 / 8 ≤
                                metricScalarAt (metric.restrictOpen W) x *
                                  dist qW (x : UniformSpace.Completion W) ^ 2) ∧
                            (∀ (β : ℝ → UniformSpace.Completion W) (u v w : ℝ),
                              u < v → v < w →
                              (∀ s ∈ Icc u w, ∀ t ∈ Icc u w,
                                dist (β s) (β t) = |s - t|) → β v ≠ qW) ∧
                            (∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
                              metricScalarAt metric (g (t (n + 2))) *
                                (b - (t (n + 2) : ℝ)) ^ 2 ≤ C) ∧
                            ∃ delta : ℝ, 0 < delta ∧
                              IsCompact (Metric.closedBall qW delta) ∧
                              Metric.closedBall qW delta ⊆ insert qW
                                (range (fun x : W => (x : UniformSpace.Completion W))) ∧
                                Nonempty (DifferentialGeometry.Toponogov.PuncturedConeApproximation qW delta) ∧
                                (∀ eps > 0, ∃ d ∈ Ioo 0 (delta / 3), ∃ A : Finset C(ℝ, UniformSpace.Completion W),
                                  (∀ ray ∈ A, ray 0 = qW ∧
                                    ∀ s ∈ Icc 0 d, ∀ t ∈ Icc 0 d, dist (ray s) (ray t) = |s - t|) ∧
                                  ∀ s ∈ Ioc 0 d, ∀ x : W, dist (x : UniformSpace.Completion W) qW = s →
                                    ∃ ray ∈ A, dist (x : UniformSpace.Completion W) (ray s) < eps * s) ∧
                                ∀ {ι : Type u} (len : ι → ℝ) (ray : ι → C(ℝ, UniformSpace.Completion W)),
                                  (∀ i, 0 < len i) → (∀ i, len i < delta / 3) → (∀ i, ray i 0 = qW) →
                                  (∀ i, ∀ s ∈ Icc 0 (len i), ∀ t ∈ Icc 0 (len i),
                                    dist (ray i s) (ray i t) = |s - t|) →
                                  ∃ K : DifferentialGeometry.Toponogov.AngleKernel ι,
                                    (∀ i j, K.angle i j = DifferentialGeometry.Toponogov.limitingRadialAngle
                                      len (fun i => ray i) i j) ∧
                                    let _ := K.metricSpace
                                    TotallyBounded (univ : Set (Quotient K.setoid)) ∧
                                      CompactSpace (UniformSpace.Completion (Quotient K.setoid)) := by
  have hmap : NeBot (map (Subtype.val : Ico 0 b → ℝ)
      (comap (Subtype.val : Ico 0 b → ℝ) (𝓝 b))) := by
    rw [map_comap_setCoe_val]
    exact right_nhdsWithin_Ico_neBot hb
  let _ := hmap.of_map
  obtain ⟨q', hq', hdist⟩ :=
    DifferentialGeometry.Geometry.exists_completion_endpoint_of_isometry hb hg
  have hqq : q' = q := tendsto_nhds_unique hq' hq
  subst q'
  have hmissing : q ∉ range (fun x : M => (x : UniformSpace.Completion M)) := by
    rintro ⟨x, hx⟩
    exact (UniformSpace.Completion.ne_coe_of_tendsto_atTop (f := fun x => metricScalarAt metric x)
      hq hblow x
      (metricScalar_smooth metric).continuous.continuousAt) hx.symm
  obtain ⟨delta, hdelta, hprop⟩ := Metric.eventually_nhds_iff.mp
    (Filter.eventually_comap.mp hnecks)
  let a := max 0 (b - delta / 2)
  have ha0 : 0 ≤ a := le_max_left _ _
  have har : a < b := max_lt hb (by linarith only [hdelta])
  have hgood (tau : Ico 0 b) (htau : a ≤ (tau : ℝ)) :
      Nonempty (SpatialNeck metric alpha (g tau)) := by
    have hd : dist (tau : ℝ) b < delta := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr tau.property.2), neg_sub]
      have hh : b - delta / 2 ≤ (tau : ℝ) := (le_max_right _ _).trans htau
      linarith only [hh, hdelta]
    exact hprop hd tau rfl
  let incl : C(Ico a b, Ico 0 b) :=
    ⟨fun tau => ⟨tau, ha0.trans tau.property.1, tau.property.2⟩,
      continuous_subtype_val.subtype_mk _⟩
  let curve := g.comp incl
  have hcurve (v w : Ico a b) :
      riemannianEDistOf metric (curve v) (curve w) = edist v w := by
    rw [← hmetric]
    change edist (g (incl v)) (g (incl w)) = edist v w
    rw [hg.edist_eq]
    rfl
  have hquant' (tau : Ico a b) :
      ((2 * alpha)⁻¹) ^ 2 ≤ metricScalarAt metric (curve tau) * (b - tau) ^ 2 := by
    obtain ⟨nk⟩ := hgood (incl tau) tau.property.1
    have hh := nk.scalar_mul_completion_dist_sq_lower_bound_of_scalar_tendsto_atTop
      hmetric hq hblow
    rw [dist_comm, hdist] at hh
    have hquarter : (1 : ℝ) / 4 ≤ 1 - alpha := by linarith only [hsmall]
    have hfactor : ((2 * alpha)⁻¹) ^ 2 = (alpha⁻¹) ^ 2 / 4 := by
      rw [mul_inv_rev, mul_pow]
      norm_num
      ring
    rw [hfactor]
    apply le_trans _ hh
    nlinarith only [mul_le_mul_of_nonneg_left hquarter (sq_nonneg alpha⁻¹)]
  obtain ⟨t, nk, _ht0, hmono, hlim, hstep, _hcover, hgraph, hdisjoint, eta, ann, hannuli, hsep, hinterior, hinter, hseam⟩ :=
    exists_spatialNeck_sequence_along_isometric_curve metric har (by linarith only [hsmall]) curve hcurve
      (fun tau => (hgood (incl tau) tau.property.1).map
        (fun nk => nk.mono (by linarith only [ha]) (by linarith only [hsmall]))) hquant'
  have htend : Tendsto (incl ∘ t) atTop
      (comap (Subtype.val : Ico 0 b → ℝ) (𝓝 b)) :=
    tendsto_comap_iff.mpr hlim
  have hscalar : Tendsto (fun n => metricScalarAt metric (g (incl (t n)))) cofinite atTop := by
    rw [Nat.cofinite_eq_atTop]
    exact hblow.comp htend
  have hlocal := SpatialNeck.locallyFinite_of_scalar_tendsto_atTop nk
    (eta := 2 * alpha) (by linarith only [hsmall] : 2 * alpha < 1 / 4323) (fun _ => le_rfl) hscalar
  have hsource := fun n => (hannuli n).1
  have hleft := fun n => (hannuli n).2.1
  have hright := fun n => (hannuli n).2.2.1
  have hcann := fun n => (hannuli n).2.2.2.1
  have hfrann := fun n => (hannuli n).2.2.2.2.1
  have hsubann := fun n => (hannuli n).2.2.2.2.2.1
  have hlocalAnn := hlocal.subset hsubann
  have hclosedAnn := hlocalAnn.isClosed_iUnion (fun n => (hcann n).isClosed)
  let _ : ConnectedSpace (Sphere 2) := isConnected_iff_connectedSpace.mp
    (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank
      (by simp [ThreeSpace] : 1 < Module.finrank ℝ ThreeSpace)) (0 : ThreeSpace)
      (by norm_num : (0 : ℝ) ≤ 1))
  have hconnAnn (n : ℕ) : IsConnected (ann n '' (univ ×ˢ Icc (0 : ℝ) 1)) :=
    (isConnected_univ.prod (isConnected_Icc zero_le_one)).image _
      ((ann n).contMDiffOn_toFun.continuousOn.mono (hsource n))
  have hmeetAnn (n : ℕ) : ((ann n '' (univ ×ˢ Icc (0 : ℝ) 1)) ∩
      (ann (n + 1) '' (univ ×ˢ Icc (0 : ℝ) 1))).Nonempty := by
    let p : Sphere 2 := Classical.choice inferInstance
    refine ⟨ann n (p, 1), ⟨(p, 1), ⟨mem_univ _, by simp⟩, rfl⟩,
      ⟨(eta n p, 0), ⟨mem_univ _, by simp⟩, ?_⟩⟩
    rw [hleft, hright]
  have hconnUnion := IsConnected.iUnion_of_chain hconnAnn hmeetAnn
  have hlocalShift (k : ℕ) := hlocalAnn.comp_injective
    (g := fun n : ℕ => n + k) (fun _ _ hij => Nat.add_right_cancel hij)
  have hnotCompact (k : ℕ) : ¬ IsCompact (⋃ n, ann (n + k) '' (univ ×ˢ Icc (0 : ℝ) 1)) := by
    intro hc
    apply (Set.infinite_univ : (univ : Set ℕ).Infinite)
    apply ((hlocalShift k).finite_nonempty_inter_compact hc).subset
    intro n _
    obtain ⟨y, hy⟩ := (hconnAnn (n + k)).nonempty
    exact ⟨y, hy, mem_iUnion.mpr ⟨n, hy⟩⟩
  have hfrontAnn : frontier (⋃ n, ann n '' (univ ×ˢ Icc (0 : ℝ) 1)) ⊆
      ⋃ n, (nk n).map '' (univ ×ˢ ({0} : Set ℝ)) := by
    intro y hy
    obtain ⟨n, hn⟩ := mem_iUnion.mp (hlocalAnn.frontier_iUnion_subset hy)
    rw [hfrann n] at hn
    rcases hn with hn | hn
    · exact mem_iUnion.mpr ⟨n, hn⟩
    · exact mem_iUnion.mpr ⟨n + 1, hn⟩
  have hclosedTail := (hlocalShift 1).isClosed_iUnion (fun n => (hcann (n + 1)).isClosed)
  have hconnTail := IsConnected.iUnion_of_chain (fun n => hconnAnn (n + 1))
    (fun n => hmeetAnn (n + 1))
  have hfrontTail := hlocalAnn.frontier_iUnion_succ_eq_of_chain _
    (fun n => (hcann n).isClosed) hfrann hseam (fun n => hsep 0 (n + 2) (Nat.succ_lt_succ (Nat.zero_lt_succ n)))
  have hstart : g (incl (t 2)) ∈ interior (⋃ n, ann (n + 1) '' (univ ×ˢ Icc (0 : ℝ) 1)) := by
    apply interior_mono (union_subset (subset_iUnion (fun n => ann (n + 1) ''
      (univ ×ˢ Icc (0 : ℝ) 1)) 0) (subset_iUnion (fun n => ann (n + 1) ''
        (univ ×ˢ Icc (0 : ℝ) 1)) 1))
    apply hseam 0
    exact ⟨((nk 2).center, 0), ⟨mem_univ _, rfl⟩, (nk 2).center_eq⟩
  have haxisTail := axis_mem_interior_of_frontier_eq_central_sphere metric hmetric
    (by linarith only [hsmall] : 2 * alpha < 1 / 1000000) g hg (incl (t 1)) (incl (t 2))
    (hmono (by decide : (1 : ℕ) < 2)) (nk 1) (hstep 1) hfrontTail hstart
  have hcollapse (n : ℕ) (x : M) (hx : x ∈ ann n '' (univ ×ˢ Icc (0 : ℝ) 1)) :
      dist q (x : UniformSpace.Completion M) ≤ (11 / 5) * (b - (t n : ℝ)) := by
    have hb := ((hannuli n).2.2.2.2.2.2 hx).1
    change riemannianEDistOf metric (g (incl (t n))) x ≤ ENNReal.ofReal
      ((3 * (2 * alpha)⁻¹ / 100) / Real.sqrt (metricScalarAt metric (g (incl (t n))))) at hb
    rw [← hmetric, edist_dist] at hb
    have hD : (3 * (2 * alpha)⁻¹ / 100) /
        Real.sqrt (metricScalarAt metric (g (incl (t n)))) =
          (6 / 5) * ((t (n + 1) : ℝ) - t n) := by
      rw [hstep n]
      change _ = (6 / 5) * (((2 * alpha)⁻¹ / 40) /
        Real.sqrt (metricScalarAt metric (g (incl (t n)))))
      ring
    rw [hD] at hb
    have hstepNonneg : 0 ≤ (t (n + 1) : ℝ) - t n :=
      sub_nonneg.mpr (hmono.monotone (Nat.le_succ n))
    have hb' := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num) hstepNonneg)).mp hb
    have htriangle := dist_triangle q
      (g (incl (t n)) : UniformSpace.Completion M) (x : UniformSpace.Completion M)
    rw [hdist, UniformSpace.Completion.dist_eq] at htriangle
    have hremain := (t (n + 1)).property.2
    change _ ≤ b - (t n : ℝ) + dist (g (incl (t n))) x at htriangle
    linarith only [htriangle, hb', hremain]
  have hquantAnn (n : ℕ) (x : M) (hx : x ∈ ann n '' (univ ×ˢ Icc (0 : ℝ) 1)) :
      ((2 * alpha)⁻¹) ^ 2 / 8 ≤ metricScalarAt metric x *
        dist q (x : UniformSpace.Completion M) ^ 2 := by
    apply scalar_distance_lower_bound_of_mem_neck_ball metric hmetric (nk n)
      (by linarith only [hsmall] : 2 * alpha ≤ 1 / 8646) q _ (hsubann n hx)
      (((hannuli n).2.2.2.2.2.2 hx).1)
    have hd : dist q (curve (t n) : UniformSpace.Completion M) = b - (t n : ℝ) :=
      hdist (incl (t n))
    rw [hd]
    exact hquant' (t n)
  have hip : 0 < (2 * alpha)⁻¹ := inv_pos.mpr (mul_pos (by norm_num) ha)
  have hfrontCompact : IsCompact
      (frontier (⋃ n, ann (n + 1) '' (univ ×ˢ Icc (0 : ℝ) 1))) := by
    rw [hfrontTail]
    apply ((isCompact_univ : IsCompact (univ : Set (Sphere 2))).prod
      (isCompact_singleton : IsCompact ({0} : Set ℝ))).image_of_continuousOn
    apply (nk 1).map.contMDiffOn_toFun.continuousOn.mono
    intro z hz
    apply (nk 1).domain
    refine ⟨mem_univ _, ?_⟩
    have hz' : z.2 = 0 := hz.2
    rw [hz']
    exact ⟨neg_lt_zero.mpr hip, hip⟩
  have hwindowConn : ∀ᶠ n in cofinite, IsPreconnected
      ((nk n).map '' (univ ×ˢ Ioo (-(2 * alpha)⁻¹) (2 * alpha)⁻¹)) := by
    apply Filter.Eventually.of_forall
    intro n
    exact (isPreconnected_univ.prod isPreconnected_Ioo).image _
      ((nk n).map.contMDiffOn_toFun.continuousOn.mono (nk n).domain)
  have hwindowMeet : ∀ᶠ n in cofinite,
      ((nk n).map '' (univ ×ˢ Ioo (-(2 * alpha)⁻¹) (2 * alpha)⁻¹) ∩
        interior (⋃ n, ann (n + 1) '' (univ ×ˢ Icc (0 : ℝ) 1))).Nonempty := by
    rw [Nat.cofinite_eq_atTop]
    apply (eventually_ge_atTop 2).mono
    intro n hn
    exact ⟨g (incl (t n)),
      ⟨((nk n).center, 0), ⟨mem_univ _, neg_lt_zero.mpr hip, hip⟩, (nk n).center_eq⟩,
      haxisTail (incl (t n)) (hmono.monotone hn)⟩
  have hwindowCapture := hlocal.eventually_subset_interior_of_isCompact_frontier
    hfrontCompact hwindowConn hwindowMeet
  rw [Nat.cofinite_eq_atTop] at hwindowCapture
  obtain ⟨E, theta, htheta0, htheta, hE, hsections, D, hD⟩ :=
    exists_homeomorph_annular_end ann eta (fun n => (nk n).map)
      hsource hleft hright hcann hlocalAnn hsep hinter hfrontTail
  let W : TopologicalSpace.Opens M :=
    ⟨interior (⋃ n, ann (n + 1) '' (univ ×ˢ Icc (0 : ℝ) 1)), isOpen_interior⟩
  let tailIncl : Ico (t 2 : ℝ) b → Ico 0 b :=
    fun v => ⟨v, (incl (t 2)).property.1.trans v.property.1, v.property.2⟩
  let gW : C(Ico (t 2 : ℝ) b, W) :=
    ⟨fun v => ⟨g (tailIncl v), haxisTail (tailIncl v) v.property.1⟩,
      (g.continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _⟩
  have hgW (v w : Ico (t 2 : ℝ) b) :
      riemannianEDistOf (metric.restrictOpen W) (gW v) (gW w) = edist v w := by
    apply le_antisymm
    · have hbound (v w : Ico (t 2 : ℝ) b) :
          riemannianEDistOf metric (gW v) (gW w) ≤ (1 : ℝ≥0∞) * edist v w := by
        rw [← hmetric]
        change edist (g (tailIncl v)) (g (tailIncl w)) ≤ 1 * edist v w
        rw [hg.edist_eq, one_mul]
        rfl
      have h := DifferentialGeometry.Geometry.riemannianEDistOf_restrictOpen_le_of_lipschitz
        metric W ordConnected_Ico (C := 1) hbound v w
      simpa only [ENNReal.coe_one, one_mul] using h
    · have h := riemannianEDistOf_le_restrictOpen metric W (gW v) (gW w)
      rw [← hmetric] at h
      change edist (g (tailIncl v)) (g (tailIncl w)) ≤ _ at h
      rw [hg.edist_eq] at h
      exact h
  have hnkW : ∀ᶠ n in atTop, ∃ hn : (t 2 : ℝ) ≤ t n,
      ∃ nkW : SpatialNeck (metric.restrictOpen W) (2 * alpha)
        (gW ⟨t n, hn, (t n).property.2⟩),
        nkW.map.source = (nk n).map.source ∩ (nk n).map ⁻¹' (W : Set M) ∧
        (∀ y ∈ univ ×ˢ Ioo (-(2 * alpha)⁻¹) (2 * alpha)⁻¹,
          (nkW.map y : M) = (nk n).map y) ∧
        ∀ y : W, nkW.map.symm y = (nk n).map.symm (y : M) := by
    apply (hwindowCapture.and (eventually_ge_atTop 2)).mono
    rintro n ⟨hn, h2n⟩
    refine ⟨hmono.monotone h2n, ?_⟩
    exact exists_restricted_neck metric W
      (gW ⟨t n, hmono.monotone h2n, (t n).property.2⟩) (nk n) hn
  have htailT : Tendsto tailIncl
      (comap (Subtype.val : Ico (t 2 : ℝ) b → ℝ) (𝓝 b))
      (comap (Subtype.val : Ico 0 b → ℝ) (𝓝 b)) :=
    tendsto_comap_iff.mpr tendsto_comap
  have hannW (n : ℕ) : ann (n + 2) '' (univ ×ˢ Icc (0 : ℝ) 1) ⊆ (W : Set M) := by
    intro x hx
    have hu : x ∈ ⋃ k, ann (k + 1) '' (univ ×ˢ Icc (0 : ℝ) 1) :=
      mem_iUnion.mpr ⟨n + 1, hx⟩
    by_contra hnotW
    have hf : x ∈ frontier (⋃ k, ann (k + 1) '' (univ ×ˢ Icc (0 : ℝ) 1)) :=
      ⟨subset_closure hu, hnotW⟩
    rw [hfrontTail] at hf
    have hx0 : x ∈ ann 0 '' (univ ×ˢ Icc (0 : ℝ) 1) := by
      apply (hcann 0).isClosed.frontier_subset
      rw [hfrann 0]
      exact Or.inr hf
    exact Set.disjoint_left.mp (hsep 0 (n + 2) (Nat.succ_lt_succ (Nat.zero_lt_succ n))) hx0 hx
  let u : ℕ → Ico (t 2 : ℝ) b := fun n =>
    ⟨t (n + 2), hmono.monotone (Nat.le_add_left 2 n), (t (n + 2)).property.2⟩
  have huT : Tendsto (fun n => (u n : ℝ)) atTop (𝓝 b) :=
    hlim.comp (tendsto_add_atTop_nat 2)
  have hscalarU : Tendsto (fun n => metricScalarAt metric (gW (u n) : M))
      atTop atTop := by
    have hs : Tendsto (fun n => metricScalarAt metric (g (incl (t n)))) atTop atTop := by
      simpa only [Nat.cofinite_eq_atTop] using hscalar
    exact hs.comp (tendsto_add_atTop_nat 2)
  have hBcover (x : W) (hx : (x : M) ∉ ⋃ n, ann (n + 2) '' (univ ×ˢ Icc (0 : ℝ) 1)) :
      (x : M) ∈ ann 1 '' (univ ×ˢ Icc (0 : ℝ) 1) := by
    obtain ⟨k, hk⟩ := mem_iUnion.mp (interior_subset x.property)
    cases k with
    | zero => exact hk
    | succ n => exact False.elim (hx (mem_iUnion.mpr ⟨n, hk⟩))
  have hfrontRegions := (hlocalShift 2).frontier_iUnion_nat_add_subset
    (fun n => (hfrann (n + 2)).le) (fun n => hseam (n + 1))
  have hcenters (n : ℕ) : (gW (u n) : M) ∈ ann (n + 2) '' (univ ×ˢ Icc (0 : ℝ) 1) := by
    refine ⟨((nk (n + 2)).center, 0), ⟨mem_univ _, le_rfl, zero_le_one⟩, ?_⟩
    exact (hleft (n + 2) _).trans (nk (n + 2)).center_eq
  have hcompletion := exists_restricted_completion_endpoint metric hmetric hsec
    W D (t 2).property.2 gW hgW q (hq.comp htailT) hmissing
    (by linarith only [hsmall] : 2 * alpha < 1 / 4323) u huT hscalarU
    (fun n => ann (n + 2) '' (univ ×ˢ Icc (0 : ℝ) 1)) (fun n => hcann (n + 2)) hannW
    (fun n => nk (n + 2)) (fun n => hsubann (n + 2))
    ((tendsto_add_atTop_nat 2).eventually hwindowCapture)
    (ann 1 '' (univ ×ˢ Icc (0 : ℝ) 1)) (hcann 1) hBcover
    hfrontRegions hcenters (inv_sq_div_eight_gt_of_small ha hsmall)
    (fun n x hx => hquantAnn (n + 2) x hx)
  refine ⟨incl ∘ t, nk, hmono, hlim, hstep, hgraph, hdisjoint,
    hlocal, eta, ann, hannuli, hsep, hinterior, hinter, hseam, hlocalAnn, hclosedAnn,
    hconnUnion, hnotCompact 0, hfrontAnn, hclosedTail, hconnTail, hnotCompact 1, hfrontTail,
    haxisTail, hcollapse, hquantAnn, hwindowCapture, ?_⟩
  refine ⟨E, theta, htheta0, htheta, hE, hsections, D, hD, gW, fun _ => rfl, hgW, hnkW, ?_⟩
  exact hcompletion

theorem exists_punctured_cone_end_of_spatial_necks
    {M : Type u} [MetricSpace M] [ChartedSpace ThreeSpace M] [IsManifold I3 ∞ M]
    (metric : SmoothRiemannianMetric I3 M)
    (hmetric : ∀ x y : M, edist x y = riemannianEDistOf metric x y)
    {b alpha : ℝ} (hb : 0 < b) (ha : 0 < alpha) (hsmall : alpha < 1 / 2000000)
    (hsec : ∀ (x : M) (v w : TangentSpace I3 x),
      0 ≤ metricRm04StandardAt metric x v w w v)
    (g : C(Ico 0 b, M)) (hg : Isometry g)
    (hblow : Tendsto (fun t => metricScalarAt metric (g t))
      (comap (Subtype.val : Ico 0 b → ℝ) (𝓝 b)) atTop)
    (q : UniformSpace.Completion M)
    (hq : Tendsto (fun t => (g t : UniformSpace.Completion M))
      (comap (Subtype.val : Ico 0 b → ℝ) (𝓝 b)) (𝓝 q))
    (hnecks : ∀ᶠ tau : Ico 0 b in comap (Subtype.val : Ico 0 b → ℝ) (𝓝 b),
      Nonempty (SpatialNeck metric alpha (g tau))) :
    ∃ W : TopologicalSpace.Opens M, ∃ hW : PathConnectedSpace W,
      let _ : PathConnectedSpace W := hW
      let mW : MetricSpace W :=
        let _ : PseudoMetricSpace W := (metric.restrictOpen W).toPseudoMetricSpace
        MetricSpace.ofT0PseudoMetricSpace W
      let _ : MetricSpace W := mW
      let _ : PseudoMetricSpace W := mW.toPseudoMetricSpace
      let _ : UniformSpace W := mW.toPseudoMetricSpace.toUniformSpace
      let eW : PseudoEMetricSpace W :=
        @PseudoMetricSpace.toPseudoEMetricSpace W mW.toPseudoMetricSpace
      let _ : WeakPseudoEMetricSpace W :=
        @PseudoEMetricSpace.toWeakPseudoEMetricSpace W eW
      ∃ qW : UniformSpace.Completion W, ∃ delta : ℝ, 0 < delta ∧
        qW ∉ range (fun x : W => (x : UniformSpace.Completion W)) ∧
        UniformSpace.Completion.map (Subtype.val : W → M) qW = q ∧
        IsCompact (Metric.closedBall qW delta) ∧
        Metric.closedBall qW delta ⊆ insert qW
          (range (fun x : W => (x : UniformSpace.Completion W))) ∧
        ∃ x : ℕ → W, ∃ times : ℕ → Ico 0 b,
          (∀ n, (x n : M) = g (times n)) ∧
          Tendsto (fun n => (times n : ℝ)) atTop (𝓝 b) ∧
          Tendsto (fun n => (x n : UniformSpace.Completion W)) atTop (𝓝 qW) ∧
          (∀ n, dist (x n : UniformSpace.Completion W) qW = b - times n) ∧
          Tendsto (fun n => metricScalarAt (metric.restrictOpen W) (x n)) atTop atTop ∧
          (∀ n, ((2 * alpha)⁻¹) ^ 2 / 8 ≤
            metricScalarAt (metric.restrictOpen W) (x n) *
              dist (x n : UniformSpace.Completion W) qW ^ 2) ∧
          (∃ B : ℝ, 0 < B ∧ ∀ᶠ n in atTop,
            metricScalarAt (metric.restrictOpen W) (x n) *
              dist (x n : UniformSpace.Completion W) qW ^ 2 ≤ B) ∧
          Nonempty (DifferentialGeometry.Toponogov.PuncturedConeApproximation qW delta) := by
  obtain ⟨t, nk, htstrict, htend, _, _, _, _, eta, Ψ, hann, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, E, theta, _, _, _, _, D, _, hrest⟩ :=
    exists_spatialNeck_sequence_with_punctured_completion metric hmetric hb ha hsmall
      hsec g hg hblow q hq hnecks
  let W : TopologicalSpace.Opens M :=
    ⟨interior (⋃ n, Ψ (n + 1) '' (univ ×ˢ Icc (0 : ℝ) 1)), isOpen_interior⟩
  obtain ⟨gW, hgW, _, _, hW, hrest⟩ := hrest
  let _ : PathConnectedSpace W := hW
  let mW : MetricSpace W :=
    let _ : PseudoMetricSpace W := (metric.restrictOpen W).toPseudoMetricSpace
    MetricSpace.ofT0PseudoMetricSpace W
  let _ : MetricSpace W := mW
  let _ : PseudoMetricSpace W := mW.toPseudoMetricSpace
  let _ : UniformSpace W := mW.toPseudoMetricSpace.toUniformSpace
  let eW : PseudoEMetricSpace W :=
    @PseudoMetricSpace.toPseudoEMetricSpace W mW.toPseudoMetricSpace
  let _ : WeakPseudoEMetricSpace W :=
    @PseudoEMetricSpace.toWeakPseudoEMetricSpace W eW
  obtain ⟨qW, hqW, hdistW, hmissing, hmap, _, _, _, _, _, hquantW, _, hupper,
    delta, hdelta, hcompact, hcover, happrox, _, _⟩ := hrest
  let u : ℕ → Ico (t 2 : ℝ) b := fun n =>
    ⟨t (n + 2), htstrict.monotone (by omega), (t (n + 2)).property.2⟩
  let x : ℕ → W := fun n => gW (u n)
  let times : ℕ → Ico 0 b := fun n => t (n + 2)
  have hux : ∀ n, (x n : M) = g (times n) := fun n => hgW (u n)
  have htimes : Tendsto (fun n => (times n : ℝ)) atTop (𝓝 b) :=
    htend.comp (tendsto_add_atTop_nat 2)
  have hu : Tendsto u atTop
      (comap (Subtype.val : Ico (t 2 : ℝ) b → ℝ) (𝓝 b)) :=
    tendsto_comap_iff.mpr htimes
  have hx : Tendsto (fun n => (x n : UniformSpace.Completion W)) atTop (𝓝 qW) :=
    hqW.comp hu
  have hxdist (n : ℕ) : dist (x n : UniformSpace.Completion W) qW = b - times n := by
    rw [dist_comm]
    exact hdistW (u n)
  have hQ : Tendsto (fun n => metricScalarAt (metric.restrictOpen W) (x n))
      atTop atTop := by
    simp only [metricScalarAt_restrictOpen, hux]
    exact hblow.comp (tendsto_comap_iff.mpr htimes)
  have hlower (n : ℕ) : ((2 * alpha)⁻¹) ^ 2 / 8 ≤
      metricScalarAt (metric.restrictOpen W) (x n) *
        dist (x n : UniformSpace.Completion W) qW ^ 2 := by
    have hmem : (x n : M) ∈ Ψ (n + 2) '' (univ ×ˢ Icc (0 : ℝ) 1) := by
      rw [hux]
      refine ⟨((nk (n + 2)).center, 0), ⟨mem_univ _, le_rfl, zero_le_one⟩, ?_⟩
      exact ((hann (n + 2)).2.1 _).trans (nk (n + 2)).center_eq
    simpa only [dist_comm qW] using hquantW n (x n) hmem
  have hupper' : ∃ B : ℝ, 0 < B ∧ ∀ᶠ n in atTop,
      metricScalarAt (metric.restrictOpen W) (x n) *
        dist (x n : UniformSpace.Completion W) qW ^ 2 ≤ B := by
    obtain ⟨B, hBpos, hB⟩ := hupper
    refine ⟨B, hBpos, ?_⟩
    simpa only [metricScalarAt_restrictOpen, hux, hxdist, times] using hB
  exact ⟨W, hW, qW, delta, hdelta, hmissing, hmap, hcompact, hcover, x, times,
    hux, htimes, hx, hxdist, hQ, hlower, hupper', happrox⟩

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Neck/FiniteEnd.lean ======
