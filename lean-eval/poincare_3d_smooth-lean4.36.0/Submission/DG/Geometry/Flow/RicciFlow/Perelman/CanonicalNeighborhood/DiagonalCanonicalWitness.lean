-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/DiagonalLocalCap.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/DiagonalDeepLocalCap.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/DiagonalCanonicalWitness.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Batteries.Tactic.OpenPrivate
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.ProjectiveCapDomain
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.DiagonalModelChain
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.DiagonalCapMetric
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.LocalCapCanonicalWitness

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/DiagonalLocalCap.lean ======
section


open private exists_projective_diagonal_slab_with_collar from Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.ProjectiveCapDomain

set_option autoImplicit false

noncomputable section

open Bundle Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open Surgery.Topology
open KappaSolutions

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold I3 ∞ M] [T2Space M]

theorem exists_localCap_diagonal_slab
    (S : SolutionOn (I := I3) (M := M) ancientTimeInterval)
    (d : Geometry.CylinderDiagonalQuotient ≃ₘ⟮IC, I3⟯ M)
    (hmetric : ∀ t : ℝ, ∀ ht : t ≤ 0,
      localPullMetric (Diffeomorph.pullbackMetricCross (S.base.metric t) d) cylinderDiagonalQuotientMap
        cylinderDiagonalQuotientMap_isLocalDiffeomorph =
          scalarOneShrinkingCylinderMetric t (ht.trans_lt (by norm_num)))
    {eps : ℝ} (heps : 0 < eps) (hsmall : eps < 1 / 11)
    (p : Cylinder) (L : ℝ) (hp : |p.2| < L) (hL : eps⁻¹ ≤ L) :
    let U := d '' (cylinderDiagonalQuotientMap '' (univ ×ˢ Icc (-(L + 1)) (L + 1)))
    ∃ cap : LocalCap S eps (d (cylinderDiagonalQuotientMap p)) 0 U,
      cap.core.carrier = d '' (cylinderDiagonalQuotientMap '' (univ ×ˢ Icc (-L) L)) ∧
      cap.tube = d '' (cylinderDiagonalQuotientMap '' (univ ×ˢ Icc L (L + 1))) ∧
      (∀ z : Cylinder, cap.tubeMap z = d (cylinderDiagonalQuotientMap (z.1, L + z.2))) ∧
      cap.chain.count = 1 ∧ ∀ i,
        cap.chain.centers i = d (cylinderDiagonalQuotientMap (p.1, L)) ∧
        (∀ z : Cylinder, (cap.chain.necks i).map z =
          d (cylinderDiagonalQuotientMap (z.1, z.2 + L))) ∧
        cap.chain.lo i = 0 ∧ cap.chain.hi i = 1 := by
  intro U
  have hwidth : (L + 1) - L < eps⁻¹ := by
    have heps1 : eps < 1 := hsmall.trans (by norm_num)
    have hi : 1 < eps⁻¹ := (one_lt_inv₀ heps).mpr heps1
    linarith
  obtain ⟨K, tube, hK, ⟨core⟩, hpK, hKU, hmap, hdom, himage, hin, hout, hunion,
      hoverlap, hfront, hdisjoint⟩ := exists_projective_diagonal_slab_with_collar d p hp
        (show L < L + 1 by linarith)
  obtain ⟨nk, _hcenter, _hsource, hneckmap, chain, hcount, hchain⟩ :=
    exists_orderedNeckChain_diagonal_tube S d hmetric heps hsmall p.1 L (L + 1) hL
      (by linarith) hwidth
  let V := d '' (cylinderDiagonalQuotientMap '' (univ ×ˢ Icc L (L + 1)))
  let cap : LocalCap S eps (d (cylinderDiagonalQuotientMap p)) 0 U := {
    core := K
    core_inside := hKU
    center_inside := hpK
    coreModel := core
    tube := V
    tubeMap := tube
    tube_domain := hdom
    tube_eq := himage
    union_eq := by dsimp only [V]; rw [← himage]; exact hunion.symm
    overlap_eq := by dsimp only [V]; rw [← himage]; exact hoverlap
    inner_boundary := hin
    outer_boundary := hout
    boundary_eq := by dsimp only [V]; rw [← himage]; exact hfront
    boundaries_disjoint := hdisjoint
    chain := chain
    coreBoundaryMap := fun z => tube (z, 0)
    core_boundary_eq := fun _ => rfl }
  refine ⟨cap, hK, rfl, ?_, hcount, ?_⟩
  · intro z
    have hh := hmap z
    simpa only [add_sub_cancel_left, one_mul] using hh
  · intro i
    obtain ⟨hc, hm, hlo, hhi⟩ := hchain i
    refine ⟨hc, ?_, hlo, ?_⟩
    · intro z
      exact (congrArg (fun e => e z) hm).trans (hneckmap z)
    · simpa only [add_sub_cancel_left] using hhi

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/DiagonalLocalCap.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/DiagonalDeepLocalCap.lean ======
section

open private exists_diagonal_slab_ball_sandwich_and_depth_with_margin from Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.DiagonalCapMetric

set_option autoImplicit false

noncomputable section

open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open Surgery.Topology
open KappaSolutions

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold I3 ∞ M] [T2Space M]

theorem exists_localCap_diagonal_shrinking_model
    (S : SolutionOn (I := I3) (M := M) ancientTimeInterval)
    (d : Geometry.CylinderDiagonalQuotient ≃ₘ⟮IC, I3⟯ M)
    (hmetric : ∀ t : ℝ, ∀ ht : t ≤ 0,
      localPullMetric (Diffeomorph.pullbackMetricCross (S.base.metric t) d) cylinderDiagonalQuotientMap
        cylinderDiagonalQuotientMap_isLocalDiffeomorph =
          scalarOneShrinkingCylinderMetric t (ht.trans_lt (by norm_num)))
    {eps : ℝ} (heps : 0 < eps) (hsmall : eps < 1 / 11) (p : Cylinder) (H : ℝ) :
    ∃ L r : ℝ, eps⁻¹ < L ∧ |p.2| < L ∧ 1 ≤ r ∧
      let U := d '' (cylinderDiagonalQuotientMap '' (univ ×ˢ Icc (-(L + 1)) (L + 1)))
      ∃ cap : LocalCap S eps (d (cylinderDiagonalQuotientMap p)) 0 U,
        cap.core.carrier = d '' (cylinderDiagonalQuotientMap '' (univ ×ˢ Icc (-L) L)) ∧
        cap.tube = d '' (cylinderDiagonalQuotientMap '' (univ ×ˢ Icc L (L + 1))) ∧
        (∀ z : Cylinder, cap.tubeMap z = d (cylinderDiagonalQuotientMap (z.1, L + z.2))) ∧
        cap.chain.count = 1 ∧
        (∀ i, cap.chain.centers i = d (cylinderDiagonalQuotientMap (p.1, L)) ∧
          (∀ z : Cylinder, (cap.chain.necks i).map z =
            d (cylinderDiagonalQuotientMap (z.1, z.2 + L))) ∧
          cap.chain.lo i = 0 ∧ cap.chain.hi i = 1) ∧
        S.scalar 0 (d (cylinderDiagonalQuotientMap p)) = 1 ∧
        riemannianBallOf (S.base.metric 0) (d (cylinderDiagonalQuotientMap p)) r ⊆ U ∧
        U ⊆ riemannianBallOf (S.base.metric 0) (d (cylinderDiagonalQuotientMap p)) (2 * r) ∧
        ∀ y ∈ cap.tube, max 10000 H < metricDistance (S.base.metric 0)
          (d (cylinderDiagonalQuotientMap p)) y := by
  have hstatic := pullbackMetric_diagonal_at_zero S d hmetric
  obtain ⟨L, hpL, hmargin, hsandwich⟩ :=
    exists_diagonal_slab_ball_sandwich_and_depth_with_margin (S.base.metric 0) d hstatic p
      (max H eps⁻¹)
  have hLeps : eps⁻¹ < L := by
    have hbig : eps⁻¹ ≤ max 10000 (max H eps⁻¹) := (le_max_right _ _).trans (le_max_right _ _)
    linarith [abs_nonneg p.2]
  obtain ⟨R, r, hR, _hLR, hr, hinner, houter, hdepth⟩ := hsandwich 1 zero_lt_one
  subst R
  obtain ⟨cap, hcore, htube, htubemap, hcount, hchain⟩ :=
    exists_localCap_diagonal_slab S d hmetric heps hsmall p L hpL hLeps.le
  refine ⟨L, r, hLeps, hpL, hr, cap, hcore, htube, htubemap, hcount, hchain,
    scalar_eq_one_of_diagonal_shrinking_model S d hmetric _, hinner, houter, ?_⟩
  intro y hy
  apply lt_of_le_of_lt (max_le_max le_rfl (le_max_left H eps⁻¹))
  exact hdepth y (htube ▸ hy)

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/DiagonalDeepLocalCap.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/DiagonalCanonicalWitness.lean ======
section


set_option autoImplicit false

noncomputable section

open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open Surgery.Topology
open KappaSolutions

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold I3 ∞ M] [T2Space M] [SigmaCompactSpace M]

theorem exists_canonicalWitness_diagonal_shrinking_model
    (S : SolutionOn (I := I3) (M := M) ancientTimeInterval)
    (d : Geometry.CylinderDiagonalQuotient ≃ₘ⟮IC, I3⟯ M)
    (hmetric : ∀ t : ℝ, ∀ ht : t ≤ 0,
      localPullMetric (Diffeomorph.pullbackMetricCross (S.base.metric t) d) cylinderDiagonalQuotientMap
        cylinderDiagonalQuotientMap_isLocalDiffeomorph =
          scalarOneShrinkingCylinderMetric t (ht.trans_lt (by norm_num)))
    {eps : ℝ} (heps : 0 < eps) (hsmall : eps < 1 / 11) (p : Cylinder) (H : ℝ) :
    ∃ L r C : ℝ, eps⁻¹ < L ∧ |p.2| < L ∧ 1 ≤ r ∧ 1 ≤ C ∧
      let U := d '' (cylinderDiagonalQuotientMap '' (univ ×ˢ Icc (-(L + 1)) (L + 1)))
      ∃ cap : LocalCap S eps (d (cylinderDiagonalQuotientMap p)) 0 U,
        cap.core.carrier = d '' (cylinderDiagonalQuotientMap '' (univ ×ˢ Icc (-L) L)) ∧
        cap.tube = d '' (cylinderDiagonalQuotientMap '' (univ ×ˢ Icc L (L + 1))) ∧
        (∀ z : Cylinder, cap.tubeMap z = d (cylinderDiagonalQuotientMap (z.1, L + z.2))) ∧
        cap.chain.count = 1 ∧
        (∀ i, cap.chain.centers i = d (cylinderDiagonalQuotientMap (p.1, L)) ∧
          (∀ z : Cylinder, (cap.chain.necks i).map z =
            d (cylinderDiagonalQuotientMap (z.1, z.2 + L))) ∧
          cap.chain.lo i = 0 ∧ cap.chain.hi i = 1) ∧
        (∀ y ∈ cap.tube, max 10000 H < metricDistance (S.base.metric 0)
          (d (cylinderDiagonalQuotientMap p)) y) ∧
        ∃ K : CanonicalWitness S eps r C (d (cylinderDiagonalQuotientMap p)) 0,
          K.domain.carrier = U ∧ K.radius = r ∧
          ∃ cap' depth, K.alternative = CanonicalAlternative.cap cap' depth ∧ HEq cap' cap := by
  obtain ⟨L, r, hL, hpL, hr, cap, hcore, htube, hmap, hcount, hchain,
      hscalar, hinner, houter, hdepth⟩ :=
    exists_localCap_diagonal_shrinking_model S d hmetric heps hsmall p H
  have hpositive : ∀ y ∈ d '' (cylinderDiagonalQuotientMap '' (univ ×ˢ Icc (-(L + 1)) (L + 1))),
      0 < S.scalar 0 y := by
    intro y _hy
    rw [scalar_eq_one_of_diagonal_shrinking_model S d hmetric y]
    norm_num
  have hroot : Real.sqrt (S.scalar 0 (d (cylinderDiagonalQuotientMap p))) = 1 := by
    rw [hscalar, Real.sqrt_one]
  obtain ⟨_hC1, C, hC, K, hKU, hKr, hKcap⟩ :=
    cap.exists_canonicalWitness_of_scalar_pos_of_ball_sandwich hpositive
      (by simpa only [hroot, inv_one] using hr) hinner houter (by
        intro y hy
        rw [hroot, div_one]
        exact ((le_max_left 10000 H).trans_lt (hdepth y hy)).le)
  refine ⟨L, r, C, hL, hpL, hr, hC, cap, hcore, htube, hmap, hcount, hchain, hdepth, ?_⟩
  let result (C1 : ℝ) : Prop := ∃ K : CanonicalWitness S eps C1 C (d (cylinderDiagonalQuotientMap p)) 0,
    K.domain.carrier = d '' (cylinderDiagonalQuotientMap '' (univ ×ˢ Icc (-(L + 1)) (L + 1))) ∧
      K.radius = r ∧ ∃ cap' depth, K.alternative = CanonicalAlternative.cap cap' depth ∧ HEq cap' cap
  have hh : result (r * Real.sqrt (S.scalar 0 (d (cylinderDiagonalQuotientMap p)))) :=
    ⟨K, hKU, hKr, hKcap⟩
  have hparam : r * Real.sqrt (S.scalar 0 (d (cylinderDiagonalQuotientMap p))) = r := by
    rw [hroot, mul_one]
  exact Eq.mp (congrArg result hparam) hh

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/DiagonalCanonicalWitness.lean ======
