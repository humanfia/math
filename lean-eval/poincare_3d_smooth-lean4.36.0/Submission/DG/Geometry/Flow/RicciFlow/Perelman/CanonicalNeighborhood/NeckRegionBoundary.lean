-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/ComparisonRestriction.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/NeckRegionBoundary.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Neck.Spatial
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornGeometry
import Submission.DG.Geometry.Metric.Convergence.CovariantDerivative.CovariantTwoTensor
import Submission.DG.Geometry.Metric.Convergence.CovariantDerivative.Algebra
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.Order.DenselyOrdered
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialNeckLocalTransport
import Submission.DG.Topology.OpenPartialHomeomorph.Images

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/ComparisonRestriction.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [SigmaCompactSpace N]
  {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold I3 ∞ M]

def MetricComparisonOn.restrictTimeSingleton
    {h : ℝ → SmoothRiemannianMetric I N} {g : ℝ → SmoothRiemannianMetric I3 M}
    {F : N → M} {U : Set N} {times : Set ℝ} {order : ℕ} {eps : ℝ}
    (C : MetricComparisonOn h g F U times order eps) {t : ℝ} (ht : t ∈ times)
    (heps : 0 ≤ eps) : MetricComparisonOn h g F U {t} order eps where
  pullback := C.pullback
  pullback_eq := C.pullback_eq
  jet := fun b s => if b = 0 then C.jet 0 s else 0
  jet_zero := by simpa using C.jet_zero
  jet_succ := by
    intro b s hs y _hy v
    have hst : s = t := hs
    subst s
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    change 0 = derivWithin _ {t} t
    symm
    apply derivWithin_zero_of_not_accPt
    rw [accPt_iff_clusterPt, inf_principal]
    simp [ClusterPt]
  equivalence := by
    intro s hs y hy v
    have hst : s = t := hs
    subst s
    exact C.equivalence t ht y hy v
  close := by
    intro a b hab s hs y hy
    have hst : s = t := hs
    subst s
    split_ifs with hb
    · subst b
      exact C.close a 0 hab t ht y hy
    · have hz : tensor02CovDerivNormWith (I := I) a 0 (h t) (h t) y = 0 := by
        rw [tensor02CovDerivNormWith, tensor02_cov_deriv_eq_cov_deriv_of_field,
          covDerivOfField_zero_tensor]
        simp only [ContMDiffSection.coe_zero, Pi.zero_apply, normSq0S, inner0S,
          MetricFiberData.inner, map_zero, Real.sqrt_zero]
      exact hz.le.trans heps

def MetricComparisonOn.freezeTime
    {h : ℝ → SmoothRiemannianMetric I N} {g : ℝ → SmoothRiemannianMetric I3 M}
    {F : N → M} {U : Set N} {times : Set ℝ} {order : ℕ} {eps : ℝ}
    (C : MetricComparisonOn h g F U times order eps) {t : ℝ} (ht : t ∈ times)
    (heps : 0 ≤ eps) (T : Set ℝ) :
    MetricComparisonOn (fun _ => h t) (fun _ => g t) F U T order eps where
  pullback := fun _ => C.pullback t
  pullback_eq := fun _ => C.pullback_eq t
  jet := fun b _ => if b = 0 then C.jet 0 t else 0
  jet_zero := by
    intro s y v
    exact C.jet_zero t y v
  jet_succ := by
    intro b s _ y _ v
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    simp
  equivalence := fun _ _ => C.equivalence t ht
  close := by
    intro a b hab _ _ y hy
    split_ifs with hb
    · subst b
      exact C.close a 0 hab t ht y hy
    · have hz : tensor02CovDerivNormWith (I := I) a 0 (h t) (h t) y = 0 := by
        rw [tensor02CovDerivNormWith, tensor02_cov_deriv_eq_cov_deriv_of_field,
          covDerivOfField_zero_tensor]
        simp only [ContMDiffSection.coe_zero, Pi.zero_apply, normSq0S, inner0S,
          MetricFiberData.inner, map_zero, Real.sqrt_zero]
      exact hz.le.trans heps


end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/ComparisonRestriction.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/NeckRegionBoundary.lean ======
section


set_option autoImplicit false
noncomputable section
open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold I3 ∞ M] [T2Space M]
  {D : RealTimeInterval} {S : SolutionOn (I := I3) (M := M) D}

omit [T2Space M] in
theorem SpatialNeck.isCompact_image_slab
    {g : SmoothRiemannianMetric I3 M} {eps a b : ℝ} {x : M}
    (nk : SpatialNeck g eps x) (ha : -eps⁻¹ < a) (hb : b < eps⁻¹) :
    IsCompact (nk.map '' (univ ×ˢ Icc a b)) := by
  apply (isCompact_univ.prod isCompact_Icc).image_of_continuousOn
  apply nk.map.contMDiffOn_toFun.continuousOn.mono
  intro y hy
  exact nk.domain ⟨hy.1, ha.trans_le hy.2.1, hy.2.2.trans_lt hb⟩

omit [T2Space M] in
theorem SpatialNeck.isOpen_image_openSlab
    {g : SmoothRiemannianMetric I3 M} {eps a b : ℝ} {x : M}
    (nk : SpatialNeck g eps x) (ha : -eps⁻¹ ≤ a) (hb : b ≤ eps⁻¹) :
    IsOpen (nk.map '' (univ ×ˢ Ioo a b)) := by
  apply nk.map.toOpenPartialHomeomorph.isOpen_image_of_subset_source
    (isOpen_univ.prod isOpen_Ioo)
  intro y hy
  exact nk.domain ⟨hy.1, ha.trans_lt hy.2.1, hy.2.2.trans_le hb⟩

theorem SpatialNeck.frontier_image_slab
    {g : SmoothRiemannianMetric I3 M} {eps a b : ℝ} {x : M}
    (nk : SpatialNeck g eps x) (ha : -eps⁻¹ < a) (hb : b < eps⁻¹) (hab : a ≤ b) :
    frontier (nk.map '' (univ ×ˢ Icc a b)) = nk.map '' (univ ×ˢ ({a, b} : Set ℝ)) := by
  have hsub : univ ×ˢ Icc a b ⊆ nk.map.source := by
    intro y hy
    exact nk.domain ⟨hy.1, ha.trans_le hy.2.1, hy.2.2.trans_lt hb⟩
  have h := nk.map.toOpenPartialHomeomorph.image_frontier_of_subset_source hsub
    (isClosed_univ.prod isClosed_Icc) (nk.isCompact_image_slab ha hb).isClosed
  rw [frontier_univ_prod_eq, frontier_Icc hab] at h
  exact h.symm

def StrongNeck.region {eps : ℝ} {x : M} {t : ℝ} (nk : StrongNeck S eps x t) : Set M :=
  nk.map '' (Set.univ ×ˢ Set.Icc (-10) 10)

theorem StrongNeck.frontier_region {eps : ℝ} {x : M} {t : ℝ} (nk : StrongNeck S eps x t) :
    frontier nk.region = nk.map '' (Set.univ ×ˢ ({-10, 10} : Set ℝ)) := by
  have h11 : (10 : ℝ) < eps⁻¹ := by
    have h : (1 / 11 : ℝ)⁻¹ < eps⁻¹ :=
      (inv_lt_inv₀ (by norm_num : (0 : ℝ) < 1 / 11) nk.eps_pos).2 nk.eps_small
    norm_num at h
    linarith
  exact nk.toSpatialNeck.frontier_image_slab (by linarith) h11 (by norm_num)

def StrongNeck.toLocalNeck {eps : ℝ} {x : M} {t : ℝ} (nk : StrongNeck S eps x t) :
    LocalNeck S eps x t nk.region where
  strong := nk
  region_eq := rfl
  boundary_eq := nk.frontier_region

theorem canonicalAlternative_neck_of_strongNeck {eps : ℝ} {x : M} {t : ℝ} {C : ℝ}
    (nk : StrongNeck S eps x t) :
    Nonempty (CanonicalAlternative S eps C x t nk.region) :=
  ⟨CanonicalAlternative.neck nk.toLocalNeck⟩

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/NeckRegionBoundary.lean ======
