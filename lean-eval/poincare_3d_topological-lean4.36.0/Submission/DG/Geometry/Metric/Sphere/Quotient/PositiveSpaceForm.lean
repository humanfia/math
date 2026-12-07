-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Metric/Sphere/Polar/PuncturedOverlap.lean, DifferentialGeometry/Geometry/Metric/Sphere/Isometry/KillingHopf.lean, DifferentialGeometry/Geometry/Metric/Sphere/Quotient/PositiveCover.lean, DifferentialGeometry/Geometry/Metric/Sphere/Quotient/Cover.lean, DifferentialGeometry/Geometry/Metric/Sphere/Quotient/PositiveSpaceForm.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Geometry.Manifold.Instances.Sphere
import Submission.DG.Geometry.Geodesic.Naturality.LocalIsometry.Rigidity
import Submission.DG.Topology.Manifold.LocalDiffeomorph.Open
import Submission.DG.Geometry.Metric.Sphere.Polar.PuncturedCartan
import Submission.DG.Geometry.Metric.TensorInner.Fiber.MetricData
import Submission.DG.Topology.Covering.SimplyConnected
import Submission.DG.Geometry.Metric.Sphere.Round.BasisPoints
import Submission.DG.Bundle.FiberBundleHausdorff
import Submission.DG.Topology.Covering.CoveringMap
import Submission.DG.Geometry.Metric.UniversalCover.Completeness
import Submission.DG.Geometry.Metric.UniversalCover.Curvature
import Submission.DG.Geometry.Metric.Sphere.Isometry.Representation
import Submission.DG.Geometry.Metric.Sphere.Quotient.Descent
import Submission.DG.Geometry.Metric.UniversalCover.DeckIsometry
import Submission.DG.Topology.Covering.Fiber.Equivalence
import Submission.DG.Topology.Covering.Smooth.LocalDiffeomorph
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Submission.DG.Geometry.Curvature.Naturality.Pullback.Cross
import Submission.DG.Topology.Covering.DeckGroup
import Submission.DG.Topology.StandardModel

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Metric/Sphere/Polar/PuncturedOverlap.lean ======
section


set_option autoImplicit false

noncomputable section

open Function Metric Set
open scoped RealInnerProductSpace

namespace DifferentialGeometry
namespace Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)]

theorem sphere_compl_two_points_isPreconnected
    (hn : 1 < n) (p q : sphere (0 : E) 1) (hpq : p ≠ q) :
    IsPreconnected {x : sphere (0 : E) 1 | x ≠ p ∧ x ≠ q} := by
  classical
  let U : Set (sphere (0 : E) 1) := {x | x ≠ p ∧ x ≠ q}
  let e := stereographic' n p
  let a : EuclideanSpace ℝ (Fin n) := e q
  have hq_source : q ∈ e.source := by
    simpa only [e, stereographic'_source, mem_compl_iff,
      mem_singleton_iff] using hpq.symm
  have hU_source : U ⊆ e.source := by
    intro x hx
    simpa only [e, stereographic'_source, mem_compl_iff,
      mem_singleton_iff] using hx.1
  have himage :
      e '' U = ({a}ᶜ : Set (EuclideanSpace ℝ (Fin n))) := by
    apply Set.Subset.antisymm
    · rintro y ⟨x, hx, rfl⟩
      simp only [mem_compl_iff, mem_singleton_iff, a]
      intro heq
      exact hx.2 (e.injOn (hU_source hx) hq_source heq)
    · intro y hy
      have hy_target : y ∈ e.target := by
        simp only [e, stereographic'_target, mem_univ]
      let x : sphere (0 : E) 1 := e.symm y
      have hx_source : x ∈ e.source := e.map_target hy_target
      have hxp : x ≠ p := by
        simpa only [e, stereographic'_source, mem_compl_iff,
          mem_singleton_iff, x] using hx_source
      have hexy : e x = y := e.right_inv hy_target
      have hxq : x ≠ q := by
        intro hxq
        have hya : y ≠ a := by
          simpa only [mem_compl_iff, mem_singleton_iff] using hy
        apply hya
        calc
          y = e x := hexy.symm
          _ = e q := congrArg e hxq
          _ = a := rfl
      exact ⟨x, ⟨hxp, hxq⟩, hexy⟩
  let h : U ≃ₜ ({a}ᶜ : Set (EuclideanSpace ℝ (Fin n))) :=
    e.homeomorphOfImageSubsetSource hU_source himage
  have hrank :
      1 < Module.rank ℝ (EuclideanSpace ℝ (Fin n)) := by
    apply Module.one_lt_rank_of_one_lt_finrank
    simpa only [finrank_euclideanSpace_fin] using hn
  have htarget :
      IsPreconnected ({a}ᶜ : Set (EuclideanSpace ℝ (Fin n))) :=
    (isPathConnected_compl_singleton_of_one_lt_rank hrank a).isConnected.isPreconnected
  let : PreconnectedSpace ({a}ᶜ : Set (EuclideanSpace ℝ (Fin n))) :=
    Subtype.preconnectedSpace htarget
  have hsource : PreconnectedSpace U :=
    h.symm.surjective.denseRange.preconnectedSpace h.symm.continuous
  exact isPreconnected_iff_preconnectedSpace.mpr hsource

end Geometry
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/Sphere/Polar/PuncturedOverlap.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/Sphere/Isometry/KillingHopf.lean ======
section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

set_option autoImplicit false

noncomputable section

open Bundle Filter Function Manifold Metric Set
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry
namespace Geometry

variable {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
  [FiniteDimensional ℝ A]
variable {n : ℕ} [Fact (Module.finrank ℝ A = n + 1)] [NeZero n]

private instance sphereModel_neZero :
    NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) := by
  rw [finrank_euclideanSpace_fin]
  infer_instance

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable
  [RiemannianBundle
    (fun x : sphere (0 : A) 1 => TangentSpace (𝓡 n) x)]
  [PseudoEMetricSpace (sphere (0 : A) 1)]
  [@CompleteSpace (sphere (0 : A) 1)
    (@PseudoEMetricSpace.toUniformSpace _ ‹PseudoEMetricSpace (sphere (0 : A) 1)›)]
  [IsRiemannianManifold (𝓡 n) (sphere (0 : A) 1)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
    (fun x : sphere (0 : A) 1 => TangentSpace (𝓡 n) x)]

variable {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H} [J.Boundaryless]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold J ∞ N] [T2Space N] [SigmaCompactSpace N]
  [T2Space (TangentBundle J N)]

variable [RiemannianBundle (fun x : N => TangentSpace J x)]
  [PseudoEMetricSpace N] [IsRiemannianManifold J N] [CompleteSpace N]
  [ConnectedSpace N] [SimplyConnectedSpace N] [LocallyPathConnectedSpace N]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
    (fun x : N => TangentSpace J x)]

omit [FiniteDimensional ℝ A] [NeZero n]
  [RiemannianBundle
    (fun x : sphere (0 : A) 1 => TangentSpace (𝓡 n) x)]
  [PseudoEMetricSpace (sphere (0 : A) 1)]
  [@CompleteSpace (sphere (0 : A) 1)
    (@PseudoEMetricSpace.toUniformSpace _ ‹PseudoEMetricSpace (sphere (0 : A) 1)›)]
  [IsRiemannianManifold (𝓡 n) (sphere (0 : A) 1)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
    (fun x : sphere (0 : A) 1 => TangentSpace (𝓡 n) x)]
  [J.Boundaryless] [IsManifold J ∞ N] [T2Space N]
  [SigmaCompactSpace N] [T2Space (TangentBundle J N)]
  [RiemannianBundle (fun x : N => TangentSpace J x)]
  [PseudoEMetricSpace N] [IsRiemannianManifold J N] [CompleteSpace N]
  [ConnectedSpace N] [SimplyConnectedSpace N] [LocallyPathConnectedSpace N]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
    (fun x : N => TangentSpace J x)] in
private theorem hlocAt_congr_open
    {f₁ f₂ : sphere (0 : A) 1 → N}
    {U : Set (sphere (0 : A) 1)} {x : sphere (0 : A) 1}
    (hU : IsOpen U) (hxU : x ∈ U)
    (hf : IsLocalDiffeomorphAt (𝓡 n) J ∞ f₁ x)
    (heq : Set.EqOn f₂ f₁ U) :
    IsLocalDiffeomorphAt (𝓡 n) J ∞ f₂ x := by
  obtain ⟨Φ, hxΦ, hfΦ⟩ := hf
  let e : OpenPartialHomeomorph (sphere (0 : A) 1) N :=
    Φ.toOpenPartialHomeomorph.restrOpen U hU
  let Ψ : PartialDiffeomorph (𝓡 n) J (sphere (0 : A) 1) N ∞ :=
    { toPartialEquiv := e.toPartialEquiv
      open_source := e.open_source
      open_target := e.open_target
      contMDiffOn_toFun := by
        have hsub : e.source ⊆ Φ.source := by
          intro z hz
          change z ∈ Φ.source ∩ U at hz
          exact hz.1
        change ContMDiffOn (𝓡 n) J ∞ (Φ : sphere (0 : A) 1 → N) e.source
        exact Φ.contMDiffOn_toFun.mono hsub
      contMDiffOn_invFun := by
        have hsub : e.target ⊆ Φ.target := by
          intro z hz
          change z ∈ Φ.target ∩ Φ.symm ⁻¹' U at hz
          exact hz.1
        change ContMDiffOn J (𝓡 n) ∞ Φ.invFun e.target
        exact Φ.contMDiffOn_invFun.mono hsub }
  refine ⟨Ψ, ?_, ?_⟩
  · change x ∈ Φ.source ∩ U
    exact ⟨hxΦ, hxU⟩
  · intro z hz
    change z ∈ Φ.source ∩ U at hz
    change f₂ z = Φ z
    exact (heq hz.2).trans (hfΦ hz.1)

omit [SimplyConnectedSpace N] [LocallyPathConnectedSpace N]
  [ConnectedSpace N] in
theorem punctCartan_match
    (hn : 1 < n)
    (hRound : ∀ (x : sphere (0 : A) 1) (w : TangentSpace (𝓡 n) x),
      ‖w‖ₑ = ENNReal.ofReal
        (Real.sqrt ((roundMetric (E := A) (n := n)).inner x w w)))
    (g : SmoothRiemannianMetric J N)
    (hEnorm : DifferentialGeometry.Geometry.Riemannian.IsMetricNorm (I := J) (M := N) g)
    (hR : ∀ (x : N) (X Y Z : TangentSpace J x),
      (DifferentialGeometry.Geometry.Curvature.riemannOp
          (DifferentialGeometry.Geometry.Connection.LeviCivita (I := J) g) x)
        X Y Z =
          g.inner x Y Z • X - g.inner x X Z • Y)
    (p q : sphere (0 : A) 1) (hpq : p ≠ q) (hqneg : q ≠ -p)
    (p' : N)
    (i : EuclideanSpace ℝ (Fin n) ≃L[ℝ]
      EuclideanSpace ℝ (Fin n))
    (hi : ∀ a b : EuclideanSpace ℝ (Fin n),
      g.inner p' (i a) (i b) =
        (roundMetric (E := A) (n := n)).inner p a b) :
    ∃ j : EuclideanSpace ℝ (Fin n) ≃L[ℝ]
        EuclideanSpace ℝ (Fin n),
      (∀ a b : EuclideanSpace ℝ (Fin n),
        g.inner (punctCartan g hEnorm p' i p q) (j a) (j b) =
          (roundMetric (E := A) (n := n)).inner q a b) ∧
      Set.EqOn
        (punctCartan g hEnorm p' i p)
        (punctCartan g hEnorm
          (punctCartan g hEnorm p' i p q) j q)
        {x | x ≠ -p ∧ x ≠ -q} := by
  classical
  let Fp : sphere (0 : A) 1 → N :=
    punctCartan g hEnorm p' i p
  have hFpP :
      IsLocalDiffeomorphOn (𝓡 n) J ∞ Fp {x | x ≠ -p} := by
    simpa only [Fp] using
      punctCartan_local hRound g hEnorm p p' i hi hR
  have hqLocal : IsLocalDiffeomorphAt (𝓡 n) J ∞ Fp q :=
    hFpP ⟨q, hqneg⟩
  let j : EuclideanSpace ℝ (Fin n) ≃L[ℝ]
      EuclideanSpace ℝ (Fin n) :=
    hqLocal.mfderivToContinuousLinearEquiv (by decide)
  let q' : N := Fp q
  have hj (a b : EuclideanSpace ℝ (Fin n)) :
      g.inner q' (j a) (j b) =
        (roundMetric (E := A) (n := n)).inner q a b := by
    change g.inner (Fp q) ((j : EuclideanSpace ℝ (Fin n) →L[ℝ]
        EuclideanSpace ℝ (Fin n)) a) ((j : EuclideanSpace ℝ (Fin n) →L[ℝ]
        EuclideanSpace ℝ (Fin n)) b) =
      (roundMetric (E := A) (n := n)).inner q a b
    rw [show (j : EuclideanSpace ℝ (Fin n) →L[ℝ]
        EuclideanSpace ℝ (Fin n)) = mfderiv (𝓡 n) J Fp q from
      hqLocal.mfderivToContinuousLinearEquiv_coe (by decide)]
    exact punctCartan_inner hRound g hEnorm p p' i hi hR hqneg a b
  let Fq : sphere (0 : A) 1 → N :=
    punctCartan g hEnorm q' j q
  have hFqP :
      IsLocalDiffeomorphOn (𝓡 n) J ∞ Fq {x | x ≠ -q} := by
    simpa only [Fq] using
      punctCartan_local hRound g hEnorm q q' j hj hR
  let U : TopologicalSpace.Opens (sphere (0 : A) 1) :=
    ⟨{x | x ≠ -p ∧ x ≠ -q}, by
      change IsOpen
        (({-p} : Set (sphere (0 : A) 1))ᶜ ∩
          ({-q} : Set (sphere (0 : A) 1))ᶜ)
      exact isOpen_compl_singleton.inter isOpen_compl_singleton⟩
  have hUconn : IsPreconnected (U : Set (sphere (0 : A) 1)) := by
    change IsPreconnected {x : sphere (0 : A) 1 | x ≠ -p ∧ x ≠ -q}
    exact sphere_compl_two_points_isPreconnected hn (-p) (-q) (neg_injective.ne hpq)
  let : PreconnectedSpace U :=
    Subtype.preconnectedSpace hUconn
  let : SigmaCompactSpace U :=
    isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen (𝓡 n) U.isOpen)
  have hFpU :
      IsLocalDiffeomorphOn (𝓡 n) J ∞ Fp U := by
    intro x
    exact hFpP ⟨x, x.property.1⟩
  have hFqU :
      IsLocalDiffeomorphOn (𝓡 n) J ∞ Fq U := by
    intro x
    exact hFqP ⟨x, x.property.2⟩
  have mfd_restrict
      (F : sphere (0 : A) 1 → N)
      (hF : IsLocalDiffeomorphOn (𝓡 n) J ∞ F U)
      (x : U) (v : TangentSpace (𝓡 n) x) :
      mfderiv (𝓡 n) J (fun y : U => F y) x v =
        mfderiv (𝓡 n) J F (x : sphere (0 : A) 1) v := by
    have hval :
        MDifferentiableAt (𝓡 n) (𝓡 n)
          (Subtype.val : U → sphere (0 : A) 1) x :=
      ((contMDiff_subtype_val (I := 𝓡 n) (U := U)).contMDiffAt).mdifferentiableAt
        (by decide : (∞ : WithTop ℕ∞) ≠ 0)
    have hFdiff :
        MDifferentiableAt (𝓡 n) J F (x : sphere (0 : A) 1) :=
      (hF x).mdifferentiableAt (by decide : (∞ : WithTop ℕ∞) ≠ 0)
    have hc :=
      mfderiv_comp x hFdiff hval
    rw [show (fun y : U => F y) = F ∘ (Subtype.val : U → sphere (0 : A) 1) by
      rfl]
    rw [hc]
    have hvval :
        mfderiv (𝓡 n) (𝓡 n) (Subtype.val : U → sphere (0 : A) 1) x v = v := by
      simpa only using mfderiv_subtype_val_apply (I := 𝓡 n) U x v
    rw [ContinuousLinearMap.comp_apply, hvval]
  have hpres1 :
      ∀ (x : U) (v w : TangentSpace (𝓡 n) x),
        ((roundMetric (E := A) (n := n)).restrictOpen
            (I := 𝓡 n) U).inner x v w =
          g.inner (Fp x)
            (mfderiv (𝓡 n) J (fun y : U => Fp y) x v)
            (mfderiv (𝓡 n) J (fun y : U => Fp y) x w) := by
    intro x v w
    rw [SmoothRiemannianMetric.restrictOpen_inner,
      mfd_restrict Fp hFpU x v, mfd_restrict Fp hFpU x w]
    exact
      (punctCartan_inner hRound g hEnorm p p' i hi hR
        x.property.1 v w).symm
  have hpres2 :
      ∀ (x : U) (v w : TangentSpace (𝓡 n) x),
        ((roundMetric (E := A) (n := n)).restrictOpen
            (I := 𝓡 n) U).inner x v w =
          g.inner (Fq x)
            (mfderiv (𝓡 n) J (fun y : U => Fq y) x v)
            (mfderiv (𝓡 n) J (fun y : U => Fq y) x w) := by
    intro x v w
    rw [SmoothRiemannianMetric.restrictOpen_inner,
      mfd_restrict Fq hFqU x v, mfd_restrict Fq hFqU x w]
    exact
      (punctCartan_inner hRound g hEnorm q q' j hj hR
        x.property.2 v w).symm
  let x₀ : U :=
    ⟨q, hqneg, ne_neg_of_mem_unit_sphere ℝ q⟩
  have hxval :
      (fun x : U => Fp x) x₀ = (fun x : U => Fq x) x₀ := by
    change Fp q = Fq q
    simp only [Fq, q', punctCartan_self]
  have hxder :
      mfderiv (𝓡 n) J (fun x : U => Fp x) x₀ =
        mfderiv (𝓡 n) J (fun x : U => Fq x) x₀ := by
    ext v
    have h1 := DFunLike.congr_fun
      (hqLocal.mfderivToContinuousLinearEquiv_coe (by decide)) v
    have h2 := DFunLike.congr_fun
      (punctCartan_mfd hRound g hEnorm q' j q) v
    have h1' : mfderiv (𝓡 n) J Fp q v = j v := by
      exact h1.symm
    have h2' : j v = mfderiv (𝓡 n) J Fq q v := by
      exact h2.symm
    have hFpRest :
        mfderiv (𝓡 n) J (fun x : U => Fp x) x₀ v =
          mfderiv (𝓡 n) J Fp q v := by
      simpa only [x₀] using mfd_restrict Fp hFpU x₀ v
    have hFqRest :
        mfderiv (𝓡 n) J (fun x : U => Fq x) x₀ v =
          mfderiv (𝓡 n) J Fq q v := by
      simpa only [x₀] using mfd_restrict Fq hFqU x₀ v
    exact hFpRest.trans ((h1'.trans h2').trans hFqRest.symm)
  have heq :
      (fun x : U => Fp x) = (fun x : U => Fq x) :=
    Riemannian.localIso_rigid
      ((roundMetric (E := A) (n := n)).restrictOpen
        (I := 𝓡 n) U)
      g
      (isLocalDiffeomorph_restrict_open U hFpU)
      (isLocalDiffeomorph_restrict_open U hFqU)
      hpres1 hpres2 x₀ hxval hxder
  refine ⟨j, ?_, ?_⟩
  · simpa only [q', Fp] using hj
  · intro x hx
    have hx' := congrFun heq (⟨x, hx⟩ : U)
    simpa only [Fp, Fq, q'] using hx'

omit [ConnectedSpace N] in
theorem sphere_diffeo_one
    (hn : 1 < n)
    (hRound : ∀ (x : sphere (0 : A) 1) (w : TangentSpace (𝓡 n) x),
      ‖w‖ₑ = ENNReal.ofReal
        (Real.sqrt ((roundMetric (E := A) (n := n)).inner x w w)))
    (g : SmoothRiemannianMetric J N)
    (hEnorm : DifferentialGeometry.Geometry.Riemannian.IsMetricNorm (I := J) (M := N) g)
    (hR : ∀ (x : N) (X Y Z : TangentSpace J x),
      (DifferentialGeometry.Geometry.Curvature.riemannOp
          (DifferentialGeometry.Geometry.Connection.LeviCivita (I := J) g) x)
        X Y Z =
          g.inner x Y Z • X - g.inner x X Z • Y)
    (p q : sphere (0 : A) 1) (hpq : p ≠ q) (hqneg : q ≠ -p)
    (p' : N) :
    ∃ d : Diffeomorph (𝓡 n) J (sphere (0 : A) 1) N ∞,
      ∀ (x : sphere (0 : A) 1)
        (Y Z : TangentSpace (𝓡 n) x),
        g.inner (d x)
            (mfderiv (𝓡 n) J
              (d : sphere (0 : A) 1 → N) x Y)
            (mfderiv (𝓡 n) J
              (d : sphere (0 : A) 1 → N) x Z) =
          (roundMetric (E := A) (n := n)).inner x Y Z := by
  classical
  let gS : SmoothRiemannianMetric (𝓡 n) (sphere (0 : A) 1) :=
    roundMetric (E := A) (n := n)
  let DS := Tensor0SBundle.tangentMetricData (I := 𝓡 n) gS p
  let DT := Tensor0SBundle.tangentMetricData (I := J) g p'
  obtain ⟨i, hiData⟩ :=
    Tensor0SBundle.MetricFiberData.exists_metric_cle
      DS.metric DT.metric (by rfl)
  have hi (a b : EuclideanSpace ℝ (Fin n)) :
      g.inner p' (i a) (i b) =
        (roundMetric (E := A) (n := n)).inner p a b := by
    change DT.metric.inner (i a) (i b) = DS.metric.inner a b
    exact hiData a b
  obtain ⟨j, hj, hmatch⟩ :=
    punctCartan_match hn hRound g hEnorm hR
      p q hpq hqneg p' i hi
  let Fp : sphere (0 : A) 1 → N :=
    punctCartan g hEnorm p' i p
  let q' : N := Fp q
  let Fq : sphere (0 : A) 1 → N :=
    punctCartan g hEnorm q' j q
  have hj' (a b : EuclideanSpace ℝ (Fin n)) :
      g.inner q' (j a) (j b) =
        (roundMetric (E := A) (n := n)).inner q a b := by
    simpa only [q', Fp] using hj a b
  let P : Set (sphere (0 : A) 1) := {x | x ≠ -p}
  let Q : Set (sphere (0 : A) 1) := {x | x ≠ -q}
  have hPopen : IsOpen P := by
    change IsOpen (({-p} : Set (sphere (0 : A) 1))ᶜ)
    exact isOpen_compl_singleton
  have hQopen : IsOpen Q := by
    change IsOpen (({-q} : Set (sphere (0 : A) 1))ᶜ)
    exact isOpen_compl_singleton
  have hcover : P ∪ Q = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    by_cases hxP : x = -p
    · right
      change x ≠ -q
      intro hxQ
      apply hpq
      exact neg_injective (hxP.symm.trans hxQ)
    · exact Or.inl hxP
  have hFpLocal :
      IsLocalDiffeomorphOn (𝓡 n) J ∞ Fp P := by
    simpa only [Fp, P] using
      punctCartan_local hRound g hEnorm p p' i hi hR
  have hFqLocal :
      IsLocalDiffeomorphOn (𝓡 n) J ∞ Fq Q := by
    simpa only [Fq, Q] using
      punctCartan_local hRound g hEnorm q q' j hj' hR
  have hmatch' : Set.EqOn Fp Fq (P ∩ Q) := by
    intro x hx
    simpa only [Fp, Fq, q', P, Q] using hmatch hx
  let F : sphere (0 : A) 1 → N :=
    P.piecewise Fp Fq
  have hFP : Set.EqOn F Fp P := by
    intro x hx
    change P.piecewise Fp Fq x = Fp x
    exact Set.piecewise_eq_of_mem P Fp Fq hx
  have hFQ : Set.EqOn F Fq Q := by
    intro x hxQ
    by_cases hxP : x ∈ P
    · have hxEq := hmatch' ⟨hxP, hxQ⟩
      change P.piecewise Fp Fq x = Fq x
      rw [Set.piecewise_eq_of_mem P Fp Fq hxP]
      exact hxEq
    · change P.piecewise Fp Fq x = Fq x
      exact Set.piecewise_eq_of_notMem P Fp Fq hxP
  have hFlocal : IsLocalDiffeomorph (𝓡 n) J ∞ F := by
    rw [isLocalDiffeomorph_iff_isLocalDiffeomorphOn_univ, ← hcover]
    rintro ⟨x, hxP | hxQ⟩
    · exact hlocAt_congr_open hPopen hxP
        (hFpLocal ⟨x, hxP⟩) hFP
    · exact hlocAt_congr_open hQopen hxQ
        (hFqLocal ⟨x, hxQ⟩) hFQ
  have hFinner :
      ∀ (x : sphere (0 : A) 1)
        (Y Z : TangentSpace (𝓡 n) x),
        g.inner (F x)
            (mfderiv (𝓡 n) J F x Y)
            (mfderiv (𝓡 n) J F x Z) =
          (roundMetric (E := A) (n := n)).inner x Y Z := by
    intro x Y Z
    have hx : x ∈ P ∪ Q := by
      rw [hcover]
      exact Set.mem_univ x
    rcases hx with hxP | hxQ
    · have heq : F =ᶠ[𝓝 x] Fp :=
        Filter.eventuallyEq_of_mem (hPopen.mem_nhds hxP) hFP
      rw [heq.eq_of_nhds, heq.mfderiv_eq]
      exact punctCartan_inner hRound g hEnorm p p' i hi hR hxP Y Z
    · have heq : F =ᶠ[𝓝 x] Fq :=
        Filter.eventuallyEq_of_mem (hQopen.mem_nhds hxQ) hFQ
      rw [heq.eq_of_nhds, heq.mfderiv_eq]
      exact punctCartan_inner hRound g hEnorm q q' j hj' hR hxQ Y Z
  have hfr : 1 < Module.finrank ℝ A := by
    rw [show Module.finrank ℝ A = n + 1 from Fact.out]
    omega
  let : PreconnectedSpace (sphere (0 : A) 1) :=
    Subtype.preconnectedSpace
      (isPreconnected_sphere
        (Module.one_lt_rank_of_one_lt_finrank hfr) (0 : A) 1)
  let : Nonempty (sphere (0 : A) 1) := ⟨p⟩
  have hcov : IsCoveringMap F :=
    hFlocal.isLocalHomeomorph.covering_compact
  let d : Diffeomorph (𝓡 n) J (sphere (0 : A) 1) N ∞ :=
    hcov.diffeomorphSc hFlocal
  refine ⟨d, ?_⟩
  intro x Y Z
  have hd : (d : sphere (0 : A) 1 → N) = F :=
    hcov.coe_diffeomorph_sc hFlocal
  rw [hd]
  exact hFinner x Y Z

end Geometry
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/Sphere/Isometry/KillingHopf.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/Sphere/Quotient/PositiveCover.lean ======
section

open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section

open Bundle Metric
open scoped ContDiff Manifold

namespace DifferentialGeometry
namespace Geometry

variable {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
  [FiniteDimensional ℝ A]
variable {n : ℕ} [Fact (Module.finrank ℝ A = n + 1)] [NeZero n]

universe u

variable {Q : Type u} [TopologicalSpace Q]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) Q]
  [IsManifold (𝓡 n) ∞ Q]
  [T2Space Q] [SigmaCompactSpace Q]
  [CompactSpace Q] [ConnectedSpace Q] [Inhabited Q]
  [LocallyPathConnectedSpace Q]
  [DifferentialGeometry.Geometry.Riemannian.Topology.SemilocallySimplyConnectedSpace Q]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem sphereCover_one
    (hn : 1 < n)
    (g : SmoothRiemannianMetric (𝓡 n) Q)
    (c : ℝ) (hc : 0 < c)
    (hsec : ∀ x : Q, ∀ X Y : TangentSpace (𝓡 n) x,
      DifferentialGeometry.Geometry.Curvature.metricRm04StandardAt
          (I := 𝓡 n) (M := Q) g x X Y Y X =
        c * (g.inner x X X * g.inner x Y Y -
          g.inner x X Y * g.inner x X Y))
    (p q : sphere (0 : A) 1) (hpq : p ≠ q) (hqneg : q ≠ -p) :
    ∃ d : Diffeomorph (𝓡 n) (𝓡 n) (sphere (0 : A) 1)
        (DifferentialGeometry.Geometry.Riemannian.Topology.UniversalCover Q) ∞,
      ∀ (x : sphere (0 : A) 1)
        (Y Z : TangentSpace (𝓡 n) x),
        (DifferentialGeometry.Geometry.Riemannian.Topology.UniversalCover.liftedMetric
            (I := 𝓡 n)
            (DifferentialGeometry.scaleMetric
              (I := 𝓡 n) c hc g)).inner (d x)
            (mfderiv (𝓡 n) (𝓡 n)
              (d : sphere (0 : A) 1 →
                DifferentialGeometry.Geometry.Riemannian.Topology.UniversalCover Q)
              x Y)
            (mfderiv (𝓡 n) (𝓡 n)
              (d : sphere (0 : A) 1 →
                DifferentialGeometry.Geometry.Riemannian.Topology.UniversalCover Q)
              x Z) =
          (roundMetric (E := A) (n := n)).inner x Y Z := by
  classical
  let g₁ : SmoothRiemannianMetric (𝓡 n) Q :=
    DifferentialGeometry.scaleMetric
      (I := 𝓡 n) c hc g
  have : LocallyCompactSpace Q :=
    Manifold.locallyCompact_of_finiteDimensional (M := Q) (𝓡 n)
  let : RiemannianBundle
      (fun x : Q => TangentSpace (𝓡 n) x) :=
    ⟨g₁.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
      (fun x : Q => TangentSpace (𝓡 n) x) :=
    ⟨g₁.inner, g₁.contMDiff.continuous, fun _ _ _ => rfl⟩
  let : PseudoEMetricSpace Q :=
    PseudoEMetricSpace.ofRiemannianMetric (𝓡 n) Q
  let : IsRiemannianManifold (𝓡 n) Q :=
    ⟨fun _ _ => rfl⟩
  let : CompleteSpace Q := inferInstance
  let gUC :
      SmoothRiemannianMetric (𝓡 n)
        (DifferentialGeometry.Geometry.Riemannian.Topology.UniversalCover Q) :=
    DifferentialGeometry.Geometry.Riemannian.Topology.UniversalCover.liftedMetric
      (I := 𝓡 n) g₁
  have :
      RegularSpace
        (DifferentialGeometry.Geometry.Riemannian.Topology.UniversalCover Q) :=
    DifferentialGeometry.Geometry.Riemannian.Topology.UniversalCover.uc_regularSpace
      (𝓡 n)
  let : RiemannianBundle
      (fun x :
          DifferentialGeometry.Geometry.Riemannian.Topology.UniversalCover Q =>
        TangentSpace (𝓡 n) x) :=
    ⟨gUC.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
      (fun x :
          DifferentialGeometry.Geometry.Riemannian.Topology.UniversalCover Q =>
        TangentSpace (𝓡 n) x) :=
    ⟨gUC.inner, gUC.contMDiff.continuous, fun _ _ _ => rfl⟩
  let :
      PseudoEMetricSpace
        (DifferentialGeometry.Geometry.Riemannian.Topology.UniversalCover Q) :=
    DifferentialGeometry.Geometry.Riemannian.Topology.UniversalCover.ucPseudoEMetricSpace
      (I := 𝓡 n) (M := Q) gUC
  let :
      IsRiemannianManifold (𝓡 n)
        (DifferentialGeometry.Geometry.Riemannian.Topology.UniversalCover Q) :=
    DifferentialGeometry.Geometry.Riemannian.Topology.UniversalCover.isRiemannianManifold
      (I := 𝓡 n) (M := Q) gUC
  have hEnormBase :
      ∀ (x : Q) (v : TangentSpace (𝓡 n) x),
        ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g₁.inner x v v)) := by
    intro x v
    rw [← ofReal_norm, norm_eq_sqrt_real_inner]
    rfl
  have hEnormCover :
      ∀ (x :
          DifferentialGeometry.Geometry.Riemannian.Topology.UniversalCover Q)
        (v : TangentSpace (𝓡 n) x),
        ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (gUC.inner x v v)) := by
    intro x v
    rw [← ofReal_norm, norm_eq_sqrt_real_inner]
    rfl
  let :
      CompleteSpace
        (DifferentialGeometry.Geometry.Riemannian.Topology.UniversalCover Q) :=
    DifferentialGeometry.Geometry.Riemannian.Topology.UniversalCover.completeSpace_of_complete
      (I := 𝓡 n) (M := Q) g₁ hEnormBase hEnormCover
  let :
      LocallyPathConnectedSpace
        (DifferentialGeometry.Geometry.Riemannian.Topology.UniversalCover Q) :=
    ChartedSpace.locallyPathConnectedSpace
      (EuclideanSpace ℝ (Fin n))
      (DifferentialGeometry.Geometry.Riemannian.Topology.UniversalCover Q)
  let : RiemannianBundle
      (fun x : sphere (0 : A) 1 => TangentSpace (𝓡 n) x) :=
    roundBundle (A := A) (n := n)
  let : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
      (fun x : sphere (0 : A) 1 => TangentSpace (𝓡 n) x) :=
    ⟨(roundMetric (E := A) (n := n)).inner,
      (roundMetric (E := A) (n := n)).contMDiff.continuous,
      fun _ _ _ => rfl⟩
  let spherePseudo : PseudoEMetricSpace (sphere (0 : A) 1) :=
    PseudoEMetricSpace.ofRiemannianMetric (𝓡 n) (sphere (0 : A) 1)
  let : IsRiemannianManifold (𝓡 n) (sphere (0 : A) 1) :=
    ⟨fun _ _ => rfl⟩
  let : @CompleteSpace (sphere (0 : A) 1)
      (@PseudoEMetricSpace.toUniformSpace _ spherePseudo) :=
    @complete_of_compact (sphere (0 : A) 1)
      (@PseudoEMetricSpace.toUniformSpace _ spherePseudo) (by
        infer_instance)
  have hRound :
      ∀ (x : sphere (0 : A) 1) (w : TangentSpace (𝓡 n) x),
        ‖w‖ₑ = ENNReal.ofReal
          (Real.sqrt ((roundMetric (E := A) (n := n)).inner x w w)) := by
    simpa only using (round_enorm (A := A) (n := n))
  refine sphere_diffeo_one
    (A := A) (n := n) (J := 𝓡 n)
    (N := DifferentialGeometry.Geometry.Riemannian.Topology.UniversalCover Q)
    hn hRound gUC hEnormCover ?_ p q hpq hqneg
      (DifferentialGeometry.Geometry.Riemannian.Topology.UniversalCover.basePoint
      (X := Q))
  change ∀ (x' :
      DifferentialGeometry.Geometry.Riemannian.Topology.UniversalCover Q)
      (X Y Z : EuclideanSpace ℝ (Fin n)), _
  intro x' X Y Z
  exact
    DifferentialGeometry.Geometry.Riemannian.Topology.UniversalCover.riemannOp_lift_one
      (I := 𝓡 n) (M := Q) g c hc hsec x' X Y Z

end Geometry
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/Sphere/Quotient/PositiveCover.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/Sphere/Quotient/Cover.lean ======
section


open DifferentialGeometry.Geometry.Curvature


noncomputable section

open Bundle Function Manifold Metric Module
open scoped ContDiff Manifold RealInnerProductSpace Topology

namespace DifferentialGeometry
namespace Geometry

open Riemannian.Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {n : ℕ} [Fact (finrank ℝ E = n + 1)] [NeZero n]

noncomputable def roundQuotientUC
    {Q : Type*} [TopologicalSpace Q]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) Q]
    [IsManifold (𝓡 n) ∞ Q] [T2Space Q] [SigmaCompactSpace Q]
    [BoundarylessManifold (𝓡 n) Q]
    [ConnectedSpace Q] [LocallyPathConnectedSpace Q]
    [Riemannian.Topology.SemilocallySimplyConnectedSpace Q] [Inhabited Q]
    (g : SmoothRiemannianMetric (𝓡 n) Q)
    (d : sphere (0 : E) 1 ≃ₘ⟮𝓡 n, 𝓡 n⟯ UniversalCover Q)
    (hd : ∀ x (v w : TangentSpace (𝓡 n) x),
      (UniversalCover.liftedMetric (I := 𝓡 n) g).inner (d x)
          (mfderiv (𝓡 n) (𝓡 n) d x v)
          (mfderiv (𝓡 n) (𝓡 n) d x w) =
        (roundMetric (E := E) (n := n)).inner x v w) :
    RoundSphereQuotient E n := by
  classical
  let φ (a : FundamentalGroup Q (default : Q)) :
      sphere (0 : E) 1 ≃ₘ⟮𝓡 n, 𝓡 n⟯ sphere (0 : E) 1 :=
    (d.trans (UniversalCover.deckDiffeo (I := 𝓡 n) a)).trans d.symm
  have hone : ∀ x, φ 1 x = x := by
    intro x
    dsimp only [φ]
    change d.symm ((1 : FundamentalGroup Q (default : Q)) • d x) = x
    rw [one_smul, d.symm_apply_apply]
  have hmul : ∀ a b x, φ (a * b) x = φ a (φ b x) := by
    intro a b x
    change d.symm ((a * b) • d x) =
      d.symm (a • d (d.symm (b • d x)))
    simp only [d.apply_symm_apply, mul_smul]
  have hiso : ∀ a x (v w : TangentSpace (𝓡 n) x),
      (roundMetric (E := E) (n := n)).inner x v w =
        (roundMetric (E := E) (n := n)).inner (φ a x)
          (mfderiv (𝓡 n) (𝓡 n) (φ a) x v)
          (mfderiv (𝓡 n) (𝓡 n) (φ a) x w) := by
    intro a x v w
    have hconj (z : sphere (0 : E) 1)
        (u : TangentSpace (𝓡 n) z) :
        mfderiv (𝓡 n) (𝓡 n) d (φ a z)
            (mfderiv (𝓡 n) (𝓡 n) (φ a) z u) =
          mfderiv (𝓡 n) (𝓡 n)
              (fun q : UniversalCover Q => a • q) (d z)
            (mfderiv (𝓡 n) (𝓡 n) d z u) := by
      have hfun :
          (d ∘ (φ a : sphere (0 : E) 1 → sphere (0 : E) 1)) =
            ((fun q : UniversalCover Q => a • q) ∘ d) := by
        funext y
        simp only [φ, Diffeomorph.coe_trans, Function.comp_apply,
          d.apply_symm_apply]
        rfl
      have hleft := mfderiv_comp_apply
        (g := (d : sphere (0 : E) 1 → UniversalCover Q))
        (f := (φ a : sphere (0 : E) 1 → sphere (0 : E) 1))
        (x := z)
        (d.contMDiff.mdifferentiableAt (by simp))
        ((φ a).contMDiff.mdifferentiableAt (by simp)) u
      rw [hfun] at hleft
      have hright := mfderiv_comp_apply
        (g := fun q : UniversalCover Q => a • q)
        (f := (d : sphere (0 : E) 1 → UniversalCover Q))
        (x := z)
        ((UniversalCover.deckDiffeo (I := 𝓡 n) a).contMDiff.mdifferentiableAt
          (by simp))
        (d.contMDiff.mdifferentiableAt (by simp)) u
      exact hleft.symm.trans hright
    have hbase : d (φ a x) = a • d x := by
      simp only [φ, Diffeomorph.coe_trans, Function.comp_apply,
        d.apply_symm_apply]
      rfl
    calc
      (roundMetric (E := E) (n := n)).inner x v w =
          (UniversalCover.liftedMetric (I := 𝓡 n) g).inner (d x)
            (mfderiv (𝓡 n) (𝓡 n) d x v)
            (mfderiv (𝓡 n) (𝓡 n) d x w) :=
        (hd x v w).symm
      _ = (UniversalCover.liftedMetric (I := 𝓡 n) g).inner (a • d x)
            (mfderiv (𝓡 n) (𝓡 n)
                (fun q : UniversalCover Q => a • q) (d x)
              (mfderiv (𝓡 n) (𝓡 n) d x v))
            (mfderiv (𝓡 n) (𝓡 n)
                (fun q : UniversalCover Q => a • q) (d x)
              (mfderiv (𝓡 n) (𝓡 n) d x w)) :=
        (UniversalCover.deck_inner (I := 𝓡 n) g a (d x)
          (mfderiv (𝓡 n) (𝓡 n) d x v)
          (mfderiv (𝓡 n) (𝓡 n) d x w)).symm
      _ = (UniversalCover.liftedMetric (I := 𝓡 n) g).inner (d (φ a x))
            (mfderiv (𝓡 n) (𝓡 n) d (φ a x)
              (mfderiv (𝓡 n) (𝓡 n) (φ a) x v))
            (mfderiv (𝓡 n) (𝓡 n) d (φ a x)
              (mfderiv (𝓡 n) (𝓡 n) (φ a) x w)) := by
        rw [hbase, ← hconj x v, ← hconj x w]
        rfl
      _ = (roundMetric (E := E) (n := n)).inner (φ a x)
            (mfderiv (𝓡 n) (𝓡 n) (φ a) x v)
            (mfderiv (𝓡 n) (𝓡 n) (φ a) x w) :=
        hd (φ a x)
          (mfderiv (𝓡 n) (𝓡 n) (φ a) x v)
          (mfderiv (𝓡 n) (𝓡 n) (φ a) x w)
  let ρ : FundamentalGroup Q (default : Q) →* (E ≃ₗᵢ[ℝ] E) :=
    Classical.choose
      (orth_rep_of_iso (E := E) (n := n) φ
        (Nat.pos_of_ne_zero (NeZero.ne n)) hone hmul hiso)
  have hρ : ∀ a, sphereDiffeo (n := n) (ρ a) = φ a :=
    Classical.choose_spec
      (orth_rep_of_iso (E := E) (n := n) φ
        (Nat.pos_of_ne_zero (NeZero.ne n)) hone hmul hiso)
  let proj : sphere (0 : E) 1 → Q := UniversalCover.proj ∘ d
  have hprojSurj :
      Function.Surjective (UniversalCover.proj : UniversalCover Q → Q) := by
    let : PathConnectedSpace Q :=
      PathConnectedSpace.of_locallyPathConnectedSpace
    intro x
    let γ : Path (default : Q) x :=
      PathConnectedSpace.somePath default x
    exact ⟨⟨x, Path.Homotopic.Quotient.mk γ⟩, rfl⟩
  have hsurj : Function.Surjective proj :=
    hprojSurj.comp d.surjective
  have hloc :
      IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ proj := by
    exact isLocalDiffeomorph_comp (UniversalCover.proj_localDiffeo (I := 𝓡 n) (M := Q))
      d.isLocalDiffeomorph
  letI : CompactSpace (UniversalCover Q) := d.toHomeomorph.compactSpace
  letI : Finite (FundamentalGroup Q (default : Q)) :=
    UniversalCover.finite_pi1_of_uc
  refine
    { Q := Q
      Γ := FundamentalGroup Q (default : Q)
      ρ := ρ
      action_free := ?_
      proj := proj
      proj_smooth :=
        (UniversalCover.proj_contMDiff (I := 𝓡 n) (M := Q)).comp d.contMDiff
      proj_smul := ?_
      proj_eq_imp := ?_
      sectionAt := fun x => LocalSmoothSection.ofLocal hsurj hloc x }
  · intro a x hfix
    rw [hρ a] at hfix
    apply (UniversalCover.deckAct_eq_self_iff (d x)).mp
    have h := congrArg d hfix
    simp only [φ, Diffeomorph.coe_trans, Function.comp_apply,
      d.apply_symm_apply] at h
    change a • d x = d x at h
    exact h
  · intro a x
    change UniversalCover.proj (d (sphereDiffeo (ρ a) x)) =
      UniversalCover.proj (d x)
    rw [hρ a]
    have hφbase : d (φ a x) = a • d x := by
      simp only [φ, Diffeomorph.coe_trans, Function.comp_apply,
        d.apply_symm_apply]
      rfl
    rw [hφbase]
    exact UniversalCover.proj_deckAct a (d x)
  · intro x y hxy
    change UniversalCover.proj (d x) = UniversalCover.proj (d y) at hxy
    have hdeck :
        ∃ a : FundamentalGroup Q (default : Q), a • d x = d y :=
      (UniversalCover.proj_eq_iff_smul (d x) (d y)).mp hxy
    obtain ⟨a, ha⟩ := hdeck
    refine ⟨a, ?_⟩
    rw [hρ a]
    apply d.injective
    simp only [φ, Diffeomorph.coe_trans, Function.comp_apply]
    change d (d.symm ((UniversalCover.deckDiffeo (I := 𝓡 n) a) (d x))) = d y
    rw [Diffeomorph.apply_symm_apply]
    change a • d x = d y
    exact ha

end Geometry
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/Sphere/Quotient/Cover.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/Sphere/Quotient/PositiveSpaceForm.lean ======
section


open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section

open Bundle Metric
open scoped ContDiff Manifold

namespace DifferentialGeometry
namespace Geometry

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

private instance roundSphereFinFact (n : ℕ) :
    Fact (Module.finrank ℝ
      (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
  ⟨by rw [finrank_euclideanSpace_fin]⟩

theorem exists_round_sphere_quotient_cover_of_constant_positive_sectional_curvature
    {n : ℕ} (hn : 1 < n)
    (hcompact : CompactSpace M) (hconn : ConnectedSpace M)
    (hbdry : I.Boundaryless) (hdim : Module.finrank ℝ E = n)
    (g : SmoothRiemannianMetric I M) (c : ℝ) (hc : 0 < c)
    (hsec : ∀ x : M, ∀ X Y : TangentSpace I x,
      metricRm04StandardAt (I := I) (M := M) g x X Y Y X =
        c * (g.inner x X X * g.inner x Y Y -
          g.inner x X Y * g.inner x X Y)) :
    ∃ cover : sphere
        (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → M,
      IsLocalDiffeomorph (𝓡 n) I ∞ cover ∧
        IsQuotientCoveringMap cover (coveringDeckGroup cover) ∧
        ∀ (x : sphere
            (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
          (v w : TangentSpace (𝓡 n) x),
          (scaleMetric c hc g).inner (cover x)
              (mfderiv (𝓡 n) I cover x v)
              (mfderiv (𝓡 n) I cover x w) =
            (roundMetric
              (E := EuclideanSpace ℝ (Fin (n + 1)))
              (n := n)).inner x v w := by
  classical
  let : CompactSpace M := hcompact
  let : ConnectedSpace M := hconn
  let : I.Boundaryless := hbdry
  let : NeZero (Module.finrank ℝ E) :=
    ⟨by rw [hdim]; omega⟩
  let : NeZero n := ⟨by omega⟩
  let e : E ≃L[ℝ] EuclideanSpace ℝ (Fin n) := by
    exact ContinuousLinearEquiv.ofFinrankEq (by
      rw [hdim, finrank_euclideanSpace_fin])
  let S := Topology.standardModelCopy (I := I) (M := M) e
  let : CompactSpace S.Q := S.equiv.toHomeomorph.compactSpace
  let : ConnectedSpace S.Q :=
    S.equiv.surjective.connectedSpace S.equiv.continuous
  let : Inhabited S.Q := Classical.inhabited_of_nonempty inferInstance
  let : LocallyPathConnectedSpace S.Q :=
    ChartedSpace.locallyPathConnectedSpace
      (EuclideanSpace ℝ (Fin n)) S.Q
  let : Riemannian.Topology.SemilocallySimplyConnectedSpace S.Q :=
    Riemannian.Topology.manifold_semilocallySimplyConnectedSpace
      (I := 𝓡 n) (M := S.Q)
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) := by
    rw [finrank_euclideanSpace_fin]
    infer_instance
  let gQ : SmoothRiemannianMetric (𝓡 n) S.Q :=
    Diffeomorph.pullbackMetricCross (I := 𝓡 n) (J := I) g S.equiv.symm
  have hsecQ :
      ∀ x : S.Q, ∀ X Y : TangentSpace (𝓡 n) x,
        metricRm04StandardAt (I := 𝓡 n) (M := S.Q) gQ x X Y Y X =
          c * (gQ.inner x X X * gQ.inner x Y Y -
            gQ.inner x X Y * gQ.inner x X Y) := by
    intro x X Y
    rw [metricRm04Standard_pullbackCross g S.equiv.symm x X Y Y X,
      hsec,
      ← Diffeomorph.pullbackMetricCross_inner g S.equiv.symm x X X,
      ← Diffeomorph.pullbackMetricCross_inner g S.equiv.symm x Y Y,
      ← Diffeomorph.pullbackMetricCross_inner g S.equiv.symm x X Y]
  let i0 : Fin (n + 1) := ⟨0, by omega⟩
  let i1 : Fin (n + 1) := ⟨1, by omega⟩
  let p : sphere
      (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
    sphereBasisPt i0
  let q : sphere
      (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
    sphereBasisPt i1
  have hi : i0 ≠ i1 := by
    intro hi
    have := congrArg Fin.val hi
    simp [i0, i1] at this
  have hpq : p ≠ q := by
    simpa only [p, q] using sphereBasisPt_ne hi
  have hqneg : q ≠ -p := by
    simpa only [p, q] using sphereBasisPt_ne_neg hi
  obtain ⟨d, hd⟩ := sphereCover_one
    (A := EuclideanSpace ℝ (Fin (n + 1))) (n := n) (Q := S.Q)
    hn gQ c hc hsecQ p q hpq hqneg
  let proj : sphere
      (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → S.Q :=
    Riemannian.Topology.UniversalCover.proj ∘ d
  let cover : sphere
      (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → M :=
    S.equiv.symm ∘ proj
  have hprojSurj : Function.Surjective
      (Riemannian.Topology.UniversalCover.proj :
        Riemannian.Topology.UniversalCover S.Q → S.Q) := by
    let : PathConnectedSpace S.Q :=
      PathConnectedSpace.of_locallyPathConnectedSpace
    intro x
    let gamma : Path (default : S.Q) x :=
      PathConnectedSpace.somePath default x
    exact ⟨⟨x, Path.Homotopic.Quotient.mk gamma⟩, rfl⟩
  have hprojCont : ContMDiff (𝓡 n) (𝓡 n) ∞ proj :=
    (Riemannian.Topology.UniversalCover.proj_contMDiff
      (I := 𝓡 n) (M := S.Q)).comp d.contMDiff
  have hprojLocal : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ proj :=
    isLocalDiffeomorph_comp
      (Riemannian.Topology.UniversalCover.proj_localDiffeo
        (I := 𝓡 n) (M := S.Q)) d.isLocalDiffeomorph
  have hcoverLocal : IsLocalDiffeomorph (𝓡 n) I ∞ cover :=
    isLocalDiffeomorph_comp S.equiv.symm.isLocalDiffeomorph hprojLocal
  have hcoverSurj : Function.Surjective cover :=
    S.equiv.symm.surjective.comp (hprojSurj.comp d.surjective)
  have hcovering : IsCoveringMap cover :=
    hcoverLocal.isLocalHomeomorph.covering_compact
  have hrank : 1 < Module.rank ℝ
      (EuclideanSpace ℝ (Fin (n + 1))) :=
    Module.one_lt_rank_of_one_lt_finrank (by
      rw [finrank_euclideanSpace_fin]
      omega)
  let : PreconnectedSpace
      (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    Subtype.preconnectedSpace (isPreconnected_sphere hrank 0 1)
  have htrans : ∀ {x y}, cover x = cover y →
      ∃ gamma : coveringDeckGroup cover, gamma • y = x := by
    intro x y hxy
    have hproj : proj x = proj y := by
      apply S.equiv.symm.injective
      exact hxy
    obtain ⟨a, ha⟩ :=
      (Riemannian.Topology.UniversalCover.proj_eq_iff_smul (d y) (d x)).mp
        hproj.symm
    let phi : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1
        ≃ₘ⟮𝓡 n, 𝓡 n⟯ sphere
          (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
      (d.trans (Riemannian.Topology.UniversalCover.deckDiffeo
        (I := 𝓡 n) a)).trans d.symm
    have hphiCover (z : sphere
        (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
        cover (phi z) = cover z := by
      change S.equiv.symm (Riemannian.Topology.UniversalCover.proj (d (phi z))) =
        S.equiv.symm (Riemannian.Topology.UniversalCover.proj (d z))
      simp only [phi, Diffeomorph.coe_trans, Function.comp_apply,
        Diffeomorph.apply_symm_apply]
      exact congrArg S.equiv.symm
        (Riemannian.Topology.UniversalCover.proj_deckAct a (d z))
    let gamma : coveringDeckGroup cover :=
      ⟨phi.toEquiv, phi.contMDiff.continuous,
        phi.symm.contMDiff.continuous, hphiCover⟩
    refine ⟨gamma, ?_⟩
    change phi y = x
    apply d.injective
    change d (d.symm (a • d y)) = d x
    rw [d.apply_symm_apply]
    exact ha
  refine ⟨cover, hcoverLocal,
    isQuotientCoveringMap_coveringDeckGroup_of_fiber_transitive
      hcovering hcoverSurj htrans, ?_⟩
  intro x v w
  have hprojDeriv (u : TangentSpace (𝓡 n) x) :
      mfderiv (𝓡 n) (𝓡 n) proj x u =
        mfderiv (𝓡 n) (𝓡 n) d x u := by
    rw [show proj = Riemannian.Topology.UniversalCover.proj ∘ d from rfl,
      mfderiv_comp_apply x
        ((Riemannian.Topology.UniversalCover.proj_contMDiff
          (I := 𝓡 n) (M := S.Q)).mdifferentiableAt (by simp))
        (d.contMDiff.mdifferentiableAt (by simp)),
      (Riemannian.Topology.UniversalCover.hasMFDerivAt_proj
        (I := 𝓡 n) (M := S.Q) (d x)).mfderiv]
    rfl
  have hcoverDeriv (u : TangentSpace (𝓡 n) x) :
      mfderiv (𝓡 n) I cover x u =
        mfderiv (𝓡 n) I S.equiv.symm (proj x)
          (mfderiv (𝓡 n) (𝓡 n) proj x u) := by
    rw [show cover = S.equiv.symm ∘ proj from rfl,
      mfderiv_comp_apply x
        (S.equiv.symm.contMDiff.mdifferentiableAt (by simp))
        (hprojCont.mdifferentiableAt (by simp))]
  rw [scaleMetric_inner, hcoverDeriv v, hcoverDeriv w]
  change c * g.inner (S.equiv.symm (proj x))
      (mfderiv (𝓡 n) I S.equiv.symm (proj x)
        (mfderiv (𝓡 n) (𝓡 n) proj x v))
      (mfderiv (𝓡 n) I S.equiv.symm (proj x)
        (mfderiv (𝓡 n) (𝓡 n) proj x w)) = _
  rw [← Diffeomorph.pullbackMetricCross_inner g S.equiv.symm (proj x)]
  rw [hprojDeriv v, hprojDeriv w]
  change (Riemannian.Topology.UniversalCover.liftedMetric
      (I := 𝓡 n) (scaleMetric c hc gQ)).inner (d x)
        (mfderiv (𝓡 n) (𝓡 n) d x v)
        (mfderiv (𝓡 n) (𝓡 n) d x w) = _
  exact hd x v w

theorem exists_round_sphere_cover_of_constant_positive_sectional_curvature
    {n : ℕ} (hn : 1 < n)
    (hcompact : CompactSpace M) (hconn : ConnectedSpace M)
    (hbdry : I.Boundaryless) (hdim : Module.finrank ℝ E = n)
    (g : SmoothRiemannianMetric I M) (c : ℝ) (hc : 0 < c)
    (hsec : ∀ x : M, ∀ X Y : TangentSpace I x,
      metricRm04StandardAt (I := I) (M := M) g x X Y Y X =
        c * (g.inner x X X * g.inner x Y Y -
          g.inner x X Y * g.inner x X Y)) :
    ∃ cover : sphere
        (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → M,
      IsLocalDiffeomorph (𝓡 n) I ∞ cover ∧
        Function.Surjective cover ∧
        IsCoveringMap cover ∧
        ∀ (x : sphere
            (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
          (v w : TangentSpace (𝓡 n) x),
          (scaleMetric c hc g).inner (cover x)
              (mfderiv (𝓡 n) I cover x v)
              (mfderiv (𝓡 n) I cover x w) =
            (roundMetric
              (E := EuclideanSpace ℝ (Fin (n + 1)))
              (n := n)).inner x v w := by
  obtain ⟨cover, hlocal, hquotient, hmetric⟩ :=
    exists_round_sphere_quotient_cover_of_constant_positive_sectional_curvature
      (I := I) (M := M) hn hcompact hconn hbdry hdim g c hc hsec
  exact ⟨cover, hlocal, hquotient.surjective,
    hquotient.isCoveringMap, hmetric⟩

theorem exists_round_two_sphere_quotient_cover_of_constant_positive_sectional_curvature
    (hcompact : CompactSpace M) (hconn : ConnectedSpace M)
    (hbdry : I.Boundaryless) (hdim : Module.finrank ℝ E = 2)
    (g : SmoothRiemannianMetric I M) (c : ℝ) (hc : 0 < c)
    (hsec : ∀ x : M, ∀ X Y : TangentSpace I x,
      metricRm04StandardAt (I := I) (M := M) g x X Y Y X =
        c * (g.inner x X X * g.inner x Y Y -
          g.inner x X Y * g.inner x X Y)) :
    ∃ cover : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → M,
      IsLocalDiffeomorph (𝓡 2) I ∞ cover ∧
        IsQuotientCoveringMap cover (coveringDeckGroup cover) ∧
        ∀ (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
          (v w : TangentSpace (𝓡 2) x),
          (scaleMetric c hc g).inner (cover x)
              (mfderiv (𝓡 2) I cover x v)
              (mfderiv (𝓡 2) I cover x w) =
            (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).inner x v w := by
  simpa only [Nat.reduceAdd] using
    exists_round_sphere_quotient_cover_of_constant_positive_sectional_curvature
      (I := I) (M := M) (n := 2) (by omega)
      hcompact hconn hbdry hdim g c hc hsec

theorem exists_round_two_sphere_cover_of_constant_positive_sectional_curvature
    (hcompact : CompactSpace M) (hconn : ConnectedSpace M)
    (hbdry : I.Boundaryless) (hdim : Module.finrank ℝ E = 2)
    (g : SmoothRiemannianMetric I M) (c : ℝ) (hc : 0 < c)
    (hsec : ∀ x : M, ∀ X Y : TangentSpace I x,
      metricRm04StandardAt (I := I) (M := M) g x X Y Y X =
        c * (g.inner x X X * g.inner x Y Y -
          g.inner x X Y * g.inner x X Y)) :
    ∃ cover : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → M,
      IsLocalDiffeomorph (𝓡 2) I ∞ cover ∧
        Function.Surjective cover ∧
        IsCoveringMap cover ∧
        ∀ (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
          (v w : TangentSpace (𝓡 2) x),
          (scaleMetric c hc g).inner (cover x)
              (mfderiv (𝓡 2) I cover x v)
              (mfderiv (𝓡 2) I cover x w) =
            (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).inner x v w := by
  simpa only [Nat.reduceAdd] using
    exists_round_sphere_cover_of_constant_positive_sectional_curvature
      (I := I) (M := M) (n := 2) (by omega)
      hcompact hconn hbdry hdim g c hc hsec

noncomputable def roundSphereQuotientOfConstantPositiveSectionalCurvature
    {n : ℕ} [NeZero n] (hn : 1 < n)
    (hcompact : CompactSpace M) (hconn : ConnectedSpace M)
    (hbdry : I.Boundaryless) (hdim : Module.finrank ℝ E = n)
    (g : SmoothRiemannianMetric I M) (c : ℝ) (hc : 0 < c)
    (hsec : ∀ x : M, ∀ X Y : TangentSpace I x,
      DifferentialGeometry.Geometry.Curvature.metricRm04StandardAt
          (I := I) (M := M) g x X Y Y X =
        c * (g.inner x X X * g.inner x Y Y -
          g.inner x X Y * g.inner x X Y)) :
    Σ data : RoundSphereQuotient.{0, u}
        (EuclideanSpace ℝ (Fin (n + 1))) n,
      M ≃ₘ⟮I, 𝓡 n⟯ data.Q := by
  classical
  letI : CompactSpace M := hcompact
  letI : ConnectedSpace M := hconn
  letI : I.Boundaryless := hbdry
  letI : NeZero (Module.finrank ℝ E) :=
    ⟨by rw [hdim]; omega⟩
  let e : E ≃L[ℝ] EuclideanSpace ℝ (Fin n) := by
    exact ContinuousLinearEquiv.ofFinrankEq (by
      rw [hdim, finrank_euclideanSpace_fin])
  let S := Topology.standardModelCopy (I := I) (M := M) e
  letI : CompactSpace S.Q := S.equiv.toHomeomorph.compactSpace
  letI : ConnectedSpace S.Q :=
    S.equiv.surjective.connectedSpace S.equiv.continuous
  letI : Inhabited S.Q :=
    Classical.inhabited_of_nonempty inferInstance
  letI : LocallyPathConnectedSpace S.Q :=
    ChartedSpace.locallyPathConnectedSpace
      (EuclideanSpace ℝ (Fin n)) S.Q
  letI : Riemannian.Topology.SemilocallySimplyConnectedSpace S.Q :=
    Riemannian.Topology.manifold_semilocallySimplyConnectedSpace
      (I := 𝓡 n) (M := S.Q)
  letI : NeZero
      (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) := by
    rw [finrank_euclideanSpace_fin]
    infer_instance
  let gQ : SmoothRiemannianMetric (𝓡 n) S.Q :=
    Diffeomorph.pullbackMetricCross
      (I := 𝓡 n) (J := I) g S.equiv.symm
  have hsecQ :
      ∀ x : S.Q, ∀ X Y : TangentSpace (𝓡 n) x,
        DifferentialGeometry.Geometry.Curvature.metricRm04StandardAt
            (I := 𝓡 n) (M := S.Q) gQ x X Y Y X =
          c * (gQ.inner x X X * gQ.inner x Y Y -
            gQ.inner x X Y * gQ.inner x X Y) := by
    intro x X Y
    rw [DifferentialGeometry.Geometry.Curvature.metricRm04Standard_pullbackCross
          g S.equiv.symm x X Y Y X,
      hsec,
      ← Diffeomorph.pullbackMetricCross_inner g S.equiv.symm x X X,
      ← Diffeomorph.pullbackMetricCross_inner g S.equiv.symm x Y Y,
      ← Diffeomorph.pullbackMetricCross_inner g S.equiv.symm x X Y]
  let i0 : Fin (n + 1) := ⟨0, by omega⟩
  let i1 : Fin (n + 1) := ⟨1, by omega⟩
  let p : sphere
      (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
    sphereBasisPt i0
  let q : sphere
      (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
    sphereBasisPt i1
  have hi : i0 ≠ i1 := by
    intro hi
    have := congrArg Fin.val hi
    simp [i0, i1] at this
  have hpq : p ≠ q := by
    simpa only [p, q] using sphereBasisPt_ne hi
  have hqneg : q ≠ -p := by
    simpa only [p, q] using sphereBasisPt_ne_neg hi
  have hcover := sphereCover_one
    (A := EuclideanSpace ℝ (Fin (n + 1))) (n := n) (Q := S.Q)
    hn gQ c hc hsecQ p q hpq hqneg
  let d := Classical.choose hcover
  have hd := Classical.choose_spec hcover
  let g₁ : SmoothRiemannianMetric (𝓡 n) S.Q :=
    DifferentialGeometry.scaleMetric (I := 𝓡 n) c hc gQ
  let data : RoundSphereQuotient.{0, u}
      (EuclideanSpace ℝ (Fin (n + 1))) n :=
    roundQuotientUC g₁ d (by simpa only [g₁] using hd)
  refine ⟨data, ?_⟩
  change M ≃ₘ⟮I, 𝓡 n⟯ S.Q
  exact S.equiv

noncomputable def roundThreeSphereQuotientOfConstantPositiveSectionalCurvature
    (hcompact : CompactSpace M) (hconn : ConnectedSpace M)
    (hbdry : I.Boundaryless) (hdim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) (c : ℝ) (hc : 0 < c)
    (hsec : ∀ x : M, ∀ X Y : TangentSpace I x,
      DifferentialGeometry.Geometry.Curvature.metricRm04StandardAt
          (I := I) (M := M) g x X Y Y X =
        c * (g.inner x X X * g.inner x Y Y -
          g.inner x X Y * g.inner x X Y)) :
    Σ data : RoundSphereQuotient.{0, u}
        (EuclideanSpace ℝ (Fin 4)) 3,
      M ≃ₘ⟮I, 𝓡 3⟯ data.Q := by
  simpa only [Nat.reduceAdd] using
    roundSphereQuotientOfConstantPositiveSectionalCurvature
      (I := I) (M := M) (n := 3) (by omega)
      hcompact hconn hbdry hdim g c hc hsec

end Geometry
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/Sphere/Quotient/PositiveSpaceForm.lean ======
