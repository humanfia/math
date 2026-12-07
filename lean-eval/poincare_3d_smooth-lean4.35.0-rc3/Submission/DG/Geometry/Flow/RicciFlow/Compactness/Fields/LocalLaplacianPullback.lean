-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Operator/Laplacian/LocalRestriction.lean, DifferentialGeometry/Geometry/Operator/Laplacian/LocalPullback.lean, DifferentialGeometry/Geometry/Operator/Laplacian/LocalIsometry.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Fields/LocalLaplacianPullback.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Operator.Restriction
import Submission.DG.Geometry.Operator.Hessian.Trace.Realization
import Submission.DG.Bundle.SmoothScalarGerm
import Submission.DG.Geometry.Operator.Pullback
import Submission.DG.Geometry.Operator.OrthonormalTrace
import Submission.DG.Topology.Manifold.LocalDiffeomorph.Open
import Submission.DG.Geometry.Flow.RicciFlow.Compactness.Fields.PointedPullbackExtensions

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Operator/Laplacian/LocalRestriction.lean ======
section



noncomputable section

open Filter Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem laplacian_restrictOpen_of_contMDiffOn
    (g : SmoothRiemannianMetric I M) (U : TopologicalSpace.Opens M)
    {f : M → ℝ} {V : Set M} (hV : IsOpen V)
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f V) (x : U) (hxV : (x : M) ∈ V) :
    laplacian (Connection.LeviCivita (g.restrictOpen U)) (g.restrictOpen U)
      (fun y : U => f (y : M)) x =
        laplacian (Connection.LeviCivita g) g f (x : M) := by
  obtain ⟨F, hF, heq⟩ := exists_smooth_germ hV hxV hf
  have hinc : ContMDiffAt I I ∞ (Subtype.val : U → M) x :=
    (contMDiff_subtype_val (I := I) (U := U)).contMDiffAt
  have hfU : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y : U => f (y : M)) x :=
    (hf.contMDiffAt (hV.mem_nhds hxV)).comp x hinc
  have hFU : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y : U => F (y : M)) :=
    hF.comp (contMDiff_subtype_val (I := I) (U := U))
  calc
    laplacian (Connection.LeviCivita (g.restrictOpen U)) (g.restrictOpen U)
        (fun y : U => f (y : M)) x =
      laplacian (Connection.LeviCivita (g.restrictOpen U)) (g.restrictOpen U)
        (fun y : U => F (y : M)) x :=
      laplacian_congr_of_eventuallyEq _ _ hfU hFU.contMDiffAt
        (heq.symm.comp_tendsto hinc.continuousAt.tendsto)
    _ = laplacian (Connection.LeviCivita g) g F (x : M) :=
      laplacian_restrictOpen g U F hF x
    _ = laplacian (Connection.LeviCivita g) g f (x : M) :=
      laplacian_congr_of_eventuallyEq _ _ hF.contMDiffAt
        (hf.contMDiffAt (hV.mem_nhds hxV)) heq

end DifferentialGeometry.Geometry.Operator
end
end
-- ====== end DifferentialGeometry/Geometry/Operator/Laplacian/LocalRestriction.lean ======

-- ====== begin DifferentialGeometry/Geometry/Operator/Laplacian/LocalPullback.lean ======
section



noncomputable section

open Bundle
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [SigmaCompactSpace M] [T2Space M] [SigmaCompactSpace N] [T2Space N]
  [I.Boundaryless]

private theorem laplacian_localPull_smooth
    (g : SmoothRiemannianMetric I N) (Phi : M → N)
    (hPhi : IsLocalDiffeomorph I I ∞ Phi)
    (f : C^∞⟮I, N; ℝ⟯) (x : M) :
    laplacian (Connection.LeviCivita (localPullMetric g Phi hPhi))
        (localPullMetric g Phi hPhi) (f ∘ Phi) x =
      laplacian (Connection.LeviCivita g) g f (Phi x) := by
  classical
  obtain ⟨B, hB⟩ :=
    DifferentialGeometry.Tensor0SBundle.exists_orthonormal_basis (I := I) g (Phi x)
  let A : TangentSpace I x ≃L[ℝ] TangentSpace I (Phi x) :=
    hPhi.mfderivToContinuousLinearEquiv (by simp) x
  let b := B.map A.symm.toLinearEquiv
  have hA (v : TangentSpace I x) : A v = mfderiv I I Phi x v := by
    exact congrArg
      (fun L : TangentSpace I x →L[ℝ] TangentSpace I (Phi x) => L v)
      (hPhi.mfderivToContinuousLinearEquiv_coe (x := x) (by simp))
  have hb_push (j) : mfderiv I I Phi x (b j) = B j := by
    rw [← hA]
    change A (A.symm (B j)) = B j
    exact A.apply_symm_apply _
  have hb : ∀ j k, (localPullMetric g Phi hPhi).inner x (b j) (b k) =
      if j = k then (1 : ℝ) else 0 := by
    intro j k
    rw [localPullMetric_inner, hb_push, hb_push]
    exact hB j k
  rw [laplacian_eq_sum_hessFun (localPullMetric g Phi hPhi) (f ∘ Phi)
    (f.contMDiff.comp hPhi.contMDiff) x b hb,
    laplacian_eq_sum_hessFun g f f.contMDiff (Phi x) B hB]
  apply Finset.sum_congr rfl
  intro j hj
  rw [hessFun_localPull (I := I) (J := I) g Phi hPhi f x (b j) (b j)]
  simp only [hb_push]

theorem laplacian_localPull_of_contMDiffOn
    (g : SmoothRiemannianMetric I N) (Phi : M → N)
    (hPhi : IsLocalDiffeomorph I I ∞ Phi)
    {f : N → ℝ} {U : Set N} (hU : IsOpen U)
    (hf : ContMDiffOn I 𝓘(ℝ) ∞ f U) (x : M) (hx : Phi x ∈ U) :
    laplacian (Connection.LeviCivita (localPullMetric g Phi hPhi))
        (localPullMetric g Phi hPhi) (f ∘ Phi) x =
      laplacian (Connection.LeviCivita g) g f (Phi x) := by
  obtain ⟨F, hF, hFf⟩ := exists_smooth_germ hU hx hf
  have hfx : ContMDiffAt I 𝓘(ℝ) ∞ f (Phi x) :=
    hf.contMDiffAt (hU.mem_nhds hx)
  have hcomp : (F ∘ Phi) =ᶠ[𝓝 x] (f ∘ Phi) :=
    hFf.comp_tendsto hPhi.contMDiff.continuous.continuousAt
  calc
    laplacian (Connection.LeviCivita (localPullMetric g Phi hPhi))
        (localPullMetric g Phi hPhi) (f ∘ Phi) x =
        laplacian (Connection.LeviCivita (localPullMetric g Phi hPhi))
          (localPullMetric g Phi hPhi) (F ∘ Phi) x :=
      (laplacian_congr_of_eventuallyEq
        (Connection.LeviCivita (localPullMetric g Phi hPhi))
        (localPullMetric g Phi hPhi)
        (hF.contMDiffAt.comp x hPhi.contMDiff.contMDiffAt)
        (hfx.comp x hPhi.contMDiff.contMDiffAt) hcomp).symm
    _ = laplacian (Connection.LeviCivita g) g F (Phi x) :=
      laplacian_localPull_smooth g Phi hPhi ⟨F, hF⟩ x
    _ = laplacian (Connection.LeviCivita g) g f (Phi x) :=
      laplacian_congr_of_eventuallyEq (Connection.LeviCivita g) g
        hF.contMDiffAt hfx hFf

theorem laplacian_localPull
    (g : SmoothRiemannianMetric I N) (Phi : M → N)
    (hPhi : IsLocalDiffeomorph I I ∞ Phi)
    (f : C^∞⟮I, N; ℝ⟯) (x : M) :
    laplacian (Connection.LeviCivita (localPullMetric g Phi hPhi))
        (localPullMetric g Phi hPhi) (f ∘ Phi) x =
      laplacian (Connection.LeviCivita g) g f (Phi x) :=
  laplacian_localPull_of_contMDiffOn g Phi hPhi isOpen_univ
    f.contMDiff.contMDiffOn x (Set.mem_univ _)

end DifferentialGeometry.Geometry.Operator
end
end
-- ====== end DifferentialGeometry/Geometry/Operator/Laplacian/LocalPullback.lean ======

-- ====== begin DifferentialGeometry/Geometry/Operator/Laplacian/LocalIsometry.lean ======
section



noncomputable section

open Set TopologicalSpace
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [SigmaCompactSpace N]

theorem laplacian_comp_of_local_isometry_on
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric I N)
    {Phi : M → N} {U : Set M} (hU : IsOpen U)
    (hPhi : IsLocalDiffeomorphOn I I ∞ Phi U)
    (hmetric : ∀ x ∈ U, ∀ v w : TangentSpace I x,
      g.inner x v w = h.inner (Phi x) (mfderiv I I Phi x v) (mfderiv I I Phi x w))
    {f : N → ℝ} {V : Set N} (hV : IsOpen V)
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f V) {x : M} (hx : x ∈ U) (hfx : Phi x ∈ V) :
    laplacian (Connection.LeviCivita g) g (f ∘ Phi) x =
      laplacian (Connection.LeviCivita h) h f (Phi x) := by
  let O : Opens M := ⟨U, hU⟩
  let _ : SigmaCompactSpace O :=
    isSigmaCompact_iff_sigmaCompactSpace.mp
      (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen I hU)
  let PhiO : O → N := fun z => Phi (z : M)
  have hPhiO : IsLocalDiffeomorph I I ∞ PhiO :=
    DifferentialGeometry.isLocalDiffeomorph_restrict_open O hPhi
  have hD (z : O) (v : TangentSpace I z) :
      mfderiv I I PhiO z v = mfderiv I I Phi (z : M) v := by
    have hc := mfderiv_comp_apply z ((hPhi z).mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (I := I) (U := O) (n := ∞)).mdifferentiable (by simp) z) v
    have hi : mfderiv I I (fun w : O => (w : M)) z v = v :=
      mfderiv_subtype_val_apply (I := I) O z v
    exact hc.trans (congrArg (mfderiv I I Phi (z : M)) hi)
  have hmetricO : g.restrictOpen O = localPullMetric h PhiO hPhiO := by
    apply SmoothRiemannianMetric.ext_inner
    intro z v w
    rw [SmoothRiemannianMetric.restrictOpen_inner, localPullMetric_inner, hD, hD]
    exact hmetric z z.2 v w
  have hPhiSm : ContMDiffOn I I ∞ Phi U := by
    intro z hz
    exact (hPhi ⟨z, hz⟩).contMDiffAt.contMDiffWithinAt
  have hUV : IsOpen (U ∩ Phi ⁻¹' V) :=
    hPhiSm.continuousOn.isOpen_inter_preimage hU hV
  have hfComp : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (f ∘ Phi) (U ∩ Phi ⁻¹' V) :=
    hf.comp (hPhiSm.mono inter_subset_left) (fun _ hz => hz.2)
  let xO : O := ⟨x, hx⟩
  calc
    laplacian (Connection.LeviCivita g) g (f ∘ Phi) x =
        laplacian (Connection.LeviCivita (g.restrictOpen O)) (g.restrictOpen O)
          (fun z : O => (f ∘ Phi) (z : M)) xO :=
      (laplacian_restrictOpen_of_contMDiffOn g O hUV hfComp xO ⟨hx, hfx⟩).symm
    _ = laplacian (Connection.LeviCivita (localPullMetric h PhiO hPhiO))
        (localPullMetric h PhiO hPhiO) (f ∘ PhiO) xO := by
      rw [hmetricO]
      rfl
    _ = laplacian (Connection.LeviCivita h) h f (Phi x) :=
      laplacian_localPull_of_contMDiffOn h PhiO hPhiO hV hf xO hfx

end DifferentialGeometry.Geometry.Operator
end
end
-- ====== end DifferentialGeometry/Geometry/Operator/Laplacian/LocalIsometry.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Fields/LocalLaplacianPullback.lean ======
section



noncomputable section

namespace DifferentialGeometry.CheegerGromovCompactness

open Filter Set
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open scoped ContDiff _root_.Manifold _root_.Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type uH} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : PointedFlowSeq.{u, uE, uH} (I := I)}
  {P : PointedRiemannianManifold.{u, uE, uH} (I := I)} {phi : ℕ → ℕ}

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact

theorem eventually_laplacian_gSeqExt_comp_map
    (Phi : PointedCGHMaps X P phi) (R : SmoothRiemannianMetric I P.M)
    (bf : BumpFamily Phi) (hsrc : SourceIsSigmaCompact Phi) (htgt : TargetIsSigmaCompact Phi)
    {K : Set P.M} (hK : IsCompact K) :
    ∀ᶠ k in atTop,
      letI : TopologicalSpace (X.term (phi k)).M := (X.term (phi k)).topology
      letI : ChartedSpace H (X.term (phi k)).M := (X.term (phi k)).charted
      letI : IsManifold I ∞ (X.term (phi k)).M := (X.term (phi k)).smooth
      ∀ (t : ℝ) (f : (X.term (phi k)).M → ℝ) (V : Set (X.term (phi k)).M),
        IsOpen V → ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f V → ∀ y ∈ K, Phi.map k y ∈ V →
          laplacian (Geometry.Connection.LeviCivita (gSeqExt Phi R bf hsrc htgt k t))
            (gSeqExt Phi R bf hsrc htgt k t) (f ∘ Phi.map k) y =
          laplacian (Geometry.Connection.LeviCivita ((X.term (phi k)).S.base.metric t))
            ((X.term (phi k)).S.base.metric t) f (Phi.map k y) := by
  filter_upwards [eventually_gSeqExt_eq_pullback Phi R bf hsrc htgt K hK] with k hk
  let : TopologicalSpace (X.term (phi k)).M := (X.term (phi k)).topology
  let : ChartedSpace H (X.term (phi k)).M := (X.term (phi k)).charted
  let : IsManifold I ∞ (X.term (phi k)).M := (X.term (phi k)).smooth
  let : T2Space (X.term (phi k)).M := (X.term (phi k)).t2
  let : SigmaCompactSpace (X.term (phi k)).M := (X.term (phi k)).sigmaCompact
  intro t f V hV hf y hy hyV
  obtain ⟨U, hU, hKU, hUs, hm⟩ := hk
  have hPhi : IsLocalDiffeomorphOn I I ∞ (Phi.map k) U := by
    intro z
    exact (Phi.partialDiffeomorph k).isLocalDiffeomorphAt I I ∞ (hUs z.2)
  exact laplacian_comp_of_local_isometry_on
    (gSeqExt Phi R bf hsrc htgt k t) ((X.term (phi k)).S.base.metric t)
    hU hPhi (hm t) hV hf (hKU hy) hyV

end DifferentialGeometry.CheegerGromovCompactness
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Fields/LocalLaplacianPullback.lean ======
