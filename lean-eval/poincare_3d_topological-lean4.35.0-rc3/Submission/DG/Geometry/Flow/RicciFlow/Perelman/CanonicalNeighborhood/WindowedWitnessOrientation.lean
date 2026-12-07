-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/WindowedModelRestriction.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/WindowedWitnessStrictRestriction.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/WindowedWitnessOrientation.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornGeometry
import Submission.DG.Geometry.Flow.RicciFlow.Compactness.Solutions.OpenRestriction
import Submission.DG.Geometry.Compactness.CheegerGromov.Pointed.Convergence.Restriction
import Submission.DG.Topology.Manifold.PartialDiffeomorph
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WindowedWitnessRestriction
import Submission.DG.Geometry.Metric.Completeness
import Submission.DG.Topology.Manifold.PartialDiffeomorphTrans

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/WindowedModelRestriction.lean ======
section


set_option autoImplicit false
noncomputable section

open Set Manifold
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold I3 ∞ M] [T2Space M]
  {D : RealTimeInterval} {S : SolutionOn (I := I3) (M := M) D}
  {U : TopologicalSpace.Opens M} [SigmaCompactSpace U]
  {eps kappa t : ℝ} {x : U}

def WindowedModelWitness.ofRestrictOpen
    (hU : IsClosed (U : Set M))
    (W : WindowedModelWitness eps kappa (solutionOnRestrictOpen S U) x t) :
    WindowedModelWitness eps kappa S x.val t := by
  let j := DifferentialGeometry.Topology.PartialDiffeomorph.subtypeVal
    (I := I3) U ⟨x⟩
  let F := W.embedding.trans j
  have hsc : (solutionOnRestrictOpen S U).scalar t x = S.scalar t x.val :=
    scalar_restrictOpen S U t x
  have hQ : 0 < S.scalar t x.val := hsc ▸ W.scalar_pos
  have hmetric (v : ℝ) :
      rescaledMetric (solutionOnRestrictOpen S U) t ((solutionOnRestrictOpen S U).scalar t x)
        W.scalar_pos v =
        (rescaledMetric S t (S.scalar t x.val) hQ v).restrictOpen U := by
    simp only [hsc]
    apply SmoothRiemannianMetric.ext_inner
    intro y V Z
    change (S.scalar t x.val) *
      ((S.base.metric (parabolicTime t (S.scalar t x.val) v)).restrictOpen U).inner y V Z = _
    rfl
  have hsource : F.source = W.embedding.source := by
    ext y
    change (y ∈ W.embedding.source ∧ W.embedding y ∈ (Set.univ : Set U)) ↔
      y ∈ W.embedding.source
    simp only [mem_univ, and_true]
  have hball : riemannianClosedBallOf (W.model.S.base.metric 0) W.model.basepoint
      (modelRadius eps) ⊆ W.embedding.source :=
    (riemannianClosedBallOf_mono _ _ (by linarith : modelRadius eps ≤ modelRadius eps + 1)).trans
      W.buffered_ball
  refine
    { eps_pos := W.eps_pos
      eps_lt_one := W.eps_lt_one
      time_mem := W.time_mem
      scalar_pos := hQ
      window_mem := by simpa only [hsc] using W.window_mem
      model := W.model
      model_ancient := W.model_ancient
      model_scalar_base := W.model_scalar_base
      embedding := F
      buffered_ball := hsource ▸ W.buffered_ball
      base_map := ?_
      comparison :=
        { pullback := W.comparison.pullback
          pullback_eq := ?_
          jet := W.comparison.jet
          jet_zero := W.comparison.jet_zero
          jet_succ := W.comparison.jet_succ
          equivalence := W.comparison.equivalence
          close := W.comparison.close }
      source_capture := ?_ }
  · exact congrArg Subtype.val W.base_map
  · intro v y hy V
    rw [W.comparison.pullback_eq v y hy V, hmetric]
    have hder : mfderiv I3 I3 (F : W.model.M → M) y =
        (mfderiv I3 I3 (Subtype.val : U → M) (W.embedding y)).comp
          (mfderiv I3 I3 W.embedding y) :=
      mfderiv_comp y (hasMFDerivAt_subtype_val U (W.embedding y)).mdifferentiableAt
        (W.embedding.mdifferentiableAt (by decide) (hball hy))
    rw [hder]
    simp only [DifferentialGeometry.mfderiv_subtype_val,
      SmoothRiemannianMetric.restrictOpen_inner]
    rfl
  · intro y hy
    rw [DifferentialGeometry.riemannianBallOf_eq_image_restrictOpen_of_isClosed _
      U hU x (modelRadius eps - 1)] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    have hz' : z ∈ riemannianBallOf
        (rescaledMetric (solutionOnRestrictOpen S U) t ((solutionOnRestrictOpen S U).scalar t x)
          W.scalar_pos 0) x (modelRadius eps - 1) := by
      rw [hmetric]
      exact hz
    obtain ⟨w, hw, hweq⟩ := W.source_capture hz'
    exact ⟨w, hsource.symm ▸ hw, congrArg Subtype.val hweq⟩

@[simp] theorem WindowedModelWitness.ofRestrictOpen_model
    (hU : IsClosed (U : Set M))
    (W : WindowedModelWitness eps kappa (solutionOnRestrictOpen S U) x t) :
    (W.ofRestrictOpen hU).model = W.model := rfl

@[simp] theorem WindowedModelWitness.ofRestrictOpen_embedding_apply
    (hU : IsClosed (U : Set M))
    (W : WindowedModelWitness eps kappa (solutionOnRestrictOpen S U) x t) (y : W.model.M) :
    (W.ofRestrictOpen hU).embedding y = (W.embedding y).val := rfl

theorem WindowedModelWitness.ofRestrictOpen_embedding
    (hU : IsClosed (U : Set M))
    (W : WindowedModelWitness eps kappa (solutionOnRestrictOpen S U) x t) :
    (W.ofRestrictOpen hU).embedding = W.embedding.trans
      (DifferentialGeometry.Topology.PartialDiffeomorph.subtypeVal
        (I := I3) U ⟨x⟩) := rfl

theorem WindowedModelWitness.ofRestrictOpen_source
    (hU : IsClosed (U : Set M))
    (W : WindowedModelWitness eps kappa (solutionOnRestrictOpen S U) x t) :
    (W.ofRestrictOpen hU).embedding.source = W.embedding.source := by
  ext y
  change (y ∈ W.embedding.source ∧ W.embedding y ∈ (Set.univ : Set U)) ↔
    y ∈ W.embedding.source
  simp only [mem_univ, and_true]

theorem WindowedModelWitness.ofRestrictOpen_target
    (hU : IsClosed (U : Set M))
    (W : WindowedModelWitness eps kappa (solutionOnRestrictOpen S U) x t) :
    (W.ofRestrictOpen hU).embedding.target = Subtype.val '' W.embedding.target := by
  rw [← (W.ofRestrictOpen hU).embedding.toPartialEquiv.image_source_eq_target,
    (W.ofRestrictOpen_source hU)]
  change (Subtype.val ∘ W.embedding) '' W.embedding.source = Subtype.val '' W.embedding.target
  calc
    _ = Subtype.val '' (W.embedding '' W.embedding.source) :=
      (Set.image_image Subtype.val W.embedding W.embedding.source).symm
    _ = Subtype.val '' W.embedding.target :=
      congrArg (Set.image Subtype.val) W.embedding.toPartialEquiv.image_source_eq_target



theorem OrientedWitness.ofRestrictOpen
    (hU : IsClosed (U : Set M)) (o : TangentOrientationSection M)
    (h : OrientedWitness (solutionOnRestrictOpen S U) (o.restrictOpen U) eps kappa x t) :
    OrientedWitness S o eps kappa x.val t := by
  obtain ⟨W, oN, hO⟩ := h
  refine ⟨W.ofRestrictOpen hU, oN, ?_⟩
  intro y hy
  change W.model.M at y
  have hsrc : y ∈ W.embedding.source := by
    rwa [W.ofRestrictOpen_source hU] at hy
  obtain ⟨hf, hpres⟩ := hO y hsrc
  have hder : mfderiv I3 I3 (W.ofRestrictOpen hU).embedding y =
      mfderiv I3 I3 W.embedding y := by
    have hfun : ((W.ofRestrictOpen hU).embedding : W.model.M → M) =
        fun z => (W.embedding z).val := funext (W.ofRestrictOpen_embedding_apply hU)
    rw [hfun]
    exact DifferentialGeometry.mfderiv_subtypeVal_comp (I := I3) (J := I3)
      (U := U) W.embedding y
  refine ⟨hder.symm ▸ hf, ?_⟩
  unfold PreservesTangentOrientationAt at hpres ⊢
  simp only [hder, W.ofRestrictOpen_embedding_apply hU,
    TangentOrientationSection.restrictOpen_orientation, TangentSpace] at hpres ⊢
  convert! hpres using 1

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/WindowedModelRestriction.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/WindowedWitnessStrictRestriction.lean ======
section


set_option autoImplicit false
noncomputable section

open Set Filter
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold I3 ∞ M] [T2Space M]
  {D : RealTimeInterval} {S : SolutionOn (I := I3) (M := M) D}

theorem WindowedModelWitness.mono_of_regular_strict_of_lt
    (hS : IsSolutionOn S) {delta eps kappa : ℝ} {x : M} {t : ℝ}
    (W : WindowedModelWitness delta kappa S x t) (hde : delta < eps) (he : eps < 1)
    (hreg : ∀ s ∈ Ioo (-modelDepth delta) 0, parabolicTime t (S.scalar t x) s ∈ D.regular) :
    ∀ a b, a + 2 * b ≤ modelOrder eps → ∀ s ∈ Icc (-modelDepth eps) 0,
      ∀ y ∈ riemannianClosedBallOf
          ((W.monoOfRegular hS hde.le he hreg).model.S.base.metric 0)
          (W.monoOfRegular hS hde.le he hreg).model.basepoint (modelRadius eps),
        tensor02CovDerivNormWith a ((W.monoOfRegular hS hde.le he hreg).comparison.jet b s)
          ((W.monoOfRegular hS hde.le he hreg).model.S.base.metric s)
          ((W.monoOfRegular hS hde.le he hreg).model.S.base.metric s) y < eps := by
  intro a b hab s hs y hy
  have ht : s ∈ Icc (-modelDepth delta) 0 :=
    ⟨(neg_le_neg (modelDepth_anti W.eps_pos hde.le)).trans hs.1, hs.2⟩
  have hy' := riemannianClosedBallOf_mono (W.model.S.base.metric 0) W.model.basepoint
    (modelRadius_anti W.eps_pos hde.le) hy
  exact (W.comparison.close a b (hab.trans (modelOrder_anti W.eps_pos hde.le)) s ht y
    hy').trans_lt hde

theorem WindowedModelWitness.exists_strict_of_lt
    (hS : IsSolutionOn S) {delta eps kappa : ℝ} {x : M} {t : ℝ}
    (W : WindowedModelWitness delta kappa S x t) (hde : delta < eps) (he : eps < 1)
    (hreg : ∀ s ∈ Ioo (-modelDepth delta) 0, parabolicTime t (S.scalar t x) s ∈ D.regular) :
    ∃ W' : WindowedModelWitness eps kappa S x t,
      ∀ a b, a + 2 * b ≤ modelOrder eps → ∀ s ∈ Icc (-modelDepth eps) 0,
        ∀ y ∈ riemannianClosedBallOf (W'.model.S.base.metric 0) W'.model.basepoint
            (modelRadius eps),
          tensor02CovDerivNormWith a (W'.comparison.jet b s)
            (W'.model.S.base.metric s) (W'.model.S.base.metric s) y < eps :=
  ⟨W.monoOfRegular hS hde.le he hreg, W.mono_of_regular_strict_of_lt hS hde he hreg⟩

omit [T2Space M] in
theorem WindowedModelWitness.window_subset_regular_of_lt
    {delta eps kappa : ℝ} {x : M} {t : ℝ}
    (W : WindowedModelWitness delta kappa S x t) (hde : delta < eps)
    (hreg : ∀ s ∈ Ioo (-modelDepth delta) 0, parabolicTime t (S.scalar t x) s ∈ D.regular)
    (ht : t ∈ D.regular) :
    Icc (t - (eps * S.scalar t x)⁻¹) t ⊆ D.regular := by
  intro s hs
  rcases hs.2.eq_or_lt with heq | hlt
  · exact heq ▸ ht
  have hR := W.scalar_pos
  have heps : 0 < eps := W.eps_pos.trans hde
  set R := S.scalar t x
  have hinv : eps⁻¹ < delta⁻¹ := (inv_lt_inv₀ heps W.eps_pos).mpr hde
  have h1 : -(eps * R)⁻¹ ≤ s - t := by linarith [hs.1]
  have h2 : (eps * R)⁻¹ * R = eps⁻¹ := by field_simp
  have h3 : -eps⁻¹ ≤ (s - t) * R := by
    have := mul_le_mul_of_nonneg_right h1 hR.le
    linarith
  have h4 : (s - t) * R < 0 := mul_neg_of_neg_of_pos (by linarith) hR
  have hmem := hreg ((s - t) * R) ⟨by simp only [modelDepth]; linarith, h4⟩
  have hpt : parabolicTime t R ((s - t) * R) = s := by
    simp only [parabolicTime]
    field_simp
    ring
  rwa [hpt] at hmem

theorem orientedWitness_mono_of_regular
    (hS : IsSolutionOn S) (o : TangentOrientationSection M)
    {delta eps kappa : ℝ} (hde : delta ≤ eps) (he : eps < 1) {x : M} {t : ℝ}
    (hreg : ∀ s ∈ Ioo (-modelDepth delta) 0, parabolicTime t (S.scalar t x) s ∈ D.regular)
    (hw : OrientedWitness S o delta kappa x t) :
    OrientedWitness S o eps kappa x t := by
  obtain ⟨W, oN, hO⟩ := hw
  exact ⟨W.monoOfRegular hS hde he hreg, oN, hO⟩

theorem orientedWitness_exists_strict_of_lt
    (hS : IsSolutionOn S) (o : TangentOrientationSection M)
    {delta eps kappa : ℝ} (hde : delta < eps) (he : eps < 1) {x : M} {t : ℝ}
    (hreg : ∀ s ∈ Ioo (-modelDepth delta) 0, parabolicTime t (S.scalar t x) s ∈ D.regular)
    (hw : OrientedWitness S o delta kappa x t) :
    ∃ W' : WindowedModelWitness eps kappa S x t,
      (∃ oN : TangentOrientationSection W'.model.M,
        ∀ y ∈ W'.embedding.source,
          ∃ hf : Function.Bijective (mfderiv I3 I3 W'.embedding y),
            PreservesTangentOrientationAt oN o W'.embedding y hf) ∧
      ∀ a b, a + 2 * b ≤ modelOrder eps → ∀ s ∈ Icc (-modelDepth eps) 0,
        ∀ y ∈ riemannianClosedBallOf (W'.model.S.base.metric 0) W'.model.basepoint
            (modelRadius eps),
          tensor02CovDerivNormWith a (W'.comparison.jet b s)
            (W'.model.S.base.metric s) (W'.model.S.base.metric s) y < eps := by
  obtain ⟨W, oN, hO⟩ := hw
  exact ⟨W.monoOfRegular hS hde.le he hreg, ⟨oN, hO⟩,
    W.mono_of_regular_strict_of_lt hS hde he hreg⟩

section RestrictOpen

omit [IsManifold I3 ∞ M] [T2Space M] in
private theorem trans_subtypeVal_symm_source {N : Type*} [TopologicalSpace N]
    [ChartedSpace ThreeSpace N] (U : TopologicalSpace.Opens M) (x : U)
    (Φ : PartialDiffeomorph I3 I3 N M ∞) :
    (Φ.trans (DifferentialGeometry.Topology.PartialDiffeomorph.subtypeVal
      (I := I3) U ⟨x⟩).symm).source = Φ.source ∩ Φ ⁻¹' (U : Set M) := by
  rw [PartialDiffeomorph.trans_source]
  change Φ.source ∩ Φ ⁻¹' (U.openPartialHomeomorphSubtypeCoe ⟨x⟩).target = _
  rw [U.openPartialHomeomorphSubtypeCoe_target]

omit [IsManifold I3 ∞ M] [T2Space M] in
private theorem trans_subtypeVal_symm_coe {N : Type*} [TopologicalSpace N]
    [ChartedSpace ThreeSpace N] (U : TopologicalSpace.Opens M) (x : U)
    (Φ : PartialDiffeomorph I3 I3 N M ∞) {y : N} (hy : Φ y ∈ (U : Set M)) :
    ((Φ.trans (DifferentialGeometry.Topology.PartialDiffeomorph.subtypeVal
      (I := I3) U ⟨x⟩).symm) y : M) = Φ y := by
  rw [PartialDiffeomorph.trans_apply]
  apply (DifferentialGeometry.Topology.PartialDiffeomorph.subtypeVal (I := I3) U ⟨x⟩).right_inv'
  change Φ y ∈ (U.openPartialHomeomorphSubtypeCoe ⟨x⟩).target
  rwa [U.openPartialHomeomorphSubtypeCoe_target]

omit [IsManifold I3 ∞ M] [T2Space M] in
private theorem mfderiv_eq_of_coe_eqOn {N : Type*} [TopologicalSpace N]
    [ChartedSpace ThreeSpace N] {U : TopologicalSpace.Opens M}
    (F : PartialDiffeomorph I3 I3 N U ∞) (Φ : N → M)
    (hF : ∀ z ∈ F.source, (F z : M) = Φ z) {y : N} (hy : y ∈ F.source) :
    mfderiv I3 I3 F y = mfderiv I3 I3 Φ y := by
  have hlocal : (fun z => (F z : M)) =ᶠ[𝓝 y] Φ :=
    Filter.eventuallyEq_of_mem (F.open_source.mem_nhds hy) hF
  exact (DifferentialGeometry.mfderiv_subtypeVal_comp (I := I3) (J := I3) F y).symm.trans
    hlocal.mfderiv_eq

omit [IsManifold I3 ∞ M] [T2Space M] in
private theorem trans_subtypeVal_symm_mfderiv {N : Type*} [TopologicalSpace N]
    [ChartedSpace ThreeSpace N] (U : TopologicalSpace.Opens M) (x : U)
    (Φ : PartialDiffeomorph I3 I3 N M ∞) {y : N}
    (hy : y ∈ (Φ.trans (DifferentialGeometry.Topology.PartialDiffeomorph.subtypeVal
      (I := I3) U ⟨x⟩).symm).source) :
    mfderiv I3 I3 (Φ.trans (DifferentialGeometry.Topology.PartialDiffeomorph.subtypeVal
      (I := I3) U ⟨x⟩).symm) y = mfderiv I3 I3 Φ y := by
  refine mfderiv_eq_of_coe_eqOn _ Φ (fun z hz => ?_) hy
  have hz' : z ∈ Φ.source ∩ Φ ⁻¹' (U : Set M) := trans_subtypeVal_symm_source U x Φ ▸ hz
  exact trans_subtypeVal_symm_coe U x Φ hz'.2

variable {U : TopologicalSpace.Opens M} {x : U}

variable [SigmaCompactSpace U] {eps kappa t : ℝ}

def WindowedModelWitness.toRestrictOpen
    (W : WindowedModelWitness eps kappa S x.val t)
    (hU : W.embedding '' riemannianClosedBallOf (W.model.S.base.metric 0) W.model.basepoint
      (modelRadius eps + 1) ⊆ (U : Set M)) :
    WindowedModelWitness eps kappa (solutionOnRestrictOpen S U) x t := by
  let F := W.embedding.trans
    (DifferentialGeometry.Topology.PartialDiffeomorph.subtypeVal (I := I3) U ⟨x⟩).symm
  have hsc : (solutionOnRestrictOpen S U).scalar t x = S.scalar t x.val :=
    scalar_restrictOpen S U t x
  have hQ : 0 < (solutionOnRestrictOpen S U).scalar t x := by rw [hsc]; exact W.scalar_pos
  have hmetric (v : ℝ) :
      rescaledMetric (solutionOnRestrictOpen S U) t ((solutionOnRestrictOpen S U).scalar t x)
        hQ v = (rescaledMetric S t (S.scalar t x.val) W.scalar_pos v).restrictOpen U := by
    simp only [hsc]
    apply SmoothRiemannianMetric.ext_inner
    intro y V Z
    change (S.scalar t x.val) *
      ((S.base.metric (parabolicTime t (S.scalar t x.val) v)).restrictOpen U).inner y V Z = _
    rfl
  have hbuf : riemannianClosedBallOf (W.model.S.base.metric 0) W.model.basepoint
      (modelRadius eps + 1) ⊆ F.source := by
    intro y hy
    rw [trans_subtypeVal_symm_source U x]
    exact ⟨W.buffered_ball hy, hU ⟨y, hy, rfl⟩⟩
  have hball : riemannianClosedBallOf (W.model.S.base.metric 0) W.model.basepoint
      (modelRadius eps) ⊆ riemannianClosedBallOf (W.model.S.base.metric 0) W.model.basepoint
      (modelRadius eps + 1) :=
    riemannianClosedBallOf_mono _ _ (by linarith)
  have hbase : W.embedding W.model.basepoint ∈ (U : Set M) := by rw [W.base_map]; exact x.2
  refine
    { eps_pos := W.eps_pos
      eps_lt_one := W.eps_lt_one
      time_mem := W.time_mem
      scalar_pos := hQ
      window_mem := by simpa only [hsc] using W.window_mem
      model := W.model
      model_ancient := W.model_ancient
      model_scalar_base := W.model_scalar_base
      embedding := F
      buffered_ball := hbuf
      base_map := Subtype.ext ((trans_subtypeVal_symm_coe U x W.embedding hbase).trans W.base_map)
      comparison :=
        { pullback := W.comparison.pullback
          pullback_eq := ?_
          jet := W.comparison.jet
          jet_zero := W.comparison.jet_zero
          jet_succ := W.comparison.jet_succ
          equivalence := W.comparison.equivalence
          close := W.comparison.close }
      source_capture := ?_ }
  · intro v y hy V
    rw [W.comparison.pullback_eq v y hy V, hmetric, SmoothRiemannianMetric.restrictOpen_inner,
      trans_subtypeVal_symm_mfderiv U x W.embedding (hbuf (hball hy)),
      trans_subtypeVal_symm_coe U x W.embedding (hU ⟨y, hball hy, rfl⟩)]
    rfl
  · intro z hz
    rw [hmetric] at hz
    have hz' : z.val ∈ riemannianBallOf (rescaledMetric S t (S.scalar t x.val) W.scalar_pos 0)
        x.val (modelRadius eps - 1) :=
      (DifferentialGeometry.riemannianEDistOf_le_restrictOpen _ U x z).trans_lt hz
    obtain ⟨w, hw, hweq⟩ := W.source_capture hz'
    have hwU : W.embedding w ∈ (U : Set M) := hweq ▸ z.2
    refine ⟨w, ?_, Subtype.ext ((trans_subtypeVal_symm_coe U x W.embedding hwU).trans hweq)⟩
    rw [trans_subtypeVal_symm_source U x]
    exact ⟨hw, hwU⟩

@[simp] theorem WindowedModelWitness.toRestrictOpen_model
    (W : WindowedModelWitness eps kappa S x.val t)
    (hU : W.embedding '' riemannianClosedBallOf (W.model.S.base.metric 0) W.model.basepoint
      (modelRadius eps + 1) ⊆ (U : Set M)) :
    (W.toRestrictOpen hU).model = W.model := rfl

theorem WindowedModelWitness.toRestrictOpen_embedding
    (W : WindowedModelWitness eps kappa S x.val t)
    (hU : W.embedding '' riemannianClosedBallOf (W.model.S.base.metric 0) W.model.basepoint
      (modelRadius eps + 1) ⊆ (U : Set M)) :
    (W.toRestrictOpen hU).embedding = W.embedding.trans
      (DifferentialGeometry.Topology.PartialDiffeomorph.subtypeVal (I := I3) U ⟨x⟩).symm := rfl

theorem WindowedModelWitness.toRestrictOpen_source
    (W : WindowedModelWitness eps kappa S x.val t)
    (hU : W.embedding '' riemannianClosedBallOf (W.model.S.base.metric 0) W.model.basepoint
      (modelRadius eps + 1) ⊆ (U : Set M)) :
    (W.toRestrictOpen hU).embedding.source = W.embedding.source ∩ W.embedding ⁻¹' (U : Set M) :=
  trans_subtypeVal_symm_source U x W.embedding

theorem WindowedModelWitness.toRestrictOpen_embedding_coe
    (W : WindowedModelWitness eps kappa S x.val t)
    (hU : W.embedding '' riemannianClosedBallOf (W.model.S.base.metric 0) W.model.basepoint
      (modelRadius eps + 1) ⊆ (U : Set M)) {y : W.model.M} (hy : W.embedding y ∈ (U : Set M)) :
    ((W.toRestrictOpen hU).embedding y : M) = W.embedding y :=
  trans_subtypeVal_symm_coe U x W.embedding hy

theorem WindowedModelWitness.toRestrictOpen_strict
    (W : WindowedModelWitness eps kappa S x.val t)
    (hU : W.embedding '' riemannianClosedBallOf (W.model.S.base.metric 0) W.model.basepoint
      (modelRadius eps + 1) ⊆ (U : Set M))
    (hstrict : ∀ a b, a + 2 * b ≤ modelOrder eps → ∀ s ∈ Icc (-modelDepth eps) 0,
      ∀ y ∈ riemannianClosedBallOf (W.model.S.base.metric 0) W.model.basepoint (modelRadius eps),
        tensor02CovDerivNormWith a (W.comparison.jet b s)
          (W.model.S.base.metric s) (W.model.S.base.metric s) y < eps) :
    ∀ a b, a + 2 * b ≤ modelOrder eps → ∀ s ∈ Icc (-modelDepth eps) 0,
      ∀ y ∈ riemannianClosedBallOf ((W.toRestrictOpen hU).model.S.base.metric 0)
          (W.toRestrictOpen hU).model.basepoint (modelRadius eps),
        tensor02CovDerivNormWith a ((W.toRestrictOpen hU).comparison.jet b s)
          ((W.toRestrictOpen hU).model.S.base.metric s)
          ((W.toRestrictOpen hU).model.S.base.metric s) y < eps :=
  hstrict

theorem WindowedModelWitness.toRestrictOpen_preservesTangentOrientationAt
    (W : WindowedModelWitness eps kappa S x.val t)
    (hU : W.embedding '' riemannianClosedBallOf (W.model.S.base.metric 0) W.model.basepoint
      (modelRadius eps + 1) ⊆ (U : Set M))
    (o : TangentOrientationSection M) (oN : TangentOrientationSection W.model.M)
    (hO : ∀ y ∈ W.embedding.source,
      ∃ hf : Function.Bijective (mfderiv I3 I3 W.embedding y),
        PreservesTangentOrientationAt oN o W.embedding y hf) :
    ∀ y ∈ (W.toRestrictOpen hU).embedding.source,
      ∃ hf : Function.Bijective (mfderiv I3 I3 (W.toRestrictOpen hU).embedding y),
        PreservesTangentOrientationAt oN (o.restrictOpen U) (W.toRestrictOpen hU).embedding y
          hf := by
  intro y hy
  change W.model.M at y
  have hy' : y ∈ W.embedding.source ∩ W.embedding ⁻¹' (U : Set M) := by
    rwa [W.toRestrictOpen_source hU] at hy
  obtain ⟨hf, hpres⟩ := hO y hy'.1
  have hder : mfderiv I3 I3 (W.toRestrictOpen hU).embedding y =
      mfderiv I3 I3 W.embedding y :=
    trans_subtypeVal_symm_mfderiv U x W.embedding hy
  refine ⟨hder.symm ▸ hf, ?_⟩
  have hc := W.toRestrictOpen_embedding_coe hU hy'.2
  unfold PreservesTangentOrientationAt at hpres ⊢
  rw [TangentOrientationSection.restrictOpen_orientation]
  convert hpres using 2
  rw [hc]
  apply Iff.of_eq
  congr 3
  ext v
  exact DFunLike.congr_fun hder v

theorem WindowedModelWitness.orientedWitness_toRestrictOpen
    (W : WindowedModelWitness eps kappa S x.val t)
    (hU : W.embedding '' riemannianClosedBallOf (W.model.S.base.metric 0) W.model.basepoint
      (modelRadius eps + 1) ⊆ (U : Set M))
    (o : TangentOrientationSection M) (oN : TangentOrientationSection W.model.M)
    (hO : ∀ y ∈ W.embedding.source,
      ∃ hf : Function.Bijective (mfderiv I3 I3 W.embedding y),
        PreservesTangentOrientationAt oN o W.embedding y hf) :
    OrientedWitness (solutionOnRestrictOpen S U) (o.restrictOpen U) eps kappa x t :=
  ⟨W.toRestrictOpen hU, oN, W.toRestrictOpen_preservesTangentOrientationAt hU o oN hO⟩

end RestrictOpen

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/WindowedWitnessStrictRestriction.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/WindowedWitnessOrientation.lean ======
section


set_option autoImplicit false
noncomputable section

open Set
open DifferentialGeometry.CheegerGromovCompactness (PointedFlowData)
open DifferentialGeometry.Geometry.Curvature (RealTimeInterval)
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

section Orientation

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold ThreeModel ∞ M]

private def negOrientation (o : TangentOrientationSection M) : TangentOrientationSection M where
  orientation x := -o.orientation x
  locally_constant p x hx := by
    obtain ⟨U, hU, hxU, hsub, h⟩ := o.locally_constant p x hx
    exact ⟨U, hU, hxU, hsub, fun y hy => by simp only [Orientation.map_neg, h y hy]⟩

private theorem isOpen_setOf_orientation_eq (o₁ o₂ : TangentOrientationSection M) :
    IsOpen {x | o₁.orientation x = o₂.orientation x} := by
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  have hb : x ∈ (trivializationAt ThreeSpace (TangentSpace ThreeModel) x).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt ThreeSpace (TangentSpace ThreeModel) x
  obtain ⟨U₁, hU₁, hx₁, hs₁, h₁⟩ := o₁.locally_constant x x hb
  obtain ⟨U₂, hU₂, hx₂, hs₂, h₂⟩ := o₂.locally_constant x x hb
  refine ⟨U₁ ∩ U₂, fun y hy => ?_, hU₁.inter hU₂, hx₁, hx₂⟩
  apply (Orientation.map (Fin 3) (Surgery.Topology.tangentChartEquiv M x y (hs₁ hy.1))).injective
  have hx' : o₁.orientation x = o₂.orientation x := hx
  rw [h₁ y hy.1, hx']
  exact (h₂ y hy.2).symm

private theorem orientation_eq_or_eq_neg [PreconnectedSpace M]
    (o₁ o₂ : TangentOrientationSection M) :
    (∀ x, o₁.orientation x = o₂.orientation x) ∨
      ∀ x, o₁.orientation x = -o₂.orientation x := by
  have hA := isOpen_setOf_orientation_eq o₁ o₂
  have hB := isOpen_setOf_orientation_eq o₁ (negOrientation o₂)
  have hcompl : {x | o₁.orientation x = o₂.orientation x}ᶜ =
      {x | o₁.orientation x = (negOrientation o₂).orientation x} := by
    ext x
    rw [mem_compl_iff]
    change ¬ o₁.orientation x = o₂.orientation x ↔ o₁.orientation x = -o₂.orientation x
    constructor
    · intro hne
      exact (Orientation.eq_or_eq_neg (o₁.orientation x) (o₂.orientation x)
        (by rw [Fintype.card_fin]; exact finrank_euclideanSpace_fin.symm)).resolve_left hne
    · intro hneg heq
      exact Module.Ray.ne_neg_self (o₂.orientation x) (heq.symm.trans hneg)
  have hclopen : IsClopen {x | o₁.orientation x = o₂.orientation x} :=
    ⟨by rw [← isOpen_compl_iff, hcompl]; exact hB, hA⟩
  rcases isClopen_iff.mp hclopen with h | h
  · right
    intro x
    have hx : x ∈ {x | o₁.orientation x = o₂.orientation x}ᶜ := by rw [h]; exact notMem_empty x
    rw [hcompl] at hx
    exact hx
  · left
    intro x
    have hx : x ∈ {x | o₁.orientation x = o₂.orientation x} := by rw [h]; exact mem_univ x
    exact hx

variable {N : Type*} [TopologicalSpace N] [ChartedSpace ThreeSpace N] [IsManifold ThreeModel ∞ N]

private theorem exists_preserves_of_preconnected [PreconnectedSpace M]
    (o₀ o : TangentOrientationSection M) (oN : TangentOrientationSection N) (f : N → M)
    (s : Set N) (h : ∀ y ∈ s, ∃ hf : Function.Bijective (mfderiv ThreeModel ThreeModel f y),
      PreservesTangentOrientationAt oN o₀ f y hf) :
    ∃ oN' : TangentOrientationSection N, ∀ y ∈ s,
      ∃ hf : Function.Bijective (mfderiv ThreeModel ThreeModel f y),
        PreservesTangentOrientationAt oN' o f y hf := by
  rcases orientation_eq_or_eq_neg o o₀ with ho | ho
  · refine ⟨oN, fun y hy => ?_⟩
    obtain ⟨hf, hp⟩ := h y hy
    refine ⟨hf, ?_⟩
    unfold PreservesTangentOrientationAt at hp ⊢
    rw [ho]
    exact hp
  · refine ⟨negOrientation oN, fun y hy => ?_⟩
    obtain ⟨hf, hp⟩ := h y hy
    refine ⟨hf, ?_⟩
    unfold PreservesTangentOrientationAt at hp ⊢
    change Orientation.map (Fin 3) _ (-oN.orientation y) = o.orientation (f y)
    rw [ho, Orientation.map_neg, hp]

end Orientation

section WitnessGeometry

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold I3 ∞ M] [T2Space M] {D : RealTimeInterval} {S : SolutionOn (I := I3) (M := M) D}

theorem WindowedModelWitness.exists_toRestrictOpen_orientation
    {U : TopologicalSpace.Opens M} [SigmaCompactSpace U] [PreconnectedSpace U]
    {x : U} {eps kappa t : ℝ} (W : WindowedModelWitness eps kappa S x.val t)
    (hU : W.embedding '' riemannianClosedBallOf (W.model.S.base.metric 0) W.model.basepoint
      (modelRadius eps + 1) ⊆ (U : Set M))
    (o : TangentOrientationSection M) (oN : TangentOrientationSection W.model.M)
    (hO : ∀ y ∈ W.embedding.source, ∃ hf : Function.Bijective (mfderiv I3 I3 W.embedding y),
      PreservesTangentOrientationAt oN o W.embedding y hf)
    (oU : TangentOrientationSection U) :
    ∃ oN' : TangentOrientationSection W.model.M,
      ∀ y ∈ (W.toRestrictOpen hU).embedding.source,
        ∃ hf : Function.Bijective (mfderiv I3 I3 (W.toRestrictOpen hU).embedding y),
          PreservesTangentOrientationAt oN' oU (W.toRestrictOpen hU).embedding y hf :=
  exists_preserves_of_preconnected (o.restrictOpen U) oU oN _ _
    (W.toRestrictOpen_preservesTangentOrientationAt hU o oN hO)

end WitnessGeometry

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/WindowedWitnessOrientation.lean ======
