-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Comparison/Toponogov/RemoteTriangleDistortion.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/NormalizedSourceRegularity.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/BackwardSpatialNeck.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/FarSpatialNeck.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Comparison.Toponogov.RemoteTriangle
import Submission.DG.Geometry.Comparison.Toponogov.ComparisonAngle
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.BlowupConvergence
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.GoodPointArmBounds
import Submission.DG.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MinimizingArms
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SlabRicciCoefficientLimit
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.RecenteredScalarBoundReduction
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.InverseSpatialNeckTransfer
import Submission.DG.Geometry.Compactness.CheegerGromov.Pointed.Convergence.BallImage

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Comparison/Toponogov/RemoteTriangleDistortion.lean ======
section


set_option autoImplicit false
noncomputable section

open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Comparison.Toponogov

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood

private theorem comparisonAngle_lower_of_perturbed_equal_arms
    {R D a b c : ℝ} (hR : 0 < R) (hRD : 10 * D < R)
    (ha : |a - R| ≤ D) (hb : |b - R| ≤ D) (hc : 3 / 2 * R - D ≤ c) :
    R / 2 < a ∧ R / 2 < b ∧ Real.pi / 3 ≤ comparisonAngle a b c := by
  obtain ⟨hal, hau⟩ := abs_le.mp ha
  obtain ⟨hbl, hbu⟩ := abs_le.mp hb
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have halow : 9 * R / 10 ≤ a := by linarith
  have hblow : 9 * R / 10 ≤ b := by linarith
  have haup : a ≤ 11 * R / 10 := by linarith
  have hbup : b ≤ 11 * R / 10 := by linarith
  have hclow : 14 * R / 10 ≤ c := by linarith
  have hca : a ^ 2 ≤ (11 * R / 10) ^ 2 :=
    (sq_le_sq₀ ha0.le (by positivity)).mpr haup
  have hcb : b ^ 2 ≤ (11 * R / 10) ^ 2 :=
    (sq_le_sq₀ hb0.le (by positivity)).mpr hbup
  have hcc : (14 * R / 10) ^ 2 ≤ c ^ 2 :=
    (sq_le_sq₀ (by positivity) (by linarith)).mpr hclow
  have hab : (9 * R / 10) * (9 * R / 10) ≤ a * b :=
    mul_le_mul halow hblow (by positivity) ha0.le
  have hcos : (a ^ 2 + b ^ 2 - c ^ 2) / (2 * a * b) ≤ 1 / 2 := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * a * b)).mpr
    nlinarith [sq_nonneg R]
  refine ⟨by linarith, by linarith, ?_⟩
  have hang := Real.arccos_le_arccos hcos
  rw [← Real.cos_pi_div_three, Real.arccos_cos (by positivity)
    (by nlinarith [Real.pi_pos])] at hang
  exact hang

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]

theorem exists_remote_triangle_of_additive_distortion
    (g0 : SmoothRiemannianMetric I M) (hnoncompact : ¬ CompactSpace M)
    (hcomplete : RiemannianMetricComplete g0) (hsec : SectionalBoundedBelow g0 0)
    (p : M) {D : ℝ} (hD : 0 ≤ D) :
    ∃ R0 : ℝ, 0 < R0 ∧ ∀ g : SmoothRiemannianMetric I M,
      (∀ x z : M, |(riemannianEDistOf g x z).toReal -
        (riemannianEDistOf g0 x z).toReal| ≤ D) →
      ∀ y : M, R0 < (riemannianEDistOf g0 p y).toReal →
      ∃ z : M,
        (riemannianEDistOf g0 p y).toReal < (riemannianEDistOf g0 p z).toReal ∧
        (riemannianEDistOf g0 p y).toReal / 2 < (riemannianEDistOf g y p).toReal ∧
        (riemannianEDistOf g0 p y).toReal / 2 < (riemannianEDistOf g y z).toReal ∧
        Real.pi / 3 ≤ comparisonAngle (riemannianEDistOf g y p).toReal
          (riemannianEDistOf g y z).toReal (riemannianEDistOf g p z).toReal := by
  obtain ⟨R, hR⟩ := remotePointTriangle (I := I) M g0 hnoncompact hcomplete hsec p
  refine ⟨max R (10 * D) + 1, by positivity, ?_⟩
  intro g hdist y hy
  have hyR : R < (riemannianEDistOf g0 p y).toReal := by
    have hh := le_max_left R (10 * D)
    linarith
  have hyD : 10 * D < (riemannianEDistOf g0 p y).toReal := by
    have hh := le_max_right R (10 * D)
    linarith
  obtain ⟨z, hz, hfar⟩ := hR y hyR
  have hypos : 0 < (riemannianEDistOf g0 p y).toReal := by linarith
  have ha := hdist y p
  rw [riemannianEDistOf_comm g0 y p] at ha
  have hb := hdist y z
  rw [hz] at hb
  have hc : 3 / 2 * (riemannianEDistOf g0 p y).toReal - D ≤
      (riemannianEDistOf g p z).toReal := by
    have hh := (abs_le.mp (hdist p z)).1
    linarith
  obtain ⟨hap, hbp, hang⟩ :=
    comparisonAngle_lower_of_perturbed_equal_arms hypos hyD ha hb hc
  exact ⟨z, by linarith, hap, hbp, hang⟩

end DifferentialGeometry.Geometry.Comparison.Toponogov
end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/Toponogov/RemoteTriangleDistortion.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/NormalizedSourceRegularity.lean ======
section


set_option autoImplicit false
noncomputable section
open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact

theorem NormalizedSequence.regular_window_of_higher_good
    {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (X : NormalizedSequence.{u} eps kappa sigma Phi) (i : ℕ)
    {s : ℝ} (hs : s ∈ Icc (-X.depth i) 0) {y : (X.term i).M}
    (hq : 2 ≤ (X.term i).S.scalar s y)
    (W : WindowedModelWitness eps kappa (X.term i).S y s) :
    Ioo (s - (eps * (X.term i).S.scalar s y)⁻¹) s ⊆ (X.interval i).regular := by
  rw [X.regular_eq i]
  intro t ht
  have hinv : ((X.term i).S.scalar s y)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hdepth : (eps * (X.term i).S.scalar s y)⁻¹ ≤ X.depth i := by
    rw [mul_inv]
    calc
      eps⁻¹ * ((X.term i).S.scalar s y)⁻¹ ≤ eps⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left hinv (inv_nonneg.mpr W.eps_pos.le)
      _ = modelDepth eps := by rw [mul_one]; rfl
      _ ≤ X.depth i := X.depth_buffer i
  exact ⟨by linarith [hs.1, ht.1], ht.2.trans_le hs.2⟩

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/NormalizedSourceRegularity.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/BackwardSpatialNeck.lean ======
section


set_option autoImplicit false
noncomputable section
open Filter Set
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Comparison.Toponogov
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open KappaSolutions

universe u
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

private theorem sectional_nonnegative_of_secLower_zero
    {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [IsManifold I3 ∞ M] (g : SmoothRiemannianMetric I3 M)
    (h : SecLower g 0 univ) : HasNonnegativeSectionalCurvature g := by
  apply (hasNonnegativeSectionalCurvature_iff g).mpr
  intro x v w
  have hvec : (fun i => ![v, w, w, v] i) = vec4 (I := I3) v w w v := by
    funext i
    fin_cases i <;> simp [vec4]
  simpa only [zero_mul, metricRm04StandardAt_apply, hvec] using h x (mem_univ x) v w

theorem exists_spatialNeck_of_backwardExtension_comparisonAngle
    (kappa : ℝ) {alpha : ℝ} (ha : 0 < alpha) (hsmall : alpha < 1 / 32) :
    ∃ epsStar R : ℝ, 0 < epsStar ∧ 0 < R ∧
      ∀ {eps sigma : ℝ} {Phi : ℝ → ℝ}, eps ≤ epsStar →
        ∀ (X : NormalizedSequence.{u} eps kappa sigma Phi) (L : TerminalLimit X)
          (J : RealTimeInterval) (B : BackwardExtension L J),
          ∀ s ∈ J.carrier, ∀ y p z : L.space.M,
            4 < B.solution.scalar s y →
            R < Real.sqrt (B.solution.scalar s y) * metricDistance (B.solution.base.metric s) y p →
            R < Real.sqrt (B.solution.scalar s y) * metricDistance (B.solution.base.metric s) y z →
            Real.pi / 3 ≤ comparisonAngle (metricDistance (B.solution.base.metric s) y p)
              (metricDistance (B.solution.base.metric s) y z)
              (metricDistance (B.solution.base.metric s) p z) →
            Nonempty (SpatialNeck (B.solution.base.metric s) (2 * alpha) y) := by
  let beta := neckModelTolerance alpha / 2
  have hb : 0 < beta := half_pos (neckModelTolerance_pos ha)
  have hbsmall : beta < 1 / 44 := by
    have htol := neckModelTolerance_le alpha
    dsimp only [beta]
    linarith
  obtain ⟨Lmin, Lmax, epsStar, C, hLmin, hLmax, hepsStar, _hepsSmall, _hC, hneck⟩ :=
    exists_good_point_neck_arm_bounds.{u} kappa hb hbsmall
      (by positivity : 0 < Real.pi / 6)
  refine ⟨epsStar, Lmax, hepsStar, hLmin.trans hLmax, ?_⟩
  intro eps sigma pinching heps X L J B s hs y p z hq hlongp hlongz hang
  let _ : ConnectedSpace L.space.M := L.connected
  let _ : NeZero (Module.finrank ℝ ThreeSpace) := ⟨by simp [ThreeSpace]⟩
  let P : PointedRiemannianManifold.{u, 0, 0} I3 :=
    { L.space with metric := B.solution.base.metric s }
  let f := L.subseq ∘ B.subseq
  let F := X.toFlowSequence.sliceMaps (subsequenceMaps L.maps B.subseq B.strictMono)
    B.solution.base.metric s
  obtain ⟨Ct, hcanonical⟩ := B.convergence.exists_canonical_metric_convergence hs
  have hcomplete : MetricComplete P := B.complete s hs
  have href : ∀ i, (Ct.domain i).referenceMetric = (Ct.domain i).limitMetric := by
    intro i
    rw [hcanonical i]
    exact canonicalSourceData_referenceMetric_eq_limitMetric F i
  have hsec : HasNonnegativeSectionalCurvature P.metric :=
    sectional_nonnegative_of_secLower_zero P.metric (B.nonnegative s hs)
  let q := B.solution.scalar s y
  have hqpos : 0 < q := by dsimp [q]; linarith
  let m := (Lmin + Lmax) / 2
  have hmlo : Lmin < m := by dsimp [m]; linarith
  have hmhi : m < Lmax := by dsimp [m]; linarith
  have hmpos : 0 < m := hLmin.trans hmlo
  let r := m / Real.sqrt q
  have hr : 0 < r := div_pos hmpos (Real.sqrt_pos.mpr hqpos)
  have hrp : r < metricDistance P.metric y p := by
    apply (div_lt_iff₀ (Real.sqrt_pos.mpr hqpos)).mpr
    rw [mul_comm]
    exact hmhi.trans hlongp
  have hrz : r < metricDistance P.metric y z := by
    apply (div_lt_iff₀ (Real.sqrt_pos.mpr hqpos)).mpr
    rw [mul_comm]
    exact hmhi.trans hlongz
  have hangle : Real.pi / 6 < comparisonAngle (metricDistance P.metric y p)
      (metricDistance P.metric y z) (metricDistance P.metric p z) :=
    (by nlinarith [Real.pi_pos] : Real.pi / 6 < Real.pi / 3).trans_le hang
  have htime := eventually_mem_backwardWindow B hs
  have hsource : ∀ᶠ i in atTop,
      MetricComplete ((X.toFlowSequence.atTime s).obj (f i)) := by
    filter_upwards [htime] with i hi
    apply X.complete (f i) s
    rw [X.carrier_eq]
    exact ⟨by have hleft : -(X.depth (f i) / 2) ≤ s := hi.1
              linarith [hleft, X.depth_pos (f i)], hi.2⟩
  have harms := eventually_exists_minimizingArms_comparisonAngle_lt Ct href hcomplete
    hsec hsource (fun i => X.connected (f i)) y p z hr hrp hrz hangle
  have hscalar : Tendsto (fun i => (X.term (f i)).S.scalar s (F.map i y)) atTop (𝓝 q) :=
    pointedScalar_tendsto_of_metricCG_canonical_domains Ct hcanonical y
  have hhigh : ∀ᶠ i in atTop, 2 < (X.term (f i)).S.scalar s (F.map i y) :=
    hscalar.eventually (Ioi_mem_nhds (by dsimp [q]; linarith))
  have hnormalize : Real.sqrt q * r = m := by
    dsimp only [r]
    rw [mul_div_cancel₀ _ (Real.sqrt_pos.mpr hqpos).ne']
  have hnormalized : Tendsto (fun i => Real.sqrt ((X.term (f i)).S.scalar s (F.map i y)) * r)
      atTop (𝓝 m) := by
    rw [← hnormalize]
    exact hscalar.sqrt.mul_const r
  have hsamples : ∀ᶠ i in atTop,
      Real.sqrt ((X.term (f i)).S.scalar s (F.map i y)) * r ∈ Icc Lmin Lmax :=
    (hnormalized.eventually (Ioo_mem_nhds hmlo hmhi)).mono fun _ hi => ⟨hi.1.le, hi.2.le⟩
  obtain ⟨rho, hrho, hcapture⟩ := F.exists_eventually_image_compact_subset_ball Ct href
    hcomplete (K := {y}) isCompact_singleton
  have hinverse := eventually_spatialNeck_inverse_transport_of_mem_closedBall Ct hcanonical
    hcomplete ha hsmall rho hrho.le
  obtain ⟨i, htimei, hhighi, hsamplei, harmi, hcapturei, hinversei⟩ :=
    (htime.and (hhigh.and (hsamples.and (harms.and (hcapture.and hinverse))))).exists
  have htimegood : s ∈ Icc (-X.depth (f i)) 0 :=
    ⟨by have hleft : -(X.depth (f i) / 2) ≤ s := htimei.1
        linarith [hleft, X.depth_pos (f i)], htimei.2⟩
  obtain ⟨W, _orient, _horient⟩ := X.higher_good (f i) s htimegood (F.map i y) hhighi.le
  have hregular := X.regular_window_of_higher_good (f i) htimegood hhighi.le W
  obtain ⟨a, b, _ha, _hb, _hap, _hbz, hra, hrb, hab⟩ := harmi
  obtain ⟨neck, _path, _intersection, _tailA, _tailB, _diam⟩ :=
    hneck (X.interval (f i)) (X.term (f i)) (X.orientation (f i)) eps (F.map i y) s W
      heps hregular a b r r ⟨hr, hra.le⟩ ⟨hr, hrb.le⟩ hsamplei hsamplei hab.le
  have htol : 2 * beta = neckModelTolerance alpha := by dsimp only [beta]; ring
  have nk : SpatialNeck ((X.term (f i)).S.base.metric s) (neckModelTolerance alpha)
      (F.map i y) := htol ▸ neck.toSpatialNeck
  obtain ⟨result, _hmap⟩ := hinversei y (hcapturei.1 (mem_singleton y))
    (hcapturei.2 ⟨y, mem_singleton y, rfl⟩) (by change 2 ≤ B.solution.scalar s y; linarith) nk
  exact ⟨result⟩

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/BackwardSpatialNeck.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/FarSpatialNeck.lean ======
section


set_option autoImplicit false
noncomputable section
open Filter Set
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Comparison.Toponogov
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u
attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

theorem exists_far_spatialNeck_of_backwardExtension
    (kappa : ℝ) {alpha : ℝ} (ha : 0 < alpha) (hsmall : alpha < 1 / 32) :
    ∃ epsStar : ℝ, 0 < epsStar ∧
      ∀ {eps sigma : ℝ} {Phi : ℝ → ℝ}, eps ≤ epsStar →
        ∀ (X : NormalizedSequence.{u} eps kappa sigma Phi) (L : TerminalLimit X),
          ¬ CompactSpace L.space.M → ∀ (D : ℝ), 0 ≤ D → ∀ p : L.space.M,
          ∃ D0 : ℝ, 0 < D0 ∧ ∀ (J : RealTimeInterval) (B : BackwardExtension L J),
            ∀ s ∈ J.carrier,
              (∀ x z : L.space.M, |metricDistance (B.solution.base.metric s) x z -
                metricDistance L.space.metric x z| ≤ D) →
              ∀ y : L.space.M, D0 < metricDistance L.space.metric p y →
                4 < B.solution.scalar s y →
                Nonempty (SpatialNeck (B.solution.base.metric s) (2 * alpha) y) := by
  obtain ⟨epsStar, R, hepsStar, hR, hneck⟩ :=
    exists_spatialNeck_of_backwardExtension_comparisonAngle.{u} kappa ha hsmall
  refine ⟨epsStar, hepsStar, ?_⟩
  intro eps sigma pinching heps X L hnoncompact D hD p
  let _ : ConnectedSpace L.space.M := L.connected
  have hcomplete0 : RiemannianMetricComplete L.space.metric := ⟨L.complete.complete⟩
  have hsec0 : SectionalBoundedBelow L.space.metric 0 := by
    intro x v w
    have hvec : (fun i => ![v, w, w, v] i) = vec4 (I := I3) v w w v := by
      funext i
      fin_cases i <;> simp [vec4]
    simpa only [metricRm04StandardAt_apply, hvec] using L.nonnegative x (mem_univ x) v w
  obtain ⟨R0, hR0, htri⟩ := exists_remote_triangle_of_additive_distortion
    L.space.metric hnoncompact hcomplete0 hsec0 p hD
  refine ⟨max R0 (2 * R) + 1, by positivity, ?_⟩
  intro J B s hs hdist y hy hq
  have hyR0 : R0 < metricDistance L.space.metric p y := by
    have hh := le_max_left R0 (2 * R)
    linarith
  have hyR : 2 * R < metricDistance L.space.metric p y := by
    have hh := le_max_right R0 (2 * R)
    linarith
  obtain ⟨z, _hfar, hpy, hyz, hangle⟩ := htri (B.solution.base.metric s) hdist y hyR0
  have hroot : 1 ≤ Real.sqrt (B.solution.scalar s y) :=
    Real.le_sqrt_of_sq_le (by linarith)
  have hpnonneg : 0 ≤ metricDistance (B.solution.base.metric s) y p := ENNReal.toReal_nonneg
  have hznonneg : 0 ≤ metricDistance (B.solution.base.metric s) y z := ENNReal.toReal_nonneg
  have hlongp : R < Real.sqrt (B.solution.scalar s y) *
      metricDistance (B.solution.base.metric s) y p := by
    have hmul := mul_le_mul_of_nonneg_right hroot hpnonneg
    change metricDistance L.space.metric p y / 2 < metricDistance (B.solution.base.metric s) y p at hpy
    nlinarith
  have hlongz : R < Real.sqrt (B.solution.scalar s y) *
      metricDistance (B.solution.base.metric s) y z := by
    have hmul := mul_le_mul_of_nonneg_right hroot hznonneg
    change metricDistance L.space.metric p y / 2 < metricDistance (B.solution.base.metric s) y z at hyz
    nlinarith
  exact hneck heps X L J B s hs y p z hq hlongp hlongz hangle

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/FarSpatialNeck.lean ======
