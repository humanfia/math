-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/ThreeManifold/Surgery/FiniteCap/Reindex.lean, DifferentialGeometry/Geometry/Neck/ScalarCutReindex.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/NormalizedNeckDatumOrder.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/InwardDatumChart.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Contract/HornScalarLevel.lean, DifferentialGeometry/Topology/Manifold/CylinderCollar/SphereMatching.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Contract/HornNeckSupported.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Contract/HornNeckCollarMatching.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Contract/CommonScaleHornCollarMatching.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Contract/CommonScaleHornReparametrization.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Contract/CommonScaleOrientedHornNecks.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Contract/HornMetricEvent.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.ThreeManifold.Surgery.FiniteCap.CutCoreSelection
import Submission.DG.Geometry.Neck.ScalarRetainedCore
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.StandardCap.PreparedCollarCorrespondence
import Submission.DG.Topology.ThreeManifold.Surgery.FiniteCap.SphericalCutCore
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.NormalizedNeckDatum
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.GeometricCutoffRemainingFields
import Submission.DG.Geometry.Neck.Orientation
import Mathlib.Topology.Order.IntermediateValue
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Contract.HornNeckEssentiality
import Submission.DG.Geometry.Curvature.Metric.Defs
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.RecenterAux
import Submission.DG.Topology.Manifold.CylinderCollar.CoorientedExtension
import Submission.DG.Topology.Manifold.SphereDegreeReflection
import Submission.DG.Topology.Manifold.ImmersionDifferential
import Submission.DG.Topology.Manifold.OpenEmbedding
import Submission.DG.Topology.Manifold.OpenSubtypeDiffeomorph
import Submission.DG.Topology.Manifold.SmoothEmbeddingFromOpen
import Submission.DG.Topology.Manifold.PositiveCylinderSupported
import Submission.DG.Topology.SphereSeparation.PositiveProductBand
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Contract.HornReparametrization
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Contract.HornNeckRetention
import Mathlib.Data.Fintype.EquivFin
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Floor.Semiring
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.FiniteMetricEventDebit
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.MetricCutCapScalarLower

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/ThreeManifold/Surgery/FiniteCap/Reindex.lean ======
section


noncomputable section
open Set Function TopologicalSpace Manifold
open DifferentialGeometry.Geometry.Neck
open scoped Manifold ContDiff
namespace DifferentialGeometry.Topology.ThreeManifold.Surgery
variable {M : Type*} [TopologicalSpace M] {ι κ : Type*} {δ : ι → ℝ}
  (f : ∀ i, bufferedCylinder (δ i) → M) (e : κ ≃ ι)

omit [TopologicalSpace M] in
theorem cutCore_reindex : cutCore (fun j => f (e j)) = cutCore f := by
  unfold cutCore
  congr 1
  exact iUnion_congr_of_surjective e e.surjective (fun _ => rfl)

omit [TopologicalSpace M] in
theorem pairwise_disjoint_reindex
    (hdisj : Pairwise fun i j => Disjoint (range (f i)) (range (f j))) :
    Pairwise fun i j => Disjoint (range (f (e i))) (range (f (e j))) :=
  fun _ _ hij => hdisj (fun h => hij (e.injective h))

variable (hδ : ∀ i, 0 < δ i) (hf : ∀ i, _root_.Topology.IsOpenEmbedding (f i))
  (hdisj : Pairwise fun i j => Disjoint (range (f i)) (range (f j)))

theorem cuttingSphereComponent_map_reindex (b : κ × Bool) :
    (Homeomorph.setCongr (cutCore_reindex f e)).continuous.connectedComponentsMap
      (cuttingSphereComponent (fun j => hδ (e j)) (fun j => f (e j)) (fun j => hf (e j))
        (pairwise_disjoint_reindex f e hdisj) b) =
      cuttingSphereComponent hδ f hf hdisj (e b.1, b.2) := rfl

end DifferentialGeometry.Topology.ThreeManifold.Surgery
end
end
-- ====== end DifferentialGeometry/Topology/ThreeManifold/Surgery/FiniteCap/Reindex.lean ======

-- ====== begin DifferentialGeometry/Geometry/Neck/ScalarCutReindex.lean ======
section


noncomputable section
open Set Function TopologicalSpace Manifold
open DifferentialGeometry.Geometry.Neck
open scoped Manifold ContDiff
namespace DifferentialGeometry.Topology.ThreeManifold.Surgery
variable {M : Type*} [TopologicalSpace M] {ι κ : Type*} {δ : ι → ℝ}
  (f : ∀ i, bufferedCylinder (δ i) → M) (e : κ ≃ ι)
  (hδ : ∀ i, 0 < δ i) (hf : ∀ i, _root_.Topology.IsOpenEmbedding (f i))
  (hdisj : Pairwise fun i j => Disjoint (range (f i)) (range (f j)))
section Scalar
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I ∞ M]

theorem scalarSublevelComponents_preimage_reindex
    (U : Opens M) (g : DifferentialGeometry.SmoothRiemannianMetric I U) (K : ℝ) :
    scalarSublevelComponents U g (fun j => f (e j)) K =
      (Homeomorph.setCongr (cutCore_reindex f e)).continuous.connectedComponentsMap ⁻¹'
        scalarSublevelComponents U g f K :=
by
  let hcore := cutCore_reindex f e
  let ec := Homeomorph.setCongr hcore
  have hinj : Injective ec.continuous.connectedComponentsMap := by
    intro a b hab
    have he (a : ConnectedComponents (cutCore (fun j => f (e j)))) :
        ec.symm.continuous.connectedComponentsMap (ec.continuous.connectedComponentsMap a) = a := by
      obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe a
      change ConnectedComponents.mk (ec.symm (ec x)) = ConnectedComponents.mk x
      rw [ec.symm_apply_apply]
    have hh := congrArg ec.symm.continuous.connectedComponentsMap hab
    rw [he, he] at hh
    exact hh
  ext a
  constructor
  · rintro ⟨x, hx, hm, he⟩
    refine ⟨x, hx, hcore ▸ hm, ?_⟩
    rw [← he]
    rfl
  · rintro ⟨x, hx, hm, he⟩
    refine ⟨x, hx, hcore.symm ▸ hm, ?_⟩
    apply hinj
    exact he

theorem retainedCore_image_reindex
    (U : Opens M) (g : DifferentialGeometry.SmoothRiemannianMetric I U) (K : ℝ) :
    (Subtype.val : cutCore (fun j => f (e j)) → M) ''
      retainedCore (fun j => f (e j)) (scalarSublevelComponents U g (fun j => f (e j)) K) =
      (Subtype.val : cutCore f → M) '' retainedCore f (scalarSublevelComponents U g f K) :=
by
  rw [scalarSublevelComponents_preimage_reindex f e U g K]
  let ec := Homeomorph.setCongr (cutCore_reindex f e)
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨ec p, hp, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    refine ⟨ec.symm p, ?_, rfl⟩
    change ConnectedComponents.mk (ec (ec.symm p)) ∈ scalarSublevelComponents U g f K
    rw [ec.apply_symm_apply]
    exact hp

theorem cuttingSphereComponent_mem_reindex
    (U : Opens M) (g : DifferentialGeometry.SmoothRiemannianMetric I U) (K : ℝ) (b : κ × Bool) :
    cuttingSphereComponent (fun j => hδ (e j)) (fun j => f (e j)) (fun j => hf (e j))
      (pairwise_disjoint_reindex f e hdisj) b ∈ scalarSublevelComponents U g (fun j => f (e j)) K ↔
      cuttingSphereComponent hδ f hf hdisj (e b.1, b.2) ∈ scalarSublevelComponents U g f K := by
  rw [scalarSublevelComponents_preimage_reindex f e U g K]
  rfl

end Scalar
end DifferentialGeometry.Topology.ThreeManifold.Surgery
end
end
-- ====== end DifferentialGeometry/Geometry/Neck/ScalarCutReindex.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/NormalizedNeckDatumOrder.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Function Manifold TopologicalSpace
open DifferentialGeometry.Geometry.Neck DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.ThreeManifold.Surgery
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.NormalizedNeck

universe u v

private local instance : Fact (Module.finrank ℝ ThreeSpace = 3) := ⟨by simp⟩
private local instance : Fact (Module.finrank ℝ ThreeSpace = 2 + 1) := ⟨by simp⟩

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeModel ∞ M] [T2Space M]
  (U : Opens M) [SigmaCompactSpace U] {g : SmoothRiemannianMetric ThreeModel U}
  {ι : Type v} {δ₀ : ι → ℝ} {k : ι → ℕ}

omit [SigmaCompactSpace U] in
theorem lowerOrder_oriented_rotatedDatum_family
    (N : ∀ i, NormalizedNeck g (δ₀ i) (k i))
    {δ : ℝ} (hδ : ∀ i, δ₀ i ≤ δ) (hδ1 : δ < 1)
    (e : ι → ThreeSpace ≃ₗᵢ[ℝ] ThreeSpace)
    (he : ∀ i, sphereDiffeo (n := 2) (e i) spherePoint = (N i).sphereMark)
    (side : ι → Bool) {m : ℕ} (hm : ∀ i, m ≤ k i)
    {Q : ℝ} (hQ : ∀ i, (N i).scale = Q) :
    let d := fun i => (((N i).monoDelta (hδ i) hδ1).rotatedDatum (e i) (he i) (side i)).oriented
    let d₀ : ∀ i, normalizedDatum g (N i).center δ m := fun i => (d i).lowerOrder (hm i)
    (∀ i, (d₀ i).map = (d i).map) ∧
    (∀ i, (d₀ i).retainedSide = true) ∧
    (∀ i, metricScalarAt g (N i).center = Q) ∧
    (∀ i (σ : ℝ) (hσ : σ ^ 2 = 1), (d₀ i).offsetPoint hσ = (d i).offsetPoint hσ) ∧
    (∀ i, neckAmbientMap U (d₀ i) = neckAmbientMap U (d i)) ∧
    ∀ i, IsLocalDiffeomorph NeckCylinderModel ThreeModel ∞ (neckAmbientMap U (d₀ i)) := by
  dsimp only
  refine ⟨fun _ => rfl,fun _ => rfl,?_,fun _ _ _ => rfl,fun _ => rfl,?_⟩
  · intro i
    exact (N i).scale_scalar.symm.trans (hQ i)
  · intro i
    exact isLocalDiffeomorph_neckAmbientMap U _

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.NormalizedNeck
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/NormalizedNeckDatumOrder.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/InwardDatumChart.lean ======
section


noncomputable section
open Set Function Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Neck DifferentialGeometry.Geometry.Metric
open scoped Manifold ContDiff
namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.NormalizedNeck
universe u
private instance : Fact (Module.finrank ℝ ThreeSpace = 3) := ⟨by simp [ThreeSpace]⟩
private instance : Fact (Module.finrank ℝ ThreeSpace = 2 + 1) := ⟨by simp [ThreeSpace]⟩
variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeModel ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric ThreeModel M} {δ : ℝ} {k : ℕ}

theorem oriented_rotatedDatum_chart_eq_of_inward_matching
    (N : NormalizedNeck g δ k) (e : ThreeSpace ≃ₗᵢ[ℝ] ThreeSpace)
    (he : sphereDiffeo (n := 2) e spherePoint = N.sphereMark)
    (side : Bool) (horn : NeckCylinder → M)
    (β : Sphere 2 ≃ Sphere 2) (a γ : ℝ) (hγ : γ ^ 2 = 1)
    (hsign : (N.rotatedDatum e he side).retainedSign = γ)
    (hmatch : ∀ (y : Sphere 2) (s : ℝ), |s| ≤ δ⁻¹ →
      ∀ hs : (β y, γ * s) ∈ neckBuffer δ,
        horn (y, a - s) = N.chart ⟨(β y, γ * s), hs⟩)
    (q : bufferedCylinder δ) (hq : q ∈ controlledCylinder δ) :
    (N.rotatedDatum e he side).oriented.map q =
      horn (β.symm (sphereDiffeo (n := 2) e q.val.1), a - q.val.2) := by
  have hqs : |q.val.2| ≤ δ⁻¹ := abs_le.mpr hq
  have hmem : (β (β.symm (sphereDiffeo (n := 2) e q.val.1)), γ * q.val.2) ∈ neckBuffer δ := by
    have hi := N.delta_pos
    change -δ⁻¹ - 1 < γ * q.val.2 ∧ γ * q.val.2 < δ⁻¹ + 1
    rcases sq_eq_one_iff.mp hγ with rfl | rfl <;> constructor <;> linarith [hq.1, hq.2]
  rw [hmatch _ _ hqs hmem]
  rw [normalizedDatum.oriented_map, rotatedDatum_map]
  apply congrArg N.chart
  apply Subtype.ext
  rw [bufferedCylinderRotation_apply, bufferedCylinderOrientation_apply, hsign, β.apply_symm_apply]

theorem exists_side_of_axial_sign (γ : ℝ) (hγ : γ ^ 2 = 1) :
    ∃ side : Bool, (if side then (1 : ℝ) else -1) = γ := by
  rcases sq_eq_one_iff.mp hγ with h | h
  · exact ⟨true, h.symm⟩
  · exact ⟨false, h.symm⟩

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.NormalizedNeck
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/InwardDatumChart.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Contract/HornScalarLevel.lean ======
section


noncomputable section
open Set Function Manifold
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.TerminalCorePresentation
universe u
variable {D : OneStepIncoming.{u}} {ε Λ : ℝ} (P : TerminalCorePresentation D ε Λ)

theorem exists_horn_scalar_eq
    (c : ConnectedComponents D.slab.terminalRegularOpen) (e : P.hornIndex c)
    (y : Sphere 2) {Q : ℝ} (hQ : Λ * (P.coreRadius ^ 2)⁻¹ < Q) :
    ∃ t : ℝ, 0 < t ∧ metricScalarAt D.terminal.metric (P.horn c e (y, t)) = Q := by
  obtain ⟨r, hr⟩ := P.horn_scalar_diverges c e Q
  let T := max r 1
  have hT : 0 ≤ T := le_trans zero_le_one (le_max_right r 1)
  have hhi : Q ≤ metricScalarAt D.terminal.metric (P.horn c e (y, T)) :=
    (hr y T (le_max_left r 1)).le
  have hlo : metricScalarAt D.terminal.metric (P.horn c e (y, 0)) < Q :=
    (P.horn_base_scalar c e y).trans_lt hQ
  have hcont : ContinuousOn (fun t : ℝ => metricScalarAt D.terminal.metric (P.horn c e (y, t))) (Icc 0 T) := by
    apply (metricScalar_smooth D.terminal.metric).continuous.comp_continuousOn
    exact (P.horn_smooth c e).continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn (fun t ht => ⟨mem_univ _, ht.1⟩)
  obtain ⟨t, ht, heq⟩ := intermediate_value_Icc hT hcont ⟨hlo.le, hhi⟩
  refine ⟨t, lt_of_le_of_ne ht.1 ?_, heq⟩
  intro he
  rw [← he] at heq
  exact hlo.ne heq

theorem exists_neck_scale_eq
    (c : ConnectedComponents D.slab.terminalRegularOpen) (e : P.hornIndex c)
    (y : Sphere 2) {Q : ℝ} (hQ : Λ * (P.coreRadius ^ 2)⁻¹ < Q) :
    ∃ t : ℝ, 0 < t ∧ ∃ (δ : ℝ) (k : ℕ) (N : NormalizedNeck D.terminal.metric δ k),
      N.center = P.horn c e (y, t) ∧ N.scale = Q ∧ δ ≤ ε ∧ ⌊ε⁻¹⌋₊ + 1 ≤ k := by
  obtain ⟨t, ht, hscalar⟩ := P.exists_horn_scalar_eq c e y hQ
  have hopen := P.isOpen_positive_horn c e
  have hsub : P.horn c e '' (univ ×ˢ Ioi (0 : ℝ)) ⊆
      range (fun p : HalfNeckCylinder => P.horn c e p.val) := by
    rintro x ⟨p, hp, rfl⟩
    exact ⟨⟨p, hp.2.le⟩, rfl⟩
  have hin : P.horn c e (y, t) ∈ interior (range (fun p : HalfNeckCylinder => P.horn c e p.val)) :=
    interior_maximal hsub hopen ⟨(y, t), ⟨mem_univ _, ht⟩, rfl⟩
  obtain ⟨δ, k, N, hcenter, hδε, hk⟩ := P.horn_spatial_neck c e _ hin
  refine ⟨t, ht, δ, k, N, hcenter, ?_, hδε, hk⟩
  rw [N.scale_scalar, hcenter]
  exact hscalar

theorem exists_neck_family_scale_eq (y : Sphere 2) {Q : ℝ}
    (hQ : Λ * (P.coreRadius ^ 2)⁻¹ < Q) :
    ∃ (t : ∀ c, P.hornIndex c → ℝ) (δ : ∀ c, P.hornIndex c → ℝ)
      (k : ∀ c, P.hornIndex c → ℕ)
      (N : ∀ c e, NormalizedNeck D.terminal.metric (δ c e) (k c e)),
      ∀ c e, 0 < t c e ∧ (N c e).center = P.horn c e (y, t c e) ∧
        (N c e).scale = Q ∧ δ c e ≤ ε ∧ ⌊ε⁻¹⌋₊ + 1 ≤ k c e := by
  classical
  choose t ht δ k N hc hs hδ hk using fun c e => P.exists_neck_scale_eq c e y hQ
  exact ⟨t, δ, k, N, fun c e => ⟨ht c e, hc c e, hs c e, hδ c e, hk c e⟩⟩

theorem exists_neck_family_scale_eq_and_scalar_lower (y : Sphere 2) {Q : ℝ}
    (hQ : Λ * (P.coreRadius ^ 2)⁻¹ < Q) (hε : ε ≤ 1 / 8646) :
    ∃ (t : ∀ c, P.hornIndex c → ℝ) (δ : ∀ c, P.hornIndex c → ℝ)
      (k : ∀ c, P.hornIndex c → ℕ)
      (N : ∀ c e, NormalizedNeck D.terminal.metric (δ c e) (k c e)),
      ∀ c e, 0 < t c e ∧ (N c e).center = P.horn c e (y, t c e) ∧
        (N c e).scale = Q ∧ δ c e ≤ ε ∧ ⌊ε⁻¹⌋₊ + 1 ≤ k c e ∧
        ∀ x : neckBuffer (δ c e), x ∈ neckClosedTest (δ c e) →
          Q / 2 ≤ metricScalarAt D.terminal.metric ((N c e).chart x) := by
  obtain ⟨t, δ, k, N, hN⟩ := P.exists_neck_family_scale_eq y hQ
  refine ⟨t, δ, k, N, ?_⟩
  intro c e
  obtain ⟨ht, hc, hs, hδ, hk⟩ := hN c e
  refine ⟨ht, hc, hs, hδ, hk, ?_⟩
  intro x hx
  have hε1 : 1 ≤ ε⁻¹ := ((one_lt_inv₀ P.epsilon_pos).mpr (by linarith : ε < 1)).le
  have hfloor : 1 ≤ ⌊ε⁻¹⌋₊ := Nat.le_floor (by exact_mod_cast hε1)
  have hk2 : 2 ≤ k c e := by omega
  have hδhalf : δ c e ≤ 1 / 2 := by linarith
  have hratio := (N c e).abs_scalar_ratio_sub_one_le hk2 hδhalf x hx
  rw [hs] at hratio
  have hQpos : 0 < Q := hs ▸ (N c e).scale_pos
  have hbound : (1 / 2 : ℝ) ≤ metricScalarAt D.terminal.metric ((N c e).chart x) / Q := by
    have hlo := (abs_le.mp hratio).1
    linarith
  have h := (le_div_iff₀ hQpos).mp hbound
  linarith

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.TerminalCorePresentation
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Contract/HornScalarLevel.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/CylinderCollar/SphereMatching.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Function Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.Manifold

private abbrev S2 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

theorem exists_signed_supported_collar_matching_of_sphere
    (φ : PartialDiffeomorph SphereCylinderModel SphereCylinderModel SphereCylinder SphereCylinder ∞)
    (F₀ : SphereCylinder ≃ₘ⟮SphereCylinderModel, SphereCylinderModel⟯ SphereCylinder)
    (η : S2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ S2) (hη : sphereDiffeomorphDegree η = 1)
    {r R ρ a : ℝ} (hr : 0 < r) (hrR : r < R) (hρa : ρ + R < a)
    (hsource : univ ×ˢ Icc (-R) R ⊆ φ.source)
    (hzero : ∀ p : S2, F₀ (η p,a) = φ (p,0))
    (hdepth : ∀ q ∈ univ ×ˢ Icc (-R) R, ρ < (φ q).2)
    (K₀ : Set SphereCylinder) (hK₀ : IsCompact K₀) (hK₀ρ : K₀ ⊆ univ ×ˢ Ioi ρ)
    (hfix₀ : EqOn F₀ id K₀ᶜ) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∃ F : SphereCylinder ≃ₘ⟮SphereCylinderModel, SphereCylinderModel⟯ SphereCylinder,
        (∀ q : SphereCylinder, |q.2| ≤ r → F (q.1,a + q.2) = φ (q.1,σ * q.2)) ∧
        ∃ K : Set SphereCylinder, IsCompact K ∧ K ⊆ univ ×ˢ Ioi ρ ∧
          EqOn F id Kᶜ ∧ EqOn F.symm id Kᶜ := by
  let T : SphereCylinder ≃ₘ⟮SphereCylinderModel, SphereCylinderModel⟯ SphereCylinder :=
    Diffeomorph.fiberwiseAffine (fun _ => a) (fun _ => 1)
      contMDiff_const contMDiff_const (fun _ => one_ne_zero)
  let A := (φ.trans F₀.symm.toPartialDiffeomorph).trans T.symm.toPartialDiffeomorph
  have hAs : univ ×ˢ Icc (-R) R ⊆ A.source :=
    fun q hq => ⟨⟨hsource hq,mem_univ _⟩,mem_univ _⟩
  have hAq (q : SphereCylinder) : A q = ((F₀.symm (φ q)).1,(F₀.symm (φ q)).2-a) := by
    change ((F₀.symm (φ q)).1,((F₀.symm (φ q)).2-a) / 1) = _
    rw [div_one]
  have hA0 (p : S2) : A (p,0) = (η p,0) := by
    rw [hAq,← hzero,F₀.symm_apply_apply,sub_self]
  have hlow (q : SphereCylinder) (hq : q ∈ univ ×ˢ Icc (-R) R) : ρ-a < (A q).2 := by
    have hFi : ρ < (F₀.symm (φ q)).2 := by
      by_contra hn
      have hh : F₀.symm (φ q) ∉ K₀ := fun hm => (not_lt_of_ge (le_of_not_gt hn)) (hK₀ρ hm).2
      have h := hfix₀ hh
      have heq : F₀.symm (φ q) = φ q := h.symm.trans (F₀.apply_symm_apply _)
      rw [heq] at hn
      exact hn (hdepth q hq)
    rw [hAq]
    exact sub_lt_sub_right hFi a
  have hAc : IsCompact (A '' (univ ×ˢ Icc (-R) R)) :=
    (isCompact_univ.prod isCompact_Icc).image_of_continuousOn (A.contMDiffOn_toFun.continuousOn.mono hAs)
  obtain ⟨C,hC⟩ := hAc.bddAbove_image continuous_snd.continuousOn
  let u := max C R + 1
  have hAu : A '' (univ ×ˢ Icc (-R) R) ⊆ univ ×ˢ Ioo (ρ-a) u := by
    rintro q ⟨z,hz,rfl⟩
    refine ⟨mem_univ _,hlow z hz,?_⟩
    have hh := hC (mem_image_of_mem Prod.snd (mem_image_of_mem A hz))
    exact hh.trans_lt (lt_of_le_of_lt (le_max_left C R) (lt_add_one _))
  obtain ⟨σ,hσ,G,hG,hG0,K,hK,hKU,hfix,hfixi⟩ :=
    exists_signed_supported_compact_collar_extension A η hη hr hrR
      (by linarith) (lt_of_le_of_lt (le_max_right C R) (lt_add_one _)) hAs hA0 hAu
  let F := ((T.symm.trans G).trans T).trans F₀
  have hF (q : SphereCylinder) (hq : |q.2| ≤ r) : F (q.1,a+q.2) = φ (q.1,σ*q.2) := by
    have hTq : T.symm (q.1,a+q.2) = q := by
      change (q.1,(a+q.2-a) / 1) = q
      simp only [div_one,add_sub_cancel_left,Prod.mk.eta]
    change F₀ (T (G (T.symm (q.1,a+q.2)))) = _
    rw [hTq,hG q hq]
    change F₀ (T (T.symm (F₀.symm (φ (q.1,σ*q.2))))) = _
    rw [T.apply_symm_apply,F₀.apply_symm_apply]
  have hKT : T '' K ⊆ univ ×ˢ Ioi ρ := by
    rintro q ⟨z,hz,rfl⟩
    refine ⟨mem_univ _,?_⟩
    change ρ < a+1*z.2
    have hh := (hKU hz).2.1
    linarith
  have hFfix (q : SphereCylinder) (hq : q ∉ K₀ ∪ T '' K) : F q = q := by
    have hn₀ : q ∉ K₀ := fun h => hq (Or.inl h)
    have hnK : T.symm q ∉ K := fun h => hq (Or.inr ⟨T.symm q,h,T.apply_symm_apply q⟩)
    change F₀ (T (G (T.symm q))) = q
    rw [hfix hnK,id_eq,T.apply_symm_apply,hfix₀ hn₀]
    rfl
  refine ⟨σ,hσ,F,hF,K₀ ∪ T '' K,hK₀.union (hK.image T.continuous),union_subset hK₀ρ hKT,hFfix,?_⟩
  intro q hq
  exact (F.toEquiv.symm_apply_eq).2 (hFfix q hq).symm


private theorem exists_partialDiffeomorph_of_open_cylinder_embedding
    (U : TopologicalSpace.Opens SphereCylinder) (x₀ : U)
    (f : U → SphereCylinder) (hf : IsSmoothEmbedding SphereCylinderModel SphereCylinderModel ∞ f) :
    ∃ φ : PartialDiffeomorph SphereCylinderModel SphereCylinderModel SphereCylinder SphereCylinder ∞,
      φ.source = U ∧ φ.target = range f ∧ ∀ q : U, φ q.val = f q := by
  have hlocal : IsLocalDiffeomorph SphereCylinderModel SphereCylinderModel ∞ f :=
    isLocalDiffeomorph_of_injective_mfderiv f hf.contMDiff
      (fun q => (hf.isImmersion.isImmersionAt q).mfderiv_injective (by simp)) rfl
  let V := hlocal.image
  let e := diffeomorphOntoImage f hlocal hf.isEmbedding.injective
  let iU := DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph SphereCylinderModel U ⟨x₀⟩
  let iV := DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph SphereCylinderModel V ⟨e x₀⟩
  let φ := (iU.symm.trans e.toPartialDiffeomorph).trans iV
  have hiU : iU.target = (U : Set SphereCylinder) :=
    DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph_target _ _ _
  have hiV : iV.target = (V : Set SphereCylinder) :=
    DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph_target _ _ _
  refine ⟨φ,?_,?_,?_⟩
  · ext q
    change ((q ∈ iU.target ∧ iU.symm q ∈ (univ : Set U)) ∧ e (iU.symm q) ∈ (univ : Set V)) ↔ q ∈ U
    simp only [mem_univ,and_true,hiU]
    rfl
  · ext q
    change (q ∈ iV.target ∧ (iV.symm q ∈ (univ : Set V) ∧ e.symm (iV.symm q) ∈ (univ : Set U))) ↔ q ∈ range f
    simp only [mem_univ,and_self,and_true,hiV]
    rfl
  · intro q
    have hq := DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph_symm_apply SphereCylinderModel U ⟨x₀⟩ q.property
    change (e (iU.symm q.val)).val = f q
    rw [hq]
    rfl


theorem exists_reflected_supported_collar_matching_of_sphere
    (φ : PartialDiffeomorph SphereCylinderModel SphereCylinderModel SphereCylinder SphereCylinder ∞)
    (F₀ : SphereCylinder ≃ₘ⟮SphereCylinderModel, SphereCylinderModel⟯ SphereCylinder)
    (η : S2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ S2)
    {r R ρ a : ℝ} (hr : 0 < r) (hrR : r < R) (hρa : ρ + R < a)
    (hsource : univ ×ˢ Icc (-R) R ⊆ φ.source)
    (hzero : ∀ p : S2, F₀ (η p,a) = φ (p,0))
    (hdepth : ∀ q ∈ univ ×ˢ Icc (-R) R, ρ < (φ q).2)
    (K₀ : Set SphereCylinder) (hK₀ : IsCompact K₀) (hK₀ρ : K₀ ⊆ univ ×ˢ Ioi ρ)
    (hfix₀ : EqOn F₀ id K₀ᶜ) :
    ∃ (β : S2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ S2) (σ : ℝ),
      (β = Diffeomorph.refl (𝓡 2) S2 ∞ ∨ β = sphereAntipodalDiffeomorph (n := 2)) ∧
      (σ = 1 ∨ σ = -1) ∧
      ∃ F : SphereCylinder ≃ₘ⟮SphereCylinderModel, SphereCylinderModel⟯ SphereCylinder,
        (∀ q : SphereCylinder, |q.2| ≤ r → F (q.1,a + q.2) = φ (β q.1,σ * q.2)) ∧
        ∃ K : Set SphereCylinder, IsCompact K ∧ K ⊆ univ ×ˢ Ioi ρ ∧
          EqOn F id Kᶜ ∧ EqOn F.symm id Kᶜ := by
  have hβ : ∃ β : S2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ S2,
      (β = Diffeomorph.refl (𝓡 2) S2 ∞ ∨ β = sphereAntipodalDiffeomorph (n := 2)) ∧
      sphereDiffeomorphDegree (β.trans η) = 1 := by
    rcases sphereDiffeomorphDegree_eq_one_or_neg_one η with h | h
    · refine ⟨Diffeomorph.refl (𝓡 2) S2 ∞,Or.inl rfl,?_⟩
      have heq : (Diffeomorph.refl (𝓡 2) S2 ∞).trans η = η := by ext p; rfl
      rw [heq]
      exact h
    · exact ⟨sphereAntipodalDiffeomorph (n := 2),Or.inr rfl,
        sphereDiffeomorphDegree_pre_antipodal_eq_one η h⟩
  obtain ⟨β,hβ,hdeg⟩ := hβ
  let D := β.prodCongr (Diffeomorph.refl 𝓘(ℝ) ℝ ∞)
  let ψ := D.toPartialDiffeomorph.trans φ
  have hs : univ ×ˢ Icc (-R) R ⊆ ψ.source :=
    fun q hq => ⟨mem_univ _,hsource ⟨mem_univ _,hq.2⟩⟩
  have hz (p : S2) : F₀ ((β.trans η) p,a) = ψ (p,0) := hzero (β p)
  have hd : ∀ q ∈ univ ×ˢ Icc (-R) R, ρ < (ψ q).2 :=
    fun q hq => hdepth (β q.1,q.2) ⟨mem_univ _,hq.2⟩
  obtain ⟨σ,hσ,F,hF,K,hK,hKρ,hfix,hfixi⟩ :=
    exists_signed_supported_collar_matching_of_sphere ψ F₀ (β.trans η) hdeg hr hrR hρa
      hs hz hd K₀ hK₀ hK₀ρ hfix₀
  exact ⟨β,σ,hβ,hσ,F,hF,K,hK,hKρ,hfix,hfixi⟩


theorem exists_reflected_supported_collar_matching_of_embedding
    (U : TopologicalSpace.Opens SphereCylinder)
    (f : U → SphereCylinder) (hf : IsSmoothEmbedding SphereCylinderModel SphereCylinderModel ∞ f)
    (F₀ : SphereCylinder ≃ₘ⟮SphereCylinderModel, SphereCylinderModel⟯ SphereCylinder)
    (η : S2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ S2)
    {r R ρ a : ℝ} (hr : 0 < r) (hrR : r < R) (hρa : ρ + R < a)
    (hsource : univ ×ˢ Icc (-R) R ⊆ (U : Set SphereCylinder))
    (hz : ∀ p : S2, (p,(0 : ℝ)) ∈ (U : Set SphereCylinder))
    (hzero : ∀ p : S2, F₀ (η p,a) = f ⟨(p,0),hz p⟩)
    (hdepth : ∀ q : U, q.val ∈ univ ×ˢ Icc (-R) R → ρ < (f q).2)
    (K₀ : Set SphereCylinder) (hK₀ : IsCompact K₀) (hK₀ρ : K₀ ⊆ univ ×ˢ Ioi ρ)
    (hfix₀ : EqOn F₀ id K₀ᶜ) :
    ∃ (β : S2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ S2) (σ : ℝ),
      (β = Diffeomorph.refl (𝓡 2) S2 ∞ ∨ β = sphereAntipodalDiffeomorph (n := 2)) ∧
      (σ = 1 ∨ σ = -1) ∧
      ∃ F : SphereCylinder ≃ₘ⟮SphereCylinderModel, SphereCylinderModel⟯ SphereCylinder,
        (∀ q : SphereCylinder, |q.2| ≤ r →
          ∃ hq : (β q.1,σ*q.2) ∈ U, F (q.1,a+q.2) = f ⟨(β q.1,σ*q.2),hq⟩) ∧
        ∃ K : Set SphereCylinder, IsCompact K ∧ K ⊆ univ ×ˢ Ioi ρ ∧
          EqOn F id Kᶜ ∧ EqOn F.symm id Kᶜ := by
  let v : S2 := ⟨EuclideanSpace.single 0 1,by simp⟩
  obtain ⟨φ,hφs,hφt,hφ⟩ := exists_partialDiffeomorph_of_open_cylinder_embedding U ⟨(v,0),hz v⟩ f hf
  have hs : univ ×ˢ Icc (-R) R ⊆ φ.source := hφs.symm ▸ hsource
  have hzero' (p : S2) : F₀ (η p,a) = φ (p,0) := (hzero p).trans (hφ ⟨(p,0),hz p⟩).symm
  have hdepth' : ∀ q ∈ univ ×ˢ Icc (-R) R, ρ < (φ q).2 := by
    intro q hq
    rw [hφ ⟨q,hsource hq⟩]
    exact hdepth ⟨q,hsource hq⟩ hq
  obtain ⟨β,σ,hβ,hσ,F,hF,K,hK,hKρ,hfix,hfixi⟩ :=
    exists_reflected_supported_collar_matching_of_sphere φ F₀ η hr hrR hρa hs hzero' hdepth' K₀ hK₀ hK₀ρ hfix₀
  refine ⟨β,σ,hβ,hσ,F,?_,K,hK,hKρ,hfix,hfixi⟩
  intro q hq
  have hσabs : |σ*q.2| = |q.2| := by rcases hσ with h | h <;> simp [h]
  have hqR : (β q.1,σ*q.2) ∈ univ ×ˢ Icc (-R) R :=
    ⟨mem_univ _,abs_le.mp (hσabs ▸ hq.trans hrR.le)⟩
  exact ⟨hsource hqR,(hF q hq).trans (hφ ⟨_,hsource hqR⟩)⟩


end DifferentialGeometry.Topology.Manifold
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/CylinderCollar/SphereMatching.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Contract/HornNeckSupported.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Function Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

open DifferentialGeometry.Topology.SphereSeparation

universe u

open DifferentialGeometry.Topology.Manifold
  (exists_supported_diffeomorph_matching_positive_cylinder_sphere)

theorem exists_horn_neck_supported_sphere_matching_tolerance :
    ∃ eta : ℝ, 0 < eta ∧
      ∀ {D : OneStepIncoming.{u}} {ε Λ : ℝ} (P : TerminalCorePresentation D ε Λ),
        ε ≤ eta → ∀ (c : ConnectedComponents D.slab.terminalRegularOpen) (e : P.hornIndex c)
          {δ : ℝ} {k : ℕ} (N : NormalizedNeck D.terminal.metric δ k),
          δ ≤ ε → ⌈ε⁻¹⌉₊ ≤ k →
          ∀ Θ : neckCentralOpen δ → positiveHornDomain,
            IsSmoothEmbedding NeckCylinderModel NeckCylinderModel ∞ Θ →
            (∀ z, P.horn c e (Θ z).val =
              N.chart (TopologicalSpace.Opens.inclusion (neckCentralOpen_le_buffer δ) z)) →
            ∀ {ρ a b : ℝ}, 0 < a → ρ < a → a < b →
              (∀ z, b < (Θ z).val.2) →
              ∃ (F : NeckCylinder ≃ₘ⟮NeckCylinderModel,NeckCylinderModel⟯ NeckCylinder)
                (η : Diffeomorph (𝓡 2) (𝓡 2) (Sphere 2) (Sphere 2) ∞),
                (∀ q : Sphere 2, F (η q,a) =
                  (Θ ⟨(q,0),mem_univ _,neg_lt_zero.mpr (inv_pos.mpr N.delta_pos),
                    inv_pos.mpr N.delta_pos⟩).val) ∧
                ∃ K : Set NeckCylinder, IsCompact K ∧ K ⊆ univ ×ˢ Ioi ρ ∧
                  EqOn F id Kᶜ ∧ EqOn F.symm id Kᶜ := by
  obtain ⟨eta,heta,hseparate⟩ := exists_horn_neck_end_separation_tolerance
  refine ⟨eta,heta,?_⟩
  intro D ε Λ P hε c e δ k N hδ hk Θ hΘ hmap ρ a b ha hρa hab hdepth
  obtain ⟨p,R,hR,hfrontl,hfrontr,hcll,hclr,hK,hcompact,hlo,hhi,hband⟩ :=
    hseparate P hε c e N hδ hk Θ hΘ hmap
  let s : Sphere 2 → neckCentralOpen δ := fun q =>
    ⟨(q,0),mem_univ _,neg_lt_zero.mpr (inv_pos.mpr N.delta_pos),inv_pos.mpr N.delta_pos⟩
  have hs : IsSmoothEmbedding (𝓡 2) NeckCylinderModel ∞ s := by
    apply DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_intoOpen
    have hid : IsSmoothEmbedding (𝓡 2) (𝓡 2) ∞
        (Prod.fst ∘ fun q : Sphere 2 => (q,(0 : ℝ))) := IsSmoothEmbedding.id
    exact hid.of_comp (J := NeckCylinderModel) (by simp)
      (contMDiff_id.prodMk contMDiff_const) contMDiff_fst
  have hσ : IsSmoothEmbedding (𝓡 2) NeckCylinderModel ∞ (Θ ∘ s) := hΘ.comp hs (by simp)
  have hleft : range (Θ ∘ s) ⊆ closure p.left := by rw [hcll]; exact subset_union_right
  have hright : range (Θ ∘ s) ⊆ closure p.right := by rw [hclr]; exact subset_union_right
  let : ConnectedSpace (Sphere 2) := isConnected_iff_connectedSpace.mp
    (isConnected_sphere (by rw [← Module.finrank_eq_rank]; norm_num)
      (0 : EuclideanSpace ℝ (Fin 3)) (by norm_num : (0 : ℝ) ≤ 1))
  have hlow : ∀ q : positiveHornDomain, q.val.2 < b → q ∈ p.left := by
    have h := p.lower_band_subset_left_of_separator_above (Real.exp_pos (-R)) hlo
      (r := b) (by rintro z ⟨q,rfl⟩; exact hdepth (s q))
    exact fun q hq => h q hq.le
  obtain ⟨F,η,hF,K,hKc,hKρ,hfix,hfixi⟩ :=
    exists_supported_diffeomorph_matching_positive_cylinder_sphere
      (Θ ∘ s) hσ p hleft hright hK ha hρa hab hlow (fun q => hdepth (s q))
  exact ⟨F,η,hF,K,hKc,hKρ,hfix,hfixi⟩



theorem exists_deep_horn_neck_supported_sphere_matching_tolerance :
    ∃ eta : ℝ, 0 < eta ∧
      ∀ {D : OneStepIncoming.{u}} {ε Λ : ℝ} (P : TerminalCorePresentation D ε Λ),
        ε ≤ eta → ∀ (c : ConnectedComponents D.slab.terminalRegularOpen) (_ : c ∈ P.component)
          (e : P.hornIndex c) {ρ a b : ℝ}, 0 < a → ρ < a → a < b →
          ∃ Q : ℝ, 0 < Q ∧ ∀ {δ : ℝ} {k : ℕ} (N : NormalizedNeck D.terminal.metric δ k),
            δ ≤ ε → ⌊ε⁻¹⌋₊ + 1 ≤ k → N.center ∈ TerminalCorePresentation.hornHalfRange P c e →
              Q < N.scale →
            ∃ (Θ : neckCentralOpen δ → positiveHornDomain)
              (F : NeckCylinder ≃ₘ⟮NeckCylinderModel,NeckCylinderModel⟯ NeckCylinder)
              (η : Diffeomorph (𝓡 2) (𝓡 2) (Sphere 2) (Sphere 2) ∞),
              IsSmoothEmbedding NeckCylinderModel NeckCylinderModel ∞ Θ ∧
              (∀ z, P.horn c e (Θ z).val =
                N.chart (TopologicalSpace.Opens.inclusion (neckCentralOpen_le_buffer δ) z)) ∧
              (∀ z, b < (Θ z).val.2) ∧
              (∀ q : Sphere 2, F (η q,a) =
                (Θ ⟨(q,0),mem_univ _,neg_lt_zero.mpr (inv_pos.mpr N.delta_pos),
                  inv_pos.mpr N.delta_pos⟩).val) ∧
              ∃ K : Set NeckCylinder, IsCompact K ∧ K ⊆ univ ×ˢ Ioi ρ ∧
                EqOn F id Kᶜ ∧ EqOn F.symm id Kᶜ := by
  obtain ⟨eta,heta,hseparate⟩ := exists_deep_horn_neck_end_separation_tolerance
  refine ⟨eta,heta,?_⟩
  intro D ε Λ P hε c hc e ρ a b ha hρa hab
  obtain ⟨Q,hQ,hcoords⟩ := hseparate P hε c hc e b
  refine ⟨Q,hQ,?_⟩
  intro δ k N hδ hk hcenter hscale
  obtain ⟨Θ,hΘ,hmap,hdepth,p,R,hR,hfrontl,hfrontr,hcll,hclr,hK,hcompact,hlo,hhi,hband⟩ :=
    hcoords N hδ hk hcenter hscale
  let s : Sphere 2 → neckCentralOpen δ := fun q =>
    ⟨(q,0),mem_univ _,neg_lt_zero.mpr (inv_pos.mpr N.delta_pos),inv_pos.mpr N.delta_pos⟩
  have hs : IsSmoothEmbedding (𝓡 2) NeckCylinderModel ∞ s := by
    apply DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_intoOpen
    have hid : IsSmoothEmbedding (𝓡 2) (𝓡 2) ∞
        (Prod.fst ∘ fun q : Sphere 2 => (q,(0 : ℝ))) := IsSmoothEmbedding.id
    exact hid.of_comp (J := NeckCylinderModel) (by simp)
      (contMDiff_id.prodMk contMDiff_const) contMDiff_fst
  have hσ : IsSmoothEmbedding (𝓡 2) NeckCylinderModel ∞ (Θ ∘ s) := hΘ.comp hs (by simp)
  have hleft : range (Θ ∘ s) ⊆ closure p.left := by rw [hcll]; exact subset_union_right
  have hright : range (Θ ∘ s) ⊆ closure p.right := by rw [hclr]; exact subset_union_right
  let : ConnectedSpace (Sphere 2) := isConnected_iff_connectedSpace.mp
    (isConnected_sphere (by rw [← Module.finrank_eq_rank]; norm_num)
      (0 : EuclideanSpace ℝ (Fin 3)) (by norm_num : (0 : ℝ) ≤ 1))
  have hlow : ∀ q : positiveHornDomain, q.val.2 < b → q ∈ p.left := by
    have h := p.lower_band_subset_left_of_separator_above (Real.exp_pos (-R)) hlo
      (r := b) (by rintro z ⟨q,rfl⟩; exact hdepth (s q))
    exact fun q hq => h q hq.le
  obtain ⟨F,η,hF,K,hKc,hKρ,hfix,hfixi⟩ :=
    exists_supported_diffeomorph_matching_positive_cylinder_sphere
      (Θ ∘ s) hσ p hleft hright hK ha hρa hab hlow (fun q => hdepth (s q))
  exact ⟨Θ,F,η,hΘ,hmap,hdepth,hF,K,hKc,hKρ,hfix,hfixi⟩

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Contract/HornNeckSupported.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Contract/HornNeckCollarMatching.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Function Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

open DifferentialGeometry.Topology.Manifold

universe u

theorem exists_horn_neck_collar_matching_of_deep_coordinates :
    ∃ eta : ℝ, 0 < eta ∧
      ∀ {D : OneStepIncoming.{u}} {ε Λ : ℝ} (P : TerminalCorePresentation D ε Λ),
        ε ≤ eta → ∀ (c : ConnectedComponents D.slab.terminalRegularOpen) (e : P.hornIndex c)
          {δ₀ : ℝ} {k : ℕ} (N : NormalizedNeck D.terminal.metric δ₀ k),
          δ₀ ≤ ε → ⌈ε⁻¹⌉₊ ≤ k →
          ∀ Θ : neckCentralOpen δ₀ → positiveHornDomain,
            IsSmoothEmbedding NeckCylinderModel NeckCylinderModel ∞ Θ →
            (∀ z, P.horn c e (Θ z).val =
              N.chart (TopologicalSpace.Opens.inclusion (neckCentralOpen_le_buffer δ₀) z)) →
            ∀ {ρ δ : ℝ}, 0 ≤ ρ → 0 < δ → δ⁻¹ + 1 < δ₀⁻¹ →
              (∀ z, ρ + δ⁻¹ + 3 < (Θ z).val.2) →
              ∃ a : ℝ, ρ + δ⁻¹ < a ∧
                ∃ (β : Sphere 2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ Sphere 2) (σ : ℝ),
                  (β = Diffeomorph.refl (𝓡 2) (Sphere 2) ∞ ∨
                    β = sphereAntipodalDiffeomorph (n := 2)) ∧
                  (σ = 1 ∨ σ = -1) ∧
                  ∃ F : NeckCylinder ≃ₘ⟮NeckCylinderModel, NeckCylinderModel⟯ NeckCylinder,
                    (∀ (q : Sphere 2) (s : ℝ), |s| ≤ δ⁻¹ →
                      ∃ hq : (β q,σ*s) ∈ neckBuffer δ₀,
                        0 < (F (q,a+s)).2 ∧
                        P.horn c e (F (q,a+s)) = N.chart ⟨(β q,σ*s),hq⟩) ∧
                    ∃ K : Set NeckCylinder, IsCompact K ∧ K ⊆ univ ×ˢ Ioi ρ ∧
                      EqOn F id Kᶜ ∧ EqOn F.symm id Kᶜ := by
  obtain ⟨eta,heta,hmatch⟩ := exists_horn_neck_supported_sphere_matching_tolerance
  refine ⟨eta,heta,?_⟩
  intro D ε Λ P hε c e δ₀ k N hδε hk Θ hΘ hmap ρ δ hρ hδpos hfit hdepth
  let r := δ⁻¹
  let R := r + 1 / 2
  let a := ρ + R + 1
  let b := a + 1
  have hr : 0 < r := inv_pos.mpr hδpos
  have hrR : r < R := by dsimp only [R]; linarith
  have ha : 0 < a := by dsimp only [a]; linarith
  have hρa : ρ + R < a := by dsimp only [a]; linarith
  have hab : a < b := by dsimp only [b]; linarith
  have hbdepth : b < ρ + δ⁻¹ + 3 := by dsimp only [b,a,R,r]; linarith
  obtain ⟨F₀,η,hzero,K₀,hK₀,hK₀ρ,hfix₀,hfixi₀⟩ :=
    hmatch P hε c e N hδε hk Θ hΘ hmap (ρ := ρ) ha (by linarith) hab
      (fun z => hbdepth.trans (hdepth z))
  have hsource : univ ×ˢ Icc (-R) R ⊆ (neckCentralOpen δ₀ : Set NeckCylinder) := by
    intro q hq
    have hR : R < δ₀⁻¹ := by dsimp only [R,r]; linarith
    exact ⟨mem_univ _,by linarith [hq.2.1],by linarith [hq.2.2]⟩
  have hz (q : Sphere 2) : (q,(0 : ℝ)) ∈ neckCentralOpen δ₀ :=
    ⟨mem_univ _,neg_lt_zero.mpr (inv_pos.mpr N.delta_pos),inv_pos.mpr N.delta_pos⟩
  let f : neckCentralOpen δ₀ → NeckCylinder := fun q => (Θ q).val
  have hf : IsSmoothEmbedding NeckCylinderModel NeckCylinderModel ∞ f :=
    isSmoothEmbedding_fromOpen NeckCylinderModel NeckCylinderModel positiveHornDomain Θ hΘ
  have hdepth' : ∀ q : neckCentralOpen δ₀, q.val ∈ univ ×ˢ Icc (-R) R → ρ < (f q).2 := by
    intro q _
    exact lt_trans (by change ρ < ρ + r + 3; linarith) (hdepth q)
  obtain ⟨β,σ,hβ,hσ,F,hF,K,hK,hKρ,hfix,hfixi⟩ :=
    exists_reflected_supported_collar_matching_of_embedding (neckCentralOpen δ₀) f hf F₀ η
      hr hrR hρa hsource hz hzero hdepth' K₀ hK₀ hK₀ρ hfix₀
  refine ⟨a,by change ρ + r < a; linarith,β,σ,hβ,hσ,F,?_,K,hK,hKρ,hfix,hfixi⟩
  intro q s hs
  obtain ⟨hq,heq⟩ := hF (q,s) hs
  refine ⟨neckCentralOpen_le_buffer δ₀ hq,?_,?_⟩
  · rw [heq]
    exact (Θ ⟨(β q,σ*s),hq⟩).property.2
  · rw [heq]
    exact hmap ⟨(β q,σ*s),hq⟩



theorem exists_deep_horn_neck_collar_matching_tolerance :
    ∃ eta : ℝ, 0 < eta ∧
      ∀ {D : OneStepIncoming.{u}} {ε Λ : ℝ} (P : TerminalCorePresentation D ε Λ),
        ε ≤ eta → ∀ (c : ConnectedComponents D.slab.terminalRegularOpen) (_ : c ∈ P.component)
          (e : P.hornIndex c) (ρ : ℝ) {δ : ℝ}, 0 < δ →
          ∃ a Q : ℝ, ρ + δ⁻¹ < a ∧ 0 < Q ∧
            ∀ {δ₀ : ℝ} {k : ℕ} (N : NormalizedNeck D.terminal.metric δ₀ k),
              δ₀ ≤ ε → ⌊ε⁻¹⌋₊ + 1 ≤ k →
              N.center ∈ TerminalCorePresentation.hornHalfRange P c e → Q < N.scale →
              δ⁻¹ + 1 < δ₀⁻¹ →
              ∃ (β : Sphere 2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ Sphere 2) (σ : ℝ),
                (β = Diffeomorph.refl (𝓡 2) (Sphere 2) ∞ ∨ β = sphereAntipodalDiffeomorph (n :=
                  2)) ∧
                (σ = 1 ∨ σ = -1) ∧
                ∃ F : NeckCylinder ≃ₘ⟮NeckCylinderModel, NeckCylinderModel⟯ NeckCylinder,
                  (∀ (q : Sphere 2) (s : ℝ), |s| ≤ δ⁻¹ →
                    ∃ hq : (β q,σ*s) ∈ neckBuffer δ₀,
                      0 < (F (q,a+s)).2 ∧
                      P.horn c e (F (q,a+s)) = N.chart ⟨(β q,σ*s),hq⟩) ∧
                  ∃ K : Set NeckCylinder, IsCompact K ∧ K ⊆ univ ×ˢ Ioi ρ ∧
                    EqOn F id Kᶜ ∧ EqOn F.symm id Kᶜ := by
  obtain ⟨eta,heta,hmatch⟩ := exists_deep_horn_neck_supported_sphere_matching_tolerance
  refine ⟨eta,heta,?_⟩
  intro D ε Λ P hε c hc e ρ δ hδpos
  let r := δ⁻¹
  let R := r+1/2
  let a := max ρ 0+R+1
  let b := a+1
  have hr : 0 < r := inv_pos.mpr hδpos
  have hrR : r < R := by dsimp only [R]; linarith
  have ha : 0 < a := by dsimp only [a]; linarith [le_max_right ρ 0]
  have hρa : ρ+R < a := by dsimp only [a]; linarith [le_max_left ρ 0]
  have hab : a < b := by dsimp only [b]; linarith
  obtain ⟨Q,hQ,hN⟩ := hmatch P hε c hc e ha (by linarith) hab
  refine ⟨a,Q,by change ρ+r < a; linarith,hQ,?_⟩
  intro δ₀ k N hδε hk hcenter hscale hfit
  obtain ⟨Θ,F₀,η,hΘ,hmap,hdepth,hzero,K₀,hK₀,hK₀ρ,hfix₀,hfixi₀⟩ :=
    hN N hδε hk hcenter hscale
  have hsource : univ ×ˢ Icc (-R) R ⊆ (neckCentralOpen δ₀ : Set NeckCylinder) := by
    intro q hq
    have hR : R < δ₀⁻¹ := by dsimp only [R,r]; linarith
    exact ⟨mem_univ _,by linarith [hq.2.1],by linarith [hq.2.2]⟩
  have hz (q : Sphere 2) : (q,(0 : ℝ)) ∈ neckCentralOpen δ₀ :=
    ⟨mem_univ _,neg_lt_zero.mpr (inv_pos.mpr N.delta_pos),inv_pos.mpr N.delta_pos⟩
  let f : neckCentralOpen δ₀ → NeckCylinder := fun q => (Θ q).val
  have hf : IsSmoothEmbedding NeckCylinderModel NeckCylinderModel ∞ f :=
    isSmoothEmbedding_fromOpen NeckCylinderModel NeckCylinderModel positiveHornDomain Θ hΘ
  have hdepth' : ∀ q : neckCentralOpen δ₀, q.val ∈ univ ×ˢ Icc (-R) R → ρ < (f q).2 := by
    intro q _
    exact lt_trans (by dsimp only [b]; linarith) (hdepth q)
  obtain ⟨β,σ,hβ,hσ,F,hF,K,hK,hKρ,hfix,hfixi⟩ :=
    exists_reflected_supported_collar_matching_of_embedding (neckCentralOpen δ₀) f hf F₀ η
      hr hrR hρa hsource hz hzero hdepth' K₀ hK₀ hK₀ρ hfix₀
  refine ⟨β,σ,hβ,hσ,F,?_,K,hK,hKρ,hfix,hfixi⟩
  intro q s hs
  obtain ⟨hq,heq⟩ := hF (q,s) hs
  refine ⟨neckCentralOpen_le_buffer δ₀ hq,?_,?_⟩
  · rw [heq]
    exact (Θ ⟨(β q,σ*s),hq⟩).property.2
  · rw [heq]
    exact hmap ⟨(β q,σ*s),hq⟩

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Contract/HornNeckCollarMatching.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Contract/CommonScaleHornCollarMatching.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Function Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

open DifferentialGeometry.Topology.Manifold

universe u

theorem exists_common_scale_horn_collar_matching_tolerance :
    ∃ eta : ℝ, 0 < eta ∧
      ∀ {D : OneStepIncoming.{u}} {ε Λ : ℝ} (P : TerminalCorePresentation D ε Λ),
        ε ≤ eta → ∀ {δ : ℝ}, 0 < δ → δ⁻¹+1 < ε⁻¹ →
        ∃ Q₀ : ℝ, 0 < Q₀ ∧ ∀ Q : ℝ, Q₀ < Q → ∀ y : Sphere 2,
          ∃ (t δ₀ : ∀ c, P.hornIndex c → ℝ) (k : ∀ c, P.hornIndex c → ℕ)
            (N : ∀ c e, NormalizedNeck D.terminal.metric (δ₀ c e) (k c e)),
            ∀ c e, 0 < t c e ∧ (N c e).center = P.horn c e (y,t c e) ∧
              (N c e).scale = Q ∧ δ₀ c e ≤ ε ∧ ⌊ε⁻¹⌋₊+1 ≤ k c e ∧
              ∃ (a : ℝ) (β : Sphere 2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ Sphere 2) (σ : ℝ),
                (P.hornCollar c e).radius+δ⁻¹ < a ∧
                (β = Diffeomorph.refl (𝓡 2) (Sphere 2) ∞ ∨ β = sphereAntipodalDiffeomorph (n := 2)) ∧
                (σ = 1 ∨ σ = -1) ∧
                ∃ F : NeckCylinder ≃ₘ⟮NeckCylinderModel, NeckCylinderModel⟯ NeckCylinder,
                  (∀ (q : Sphere 2) (s : ℝ), |s| ≤ δ⁻¹ →
                    ∃ hq : (β q,σ*s) ∈ neckBuffer (δ₀ c e),
                      0 < (F (q,a+s)).2 ∧
                      P.horn c e (F (q,a+s)) = (N c e).chart ⟨(β q,σ*s),hq⟩) ∧
                  ∃ K : Set NeckCylinder, IsCompact K ∧
                    K ⊆ univ ×ˢ Ioi (P.hornCollar c e).radius ∧
                    EqOn F id Kᶜ ∧ EqOn F.symm id Kᶜ := by
  obtain ⟨eta,heta,hmatch⟩ := exists_deep_horn_neck_collar_matching_tolerance
  refine ⟨eta,heta,?_⟩
  intro D ε Λ P hε δ hδpos hfit
  classical
  have hc (c : ConnectedComponents D.slab.terminalRegularOpen) (e : P.hornIndex c) : c ∈ P.component := by
    by_contra hn
    exact (P.hornIndex_empty c hn).false e
  choose a C ha _ hC using fun c e =>
    hmatch P hε c (hc c e) e (P.hornCollar c e).radius hδpos
  let J := Σ c : P.component,P.hornIndex c.val
  let : Finite P.component := P.component_finite.to_subtype
  let (c : P.component) : Finite (P.hornIndex c.val) := P.hornIndex_finite c.val
  have : Finite J := inferInstance
  obtain ⟨B,hB⟩ := (finite_range (fun j : J => C j.1.val j.2)).bddAbove
  let Q₀ := max (max B (Λ*(P.coreRadius^2)⁻¹)) 0+1
  refine ⟨Q₀,by dsimp only [Q₀]; positivity,?_⟩
  intro Q hQ y
  have hQbase : Λ*(P.coreRadius^2)⁻¹ < Q := by
    have h₁ := le_max_right B (Λ*(P.coreRadius^2)⁻¹)
    have h₂ := le_max_left (max B (Λ*(P.coreRadius^2)⁻¹)) 0
    dsimp only [Q₀] at hQ
    linarith
  obtain ⟨t,δ₀,k,N,hN⟩ := P.exists_neck_family_scale_eq y hQbase
  refine ⟨t,δ₀,k,N,?_⟩
  intro c e
  obtain ⟨ht,hcenter,hscale,hδε,hk⟩ := hN c e
  have hCQ : C c e < (N c e).scale := by
    have hCB := hB (mem_range_self (⟨⟨c,hc c e⟩,e⟩ : J))
    have h₁ := le_max_left B (Λ*(P.coreRadius^2)⁻¹)
    have h₂ := le_max_left (max B (Λ*(P.coreRadius^2)⁻¹)) 0
    rw [hscale]
    dsimp only [Q₀] at hQ
    change C c e ≤ B at hCB
    linarith
  have hcenter' : (N c e).center ∈ TerminalCorePresentation.hornHalfRange P c e := by
    rw [hcenter]
    exact ⟨⟨(y,t c e),ht.le⟩,rfl⟩
  have hfit₀ : δ⁻¹+1 < (δ₀ c e)⁻¹ := hfit.trans_le (inv_anti₀ (N c e).delta_pos hδε)
  obtain ⟨β,σ,hβ,hσ,F,hF,K,hK,hKρ,hfix,hfixi⟩ :=
    hC c e (N c e) hδε hk hcenter' hCQ hfit₀
  exact ⟨ht,hcenter,hscale,hδε,hk,a c e,β,σ,ha c e,hβ,hσ,F,hF,K,hK,hKρ,hfix,hfixi⟩

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Contract/CommonScaleHornCollarMatching.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Contract/CommonScaleHornReparametrization.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Function Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

open DifferentialGeometry.Topology.Manifold

universe u

theorem exists_common_scale_reparametrized_horn_necks_tolerance :
    ∃ eta : ℝ, 0 < eta ∧
      ∀ {D : OneStepIncoming.{u}} {ε Λ : ℝ} (P : TerminalCorePresentation D ε Λ),
        ε ≤ eta → ∀ {δ : ℝ}, 0 < δ → δ⁻¹+1 < ε⁻¹ →
        ∃ Q₀ : ℝ, 0 < Q₀ ∧ ∀ Q : ℝ, Q₀ < Q → ∀ y : Sphere 2,
          ∃ (t δ₀ : ∀ c, P.hornIndex c → ℝ) (k : ∀ c, P.hornIndex c → ℕ)
            (N : ∀ c e, NormalizedNeck D.terminal.metric (δ₀ c e) (k c e))
            (a : ∀ c, P.hornIndex c → ℝ)
            (β : ∀ c, P.hornIndex c → Sphere 2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ Sphere 2)
            (γ : ∀ c, P.hornIndex c → ℝ)
            (F : ∀ c, P.hornIndex c → NeckCylinder ≃ₘ⟮NeckCylinderModel, NeckCylinderModel⟯ NeckCylinder)
            (K : ∀ c, P.hornIndex c → Set NeckCylinder)
            (hK : ∀ c e, IsCompact (K c e))
            (hfix : ∀ c e (q : NeckCylinder), q.2 ≤ (P.hornCollar c e).radius → F c e q = q)
            (hF : ∀ c e, EqOn (F c e) id (K c e)ᶜ),
            let P' := P.reparametrizeHornsOfCompactSupport F hfix K hK hF
            P'.core = P.core ∧
            ∀ c e, 0 < t c e ∧ (N c e).center = P.horn c e (y,t c e) ∧
              (N c e).scale = Q ∧ δ₀ c e ≤ ε ∧ ⌊ε⁻¹⌋₊+1 ≤ k c e ∧
              (P.hornCollar c e).radius+δ⁻¹ < a c e ∧
              (β c e = Diffeomorph.refl (𝓡 2) (Sphere 2) ∞ ∨ β c e = sphereAntipodalDiffeomorph (n := 2)) ∧
              (γ c e = 1 ∨ γ c e = -1) ∧
              (range (fun q : HalfNeckCylinder => P'.horn c e q.val) =
                range (fun q : HalfNeckCylinder => P.horn c e q.val)) ∧
              ∀ (q : Sphere 2) (s : ℝ), |s| ≤ δ⁻¹ →
                ∃ hq : (β c e q,γ c e*s) ∈ neckBuffer (δ₀ c e),
                  P'.horn c e (q,a c e-s) = (N c e).chart ⟨(β c e q,γ c e*s),hq⟩ := by
  obtain ⟨eta,heta,hmatch⟩ := exists_common_scale_horn_collar_matching_tolerance
  refine ⟨eta,heta,?_⟩
  intro D ε Λ P hε δ hδpos hfit
  obtain ⟨Q₀,hQ₀,hQ⟩ := hmatch P hε hδpos hfit
  refine ⟨Q₀,hQ₀,?_⟩
  intro Q hQlt y
  obtain ⟨t,δ₀,k,N,hN⟩ := hQ Q hQlt y
  classical
  choose a β σ ha hβ hσ F hchart K hK hKρ hfix hfixi using fun c e => (hN c e).2.2.2.2.2
  let γ : ∀ c, P.hornIndex c → ℝ := fun c e => -(σ c e)
  have hfixed (c) (e : P.hornIndex c) (q : NeckCylinder)
      (hq : q.2 ≤ (P.hornCollar c e).radius) : F c e q = q :=
    hfix c e (fun hqK => (not_lt_of_ge hq) (hKρ c e hqK).2)
  refine ⟨t,δ₀,k,N,a,β,γ,F,K,hK,hfixed,hfix,rfl,?_⟩
  intro c e
  obtain ⟨ht,hcenter,hscale,hδε,hk,hrest⟩ := hN c e
  refine ⟨ht,hcenter,hscale,hδε,hk,ha c e,hβ c e,?_,
    P.reparametrizeHornsOfCompactSupport_range F hfixed K hK hfix c e,?_⟩
  · rcases hσ c e with h | h
    · exact Or.inr (congrArg Neg.neg h)
    · exact Or.inl (by dsimp only [γ]; rw [h]; norm_num)
  · intro q s hs
    obtain ⟨hq,hpos,heq⟩ := hchart c e q (-s) (by simpa only [abs_neg] using hs)
    have hsign : σ c e*(-s) = γ c e*s := by dsimp only [γ]; ring
    have hq' : (β c e q,γ c e*s) ∈ neckBuffer (δ₀ c e) := hsign ▸ hq
    refine ⟨hq',?_⟩
    change P.horn c e (F c e (q,a c e-s)) = _
    have hsub : (⟨(β c e q,σ c e*(-s)),hq⟩ : neckBuffer (δ₀ c e)) =
        ⟨(β c e q,γ c e*s),hq'⟩ := Subtype.ext (Prod.ext rfl hsign)
    simpa only [sub_eq_add_neg] using heq.trans (congrArg (N c e).chart hsub)

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Contract/CommonScaleHornReparametrization.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Contract/CommonScaleOrientedHornNecks.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Function Manifold
open DifferentialGeometry.Geometry.Neck DifferentialGeometry.Geometry
open DifferentialGeometry.Topology.ThreeManifold.Surgery
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

open DifferentialGeometry.Topology.Manifold

universe u

private local instance {D : OneStepIncoming.{u}} : SigmaCompactSpace D.slab.terminalRegularOpen :=
  isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen ThreeModel D.slab.terminalRegularOpen.isOpen)

private local instance {D : OneStepIncoming.{u}} {ε Λ : ℝ} (P : TerminalCorePresentation D ε Λ) :
    Finite P.HornCutIndex := by
  let : Finite P.component := P.component_finite.to_subtype
  let (c : P.component) : Finite (P.hornIndex c.val) := P.hornIndex_finite c.val
  infer_instance

private local instance : Fact (Module.finrank ℝ ThreeSpace = 3) := ⟨by simp⟩
private local instance : Fact (Module.finrank ℝ ThreeSpace = 2+1) := ⟨by simp⟩

theorem exists_common_scale_oriented_horn_necks_tolerance :
    ∃ eta : ℝ, 0 < eta ∧
      ∀ {D : OneStepIncoming.{u}} {ε Λ : ℝ} (P : TerminalCorePresentation D ε Λ),
        ε ≤ eta → ∀ {δ : ℝ} (_ : ε ≤ δ) (hδ1 : δ < 1), δ⁻¹+2 < ε⁻¹ →
        ∃ Q₀ : ℝ, 0 < Q₀ ∧ ∀ Q : ℝ, Q₀ < Q → ∀ y : Sphere 2,
          ∃ (t δ₀ : ∀ c, P.hornIndex c → ℝ) (k : ∀ c, P.hornIndex c → ℕ)
            (N : ∀ c e, NormalizedNeck D.terminal.metric (δ₀ c e) (k c e))
            (hδ : ∀ c e, δ₀ c e ≤ δ)
            (a : ∀ c, P.hornIndex c → ℝ)
            (F : ∀ c, P.hornIndex c → NeckCylinder ≃ₘ⟮NeckCylinderModel, NeckCylinderModel⟯ NeckCylinder)
            (K : ∀ c, P.hornIndex c → Set NeckCylinder)
            (hK : ∀ c e, IsCompact (K c e))
            (hfix : ∀ c e (q : NeckCylinder), q.2 ≤ (P.hornCollar c e).radius → F c e q = q)
            (hF : ∀ c e, EqOn (F c e) id (K c e)ᶜ),
            let P' := P.reparametrizeHornsOfCompactSupport F hfix K hK hF
            let N' := fun j : P'.HornCutIndex => (N j.1.val j.2).monoDelta (hδ j.1.val j.2) hδ1
            P'.core = P.core ∧
            (∀ c e, 0 < t c e ∧ (N c e).center = P.horn c e (y,t c e) ∧
              (N c e).scale = Q ∧ δ₀ c e ≤ ε ∧ ⌊ε⁻¹⌋₊+1 ≤ k c e) ∧
            ∃ (e : P'.HornCutIndex → ThreeSpace ≃ₗᵢ[ℝ] ThreeSpace)
              (he : ∀ j, sphereDiffeo (n := 2) (e j) spherePoint = (N' j).sphereMark)
              (side : P'.HornCutIndex → Bool)
              (ν : P'.HornCutIndex → Sphere 2 ≃ Sphere 2),
              let d := fun j => (N' j).rotatedDatum (e j) (he j) (side j)
              (∀ j, LinearMap.det (e j).toLinearMap = 1) ∧
              (∀ c e, δ⁻¹+1 < a c e) ∧
              (∀ j (q : bufferedCylinder δ),
                (d j).oriented.map q = P'.horn j.1.val j.2 (ν j q.val.1, a j.1.val j.2 - q.val.2)) ∧
              let f := fun j => neckAmbientMap D.slab.terminalRegularOpen (d j).oriented
              ∃ (hf : ∀ j, _root_.Topology.IsOpenEmbedding (f j))
                (hd : Pairwise fun i j => Disjoint (range (f i)) (range (f j))),
                (∀ j side, cuttingSphereComponent (fun j => (d j).precision_pos) f hf hd (j,side) ∈
                  scalarSublevelComponents D.slab.terminalRegularOpen D.terminal.metric f (P'.coreRadius^2)⁻¹ ↔
                  side = true) ∧
                MapsTo (Subtype.val : cutCore f → D.stage.Carrier)
                  (retainedCore f (scalarSublevelComponents D.slab.terminalRegularOpen D.terminal.metric f
                    (P'.coreRadius^2)⁻¹)) D.slab.terminalRegularOpen := by
  obtain ⟨eta,heta,hmatching⟩ := exists_common_scale_reparametrized_horn_necks_tolerance
  refine ⟨eta,heta,?_⟩
  intro D ε Λ P hε δ hεδ hδ1 hfit
  have hδpos : 0 < δ := P.epsilon_pos.trans_le hεδ
  let δw := (δ⁻¹+1)⁻¹
  have hδw : 0 < δw := inv_pos.mpr (by positivity)
  have hδwi : δw⁻¹ = δ⁻¹+1 := inv_inv _
  have hfitw : δw⁻¹+1 < ε⁻¹ := by rw [hδwi]; linarith
  obtain ⟨Q₀,hQ₀,hfamily⟩ := hmatching P hε hδw hfitw
  refine ⟨Q₀,hQ₀,?_⟩
  intro Q hQ y
  obtain ⟨t,δ₀,k,N,a,β,γ,F,K,hK,hfix,hF,hcore,hdata⟩ := hfamily Q hQ y
  let P' := P.reparametrizeHornsOfCompactSupport F hfix K hK hF
  let hδ : ∀ c e, δ₀ c e ≤ δ := fun c e => (hdata c e).2.2.2.1.trans hεδ
  let N' := fun j : P'.HornCutIndex => (N j.1.val j.2).monoDelta (hδ j.1.val j.2) hδ1
  have hγ (j : P'.HornCutIndex) : γ j.1.val j.2 = 1 ∨ γ j.1.val j.2 = -1 :=
    (hdata j.1.val j.2).2.2.2.2.2.2.2.1
  choose side hside using fun j : P'.HornCutIndex => NormalizedNeck.exists_side_of_axial_sign
    (γ j.1.val j.2) (sq_eq_one_iff.mpr (hγ j))
  have hrotation (j : P'.HornCutIndex) : ∃ e : ThreeSpace ≃ₗᵢ[ℝ] ThreeSpace,
      LinearMap.det e.toLinearMap = 1 ∧ sphereDiffeo (n := 2) e spherePoint = (N' j).sphereMark := by
    obtain ⟨e,hdet,he,_⟩ := (N' j).exists_rotatedDatum (side j)
    exact ⟨e,hdet,he⟩
  choose e hdet he using hrotation
  let d := fun j : P'.HornCutIndex => (N' j).rotatedDatum (e j) (he j) (side j)
  let ν := fun j : P'.HornCutIndex =>
    ((sphereDiffeo (n := 2) (e j)).toEquiv.trans (β j.1.val j.2).toEquiv.symm)
  have ham (c) (e : P'.hornIndex c) : δ⁻¹+1 < a c e := by
    have hh := (hdata c e).2.2.2.2.2.1
    rw [hδwi] at hh
    have hp := (P.hornCollar c e).radius_pos
    linarith
  have hm (j : P'.HornCutIndex) (q : bufferedCylinder δ) :
      (d j).oriented.map q = P'.horn j.1.val j.2 (ν j q.val.1, a j.1.val j.2 - q.val.2) := by
    have hwidth : |q.val.2| ≤ δw⁻¹ := by
      rw [hδwi]
      exact abs_le.mpr ⟨by linarith [q.property.1],q.property.2.le⟩
    obtain ⟨hmem,hmap⟩ := (hdata j.1.val j.2).2.2.2.2.2.2.2.2.2
      (ν j q.val.1) q.val.2 hwidth
    rw [hmap,normalizedDatum.oriented_map,NormalizedNeck.rotatedDatum_map]
    change (N j.1.val j.2).chart _ = _
    apply congrArg (N j.1.val j.2).chart
    apply Subtype.ext
    change (bufferedCylinderRotation δ (e j)
      (bufferedCylinderOrientation δ (d j).retainedSign (d j).retainedSign_sq q)).val =
      (β j.1.val j.2 (ν j q.val.1),γ j.1.val j.2*q.val.2)
    rw [bufferedCylinderRotation_apply,bufferedCylinderOrientation_apply]
    have hs : (d j).retainedSign = γ j.1.val j.2 := hside j
    rw [hs]
    exact Prod.ext ((β j.1.val j.2).apply_symm_apply _).symm rfl
  refine ⟨t,δ₀,k,N,hδ,a,F,K,hK,hfix,hF,hcore,?_,e,he,side,ν,hdet,ham,hm,?_⟩
  · intro c e
    exact ⟨(hdata c e).1,(hdata c e).2.1,(hdata c e).2.2.1,(hdata c e).2.2.2.1,(hdata c e).2.2.2.2.1⟩
  · exact P'.retained_oriented_neck_family_of_horn_matching hδpos hδ1 a ham _ _ d ν hm

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Contract/CommonScaleOrientedHornNecks.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Contract/HornMetricEvent.lean ======
section


noncomputable section
open Set Function TopologicalSpace Manifold MeasureTheory Filter
open DifferentialGeometry.Geometry.Neck DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.ThreeManifold.Surgery DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Manifold DifferentialGeometry.PDE.RicciFlow.StandardCap
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff ENNReal Topology
namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
universe u v
private instance : Fact (Module.finrank ℝ ThreeSpace = 3) := ⟨by simp⟩
private instance : Fact (Module.finrank ℝ ThreeSpace = 2 + 1) := ⟨by simp⟩
attribute [local instance] threeBallChartedSpace threeBall_isManifold
private local instance {D : OneStepIncoming.{u}} : SigmaCompactSpace D.slab.terminalRegularOpen :=
  isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen ThreeModel
      D.slab.terminalRegularOpen.isOpen)

private theorem retained_terminal_reindex
    {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [IsManifold ThreeModel ∞ M]
    {ι : Type v} {κ : Type} {δ : ι → ℝ}
    (U : Opens M) (g : SmoothRiemannianMetric ThreeModel U)
    (f : ∀ i, bufferedCylinder (δ i) → M) (e : κ ≃ ι) (K : ℝ)
    (hRet : MapsTo (Subtype.val : cutCore f → M)
      (retainedCore f (scalarSublevelComponents U g f K)) U) :
    MapsTo (Subtype.val : cutCore (fun j => f (e j)) → M)
      (retainedCore (fun j => f (e j)) (scalarSublevelComponents U g (fun j => f (e j)) K)) U := by
  intro p hp
  have hi : p.val ∈ (Subtype.val : cutCore f → M) ''
      retainedCore f (scalarSublevelComponents U g f K) := by
    rw [← retainedCore_image_reindex f e U g K]
    exact ⟨p, hp, rfl⟩
  obtain ⟨q, hq, hqp⟩ := hi
  exact hqp ▸ hRet hq

private theorem positive_side_reindex
    {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [IsManifold ThreeModel ∞ M]
    {ι : Type v} {κ : Type} {δ : ι → ℝ}
    (U : Opens M) (g : SmoothRiemannianMetric ThreeModel U)
    (f : ∀ i, bufferedCylinder (δ i) → M) (e : κ ≃ ι) (K : ℝ)
    (hδ : ∀ i, 0 < δ i) (hf : ∀ i, _root_.Topology.IsOpenEmbedding (f i))
    (hdisj : Pairwise fun i j => Disjoint (range (f i)) (range (f j)))
    (hside : ∀ i side, cuttingSphereComponent hδ f hf hdisj (i, side) ∈
      scalarSublevelComponents U g f K ↔ side = true) :
    ∀ j side, cuttingSphereComponent (fun j => hδ (e j)) (fun j => f (e j))
      (fun j => hf (e j)) (pairwise_disjoint_reindex f e hdisj) (j, side) ∈
      scalarSublevelComponents U g (fun j => f (e j)) K ↔ side = true := by
  intro j side
  exact (cuttingSphereComponent_mem_reindex f e hδ hf hdisj U g K (j, side)).trans
    (hside (e j) side)

private theorem exists_fin_chosen_data
    {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [IsManifold ThreeModel ∞ M]
    {ι : Type v} [Finite ι] {δ : ι → ℝ}
    (U : Opens M) (g : SmoothRiemannianMetric ThreeModel U)
    (f : ∀ i, bufferedCylinder (δ i) → M) (K : ℝ)
    (hδ : ∀ i, 0 < δ i) (hf : ∀ i, _root_.Topology.IsOpenEmbedding (f i))
    (hdisj : Pairwise fun i j => Disjoint (range (f i)) (range (f j)))
    (hRet : MapsTo (Subtype.val : cutCore f → M)
      (retainedCore f (scalarSublevelComponents U g f K)) U)
    (hside : ∀ i side, cuttingSphereComponent hδ f hf hdisj (i, side) ∈
      scalarSublevelComponents U g f K ↔ side = true) :
    ∃ e : Fin (Nat.card ι) ≃ ι,
      let δFin := fun j => δ (e j)
      let fFin : ∀ j, bufferedCylinder (δFin j) → M := fun j => f (e j)
      (∀ j, δFin j = δ (e j)) ∧ (∀ j, fFin j = f (e j)) ∧
      (∀ j, 0 < δFin j) ∧ (∀ j, _root_.Topology.IsOpenEmbedding (fFin j)) ∧
      Pairwise (fun j k => Disjoint (range (fFin j)) (range (fFin k))) ∧
      cutCore fFin = cutCore f ∧
      (Subtype.val : cutCore fFin → M) ''
        retainedCore fFin (scalarSublevelComponents U g fFin K) =
      (Subtype.val : cutCore f → M) ''
        retainedCore f (scalarSublevelComponents U g f K) ∧
      MapsTo (Subtype.val : cutCore fFin → M)
        (retainedCore fFin (scalarSublevelComponents U g fFin K)) U ∧
      ∀ j side, cuttingSphereComponent (fun j => hδ (e j)) fFin
        (fun j => hf (e j)) (pairwise_disjoint_reindex f e hdisj) (j, side) ∈
          scalarSublevelComponents U g fFin K ↔ side = true := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let e : Fin (Nat.card ι) ≃ ι :=
    (Fintype.equivFinOfCardEq (Fintype.card_eq_nat_card (α := ι))).symm
  refine ⟨e, ?_⟩
  dsimp only
  refine ⟨fun _ => rfl, fun _ => rfl, fun j => hδ (e j), fun j => hf (e j),
    pairwise_disjoint_reindex f e hdisj, cutCore_reindex f e,
    retainedCore_image_reindex f e U g K,
    retained_terminal_reindex U g f e K hRet, ?_⟩
  exact positive_side_reindex U g f e K hδ hf hdisj hside


private theorem exists_precision_order_compatible {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) (m : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ η ∧ ε ≤ δ ∧ ε ≤ 1 / 8646 ∧
      δ⁻¹ + 2 < ε⁻¹ ∧ m + 6 ≤ ⌊ε⁻¹⌋₊ + 1 := by
  let T := max (δ⁻¹ + 3) ((m : ℝ) + 6)
  have hT : 0 < T := lt_of_lt_of_le (by positivity : 0 < δ⁻¹ + 3) (le_max_left _ _)
  let ε := min η (min δ (min (1 / 8646) (1 / (2 * T))))
  have hε : 0 < ε := lt_min hη (lt_min hδ (lt_min (by norm_num) (by positivity)))
  have hεT : ε ≤ 1 / (2 * T) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hTi : T < ε⁻¹ := by
    rw [inv_eq_one_div]
    apply (lt_div_iff₀ hε).mpr
    have hh := mul_le_mul_of_nonneg_left hεT hT.le
    have he : T * (1 / (2 * T)) = 1 / 2 := by field_simp
    rw [he] at hh
    linarith
  refine ⟨ε, hε, min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)), ?_, ?_⟩
  · linarith [le_max_left (δ⁻¹ + 3) ((m : ℝ) + 6)]
  · have hm : ((m + 6 : ℕ) : ℝ) ≤ ε⁻¹ := by
      push_cast
      exact (le_max_right (δ⁻¹ + 3) ((m : ℝ) + 6)).trans hTi.le
    exact (Nat.le_floor hm).trans (Nat.le_succ _)

private theorem precision_order_compatible_of_le {δ η ε₀ ε : ℝ} {m : ℕ}
    (hε : 0 < ε) (hle : ε ≤ ε₀) (hη : ε₀ ≤ η) (hδ : ε₀ ≤ δ)
    (hsmall : ε₀ ≤ 1 / 8646) (hwidth : δ⁻¹ + 2 < ε₀⁻¹)
    (horder : m + 6 ≤ ⌊ε₀⁻¹⌋₊ + 1) :
    ε ≤ η ∧ ε ≤ δ ∧ ε ≤ 1 / 8646 ∧ δ⁻¹ + 2 < ε⁻¹ ∧ m + 6 ≤ ⌊ε⁻¹⌋₊ + 1 := by
  have hinv : ε₀⁻¹ ≤ ε⁻¹ := (inv_le_inv₀ (hε.trans_le hle) hε).mpr hle
  exact ⟨hle.trans hη, hle.trans hδ, hle.trans hsmall, hwidth.trans_le hinv,
    horder.trans (Nat.add_le_add_right (Nat.floor_mono hinv) 1)⟩


private theorem exists_finite_oriented_horn_neck_data_tolerance :
    ∃ eta : ℝ, 0 < eta ∧
      ∀ {D : OneStepIncoming.{u}} {ε Λ : ℝ} (P : TerminalCorePresentation D ε Λ),
        ε ≤ eta → ∀ {δ : ℝ} (_ : ε ≤ δ) (hδ1 : δ < 1), δ⁻¹ + 2 < ε⁻¹ →
        ∀ m : ℕ, m + 6 ≤ ⌊ε⁻¹⌋₊ + 1 →
        ∃ Q₀ : ℝ, 0 < Q₀ ∧ ∀ Q : ℝ, Q₀ < Q → ∀ y : Sphere 2,
          0 < Q ∧
          ∃ (F : ∀ c, P.hornIndex c →
              NeckCylinder ≃ₘ⟮NeckCylinderModel, NeckCylinderModel⟯ NeckCylinder)
            (K : ∀ c, P.hornIndex c → Set NeckCylinder)
            (hK : ∀ c e, IsCompact (K c e))
            (hfix : ∀ c e (q : NeckCylinder),
              q.2 ≤ (P.hornCollar c e).radius → F c e q = q)
            (hF : ∀ c e, EqOn (F c e) id (K c e)ᶜ),
            let P' := P.reparametrizeHornsOfCompactSupport F hfix K hK hF
            P'.core = P.core ∧
            ∃ e : Fin (Nat.card P'.HornCutIndex) ≃ P'.HornCutIndex,
              ∃ (t a : Fin (Nat.card P'.HornCutIndex) → ℝ)
                (ν : Fin (Nat.card P'.HornCutIndex) → Sphere 2 ≃ Sphere 2)
                (x₀ : Fin (Nat.card P'.HornCutIndex) → D.slab.terminalRegularOpen)
                (d : ∀ j : Fin (Nat.card P'.HornCutIndex),
                  normalizedDatum D.terminal.metric (x₀ j) δ (m + 6)),
                (∀ j, 0 < t j ∧ x₀ j = P.horn (e j).1.val (e j).2 (y, t j) ∧
                  metricScalarAt D.terminal.metric (x₀ j) = Q) ∧
                (∀ j, δ⁻¹ + 1 < a j) ∧
                (∀ j, (d j).retainedSide = true) ∧
                (∀ j (q : bufferedCylinder δ),
                  (d j).map q = P'.horn (e j).1.val (e j).2
                    (ν j q.val.1, a j - q.val.2)) ∧
                let f := fun j => neckAmbientMap D.slab.terminalRegularOpen (d j)
                ∃ (hf : ∀ j, _root_.Topology.IsOpenEmbedding (f j))
                  (hd : Pairwise fun i j => Disjoint (range (f i)) (range (f j))),
                  (∀ j, IsLocalDiffeomorph NeckCylinderModel ThreeModel ∞ (f j)) ∧
                  MapsTo (Subtype.val : cutCore f → D.stage.Carrier)
                    (retainedCore f (scalarSublevelComponents D.slab.terminalRegularOpen
                      D.terminal.metric f (P'.coreRadius ^ 2)⁻¹))
                    D.slab.terminalRegularOpen ∧
                  (∀ j side, cuttingSphereComponent (fun j => (d j).precision_pos) f hf hd
                    (j, side) ∈ scalarSublevelComponents D.slab.terminalRegularOpen
                      D.terminal.metric f (P'.coreRadius ^ 2)⁻¹ ↔ side = true) ∧
                  ∃ (δOriginal : Fin (Nat.card P'.HornCutIndex) → ℝ)
                    (kOriginal : Fin (Nat.card P'.HornCutIndex) → ℕ)
                    (NOriginal : ∀ j, NormalizedNeck D.terminal.metric
                      (δOriginal j) (kOriginal j))
                    (hδOriginal : ∀ j, δOriginal j ≤ δ)
                    (rotation : Fin (Nat.card P'.HornCutIndex) →
                      ThreeSpace ≃ₗᵢ[ℝ] ThreeSpace)
                    (hmark : ∀ j,
                      DifferentialGeometry.Geometry.sphereDiffeo (n := 2) (rotation j) spherePoint =
                      ((NOriginal j).monoDelta (hδOriginal j) hδ1).sphereMark)
                    (side : Fin (Nat.card P'.HornCutIndex) → Bool)
                    (horder : ∀ j, m + 6 ≤ kOriginal j),
                    (∀ j, (NOriginal j).center = x₀ j ∧
                      (NOriginal j).scale = Q ∧ δOriginal j ≤ ε ∧
                      ⌊ε⁻¹⌋₊ + 1 ≤ kOriginal j) ∧
                    (∀ j, LinearMap.det (rotation j).toLinearMap = 1) ∧
                    ∀ j, HEq (d j)
                      ((((NOriginal j).monoDelta (hδOriginal j) hδ1).rotatedDatum
                        (rotation j) (hmark j) (side j)).oriented.lowerOrder (horder j)) := by
  classical
  obtain ⟨eta, heta, hchoose⟩ := exists_common_scale_oriented_horn_necks_tolerance.{u}
  refine ⟨eta, heta, ?_⟩
  intro D ε Λ P hε δ hεδ hδ1 hfit m hm
  let : SigmaCompactSpace D.slab.terminalRegularOpen :=
    isSigmaCompact_iff_sigmaCompactSpace.mp
      (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen
        ThreeModel D.slab.terminalRegularOpen.isOpen)
  obtain ⟨Q₀, hQ₀, hfamily⟩ := hchoose P hε hεδ hδ1 hfit
  refine ⟨Q₀, hQ₀, ?_⟩
  intro Q hQ y
  obtain ⟨t, δ₀, k, N, hδ, a, F, K, hK, hfix, hF, hcore, hdata,
    rot, hrot, side, ν, hdet, ha, hmap, hf, hd, hside, hRet⟩ := hfamily Q hQ y
  let P' := P.reparametrizeHornsOfCompactSupport F hfix K hK hF
  let : Finite P'.component := P'.component_finite.to_subtype
  let (c : P'.component) : Finite (P'.hornIndex c.val) := P'.hornIndex_finite c.val
  let : Finite P'.HornCutIndex := inferInstance
  let Ns := fun j : P'.HornCutIndex => N j.1.val j.2
  let hm' : ∀ j : P'.HornCutIndex, m + 6 ≤ k j.1.val j.2 :=
    fun j => hm.trans (hdata j.1.val j.2).2.2.2.2
  let dHigh := fun j : P'.HornCutIndex =>
    (((Ns j).monoDelta (hδ j.1.val j.2) hδ1).rotatedDatum
      (rot j) (hrot j) (side j)).oriented
  let dLow : ∀ j : P'.HornCutIndex,
      normalizedDatum D.terminal.metric (Ns j).center δ (m + 6) :=
    fun j => (dHigh j).lowerOrder (hm' j)
  obtain ⟨hlowMap, hlowSide, hscalar, _, _, hlocal⟩ :=
    NormalizedNeck.lowerOrder_oriented_rotatedDatum_family
      D.slab.terminalRegularOpen Ns (fun j => hδ j.1.val j.2) hδ1
      rot hrot side hm' (fun j => (hdata j.1.val j.2).2.2.1)
  let fLow := fun j : P'.HornCutIndex =>
    neckAmbientMap D.slab.terminalRegularOpen (dLow j)
  have hfLow : ∀ j, _root_.Topology.IsOpenEmbedding (fLow j) := fun j => hf j
  have hdLow : Pairwise fun i j => Disjoint (range (fLow i)) (range (fLow j)) := hd
  have hRetLow : MapsTo (Subtype.val : cutCore fLow → D.stage.Carrier)
      (retainedCore fLow (scalarSublevelComponents D.slab.terminalRegularOpen
        D.terminal.metric fLow (P'.coreRadius ^ 2)⁻¹)) D.slab.terminalRegularOpen := hRet
  have hsideLow : ∀ j s, cuttingSphereComponent (fun j => (dLow j).precision_pos)
      fLow hfLow hdLow (j, s) ∈
        scalarSublevelComponents D.slab.terminalRegularOpen D.terminal.metric fLow
          (P'.coreRadius ^ 2)⁻¹ ↔ s = true := hside
  obtain ⟨e, _, _, _, hfFin, hdFin, _, _, hRetFin, hsideFin⟩ :=
    exists_fin_chosen_data D.slab.terminalRegularOpen D.terminal.metric fLow
      (P'.coreRadius ^ 2)⁻¹ (fun j => (dLow j).precision_pos) hfLow hdLow hRetLow hsideLow
  refine ⟨hQ₀.trans hQ, F, K, hK, hfix, hF, hcore, e,
    (fun j => t (e j).1.val (e j).2), (fun j => a (e j).1.val (e j).2),
    ν ∘ e, (fun j => (Ns (e j)).center), (fun j => dLow (e j)), ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    exact ⟨(hdata (e j).1.val (e j).2).1,
      (hdata (e j).1.val (e j).2).2.1, hscalar (e j)⟩
  · intro j
    exact ha (e j).1.val (e j).2
  · intro j
    exact hlowSide (e j)
  · intro j q
    change (dLow (e j)).map q = _
    calc
      (dLow (e j)).map q = (dHigh (e j)).map q := congrFun (hlowMap (e j)) q
      _ = _ := hmap (e j) q
  · refine ⟨hfFin, hdFin, ?_, hRetFin, ?_, ?_⟩
    · intro j
      exact hlocal (e j)
    · intro j s
      exact hsideFin j s
    · refine ⟨(fun j => δ₀ (e j).1.val (e j).2),
        (fun j => k (e j).1.val (e j).2), (fun j => Ns (e j)),
        (fun j => hδ (e j).1.val (e j).2), (fun j => rot (e j)),
        (fun j => hrot (e j)), (fun j => side (e j)), (fun j => hm' (e j)),
        ?_, ?_, ?_⟩
      · intro j
        exact ⟨rfl, (hdata (e j).1.val (e j).2).2.2.1,
          (hdata (e j).1.val (e j).2).2.2.2.1,
          (hdata (e j).1.val (e j).2).2.2.2.2⟩
      · intro j
        exact hdet (e j)
      · intro j
        exact HEq.rfl


theorem exists_uniform_horn_cut_metricCutCapEvent_volume_debit_with_recenter_data :
    ∃ (c : ℝ) (hc : 4 ≤ c), ∃ C : ℕ → ℝ, (∀ j, 0 < C j) ∧
      ∃ (A : ℝ) (hA : 0 < A), 2 * A < 1 / 2 ∧
      ∀ Dcap : ℝ, 0 < Dcap → ∀ m : ℕ, ∀ accuracy : ℝ, 0 < accuracy →
      ∃ δ : ℝ, 0 < δ ∧ ∃ hquarter : δ < 1 / 4, ∃ ε₀ : ℝ, 0 < ε₀ ∧
      2 * ⌊δ⁻¹⌋₊ + 4 ≤ ⌊ε₀⁻¹⌋₊ + 1 ∧
      ∀ {D : OneStepIncoming.{u}} {ε Λ : ℝ} (P : TerminalCorePresentation D ε Λ),
      ε ≤ ε₀ → ∃ Q₀ : ℝ, 0 < Q₀ ∧ ∀ Q : ℝ, Q₀ < Q → ∀ y : Sphere 2,
          ∃ (F : ∀ c, P.hornIndex c →
              NeckCylinder ≃ₘ⟮NeckCylinderModel, NeckCylinderModel⟯ NeckCylinder)
            (K : ∀ c, P.hornIndex c → Set NeckCylinder)
            (hK : ∀ c e, IsCompact (K c e))
            (hfix : ∀ c e (q : NeckCylinder),
              q.2 ≤ (P.hornCollar c e).radius → F c e q = q)
            (hF : ∀ c e, EqOn (F c e) id (K c e)ᶜ),
            let P' := P.reparametrizeHornsOfCompactSupport F hfix K hK hF
            P'.core = P.core ∧
            ∃ e : Fin (Nat.card P'.HornCutIndex) ≃ P'.HornCutIndex,
              ∃ (t a : Fin (Nat.card P'.HornCutIndex) → ℝ)
                (ν : Fin (Nat.card P'.HornCutIndex) → Sphere 2 ≃ Sphere 2)
                (x₀ : Fin (Nat.card P'.HornCutIndex) → D.slab.terminalRegularOpen)
                (d : ∀ j : Fin (Nat.card P'.HornCutIndex),
                  normalizedDatum D.terminal.metric (x₀ j) δ (m + 6)),
                (∀ j, 0 < t j ∧ x₀ j = P.horn (e j).1.val (e j).2 (y, t j) ∧
                  metricScalarAt D.terminal.metric (x₀ j) = Q) ∧
                (∀ j, δ⁻¹ + 1 < a j) ∧
                (∀ j, (d j).retainedSide = true) ∧
                (∀ j (q : bufferedCylinder δ),
                  (d j).map q = P'.horn (e j).1.val (e j).2
                    (ν j q.val.1, a j - q.val.2)) ∧
                let f := fun j => neckAmbientMap D.slab.terminalRegularOpen (d j)
                ∃ (hf : ∀ j, _root_.Topology.IsOpenEmbedding (f j))
                  (hd : Pairwise fun i j => Disjoint (range (f i)) (range (f j))),
                  ∃ hlocal : ∀ j, IsLocalDiffeomorph NeckCylinderModel ThreeModel ∞ (f j),
                  ∃ hRet : MapsTo (Subtype.val : cutCore f → D.stage.Carrier)
                    (retainedCore f (scalarSublevelComponents D.slab.terminalRegularOpen
                      D.terminal.metric f (P'.coreRadius ^ 2)⁻¹))
                    D.slab.terminalRegularOpen,
                  (∀ j side, cuttingSphereComponent (fun j => (d j).precision_pos) f hf hd
                    (j, side) ∈ scalarSublevelComponents D.slab.terminalRegularOpen
                      D.terminal.metric f (P'.coreRadius ^ 2)⁻¹ ↔ side = true) ∧
                  (∃ (δOriginal : Fin (Nat.card P'.HornCutIndex) → ℝ)
                    (kOriginal : Fin (Nat.card P'.HornCutIndex) → ℕ)
                    (NOriginal : ∀ j, NormalizedNeck D.terminal.metric
                      (δOriginal j) (kOriginal j))
                    (hδOriginal : ∀ j, δOriginal j ≤ δ)
                    (rotation : Fin (Nat.card P'.HornCutIndex) →
                      ThreeSpace ≃ₗᵢ[ℝ] ThreeSpace)
                    (hmark : ∀ j,
                      DifferentialGeometry.Geometry.sphereDiffeo (n := 2) (rotation j) spherePoint =
                      ((NOriginal j).monoDelta (hδOriginal j)
                        (hquarter.trans (by norm_num))).sphereMark)
                    (side : Fin (Nat.card P'.HornCutIndex) → Bool)
                    (horder : ∀ j, m + 6 ≤ kOriginal j),
                    (∀ j, (NOriginal j).center = x₀ j ∧
                      (NOriginal j).scale = Q ∧ δOriginal j ≤ ε ∧
                      ⌊ε⁻¹⌋₊ + 1 ≤ kOriginal j) ∧
                    (∀ j, LinearMap.det (rotation j).toLinearMap = 1) ∧
                    ∀ j, HEq (d j)
                      ((((NOriginal j).monoDelta (hδOriginal j)
                        (hquarter.trans (by norm_num))).rotatedDatum
                        (rotation j) (hmark j) (side j)).oriented.lowerOrder (horder j))) ∧
                  let R := scalarSublevelComponents D.slab.terminalRegularOpen
                    D.terminal.metric f (P'.coreRadius ^ 2)⁻¹
      let hnontrivial :=
        D.slab.nonempty_cut_or_discardedCore_of_singularEndpoint D.singular f R hRet
      let Bidx := {b : Fin (Nat.card P'.HornCutIndex) × Bool //
        cuttingSphereComponent (fun j => (d j).precision_pos) f hf hd b ∈ R}
      let Qcap := FiniteCapQuotient transitionEnd_pos (fun j => (d j).precision_pos)
        f (fun i => (hf i).injective) hd
      letI : SecondCountableTopology D.stage.Carrier :=
        ChartedSpace.secondCountable_of_sigmaCompact ThreeSpace D.stage.Carrier
      letI : SigmaCompactSpace D.slab.terminalRegularOpen := isSigmaCompact_iff_sigmaCompactSpace.mp
        (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen ThreeModel
      D.slab.terminalRegularOpen.isOpen)
      letI : LocallyPathConnectedSpace D.stage.Carrier :=
        originalModel_locallyPathConnected ThreeModel finrank_threeSpace_eq_three
      let Ret := finiteCapRetained transitionEnd_pos (fun j => (d j).precision_pos) f hf hd R
      let Disc := finiteCapDiscarded transitionEnd_pos (fun j => (d j).precision_pos) f hf hd R
      letI : ChartedSpace ThreeSpace Qcap :=
        finiteCapChartedSpace ThreeModel finrank_threeSpace_eq_three transitionEnd_pos
          (fun j => (d j).precision_pos) f hf hd
      letI : IsManifold ThreeModel ∞ Qcap :=
        finiteCapQuotient_isManifold finrank_threeSpace_eq_three transitionEnd_pos
          (fun j => (d j).precision_pos) f hf hd hlocal
      letI : T2Space Qcap := finiteCapQuotient_t2Space transitionEnd_pos
        (fun j => (d j).precision_pos) f hf hd
      letI : CompactSpace Qcap := finiteCapQuotient_compactSpace transitionEnd_pos
        (fun j => (d j).precision_pos) f hf hd
      letI : CompactSpace Ret :=
        (finiteCapRetained_discarded_compactSpace transitionEnd_pos
          (fun j => (d j).precision_pos) f hf hd R).1
      letI : CompactSpace Disc :=
        (finiteCapRetained_discarded_compactSpace transitionEnd_pos
          (fun j => (d j).precision_pos) f hf hd R).2
      ∃ (oQ : SmoothOrientation ThreeModel Qcap) (oRet : SmoothOrientation ThreeModel Ret)
        (oDisc : SmoothOrientation ThreeModel Disc)
        (rotationCap : (Fin (Nat.card P'.HornCutIndex) × Bool) → ThreeSpace ≃ₗᵢ[ℝ] ThreeSpace)
        (B : (Fin (Nat.card P'.HornCutIndex) × Bool) → ThreeBall ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ ThreeBall)
        (aCap : (Fin (Nat.card P'.HornCutIndex) × Bool) → Sphere 2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ Sphere 2)
        (hboundary : ∀ b y, B b (sphereToThreeBall y) = sphereToThreeBall (aCap b y)),
        (∀ b, rotationCap b = LinearIsometryEquiv.refl ℝ ThreeSpace ∨
          rotationCap b = LinearIsometryEquiv.neg ℝ) ∧
        (∀ b x, (B b x : ThreeSpace) = rotationCap b x) ∧
      ∃ E : MetricCutCapEvent D.stage
        (OrientedThreeStage.ofSmoothOrientation Ret oRet) D.startTime D.endTime,
        E.discarded = OrientedThreeStage.ofSmoothOrientation Disc oDisc ∧
        E.capped = OrientedThreeStage.ofSmoothOrientation Qcap oQ ∧
        HEq E.transition.trace
          ((CutCapTopology.ofBufferedFiniteCaps transitionEnd_pos (fun j => (d j).precision_pos)
            (fun i => (d i).precision_lt_one) f hf hd R hnontrivial).reparametrizeCaps
              (fun b => (B b).toHomeomorph) (fun b => (aCap b).toHomeomorph) hboundary) ∧
        E.transition.trace.tubes = TubeSystem.ofBufferedCharts (fun j => (d j).precision_pos)
          (fun i => (d i).precision_lt_one) f hf hd ∧
        E.incoming = D.slab ∧ HEq E.terminal D.terminal ∧
        E.old = E.transition.trace.retainedCore ∧ E.transition.boundaryFrameReversing ∧
        (∀ a : ℝ, 0 < a →
          (∀ x : E.incoming.terminalRegularOpen, InFixedHamiltonIveyRegion E.terminal.metric a x) →
          ∀ x : Ret, InFixedHamiltonIveyRegion E.outputMetric a x) ∧
        (∀ L₀ : ℝ, L₀ ≤ 0 →
          (∀ x : E.incoming.terminalRegularOpen, L₀ ≤ metricScalarAt E.terminal.metric x) →
          ∀ x : Ret, L₀ ≤ metricScalarAt E.outputMetric x) ∧
        (∃ Kvol : Set D.slab.terminalRegularOpen, IsCompact Kvol ∧
          riemannianVolumeMeasure ThreeModel
            (OrientedThreeStage.ofSmoothOrientation Ret oRet).Carrier
            E.outputMetric univ + ENNReal.ofReal
              ((Nat.card E.transition.trace.tubes.Index : ℝ) * Q ^ (-3 / 2 : ℝ)) ≤
          riemannianVolumeMeasure ThreeModel D.slab.terminalRegularOpen D.terminal.metric Kvol) ∧
      ∃ hrec : ∀ _ : Bidx, (c * δ)⁻¹ + 1 ≤ (δ)⁻¹,
      ∃ dCap : ∀ b : Bidx, normalizedDatum D.terminal.metric
        ((d b.val.1).offsetPoint (cuttingSign_sq b.val.2)) (c * δ) (m + 4),
      ∃ hmap : ∀ b : Bidx, (dCap b).map =
        (d b.val.1).recenteringMap (cuttingSign_sq b.val.2) (hrec b),
      ∃ hside : ∀ b : Bidx, (dCap b).retainedSide = true,
      ∃ w : ∀ b : Bidx, CanonicalStaticInsertionWitness (dCap b) A hA Dcap m accuracy,
        E.outputMetric = finiteFullPreparedMetric ThreeModel
          (fun j => (d j).precision_pos) f hf hd hlocal
          D.slab.terminalRegularOpen D.terminal.metric R hRet c hc x₀ (fun _ => m + 6) d
          (fun _ => rfl) hrec dCap hmap hside w ∧
        (∀ b : Bidx, |metricScalarAt D.terminal.metric
          ((d b.val.1).offsetPoint (cuttingSign_sq b.val.2)) /
            metricScalarAt D.terminal.metric (x₀ b.val.1) - 1| ≤ c * δ) ∧
        (∀ b : Bidx, StaticInsertionAdditionalProperties C (w b)) ∧
        ∀ q ∈ E.capRegion, Q / 4 ≤ metricScalarAt E.outputMetric q := by
  classical
  choose c hc C hC A hA hsmall hfactory using
    exists_uniform_metricCutCapEvent_volume_debit_with_recenter_data.{u}
  choose δcap hδcap hcapHalf hcapScalar using
    exists_metricCutCapEvent_capRegion_scalar_lower A hA
  choose eta heta hchoose using exists_finite_oriented_horn_neck_data_tolerance.{u}
  apply Exists.intro c
  apply Exists.intro hc
  apply Exists.intro C
  apply And.intro hC
  apply Exists.intro A
  apply Exists.intro hA
  apply And.intro hsmall.1
  intro Dcap hDcap m accuracy haccuracy
  have choice := hfactory Dcap hDcap m accuracy haccuracy δcap hδcap
  let δ : ℝ := Classical.choose choice
  have hδ := (Classical.choose_spec choice).1
  have hquarter := (Classical.choose_spec choice).2.1
  choose εbase hεbase hεeta hεδ hεsmall hwidth horder using
    exists_precision_order_compatible hδ heta m
  let ε₀ := min εbase (((2 * ⌊δ⁻¹⌋₊ + 4 : ℕ) : ℝ))⁻¹
  have hε₀ : 0 < ε₀ := lt_min hεbase (by positivity)
  have hεorder : 2 * ⌊δ⁻¹⌋₊ + 4 ≤ ⌊ε₀⁻¹⌋₊ + 1 := by
    have hle : ((2 * ⌊δ⁻¹⌋₊ + 4 : ℕ) : ℝ) ≤ ε₀⁻¹ := by
      simpa only [inv_inv] using inv_anti₀ hε₀ (min_le_right εbase
        (((2 * ⌊δ⁻¹⌋₊ + 4 : ℕ) : ℝ))⁻¹)
    exact (Nat.le_floor hle).trans (Nat.le_succ _)
  apply Exists.intro δ
  apply And.intro hδ
  apply Exists.intro hquarter
  apply Exists.intro ε₀
  apply And.intro hε₀
  apply And.intro hεorder
  intro D ε Λ P hε
  have hcompat := precision_order_compatible_of_le P.epsilon_pos
    (hε.trans (min_le_left _ _)) hεeta hεδ hεsmall hwidth horder
  have choiceQ := hchoose P hcompat.1 hcompat.2.1 (hquarter.trans (by norm_num))
    hcompat.2.2.2.1 m hcompat.2.2.2.2
  let Q₀ : ℝ := Classical.choose choiceQ
  have hQ₀ := (Classical.choose_spec choiceQ).1
  apply Exists.intro Q₀
  apply And.intro hQ₀
  intro Q hQ y
  choose hQpos F K hK hfix hF hcore e t a ν x₀ d hcenter ha hside hmap hf hd hlocal hRet
    hfaces horiginal using
    (Classical.choose_spec choiceQ).2 Q hQ y
  let P' := P.reparametrizeHornsOfCompactSupport F hfix K hK hF
  let f := fun j => neckAmbientMap D.slab.terminalRegularOpen (d j)
  let R := scalarSublevelComponents D.slab.terminalRegularOpen D.terminal.metric f
    (P'.coreRadius ^ 2)⁻¹
  have hone (j) : cuttingSphereComponent (fun j => (d j).precision_pos) f hf hd (j,true) ∈ R ∧
      cuttingSphereComponent (fun j => (d j).precision_pos) f hf hd (j,false) ∉ R := by
    exact ⟨(hfaces j true).mpr rfl,fun h => Bool.false_ne_true ((hfaces j false).mp h)⟩
  have hevent := (Classical.choose_spec choice).2.2 D.slab D.terminal (fun _ => δ)
    (fun j => (d j).precision_pos)
    (fun _ => le_rfl) x₀ d f hf hd hlocal (fun _ => rfl) R hRet D.singular hone
    Q hQpos (fun j => (hcenter j).2.2)
  let hnontrivial := D.slab.nonempty_cut_or_discardedCore_of_singularEndpoint D.singular f R hRet
  let Bidx := {b : Fin (Nat.card P'.HornCutIndex) × Bool //
    cuttingSphereComponent (fun j => (d j).precision_pos) f hf hd b ∈ R}
  let Qcap := FiniteCapQuotient transitionEnd_pos (fun j => (d j).precision_pos)
    f (fun j => (hf j).injective) hd
  let : LocallyPathConnectedSpace D.stage.Carrier :=
    originalModel_locallyPathConnected ThreeModel finrank_threeSpace_eq_three
  let Ret := finiteCapRetained transitionEnd_pos (fun j => (d j).precision_pos) f hf hd R
  let Disc := finiteCapDiscarded transitionEnd_pos (fun j => (d j).precision_pos) f hf hd R
  let : ChartedSpace ThreeSpace Qcap := finiteCapChartedSpace ThreeModel
    finrank_threeSpace_eq_three transitionEnd_pos (fun j => (d j).precision_pos) f hf hd
  let : IsManifold ThreeModel ∞ Qcap := finiteCapQuotient_isManifold
    finrank_threeSpace_eq_three transitionEnd_pos (fun j => (d j).precision_pos) f hf hd hlocal
  let : T2Space Qcap := finiteCapQuotient_t2Space transitionEnd_pos
    (fun j => (d j).precision_pos) f hf hd
  let : CompactSpace Qcap := finiteCapQuotient_compactSpace transitionEnd_pos
    (fun j => (d j).precision_pos) f hf hd
  let : CompactSpace Ret := (finiteCapRetained_discarded_compactSpace transitionEnd_pos
    (fun j => (d j).precision_pos) f hf hd R).1
  let : CompactSpace Disc := (finiteCapRetained_discarded_compactSpace transitionEnd_pos
    (fun j => (d j).precision_pos) f hf hd R).2
  choose oQ oRet oDisc rotationCap B aCap hboundary hchoice hB E hDisc hCap htrace htubes hG hL hOld hBoundary
    hpin hfloor hvol hrec dCap hcapMap hcapSide w hOutput hratio hw hcapPrecision hlow using hevent
  have hcapMake := hcapScalar (fun j => (d j).precision_pos) (fun j => (d j).precision_lt_one)
    f hf hd hlocal R hnontrivial
    (t₀ := D.startTime) (t₁ := D.endTime) (D := Dcap) (ε := accuracy) (m := m)
  have hbound := hcapMake oQ oRet oDisc E (fun b => (B b).toHomeomorph)
    (fun b => (aCap b).toHomeomorph) hboundary hDisc hCap htrace
    D.slab.terminalRegularOpen D.terminal.metric hRet c hc x₀ (fun _ => m + 6) d
    (fun _ => rfl) (fun _ => m + 4) hrec dCap hcapMap hcapSide w
    hcapPrecision (fun _ => by omega) (Q / 2) hlow hOutput
  have hbound' : ∀ q ∈ E.capRegion, Q / 4 ≤ metricScalarAt E.outputMetric q := by
    intro q hq
    convert hbound q hq using 1
    ring
  refine ⟨F,K,hK,hfix,hF,hcore,e,t,a,ν,x₀,d,hcenter,ha,hside,hmap,
    hf,hd,hlocal,hRet,hfaces,horiginal,?_⟩
  exact ⟨oQ,oRet,oDisc,rotationCap,B,aCap,hboundary,hchoice,hB,E,hDisc,hCap,htrace,htubes,hG,hL,hOld,hBoundary,
    hpin,hfloor,hvol,hrec,dCap,hcapMap,hcapSide,w,hOutput,hratio,hw,hbound'⟩


theorem exists_uniform_horn_cut_metricCutCapEvent_volume_debit_cap_scalar_lower :
    ∃ (c : ℝ) (hc : 4 ≤ c), ∃ C : ℕ → ℝ, (∀ j, 0 < C j) ∧
      ∃ (A : ℝ) (hA : 0 < A), 2 * A < 1 / 2 ∧
      ∀ Dcap : ℝ, 0 < Dcap → ∀ m : ℕ, ∀ accuracy : ℝ, 0 < accuracy →
      ∃ δ : ℝ, 0 < δ ∧ ∃ hquarter : δ < 1 / 4, ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ {D : OneStepIncoming.{u}} {ε Λ : ℝ} (P : TerminalCorePresentation D ε Λ),
      ε ≤ ε₀ → ∃ Q₀ : ℝ, 0 < Q₀ ∧ ∀ Q : ℝ, Q₀ < Q → ∀ y : Sphere 2,
          ∃ (F : ∀ c, P.hornIndex c →
              NeckCylinder ≃ₘ⟮NeckCylinderModel, NeckCylinderModel⟯ NeckCylinder)
            (K : ∀ c, P.hornIndex c → Set NeckCylinder)
            (hK : ∀ c e, IsCompact (K c e))
            (hfix : ∀ c e (q : NeckCylinder),
              q.2 ≤ (P.hornCollar c e).radius → F c e q = q)
            (hF : ∀ c e, EqOn (F c e) id (K c e)ᶜ),
            let P' := P.reparametrizeHornsOfCompactSupport F hfix K hK hF
            P'.core = P.core ∧
            ∃ e : Fin (Nat.card P'.HornCutIndex) ≃ P'.HornCutIndex,
              ∃ (t a : Fin (Nat.card P'.HornCutIndex) → ℝ)
                (ν : Fin (Nat.card P'.HornCutIndex) → Sphere 2 ≃ Sphere 2)
                (x₀ : Fin (Nat.card P'.HornCutIndex) → D.slab.terminalRegularOpen)
                (d : ∀ j : Fin (Nat.card P'.HornCutIndex),
                  normalizedDatum D.terminal.metric (x₀ j) δ (m + 6)),
                (∀ j, 0 < t j ∧ x₀ j = P.horn (e j).1.val (e j).2 (y, t j) ∧
                  metricScalarAt D.terminal.metric (x₀ j) = Q) ∧
                (∀ j, δ⁻¹ + 1 < a j) ∧
                (∀ j, (d j).retainedSide = true) ∧
                (∀ j (q : bufferedCylinder δ),
                  (d j).map q = P'.horn (e j).1.val (e j).2
                    (ν j q.val.1, a j - q.val.2)) ∧
                let f := fun j => neckAmbientMap D.slab.terminalRegularOpen (d j)
                ∃ (hf : ∀ j, _root_.Topology.IsOpenEmbedding (f j))
                  (hd : Pairwise fun i j => Disjoint (range (f i)) (range (f j))),
                  ∃ hlocal : ∀ j, IsLocalDiffeomorph NeckCylinderModel ThreeModel ∞ (f j),
                  ∃ hRet : MapsTo (Subtype.val : cutCore f → D.stage.Carrier)
                    (retainedCore f (scalarSublevelComponents D.slab.terminalRegularOpen
                      D.terminal.metric f (P'.coreRadius ^ 2)⁻¹))
                    D.slab.terminalRegularOpen,
                  (∀ j side, cuttingSphereComponent (fun j => (d j).precision_pos) f hf hd
                    (j, side) ∈ scalarSublevelComponents D.slab.terminalRegularOpen
                      D.terminal.metric f (P'.coreRadius ^ 2)⁻¹ ↔ side = true) ∧
                  (∃ (δOriginal : Fin (Nat.card P'.HornCutIndex) → ℝ)
                    (kOriginal : Fin (Nat.card P'.HornCutIndex) → ℕ)
                    (NOriginal : ∀ j, NormalizedNeck D.terminal.metric
                      (δOriginal j) (kOriginal j))
                    (hδOriginal : ∀ j, δOriginal j ≤ δ)
                    (rotation : Fin (Nat.card P'.HornCutIndex) →
                      ThreeSpace ≃ₗᵢ[ℝ] ThreeSpace)
                    (hmark : ∀ j,
                      DifferentialGeometry.Geometry.sphereDiffeo (n := 2) (rotation j) spherePoint =
                      ((NOriginal j).monoDelta (hδOriginal j)
                        (hquarter.trans (by norm_num))).sphereMark)
                    (side : Fin (Nat.card P'.HornCutIndex) → Bool)
                    (horder : ∀ j, m + 6 ≤ kOriginal j),
                    (∀ j, (NOriginal j).center = x₀ j ∧
                      (NOriginal j).scale = Q ∧ δOriginal j ≤ ε ∧
                      ⌊ε⁻¹⌋₊ + 1 ≤ kOriginal j) ∧
                    (∀ j, LinearMap.det (rotation j).toLinearMap = 1) ∧
                    ∀ j, HEq (d j)
                      ((((NOriginal j).monoDelta (hδOriginal j)
                        (hquarter.trans (by norm_num))).rotatedDatum
                        (rotation j) (hmark j) (side j)).oriented.lowerOrder (horder j))) ∧
                  let R := scalarSublevelComponents D.slab.terminalRegularOpen
                    D.terminal.metric f (P'.coreRadius ^ 2)⁻¹
      let hnontrivial :=
        D.slab.nonempty_cut_or_discardedCore_of_singularEndpoint D.singular f R hRet
      let Bidx := {b : Fin (Nat.card P'.HornCutIndex) × Bool //
        cuttingSphereComponent (fun j => (d j).precision_pos) f hf hd b ∈ R}
      let Qcap := FiniteCapQuotient transitionEnd_pos (fun j => (d j).precision_pos)
        f (fun i => (hf i).injective) hd
      letI : SecondCountableTopology D.stage.Carrier :=
        ChartedSpace.secondCountable_of_sigmaCompact ThreeSpace D.stage.Carrier
      letI : SigmaCompactSpace D.slab.terminalRegularOpen := isSigmaCompact_iff_sigmaCompactSpace.mp
        (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen ThreeModel
      D.slab.terminalRegularOpen.isOpen)
      letI : LocallyPathConnectedSpace D.stage.Carrier :=
        originalModel_locallyPathConnected ThreeModel finrank_threeSpace_eq_three
      let Ret := finiteCapRetained transitionEnd_pos (fun j => (d j).precision_pos) f hf hd R
      let Disc := finiteCapDiscarded transitionEnd_pos (fun j => (d j).precision_pos) f hf hd R
      letI : ChartedSpace ThreeSpace Qcap :=
        finiteCapChartedSpace ThreeModel finrank_threeSpace_eq_three transitionEnd_pos
          (fun j => (d j).precision_pos) f hf hd
      letI : IsManifold ThreeModel ∞ Qcap :=
        finiteCapQuotient_isManifold finrank_threeSpace_eq_three transitionEnd_pos
          (fun j => (d j).precision_pos) f hf hd hlocal
      letI : T2Space Qcap := finiteCapQuotient_t2Space transitionEnd_pos
        (fun j => (d j).precision_pos) f hf hd
      letI : CompactSpace Qcap := finiteCapQuotient_compactSpace transitionEnd_pos
        (fun j => (d j).precision_pos) f hf hd
      letI : CompactSpace Ret :=
        (finiteCapRetained_discarded_compactSpace transitionEnd_pos
          (fun j => (d j).precision_pos) f hf hd R).1
      letI : CompactSpace Disc :=
        (finiteCapRetained_discarded_compactSpace transitionEnd_pos
          (fun j => (d j).precision_pos) f hf hd R).2
      ∃ (oQ : SmoothOrientation ThreeModel Qcap) (oRet : SmoothOrientation ThreeModel Ret)
        (oDisc : SmoothOrientation ThreeModel Disc)
        (B : (Fin (Nat.card P'.HornCutIndex) × Bool) → ThreeBall ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ ThreeBall)
        (aCap : (Fin (Nat.card P'.HornCutIndex) × Bool) → Sphere 2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ Sphere 2)
        (hboundary : ∀ b y, B b (sphereToThreeBall y) = sphereToThreeBall (aCap b y)),
      ∃ E : MetricCutCapEvent D.stage
        (OrientedThreeStage.ofSmoothOrientation Ret oRet) D.startTime D.endTime,
        E.discarded = OrientedThreeStage.ofSmoothOrientation Disc oDisc ∧
        E.capped = OrientedThreeStage.ofSmoothOrientation Qcap oQ ∧
        HEq E.transition.trace
          ((CutCapTopology.ofBufferedFiniteCaps transitionEnd_pos (fun j => (d j).precision_pos)
            (fun i => (d i).precision_lt_one) f hf hd R hnontrivial).reparametrizeCaps
              (fun b => (B b).toHomeomorph) (fun b => (aCap b).toHomeomorph) hboundary) ∧
        E.transition.trace.tubes = TubeSystem.ofBufferedCharts (fun j => (d j).precision_pos)
          (fun i => (d i).precision_lt_one) f hf hd ∧
        E.incoming = D.slab ∧ HEq E.terminal D.terminal ∧
        E.old = E.transition.trace.retainedCore ∧ E.transition.boundaryFrameReversing ∧
        (∀ a : ℝ, 0 < a →
          (∀ x : E.incoming.terminalRegularOpen, InFixedHamiltonIveyRegion E.terminal.metric a x) →
          ∀ x : Ret, InFixedHamiltonIveyRegion E.outputMetric a x) ∧
        (∀ L₀ : ℝ, L₀ ≤ 0 →
          (∀ x : E.incoming.terminalRegularOpen, L₀ ≤ metricScalarAt E.terminal.metric x) →
          ∀ x : Ret, L₀ ≤ metricScalarAt E.outputMetric x) ∧
        (∃ Kvol : Set D.slab.terminalRegularOpen, IsCompact Kvol ∧
          riemannianVolumeMeasure ThreeModel
            (OrientedThreeStage.ofSmoothOrientation Ret oRet).Carrier
            E.outputMetric univ + ENNReal.ofReal
              ((Nat.card E.transition.trace.tubes.Index : ℝ) * Q ^ (-3 / 2 : ℝ)) ≤
          riemannianVolumeMeasure ThreeModel D.slab.terminalRegularOpen D.terminal.metric Kvol) ∧
      ∃ hrec : ∀ _ : Bidx, (c * δ)⁻¹ + 1 ≤ (δ)⁻¹,
      ∃ dCap : ∀ b : Bidx, normalizedDatum D.terminal.metric
        ((d b.val.1).offsetPoint (cuttingSign_sq b.val.2)) (c * δ) (m + 4),
      ∃ hmap : ∀ b : Bidx, (dCap b).map =
        (d b.val.1).recenteringMap (cuttingSign_sq b.val.2) (hrec b),
      ∃ hside : ∀ b : Bidx, (dCap b).retainedSide = true,
      ∃ w : ∀ b : Bidx, CanonicalStaticInsertionWitness (dCap b) A hA Dcap m accuracy,
        E.outputMetric = finiteFullPreparedMetric ThreeModel
          (fun j => (d j).precision_pos) f hf hd hlocal
          D.slab.terminalRegularOpen D.terminal.metric R hRet c hc x₀ (fun _ => m + 6) d
          (fun _ => rfl) hrec dCap hmap hside w ∧
        (∀ b : Bidx, StaticInsertionAdditionalProperties C (w b)) ∧
        ∀ q ∈ E.capRegion, Q / 4 ≤ metricScalarAt E.outputMetric q := by
  classical
  choose c hc C hC A hA hsmall hfamily using
    exists_uniform_horn_cut_metricCutCapEvent_volume_debit_with_recenter_data.{u}
  refine ⟨c, hc, C, hC, A, hA, hsmall, ?_⟩
  intro Dcap hDcap m accuracy haccuracy
  choose δ hδ hquarter ε₀ hε₀ hεorder hmake using hfamily Dcap hDcap m accuracy haccuracy
  refine ⟨δ, hδ, hquarter, ε₀, hε₀, ?_⟩
  intro D ε Λ P hε
  choose Q₀ hQ₀ hmakeQ using hmake P hε
  refine ⟨Q₀, hQ₀, ?_⟩
  intro Q hQ y
  choose F K hK hfix hF hcore e t a ν x₀ d hcenter ha hside hmap hf hd hlocal hRet
    hfaces horiginal oQ oRet oDisc rotationCap B aCap hboundary hchoice hB E
    hDisc hCap htrace htubes hG hL hOld hBoundary hpin hfloor hvol hrec dCap
    hcapMap hcapSide w hOutput hratio hw hbound using hmakeQ Q hQ y
  exact ⟨F, K, hK, hfix, hF, hcore, e, t, a, ν, x₀, d, hcenter, ha, hside, hmap,
    hf, hd, hlocal, hRet, hfaces, horiginal, oQ, oRet, oDisc, B, aCap, hboundary,
    E, hDisc, hCap, htrace, htubes, hG, hL, hOld, hBoundary, hpin, hfloor, hvol,
    hrec, dCap, hcapMap, hcapSide, w, hOutput, hw, hbound⟩

theorem exists_uniform_horn_cut_metricCutCapEvent_volume_debit_with_neck :
    ∃ (c : ℝ) (hc : 4 ≤ c), ∃ C : ℕ → ℝ, (∀ j, 0 < C j) ∧
      ∃ (A : ℝ) (hA : 0 < A), 2 * A < 1 / 2 ∧
      ∀ Dcap : ℝ, 0 < Dcap → ∀ m : ℕ, ∀ accuracy : ℝ, 0 < accuracy →
      ∃ δ : ℝ, 0 < δ ∧ ∃ hquarter : δ < 1 / 4, ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ {D : OneStepIncoming.{u}} {ε Λ : ℝ} (P : TerminalCorePresentation D ε Λ),
      ε ≤ ε₀ → ∃ Q₀ : ℝ, 0 < Q₀ ∧ ∀ Q : ℝ, Q₀ < Q → ∀ y : Sphere 2,
          ∃ (F : ∀ c, P.hornIndex c →
              NeckCylinder ≃ₘ⟮NeckCylinderModel, NeckCylinderModel⟯ NeckCylinder)
            (K : ∀ c, P.hornIndex c → Set NeckCylinder)
            (hK : ∀ c e, IsCompact (K c e))
            (hfix : ∀ c e (q : NeckCylinder),
              q.2 ≤ (P.hornCollar c e).radius → F c e q = q)
            (hF : ∀ c e, EqOn (F c e) id (K c e)ᶜ),
            let P' := P.reparametrizeHornsOfCompactSupport F hfix K hK hF
            P'.core = P.core ∧
            ∃ e : Fin (Nat.card P'.HornCutIndex) ≃ P'.HornCutIndex,
              ∃ (t a : Fin (Nat.card P'.HornCutIndex) → ℝ)
                (ν : Fin (Nat.card P'.HornCutIndex) → Sphere 2 ≃ Sphere 2)
                (x₀ : Fin (Nat.card P'.HornCutIndex) → D.slab.terminalRegularOpen)
                (d : ∀ j : Fin (Nat.card P'.HornCutIndex),
                  normalizedDatum D.terminal.metric (x₀ j) δ (m + 6)),
                (∀ j, 0 < t j ∧ x₀ j = P.horn (e j).1.val (e j).2 (y, t j) ∧
                  metricScalarAt D.terminal.metric (x₀ j) = Q) ∧
                (∀ j, δ⁻¹ + 1 < a j) ∧
                (∀ j, (d j).retainedSide = true) ∧
                (∀ j (q : bufferedCylinder δ),
                  (d j).map q = P'.horn (e j).1.val (e j).2
                    (ν j q.val.1, a j - q.val.2)) ∧
                let f := fun j => neckAmbientMap D.slab.terminalRegularOpen (d j)
                ∃ (hf : ∀ j, _root_.Topology.IsOpenEmbedding (f j))
                  (hd : Pairwise fun i j => Disjoint (range (f i)) (range (f j))),
                  ∃ hlocal : ∀ j, IsLocalDiffeomorph NeckCylinderModel ThreeModel ∞ (f j),
                  ∃ hRet : MapsTo (Subtype.val : cutCore f → D.stage.Carrier)
                    (retainedCore f (scalarSublevelComponents D.slab.terminalRegularOpen
                      D.terminal.metric f (P'.coreRadius ^ 2)⁻¹))
                    D.slab.terminalRegularOpen,
                  (∀ j side, cuttingSphereComponent (fun j => (d j).precision_pos) f hf hd
                    (j, side) ∈ scalarSublevelComponents D.slab.terminalRegularOpen
                      D.terminal.metric f (P'.coreRadius ^ 2)⁻¹ ↔ side = true) ∧
                  (∃ (δOriginal : Fin (Nat.card P'.HornCutIndex) → ℝ)
                    (kOriginal : Fin (Nat.card P'.HornCutIndex) → ℕ)
                    (NOriginal : ∀ j, NormalizedNeck D.terminal.metric
                      (δOriginal j) (kOriginal j))
                    (hδOriginal : ∀ j, δOriginal j ≤ δ)
                    (rotation : Fin (Nat.card P'.HornCutIndex) →
                      ThreeSpace ≃ₗᵢ[ℝ] ThreeSpace)
                    (hmark : ∀ j, DifferentialGeometry.Geometry.sphereDiffeo (n := 2) (rotation
                      j) spherePoint =
                      ((NOriginal j).monoDelta (hδOriginal j) (hquarter.trans (by
                        norm_num))).sphereMark)
                    (side : Fin (Nat.card P'.HornCutIndex) → Bool)
                    (horder : ∀ j, m + 6 ≤ kOriginal j),
                    (∀ j, (NOriginal j).center = x₀ j ∧
                      (NOriginal j).scale = Q ∧ δOriginal j ≤ ε ∧
                      ⌊ε⁻¹⌋₊ + 1 ≤ kOriginal j) ∧
                    (∀ j, LinearMap.det (rotation j).toLinearMap = 1) ∧
                    ∀ j, HEq (d j)
                      ((((NOriginal j).monoDelta (hδOriginal j) (hquarter.trans (by
                        norm_num))).rotatedDatum
                        (rotation j) (hmark j) (side j)).oriented.lowerOrder (horder j))) ∧
                  let R := scalarSublevelComponents D.slab.terminalRegularOpen
                    D.terminal.metric f (P'.coreRadius ^ 2)⁻¹
      let hnontrivial := D.slab.nonempty_cut_or_discardedCore_of_singularEndpoint D.singular f
        R hRet
      let Bidx := {b : Fin (Nat.card P'.HornCutIndex) × Bool // cuttingSphereComponent (fun j
        => (d j).precision_pos) f hf hd b ∈ R}
      let Qcap := FiniteCapQuotient transitionEnd_pos (fun j => (d j).precision_pos) f (fun i
        => (hf i).injective) hd
      letI : SecondCountableTopology D.stage.Carrier :=
        ChartedSpace.secondCountable_of_sigmaCompact ThreeSpace D.stage.Carrier
      letI : SigmaCompactSpace D.slab.terminalRegularOpen := isSigmaCompact_iff_sigmaCompactSpace.mp
        (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen ThreeModel
          D.slab.terminalRegularOpen.isOpen)
      letI : LocallyPathConnectedSpace D.stage.Carrier :=
        originalModel_locallyPathConnected ThreeModel finrank_threeSpace_eq_three
      let Ret := finiteCapRetained transitionEnd_pos (fun j => (d j).precision_pos) f hf hd R
      let Disc := finiteCapDiscarded transitionEnd_pos (fun j => (d j).precision_pos) f hf hd R
      letI : ChartedSpace ThreeSpace Qcap :=
        finiteCapChartedSpace ThreeModel finrank_threeSpace_eq_three transitionEnd_pos (fun j
          => (d j).precision_pos) f hf hd
      letI : IsManifold ThreeModel ∞ Qcap :=
        finiteCapQuotient_isManifold finrank_threeSpace_eq_three transitionEnd_pos (fun j => (d
          j).precision_pos) f hf hd hlocal
      letI : T2Space Qcap := finiteCapQuotient_t2Space transitionEnd_pos (fun j => (d
        j).precision_pos) f hf hd
      letI : CompactSpace Qcap := finiteCapQuotient_compactSpace transitionEnd_pos (fun j => (d
        j).precision_pos) f hf hd
      letI : CompactSpace Ret :=
        (finiteCapRetained_discarded_compactSpace transitionEnd_pos (fun j => (d
          j).precision_pos) f hf hd R).1
      letI : CompactSpace Disc :=
        (finiteCapRetained_discarded_compactSpace transitionEnd_pos (fun j => (d
          j).precision_pos) f hf hd R).2
      ∃ (oQ : SmoothOrientation ThreeModel Qcap) (oRet : SmoothOrientation ThreeModel Ret)
        (oDisc : SmoothOrientation ThreeModel Disc)
        (B : (Fin (Nat.card P'.HornCutIndex) × Bool) → ThreeBall ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ ThreeBall)
        (aCap : (Fin (Nat.card P'.HornCutIndex) × Bool) → Sphere 2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ Sphere 2)
        (hboundary : ∀ b y, B b (sphereToThreeBall y) = sphereToThreeBall (aCap b y)),
      ∃ E : MetricCutCapEvent D.stage
        (OrientedThreeStage.ofSmoothOrientation Ret oRet) D.startTime D.endTime,
        E.discarded = OrientedThreeStage.ofSmoothOrientation Disc oDisc ∧
        E.capped = OrientedThreeStage.ofSmoothOrientation Qcap oQ ∧
        HEq E.transition.trace
          ((CutCapTopology.ofBufferedFiniteCaps transitionEnd_pos (fun j => (d j).precision_pos)
            (fun i => (d i).precision_lt_one) f hf hd R hnontrivial).reparametrizeCaps
              (fun b => (B b).toHomeomorph) (fun b => (aCap b).toHomeomorph) hboundary) ∧
        E.transition.trace.tubes = TubeSystem.ofBufferedCharts (fun j => (d j).precision_pos)
          (fun i => (d i).precision_lt_one) f hf hd ∧
        E.incoming = D.slab ∧ HEq E.terminal D.terminal ∧
        E.old = E.transition.trace.retainedCore ∧ E.transition.boundaryFrameReversing ∧
        (∀ a : ℝ, 0 < a →
          (∀ x : E.incoming.terminalRegularOpen, InFixedHamiltonIveyRegion E.terminal.metric a x) →
          ∀ x : Ret, InFixedHamiltonIveyRegion E.outputMetric a x) ∧
        (∀ L₀ : ℝ, L₀ ≤ 0 →
          (∀ x : E.incoming.terminalRegularOpen, L₀ ≤ metricScalarAt E.terminal.metric x) →
          ∀ x : Ret, L₀ ≤ metricScalarAt E.outputMetric x) ∧
        (∃ Kvol : Set D.slab.terminalRegularOpen, IsCompact Kvol ∧
          riemannianVolumeMeasure ThreeModel (OrientedThreeStage.ofSmoothOrientation Ret
            oRet).Carrier
            E.outputMetric univ + ENNReal.ofReal
              ((Nat.card E.transition.trace.tubes.Index : ℝ) * Q ^ (-3 / 2 : ℝ)) ≤
          riemannianVolumeMeasure ThreeModel D.slab.terminalRegularOpen D.terminal.metric Kvol) ∧
      ∃ hrec : ∀ _ : Bidx, (c * δ)⁻¹ + 1 ≤ (δ)⁻¹,
      ∃ dCap : ∀ b : Bidx, normalizedDatum D.terminal.metric
        ((d b.val.1).offsetPoint (cuttingSign_sq b.val.2)) (c * δ) (m + 4),
      ∃ hmap : ∀ b : Bidx, (dCap b).map =
        (d b.val.1).recenteringMap (cuttingSign_sq b.val.2) (hrec b),
      ∃ hside : ∀ b : Bidx, (dCap b).retainedSide = true,
      ∃ w : ∀ b : Bidx, CanonicalStaticInsertionWitness (dCap b) A hA Dcap m accuracy,
        E.outputMetric = finiteFullPreparedMetric ThreeModel (fun j => (d j).precision_pos) f
          hf hd hlocal
          D.slab.terminalRegularOpen D.terminal.metric R hRet c hc x₀ (fun _ => m + 6) d
          (fun _ => rfl) hrec dCap hmap hside w ∧
        ∀ b : Bidx, StaticInsertionAdditionalProperties C (w b) := by
  classical
  choose c hc C hC A hA hsmall hfamily using
    exists_uniform_horn_cut_metricCutCapEvent_volume_debit_cap_scalar_lower.{u}
  refine ⟨c,hc,C,hC,A,hA,hsmall,?_⟩
  intro Dcap hDcap m accuracy haccuracy
  choose δ hδ hquarter ε₀ hε₀ hp using hfamily Dcap hDcap m accuracy haccuracy
  refine ⟨δ,hδ,hquarter,ε₀,hε₀,?_⟩
  intro D ε Λ P hε
  choose Q₀ hQ₀ hQ using hp P hε
  refine ⟨Q₀,hQ₀,?_⟩
  intro Q hQlt y
  choose F K hK hfix hF hcore e t a ν x₀ d hcenter ha hside hmap hf hd hlocal hRet
    hfaces horiginal hevent using hQ Q hQlt y
  let P' := P.reparametrizeHornsOfCompactSupport F hfix K hK hF
  let f := fun j => neckAmbientMap D.slab.terminalRegularOpen (d j)
  let R := scalarSublevelComponents D.slab.terminalRegularOpen D.terminal.metric f
    (P'.coreRadius ^ 2)⁻¹
  let hnontrivial := D.slab.nonempty_cut_or_discardedCore_of_singularEndpoint D.singular f R hRet
  let Bidx := {b : Fin (Nat.card P'.HornCutIndex) × Bool //
    cuttingSphereComponent (fun j => (d j).precision_pos) f hf hd b ∈ R}
  let Qcap := FiniteCapQuotient transitionEnd_pos (fun j => (d j).precision_pos)
    f (fun j => (hf j).injective) hd
  let : LocallyPathConnectedSpace D.stage.Carrier :=
    originalModel_locallyPathConnected ThreeModel finrank_threeSpace_eq_three
  let Ret := finiteCapRetained transitionEnd_pos (fun j => (d j).precision_pos) f hf hd R
  let Disc := finiteCapDiscarded transitionEnd_pos (fun j => (d j).precision_pos) f hf hd R
  let : ChartedSpace ThreeSpace Qcap := finiteCapChartedSpace ThreeModel
    finrank_threeSpace_eq_three transitionEnd_pos (fun j => (d j).precision_pos) f hf hd
  let : IsManifold ThreeModel ∞ Qcap := finiteCapQuotient_isManifold
    finrank_threeSpace_eq_three transitionEnd_pos (fun j => (d j).precision_pos) f hf hd hlocal
  let : T2Space Qcap := finiteCapQuotient_t2Space transitionEnd_pos
    (fun j => (d j).precision_pos) f hf hd
  let : CompactSpace Qcap := finiteCapQuotient_compactSpace transitionEnd_pos
    (fun j => (d j).precision_pos) f hf hd
  let : CompactSpace Ret := (finiteCapRetained_discarded_compactSpace transitionEnd_pos
    (fun j => (d j).precision_pos) f hf hd R).1
  let : CompactSpace Disc := (finiteCapRetained_discarded_compactSpace transitionEnd_pos
    (fun j => (d j).precision_pos) f hf hd R).2
  choose oQ oRet oDisc B aCap hboundary E hDisc hCap htrace htubes hG hL hOld hBoundary
    hpin hfloor hvol hrec dCap hcapMap hcapSide w hOutput hw hcapScalar using hevent
  refine ⟨F,K,hK,hfix,hF,hcore,e,t,a,ν,x₀,d,hcenter,ha,hside,hmap,
    hf,hd,hlocal,hRet,hfaces,horiginal,?_⟩
  exact ⟨oQ,oRet,oDisc,B,aCap,hboundary,E,hDisc,hCap,htrace,htubes,hG,hL,hOld,hBoundary,
    hpin,hfloor,hvol,hrec,dCap,hcapMap,hcapSide,w,hOutput,hw⟩

theorem exists_uniform_horn_cut_metricCutCapEvent_volume_debit :
    ∃ (c : ℝ) (hc : 4 ≤ c), ∃ C : ℕ → ℝ, (∀ j, 0 < C j) ∧
      ∃ (A : ℝ) (hA : 0 < A), 2 * A < 1 / 2 ∧
      ∀ Dcap : ℝ, 0 < Dcap → ∀ m : ℕ, ∀ accuracy : ℝ, 0 < accuracy →
      ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 4 ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ {D : OneStepIncoming.{u}} {ε Λ : ℝ} (P : TerminalCorePresentation D ε Λ),
      ε ≤ ε₀ → ∃ Q₀ : ℝ, 0 < Q₀ ∧ ∀ Q : ℝ, Q₀ < Q → ∀ y : Sphere 2,
          ∃ (F : ∀ c, P.hornIndex c →
              NeckCylinder ≃ₘ⟮NeckCylinderModel, NeckCylinderModel⟯ NeckCylinder)
            (K : ∀ c, P.hornIndex c → Set NeckCylinder)
            (hK : ∀ c e, IsCompact (K c e))
            (hfix : ∀ c e (q : NeckCylinder),
              q.2 ≤ (P.hornCollar c e).radius → F c e q = q)
            (hF : ∀ c e, EqOn (F c e) id (K c e)ᶜ),
            let P' := P.reparametrizeHornsOfCompactSupport F hfix K hK hF
            P'.core = P.core ∧
            ∃ e : Fin (Nat.card P'.HornCutIndex) ≃ P'.HornCutIndex,
              ∃ (t a : Fin (Nat.card P'.HornCutIndex) → ℝ)
                (ν : Fin (Nat.card P'.HornCutIndex) → Sphere 2 ≃ Sphere 2)
                (x₀ : Fin (Nat.card P'.HornCutIndex) → D.slab.terminalRegularOpen)
                (d : ∀ j : Fin (Nat.card P'.HornCutIndex),
                  normalizedDatum D.terminal.metric (x₀ j) δ (m + 6)),
                (∀ j, 0 < t j ∧ x₀ j = P.horn (e j).1.val (e j).2 (y, t j) ∧
                  metricScalarAt D.terminal.metric (x₀ j) = Q) ∧
                (∀ j, δ⁻¹ + 1 < a j) ∧
                (∀ j, (d j).retainedSide = true) ∧
                (∀ j (q : bufferedCylinder δ),
                  (d j).map q = P'.horn (e j).1.val (e j).2
                    (ν j q.val.1, a j - q.val.2)) ∧
                let f := fun j => neckAmbientMap D.slab.terminalRegularOpen (d j)
                ∃ (hf : ∀ j, _root_.Topology.IsOpenEmbedding (f j))
                  (hd : Pairwise fun i j => Disjoint (range (f i)) (range (f j))),
                  ∃ hlocal : ∀ j, IsLocalDiffeomorph NeckCylinderModel ThreeModel ∞ (f j),
                  ∃ hRet : MapsTo (Subtype.val : cutCore f → D.stage.Carrier)
                    (retainedCore f (scalarSublevelComponents D.slab.terminalRegularOpen
                      D.terminal.metric f (P'.coreRadius ^ 2)⁻¹))
                    D.slab.terminalRegularOpen,
                  (∀ j side, cuttingSphereComponent (fun j => (d j).precision_pos) f hf hd
                    (j, side) ∈ scalarSublevelComponents D.slab.terminalRegularOpen
                      D.terminal.metric f (P'.coreRadius ^ 2)⁻¹ ↔ side = true) ∧
                  let R := scalarSublevelComponents D.slab.terminalRegularOpen
                    D.terminal.metric f (P'.coreRadius ^ 2)⁻¹
      let hnontrivial := D.slab.nonempty_cut_or_discardedCore_of_singularEndpoint D.singular f
        R hRet
      let Bidx := {b : Fin (Nat.card P'.HornCutIndex) × Bool // cuttingSphereComponent (fun j
        => (d j).precision_pos) f hf hd b ∈ R}
      let Qcap := FiniteCapQuotient transitionEnd_pos (fun j => (d j).precision_pos) f (fun i
        => (hf i).injective) hd
      letI : SecondCountableTopology D.stage.Carrier :=
        ChartedSpace.secondCountable_of_sigmaCompact ThreeSpace D.stage.Carrier
      letI : SigmaCompactSpace D.slab.terminalRegularOpen := isSigmaCompact_iff_sigmaCompactSpace.mp
        (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen ThreeModel
          D.slab.terminalRegularOpen.isOpen)
      letI : LocallyPathConnectedSpace D.stage.Carrier :=
        originalModel_locallyPathConnected ThreeModel finrank_threeSpace_eq_three
      let Ret := finiteCapRetained transitionEnd_pos (fun j => (d j).precision_pos) f hf hd R
      let Disc := finiteCapDiscarded transitionEnd_pos (fun j => (d j).precision_pos) f hf hd R
      letI : ChartedSpace ThreeSpace Qcap :=
        finiteCapChartedSpace ThreeModel finrank_threeSpace_eq_three transitionEnd_pos (fun j
          => (d j).precision_pos) f hf hd
      letI : IsManifold ThreeModel ∞ Qcap :=
        finiteCapQuotient_isManifold finrank_threeSpace_eq_three transitionEnd_pos (fun j => (d
          j).precision_pos) f hf hd hlocal
      letI : T2Space Qcap := finiteCapQuotient_t2Space transitionEnd_pos (fun j => (d
        j).precision_pos) f hf hd
      letI : CompactSpace Qcap := finiteCapQuotient_compactSpace transitionEnd_pos (fun j => (d
        j).precision_pos) f hf hd
      letI : CompactSpace Ret :=
        (finiteCapRetained_discarded_compactSpace transitionEnd_pos (fun j => (d
          j).precision_pos) f hf hd R).1
      letI : CompactSpace Disc :=
        (finiteCapRetained_discarded_compactSpace transitionEnd_pos (fun j => (d
          j).precision_pos) f hf hd R).2
      ∃ (oQ : SmoothOrientation ThreeModel Qcap) (oRet : SmoothOrientation ThreeModel Ret)
        (oDisc : SmoothOrientation ThreeModel Disc)
        (B : (Fin (Nat.card P'.HornCutIndex) × Bool) → ThreeBall ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ ThreeBall)
        (aCap : (Fin (Nat.card P'.HornCutIndex) × Bool) → Sphere 2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ Sphere 2)
        (hboundary : ∀ b y, B b (sphereToThreeBall y) = sphereToThreeBall (aCap b y)),
      ∃ E : MetricCutCapEvent D.stage
        (OrientedThreeStage.ofSmoothOrientation Ret oRet) D.startTime D.endTime,
        E.discarded = OrientedThreeStage.ofSmoothOrientation Disc oDisc ∧
        E.capped = OrientedThreeStage.ofSmoothOrientation Qcap oQ ∧
        HEq E.transition.trace
          ((CutCapTopology.ofBufferedFiniteCaps transitionEnd_pos (fun j => (d j).precision_pos)
            (fun i => (d i).precision_lt_one) f hf hd R hnontrivial).reparametrizeCaps
              (fun b => (B b).toHomeomorph) (fun b => (aCap b).toHomeomorph) hboundary) ∧
        E.transition.trace.tubes = TubeSystem.ofBufferedCharts (fun j => (d j).precision_pos)
          (fun i => (d i).precision_lt_one) f hf hd ∧
        E.incoming = D.slab ∧ HEq E.terminal D.terminal ∧
        E.old = E.transition.trace.retainedCore ∧ E.transition.boundaryFrameReversing ∧
        (∀ a : ℝ, 0 < a →
          (∀ x : E.incoming.terminalRegularOpen, InFixedHamiltonIveyRegion E.terminal.metric a x) →
          ∀ x : Ret, InFixedHamiltonIveyRegion E.outputMetric a x) ∧
        (∀ L₀ : ℝ, L₀ ≤ 0 →
          (∀ x : E.incoming.terminalRegularOpen, L₀ ≤ metricScalarAt E.terminal.metric x) →
          ∀ x : Ret, L₀ ≤ metricScalarAt E.outputMetric x) ∧
        (∃ Kvol : Set D.slab.terminalRegularOpen, IsCompact Kvol ∧
          riemannianVolumeMeasure ThreeModel (OrientedThreeStage.ofSmoothOrientation Ret
            oRet).Carrier
            E.outputMetric univ + ENNReal.ofReal
              ((Nat.card E.transition.trace.tubes.Index : ℝ) * Q ^ (-3 / 2 : ℝ)) ≤
          riemannianVolumeMeasure ThreeModel D.slab.terminalRegularOpen D.terminal.metric Kvol) ∧
      ∃ hrec : ∀ _ : Bidx, (c * δ)⁻¹ + 1 ≤ (δ)⁻¹,
      ∃ dCap : ∀ b : Bidx, normalizedDatum D.terminal.metric
        ((d b.val.1).offsetPoint (cuttingSign_sq b.val.2)) (c * δ) (m + 4),
      ∃ hmap : ∀ b : Bidx, (dCap b).map =
        (d b.val.1).recenteringMap (cuttingSign_sq b.val.2) (hrec b),
      ∃ hside : ∀ b : Bidx, (dCap b).retainedSide = true,
      ∃ w : ∀ b : Bidx, CanonicalStaticInsertionWitness (dCap b) A hA Dcap m accuracy,
        E.outputMetric = finiteFullPreparedMetric ThreeModel (fun j => (d j).precision_pos) f
          hf hd hlocal
          D.slab.terminalRegularOpen D.terminal.metric R hRet c hc x₀ (fun _ => m + 6) d
          (fun _ => rfl) hrec dCap hmap hside w ∧
        ∀ b : Bidx, StaticInsertionAdditionalProperties C (w b) := by
  classical
  choose c hc C hC A hA hsmall hfamily using
    exists_uniform_horn_cut_metricCutCapEvent_volume_debit_with_neck.{u}
  refine ⟨c,hc,C,hC,A,hA,hsmall,?_⟩
  intro Dcap hDcap m accuracy haccuracy
  choose δ hδ hquarter ε₀ hε₀ hp using hfamily Dcap hDcap m accuracy haccuracy
  refine ⟨δ,hδ,hquarter,ε₀,hε₀,?_⟩
  intro D ε Λ P hε
  choose Q₀ hQ₀ hQ using hp P hε
  refine ⟨Q₀,hQ₀,?_⟩
  intro Q hQQ y
  choose F K hK hfix hF hcore e t a ν x₀ d hcenter ha hside hmap hf hd hlocal hRet hfaces
    horiginal hevent using
    hQ Q hQQ y
  exact ⟨F,K,hK,hfix,hF,hcore,e,t,a,ν,x₀,d,hcenter,ha,hside,hmap,hf,hd,hlocal,hRet,hfaces,hevent⟩

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Contract/HornMetricEvent.lean ======
