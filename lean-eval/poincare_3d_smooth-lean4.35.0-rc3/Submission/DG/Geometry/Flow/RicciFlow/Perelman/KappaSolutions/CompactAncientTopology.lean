-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/AncientSurfaceSmoothModels.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/OrdinaryCylinderMass.lean, DifferentialGeometry/Topology/Covering/Fiber/FiniteCardinality.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/AsymptoticReducedVolumeCovering.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/CompactAncientSphere.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/SelectedCompactDiagonalProjective.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/CompactAncientTopology.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientSurfaceFixedCover
import Submission.DG.Topology.ProjectiveSpace.CylinderQuotientSmoothModels
import Submission.DG.Topology.Manifold.LocalDiffeomorph.Descent
import Mathlib.Analysis.Complex.ExponentialBounds
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.ShrinkerModelMasses
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.ShrinkingCylinderMetric
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.UniversalKappaConstant
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Data.Set.Card
import Submission.DG.Topology.Covering.Fiber.Equivalence
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.ReducedVolume.Covering
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.ReducedVolume.UpperBound
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.BackwardSliceMass
import Submission.DG.Topology.Manifold.LocallyPathConnected
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CapExteriorBall
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.SelectedQuotientTubeChains
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CompactDiagonalCap
import Submission.DG.Geometry.Compactness.CheegerGromov.Pointed.OrientedCylinderExclusion

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/AncientSurfaceSmoothModels.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open Bundle
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology

local notation "SphereTwo" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

private local instance ancientSurfaceModelsSphereDimension :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩

theorem exists_antipodal_quotient_diffeomorph
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    (pi : SphereTwo → M) (hlocal : IsLocalDiffeomorph (𝓡 2) I ∞ pi)
    (hsurj : Function.Surjective pi)
    (hfibres : ∀ x y : SphereTwo, pi x = pi y ↔ y = x ∨ y = -x) :
    ∃ d : SphereAntipodalQuotient ≃ₘ⟮𝓡 2, I⟯ M,
      ∀ x : SphereTwo, d (SphereAntipodalQuotient.proj x) = pi x := by
  obtain ⟨d, hd⟩ := SphereAntipodalQuotient.exists_homeomorph pi
    hlocal.isLocalHomeomorph.continuous hlocal.isLocalHomeomorph.isOpenMap hsurj hfibres
  obtain ⟨D, hD⟩ := exists_diffeomorph_of_homeomorph_comp_localDiffeomorph
    SphereAntipodalQuotient.proj SphereAntipodalQuotient.isLocalDiffeomorph_proj
    SphereAntipodalQuotient.surjective_proj pi hlocal d hd
  refine ⟨D, ?_⟩
  intro x
  rw [hD]
  exact hd x

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (F : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval)

private local instance ancientSurfaceModelsTopology : TopologicalSpace F.M := F.topology
private local instance ancientSurfaceModelsCharted : ChartedSpace H F.M := F.charted
private local instance ancientSurfaceModelsSmooth : IsManifold I ∞ F.M := F.smooth

theorem ancientKappaSurface_fixed_smooth_models
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (hdim : Module.finrank ℝ E = 2) :
    ∃ T : ℝ, 0 < T ∧ ∃ pi : SphereTwo → F.M,
      IsLocalDiffeomorph (𝓡 2) I ∞ pi ∧ IsCoveringMap pi ∧ Function.Surjective pi ∧
      (∀ t : ℝ, t ≤ 0 → ∀ (x : SphereTwo) (v w : TangentSpace (𝓡 2) x),
        (F.S.family.metric t).inner (pi x)
            (mfderiv (𝓡 2) I pi x v) (mfderiv (𝓡 2) I pi x w) =
          (2 * (T - t)) * (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).inner
            x v w) ∧
      ((∃ d : SphereTwo ≃ₘ⟮𝓡 2, I⟯ F.M, ∀ x : SphereTwo, d x = pi x) ∨
        ∃ d : SphereAntipodalQuotient ≃ₘ⟮𝓡 2, I⟯ F.M,
          ∀ x : SphereTwo, d (SphereAntipodalQuotient.proj x) = pi x) ∧
      (∀ d : SphereTwo ≃ₜ SphereTwo, pi ∘ d = pi →
        d = Homeomorph.refl SphereTwo ∨ ∀ x : SphereTwo, d x = -x) := by
  let _ : CompactSpace F.M := ancientKappaSurface_compact F hF hdim
  obtain ⟨hT, pi, hlocal, hcover, hsurj, hmetric, hcases, hdeck⟩ :=
    ancientKappaSurface_fixed_round_cover F hF hdim
  refine ⟨_, hT, pi, hlocal, hcover, hsurj, hmetric, ?_, hdeck⟩
  rcases hcases with hsphere | hfibres
  · exact Or.inl hsphere
  · exact Or.inr (exists_antipodal_quotient_diffeomorph pi hlocal hsurj hfibres)

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/AncientSurfaceSmoothModels.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/OrdinaryCylinderMass.lean ======
section


set_option autoImplicit false
noncomputable section
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology (ThreeSpace)

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact

set_option backward.isDefEq.respectTransparency false in
private theorem scalarOneShrinkingCylinderMetric_zero_eq_roundShrinker :
    scalarOneShrinkingCylinderMetric 0 (by norm_num) = roundThreeCylinderShrinkerMetric := by
  apply SmoothRiemannianMetric.ext_inner
  rintro ⟨y, z⟩ ⟨v, a⟩ ⟨w, b⟩
  rw [scalarOneShrinkingCylinderMetric_inner]
  simp [roundThreeCylinderShrinkerMetric, roundTwoSphereShrinkerMetric,
    roundSphereShrinkerMetric, SmoothRiemannianMetric.prod_inner,
    scaleMetric_inner, euclideanMetric_inner, mul_comm]

theorem normalizedShrinkerMass_eq_of_ordinary_cylinder
    (P : PointedRiemannianManifold (𝓡 3)) (g : SmoothRiemannianMetric (𝓡 3) P.M)
    (f : C^∞⟮(𝓡 3), P.M; ℝ⟯)
    (d : SpatialNeckCylinder ≃ₘ⟮SpatialNeckCylinderModel, (𝓡 3)⟯ P.M)
    (hmetric : Diffeomorph.pullbackMetricCross g d = scalarOneShrinkingCylinderMetric 0 (by norm_num))
    (hpotential : ∀ z : SpatialNeckCylinder, f (d z) = 1 + z.2 ^ 2 / 4) :
    normalizedShrinkerMass g f = ENNReal.ofReal (2 * Real.exp (-1)) := by
  rw [normalizedShrinkerMass_pullbackMetricCross (L := P) (by simp) g f d,
    hmetric, scalarOneShrinkingCylinderMetric_zero_eq_roundShrinker]
  convert normalizedShrinkerMass_roundThreeCylinderShrinker using 2
  funext z
  simpa only [roundThreeCylinderShrinkerPotential_apply] using hpotential z

theorem one_half_lt_asymptoticReducedVolume_of_ordinary_cylinder
    {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold (𝓡 3) ∞ M] [T2Space M] [SigmaCompactSpace M]
    {D : RealTimeInterval} (S : SolutionOn (I := (𝓡 3)) (M := M) D) (b : ℝ) (p : M)
    (P : PointedRiemannianManifold (𝓡 3)) (g : SmoothRiemannianMetric (𝓡 3) P.M)
    (f : C^∞⟮(𝓡 3), P.M; ℝ⟯)
    (d : SpatialNeckCylinder ≃ₘ⟮SpatialNeckCylinderModel, (𝓡 3)⟯ P.M)
    (hmetric : Diffeomorph.pullbackMetricCross g d = scalarOneShrinkingCylinderMetric 0 (by norm_num))
    (hpotential : ∀ z : SpatialNeckCylinder, f (d z) = 1 + z.2 ^ 2 / 4)
    (hmass : normalizedShrinkerMass g f = asymptoticReducedVolume S b p) :
    (1 / 2 : ℝ≥0∞) < asymptoticReducedVolume S b p := by
  rw [← hmass, normalizedShrinkerMass_eq_of_ordinary_cylinder P g f d hmetric hpotential]
  have h : (1 / 2 : ℝ) < 2 * Real.exp (-1) := by
    rw [Real.exp_neg]
    have he : 0 < Real.exp (1 : ℝ) := Real.exp_pos 1
    have hinv : (1 / 4 : ℝ) < (Real.exp 1)⁻¹ := by
      have hh := one_div_lt_one_div_of_lt (show (0 : ℝ) < Real.exp 1 from he)
        (show Real.exp 1 < 4 from Real.exp_one_lt_three.trans (by norm_num))
      simpa only [one_div] using hh
    linarith
  have ho := ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < 2 * Real.exp (-1)) |>.2 h
  norm_num only [ENNReal.ofReal_div_of_pos, ENNReal.ofReal_one, ENNReal.ofReal_ofNat] at ho
  exact ho

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/OrdinaryCylinderMass.lean ======

-- ====== begin DifferentialGeometry/Topology/Covering/Fiber/FiniteCardinality.lean ======
section


set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.Topology.Covering

theorem exists_encard_fiber_eq_natCast_of_compact
    {E X : Type*} [TopologicalSpace E] [CompactSpace E]
    [TopologicalSpace X] [T1Space X] [PathConnectedSpace X]
    {p : E → X} (hp : IsCoveringMap p) :
    ∃ k : ℕ, ∀ y : X, {x : E | p x = y}.encard = (k : ℕ∞) := by
  classical
  let y₀ : X := Classical.choice inferInstance
  refine ⟨(p ⁻¹' {y₀}).ncard, ?_⟩
  intro y
  let := Geometry.Riemannian.Topology.UniversalCover.isCoveringMap_fibre_finite_of_compact hp y
  have hcard : (p ⁻¹' {y}).ncard = (p ⁻¹' {y₀}).ncard :=
    Nat.card_congr (Equiv.ofBijective
      (hp.monodromy (.mk (PathConnectedSpace.somePath y y₀)))
      (hp.monodromy_bijective _))
  change (p ⁻¹' {y}).encard = _
  rw [← Set.coe_ncard_eq_encard, hcard]

end DifferentialGeometry.Topology.Covering
end
end
-- ====== end DifferentialGeometry/Topology/Covering/Fiber/FiniteCardinality.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/AsymptoticReducedVolumeCovering.lean ======
section


set_option autoImplicit false
noncomputable section

section

open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure

variable {E H M N : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M] [ConnectedSpace M]
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]
  [CompactSpace N] [ConnectedSpace N] {D : RealTimeInterval}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

variable [NeZero (Module.finrank ℝ E)]

private theorem redVolume_le_one_of_compact
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (T : ℝ) (x : M) {tau : ℝ} (htau : 0 < tau)
    (hreg : Icc (T - tau) T ⊆ D.regular) : redVolume S T x tau ≤ 1 := by
  apply redVolume_le_one_of_rm S hS T (RiemannianMetricComplete.of_compact _) x ?_ htau hreg
  intro sigma _ hslab
  obtain ⟨K, _, hK⟩ := exists_curvature_bound_on_closed_interval_of_isSolutionOn S hS hslab
  exact ⟨K, hK⟩

theorem natCast_mul_asymptoticReducedVolume_le_one_of_compact_covering
    (S : SolutionOn (I := I) (M := N) D) (hS : IsSolutionOn S)
    (p : M → N) (hp : IsLocalDiffeomorph I I ∞ p) (hcover : IsCoveringMap p)
    (k : ℕ) (hcard : ∀ y : N, {x : M | p x = y}.encard = (k : ℕ∞))
    (T : ℝ) (hregular : Iic T ⊆ D.regular)
    (hscalar : ∀ t ≤ T, ∀ y : N, 0 ≤ S.scalar t y) (x : M) :
    (k : ℝ≥0∞) * KappaSolutions.asymptoticReducedVolume S T (p x) ≤ 1 := by
  obtain ⟨C, _, hbound⟩ := exists_redVolume_covering_lower_bound_of_compact
    S hS p hp hcover k hcard T hregular hscalar x
  have hforall (tau : ℝ) (htau : 1 < tau) :
      ENNReal.ofReal (Real.exp (-C / (2 * Real.sqrt tau))) *
        ((k : ℝ≥0∞) * KappaSolutions.asymptoticReducedVolume S T (p x)) ≤ 1 := by
    have hle : KappaSolutions.asymptoticReducedVolume S T (p x) ≤ redVolume S T (p x) tau :=
      iInf_le (fun t : Ioi (0 : ℝ) => KappaSolutions.intrinsicReducedVolume S T (p x) t)
        ⟨tau, zero_lt_one.trans htau⟩
    apply (mul_le_mul' le_rfl (mul_le_mul' le_rfl hle)).trans
    exact (hbound tau htau).trans (redVolume_le_one_of_compact
      (S.localPullback p hp) (hS.localPullback p hp) T x (zero_lt_one.trans htau)
      (fun _ ht => hregular ht.2))
  have hratio : Tendsto (fun r : ℝ => -C / (2 * r)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (by norm_num))
  have hfactor : Tendsto (fun r : ℝ => ENNReal.ofReal (Real.exp (-C / (2 * r))))
      atTop (𝓝 1) := by
    simpa only [Real.exp_zero, ENNReal.ofReal_one, Function.comp_def] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (Real.continuous_exp.continuousAt.tendsto.comp hratio)
  have hlim := ENNReal.Tendsto.mul_const
    (b := (k : ℝ≥0∞) * KappaSolutions.asymptoticReducedVolume S T (p x))
    hfactor (Or.inl one_ne_zero)
  rw [one_mul] at hlim
  apply le_of_tendsto hlim
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with r hr
  have hr0 : 0 ≤ r := zero_le_one.trans hr.le
  have hr2 : 1 < r ^ 2 := by nlinarith
  simpa only [Real.sqrt_sq hr0] using hforall (r ^ 2) hr2

end DifferentialGeometry.PDE.RicciFlow.Perelman

end

section

open Set
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

open DifferentialGeometry.Geometry.Curvature

variable {E H M N : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M] [ConnectedSpace M]
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]
  [CompactSpace N] [ConnectedSpace N] {D : RealTimeInterval}

theorem covering_injective_of_one_half_lt_asymptoticReducedVolume
    (S : SolutionOn (I := I) (M := N) D) (hS : IsSolutionOn S)
    (p : M → N) (hp : IsLocalDiffeomorph I I ∞ p) (hcover : IsCoveringMap p)
    (T : ℝ) (hregular : Iic T ⊆ D.regular)
    (hscalar : ∀ t ≤ T, ∀ y : N, 0 ≤ S.scalar t y) (x : M)
    (hmass : (1 / 2 : ℝ≥0∞) < KappaSolutions.asymptoticReducedVolume S T (p x)) :
    Function.Injective p := by
  let : LocallyPathConnectedSpace N :=
    Topology.Manifold.locallyPathConnectedSpace_of_modelWithCorners I
  let : PathConnectedSpace N := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  obtain ⟨k, hcard⟩ := Topology.Covering.exists_encard_fiber_eq_natCast_of_compact hcover
  have hbound := natCast_mul_asymptoticReducedVolume_le_one_of_compact_covering
    S hS p hp hcover k hcard T hregular hscalar x
  have hk : k ≤ 1 := by
    by_contra hnot
    have hk2 : 2 ≤ k := by omega
    have hk2' : (2 : ℝ≥0∞) ≤ k := by exact_mod_cast hk2
    have hlt := ENNReal.mul_lt_mul_right (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hmass
    have htwo : (2 : ℝ≥0∞) * (1 / 2) = 1 := by
      simpa only [one_div] using ENNReal.mul_inv_cancel (by norm_num : (2 : ℝ≥0∞) ≠ 0)
        (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
    rw [htwo] at hlt
    exact (not_lt_of_ge hbound) (hlt.trans_le (mul_le_mul' hk2' le_rfl))
  intro y z hyz
  have hsmall : {w : M | p w = p y}.encard ≤ 1 := by
    rw [hcard]
    exact_mod_cast hk
  exact Set.encard_le_one_iff.mp hsmall y z rfl hyz.symm

end DifferentialGeometry.PDE.RicciFlow.Perelman

end
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/AsymptoticReducedVolumeCovering.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/CompactAncientSphere.lean ======
section


set_option autoImplicit false
noncomputable section
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open CanonicalNeighborhood CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact

theorem nonempty_diffeomorph_sphere_of_one_half_lt_asymptoticReducedVolume
    (F : PointedFlowData.{u, 0, 0} I3 ancientTimeInterval) {kappa : ℝ}
    (hF : IsAncientKappaSolution kappa F) [CompactSpace F.M]
    (b : ℝ) (hb : b < 0) (p : F.M)
    (hmass : (1 / 2 : ℝ≥0∞) < asymptoticReducedVolume F.S b p) :
    Nonempty (DifferentialGeometry.Topology.SphereThree ≃ₘ⟮(𝓡 3), I3⟯ F.M) := by
  let : ConnectedSpace F.M := hF.connected
  obtain ⟨⟨q, hq, hsurj, hd⟩, _⟩ := exists_spherical_cover_of_compact_ancientKappa F hF
  obtain ⟨x, hx⟩ := hsurj p
  have hinj : Function.Injective q :=
    covering_injective_of_one_half_lt_asymptoticReducedVolume F.S F.isSolution q hd hq
      b (fun t ht => by simpa only [ancientTimeInterval_regular, Set.mem_Iio] using ht.trans_lt hb)
      (fun t ht y => ancientKappa_scalar_nonneg F hF (ht.trans hb.le) y) x
      (by simpa only [hx] using hmass)
  exact ⟨hd.diffeomorphOfBijective ⟨hinj, hsurj⟩⟩

theorem nonempty_diffeomorph_sphere_of_compact_ordinary_cylinder
    (F : PointedFlowData.{u, 0, 0} I3 ancientTimeInterval) {kappa : ℝ}
    (hF : IsAncientKappaSolution kappa F) [CompactSpace F.M]
    (b : ℝ) (hb : b < 0) (p : F.M)
    (P : PointedRiemannianManifold (𝓡 3)) (g : SmoothRiemannianMetric (𝓡 3) P.M)
    (f : C^∞⟮(𝓡 3), P.M; ℝ⟯)
    (d : SpatialNeckCylinder ≃ₘ⟮SpatialNeckCylinderModel, (𝓡 3)⟯ P.M)
    (hmetric : Diffeomorph.pullbackMetricCross g d = scalarOneShrinkingCylinderMetric 0 (by norm_num))
    (hpotential : ∀ z : SpatialNeckCylinder, f (d z) = 1 + z.2 ^ 2 / 4)
    (hmass : normalizedShrinkerMass g f = asymptoticReducedVolume F.S b p) :
    Nonempty (DifferentialGeometry.Topology.SphereThree ≃ₘ⟮(𝓡 3), I3⟯ F.M) := by
  exact nonempty_diffeomorph_sphere_of_one_half_lt_asymptoticReducedVolume F hF b hb p
    (one_half_lt_asymptoticReducedVolume_of_ordinary_cylinder F.S b p P g f d
      hmetric hpotential hmass)

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/CompactAncientSphere.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/SelectedCompactDiagonalProjective.lean ======
section


section
set_option autoImplicit false

noncomputable section

open Bundle Filter Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.CheegerGromovCompactness
open CanonicalNeighborhood CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.Topology.SphereSeparation
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology (ThreeSpace)

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

theorem exists_poleEndpoint_strongNecks_or_diagonal_canonical_with_projective_presentation_of_not_round
    (F : PointedFlowData.{u, 0, 0} I3 ancientTimeInterval) {kappa : ℝ}
    (hF : IsAncientKappaSolution kappa F) [CompactSpace F.M]
    (hnotround : ¬ IsShrinkingSphericalSpaceFormFlow F) (p : F.M)
    (tau : ℕ → ℝ) (htau : ∀ i, 0 < tau i) (hescape : Tendsto tau atTop atTop) :
    ∃ (b : ℝ) (_ : b < 0) (hbmem : b ∈ ancientTimeInterval.carrier)
      (q : ℕ → F.M) (N : ℕ) (hsigma : ∀ i, 0 < tau (i + N) + b)
      (P : PointedRiemannianManifold.{u, 0, 0} I3) (phi : ℕ → ℕ)
      (Phi : PointedCGHMaps
        (poleEndpointRescaledFlowSeq F hF.carrier_eq hF.regular_eq b hbmem
          (fun i => tau (i + N)) (fun i => q (i + N)) hsigma) P phi)
      (R : SmoothRiemannianMetric I3 P.M) (bf : BumpFamily Phi)
      (hsrc : SourceIsSigmaCompact Phi) (htgt : TargetIsSigmaCompact Phi)
      (co : HalfLineMetricConvergenceData Phi R bf hsrc htgt),
      StrictMono phi ∧ R = P.metric ∧ RiemannianMetricComplete R ∧ ConnectedSpace P.M ∧
      (∀ s : ℝ, s ≤ 0 →
        MetricComplete ({ P with metric := co.gInf s } : PointedRiemannianManifold I3)) ∧
      IsSolutionOn ({ base := { metric := co.gInf } } :
        SolutionOn (I := I3) (M := P.M) ancientTimeInterval) ∧
      (∃ f : C^∞⟮I3, P.M; ℝ⟯, gradientRicciSoliton (co.gInf 0) f 1 ∧
        IsHamiltonNormalizedPotential (co.gInf 0) f ∧
        normalizedShrinkerMass (co.gInf 0) f = asymptoticReducedVolume F.S b p ∧
        normalizedShrinkerMass (co.gInf 0) f < 1 ∧
        NoncompactSpace P.M ∧
        NoncompactShrinkerIsometryModels
          ({ P with metric := co.gInf 0 } : PointedRiemannianManifold I3) (co.gInf 0) f ∧
        ((∃ d : SpatialNeckCylinder ≃ₘ⟮SpatialNeckCylinderModel, I3⟯ P.M,
      (∀ t : ℝ, ∀ ht : t ≤ 0, Diffeomorph.pullbackMetricCross (co.gInf t) d =
        scalarOneShrinkingCylinderMetric t (ht.trans_lt (by norm_num))) ∧
      (∀ x : SpatialNeckCylinder, f (d x) = 1 + x.2 ^ 2 / 4) ∧
      let z := d.symm P.basepoint
      let e := (cylinderLineTranslation z.2).trans d
      e (z.1, 0) = P.basepoint ∧
        (∀ y : SpatialNeckCylinder, e y = d (y.1, y.2 + z.2)) ∧
        (∀ y : SpatialNeckCylinder, f (e y) = 1 + (y.2 + z.2) ^ 2 / 4) ∧
        ∀ eps : ℝ, 0 < eps → eps < 1 / 11 → ∀ᶠ i in atTop,
          ∃ nk : StrongNeck F.S eps (q (phi (co.φ i) + N)) (-tau (phi (co.φ i) + N)),
            nk.map.source = spatialNeckBuffer eps ∧
            nk.map.target = (Phi.map (co.φ i) ∘ e) '' (spatialNeckBuffer eps : Set SpatialNeckCylinder) ∧
            nk.center = z.1 ∧
            (∀ y : spatialNeckBuffer eps, nk.map y.val = Phi.map (co.φ i) (e (y : SpatialNeckCylinder))) ∧
            nk.map '' (univ ×ˢ ({0} : Set ℝ)) =
              (Phi.map (co.φ i) ∘ e) '' (univ ×ˢ ({0} : Set ℝ))) ∨
    (∃ d : (DifferentialGeometry.RealProjectivePlane × ℝ) ≃ₘ⟮SpatialNeckCylinderModel, I3⟯ P.M,
      (∀ t : ℝ, ∀ ht : t ≤ 0,
        localPullMetric (Diffeomorph.pullbackMetricCross (co.gInf t)
          (cylinderAntipodalQuotientDiffeomorph.trans d)) cylinderAntipodalQuotientMap
          cylinderAntipodalQuotientMap_isLocalDiffeomorph =
            scalarOneShrinkingCylinderMetric t (ht.trans_lt (by norm_num))) ∧
      ∀ x : DifferentialGeometry.RealProjectivePlane × ℝ, f (d x) = 1 + x.2 ^ 2 / 4) ∨
    (∃ d : DifferentialGeometry.Geometry.CylinderDiagonalQuotient ≃ₘ⟮SpatialNeckCylinderModel, I3⟯ P.M,
      (∀ t : ℝ, ∀ ht : t ≤ 0,
        localPullMetric (Diffeomorph.pullbackMetricCross (co.gInf t) d) cylinderDiagonalQuotientMap
          cylinderDiagonalQuotientMap_isLocalDiffeomorph =
            scalarOneShrinkingCylinderMetric t (ht.trans_lt (by norm_num))) ∧
      (∀ x : DifferentialGeometry.Geometry.CylinderDiagonalQuotient,
        f (d x) = cylinderDiagonalQuotientPotential x) ∧
      (∀ alpha : ℝ, 0 < alpha → 2 * alpha < 1 / 11 → ∀ y : Surgery.Topology.Sphere 2,
        ∀ L R : ℝ, (neckModelTolerance alpha)⁻¹ < L → L < R → R - L < (2 * alpha)⁻¹ →
        ∃ nk : StrongNeck (co.pointedFlow Phi rfl Subset.rfl).S (neckModelTolerance alpha)
            (d (cylinderDiagonalQuotientMap (y, L))) 0,
          nk.map.source = univ ×ˢ Ioi (-L) ∧
          (∀ z : Cylinder, nk.map z = d (cylinderDiagonalQuotientMap (z.1, z.2 + L))) ∧
          ∀ᶠ i in atTop, ∃ ns : StrongNeck F.S (2 * alpha)
              (Phi.map (co.φ i) (d (cylinderDiagonalQuotientMap (y, L)))) (-tau (phi (co.φ i) + N)),
            ns.map = nk.map.trans (Phi.partialDiffeomorph (co.φ i)) ∧
            univ ×ˢ Icc (0 : ℝ) (R - L) ⊆ ns.map.source ∧
            ∃ chain : OrderedNeckChain F.S (2 * alpha) (-tau (phi (co.φ i) + N))
                (Phi.map (co.φ i) '' (d '' (cylinderDiagonalQuotientMap '' (univ ×ˢ Icc L R)))),
              chain.count = 1 ∧ ∀ j, chain.centers j = Phi.map (co.φ i) (d (cylinderDiagonalQuotientMap (y, L))) ∧
                (chain.necks j).map = ns.map ∧
                chain.lo j = 0 ∧ chain.hi j = R - L) ∧
      (∀ alpha : ℝ, 0 < alpha → 2 * alpha < 1 / 11 →
        ∃ p : Cylinder, d (cylinderDiagonalQuotientMap p) = P.basepoint ∧
      ∃ L r C rsource Csource : ℝ, (neckModelTolerance alpha)⁻¹ < L ∧ |p.2| < L ∧ 1 ≤ r ∧ 1 ≤ C ∧ 1 < rsource ∧ rsource ≤ max r 2 ∧ 1 ≤ Csource ∧
        let U := d '' (cylinderDiagonalQuotientMap '' (univ ×ˢ Icc (-(L + 1)) (L + 1)))
        ∃ cap : LocalCap (co.pointedFlow Phi rfl Subset.rfl).S (neckModelTolerance alpha) (d (cylinderDiagonalQuotientMap p)) 0 U,
          cap.core.carrier = d '' (cylinderDiagonalQuotientMap '' (univ ×ˢ Icc (-L) L)) ∧
          cap.tube = d '' (cylinderDiagonalQuotientMap '' (univ ×ˢ Icc L (L + 1))) ∧
          (∀ z : Cylinder, cap.tubeMap z = d (cylinderDiagonalQuotientMap (z.1, L + z.2))) ∧
          cap.chain.count = 1 ∧
          (∀ j, cap.chain.centers j = d (cylinderDiagonalQuotientMap (p.1, L)) ∧
            (∀ z : Cylinder, (cap.chain.necks j).map z = d (cylinderDiagonalQuotientMap (z.1, z.2 + L))) ∧
            cap.chain.lo j = 0 ∧ cap.chain.hi j = 1) ∧
          (∀ y ∈ cap.tube, 40000 < metricDistance ((co.pointedFlow Phi rfl Subset.rfl).S.base.metric 0) P.basepoint y) ∧
          (∃ K : CanonicalWitness (co.pointedFlow Phi rfl Subset.rfl).S (neckModelTolerance alpha) r C (d (cylinderDiagonalQuotientMap p)) 0,
            K.domain.carrier = U ∧ K.radius = r ∧
            ∃ cap' depth, K.alternative = CanonicalAlternative.cap cap' depth ∧ HEq cap' cap) ∧
          Tendsto (fun i => (tau (phi (co.φ i) + N) + b) * F.S.scalar (-tau (phi (co.φ i) + N)) (q (phi (co.φ i) + N))) atTop (𝓝 1) ∧
          ∃ B : Set P.M, IsCompact B ∧ U ⊆ interior B ∧
            ∀ᶠ i in atTop, B ⊆ Phi.source (co.φ i) ∧
              ∃ cap' : LocalCap F.S (2 * alpha) (q (phi (co.φ i) + N)) (-tau (phi (co.φ i) + N)) (Phi.map (co.φ i) '' U),
                cap'.core.carrier = Phi.map (co.φ i) '' cap.core.carrier ∧
                cap'.tube = Phi.map (co.φ i) '' cap.tube ∧
                cap'.tubeMap = cap.tubeMap.trans (Phi.partialDiffeomorph (co.φ i)) ∧
                cap'.chain.count = 1 ∧
                (∀ j, cap'.chain.centers j = Phi.map (co.φ i) (d (cylinderDiagonalQuotientMap (p.1, L))) ∧
                  (∀ z : Cylinder, (cap'.chain.necks j).map z = Phi.map (co.φ i) (d (cylinderDiagonalQuotientMap (z.1, z.2 + L)))) ∧
                  cap'.chain.lo j = 0 ∧ cap'.chain.hi j = 1) ∧
                (∀ y ∈ cap'.tube, 10000 / Real.sqrt (F.S.scalar (-tau (phi (co.φ i) + N)) (q (phi (co.φ i) + N))) ≤
                  metricDistance (F.S.base.metric (-tau (phi (co.φ i) + N))) (q (phi (co.φ i) + N)) y) ∧
                ∃ Ks : CanonicalWitness F.S (2 * alpha) (2 * max r 2) Csource
                    (q (phi (co.φ i) + N)) (-tau (phi (co.φ i) + N)),
                  Ks.domain.carrier = Phi.map (co.φ i) '' U ∧
                  Ks.radius = Real.sqrt (tau (phi (co.φ i) + N) + b) * rsource ∧
                  (∃ cap'' depth, Ks.alternative = CanonicalAlternative.cap cap'' depth ∧ HEq cap'' cap') ∧
                  IsConnected (Phi.map (co.φ i) '' U)ᶜ ∧ IsCompact (closure (Phi.map (co.φ i) '' U)ᶜ) ∧
                  Nonempty (SmoothSideClosure (Phi.map (co.φ i) '' U)ᶜ (frontier (Phi.map (co.φ i) '' U))) ∧
                  range (fun z : Surgery.Topology.Sphere 2 => Phi.map (co.φ i) (d (cylinderDiagonalQuotientMap (z, L + 1)))) =
                    frontier (Phi.map (co.φ i) '' U) ∧
                  Manifold.IsSmoothEmbedding I2 I3 ∞
                    (fun z : Surgery.Topology.Sphere 2 => Phi.map (co.φ i) (d (cylinderDiagonalQuotientMap (z, L + 1)))) ∧
                  ∃ G : PartialDiffeomorph I3 I3 ThreeSpace F.M ∞,
                    Metric.closedBall (0 : ThreeSpace) 1 ⊆ G.source ∧
                    G '' Metric.ball (0 : ThreeSpace) 1 = (Phi.map (co.φ i) '' U)ᶜ ∧
                    G '' Metric.closedBall (0 : ThreeSpace) 1 = closure (Phi.map (co.φ i) '' U)ᶜ ∧
                    G '' Metric.sphere (0 : ThreeSpace) 1 = frontier (Phi.map (co.φ i) '' U) ∧
                    ∃ e : RealProjectiveThreeSpace ≃ₘ⟮I3, I3⟯ F.M,
                      (∀ z : Cylinder, z ∈ univ ×ˢ Icc (-(L + 1)) (L + 1) →
                        e (Geometry.cylinderDiagonalQuotientDiffeomorph (cylinderDiagonalQuotientMap z)).val =
                          Phi.map (co.φ i) (d (cylinderDiagonalQuotientMap z))) ∧
                      (∀ z : Cylinder, z.2 ∈ Icc (0 : ℝ) 1 →
                        e (Geometry.cylinderDiagonalQuotientDiffeomorph
                          (cylinderDiagonalQuotientMap (z.1, L + z.2))).val = cap'.tubeMap z) ∧
                      ∃ pr : ProjectivePresentation F.M,
                        (∀ a : Surgery.Topology.Sphere 3, pr.quotient a = e (realProjectiveSpaceQuotientMap a)) ∧
                        ∃ D : ThreeSpace ≃ₘ⟮I3, I3⟯ ThreeSpace,
                          D '' Metric.closedBall (0 : ThreeSpace) 1 = Metric.closedBall (0 : ThreeSpace) 1 ∧
                          (∀ z ∈ Metric.closedBall (0 : ThreeSpace) 1,
                            e (realProjectiveThreeAffineBallMap (L + 1) z) = G (D z)))))) ∧
      (∀ y : P.M, 0 < metricScalarAt (co.gInf 0) y) ∧
      IsAncientKappaSolution kappa (co.pointedFlow Phi rfl Subset.rfl) ∧
      (∀ t : ℝ, t ≤ 0 → ∀ x : P.M, ∀ v w : TangentSpace I3 x,
        (co.gInf t).inner x v w = (co.gInf 0).inner x v w -
          2 * t * ricciTensor (co.gInf 0) x v w) ∧
      (∀ a c : ℝ, a ≤ c → c ≤ 0 → ∀ K : Set P.M, IsCompact K →
        ∀ order : ℕ, ∀ eps : ℝ, 0 < eps → ∀ᶠ i in atTop,
          Nonempty (MetricComparisonOn co.gInf
            (fun s => scaleMetric (tau (phi (co.φ i) + N) + b)⁻¹
              (inv_pos.mpr (hsigma (phi (co.φ i))))
              (F.S.base.metric (-tau (phi (co.φ i) + N) +
                (tau (phi (co.φ i) + N) + b) * s)))
            (Phi.map (co.φ i)) K (Icc a c) order eps)) ∧
      (∀ K : Set P.M, IsCompact K → ∀ order : ℕ, ∀ eps : ℝ, 0 < eps → ∀ᶠ i in atTop,
        Nonempty (MetricComparisonOn (fun theta => co.gInf (1 - theta))
          (backwardScaledMetric F.S (tau (phi (co.φ i) + N)) (htau (phi (co.φ i) + N)))
          (Phi.map (co.φ i)) K (Icc (1 : ℝ) 3) order eps)) ∧
      ∃ Psi : PointedRiemannianConvergenceMaps (backwardSliceSequence F tau htau q)
          ({ P with metric := co.gInf 0 } : PointedRiemannianManifold I3)
          (fun i => phi (co.φ i) + N),
        (∀ i, Psi.partialDiffeomorph i = Phi.partialDiffeomorph (co.φ i)) ∧
        ∃ C : MetricConvergenceData Psi,
          (∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData Psi i) ∧
          (∀ i, (C.domain i).referenceMetric = (C.domain i).limitMetric) := by
  obtain ⟨b, hb, hbmem, q, N, hsigma, P, phi, Phi, R, bf, hsrc, htgt, co,
      hphi, hRP, hR, hconn, hcomplete, hsolution, hf, hscalar, hG, hflow, hcomparison, hback,
      Psi, hPsi, C, hC, href⟩ :=
    exists_poleEndpoint_strongNecks_or_quotient_tube_chains_of_not_round F hF hnotround p tau htau hescape
  obtain ⟨f, hsol, hnormal, hmass, hmasslt, hnoncompact, hmodels, hcases⟩ := hf
  let _ : ConnectedSpace P.M := hconn
  let Q : PointedRiemannianManifold.{u, 0, 0} I3 := { P with metric := co.gInf 0 }
  let PsiDirect : PointedRiemannianConvergenceMaps (backwardSliceSequence F tau htau q) Q
      (fun i => phi (co.φ i) + N) := {
    partialDiffeomorph i := Phi.partialDiffeomorph (co.φ i)
    source_exhausts := (Phi.compSubseq co.φ co.strictMono).source_exhausts
    base_mem i := Phi.base_mem (co.φ i)
    basepoint_map i := Phi.basepoint_map (co.φ i) }
  have hcompDirect : ∀ K : Set Q.M, IsCompact K → ∀ A : ℝ, 0 < A → ∀ order : ℕ,
      ∀ delta : ℝ, 0 < delta → ∀ᶠ i in atTop,
        Nonempty (MetricComparisonOn (co.pointedFlow Phi rfl Subset.rfl).S.base.metric
          (fun s => scaleMetric (tau (phi (co.φ i) + N) + b)⁻¹
            (inv_pos.mpr (hsigma (phi (co.φ i))))
            (F.S.base.metric (-tau (phi (co.φ i) + N) + (tau (phi (co.φ i) + N) + b) * s)))
          (PsiDirect.map i) K (Icc (-A) 0) order delta) := by
    intro K hK A hA order delta hdelta
    exact hcomparison (-A) 0 (by linarith) le_rfl K hK order delta hdelta
  refine ⟨b, hb, hbmem, q, N, hsigma, P, phi, Phi, R, bf, hsrc, htgt, co,
    hphi, hRP, hR, hconn, hcomplete, hsolution,
    ⟨f, hsol, hnormal, hmass, hmasslt, hnoncompact, hmodels, ?_⟩,
    hscalar, hG, hflow, hcomparison, hback, Psi, hPsi, C, hC, href⟩
  rcases hcases with hunquotiented | hantipodal | ⟨d, hd, hf, htubes⟩
  · exact Or.inl hunquotiented
  · exact Or.inr (Or.inl hantipodal)
  · refine Or.inr (Or.inr ⟨d, hd, hf, htubes, ?_⟩)
    intro alpha ha hsmall
    exact exists_diagonal_basepoint_canonical_transport_with_projective_presentation F hF tau htau q PsiDirect
      (co.pointedFlow Phi rfl Subset.rfl).S hsolution ⟨hcomplete 0 le_rfl⟩ d hd b
      (fun i => hsigma (phi (co.φ i))) hcompDirect ha hsmall

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

end

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/SelectedCompactDiagonalProjective.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/CompactAncientTopology.lean ======
section


section
set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open CanonicalNeighborhood CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact

private theorem nonempty_antipodal_projectivePlane_diffeomorph :
    Nonempty (SphereAntipodalQuotient ≃ₘ⟮𝓡 2, 𝓡 2⟯ RealProjectivePlane) := by
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  obtain ⟨e, _he⟩ := exists_antipodal_quotient_diffeomorph
    realProjectivePlaneQuotientMap
    (realProjectiveSpaceQuotientMap_isLocalDiffeomorph (E := EuclideanSpace ℝ (Fin 3)) (n := 2))
    realProjectivePlaneQuotientMap_surjective (by
      intro x y
      rw [realProjectivePlaneQuotientMap_eq_iff]
      constructor
      · rintro (h | h)
        · exact Or.inl h.symm
        · right
          apply Subtype.ext
          change (y : EuclideanSpace ℝ (Fin 3)) = -(x : EuclideanSpace ℝ (Fin 3))
          simpa only [neg_neg] using (congrArg Neg.neg h).symm
      · rintro (rfl | rfl)
        · exact Or.inl rfl
        · right
          simp)
  exact ⟨e⟩

theorem nonempty_positiveComponent_of_compact_nonround_ancientKappa
    (F : PointedFlowData.{u, 0, 0} I3 ancientTimeInterval) {kappa : ℝ}
    (hF : IsAncientKappaSolution kappa F) [CompactSpace F.M]
    (hnotround : ¬ IsShrinkingSphericalSpaceFormFlow F)
    (orient : TangentOrientationSection F.M) :
    Nonempty (PositiveComponent (univ : Set F.M)) := by
  let tau : ℕ → ℝ := fun i => (i : ℝ) + 1
  have htau (i : ℕ) : 0 < tau i := by dsimp only [tau]; positivity
  have hescape : Tendsto tau atTop atTop := tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  obtain ⟨b, hb, _hbmem, q, N, _hsigma, P, phi, Phi, _R, _bf, _hsrc, _htgt, co,
      _hphi, _hRP, _hR, _hconn, _hcomplete, _hsolution, hf, _hscalar, _hancient,
      _hflow, _hcomparison, _hback, Psi, _hPsi, _C, _hC, _href⟩ :=
    exists_poleEndpoint_strongNecks_or_diagonal_canonical_with_projective_presentation_of_not_round
      F hF hnotround F.basepoint tau htau hescape
  obtain ⟨f, _hsol, _hnormal, hmass, _hmasslt, _hnoncompact, _hmodels, hcases⟩ := hf
  rcases hcases with ⟨d, hd, hpotential, _hnecks⟩ | ⟨d, _hd, _hpotential⟩ | ⟨_d, _hd, _hpotential, _htubes, hcaps⟩
  · obtain ⟨e⟩ := nonempty_diffeomorph_sphere_of_compact_ordinary_cylinder F hF b hb F.basepoint P
      (co.gInf 0) f d (hd 0 le_rfl) hpotential hmass
    exact ⟨positiveComponentOfDiffeomorphSphereThree e⟩
  · obtain ⟨e⟩ := nonempty_antipodal_projectivePlane_diffeomorph
    exact (pointedLimit_not_antipodalProduct_diffeomorph Psi (fun _ => orient)
      ⟨(e.prodCongr (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞)).trans d⟩).elim
  · obtain ⟨_p, _hp, _L, _r, _Cmodel, _rsource, _Csource, _hL, _hpL, _hr, _hCm,
      _hrs, _hrsC, _hCs, _cap, _hcore, _htube, _hmap, _hcount, _hchain, _hfar,
      _hK, _hlim, _B, _hBc, _hUB, hcapSource⟩ := hcaps (1 / 100 : ℝ) (by norm_num) (by norm_num)
    obtain ⟨i, hi⟩ := hcapSource.exists
    obtain ⟨_hBi, _cap', _hcore', _htube', _hmap', _hcount', _hchain', _hdepth',
      _Ks, _hKs, _hrad, _hcap, _hextconn, _hextcompact, _hsmooth, _hboundary, _hemb,
      _G, _hG, _hGo, _hGc, _hGs, e, _heSlab, _heCollar, pr, _hpr, _D, _hD, _heBall⟩ := hi
    exact ⟨positiveComponentOfDiffeomorphProjective F.M pr (Diffeomorph.refl I3 F.M ∞)⟩

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

end

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/CompactAncientTopology.lean ======
