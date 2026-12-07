import Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations.DiskCurvatureDensity
import Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations.DiskBoundaryFrame
import Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations.PlanarGaussBonnet

open Set Filter Bundle MeasureTheory CovariantDerivative LeanEval.Geometry.SphereTheorem
open scoped Topology Manifold ContDiff

namespace Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations

open Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound
  (diskGram SurfaceFrame frameConnection contMDiffOn_frameConnection_apply partialChartField contMDiffOn_partialChartField partialChartField_apply)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

variable (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov ∞]
  {φ : PartialDiffeomorph 𝓘(ℝ, ℝ × ℝ) I (ℝ × ℝ) M ∞}
  {s : SurfaceFrame (I := I) φ.target}

lemma contDiffOn_chart_frameConnection (v : ℝ × ℝ) :
    ContDiffOn ℝ ∞ ((fun x => frameConnection cov s x (partialChartField φ v x)) ∘ φ)
      φ.source :=
  ((contMDiffOn_frameConnection_apply cov φ.open_target s (contMDiffOn_partialChartField φ v)).comp
    φ.contMDiffOn_toFun (fun p hp => φ.map_source hp)).contDiffOn

set_option backward.isDefEq.respectTransparency false in
lemma frameConnection_chart_tangent {p : ℝ × ℝ} (hp : p ∈ φ.source) (v : ℝ × ℝ) :
    frameConnection cov s (φ p) (mfderiv 𝓘(ℝ, ℝ × ℝ) I φ p v) =
      frameConnection cov s (φ p) (partialChartField φ (1, 0) (φ p)) * v.1 +
        frameConnection cov s (φ p) (partialChartField φ (0, 1) (φ p)) * v.2 := by
  rw [partialChartField_apply φ hp, partialChartField_apply φ hp]
  let L := mfderiv 𝓘(ℝ, ℝ × ℝ) I φ p
  have hv : v = v.1 • ((1, 0) : ℝ × ℝ) + v.2 • (0, 1) := by ext <;> simp
  have hL : L v = v.1 • L (1, 0) + v.2 • L (0, 1) := by
    calc
      L v = L (v.1 • ((1, 0) : ℝ × ℝ) + v.2 • (0, 1)) := congrArg L hv
      _ = _ := by rw [map_add, map_smul, map_smul]
  change inner ℝ (cov s.first (φ p) (L v)) (s.second (φ p)) = _
  rw [hL, map_add, map_smul, map_smul, inner_add_left,
    real_inner_smul_left, real_inner_smul_left]
  dsimp only [frameConnection]
  ring

set_option maxHeartbeats 20000000 in
/-- Disk Gauss--Bonnet with the genuine manifold curvature and the boundary
angular speed plus its Levi-Civita connection term. -/
theorem IsSymmetricChartFrame.gaussBonnet (hs : IsSymmetricChartFrame φ s)
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hdim : Module.finrank ℝ E = 2)
    (hD : {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1} ⊆ φ.source) :
    let a := frameBoundaryFirst φ s
    let b := frameBoundarySecond φ s
    (∫ p in {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1},
      SurfaceFrame.gaussianCurvature cov s (φ p) *
        Real.sqrt (diskGram (I := I) RiemannianBundle.g φ p (1, 0) (1, 0) *
          diskGram (I := I) RiemannianBundle.g φ p (0, 1) (0, 1) -
          diskGram (I := I) RiemannianBundle.g φ p (1, 0) (0, 1) ^ 2)) +
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        (a θ * deriv b θ - b θ * deriv a θ) / (a θ ^ 2 + b θ ^ 2) +
          frameConnection cov s (φ (Real.cos θ, Real.sin θ))
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I φ (Real.cos θ, Real.sin θ)
              (-Real.sin θ, Real.cos θ))) = 2 * Real.pi := by
  intro a b
  let P := ((fun x => frameConnection cov s x (partialChartField φ (1, 0) x)) ∘ φ)
  let Q := ((fun x => frameConnection cov s x (partialChartField φ (0, 1) x)) ∘ φ)
  have hP : ContDiffOn ℝ 2 P φ.source := (contDiffOn_chart_frameConnection cov (1, 0)).of_le (by simp)
  have hQ : ContDiffOn ℝ 2 Q φ.source := (contDiffOn_chart_frameConnection cov (0, 1)).of_le (by simp)
  have hbdata := hs.boundary_data hD
  have hperiod (Y : (x : M) → TangentSpace I x) :
      inner ℝ (Y (φ (Real.cos (2 * Real.pi), Real.sin (2 * Real.pi))))
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I φ (Real.cos (2 * Real.pi), Real.sin (2 * Real.pi))
            (-Real.sin (2 * Real.pi), Real.cos (2 * Real.pi))) =
        inner ℝ (Y (φ (Real.cos 0, Real.sin 0)))
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I φ (Real.cos 0, Real.sin 0) (-Real.sin 0, Real.cos 0)) := by
    let f : (ℝ × ℝ) → (ℝ × ℝ) → ℝ := fun p v =>
      inner ℝ (Y (φ p)) (mfderiv 𝓘(ℝ, ℝ × ℝ) I φ p v)
    change f (Real.cos (2 * Real.pi), Real.sin (2 * Real.pi))
        (-Real.sin (2 * Real.pi), Real.cos (2 * Real.pi)) =
      f (Real.cos 0, Real.sin 0) (-Real.sin 0, Real.cos 0)
    congr 1 <;> simp
  have hGB := planar_gaussBonnet_connection φ.open_source hD hP hQ
    (hbdata.1.of_le (by simp)) (hbdata.2.1.of_le (by simp))
    (hperiod s.first) (hperiod s.second) (fun θ _ => hbdata.2.2 θ)
  have harea : (∫ p in {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1},
      SurfaceFrame.gaussianCurvature cov s (φ p) *
        Real.sqrt (diskGram (I := I) RiemannianBundle.g φ p (1, 0) (1, 0) *
          diskGram (I := I) RiemannianBundle.g φ p (0, 1) (0, 1) -
          diskGram (I := I) RiemannianBundle.g φ p (1, 0) (0, 1) ^ 2)) =
      ∫ p in {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1},
        fderiv ℝ P p (0, 1) - fderiv ℝ Q p (1, 0) := by
    apply setIntegral_congr_fun isCompact_diskDomain.measurableSet
    intro p hp
    exact (hs.connection_curl cov htor hmet hdim (hD hp)).symm
  rw [harea]
  convert hGB using 1
  congr 1
  apply intervalIntegral.integral_congr
  intro θ hθ
  dsimp only [a, b]
  congr 1
  have hp : (Real.cos θ, Real.sin θ) ∈ φ.source := hD (Real.cos_sq_add_sin_sq θ).le
  exact frameConnection_chart_tangent cov (s := s) hp (-Real.sin θ, Real.cos θ)

end Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations
