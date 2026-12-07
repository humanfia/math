import Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations.DiskNormalJets
import Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations.ConformalDiskIntegrals
import Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations.ConformalCurvature
import Submission.Obl.SphereFlow__conformal_surface_rounding

open Set Filter Bundle MeasureTheory CovariantDerivative LeanEval.Geometry.SphereTheorem
open scoped Topology Manifold ContDiff

namespace Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations

open Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound
  (diskGram)

open Submission.Obl.SphereFlow__conformal_surface_rounding

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [ModelWithCorners.Boundaryless I] [CompactSpace M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

variable (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov ∞]

/-- First and second normal variations for the exact conformally weighted disk integrals. -/
theorem exists_conformal_embeddedDisk_normal_variation
    (hdim : Module.finrank ℝ E = 2) (htor : cov.torsion = 0)
    (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible cov)
    {u K : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u)
    (hL : ∀ X Y : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X x)) →
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Y x)) →
      ∀ x : M, inner ℝ (X x) (X x) = 1 → inner ℝ (Y x) (Y x) = 1 →
        inner ℝ (X x) (Y x) = 0 →
      (mvfderiv I (fun y => mvfderiv I u y (X y)) x (X x) - mvfderiv I u x (cov X x (X x))) +
      (mvfderiv I (fun y => mvfderiv I u y (Y y)) x (Y x) - mvfderiv I u x (cov Y x (Y x))) =
        inner ℝ (curv cov X Y Y x) (X x) - K x * Real.exp (2 * u x))
    (F : EmbeddedDisk I M) :
    ∃ Γ : ℝ → EmbeddedDisk I M, Γ 0 = F ∧
      ContDiffAt ℝ ∞ (fun r => diskArea (I := I) RiemannianBundle.g u (Γ r).val) 0 ∧
      ContDiffAt ℝ ∞ (fun r => diskLength (I := I) RiemannianBundle.g u (Γ r).val) 0 ∧
      HasDerivAt (fun r => diskArea (I := I) RiemannianBundle.g u (Γ r).val)
        (diskLength (I := I) RiemannianBundle.g u F.val) 0 ∧
      HasDerivAt (fun r => diskLength (I := I) RiemannianBundle.g u (Γ r).val)
        (2 * Real.pi - ∫ p in {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1},
          K (F.val p) * Real.exp (2 * u (F.val p)) * Real.sqrt
            (diskGram (I := I) RiemannianBundle.g F.val p (1, 0) (1, 0) *
              diskGram (I := I) RiemannianBundle.g F.val p (0, 1) (0, 1) -
              diskGram (I := I) RiemannianBundle.g F.val p (1, 0) (0, 1) ^ 2)) 0 ∧
      HasDerivAt (deriv (fun r => diskArea (I := I) RiemannianBundle.g u (Γ r).val))
        (2 * Real.pi - ∫ p in {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1},
          K (F.val p) * Real.exp (2 * u (F.val p)) * Real.sqrt
            (diskGram (I := I) RiemannianBundle.g F.val p (1, 0) (1, 0) *
              diskGram (I := I) RiemannianBundle.g F.val p (0, 1) (0, 1) -
              diskGram (I := I) RiemannianBundle.g F.val p (1, 0) (0, 1) ^ 2)) 0 ∧
      HasDerivAt (deriv (fun r => diskLength (I := I) RiemannianBundle.g u (Γ r).val))
        (-(∫ θ in (0 : ℝ)..(2 * Real.pi), K (F.val (Real.cos θ, Real.sin θ)) *
          Real.exp (u (F.val (Real.cos θ, Real.sin θ))) *
          Real.sqrt (diskGram (I := I) RiemannianBundle.g F.val (Real.cos θ, Real.sin θ)
            (-Real.sin θ, Real.cos θ) (-Real.sin θ, Real.cos θ)))) 0 := by
  let g₀ : Bundle.RiemannianMetric (TangentSpace I : M → Type _) := RiemannianBundle.g
  let g₁ := confMetric I u
  let cov₁ := confCov I cov u
  have hg₁ := confMetric_contMDiff (I := I) hu
  have ht₁ := confCov_torsion cov u htor
  have hm₁ := confCov_compat cov hu hmet
  have hc₁ := Submission.SphereFlow.connection_regularity g₁ hg₁ cov₁ ht₁ hm₁
  letI : ContMDiffCovariantDerivative cov₁ ∞ := hc₁
  have hK₁ : ∀ X Y : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X x)) →
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Y x)) →
      ∀ x : M, g₁.inner x (X x) (X x) = 1 → g₁.inner x (Y x) (Y x) = 1 →
        g₁.inner x (X x) (Y x) = 0 → g₁.inner x (curv cov₁ X Y Y x) (X x) = K x := by
    intro X Y hX hY x hXX hYY hXY
    exact conformal_curvature_of_frame_hessian cov hdim htor hmet hu hL hX hY x hXX hYY hXY
  have heA (P : ℝ × ℝ → M) : diskArea g₁ (fun _ : M => 0) P = diskArea g₀ u P := by
    have h := diskArea_confMetric (I := I) u (fun _ : M => (0 : ℝ)) P
    have hz : u + (fun _ : M => (0 : ℝ)) = u := by funext x; simp
    rw [hz] at h
    exact h
  have heL (P : ℝ × ℝ → M) : diskLength g₁ (fun _ : M => 0) P = diskLength g₀ u P := by
    have h := diskLength_confMetric (I := I) u (fun _ : M => (0 : ℝ)) P
    have hz : u + (fun _ : M => (0 : ℝ)) = u := by funext x; simp
    rw [hz] at h
    exact h
  have heK : (∫ p in {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1}, K (F.val p) *
      Real.sqrt (diskGram g₁ F.val p (1, 0) (1, 0) * diskGram g₁ F.val p (0, 1) (0, 1) -
        diskGram g₁ F.val p (1, 0) (0, 1) ^ 2)) =
      ∫ p in {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1}, K (F.val p) * Real.exp (2 * u (F.val p)) *
      Real.sqrt (diskGram g₀ F.val p (1, 0) (1, 0) * diskGram g₀ F.val p (0, 1) (0, 1) -
        diskGram g₀ F.val p (1, 0) (0, 1) ^ 2) := by
    apply setIntegral_congr_fun isCompact_diskDomain.measurableSet
    intro p hp
    dsimp only [g₁]
    rw [diskAreaDensity_confMetric]
    exact mul_assoc _ _ _ |>.symm
  have heKb : (∫ θ in (0 : ℝ)..(2 * Real.pi), K (F.val (Real.cos θ, Real.sin θ)) *
      Real.sqrt (diskGram g₁ F.val (Real.cos θ, Real.sin θ)
        (-Real.sin θ, Real.cos θ) (-Real.sin θ, Real.cos θ))) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), K (F.val (Real.cos θ, Real.sin θ)) *
        Real.exp (u (F.val (Real.cos θ, Real.sin θ))) *
        Real.sqrt (diskGram g₀ F.val (Real.cos θ, Real.sin θ)
          (-Real.sin θ, Real.cos θ) (-Real.sin θ, Real.cos θ)) := by
    apply intervalIntegral.integral_congr
    intro θ _
    dsimp only [g₁]
    rw [diskLengthDensity_confMetric]
    exact mul_assoc _ _ _ |>.symm
  letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g₁⟩
  letI : IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _) :=
    ⟨g₁.inner, hg₁, fun _ _ _ => rfl⟩
  obtain ⟨Γ, hΓ, hA, hL', hdA, hdL, hdA₂, hdL₂⟩ :=
    exists_embeddedDisk_normal_variation cov₁ hg₁ hdim ht₁ hm₁ K hK₁ F
  change ContDiffAt ℝ ∞ (fun r => diskArea g₁ (fun _ : M => 0) (Γ r).val) 0 at hA
  change ContDiffAt ℝ ∞ (fun r => diskLength g₁ (fun _ : M => 0) (Γ r).val) 0 at hL'
  change HasDerivAt (fun r => diskArea g₁ (fun _ : M => 0) (Γ r).val)
    (diskLength g₁ (fun _ : M => 0) F.val) 0 at hdA
  change HasDerivAt (fun r => diskLength g₁ (fun _ : M => 0) (Γ r).val)
    (2 * Real.pi - ∫ p in {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1}, K (F.val p) *
      Real.sqrt (diskGram g₁ F.val p (1, 0) (1, 0) * diskGram g₁ F.val p (0, 1) (0, 1) -
        diskGram g₁ F.val p (1, 0) (0, 1) ^ 2)) 0 at hdL
  change HasDerivAt (deriv (fun r => diskArea g₁ (fun _ : M => 0) (Γ r).val))
    (2 * Real.pi - ∫ p in {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1}, K (F.val p) *
      Real.sqrt (diskGram g₁ F.val p (1, 0) (1, 0) * diskGram g₁ F.val p (0, 1) (0, 1) -
        diskGram g₁ F.val p (1, 0) (0, 1) ^ 2)) 0 at hdA₂
  change HasDerivAt (deriv (fun r => diskLength g₁ (fun _ : M => 0) (Γ r).val))
    (-(∫ θ in (0 : ℝ)..(2 * Real.pi), K (F.val (Real.cos θ, Real.sin θ)) *
      Real.sqrt (diskGram g₁ F.val (Real.cos θ, Real.sin θ)
        (-Real.sin θ, Real.cos θ) (-Real.sin θ, Real.cos θ)))) 0 at hdL₂
  simp only [heA, heL] at hA hL' hdA hdL hdA₂ hdL₂
  rw [heK] at hdL hdA₂
  rw [heKb] at hdL₂
  exact ⟨Γ, hΓ, hA, hL', hdA, hdL, hdA₂, hdL₂⟩

end Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations
