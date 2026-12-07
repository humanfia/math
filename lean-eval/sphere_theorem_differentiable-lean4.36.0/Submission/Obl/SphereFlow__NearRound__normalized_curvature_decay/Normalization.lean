import Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay.FlowRescale
import Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay.CurvatureRescale

open Bundle Set
open scoped Manifold ContDiff

namespace Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay

open Submission.Obl.SphereFlow__Ricci__maximalize_classical_flow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M]

/-- A canonical polynomial extinction profile gives an immortal normalized
flow with exponential sectional decay. The normalization is constant in time. -/
theorem exponential_normalization (hn : 3 ≤ Module.finrank ℝ E)
    (T : ℝ) (g : ℝ → RiemannianMetric (TangentSpace I : M → Type _))
    (D : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _))
    (R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E)
    (hT : 0 < T) (hF : Flow I M (T : WithTop ℝ) g D R)
    (P σ : ℝ) (hP : 0 < P) (hσ : 0 < σ)
    (hK : ∀ s ∈ Ico (0 : ℝ) T, ∀ X Y : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X x)) →
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Y x)) →
      ∀ x : M, (g s).inner x (X x) (X x) = 1 → (g s).inner x (Y x) (Y x) = 1 →
      (g s).inner x (X x) (Y x) = 0 →
      |(T - s) * (g s).inner x (LeanEval.Geometry.SphereTheorem.curv (D s) X Y Y x)
        (X x) - 1 / (2 * ((Module.finrank ℝ E : ℝ) - 1))| ≤ P * (T - s) ^ σ) :
    ∃ (gN : ℝ → RiemannianMetric (TangentSpace I : M → Type _))
      (DN : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _))
      (ρ : ℝ → ℝ) (κ C μ : ℝ),
      gN 0 = g 0 ∧ 0 < κ ∧ 0 < C ∧ 0 < μ ∧
      ContDiffOn ℝ ∞ ρ (Ici (0 : ℝ)) ∧
      (∀ X Y : (x : M) → TangentSpace I x,
        ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X x)) →
        ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Y x)) →
        ContMDiffOn ((modelWithCornersSelf ℝ ℝ).prod I) (modelWithCornersSelf ℝ ℝ) ∞
          (fun p : ℝ × M => (gN p.1).inner p.2 (X p.2) (Y p.2)) (Ici 0 ×ˢ univ)) ∧
      (∀ t ∈ Ici (0 : ℝ), CovariantDerivative.ContMDiffCovariantDerivative (DN t) ∞ ∧
        (DN t).torsion = 0 ∧
        @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
          (RiemannianBundle.mk (gN t)) (DN t)) ∧
      (∀ t ∈ Ici (0 : ℝ), ∀ X Y : (x : M) → TangentSpace I x,
        ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X x)) →
        ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Y x)) →
        ∀ e : Fin (Module.finrank ℝ E) → (x : M) → TangentSpace I x,
        (∀ i, ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (e i x))) →
        ∀ x : M, (∀ i j, (gN t).inner x (e i x) (e j x) = if i = j then 1 else 0) →
        HasDerivWithinAt (fun s => (gN s).inner x (X x) (Y x))
          (-2 * (∑ i, (gN t).inner x
            (LeanEval.Geometry.SphereTheorem.curv (DN t) (e i) X Y x) (e i x)) +
            2 * ρ t * (gN t).inner x (X x) (Y x)) (Ici 0) t) ∧
      (∀ t ∈ Ici (0 : ℝ), |ρ t - ((Module.finrank ℝ E : ℝ) - 1) * κ| ≤
        C * Real.exp (-μ * t)) ∧
      (∀ t ∈ Ici (0 : ℝ), ∀ X Y : (x : M) → TangentSpace I x,
        ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X x)) →
        ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Y x)) →
        ∀ x : M, (gN t).inner x (X x) (X x) = 1 → (gN t).inner x (Y x) (Y x) = 1 →
        (gN t).inner x (X x) (Y x) = 0 →
        |(gN t).inner x (LeanEval.Geometry.SphereTheorem.curv (DN t) X Y Y x) (X x) - κ| ≤
          C * Real.exp (-μ * t)) := by
  have hnR : (3 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by exact_mod_cast hn
  have hn1 : 0 < (Module.finrank ℝ E : ℝ) - 1 := by linarith
  have hcoeff : 0 < 1 / (2 * ((Module.finrank ℝ E : ℝ) - 1)) := by positivity
  have hC : 0 < P * T ^ σ / T := div_pos (mul_pos hP (Real.rpow_pos_of_pos hT σ)) hT
  have hρ : 1 / (2 * T) = ((Module.finrank ℝ E : ℝ) - 1) *
      ((1 / (2 * ((Module.finrank ℝ E : ℝ) - 1))) / T) := by
    field_simp
  have hD := hF.2
  simp only [WithTop.coe_lt_coe] at hD
  have hKpt (s : ℝ) (hs : s ∈ Ico 0 T) (x : M) (u v : TangentSpace I x)
      (hu : (g s).inner x u u = 1) (hv : (g s).inner x v v = 1)
      (huv : (g s).inner x u v = 0) :
      |(T - s) * (g s).inner x (R s x u v v) u -
        1 / (2 * ((Module.finrank ℝ E : ℝ) - 1))| ≤ P * (T - s) ^ σ := by
    obtain ⟨X, hX, rfl⟩ := Submission.Seed.SphereBridge.exists_smooth_vectorField_eq u
    obtain ⟨Y, hY, rfl⟩ := Submission.Seed.SphereBridge.exists_smooth_vectorField_eq v
    rw [(hD s hs).2.2.2.1 X Y Y hX hY hY x]
    exact hK s hs X Y hX hY x hu hv huv
  obtain ⟨hjoint, hconn, hevol⟩ := extinctionMetric_flow hT g D R hF
  refine ⟨extinctionMetric T g, (fun t => D (extinctionTime T t)), (fun _ => 1 / (2 * T)),
    (1 / (2 * ((Module.finrank ℝ E : ℝ) - 1))) / T, P * T ^ σ / T, σ / T,
    extinctionMetric_zero T g, div_pos hcoeff hT, hC, div_pos hσ hT,
    contDiffOn_const, hjoint, hconn, hevol, ?_, ?_⟩
  · intro t ht
    rw [hρ, sub_self, abs_zero]
    exact mul_nonneg hC.le (Real.exp_pos _).le
  · intro t ht X Y hX hY x hu hv huv
    rw [← (hD _ (extinctionTime_mem hT ht)).2.2.2.1 X Y Y hX hY hY x]
    exact extinctionMetric_sectional_decay hT g R _ P σ hKpt ht x (X x) (Y x) hu hv huv

end Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay
