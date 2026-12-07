import Mathlib
import ChallengeDeps
import Submission.Obl.SphereFlow__PoissonSurface__weak_solution.LocalEquation
import Submission.Obl.SphereFlow__PoissonSurface__weak_solution.GlobalEquation
import Submission.Obl.SphereFlow__PoissonSurface__weak_solution.Laplacian
set_option linter.unusedVariables false

/-!
# `Submission.SphereFlow.PoissonSurface.weak_solution`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.SphereFlow__PoissonSurface__weak_solution`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/SphereFlow__PoissonSurface__weak_solution/`
belong to this obligation.
-/

open Bundle MeasureTheory UniformSpace
open scoped Manifold ContDiff

namespace Submission.Obl.SphereFlow__PoissonSurface__weak_solution

set_option maxHeartbeats 1000000

theorem _root_.Submission.SphereFlow.PoissonSurface.weak_solution : ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [ModelWithCorners.Boundaryless I] [T2Space M] [CompactSpace M] [ConnectedSpace M] (g₀ : Bundle.RiemannianMetric (TangentSpace I : M → Type _)), Module.finrank ℝ E = 2 → ContMDiff I (ModelWithCorners.prod I (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : M => Bundle.TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g₀.inner x)) → ∀ (cov : CovariantDerivative I E (TangentSpace I : M → Type _)), CovariantDerivative.ContMDiffCovariantDerivative cov ((⊤ : ℕ∞) : WithTop ℕ∞) → cov.torsion = 0 → @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _ (Bundle.RiemannianBundle.mk g₀) cov → ∀ [MeasurableSpace M] [BorelSpace M] [MeasurableSpace E] [BorelSpace E], (fun (Sm : (M → ℝ) → Prop) (Pair : (M → ℝ) → (M → ℝ) → (M → ℝ) → Prop) (Lap : (M → ℝ) → (M → ℝ) → Prop) (ν : MeasureTheory.Measure E) => ∀ μ : MeasureTheory.Measure M, MeasureTheory.IsFiniteMeasure μ → (∀ x₀ : M, (fun φ : PartialEquiv M E => ∃ (ρ : E → ℝ) (Q : E → (E →L[ℝ] ℝ) →L[ℝ] E), ContDiffOn ℝ (⊤ : ℕ∞) ρ φ.target ∧ (∀ y ∈ φ.target, 0 < ρ y) ∧ MeasureTheory.Measure.map φ (μ.restrict φ.source) = (ν.restrict φ.target).withDensity (fun y => ENNReal.ofReal (ρ y)) ∧ ContDiffOn ℝ (⊤ : ℕ∞) Q φ.target ∧ (∀ y ∈ φ.target, ∀ ℓ ℓ' : E →L[ℝ] ℝ, ℓ' (Q y ℓ) = ℓ (Q y ℓ')) ∧ (∀ y ∈ φ.target, ∀ ℓ : E →L[ℝ] ℝ, ℓ ≠ 0 → 0 < ℓ (Q y ℓ)) ∧ ∀ a b P : M → ℝ, Sm a → Sm b → Pair a b P → ∀ x ∈ φ.source, P x = fderiv ℝ (fun y => b (φ.symm y)) (φ x) (Q (φ x) (fderiv ℝ (fun y => a (φ.symm y)) (φ x)))) (extChartAt I x₀)) → (∀ u w L P : M → ℝ, Sm u → Sm w → Lap w L → Pair u w P → ∫ x, u x * L x ∂μ = -∫ x, P x ∂μ) → (∃ C : ℝ, 0 < C ∧ ∀ u P : M → ℝ, Sm u → Pair u u P → ∫ x, u x ∂μ = 0 → ∫ x, u x ^ 2 ∂μ ≤ C * ∫ x, P x ∂μ) → ∀ f : M → ℝ, Sm f → ∫ x, f x ∂μ = 0 → ∃ u : M → ℝ, MeasureTheory.MemLp u 2 μ ∧ (∀ h L : M → ℝ, Sm h → Lap h L → ∫ x, u x * L x ∂μ = ∫ x, f x * h x ∂μ) ∧ (∀ x₀ : M, (fun φ : PartialEquiv M E => ∃ (A : E → (E →L[ℝ] ℝ) →L[ℝ] E) (F : E → ℝ) (G : E → E →L[ℝ] ℝ), ContDiffOn ℝ (⊤ : ℕ∞) A φ.target ∧ (∀ y ∈ φ.target, ∀ ℓ : E →L[ℝ] ℝ, ℓ ≠ 0 → 0 < ℓ (A y ℓ)) ∧ ContDiffOn ℝ (⊤ : ℕ∞) F φ.target ∧ (∀ K : Set E, IsCompact K → K ⊆ φ.target → MeasureTheory.MemLp (fun y => u (φ.symm y)) 2 (ν.restrict K)) ∧ (∀ K : Set E, IsCompact K → K ⊆ φ.target → MeasureTheory.MemLp G 2 (ν.restrict K)) ∧ (∀ ψ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ φ.target → (∀ v : E, ∫ y, u (φ.symm y) * fderiv ℝ ψ y v ∂ν = -∫ y, G y v * ψ y ∂ν) ∧ ∫ y, fderiv ℝ ψ y (A y (G y)) ∂ν = -∫ y, F y * ψ y ∂ν)) (extChartAt I x₀))) (fun u => ContMDiff I (modelWithCornersSelf ℝ ℝ) (⊤ : ℕ∞) u) (fun u w P => ∀ (x : M) (e₁ e₂ : TangentSpace I x), g₀.inner x e₁ e₁ = (1 : ℝ) → g₀.inner x e₂ e₂ = (1 : ℝ) → g₀.inner x e₁ e₂ = (0 : ℝ) → P x = mvfderiv I u x e₁ * mvfderiv I w x e₁ + mvfderiv I u x e₂ * mvfderiv I w x e₂) (fun w L => ∀ (X Y : (x : M) → TangentSpace I x), ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (Y x)) → ∀ (x : M), g₀.inner x (X x) (X x) = (1 : ℝ) → g₀.inner x (Y x) (Y x) = (1 : ℝ) → g₀.inner x (X x) (Y x) = (0 : ℝ) → ((mvfderiv I (fun y : M => mvfderiv I w y (X y)) x (X x) - mvfderiv I w x (cov X x (X x))) + (mvfderiv I (fun y : M => mvfderiv I w y (Y y)) x (Y x) - mvfderiv I w x (cov Y x (Y x)))) = L x) MeasureTheory.Measure.addHaar := by
  classical
  intro E _ _ _ _ H _ I M _ _ _ _ _ _ _ g₀ hdim hg cov hcov htor hmet
    _ _ _ _ μ hμ hV hgreen hP f hf hf0
  letI : IsFiniteMeasure μ := hμ
  letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g₀⟩
  letI : IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _) :=
    ⟨g₀.inner, hg, fun _ _ _ => rfl⟩
  have hLC : cov.IsLeviCivitaConnection :=
    Submission.Seed.SphereBridge.isLeviCivitaConnection cov htor hmet
  have hpframe : ∀ a b : M → ℝ, ∀ (x : M) (e₁ e₂ : TangentSpace I x),
      g₀.inner x e₁ e₁ = 1 → g₀.inner x e₂ e₂ = 1 → g₀.inner x e₁ e₂ = 0 →
      pairing (I := I) a b x = mvfderiv I a x e₁ * mvfderiv I b x e₁ +
        mvfderiv I a x e₂ * mvfderiv I b x e₂ :=
    pairing_frame hdim
  obtain ⟨C, hC, hP⟩ := hP
  have hP' : ∀ a : EnergyTest I μ, (∫ x, a.1 x ^ 2 ∂μ) ≤ C * energy I μ a.1 a.1 :=
    fun a => hP a.1 (pairing (I := I) a.1 a.1) a.2.1 (hpframe a.1 a.1) a.2.2
  let f₀ : EnergyTest I μ := ⟨f, hf, hf0⟩
  let J := energyToL2 I μ C hC.le hP'
  let z := variationalVector J (J f₀)
  let u := energyExtension J z
  refine ⟨(u : M → ℝ), Lp.memLp u, ?_, ?_⟩
  · intro h L hh hL
    have hL' : IsFrameLaplacian cov h L := hL
    apply variational_transposed C hC.le hP' f₀ hh (hL'.continuous hLC hdim hh)
    intro a
    exact hgreen a.1 h L (pairing (I := I) a.1 h) a.2.1 hh hL (hpframe a.1 h)
  · intro x₀
    obtain ⟨ρ, Q, hρ, hρpos, hmap, hQ, hQsymm, hQpos, hpair⟩ := hV x₀
    let d : ChartEnergyData (I := I) μ x₀ := {
      density := ρ
      inverseMetric := Q
      density_smooth := hρ
      density_pos := hρpos
      map_density := hmap
      inverseMetric_smooth := hQ
      inverseMetric_symm := hQsymm
      inverseMetric_pos := hQpos
      pairing_eq := by
        intro a b ha hb y hy
        have heq := hpair a b (pairing (I := I) a b) ha hb (hpframe a b)
          ((extChartAt I x₀).symm y) ((extChartAt I x₀).map_target hy)
        rw [(extChartAt I x₀).right_inv hy] at heq
        rw [chartDiff_eq_fderiv x₀ ha hy, chartDiff_eq_fderiv x₀ hb hy]
        exact heq }
    obtain ⟨G, hGeq, hG⟩ := d.exists_local_gradient z
    have hA : ContDiffOn ℝ ∞ (fun y => ρ y • Q y) (extChartAt I x₀).target := by
      letI : IsBoundedSMul ℝ ((E →L[ℝ] ℝ) →L[ℝ] E) :=
        IsBoundedSMul.of_norm_smul_le (α := ℝ) (β := (E →L[ℝ] ℝ) →L[ℝ] E) (by
          intro c L
          apply ContinuousLinearMap.opNorm_le_bound _
            (mul_nonneg (norm_nonneg c) (norm_nonneg L))
          intro v
          change ‖c • L v‖ ≤ _
          rw [norm_smul, mul_assoc]
          exact mul_le_mul_of_nonneg_left (L.le_opNorm v) (norm_nonneg c))
      exact hρ.smul hQ
    refine ⟨fun y => ρ y • Q y, fun y => ρ y * f ((extChartAt I x₀).symm y), G,
      hA, ?_, ?_, ?_, hG, ?_⟩
    · intro y hy ℓ hℓ
      change 0 < ℓ (ρ y • Q y ℓ)
      rw [map_smul, smul_eq_mul]
      exact mul_pos (hρpos y hy) (hQpos y hy ℓ hℓ)
    · exact hρ.mul
        (Submission.Obl.SphereFlow__SurfaceParabolic__unique_on_overlap.contDiffOn_comp_extChartAt_symm
          x₀ hf)
    · intro K hK hKT
      exact d.localValue_memLp hK hKT u
    · intro ψ hψ hψc hψT
      exact ⟨d.completion_ibp C hC.le hP' z hGeq hψ hψc hψT,
        d.variational_local_equation C hC.le hP' f₀ hGeq hψ hψc hψT⟩

end Submission.Obl.SphereFlow__PoissonSurface__weak_solution
