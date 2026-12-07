import Mathlib
import ChallengeDeps
import Submission.Obl.SphereFlow__ThreeD__initial_ricci_positive
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow
import Submission.Obl.SphereFlow__Ricci__maximalize_classical_flow
import Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime
import Submission.Obl.SphereFlow__ThreeD__bounded_ricci_flow_extension
set_option linter.unusedVariables false

/-!
# `Submission.SphereFlow.ThreeD.finite_maximal_ricci_flow`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.SphereFlow__ThreeD__finite_maximal_ricci_flow`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/SphereFlow__ThreeD__finite_maximal_ricci_flow/`
belong to this obligation.
-/

theorem Submission.SphereFlow.ThreeD.finite_maximal_ricci_flow : ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [ModelWithCorners.Boundaryless I] [T2Space M] [CompactSpace M] [ConnectedSpace M] (g₀ : Bundle.RiemannianMetric (TangentSpace I : M → Type _)), Module.finrank ℝ E = 3 → ContMDiff I (ModelWithCorners.prod I (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) (⊤ : ℕ∞) (fun x => Bundle.TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g₀.inner x)) → ∀ (cov : CovariantDerivative I E (TangentSpace I : M → Type _)), CovariantDerivative.ContMDiffCovariantDerivative cov (⊤ : ℕ∞) → cov.torsion = 0 → @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _ (Bundle.RiemannianBundle.mk g₀) cov → (∀ (X Y : (x : M) → TangentSpace I x), ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x => Bundle.TotalSpace.mk' E x (Y x)) → ∀ x, g₀.inner x (X x) (X x) = 1 → g₀.inner x (Y x) (Y x) = 1 → g₀.inner x (X x) (Y x) = 0 → 0 < g₀.inner x (LeanEval.Geometry.SphereTheorem.curv cov X Y Y x) (X x)) → ∃ (T : ℝ) (g : ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _)) (c : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)) (R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E), 0 < T ∧ g 0 = g₀ ∧ (∀ x (v : TangentSpace I x), v ≠ 0 → 0 < LinearMap.trace ℝ E (((R 0 x).flip v).flip v)) ∧ ContMDiffOn (ModelWithCorners.prod (modelWithCornersSelf ℝ ℝ) I) (ModelWithCorners.prod I (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) (⊤ : ℕ∞) (fun p : ℝ × M => @Bundle.TotalSpace.mk' M (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (E →L[ℝ] E →L[ℝ] ℝ) p.2 ((g p.1).inner p.2)) (Set.prod (Set.Ico 0 T) Set.univ) ∧ (∀ t ∈ Set.Ico 0 T, CovariantDerivative.ContMDiffCovariantDerivative (c t) (⊤ : ℕ∞) ∧ (c t).torsion = 0 ∧ @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _ (Bundle.RiemannianBundle.mk (g t)) (c t) ∧ (∀ X Y Z : (x : M) → TangentSpace I x, ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x => Bundle.TotalSpace.mk' E x (Y x)) → ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x => Bundle.TotalSpace.mk' E x (Z x)) → ∀ x, R t x (X x) (Y x) (Z x) = LeanEval.Geometry.SphereTheorem.curv (c t) X Y Z x) ∧ (∀ x (v : TangentSpace I x), HasDerivWithinAt (fun s => (g s).inner x v v) (-2 * LinearMap.trace ℝ E (((R t x).flip v).flip v)) (Set.Ico 0 T) t)) ∧ (¬ ∃ B : ℝ, ∀ t ∈ Set.Ico 0 T, ∀ x (v : TangentSpace I x), |LinearMap.trace ℝ E (((R t x).flip v).flip v)| ≤ B * (g t).inner x v v) := by
  intro E _ _ _ _ H _ I M _ _ _ _ _ _ _ g₀ hdim hg₀ cov hcov htor hmet hsec
  have hshort := Submission.SphereFlow.Ricci.short_time_classical_flow g₀ hg₀
  obtain ⟨L, g, c, R, hL, hgzero, hflow, hmax⟩ :=
    Submission.SphereFlow.Ricci.maximalize_classical_flow g₀ hshort
  have hzero : (0 : ℝ) ∈ {t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < L} :=
    ⟨le_rfl, by simpa using hL⟩
  obtain ⟨hc, hct, hcm, hR, _⟩ := hflow.2 0 hzero
  have hcm₀ : @LeanEval.Geometry.SphereTheorem.IsMetricCompatible
      E _ _ H _ I M _ _ _ (Bundle.RiemannianBundle.mk g₀) (c 0) := by
    cases hgzero
    exact hcm
  have hRic := Submission.SphereFlow.ThreeD.initial_ricci_positive
    g₀ hdim hg₀ cov hcov htor hmet hsec (c 0) (R 0) hc hct hcm₀ hR
  obtain ⟨T, hT⟩ := Submission.SphereFlow.ThreeD.positive_ricci_finite_lifetime
    L g c R hdim hL hflow hRic
  subst L
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hL
  have hdomain : {t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < (T : WithTop ℝ)} =
      Set.Ico 0 T := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_Ico, WithTop.coe_lt_coe]
  refine ⟨T, g, c, R, hTpos, hgzero, hRic, ?_, ?_, ?_⟩
  · simpa only [hdomain] using hflow.1
  · simpa only [hdomain] using hflow.2
  · intro hbound
    obtain ⟨T', g', c', R', hTT', hflow', hagree⟩ :=
      Submission.SphereFlow.ThreeD.bounded_ricci_flow_extension
        T g c R hdim hTpos hflow hbound
    apply hmax T' g' c' R' (by exact_mod_cast hTT') hflow'
    simpa only [hdomain] using hagree
