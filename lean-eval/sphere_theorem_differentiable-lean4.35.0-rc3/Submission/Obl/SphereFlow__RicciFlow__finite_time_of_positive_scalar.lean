import Mathlib
import ChallengeDeps
import Submission.Obl.SphereFlow__RicciFlow__finite_time_of_positive_scalar.Initial
import Submission.Obl.SphereFlow__RicciFlow__scalar_trace_regular
import Submission.Obl.SphereFlow__RicciFlow__scalar_minimum_evolution
import Submission.Obl.SphereFlow__RicciFlow__finite_time_of_positive_scalar.Scalar
set_option linter.unusedVariables false

/-!
# `Submission.SphereFlow.RicciFlow.finite_time_of_positive_scalar`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.SphereFlow__RicciFlow__finite_time_of_positive_scalar`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/SphereFlow__RicciFlow__finite_time_of_positive_scalar/`
belong to this obligation.
-/

theorem Submission.SphereFlow.RicciFlow.finite_time_of_positive_scalar : ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [I.Boundaryless] [T2Space M] [CompactSpace M] [Nonempty M] (g₀ : Bundle.RiemannianMetric (TangentSpace I : M → Type _)), ContMDiff I (I.prod (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g₀.inner x)) → ∀ cov₀ : CovariantDerivative I E (TangentSpace I : M → Type _), cov₀.ContMDiffCovariantDerivative (⊤ : ℕ∞) → cov₀.torsion = 0 → @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _ (Bundle.RiemannianBundle.mk g₀) cov₀ → (∀ X : Fin (Module.finrank ℝ E) → (x : M) → TangentSpace I x, (∀ i, ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X i x))) → ∀ x : M, (∀ i j, g₀.inner x (X i x) (X j x) = if i = j then 1 else 0) → 0 < ∑ i, ∑ j, g₀.inner x (LeanEval.Geometry.SphereTheorem.curv cov₀ (X i) (X j) (X j) x) (X i x)) → ∃ L : ℝ, ∀ (g : ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _)) (D : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)) (T : ℝ), g 0 = g₀ → D 0 = cov₀ → (∀ t ∈ Set.Ico (0 : ℝ) T, (D t).torsion = 0 ∧ @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _ (Bundle.RiemannianBundle.mk (g t)) (D t)) → (∀ X Y : (x : M) → TangentSpace I x, ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (Y x)) → ContMDiffOn ((modelWithCornersSelf ℝ ℝ).prod I) (modelWithCornersSelf ℝ ℝ) (⊤ : ℕ∞) (fun p : ℝ × M => (g p.1).inner p.2 (X p.2) (Y p.2)) (Set.Ico (0 : ℝ) T ×ˢ Set.univ)) → (∀ t ∈ Set.Ico (0 : ℝ) T, ∀ X Y : (x : M) → TangentSpace I x, ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (Y x)) → ∀ e : Fin (Module.finrank ℝ E) → (x : M) → TangentSpace I x, (∀ i, ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (e i x))) → ∀ x : M, (∀ i j, (g t).inner x (e i x) (e j x) = if i = j then 1 else 0) → HasDerivWithinAt (fun s : ℝ => (g s).inner x (X x) (Y x)) (-2 * ∑ i, (g t).inner x (LeanEval.Geometry.SphereTheorem.curv (D t) (e i) X Y x) (e i x)) (Set.Ico (0 : ℝ) T) t) → T ≤ L := by
  intro E _ _ _ _ H _ I M _ _ _ _ _ _ _ g₀ hg₀ cov₀ hcov₀ htor₀ hmet₀ hpos
  obtain ⟨hn, a, ha, hmargin⟩ :=
    Submission.Obl.SphereFlow__RicciFlow__finite_time_of_positive_scalar.initial_scalar_margin
      g₀ hg₀ cov₀ hcov₀ htor₀ hmet₀ hpos
  have hc : (0 : ℝ) < 2 / (Module.finrank ℝ E : ℝ) :=
    div_pos (by norm_num) (Nat.cast_pos.mpr hn)
  refine ⟨1 / ((2 / (Module.finrank ℝ E : ℝ)) * a), ?_⟩
  intro g D T hgzero hDzero hcompat hsmooth hflow
  by_cases hT : 0 < T
  · obtain ⟨R, hR, htrace⟩ :=
      Submission.SphereFlow.RicciFlow.scalar_trace_regular g D T hT hcompat hsmooth
    have hinit : ∀ x : M, a ≤ R 0 x := by
      intro x
      obtain ⟨X, hX, horth, hbound⟩ := hmargin x
      have horthzero : ∀ i j, (g 0).inner x (X i x) (X j x) =
          if i = j then 1 else 0 := by
        simpa only [hgzero] using horth
      rw [htrace 0 ⟨le_rfl, hT⟩ X hX x horthzero]
      simpa only [hgzero, hDzero] using hbound
    exact Submission.Obl.SphereFlow__RicciFlow__finite_time_of_positive_scalar.compact_scalar_lifespan
      ha hc R hR.continuousOn hinit
      (Submission.SphereFlow.RicciFlow.scalar_minimum_evolution
        g D T hn hcompat hsmooth hflow R hR htrace)
  · exact (le_of_not_gt hT).trans (one_div_pos.mpr (mul_pos hc ha)).le
