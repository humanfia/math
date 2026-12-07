import Submission.Obl.SphereFlow__Ricci__bounded_curvature_metric_comparison.Estimates
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# Uniform metric comparison from a full curvature bound

The pointwise trace estimate bounds the absolute derivative of each diagonal
metric pairing by `2 * finrank ℝ E * C` times that pairing. Integrating factors
then give the comparison constant `exp ((2 * finrank ℝ E * C) * T)`.
-/

namespace Submission.Obl.SphereFlow__Ricci__bounded_curvature_metric_comparison

open scoped Bundle

/-- Apply the inner product trace estimate to the metric on one tangent space. -/
lemma metric_abs_trace_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I (⊤ : ℕ∞) M]
    (g : Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    (R : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) (x : M) (C : ℝ)
    (hR : ∀ a b d e : TangentSpace I x,
      |g.inner x (R a b d) e| ≤
        C * Real.sqrt (g.inner x a a) * Real.sqrt (g.inner x b b) *
          Real.sqrt (g.inner x d d) * Real.sqrt (g.inner x e e))
    (v : TangentSpace I x) :
    |LinearMap.trace ℝ E ((R.flip v).flip v)| ≤
      (Module.finrank ℝ E : ℝ) * C * g.inner x v v := by
  let : Bundle.RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
  exact abs_trace_le (V := TangentSpace I x) R C hR v

end Submission.Obl.SphereFlow__Ricci__bounded_curvature_metric_comparison

theorem Submission.SphereFlow.Ricci.bounded_curvature_metric_comparison : ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [I.Boundaryless] [T2Space M] [CompactSpace M] [ConnectedSpace M], (fun (flow : WithTop ℝ → (ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _)) → (ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)) → (ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) → Prop) => ∀ T : ℝ, 0 < T → ∀ (g : ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _)) (c : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)) (R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E), flow (T : WithTop ℝ) g c R → ∀ C : ℝ, 0 ≤ C → (∀ t ∈ Set.Ico (0 : ℝ) T, ∀ x : M, ∀ a b d e : TangentSpace I x, |(g t).inner x (R t x a b d) e| ≤ C * Real.sqrt ((g t).inner x a a) * Real.sqrt ((g t).inner x b b) * Real.sqrt ((g t).inner x d d) * Real.sqrt ((g t).inner x e e)) → ∃ A : ℝ, 1 ≤ A ∧ (∀ t ∈ Set.Ico (0 : ℝ) T, ∀ x : M, ∀ v : TangentSpace I x, A⁻¹ * (g 0).inner x v v ≤ (g t).inner x v v ∧ (g t).inner x v v ≤ A * (g 0).inner x v v)) (fun L g c R => ContMDiffOn (ModelWithCorners.prod (modelWithCornersSelf ℝ ℝ) I) (ModelWithCorners.prod I (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) (⊤ : ℕ∞) (fun p : ℝ × M => @Bundle.TotalSpace.mk' M (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (E →L[ℝ] E →L[ℝ] ℝ) p.2 ((g p.1).inner p.2)) (Set.prod ({t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < L}) Set.univ) ∧ (∀ t ∈ {t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < L}, CovariantDerivative.ContMDiffCovariantDerivative (c t) (⊤ : ℕ∞) ∧ (c t).torsion = 0 ∧ @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _ (Bundle.RiemannianBundle.mk (g t)) (c t) ∧ (∀ X Y Z : (x : M) → TangentSpace I x, ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x => Bundle.TotalSpace.mk' E x (Y x)) → ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x => Bundle.TotalSpace.mk' E x (Z x)) → ∀ x, R t x (X x) (Y x) (Z x) = LeanEval.Geometry.SphereTheorem.curv (c t) X Y Z x) ∧ (∀ x (v : TangentSpace I x), HasDerivWithinAt (fun s => (g s).inner x v v) (-2 * LinearMap.trace ℝ E (((R t x).flip v).flip v)) ({t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < L}) t))) := by
  intro E _ _ _ _ H _ I M _ _ _ _ _ _ _ T hT g c R hflow C hC hR
  let K : ℝ := 2 * (Module.finrank ℝ E : ℝ) * C
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨Real.exp (K * T), Real.one_le_exp_iff.mpr (mul_nonneg hK hT.le), ?_⟩
  intro t ht x v
  let q : ℝ → ℝ := fun s => (g s).inner x v v
  let q' : ℝ → ℝ := fun s => -2 * LinearMap.trace ℝ E (((R s x).flip v).flip v)
  have hq : 0 ≤ q 0 := ((g 0).toCore x).re_inner_nonneg v
  have hd : ∀ s ∈ Set.Ico 0 T, HasDerivWithinAt q (q' s) (Set.Ico 0 T) s := by
    intro s hs
    have hs' : s ∈ {s : ℝ | 0 ≤ s ∧ (s : WithTop ℝ) < (T : WithTop ℝ)} := by
      simpa using hs
    simpa only [WithTop.coe_lt_coe, ← Set.mem_Ico, Set.ofPred_mem_eq] using (hflow.2 s hs').2.2.2.2 x v
  have hb : ∀ s ∈ Set.Ico 0 T, |q' s| ≤ K * q s := by
    intro s hs
    have h := Submission.Obl.SphereFlow__Ricci__bounded_curvature_metric_comparison.metric_abs_trace_le
      (g s) (R s x) x C (hR s hs x) v
    dsimp [q', K, q]
    rw [abs_mul]
    norm_num only [abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    nlinarith
  exact Submission.Obl.SphereFlow__Ricci__bounded_curvature_metric_comparison.exp_comparison
    hT hK hq hd hb t ht
