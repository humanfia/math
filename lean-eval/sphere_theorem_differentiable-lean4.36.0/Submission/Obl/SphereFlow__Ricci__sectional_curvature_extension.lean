import Mathlib
import ChallengeDeps
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow
import Submission.Obl.SphereFlow__Ricci__sectional_full_tensor_bound
import Submission.Obl.SphereFlow__Ricci__bounded_curvature_metric_comparison
import Submission.Obl.SphereFlow__Ricci__bounded_curvature_coordinate_jets
import Submission.Obl.SphereFlow__Ricci__metric_endpoint_of_jet_bounds
import Submission.Obl.SphereFlow__Ricci__glue_classical_restart

/-!
The sectional extension theorem follows from full-curvature control, metric
comparison, coordinate jet estimates, a smooth endpoint, short-time existence,
and gluing the supplied restart. Each analytic argument is a split child.
-/

theorem Submission.SphereFlow.Ricci.sectional_curvature_extension : ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [I.Boundaryless] [T2Space M] [CompactSpace M] [ConnectedSpace M], (fun (flow : WithTop ℝ → (ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _)) → (ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)) → (ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) → Prop) => ∀ T : ℝ, 0 < T → ∀ (g : ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _)) (c : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)) (R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E), flow (T : WithTop ℝ) g c R → ∀ K : ℝ, (∀ t ∈ Set.Ico (0 : ℝ) T, ∀ x : M, ∀ X Y : (x : M) → TangentSpace I x, ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (Y x)) → (g t).inner x (X x) (X x) = 1 → (g t).inner x (Y x) (Y x) = 1 → (g t).inner x (X x) (Y x) = 0 → |(g t).inner x (LeanEval.Geometry.SphereTheorem.curv (c t) X Y Y x) (X x)| ≤ K) → ∃ U : ℝ, T < U ∧ ∃ (g' : ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _)) (c' : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)) (R' : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E), flow (U : WithTop ℝ) g' c' R' ∧ (∀ t ∈ Set.Ico (0 : ℝ) T, g' t = g t)) (fun L g c R => ContMDiffOn (ModelWithCorners.prod (modelWithCornersSelf ℝ ℝ) I) (ModelWithCorners.prod I (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) (⊤ : ℕ∞) (fun p : ℝ × M => @Bundle.TotalSpace.mk' M (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (E →L[ℝ] E →L[ℝ] ℝ) p.2 ((g p.1).inner p.2)) (Set.prod ({t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < L}) Set.univ) ∧ (∀ t ∈ {t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < L}, CovariantDerivative.ContMDiffCovariantDerivative (c t) (⊤ : ℕ∞) ∧ (c t).torsion = 0 ∧ @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _ (Bundle.RiemannianBundle.mk (g t)) (c t) ∧ (∀ X Y Z : (x : M) → TangentSpace I x, ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x => Bundle.TotalSpace.mk' E x (Y x)) → ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x => Bundle.TotalSpace.mk' E x (Z x)) → ∀ x, R t x (X x) (Y x) (Z x) = LeanEval.Geometry.SphereTheorem.curv (c t) X Y Z x) ∧ (∀ x (v : TangentSpace I x), HasDerivWithinAt (fun s => (g s).inner x v v) (-2 * LinearMap.trace ℝ E (((R t x).flip v).flip v)) ({t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < L}) t))) := by
  intro E _ _ _ _ H _ I M _ _ _ _ _ _ _ T hT g c R hflow K hK
  obtain ⟨C, hC, hRm⟩ :=
    Submission.SphereFlow.Ricci.sectional_full_tensor_bound (I := I)
      T hT g c R hflow K hK
  obtain ⟨A, hA, hcompare⟩ :=
    Submission.SphereFlow.Ricci.bounded_curvature_metric_comparison (I := I)
      T hT g c R hflow C hC hRm
  have hjets := Submission.SphereFlow.Ricci.bounded_curvature_coordinate_jets (I := I)
    T hT g c R hflow C hC hRm A hA hcompare
  have hJ : {t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < (T : WithTop ℝ)} =
      Set.Ico (0 : ℝ) T := by
    ext t
    simp
  have hg := hflow.1
  rw [hJ] at hg
  obtain ⟨h, heq, hsmooth, hslice⟩ :=
    Submission.SphereFlow.Ricci.metric_endpoint_of_jet_bounds (I := I)
      T hT g hg A hA hcompare hjets
  obtain ⟨τ, gp, cp, Rp, hτ, hinit, hplus⟩ :=
    Submission.SphereFlow.Ricci.short_time_classical_flow (I := I) (h T) hslice
  exact Submission.SphereFlow.Ricci.glue_classical_restart (I := I)
    T hT g c R hflow h heq hsmooth τ hτ gp cp Rp hinit hplus
