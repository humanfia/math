import Mathlib
import ChallengeDeps
import Submission.Obl.SphereFlow__Ricci__glue_classical_restart.Assembly
set_option linter.unusedVariables false

/-!
# Gluing a classical Ricci flow to its restart

The closed-slab coordinate equations determine all time jets at the common
endpoint. Smooth pasting then supplies the metric regularity; restriction and
uniqueness of one-sided derivatives supply the equation at the seam.
-/

open Submission.Obl.SphereFlow__Ricci__glue_classical_restart in
theorem Submission.SphereFlow.Ricci.glue_classical_restart : ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [I.Boundaryless] [T2Space M] [CompactSpace M] [ConnectedSpace M], (fun (flow : WithTop ℝ → (ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _)) → (ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)) → (ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) → Prop) => (fun (sm : (ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _)) → Set ℝ → Prop) => ∀ T : ℝ, 0 < T → ∀ (g : ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _)) (c : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)) (R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E), flow (T : WithTop ℝ) g c R → ∀ h : ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _), (∀ t ∈ Set.Ico (0 : ℝ) T, h t = g t) → sm h (Set.Icc 0 T) → ∀ τ : ℝ, 0 < τ → ∀ (gp : ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _)) (cp : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)) (Rp : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E), gp 0 = h T → flow (τ : WithTop ℝ) gp cp Rp → ∃ U : ℝ, T < U ∧ ∃ (g' : ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _)) (c' : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)) (R' : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E), flow (U : WithTop ℝ) g' c' R' ∧ (∀ t ∈ Set.Ico (0 : ℝ) T, g' t = g t)) (fun (g : ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _)) (S : Set ℝ) => ContMDiffOn (ModelWithCorners.prod (modelWithCornersSelf ℝ ℝ) I) (ModelWithCorners.prod I (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) (⊤ : ℕ∞) (fun p : ℝ × M => @Bundle.TotalSpace.mk' M (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (E →L[ℝ] E →L[ℝ] ℝ) p.2 ((g p.1).inner p.2)) (Set.prod S Set.univ))) (fun L g c R => ContMDiffOn (ModelWithCorners.prod (modelWithCornersSelf ℝ ℝ) I) (ModelWithCorners.prod I (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) (⊤ : ℕ∞) (fun p : ℝ × M => @Bundle.TotalSpace.mk' M (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (E →L[ℝ] E →L[ℝ] ℝ) p.2 ((g p.1).inner p.2)) (Set.prod ({t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < L}) Set.univ) ∧ (∀ t ∈ {t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < L}, CovariantDerivative.ContMDiffCovariantDerivative (c t) (⊤ : ℕ∞) ∧ (c t).torsion = 0 ∧ @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _ (Bundle.RiemannianBundle.mk (g t)) (c t) ∧ (∀ X Y Z : (x : M) → TangentSpace I x, ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x => Bundle.TotalSpace.mk' E x (Y x)) → ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x => Bundle.TotalSpace.mk' E x (Z x)) → ∀ x, R t x (X x) (Y x) (Z x) = LeanEval.Geometry.SphereTheorem.curv (c t) X Y Z x) ∧ (∀ x (v : TangentSpace I x), HasDerivWithinAt (fun s => (g s).inner x v v) (-2 * LinearMap.trace ℝ E (((R t x).flip v).flip v)) ({t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < L}) t))) := by
  intro E _ _ _ _ H _ I M _ _ _ _ _ _ _ T hT g c R hg h heq hh τ hτ gp cp Rp hp0 hgp
  simp only [WithTop.coe_lt_coe] at hg hgp ⊢
  have hf : Flow T g c R := by
    refine ⟨hg.1, ?_⟩
    intro t ht
    obtain ⟨hc, htor, hmet, hR, hd⟩ := hg.2 t ht
    exact ⟨⟨hc, htor, hmet, hR⟩, hd⟩
  have hfp : Flow τ gp cp Rp := by
    refine ⟨hgp.1, ?_⟩
    intro t ht
    obtain ⟨hc, htor, hmet, hR, hd⟩ := hgp.2 t ht
    exact ⟨⟨hc, htor, hmet, hR⟩, hd⟩
  obtain ⟨U, hTU, g', c', R', hf', heq'⟩ :=
    extend_flow hT g c R hf h heq hh hτ gp cp Rp hp0 hfp
  refine ⟨U, hTU, g', c', R', ⟨hf'.1, ?_⟩, heq'⟩
  intro t ht
  obtain ⟨⟨hc, htor, hmet, hR⟩, hd⟩ := hf'.2 t ht
  exact ⟨hc, htor, hmet, hR, hd⟩
