import Mathlib
import ChallengeDeps
import Submission.Obl.SphereFlow__RicciFlow__scalar_minimum_evolution.Helpers
import Submission.Obl.SphereFlow__ScalarEvolution__contracted_bianchi
import Submission.Obl.SphereFlow__ScalarEvolution__evolution_of_contracted_bianchi
import Submission.Obl.SphereFlow__ScalarEvolution__hessian_trace_minimum

open Submission.Obl.SphereFlow__RicciFlow__scalar_minimum_evolution

/-! The scalar evolution identity, contracted Bianchi identity, and Hessian sign
are the children. The remaining frame choice and trace estimate are proved helpers. -/

theorem Submission.SphereFlow.RicciFlow.scalar_minimum_evolution : ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [I.Boundaryless] [T2Space M] [CompactSpace M] [Nonempty M] (g : ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _)) (D : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)) (T : ℝ), 0 < Module.finrank ℝ E → (∀ t ∈ Set.Ico (0 : ℝ) T, (D t).torsion = 0 ∧ @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _ (Bundle.RiemannianBundle.mk (g t)) (D t)) → (∀ X Y : (x : M) → TangentSpace I x, ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (Y x)) → ContMDiffOn ((modelWithCornersSelf ℝ ℝ).prod I) (modelWithCornersSelf ℝ ℝ) (⊤ : ℕ∞) (fun p : ℝ × M => (g p.1).inner p.2 (X p.2) (Y p.2)) (Set.Ico (0 : ℝ) T ×ˢ Set.univ)) → (∀ t ∈ Set.Ico (0 : ℝ) T, ∀ X Y : (x : M) → TangentSpace I x, ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (Y x)) → ∀ e : Fin (Module.finrank ℝ E) → (x : M) → TangentSpace I x, (∀ i, ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (e i x))) → ∀ x : M, (∀ i j, (g t).inner x (e i x) (e j x) = if i = j then 1 else 0) → HasDerivWithinAt (fun s : ℝ => (g s).inner x (X x) (Y x)) (-2 * ∑ i, (g t).inner x (LeanEval.Geometry.SphereTheorem.curv (D t) (e i) X Y x) (e i x)) (Set.Ico (0 : ℝ) T) t) → ∀ R : ℝ → M → ℝ, ContMDiffOn ((modelWithCornersSelf ℝ ℝ).prod I) (modelWithCornersSelf ℝ ℝ) (⊤ : ℕ∞) (fun p : ℝ × M => R p.1 p.2) (Set.Ico (0 : ℝ) T ×ˢ Set.univ) → (∀ t ∈ Set.Ico (0 : ℝ) T, ∀ X : Fin (Module.finrank ℝ E) → (x : M) → TangentSpace I x, (∀ i, ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X i x))) → ∀ x : M, (∀ i j, (g t).inner x (X i x) (X j x) = if i = j then 1 else 0) → R t x = ∑ i, ∑ j, (g t).inner x (LeanEval.Geometry.SphereTheorem.curv (D t) (X i) (X j) (X j) x) (X i x)) → ∀ t ∈ Set.Ioo (0 : ℝ) T, ∀ x : M, (∀ y : M, R t x ≤ R t y) → ∃ d : ℝ, HasDerivAt (fun s : ℝ => R s x) d t ∧ (2 / (Module.finrank ℝ E : ℝ)) * (R t x) ^ 2 ≤ d := by
  intro E _ _ _ _ H _ I M _ _ _ _ _ _ _ g D T hn hD hg hflow R hR htrace t ht x hmin
  obtain ⟨e, he, horth⟩ := exists_frame (g t) x
  have hB := fun (s : ℝ) (hs : s ∈ Set.Ioo (0 : ℝ) T) =>
    Submission.SphereFlow.ScalarEvolution.contracted_bianchi (g s) (D s)
      (hD s ⟨hs.1.le, hs.2⟩).1 (hD s ⟨hs.1.le, hs.2⟩).2
      (fun X Y hX hY => smooth_slice
        (f := fun r x => (g r).inner x (X x) (Y x)) (hg X Y hX hY) ⟨hs.1.le, hs.2⟩)
      (R s) (smooth_slice hR ⟨hs.1.le, hs.2⟩) (htrace s ⟨hs.1.le, hs.2⟩)
  have hd := Submission.SphereFlow.ScalarEvolution.evolution_of_contracted_bianchi
    g D T hD hg hflow R hR htrace hB t ht e he x horth
  have hH := Submission.SphereFlow.ScalarEvolution.hessian_trace_minimum
    T R hR t ht x hmin (D t) (Module.finrank ℝ E) e he
  let A : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ := fun i j =>
    ∑ k, (g t).inner x (LeanEval.Geometry.SphereTheorem.curv (D t) (e k) (e i) (e j) x) (e k x)
  have hscal : R t x = ∑ i, A i i := by
    rw [htrace t ⟨ht.1.le, ht.2⟩ e he x horth]
    exact Finset.sum_comm
  refine ⟨_, hd, ?_⟩
  calc
    (2 / (Module.finrank ℝ E : ℝ)) * (R t x) ^ 2 =
        (2 / (Module.finrank ℝ E : ℝ)) * (∑ i, A i i) ^ 2 := by rw [hscal]
    _ ≤ 2 * ∑ i, ∑ j, (A i j) ^ 2 := trace_square_le hn A
    _ ≤ _ := le_add_of_nonneg_left hH
