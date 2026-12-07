import Mathlib
import ChallengeDeps
import Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization
import Submission.Obl.SphereFlow__Hamilton__compact_tensor_maximum_principle
set_option linter.unusedVariables false

/-!
# `Submission.SphereFlow.RicciFlow.curvature_stays_in_invariant_set`

Compose the compact moving-frame curvature realization with the convex tensor
maximum principle. Range equalities transfer the initial and final frame values;
the geometric and analytic arguments are the two child obligations.
-/

theorem Submission.SphereFlow.RicciFlow.curvature_stays_in_invariant_set : ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [I.Boundaryless] [T2Space M] [CompactSpace M] (g : ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _)) (D : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)) (T : ℝ), (∀ t ∈ Set.Ico (0 : ℝ) T, (D t).torsion = 0 ∧ @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _ (Bundle.RiemannianBundle.mk (g t)) (D t)) → (∀ X Y : (x : M) → TangentSpace I x, ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (Y x)) → ContMDiffOn ((modelWithCornersSelf ℝ ℝ).prod I) (modelWithCornersSelf ℝ ℝ) (⊤ : ℕ∞) (fun p : ℝ × M => (g p.1).inner p.2 (X p.2) (Y p.2)) (Set.Ico (0 : ℝ) T ×ˢ Set.univ)) → (∀ t ∈ Set.Ico (0 : ℝ) T, ∀ X Y : (x : M) → TangentSpace I x, ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (Y x)) → ∀ e : Fin (Module.finrank ℝ E) → (x : M) → TangentSpace I x, (∀ i, ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (e i x))) → ∀ x : M, (∀ i j, (g t).inner x (e i x) (e j x) = if i = j then 1 else 0) → HasDerivWithinAt (fun s : ℝ => (g s).inner x (X x) (Y x)) (-2 * ∑ i, (g t).inner x (LeanEval.Geometry.SphereTheorem.curv (D t) (e i) X Y x) (e i x)) (Set.Ico (0 : ℝ) T) t) → ∀ F : Set (Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ), IsClosed F → Convex ℝ F → (∀ A : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ, (∀ i j, ∑ k, A i k * A j k = if i = j then 1 else 0) → ∀ R ∈ F, (fun i j k l => ∑ a, ∑ b, ∑ c, ∑ d, A i a * A j b * A k c * A l d * R a b c d) ∈ F) → (∀ (R : ℝ → Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ) (T : ℝ), R 0 ∈ F → (∀ t ∈ Set.Icc 0 T, HasDerivWithinAt R (fun i j k l => ∑ p, ∑ q, (R t i j p q * R t k l p q + 2 * R t i p k q * R t j p l q - 2 * R t i p l q * R t j p k q)) (Set.Icc 0 T) t) → ∀ t ∈ Set.Icc 0 T, R t ∈ F) → (∀ X : Fin (Module.finrank ℝ E) → (x : M) → TangentSpace I x, (∀ i, ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X i x))) → ∀ x : M, (∀ i j, (g 0).inner x (X i x) (X j x) = if i = j then 1 else 0) → (fun i j k l => (g 0).inner x (LeanEval.Geometry.SphereTheorem.curv (D 0) (X i) (X j) (X l) x) (X k x)) ∈ F) → ∀ t ∈ Set.Ico (0 : ℝ) T, (∀ X : Fin (Module.finrank ℝ E) → (x : M) → TangentSpace I x, (∀ i, ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X i x))) → ∀ x : M, (∀ i j, (g t).inner x (X i x) (X j x) = if i = j then 1 else 0) → (fun i j k l => (g t).inner x (LeanEval.Geometry.SphereTheorem.curv (D t) (X i) (X j) (X l) x) (X k x)) ∈ F) := by
  intro E _ _ _ _ H _ I M _ _ _ _ _ _ g D T hLC hsmooth hRF
  intro F hclosed hconvex _horthogonal hODE hinitial t ht X hX x horth
  by_cases htzero : t = 0
  · subst t
    exact hinitial X hX x horth
  have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm htzero)
  obtain ⟨K, hK, u, P, hu, hd, hP, hrange⟩ :=
    Submission.SphereFlow.Hamilton.curvature_diffusion_realization
      g D T hLC hsmooth hRF t htpos ht.2
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have huinitial : ∀ z : K, u 0 z ∈ F := by
    intro z
    have hz : u 0 z ∈ Set.range (u 0) := ⟨z, rfl⟩
    rw [hrange 0 ⟨le_rfl, ht.1⟩] at hz
    obtain ⟨Y, hY, y, hYorth, hvalue⟩ := hz
    rw [← hvalue]
    exact hinitial Y hY y hYorth
  have hpreserved := Submission.SphereFlow.Hamilton.compact_tensor_maximum_principle
    (Module.finrank ℝ E) t u P F hclosed hconvex hODE hu hd hP huinitial
  have hvalue : (fun i j k l => (g t).inner x
      (LeanEval.Geometry.SphereTheorem.curv (D t) (X i) (X j) (X l) x) (X k x)) ∈
      Set.range (u t) := by
    rw [hrange t ⟨ht.1, le_rfl⟩]
    exact ⟨X, hX, x, horth, rfl⟩
  obtain ⟨z, hz⟩ := hvalue
  rw [← hz]
  exact hpreserved t ⟨ht.1, le_rfl⟩ z
