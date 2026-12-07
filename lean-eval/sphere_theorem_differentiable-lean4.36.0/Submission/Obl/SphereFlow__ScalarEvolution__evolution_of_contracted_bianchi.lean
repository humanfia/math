import Mathlib
import ChallengeDeps
import Submission.Obl.SphereFlow__ScalarEvolution__contracted_bianchi
import Submission.Obl.SphereFlow__ScalarEvolution__evolution_of_contracted_bianchi.Main
set_option linter.unusedVariables false

/-!
# `Submission.SphereFlow.ScalarEvolution.evolution_of_contracted_bianchi`

The contracted Bianchi hypothesis is not needed: in the chart at the point, the accepted
coordinate identity `scal_evolution_at` (o039) already contains it. The submodules:

* `Coord`: space-time partial derivatives on an open set versus derivatives of time slices;
* `Frame`: frames orthonormal at a point, traces and inverse Gram matrices;
* `Chart`: the covariant derivative and the Hessian in the chart at its base point;
* `Flow`: the curvature, the scalar trace and the Ricci flow equation in coordinates;
* `Main`: the assembly for a nontrivial model space.
-/

theorem Submission.SphereFlow.ScalarEvolution.evolution_of_contracted_bianchi : ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [I.Boundaryless] [T2Space M] [CompactSpace M] [Nonempty M] (g : ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _)) (D : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)) (T : ℝ), (∀ t ∈ Set.Ico (0 : ℝ) T, (D t).torsion = 0 ∧ @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _ (Bundle.RiemannianBundle.mk (g t)) (D t)) → (∀ X Y : (x : M) → TangentSpace I x, ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (Y x)) → ContMDiffOn ((modelWithCornersSelf ℝ ℝ).prod I) (modelWithCornersSelf ℝ ℝ) (⊤ : ℕ∞) (fun p : ℝ × M => (g p.1).inner p.2 (X p.2) (Y p.2)) (Set.Ico (0 : ℝ) T ×ˢ Set.univ)) → (∀ t ∈ Set.Ico (0 : ℝ) T, ∀ X Y : (x : M) → TangentSpace I x, ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (Y x)) → ∀ e : Fin (Module.finrank ℝ E) → (x : M) → TangentSpace I x, (∀ i, ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (e i x))) → ∀ x : M, (∀ i j, (g t).inner x (e i x) (e j x) = if i = j then 1 else 0) → HasDerivWithinAt (fun s : ℝ => (g s).inner x (X x) (Y x)) (-2 * ∑ i, (g t).inner x (LeanEval.Geometry.SphereTheorem.curv (D t) (e i) X Y x) (e i x)) (Set.Ico (0 : ℝ) T) t) → ∀ R : ℝ → M → ℝ, ContMDiffOn ((modelWithCornersSelf ℝ ℝ).prod I) (modelWithCornersSelf ℝ ℝ) (⊤ : ℕ∞) (fun p : ℝ × M => R p.1 p.2) (Set.Ico (0 : ℝ) T ×ˢ Set.univ) → (∀ t ∈ Set.Ico (0 : ℝ) T, ∀ X : Fin (Module.finrank ℝ E) → (x : M) → TangentSpace I x, (∀ i, ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X i x))) → ∀ x : M, (∀ i j, (g t).inner x (X i x) (X j x) = if i = j then 1 else 0) → R t x = ∑ i, ∑ j, (g t).inner x (LeanEval.Geometry.SphereTheorem.curv (D t) (X i) (X j) (X j) x) (X i x)) → (∀ t ∈ Set.Ioo (0 : ℝ) T, ∀ e : Fin (Module.finrank ℝ E) → (x : M) → TangentSpace I x, (∀ i, ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (e i x))) → ∀ x : M, Filter.Eventually (fun y : M => ∀ i j, (g t).inner y (e i y) (e j y) = if i = j then 1 else 0) (nhds x) → ∀ X : (x : M) → TangentSpace I x, ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X x)) → (fun (ric : ((x : M) → TangentSpace I x) → ((x : M) → TangentSpace I x) → M → ℝ) => (∑ i, (mvfderiv I (fun y : M => ric (e i) X y) x (e i x) - ric (fun y : M => (D t) (e i) y (e i y)) X x - ric (e i) (fun y : M => (D t) X y (e i y)) x)) = (1 / 2 : ℝ) * mvfderiv I (R t) x (X x)) (fun (A B : (x : M) → TangentSpace I x) (y : M) => ∑ k, (g t).inner y (LeanEval.Geometry.SphereTheorem.curv (D t) (e k) A B y) (e k y))) → ∀ t ∈ Set.Ioo (0 : ℝ) T, ∀ e : Fin (Module.finrank ℝ E) → (x : M) → TangentSpace I x, (∀ i, ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (e i x))) → ∀ x : M, (∀ i j, (g t).inner x (e i x) (e j x) = if i = j then 1 else 0) → HasDerivAt (fun s : ℝ => R s x) ((∑ i, (mvfderiv I (fun y : M => mvfderiv I (R t) y (e i y)) x (e i x) - mvfderiv I (R t) x ((D t) (e i) x (e i x)))) + 2 * ∑ i, ∑ j, (∑ k, (g t).inner x (LeanEval.Geometry.SphereTheorem.curv (D t) (e k) (e i) (e j) x) (e k x)) ^ 2) t := by
  intro E _ _ _ _ H _ I M _ _ _ _ _ _ _ g D T hflow hsmooth hev R hRsm htrace hbianchi t ht e he x
    hON
  rcases (Module.finrank ℝ E).eq_zero_or_pos with hn | hn
  · -- in dimension zero every frame sum is empty and `R` vanishes
    have : IsEmpty (Fin (Module.finrank ℝ E)) := by rw [hn]; infer_instance
    have hR0 : ∀ s ∈ Set.Ioo (0 : ℝ) T, R s x = 0 := by
      intro s hs
      rw [htrace s ⟨hs.1.le, hs.2⟩ (fun i => isEmptyElim i) (fun i => isEmptyElim i) x
        (fun i => isEmptyElim i)]
      simp
    have h0 : HasDerivAt (fun s : ℝ => R s x) 0 t := by
      apply (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      exact hR0 s hs
    convert h0 using 1
    simp
  · have : Nontrivial E := Module.nontrivial_of_finrank_pos hn
    exact Submission.Obl.SphereFlow__ScalarEvolution__evolution_of_contracted_bianchi.main g D T
      hflow hsmooth hev R hRsm htrace ht e he x hON
