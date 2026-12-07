import Mathlib
import ChallengeDeps
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow
import Submission.Obl.SphereFlow__Ricci__maximalize_classical_flow
import Submission.Obl.SphereFlow__Ricci__sectional_curvature_extension
import Submission.Obl.SphereFlow__Ricci__classical_test_field_bridge
import Submission.Obl.SphereFlow__RicciFlow__componentwise_horizon_assembly

set_option linter.unusedVariables false

namespace Submission.Obl.SphereFlow__RicciFlow__maximal_existence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [I.Boundaryless] [T2Space M] [CompactSpace M]

/-- The existing classical Ricci-flow interface, written locally for readable glue. -/
abbrev ClassicalFlow (L : WithTop ℝ) (g : ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _)) (c : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)) (R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) : Prop :=
  ContMDiffOn (ModelWithCorners.prod (modelWithCornersSelf ℝ ℝ) I) (ModelWithCorners.prod I (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) (⊤ : ℕ∞) (fun p : ℝ × M => @Bundle.TotalSpace.mk' M (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (E →L[ℝ] E →L[ℝ] ℝ) p.2 ((g p.1).inner p.2)) (Set.prod ({t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < L}) Set.univ) ∧ (∀ t ∈ {t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < L}, CovariantDerivative.ContMDiffCovariantDerivative (c t) (⊤ : ℕ∞) ∧ (c t).torsion = 0 ∧ @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _ (Bundle.RiemannianBundle.mk (g t)) (c t) ∧ (∀ X Y Z : (x : M) → TangentSpace I x, ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x => Bundle.TotalSpace.mk' E x (Y x)) → ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x => Bundle.TotalSpace.mk' E x (Z x)) → ∀ x, R t x (X x) (Y x) (Z x) = LeanEval.Geometry.SphereTheorem.curv (c t) X Y Z x) ∧ (∀ x (v : TangentSpace I x), HasDerivWithinAt (fun s => (g s).inner x v v) (-2 * LinearMap.trace ℝ E (((R t x).flip v).flip v)) ({t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < L}) t))

/-- The three flow clauses of the parent, without its initial-value or blow-up clauses. -/
abbrev TestFieldFlow (T : ℝ) (g : ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _)) (D : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)) : Prop :=
  (∀ t ∈ Set.Ico (0 : ℝ) T, (D t).torsion = 0 ∧ @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _ (Bundle.RiemannianBundle.mk (g t)) (D t)) ∧ (∀ X Y : (x : M) → TangentSpace I x, ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (Y x)) → ContMDiffOn ((modelWithCornersSelf ℝ ℝ).prod I) (modelWithCornersSelf ℝ ℝ) (⊤ : ℕ∞) (fun p : ℝ × M => (g p.1).inner p.2 (X p.2) (Y p.2)) (Set.Ico (0 : ℝ) T ×ˢ Set.univ)) ∧ (∀ t ∈ Set.Ico (0 : ℝ) T, ∀ X Y : (x : M) → TangentSpace I x, ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (Y x)) → ∀ e : Fin (Module.finrank ℝ E) → (x : M) → TangentSpace I x, (∀ i, ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (e i x))) → ∀ x : M, (∀ i j, (g t).inner x (e i x) (e j x) = if i = j then 1 else 0) → HasDerivWithinAt (fun s : ℝ => (g s).inner x (X x) (Y x)) (-2 * ∑ i, (g t).inner x (LeanEval.Geometry.SphereTheorem.curv (D t) (e i) X Y x) (e i x)) (Set.Ico (0 : ℝ) T) t)

@[simp] theorem finite_time_domain (T : ℝ) :
    {t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < (T : WithTop ℝ)} = Set.Ico (0 : ℝ) T := by
  ext t
  simp

omit [I.Boundaryless] [T2Space M] [CompactSpace M] in
/-- Restriction only uses monotonicity of smoothness and within-derivatives. -/
theorem restrict_classical {S S' : WithTop ℝ} (g : ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _)) (c : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)) (R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E)
    (hflow : ClassicalFlow S g c R) (hSS' : S' ≤ S) :
    ClassicalFlow S' g c R := by
  have hsub : {t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < S'} ⊆
      {t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < S} := by
    intro t ht
    exact ⟨ht.1, lt_of_lt_of_le ht.2 hSS'⟩
  refine ⟨hflow.1.mono ?_, ?_⟩
  · intro p hp
    exact ⟨hsub hp.1, hp.2⟩
  · intro t ht
    obtain ⟨hreg, htor, hmet, hR, hderiv⟩ := hflow.2 t (hsub ht)
    exact ⟨hreg, htor, hmet, hR, fun x v => (hderiv x v).mono hsub⟩

/-- A finite horizon cuts an extended-real maximal lifetime by a positive real time. -/
theorem truncate_time {S : WithTop ℝ} {L : ℝ} (hS : 0 < S) (hL : 0 < L) :
    ∃ T : ℝ, 0 < T ∧ T ≤ L ∧ (T : WithTop ℝ) ≤ S ∧
      (T < L → S = (T : WithTop ℝ)) := by
  rcases eq_or_ne S ⊤ with rfl | hne
  · exact ⟨L, hL, le_rfl, le_top, fun h => (lt_irrefl L h).elim⟩
  · lift S to ℝ using hne with s
    have hs : 0 < s := by exact_mod_cast hS
    refine ⟨min L s, lt_min hL hs, min_le_left _ _, ?_, ?_⟩
    · exact_mod_cast min_le_right L s
    · intro h
      have hsL : s < L := (min_lt_iff.mp h).resolve_left (lt_irrefl L)
      rw [min_eq_right hsL.le]

/-- The connected analytic argument: maximalize, truncate, and contradict extendibility. -/
theorem connected_case : ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [I.Boundaryless] [T2Space M] [CompactSpace M] [ConnectedSpace M] (g₀ : Bundle.RiemannianMetric (TangentSpace I : M → Type _)), ContMDiff I (I.prod (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g₀.inner x)) → ∀ cov₀ : CovariantDerivative I E (TangentSpace I : M → Type _), cov₀.ContMDiffCovariantDerivative (⊤ : ℕ∞) → cov₀.torsion = 0 → @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _ (Bundle.RiemannianBundle.mk g₀) cov₀ → ∀ L : ℝ, 0 < L → ∃ T : ℝ, 0 < T ∧ T ≤ L ∧ ∃ (g : ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _)) (D : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)), g 0 = g₀ ∧ D 0 = cov₀ ∧ (∀ t ∈ Set.Ico (0 : ℝ) T, (D t).torsion = 0 ∧ @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _ (Bundle.RiemannianBundle.mk (g t)) (D t)) ∧ (∀ X Y : (x : M) → TangentSpace I x, ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (Y x)) → ContMDiffOn ((modelWithCornersSelf ℝ ℝ).prod I) (modelWithCornersSelf ℝ ℝ) (⊤ : ℕ∞) (fun p : ℝ × M => (g p.1).inner p.2 (X p.2) (Y p.2)) (Set.Ico (0 : ℝ) T ×ˢ Set.univ)) ∧ (∀ t ∈ Set.Ico (0 : ℝ) T, ∀ X Y : (x : M) → TangentSpace I x, ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (Y x)) → ∀ e : Fin (Module.finrank ℝ E) → (x : M) → TangentSpace I x, (∀ i, ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (e i x))) → ∀ x : M, (∀ i j, (g t).inner x (e i x) (e j x) = if i = j then 1 else 0) → HasDerivWithinAt (fun s : ℝ => (g s).inner x (X x) (Y x)) (-2 * ∑ i, (g t).inner x (LeanEval.Geometry.SphereTheorem.curv (D t) (e i) X Y x) (e i x)) (Set.Ico (0 : ℝ) T) t) ∧ (T < L → (∀ K : ℝ, ∃ t ∈ Set.Ico (0 : ℝ) T, ∃ x : M, ∃ X Y : (x : M) → TangentSpace I x, ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X x)) ∧ ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (Y x)) ∧ (g t).inner x (X x) (X x) = 1 ∧ (g t).inner x (Y x) (Y x) = 1 ∧ (g t).inner x (X x) (Y x) = 0 ∧ K < |(g t).inner x (LeanEval.Geometry.SphereTheorem.curv (D t) X Y Y x) (X x)|)) := by
  intro E _ _ _ _ H _ I M _ _ _ _ _ _ _ g₀ hg₀ cov₀ hcov₀ htor₀ hmet₀ L hL
  have hshort := Submission.SphereFlow.Ricci.short_time_classical_flow (I := I) g₀ hg₀
  obtain ⟨S, g, c, R, hS, hg0, hflow, hmax⟩ :=
    Submission.SphereFlow.Ricci.maximalize_classical_flow (I := I) g₀ hshort
  change ClassicalFlow S g c R at hflow
  obtain ⟨T, hT, hTL, hTS, hsmall⟩ := truncate_time hS hL
  have hflowT := restrict_classical g c R hflow hTS
  have hmet0 : @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _ (Bundle.RiemannianBundle.mk (g 0)) cov₀ := by
    cases hg0
    exact hmet₀
  obtain ⟨D, hD0, htest, hsec⟩ :=
    Submission.SphereFlow.Ricci.classical_test_field_bridge (I := I)
      T hT g c R hflowT cov₀ hcov₀ htor₀ hmet0
  change TestFieldFlow T g D at htest
  refine ⟨T, hT, hTL, g, D, hg0, hD0, htest.1, htest.2.1, htest.2.2, ?_⟩
  intro hTL' K
  by_contra hK
  have hbound : ∀ t ∈ Set.Ico (0 : ℝ) T, ∀ x : M, ∀ X Y : (x : M) → TangentSpace I x, ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (Y x)) → (g t).inner x (X x) (X x) = 1 → (g t).inner x (Y x) (Y x) = 1 → (g t).inner x (X x) (Y x) = 0 → |(g t).inner x (LeanEval.Geometry.SphereTheorem.curv (c t) X Y Y x) (X x)| ≤ K := by
    intro t ht x X Y hX hY hXX hYY hXY
    apply le_of_not_gt
    intro hbad
    apply hK
    refine ⟨t, ht, x, X, Y, hX, hY, hXX, hYY, hXY, ?_⟩
    rw [hsec t ht X Y hX hY x]
    exact hbad
  obtain ⟨U, hTU, g', c', R', hflow', heq⟩ :=
    Submission.SphereFlow.Ricci.sectional_curvature_extension (I := I)
      T hT g c R hflowT K hbound
  apply hmax (U : WithTop ℝ) g' c' R'
  · rw [hsmall hTL']
    exact_mod_cast hTU
  · exact hflow'
  · intro t ht
    apply heq t
    simpa only [hsmall hTL', finite_time_domain] using ht

end Submission.Obl.SphereFlow__RicciFlow__maximal_existence

/-- Finite-component assembly of the connected argument. -/
theorem Submission.SphereFlow.RicciFlow.maximal_existence : ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [I.Boundaryless] [T2Space M] [CompactSpace M] (g₀ : Bundle.RiemannianMetric (TangentSpace I : M → Type _)), ContMDiff I (I.prod (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g₀.inner x)) → ∀ cov₀ : CovariantDerivative I E (TangentSpace I : M → Type _), cov₀.ContMDiffCovariantDerivative (⊤ : ℕ∞) → cov₀.torsion = 0 → @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _ (Bundle.RiemannianBundle.mk g₀) cov₀ → ∀ L : ℝ, 0 < L → ∃ T : ℝ, 0 < T ∧ T ≤ L ∧ ∃ (g : ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _)) (D : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)), g 0 = g₀ ∧ D 0 = cov₀ ∧ (∀ t ∈ Set.Ico (0 : ℝ) T, (D t).torsion = 0 ∧ @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _ (Bundle.RiemannianBundle.mk (g t)) (D t)) ∧ (∀ X Y : (x : M) → TangentSpace I x, ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (Y x)) → ContMDiffOn ((modelWithCornersSelf ℝ ℝ).prod I) (modelWithCornersSelf ℝ ℝ) (⊤ : ℕ∞) (fun p : ℝ × M => (g p.1).inner p.2 (X p.2) (Y p.2)) (Set.Ico (0 : ℝ) T ×ˢ Set.univ)) ∧ (∀ t ∈ Set.Ico (0 : ℝ) T, ∀ X Y : (x : M) → TangentSpace I x, ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (Y x)) → ∀ e : Fin (Module.finrank ℝ E) → (x : M) → TangentSpace I x, (∀ i, ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (e i x))) → ∀ x : M, (∀ i j, (g t).inner x (e i x) (e j x) = if i = j then 1 else 0) → HasDerivWithinAt (fun s : ℝ => (g s).inner x (X x) (Y x)) (-2 * ∑ i, (g t).inner x (LeanEval.Geometry.SphereTheorem.curv (D t) (e i) X Y x) (e i x)) (Set.Ico (0 : ℝ) T) t) ∧ (T < L → (∀ K : ℝ, ∃ t ∈ Set.Ico (0 : ℝ) T, ∃ x : M, ∃ X Y : (x : M) → TangentSpace I x, ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X x)) ∧ ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (Y x)) ∧ (g t).inner x (X x) (X x) = 1 ∧ (g t).inner x (Y x) (Y x) = 1 ∧ (g t).inner x (X x) (Y x) = 0 ∧ K < |(g t).inner x (LeanEval.Geometry.SphereTheorem.curv (D t) X Y Y x) (X x)|)) := by
  intro E _ _ _ _ H _ I M _ _ _ _ _ _
  apply Submission.SphereFlow.RicciFlow.componentwise_horizon_assembly (I := I)
  intro s _ _ _ _
  exact Submission.Obl.SphereFlow__RicciFlow__maximal_existence.connected_case
