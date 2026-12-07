import Mathlib
import ChallengeDeps

/-!
Closed candidate statements for splitting the analytic existence obligation.
Each definition below is a proposition, not a proof of that proposition. Its
body elaborates using only Mathlib and ChallengeDeps, without local notation
or auxiliary definitions, and can be used verbatim as a frozen child type.
-/

namespace Submission.Obl.SphereFlow__Ricci__short_time_classical_flow

universe u v w

/-- Candidate child: construct a jointly smooth Ricci flow with a gauge term. -/
def GaugedExistenceStatement : Prop :=
∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E] {H : Type v} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type w} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [ModelWithCorners.Boundaryless I] [T2Space M] [CompactSpace M] [ConnectedSpace M],
  (fun (gauged : WithTop ℝ → (ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _)) → (ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)) → (ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) → (ℝ → (x : M) → TangentSpace I x) → Prop) =>
    ∀ g₀ : Bundle.RiemannianMetric (TangentSpace I : M → Type _),
      ContMDiff I (ModelWithCorners.prod I (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) (⊤ : ℕ∞) (fun x => Bundle.TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g₀.inner x)) →
      ∃ (T : ℝ) (g : ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _)) (c : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)) (R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) (W : ℝ → (x : M) → TangentSpace I x),
        0 < T ∧ g 0 = g₀ ∧ gauged T g c R W)
  (fun L g c R W =>
    ContMDiffOn (ModelWithCorners.prod (modelWithCornersSelf ℝ ℝ) I)
      (ModelWithCorners.prod I (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) (⊤ : ℕ∞)
      (fun p : ℝ × M => @Bundle.TotalSpace.mk' M
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
        (E →L[ℝ] E →L[ℝ] ℝ) p.2 ((g p.1).inner p.2)) (Set.prod ({t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < L}) Set.univ) ∧
    ContMDiffOn (ModelWithCorners.prod (modelWithCornersSelf ℝ ℝ) I)
      (ModelWithCorners.tangent I) (⊤ : ℕ∞)
      (fun p : ℝ × M => Bundle.TotalSpace.mk' E p.2 (W p.1 p.2))
      (Set.prod ({t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < L}) Set.univ) ∧
    (∀ t ∈ {t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < L},
      (CovariantDerivative.ContMDiffCovariantDerivative (c t) (⊤ : ℕ∞) ∧
        (c t).torsion = 0 ∧
        @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
          (Bundle.RiemannianBundle.mk (g t)) (c t) ∧
        (∀ X Y Z : (x : M) → TangentSpace I x,
          ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞)
            (fun x => Bundle.TotalSpace.mk' E x (X x)) →
          ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞)
            (fun x => Bundle.TotalSpace.mk' E x (Y x)) →
          ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞)
            (fun x => Bundle.TotalSpace.mk' E x (Z x)) →
          ∀ x, R t x (X x) (Y x) (Z x) = LeanEval.Geometry.SphereTheorem.curv (c t) X Y Z x)) ∧
      (∀ x (v : TangentSpace I x), HasDerivWithinAt
          (fun s => (g s).inner x v v)
          (-2 * LinearMap.trace ℝ E (((R t x).flip v).flip v) +
            2 * (g t).inner x ((c t) (W t) x v) v) ({t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < L}) t)))

/-- Candidate child: remove the gauge from an already constructed solution. -/
def GaugeRemovalStatement : Prop :=
∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E] {H : Type v} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type w} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [ModelWithCorners.Boundaryless I] [T2Space M] [CompactSpace M] [ConnectedSpace M],
  (fun (gauged : WithTop ℝ → (ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _)) → (ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)) → (ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) → (ℝ → (x : M) → TangentSpace I x) → Prop) (flow : WithTop ℝ → (ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _)) → (ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)) → (ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) → Prop) =>
    ∀ (T : ℝ) (g : ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _)) (c : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)) (R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) (W : ℝ → (x : M) → TangentSpace I x),
      0 < T → gauged T g c R W →
      ∃ (S : ℝ) (g' : ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _)) (c' : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)) (R' : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E),
        0 < S ∧ g' 0 = g 0 ∧ flow S g' c' R')
  (fun L g c R W =>
    ContMDiffOn (ModelWithCorners.prod (modelWithCornersSelf ℝ ℝ) I)
      (ModelWithCorners.prod I (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) (⊤ : ℕ∞)
      (fun p : ℝ × M => @Bundle.TotalSpace.mk' M
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
        (E →L[ℝ] E →L[ℝ] ℝ) p.2 ((g p.1).inner p.2)) (Set.prod ({t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < L}) Set.univ) ∧
    ContMDiffOn (ModelWithCorners.prod (modelWithCornersSelf ℝ ℝ) I)
      (ModelWithCorners.tangent I) (⊤ : ℕ∞)
      (fun p : ℝ × M => Bundle.TotalSpace.mk' E p.2 (W p.1 p.2))
      (Set.prod ({t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < L}) Set.univ) ∧
    (∀ t ∈ {t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < L},
      (CovariantDerivative.ContMDiffCovariantDerivative (c t) (⊤ : ℕ∞) ∧
        (c t).torsion = 0 ∧
        @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
          (Bundle.RiemannianBundle.mk (g t)) (c t) ∧
        (∀ X Y Z : (x : M) → TangentSpace I x,
          ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞)
            (fun x => Bundle.TotalSpace.mk' E x (X x)) →
          ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞)
            (fun x => Bundle.TotalSpace.mk' E x (Y x)) →
          ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞)
            (fun x => Bundle.TotalSpace.mk' E x (Z x)) →
          ∀ x, R t x (X x) (Y x) (Z x) = LeanEval.Geometry.SphereTheorem.curv (c t) X Y Z x)) ∧
      (∀ x (v : TangentSpace I x), HasDerivWithinAt
          (fun s => (g s).inner x v v)
          (-2 * LinearMap.trace ℝ E (((R t x).flip v).flip v) +
            2 * (g t).inner x ((c t) (W t) x v) v) ({t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < L}) t)))
  (fun L g c R => ContMDiffOn (ModelWithCorners.prod (modelWithCornersSelf ℝ ℝ) I) (ModelWithCorners.prod I (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) (⊤ : ℕ∞) (fun p : ℝ × M => @Bundle.TotalSpace.mk' M (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (E →L[ℝ] E →L[ℝ] ℝ) p.2 ((g p.1).inner p.2)) (Set.prod ({t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < L}) Set.univ) ∧ (∀ t ∈ {t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < L}, CovariantDerivative.ContMDiffCovariantDerivative (c t) (⊤ : ℕ∞) ∧ (c t).torsion = 0 ∧ @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _ (Bundle.RiemannianBundle.mk (g t)) (c t) ∧ (∀ X Y Z : (x : M) → TangentSpace I x, ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x => Bundle.TotalSpace.mk' E x (Y x)) → ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x => Bundle.TotalSpace.mk' E x (Z x)) → ∀ x, R t x (X x) (Y x) (Z x) = LeanEval.Geometry.SphereTheorem.curv (c t) X Y Z x) ∧ (∀ x (v : TangentSpace I x), HasDerivWithinAt (fun s => (g s).inner x v v) (-2 * LinearMap.trace ℝ E (((R t x).flip v).flip v)) ({t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < L}) t)))

/-- The original frozen conclusion, repeated for checking the conditional glue. -/
def ShortTimeStatement : Prop :=
∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E] {H : Type v} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type w} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [ModelWithCorners.Boundaryless I] [T2Space M] [CompactSpace M] [ConnectedSpace M], (fun (flow : WithTop ℝ → (ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _)) → (ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)) → (ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) → Prop) => ∀ g₀ : Bundle.RiemannianMetric (TangentSpace I : M → Type _), ContMDiff I (ModelWithCorners.prod I (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) (⊤ : ℕ∞) (fun x => Bundle.TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g₀.inner x)) → ∃ (T : ℝ) (g : (ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _))) (c : (ℝ → CovariantDerivative I E (TangentSpace I : M → Type _))) (R : (ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E)), 0 < T ∧ g 0 = g₀ ∧ flow T g c R) (fun L g c R => ContMDiffOn (ModelWithCorners.prod (modelWithCornersSelf ℝ ℝ) I) (ModelWithCorners.prod I (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) (⊤ : ℕ∞) (fun p : ℝ × M => @Bundle.TotalSpace.mk' M (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (E →L[ℝ] E →L[ℝ] ℝ) p.2 ((g p.1).inner p.2)) (Set.prod ({t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < L}) Set.univ) ∧ (∀ t ∈ {t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < L}, CovariantDerivative.ContMDiffCovariantDerivative (c t) (⊤ : ℕ∞) ∧ (c t).torsion = 0 ∧ @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _ (Bundle.RiemannianBundle.mk (g t)) (c t) ∧ (∀ X Y Z : (x : M) → TangentSpace I x, ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x => Bundle.TotalSpace.mk' E x (Y x)) → ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x => Bundle.TotalSpace.mk' E x (Z x)) → ∀ x, R t x (X x) (Y x) (Z x) = LeanEval.Geometry.SphereTheorem.curv (c t) X Y Z x) ∧ (∀ x (v : TangentSpace I x), HasDerivWithinAt (fun s => (g s).inner x v v) (-2 * LinearMap.trace ℝ E (((R t x).flip v).flip v)) ({t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < L}) t)))

end Submission.Obl.SphereFlow__Ricci__short_time_classical_flow
