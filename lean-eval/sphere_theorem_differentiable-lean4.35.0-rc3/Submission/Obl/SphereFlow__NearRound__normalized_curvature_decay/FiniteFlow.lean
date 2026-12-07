import Submission.Obl.SphereFlow__metric_regularity
import Submission.Obl.SphereFlow__connection_regularity
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow
import Submission.Obl.SphereFlow__Ricci__maximalize_classical_flow
import Submission.Obl.SphereFlow__Ricci__classical_test_field_bridge
import Submission.Obl.SphereFlow__RicciFlow__finite_time_of_positive_scalar

open Bundle Set
open scoped Manifold ContDiff

namespace Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay

open Submission.Obl.SphereFlow__Ricci__maximalize_classical_flow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem classical_flow_mono {L L' : WithTop ℝ} (hL : L ≤ L')
    {g : ℝ → RiemannianMetric (TangentSpace I : M → Type _)}
    {D : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)}
    {R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E}
    (hF : Flow I M L' g D R) : Flow I M L g D R := by
  have hdom : Dom L ⊆ Dom L' := fun _ ht => ⟨ht.1, ht.2.trans_le hL⟩
  refine ⟨hF.1.mono (Set.prod_mono hdom Subset.rfl), ?_⟩
  intro t ht
  obtain ⟨hsm, htor, hmet, hR, hev⟩ := hF.2 t (hdom ht)
  exact ⟨hsm, htor, hmet, hR, fun x v => (hev x v).mono hdom⟩

/-- Positive sectional curvature makes the scalar trace positive, in any
dimension at least two. Global fields need only be orthonormal at the point. -/
theorem scalar_positive_of_sectional_positive (hn : 2 ≤ Module.finrank ℝ E)
    (g : RiemannianMetric (TangentSpace I : M → Type _))
    (A : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hsec : ∀ X Y : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X x)) →
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Y x)) →
      ∀ x : M, g.inner x (X x) (X x) = 1 → g.inner x (Y x) (Y x) = 1 →
      g.inner x (X x) (Y x) = 0 →
      0 < g.inner x (LeanEval.Geometry.SphereTheorem.curv A X Y Y x) (X x))
    (e : Fin (Module.finrank ℝ E) → (x : M) → TangentSpace I x)
    (he : ∀ i, ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (e i x)))
    (x : M) (hframe : ∀ i j, g.inner x (e i x) (e j x) = if i = j then 1 else 0) :
    0 < ∑ i, ∑ j, g.inner x (LeanEval.Geometry.SphereTheorem.curv A (e i) (e j) (e j) x)
      (e i x) := by
  classical
  have hdiag (i : Fin (Module.finrank ℝ E)) :
      g.inner x (LeanEval.Geometry.SphereTheorem.curv A (e i) (e i) (e i) x) (e i x) = 0 := by
    simp [LeanEval.Geometry.SphereTheorem.curv, VectorField.mlieBracket_self]
  have hoff (i j : Fin (Module.finrank ℝ E)) (hij : i ≠ j) :
      0 < g.inner x (LeanEval.Geometry.SphereTheorem.curv A (e i) (e j) (e j) x) (e i x) :=
    hsec (e i) (e j) (he i) (he j) x (by simpa using hframe i i)
      (by simpa using hframe j j) (by simpa [hij] using hframe i j)
  have hnonneg (i j : Fin (Module.finrank ℝ E)) :
      0 ≤ g.inner x (LeanEval.Geometry.SphereTheorem.curv A (e i) (e j) (e j) x) (e i x) := by
    by_cases hij : i = j
    · subst j
      exact (hdiag i).ge
    · exact (hoff i j hij).le
  let i : Fin (Module.finrank ℝ E) := ⟨0, by omega⟩
  let j : Fin (Module.finrank ℝ E) := ⟨1, by omega⟩
  have hij : i ≠ j := by intro h; have := congrArg Fin.val h; simp [i, j] at this
  apply Finset.sum_pos' (fun a _ => Finset.sum_nonneg (fun b _ => hnonneg a b))
  exact ⟨i, Finset.mem_univ _,
    Finset.sum_pos' (fun b _ => hnonneg i b) ⟨j, Finset.mem_univ _, hoff i j hij⟩⟩

variable [I.Boundaryless] [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- Positive sectional curvature gives a finite maximal classical Ricci flow.
This uses no quantitative pinching improvement. -/
theorem finite_maximal_flow_of_positive_sectional (hn : 2 ≤ Module.finrank ℝ E)
    (h : RiemannianMetric (TangentSpace I : M → Type _))
    (A : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hsm : ∀ X Y : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X x)) →
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Y x)) →
      ContMDiff I (modelWithCornersSelf ℝ ℝ) ∞ (fun x => h.inner x (X x) (Y x)))
    (htor : A.torsion = 0)
    (hmet : @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
      (RiemannianBundle.mk h) A)
    (hsec : ∀ X Y : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X x)) →
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Y x)) →
      ∀ x : M, h.inner x (X x) (X x) = 1 → h.inner x (Y x) (Y x) = 1 →
      h.inner x (X x) (Y x) = 0 →
      0 < h.inner x (LeanEval.Geometry.SphereTheorem.curv A X Y Y x) (X x)) :
    ∃ (T : ℝ) (g : ℝ → RiemannianMetric (TangentSpace I : M → Type _))
      (D : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _))
      (R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E),
      0 < T ∧ g 0 = h ∧ Flow I M (T : WithTop ℝ) g D R ∧
      (∀ (L' : WithTop ℝ) (g' : ℝ → RiemannianMetric (TangentSpace I : M → Type _))
        (D' : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _))
        (R' : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E),
        (T : WithTop ℝ) < L' → Flow I M L' g' D' R' →
        (∀ t ∈ Dom (T : WithTop ℝ), g' t = g t) → False) := by
  have hstrong := Submission.SphereFlow.metric_regularity h hsm
  have hA := Submission.SphereFlow.connection_regularity h hstrong A htor hmet
  have hscalar := scalar_positive_of_sectional_positive hn h A hsec
  obtain ⟨B, hB⟩ := Submission.SphereFlow.RicciFlow.finite_time_of_positive_scalar
    h hstrong A hA htor hmet hscalar
  obtain ⟨L, g, D, R, hL, hinit, hF, hmax⟩ := exists_maximal_flow
    (Submission.SphereFlow.Ricci.short_time_classical_flow h hstrong)
  induction L using WithTop.recTopCoe with
  | coe T =>
    exact ⟨T, g, D, R, WithTop.coe_pos.mp hL, hinit, hF, hmax⟩
  | top =>
    exfalso
    let T : ℝ := max B 0 + 1
    have hT : 0 < T := by dsimp [T]; linarith [le_max_right B 0]
    have hBT : B < T := by dsimp [T]; linarith [le_max_left B 0]
    have hFT : Flow I M (T : WithTop ℝ) g D R := classical_flow_mono le_top hF
    have hmet0 : @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
        (RiemannianBundle.mk (g 0)) A := by rw [hinit]; exact hmet
    obtain ⟨D', hD'zero, hD'flow, _⟩ := Submission.SphereFlow.Ricci.classical_test_field_bridge
      T hT g D R hFT A hA htor hmet0
    exact (not_le_of_gt hBT) (hB g D' T hinit hD'zero hD'flow.1 hD'flow.2.1 hD'flow.2.2)

end Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay
