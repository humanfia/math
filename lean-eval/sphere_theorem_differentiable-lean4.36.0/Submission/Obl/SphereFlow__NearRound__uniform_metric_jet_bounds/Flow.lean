import Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds.JointRegularity
import Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds.CurvatureVector
import Submission.Obl.SphereFlow__Ricci__classical_test_field_bridge.Algebra

open Bundle Set
open scoped Manifold ContDiff

namespace Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Geometric normalized Ricci-flow data on the nonnegative time axis. -/
structure NormalizedFlow
    (g : ℝ → RiemannianMetric (TangentSpace I : M → Type _))
    (D : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _))
    (R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) (ρ : ℝ → ℝ) : Prop where
  sm : ContMDiffOn ((modelWithCornersSelf ℝ ℝ).prod I)
    (I.prod (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) ∞
    (fun p : ℝ × M => @TotalSpace.mk' M
      (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
      (E →L[ℝ] E →L[ℝ] ℝ) p.2 ((g p.1).inner p.2)) (Ici 0 ×ˢ univ)
  cs : ∀ t ∈ Ici (0 : ℝ), CovariantDerivative.ContMDiffCovariantDerivative (D t) ∞
  tor : ∀ t ∈ Ici (0 : ℝ), (D t).torsion = 0
  met : ∀ t ∈ Ici (0 : ℝ), @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M
    _ _ _ (RiemannianBundle.mk (g t)) (D t)
  curv : ∀ t ∈ Ici (0 : ℝ), ∀ X Y Z : (x : M) → TangentSpace I x,
    ContMDiff I I.tangent ∞ (T% X) → ContMDiff I I.tangent ∞ (T% Y) →
    ContMDiff I I.tangent ∞ (T% Z) →
    ∀ x, R t x (X x) (Y x) (Z x) = LeanEval.Geometry.SphereTheorem.curv (D t) X Y Z x
  ev : ∀ t ∈ Ici (0 : ℝ), ∀ x (v w : TangentSpace I x),
    HasDerivWithinAt (fun s => (g s).inner x v w)
      (-(LinearMap.trace ℝ E (((R t x).flip v).flip w) +
        LinearMap.trace ℝ E (((R t x).flip w).flip v)) + 2*ρ t*(g t).inner x v w) (Ici 0) t

variable [I.Boundaryless] [T2Space M]

/-- Convert the test-field equation into a pointwise tensor equation and retain
all the geometric regularity needed for the coordinate calculus. -/
theorem normalized_flow_of_test_fields
    (g : ℝ → RiemannianMetric (TangentSpace I : M → Type _))
    (D : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)) (ρ : ℝ → ℝ)
    (hjoint : ∀ X Y : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (T% X) → ContMDiff I I.tangent ∞ (T% Y) →
      ContMDiffOn ((modelWithCornersSelf ℝ ℝ).prod I) (modelWithCornersSelf ℝ ℝ) ∞
        (fun p : ℝ × M => (g p.1).inner p.2 (X p.2) (Y p.2)) (Ici 0 ×ˢ univ))
    (hD : ∀ t ∈ Ici (0 : ℝ), CovariantDerivative.ContMDiffCovariantDerivative (D t) ∞ ∧
      (D t).torsion = 0 ∧ @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
        (RiemannianBundle.mk (g t)) (D t))
    (hflow : ∀ t ∈ Ici (0 : ℝ), ∀ X Y : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (T% X) → ContMDiff I I.tangent ∞ (T% Y) →
      ∀ e : Fin (Module.finrank ℝ E) → (x : M) → TangentSpace I x,
      (∀ i, ContMDiff I I.tangent ∞ (T% (e i))) → ∀ x : M,
      (∀ i j, (g t).inner x (e i x) (e j x) = if i = j then 1 else 0) →
      HasDerivWithinAt (fun s : ℝ => (g s).inner x (X x) (Y x))
        (-2*(∑ i, (g t).inner x (LeanEval.Geometry.SphereTheorem.curv (D t) (e i) X Y x)
          (e i x)) + 2*ρ t*(g t).inner x (X x) (Y x)) (Ici 0) t) :
    ∃ R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E, NormalizedFlow g D R ρ := by
  classical
  let R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E := fun t =>
    if ht : t ∈ Ici (0 : ℝ) then
      let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g t⟩
      let : CovariantDerivative.ContMDiffCovariantDerivative (D t) ∞ := (hD t ht).1
      curvatureVector (D t) (hD t ht).2.1
    else 0
  have hR : ∀ t ∈ Ici (0 : ℝ), ∀ X Y Z : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (T% X) → ContMDiff I I.tangent ∞ (T% Y) →
      ContMDiff I I.tangent ∞ (T% Z) → ∀ x,
      R t x (X x) (Y x) (Z x) = LeanEval.Geometry.SphereTheorem.curv (D t) X Y Z x := by
    intro t ht X Y Z hX hY hZ x
    let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g t⟩
    let : CovariantDerivative.ContMDiffCovariantDerivative (D t) ∞ := (hD t ht).1
    dsimp only [R]
    erw [dite_eq_left ht]
    exact curvatureVector_apply (D t) (hD t ht).2.1 hX hY hZ x
  refine ⟨R, ⟨joint_metric_regularity g (Ici 0) hjoint, fun t ht => (hD t ht).1,
    fun t ht => (hD t ht).2.1, fun t ht => (hD t ht).2.2, hR, ?_⟩⟩
  have hd (t : ℝ) (ht : t ∈ Ici (0 : ℝ)) (x : M) (v w : TangentSpace I x) :
      HasDerivWithinAt (fun s => (g s).inner x v w)
        (-2*LinearMap.trace ℝ E (((R t x).flip v).flip w) + 2*ρ t*(g t).inner x v w) (Ici 0) t := by
    let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g t⟩
    let ob : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x) :=
      (stdOrthonormalBasis ℝ (TangentSpace I x)).reindex (finCongr rfl)
    obtain ⟨X, hX, hXx⟩ := Submission.Seed.SphereBridge.exists_smooth_vectorField_eq v
    obtain ⟨Y, hY, hYx⟩ := Submission.Seed.SphereBridge.exists_smooth_vectorField_eq w
    choose e he hex using fun i => Submission.Seed.SphereBridge.exists_smooth_vectorField_eq (ob i)
    have hon : ∀ i j, (g t).inner x (e i x) (e j x) = if i=j then 1 else 0 := by
      intro i j
      rw [hex i, hex j]
      exact orthonormal_iff_ite.mp ob.orthonormal i j
    have hf := hflow t ht X Y hX hY e he x hon
    have htr : LinearMap.trace ℝ E (((R t x).flip v).flip w) =
        ∑ i, (g t).inner x (LeanEval.Geometry.SphereTheorem.curv (D t) (e i) X Y x) (e i x) := by
      change LinearMap.trace ℝ (TangentSpace I x) (((R t x).flip v).flip w) = _
      erw [LinearMap.trace_eq_sum_inner _ ob]
      apply Finset.sum_congr rfl
      intro i _
      rw [← hex i, real_inner_comm]
      change (g t).inner x (R t x (e i x) v w) (e i x) = _
      rw [← hXx, ← hYx, hR t ht (e i) X Y (he i) hX hY]
    simpa only [hXx, hYx, ← htr] using hf
  intro t ht x v w
  convert ((hd t ht x v w).add (hd t ht x w v)).div_const 2 using 1
  · ext s
    simp only [Pi.add_apply]
    rw [(g s).symm x w v]
    ring
  · rw [(g t).symm x w v]
    ring

end Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds
