import Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization.Curvature
import Submission.Obl.SphereFlow__Ricci__classical_test_field_bridge.Algebra

open Bundle Set
open scoped Manifold ContDiff

set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [I.Boundaryless] [CompactSpace M]

/-- The metric regularity assumed in the frozen theorem. -/
def MetricTests (g : ℝ → RiemannianMetric (TangentSpace I : M → Type _)) (S : Set ℝ) : Prop :=
  ∀ X Y : (x : M) → TangentSpace I x,
    ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X x)) →
    ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Y x)) →
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => (g p.1).inner p.2 (X p.2) (Y p.2)) (S ×ˢ univ)

/-- Slice-wise torsion-freeness and weak metric compatibility. -/
def ConnectionTests (g : ℝ → RiemannianMetric (TangentSpace I : M → Type _))
    (D : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)) (S : Set ℝ) : Prop :=
  ∀ t ∈ S, (D t).torsion = 0 ∧
    @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
      (RiemannianBundle.mk (g t)) (D t)

/-- The frame-tested Ricci equation assumed in the frozen theorem. -/
def RicciTests (g : ℝ → RiemannianMetric (TangentSpace I : M → Type _))
    (D : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)) (S : Set ℝ) : Prop :=
  ∀ t ∈ S, ∀ X Y : (x : M) → TangentSpace I x,
    ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X x)) →
    ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Y x)) →
    ∀ e : Fin (Module.finrank ℝ E) → (x : M) → TangentSpace I x,
    (∀ i, ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (e i x))) →
    ∀ x : M, (∀ i j, (g t).inner x (e i x) (e j x) = if i = j then 1 else 0) →
      HasDerivWithinAt (fun s : ℝ => (g s).inner x (X x) (Y x))
        (-2 * ∑ i, (g t).inner x
          (LeanEval.Geometry.SphereTheorem.curv (D t) (e i) X Y x) (e i x)) S t

/-- The weak flow admits a genuine pointwise curvature tensor in every time slice. -/
theorem exists_flow_curvature
    (g : ℝ → RiemannianMetric (TangentSpace I : M → Type _))
    (D : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)) (S : Set ℝ)
    (hg : MetricTests g S) (hD : ConnectionTests g D S) :
    ∃ R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E,
      ∀ t ∈ S, ∀ X Y Z : (x : M) → TangentSpace I x,
        ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X x)) →
        ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Y x)) →
        ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Z x)) →
        ∀ x, R t x (X x) (Y x) (Z x) = LeanEval.Geometry.SphereTheorem.curv (D t) X Y Z x := by
  classical
  have hex (t : ℝ) : ∃ R : M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E,
      t ∈ S → ∀ X Y Z : (x : M) → TangentSpace I x,
        ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X x)) →
        ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Y x)) →
        ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Z x)) →
        ∀ x, R x (X x) (Y x) (Z x) = LeanEval.Geometry.SphereTheorem.curv (D t) X Y Z x := by
    by_cases ht : t ∈ S
    · let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g t⟩
      let : (D t).ContMDiffCovariantDerivative ∞ := connection_slice_of_tests g D S hg hD ht
      exact ⟨pointCurvature (D t) (hD t ht).1, fun _ X Y Z hX hY hZ x =>
        pointCurvature_apply (D t) (hD t ht).1 hX hY hZ x⟩
    · exact ⟨0, fun h => (ht h).elim⟩
  choose R hR using hex
  exact ⟨R, hR⟩

/-- Frame testing is the usual Ricci equation on arbitrary tangent vectors. -/
theorem ricci_derivative_of_tests
    (g : ℝ → RiemannianMetric (TangentSpace I : M → Type _))
    (D : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)) (S : Set ℝ)
    (hflow : RicciTests g D S)
    (R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E)
    (hR : ∀ t ∈ S, ∀ X Y Z : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X x)) →
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Y x)) →
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Z x)) →
      ∀ x, R t x (X x) (Y x) (Z x) = LeanEval.Geometry.SphereTheorem.curv (D t) X Y Z x)
    {t : ℝ} (ht : t ∈ S) (x : M) (v w : TangentSpace I x) :
    HasDerivWithinAt (fun s : ℝ => (g s).inner x v w)
      (-2 * LinearMap.trace ℝ E (((R t x).flip v).flip w)) S t := by
  classical
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g t⟩
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  obtain ⟨X, hX, hXx⟩ := Submission.Seed.SphereBridge.exists_smooth_vectorField_eq v
  obtain ⟨Y, hY, hYx⟩ := Submission.Seed.SphereBridge.exists_smooth_vectorField_eq w
  choose e he hex using fun i : Fin (Module.finrank ℝ E) =>
    Submission.Seed.SphereBridge.exists_smooth_vectorField_eq (b i)
  have heo : ∀ i j, (g t).inner x (e i x) (e j x) = if i = j then 1 else 0 := by
    intro i j
    change inner ℝ (e i x) (e j x) = _
    simpa only [hex] using (orthonormal_iff_ite.mp b.orthonormal i j)
  have hd := hflow t ht X Y hX hY e he x heo
  have htrace : LinearMap.trace ℝ E (((R t x).flip v).flip w) =
      ∑ i, (g t).inner x (LeanEval.Geometry.SphereTheorem.curv (D t) (e i) X Y x) (e i x) := by
    let A : TangentSpace I x →ₗ[ℝ] TangentSpace I x := ((R t x).flip v).flip w
    have htr := Submission.Obl.SphereFlow__Ricci__classical_test_field_bridge.trace_eq_frame_sum
      A (fun i => e i x) heo
    refine htr.trans ?_
    apply Finset.sum_congr rfl
    intro i _
    rw [← hR t ht (e i) X Y (he i) hX hY x, hXx, hYx]
    rfl
  rw [hXx, hYx] at hd
  exact hd.congr_deriv (congrArg (fun a : ℝ => -2 * a) htrace.symm)

end Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization
