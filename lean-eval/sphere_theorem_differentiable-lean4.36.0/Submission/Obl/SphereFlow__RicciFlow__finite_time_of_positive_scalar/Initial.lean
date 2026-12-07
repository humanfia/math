import Submission.Obl.SphereFlow__RicciFlow__finite_time_of_positive_scalar.Frames
import Submission.Obl.SphereFlow__PIC2__curvature_compact

open Bundle Set
open scoped Manifold ContDiff

namespace Submission.Obl.SphereFlow__RicciFlow__finite_time_of_positive_scalar

open Submission.Obl.SphereFlow__quarter_pinched_pic2
open Submission.Obl.SphereFlow__PIC2__curvature_compact

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M] [Nonempty M]

/-- Positive scalar curvature excludes a zero-dimensional tangent space. -/
theorem finrank_pos_of_positive_scalar
    (g : RiemannianMetric (TangentSpace I : M → Type _))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hpos : ∀ X : Fin (Module.finrank ℝ E) → (x : M) → TangentSpace I x,
      (∀ i, ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X i x))) →
      ∀ x, (∀ i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0) →
      0 < ∑ i, ∑ j, g.inner x
        (LeanEval.Geometry.SphereTheorem.curv cov (X i) (X j) (X j) x) (X i x)) :
    0 < Module.finrank ℝ E := by
  by_contra hn
  have hn : Module.finrank ℝ E = 0 := Nat.eq_zero_of_not_pos hn
  have hempty : IsEmpty (Fin (Module.finrank ℝ E)) := by rw [hn]; infer_instance
  let := hempty
  obtain ⟨x⟩ := ‹Nonempty M›
  have h := hpos (fun _ x => 0) (fun i => isEmptyElim i) x (fun i => isEmptyElim i)
  simp at h

/-- Compactness makes positivity of scalar curvature uniform over all points
and all smooth frames orthonormal at the point. -/
theorem exists_uniform_scalar_lower_bound
    (g : RiemannianMetric (TangentSpace I : M → Type _))
    (hg : ContMDiff I (I.prod (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) ∞
      (fun x : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g.inner x)))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hc : cov.ContMDiffCovariantDerivative ∞) (htor : cov.torsion = 0)
    (hmet : @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
      (RiemannianBundle.mk g) cov)
    (hpos : ∀ X : Fin (Module.finrank ℝ E) → (x : M) → TangentSpace I x,
      (∀ i, ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X i x))) →
      ∀ x, (∀ i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0) →
      0 < ∑ i, ∑ j, g.inner x
        (LeanEval.Geometry.SphereTheorem.curv cov (X i) (X j) (X j) x) (X i x)) :
    ∃ a : ℝ, 0 < a ∧
      ∀ X : Fin (Module.finrank ℝ E) → (x : M) → TangentSpace I x,
      (∀ i, ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X i x))) →
      ∀ x, (∀ i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0) →
      a ≤ ∑ i, ∑ j, g.inner x
        (LeanEval.Geometry.SphereTheorem.curv cov (X i) (X j) (X j) x) (X i x) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
  let : IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _) :=
    ⟨g.inner, hg, fun _ _ _ => rfl⟩
  let : cov.ContMDiffCovariantDerivative ∞ := hc
  let : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ)
    (finrank_pos_of_positive_scalar g cov hpos)
  have hinner (x : M) (v w : TangentSpace I x) : inner ℝ v w = g.inner x v w := rfl
  obtain ⟨K, hK, hframes, hcover⟩ := compact_frames cov htor hmet
  let tr : (Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) →
    Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ) → ℝ :=
    fun R => ∑ i, ∑ j, R i j i j
  have htr : Continuous tr := by
    apply continuous_finsetSum
    intro i _
    apply continuous_finsetSum
    intro j _
    fun_prop
  have hKpos : ∀ R ∈ K, 0 < tr R := by
    intro R hR
    obtain ⟨X, x, hX, rfl⟩ := hframes R hR
    have hX' : ∀ i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0 := by
      intro i j
      by_cases hij : i = j <;>
        simpa only [metricForm_apply, hinner, hij, ite_true, ite_false] using hX i j
    have h := hpos (fun i => X i) (fun i => (X i).contMDiff) x hX'
    simpa only [tr, frameTensor, curvatureForm_apply, curvature_eq cov htor, hinner] using h
  obtain ⟨a, ha, hbound⟩ := hK.exists_forall_le' htr.continuousOn hKpos
  refine ⟨a, ha, ?_⟩
  intro X hX x hx
  let Y : Fin (Module.finrank ℝ E) → Fields I M := fun i => ⟨X i, hX i⟩
  have hY : IsFrame Y x := by
    intro i j
    change inner ℝ (X i x) (X j x) = _
    rw [hinner]
    by_cases hij : i = j <;> simpa only [hij, ite_true, ite_false] using hx i j
  have h := hbound (frameTensor cov Y x) (hcover Y x hY)
  convert! h using 1
  simp only [tr, frameTensor, curvatureForm_apply, curvature_eq cov htor, hinner, Y]
  rfl

/-- Positive initial scalar curvature has a uniform positive margin,
with a smooth pointwise orthonormal frame witnessing it at every point. -/
theorem initial_scalar_margin : ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [I.Boundaryless] [T2Space M] [CompactSpace M] [Nonempty M] (g₀ : Bundle.RiemannianMetric (TangentSpace I : M → Type _)), ContMDiff I (I.prod (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g₀.inner x)) → ∀ cov₀ : CovariantDerivative I E (TangentSpace I : M → Type _), cov₀.ContMDiffCovariantDerivative (⊤ : ℕ∞) → cov₀.torsion = 0 → @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _ (Bundle.RiemannianBundle.mk (g₀)) (cov₀) → (∀ X : Fin (Module.finrank ℝ E) → (x : M) → TangentSpace I x, (∀ i, ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X i x))) → ∀ x : M, (∀ i j, (g₀).inner x (X i x) (X j x) = if i = j then 1 else 0) → 0 < ∑ i, ∑ j, (g₀).inner x (LeanEval.Geometry.SphereTheorem.curv (cov₀) (X i) (X j) (X j) x) (X i x)) → 0 < Module.finrank ℝ E ∧ ∃ a : ℝ, 0 < a ∧ ∀ x : M, ∃ X : Fin (Module.finrank ℝ E) → (x : M) → TangentSpace I x, (∀ i, ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X i x))) ∧ (∀ i j, (g₀).inner x (X i x) (X j x) = if i = j then 1 else 0) ∧ a ≤ ∑ i, ∑ j, (g₀).inner x (LeanEval.Geometry.SphereTheorem.curv (cov₀) (X i) (X j) (X j) x) (X i x) := by
  intro E _ _ _ _ H _ I M _ _ _ _ _ _ _ g₀ hg₀ cov₀ hcov₀ htor₀ hmet₀ hpos
  refine ⟨finrank_pos_of_positive_scalar g₀ cov₀ hpos, ?_⟩
  obtain ⟨a, ha, hbound⟩ :=
    exists_uniform_scalar_lower_bound g₀ hg₀ cov₀ hcov₀ htor₀ hmet₀ hpos
  refine ⟨a, ha, ?_⟩
  intro x
  obtain ⟨X, hX, horth⟩ := exists_orthonormal_smooth_frame g₀ x
  exact ⟨X, hX, horth, hbound X hX x horth⟩

end Submission.Obl.SphereFlow__RicciFlow__finite_time_of_positive_scalar
