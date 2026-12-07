import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.TensorFamily

/-! Tensor reconstruction commutes with the weighted scalar-system operator. -/

open Bundle Set
open scoped Manifold ContDiff

set_option linter.unusedSectionVars false

namespace Submission.Obl.SphereFlow__Ricci__short_time_classical_flow
namespace SystemGeometry.SmoothSpanningFrame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M]
  {κ : Type} [Fintype κ] (F : SmoothSpanningFrame (I := I) (M := M) κ)

noncomputable local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  inferInstanceAs (NormedAddCommGroup E)

noncomputable local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  inferInstanceAs (NormedSpace ℝ E)

noncomputable def decodeLinear (x : M) : (κ → κ → ℝ) →ₗ[ℝ]
    (TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ) where
  toFun := F.decode x
  map_add' := F.decode_add x
  map_smul' := F.decode_smul x

lemma decode_weighted_sum {ι : Type*} [Fintype ι] (x : M)
    (w : ι → ℝ) (Q : ι → κ → κ → ℝ) :
    F.decode x (fun a b => ∑ i, w i * Q i a b) = ∑ i, w i • F.decode x (Q i) := by
  have heq : (fun a b => ∑ i, w i * Q i a b) = ∑ i, w i • Q i := by
    ext a b
    simp
  rw [heq]
  change F.decodeLinear x (∑ i, w i • Q i) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact (F.decodeLinear x).map_smul (w i) (Q i)

lemma decode_symmetrize_diag (x : M) (Q : κ → κ → ℝ) (v : TangentSpace I x) :
    F.decode x (symmetrize Q) v v = F.decode x Q v v := by
  rw [F.decode_symmetrize]
  ring

/-- For the quadratic metric equation no symmetry premise on the encoded
operator is needed. -/
lemma decode_symmetrize_complement_diag (x : M)
    (B : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ)
    (Q : κ → κ → ℝ) (v : TangentSpace I x) :
    F.decode x (symmetrize (F.encode x B + Q - F.encode x (F.decode x Q))) v v = B v v := by
  rw [F.decode_symmetrize_diag, F.decode_complement]

/-- A partition-weighted chart operator reconstructs the common intrinsic
quadratic operator. Only charts carrying nonzero weight matter. -/
lemma decode_symmetrize_weighted_diag {ι : Type*} [Fintype ι] (x : M)
    (w : ι → ℝ) (hw : ∑ i, w i = 1) (Q : ι → κ → κ → ℝ)
    (v : TangentSpace I x) (r : ℝ)
    (hQ : ∀ i, w i ≠ 0 → F.decode x (symmetrize (Q i)) v v = r) :
    F.decode x (symmetrize (fun a b => ∑ i, w i * Q i a b)) v v = r := by
  rw [F.decode_symmetrize_diag, F.decode_weighted_sum]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  calc
    ∑ i, w i * F.decode x (Q i) v v = ∑ i, w i * r := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : w i = 0
      · simp only [hi, zero_mul]
      · rw [← F.decode_symmetrize_diag x (Q i) v, hQ i hi]
    _ = r := by rw [← Finset.sum_mul, hw, one_mul]

/-- The exact componentwise ODE for a glued scalar system gives the intrinsic
quadratic metric ODE after reconstruction. -/
lemma metricFamily_hasDerivWithinAt_weighted {ι : Type*} [Fintype ι] {D : Set ℝ}
    {U : ℝ → M → κ → κ → ℝ} {g : ℝ → RiemannianMetric (TangentSpace I : M → Type _)}
    (heq : ∀ t ∈ D, ∀ x (v v' : TangentSpace I x),
      (g t).inner x v v' = F.decode x (symmetrize (U t x)) v v')
    {t : ℝ} (ht : t ∈ D) (x : M) (v : TangentSpace I x)
    (w : ι → ℝ) (hw : ∑ i, w i = 1) (Q : ι → κ → κ → ℝ) (r : ℝ)
    (hU : ∀ a b, HasDerivWithinAt (fun s => U s x a b) (∑ i, w i * Q i a b) D t)
    (hQ : ∀ i, w i ≠ 0 → F.decode x (symmetrize (Q i)) v v = r) :
    HasDerivWithinAt (fun s => (g s).inner x v v) r D t := by
  have hh := F.metricFamily_hasDerivWithinAt heq ht x v v hU
  rw [F.decode_symmetrize_weighted_diag x w hw Q v r hQ] at hh
  exact hh

end SystemGeometry.SmoothSpanningFrame
end Submission.Obl.SphereFlow__Ricci__short_time_classical_flow
