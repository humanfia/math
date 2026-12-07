import Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime

/-!
# The scalar trace in an orthonormal frame

The metric trace `traceForm` of the Ricci form of a curvature tensor, computed in any basis of
the model fibre, equals the double curvature trace in any family of smooth fields that is
orthonormal at the point.
-/

open Bundle Set
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__RicciFlow__scalar_trace_regular

open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A family of `finrank` vectors that is orthonormal for a bilinear form is a basis. -/
noncomputable def orthoBasis (G : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (v : Fin (Module.finrank ℝ E) → E)
    (hv : ∀ i j, G (v i) (v j) = if i = j then 1 else 0) :
    Module.Basis (Fin (Module.finrank ℝ E)) ℝ E :=
  basisOfLinearIndependentOfCardEqFinrank' v
    (by
      rw [Fintype.linearIndependent_iff]
      intro c hc j
      have h := congrArg (fun u => G u (v j)) hc
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, hv,
        smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ite_true, map_zero, LinearMap.zero_apply] at h
      exact h)
    (by simp)

@[simp] lemma orthoBasis_apply (G : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (v : Fin (Module.finrank ℝ E) → E)
    (hv : ∀ i j, G (v i) (v j) = if i = j then 1 else 0) (i : Fin (Module.finrank ℝ E)) :
    orthoBasis G v hv i = v i := by
  simp [orthoBasis]

/-- The metric trace of the Ricci form is the double curvature trace in a frame that is
orthonormal at the point. -/
theorem traceForm_frame (g₀ : RiemannianMetric (TangentSpace I : M → Type _))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (Rt : M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E)
    (hR : ∀ X Y Z : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent (⊤ : ℕ∞) (fun x => TotalSpace.mk' E x (X x)) →
      ContMDiff I I.tangent (⊤ : ℕ∞) (fun x => TotalSpace.mk' E x (Y x)) →
      ContMDiff I I.tangent (⊤ : ℕ∞) (fun x => TotalSpace.mk' E x (Z x)) →
      ∀ x, Rt x (X x) (Y x) (Z x) = LeanEval.Geometry.SphereTheorem.curv cov X Y Z x)
    (b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E)
    (X : Fin (Module.finrank ℝ E) → (x : M) → TangentSpace I x)
    (hX : ∀ i, ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => TotalSpace.mk' E x (X i x)))
    (x : M) (hON : ∀ i j, g₀.inner x (X i x) (X j x) = if i = j then 1 else 0) :
    traceForm b (fun v w => g₀.inner x v w) (fun v w => ricInt Rt x v w) =
      ∑ i, ∑ j, g₀.inner x (LeanEval.Geometry.SphereTheorem.curv cov (X i) (X j) (X j) x)
        (X i x) := by
  classical
  set G : E →ₗ[ℝ] E →ₗ[ℝ] ℝ := bil (E := E) (g₀.inner x) with hGdef
  have hGs : ∀ v w, G v w = G w v := fun v w => g₀.symm x v w
  have hGp : ∀ v, v ≠ 0 → 0 < G v v := fun v hv => g₀.pos x v hv
  have hv : ∀ i j, G (X i x) (X j x) = if i = j then 1 else 0 := hON
  set e := orthoBasis G (fun i => X i x) hv with hedef
  have he : ∀ i, e i = X i x := fun i => orthoBasis_apply G _ hv i
  have hgram : (Matrix.of fun a c => G (e a) (e c)) = 1 := by
    ext a c
    simp only [Matrix.of_apply, he, hv, Matrix.one_apply]
  have hGb : (Matrix.of fun i j => G (b i) (b j)).det ≠ 0 :=
    (gram_posDef b G hGs hGp).det_pos.ne'
  have hGe : (Matrix.of fun i j => G (e i) (e j)).det ≠ 0 := by
    rw [hgram, Matrix.det_one]; exact one_ne_zero
  have h1 := traceForm_eq_basis b e G (ricBil Rt x) hGb
  have h2 : ∀ v w : E, ricInt Rt x v w = ∑ a, G (Rt x (e a) v w) (e a) := by
    intro v w
    rw [ricInt, trace_eq_sum_gram e G hGs hGe, hgram, inv_one]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    rfl
  calc traceForm b (fun v w => g₀.inner x v w) (fun v w => ricInt Rt x v w)
      = ∑ i, ∑ j, (Matrix.of fun a c => G (e a) (e c))⁻¹ i j * ricBil Rt x (e i) (e j) := h1
    _ = ∑ i, ricInt Rt x (e i) (e i) := by
        rw [hgram, inv_one]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
          Finset.mem_univ, ite_true, ricBil_apply]
    _ = ∑ i, ∑ a, g₀.inner x (LeanEval.Geometry.SphereTheorem.curv cov (X a) (X i) (X i) x)
          (X a x) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [h2]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [he, he, hR (X a) (X i) (X i) (hX a) (hX i) (hX i) x]
        rfl
    _ = _ := Finset.sum_comm

end Submission.Obl.SphereFlow__RicciFlow__scalar_trace_regular
