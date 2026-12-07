import Mathlib
import ChallengeDeps
import Submission.Obl.SphereFlow__RicciFlow__scalar_trace_regular

/-!
# Frames orthonormal at a point

* `exists_orthonormal_fields`: globally smooth vector fields whose values at a point are
  orthonormal for a given metric;
* `trace_eq_sum_orthonormal`, `ricInt_eq_sum_orthonormal`: traces in a basis orthonormal for a
  symmetric bilinear form;
* `bilin_expand`, `sum_repr_mul_repr`: an orthonormal family written in a basis `b`; the
  products of its coordinates sum to the inverse Gram matrix of `b`.
-/

open Bundle Set
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__ScalarEvolution__evolution_of_contracted_bianchi

open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime
open Submission.Obl.SphereFlow__RicciFlow__scalar_trace_regular

section LinAlg

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The trace of an endomorphism in a family of `finrank` vectors orthonormal for a symmetric
bilinear form. -/
theorem trace_eq_sum_orthonormal (G : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hGs : ∀ v w, G v w = G w v)
    (v : Fin (Module.finrank ℝ E) → E) (hv : ∀ i j, G (v i) (v j) = if i = j then 1 else 0)
    (T : E →ₗ[ℝ] E) :
    LinearMap.trace ℝ E T = ∑ a, G (T (v a)) (v a) := by
  classical
  set e := orthoBasis G v hv with hedef
  have he : ∀ i, e i = v i := fun i => orthoBasis_apply G v hv i
  have hgram : (Matrix.of fun a c => G (e a) (e c)) = 1 := by
    ext a c
    simp only [Matrix.of_apply, he, hv, Matrix.one_apply]
  have hGe : (Matrix.of fun i j => G (e i) (e j)).det ≠ 0 := by
    rw [hgram, Matrix.det_one]; exact one_ne_zero
  rw [trace_eq_sum_gram e G hGs hGe T, hgram, inv_one]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true, he]

omit [FiniteDimensional ℝ E] in
/-- Expansion of a bilinear form in the coordinates of a basis. -/
theorem bilin_expand {n : ℕ} (b : Module.Basis (Fin n) ℝ E) (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (u w : E) :
    B u w = ∑ a, ∑ c, b.repr u a * b.repr w c * B (b a) (b c) := by
  conv_lhs => rw [← b.sum_repr u, ← b.sum_repr w]
  rw [LinearMap.map_sum₂]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [LinearMap.map_smul₂, map_sum, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_smul, smul_eq_mul]
  ring

omit [FiniteDimensional ℝ E] in
/-- For a family orthonormal for `G`, the products of its coordinates in a basis `b` sum to the
inverse Gram matrix of `b`. -/
theorem sum_repr_mul_repr {n : ℕ} (b : Module.Basis (Fin n) ℝ E) (G : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (v : Fin n → E) (hv : ∀ i j, G (v i) (v j) = if i = j then 1 else 0) (a c : Fin n) :
    ∑ i, b.repr (v i) a * b.repr (v i) c = (Matrix.of fun a c => G (b a) (b c))⁻¹ a c := by
  classical
  set V : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i a => b.repr (v i) a with hV
  set Gm : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun a c => G (b a) (b c) with hGm
  have h1 : V * Gm * V.transpose = 1 := by
    ext i j
    rw [Matrix.one_apply, ← hv i j, bilin_expand b G (v i) (v j)]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, hV, hGm, Matrix.of_apply,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
    ring
  have h2 : Gm * (V.transpose * V) = 1 := by
    have h3 : V * (Gm * V.transpose) = 1 := by rw [← Matrix.mul_assoc]; exact h1
    have h4 := mul_eq_one_comm.mp h3
    rwa [Matrix.mul_assoc] at h4
  have h5 : Gm⁻¹ = V.transpose * V := Matrix.inv_eq_right_inv h2
  rw [h5]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, hV, Matrix.of_apply]

omit [FiniteDimensional ℝ E] in
/-- The coordinates of a vector in a basis, through the inverse Gram matrix of a symmetric
nondegenerate bilinear form. -/
theorem repr_eq_inv_gram {n : ℕ} (b : Module.Basis (Fin n) ℝ E) (G : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hGs : ∀ v w, G v w = G w v) (hG : (Matrix.of fun a c => G (b a) (b c)).det ≠ 0) (w : E)
    (k : Fin n) :
    b.repr w k = ∑ l, (Matrix.of fun a c => G (b a) (b c))⁻¹ k l * G w (b l) := by
  classical
  set Gm : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun a c => G (b a) (b c) with hGm
  have hinv : Gm⁻¹ * Gm = 1 := Matrix.nonsing_inv_mul Gm (isUnit_iff_ne_zero.mpr hG)
  have hexp : ∀ l, G w (b l) = ∑ m, b.repr w m * Gm l m := by
    intro l
    conv_lhs => rw [← b.sum_repr w]
    rw [LinearMap.map_sum₂]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [LinearMap.map_smul₂, smul_eq_mul, hGm, Matrix.of_apply, hGs (b m) (b l)]
  simp only [hexp, Finset.mul_sum]
  rw [Finset.sum_comm]
  have h1 : ∀ m, ∑ l, Gm⁻¹ k l * (b.repr w m * Gm l m) =
      b.repr w m * (Gm⁻¹ * Gm) k m := by
    intro m
    rw [Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  simp only [h1, hinv, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

end LinAlg

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- Globally smooth vector fields whose values at `q` are orthonormal for `g₀`. -/
theorem exists_orthonormal_fields (g₀ : RiemannianMetric (TangentSpace I : M → Type _))
    (q : M) :
    ∃ X : Fin (Module.finrank ℝ E) → (x : M) → TangentSpace I x,
      (∀ i, ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => TotalSpace.mk' E x (X i x))) ∧
      ∀ i j, g₀.inner q (X i q) (X j q) = if i = j then 1 else 0 := by
  classical
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g₀⟩
  let ob := stdOrthonormalBasis ℝ (TangentSpace I q)
  have hfin : Module.finrank ℝ (TangentSpace I q) = Module.finrank ℝ E := rfl
  let ob' := ob.reindex (finCongr hfin)
  choose X hX hXq using fun i =>
    Submission.Seed.SphereBridge.exists_smooth_vectorField_eq (I := I) (ob' i)
  refine ⟨X, hX, fun i j => ?_⟩
  rw [hXq i, hXq j]
  exact orthonormal_iff_ite.mp ob'.orthonormal i j

omit [IsManifold I ∞ M] [T2Space M] in
/-- The Ricci form of a curvature tensor as a trace in a frame orthonormal at the point. -/
theorem ricInt_eq_sum_orthonormal (g₀ : RiemannianMetric (TangentSpace I : M → Type _))
    (Rt : M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) (q : M) (v : Fin (Module.finrank ℝ E) → E)
    (hv : ∀ i j, g₀.inner q (v i) (v j) = if i = j then 1 else 0) (u w : E) :
    ricInt Rt q u w = ∑ a, g₀.inner q (Rt q (v a) u w) (v a) := by
  rw [ricInt, trace_eq_sum_orthonormal (bil (E := E) (g₀.inner q)) (fun v w => g₀.symm q v w)
    v hv]
  rfl

end Manifold

end Submission.Obl.SphereFlow__ScalarEvolution__evolution_of_contracted_bianchi
