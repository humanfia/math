import Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay.ScalarGeometry
import Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay.GradientAlgebra

/-! Relocated from the same-tree o083/x0300 development.

Intrinsic squared scalar-gradient norm and its orthonormal-frame formulas. -/

set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay

open Bundle
open scoped Manifold ContDiff
open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The tensor product of two real linear forms. -/
def covectorProduct (l m : E →ₗ[ℝ] ℝ) : E →ₗ[ℝ] E →ₗ[ℝ] ℝ where
  toFun v := (l v) • m
  map_add' v w := by simp only [map_add, add_smul]
  map_smul' r v := by simp only [map_smul, smul_smul, RingHom.id_apply]; rfl

/-- Squared dual-metric norm of a linear form, defined using a fixed basis. -/
noncomputable def covectorNormSq
    (g : RiemannianMetric (TangentSpace I : M → Type _)) (x : M) (l : E →ₗ[ℝ] ℝ) : ℝ :=
  traceForm (Module.finBasis ℝ E) (fun v w => g.inner x v w) (fun v w => l v * l w)

/-- Squared norm of the scalar gradient, independent of a choice of orthonormal frame. -/
noncomputable def scalarGradientSq
    (g : RiemannianMetric (TangentSpace I : M → Type _)) (f : M → ℝ) (x : M) : ℝ :=
  covectorNormSq (I := I) g x (mvfderiv I f x).toLinearMap

/-- Orthonormal-frame formula for the dual norm. -/
theorem covectorNormSq_eq_sum
    (g : RiemannianMetric (TangentSpace I : M → Type _)) (x : M) (l : E →ₗ[ℝ] ℝ)
    (e : Fin (Module.finrank ℝ E) → TangentSpace I x)
    (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0) :
    covectorNormSq (I := I) g x l = ∑ i, l (e i) ^ 2 := by
  classical
  let G := bil (E := E) (g.inner x)
  let b := Submission.Obl.SphereFlow__RicciFlow__scalar_trace_regular.orthoBasis G e he
  have hb : ∀ i, b i = e i := fun i =>
    Submission.Obl.SphereFlow__RicciFlow__scalar_trace_regular.orthoBasis_apply G e he i
  have hgram : (Matrix.of fun i j => G (b i) (b j)) = 1 := by
    ext i j
    simp only [Matrix.of_apply, hb, G, bil_apply, Matrix.one_apply]
    exact he i j
  have hdet := (gram_posDef (Module.finBasis ℝ E) G (fun v w => g.symm x v w)
    (fun v hv => g.pos x v hv)).det_pos.ne'
  have h := traceForm_eq_basis (Module.finBasis ℝ E) b G (covectorProduct l l) hdet
  change covectorNormSq (I := I) g x l = _ at h
  rw [h, hgram, inv_one]
  simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, covectorProduct, LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.smul_apply, smul_eq_mul, hb, pow_two]

/-- Evaluation on a vector is bounded by the dual norm times its squared metric norm. -/
theorem covector_sq_le_normSq
    (g : RiemannianMetric (TangentSpace I : M → Type _)) (x : M) (l : E →ₗ[ℝ] ℝ)
    (v : TangentSpace I x) : l v ^ 2 ≤ covectorNormSq (I := I) g x l * g.inner x v v := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0 := b.inner_eq_ite
  have hv : l v = ∑ i, l (b i) * inner ℝ (b i) v := by
    conv_lhs => rw [← b.sum_repr' v]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]
  rw [hv, covectorNormSq_eq_sum (I := I) g x l b hb]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq
    (Finset.univ : Finset (Fin (Module.finrank ℝ E)))
    (fun i => l (b i)) (fun i => inner ℝ (b i) v)
  have hnorm : (∑ i, inner ℝ (b i) v ^ 2) = g.inner x v v := by
    change (∑ i, inner ℝ (b i) v ^ 2) = inner ℝ v v
    rw [b.sum_sq_inner_right v, real_inner_self_eq_norm_sq]
  rw [← hnorm]
  exact hcs

/-- The intrinsic squared gradient is nonnegative. -/
theorem scalarGradientSq_nonneg
    (g : RiemannianMetric (TangentSpace I : M → Type _)) (f : M → ℝ) (x : M) :
    0 ≤ scalarGradientSq (I := I) g f x := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0 := b.inner_eq_ite
  rw [scalarGradientSq, covectorNormSq_eq_sum (I := I) g x _ b hb]
  exact Finset.sum_nonneg fun i _ => sq_nonneg _

/-- Every directional scalar derivative on a unit vector is bounded by the gradient norm. -/
theorem scalar_direction_sq_le_gradientSq
    (g : RiemannianMetric (TangentSpace I : M → Type _)) (f : M → ℝ)
    (x : M) (v : TangentSpace I x) (hv : g.inner x v v = 1) :
    (mvfderiv I f x v) ^ 2 ≤ scalarGradientSq (I := I) g f x := by
  have h := covector_sq_le_normSq (I := I) g x (mvfderiv I f x).toLinearMap v
  change (mvfderiv I f x v) ^ 2 ≤ scalarGradientSq (I := I) g f x * g.inner x v v at h
  rw [hv, mul_one] at h
  exact h

end Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay
