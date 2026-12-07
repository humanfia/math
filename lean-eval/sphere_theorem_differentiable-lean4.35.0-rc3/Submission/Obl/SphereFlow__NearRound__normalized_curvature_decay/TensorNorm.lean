import Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay.GradientNorm
import Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay.GradientPoint

/-! Relocated and generalized from the same-tree o083/x0300 development.

Intrinsic squared norms of bilinear forms, with orthonormal-frame formulas. -/

set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay

open Bundle
open scoped Manifold ContDiff
open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem covectorNormSq_eq_basis
    (g : RiemannianMetric (TangentSpace I : M → Type _)) (x : M)
    (l : E →ₗ[ℝ] ℝ) (b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E) :
    covectorNormSq (I := I) g x l =
      ∑ i, ∑ j, (Matrix.of fun k a => g.inner x (b k) (b a))⁻¹ i j *
        (l (b i) * l (b j)) := by
  let G := bil (E := E) (g.inner x)
  have hdet := (gram_posDef (Module.finBasis ℝ E) G (fun v w => g.symm x v w)
    (fun v hv => g.pos x v hv)).det_pos.ne'
  exact traceForm_eq_basis (Module.finBasis ℝ E) b G (covectorProduct l l) hdet

/-- Metric trace of any bilinear form in an orthonormal frame. -/
theorem metric_traceForm_eq_sum
    (g : RiemannianMetric (TangentSpace I : M → Type _)) (x : M)
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (e : Fin (Module.finrank ℝ E) → TangentSpace I x)
    (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0) :
    traceForm (Module.finBasis ℝ E) (fun v w => g.inner x v w) (fun v w => B v w) =
      ∑ i, B (e i) (e i) := by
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
  have h := traceForm_eq_basis (Module.finBasis ℝ E) b G B hdet
  change traceForm (Module.finBasis ℝ E) (fun v w => g.inner x v w) (fun v w => B v w) = _ at h
  rw [h, hgram, inv_one]
  simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, hb]

/-- Contract one pair of indices in the tensor square of a bilinear form. -/
noncomputable def tensorSquareContraction
    (g : RiemannianMetric (TangentSpace I : M → Type _)) (x : M)
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) : E →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
  let b := Module.finBasis ℝ E
  let P := (Matrix.of fun i j => g.inner x (b i) (b j))⁻¹
  ∑ i, ∑ j, P i j • covectorProduct (B (b i)) (B (b j))

/-- Full metric contraction of the tensor square. -/
noncomputable def tensorNormSq
    (g : RiemannianMetric (TangentSpace I : M → Type _)) (x : M)
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) : ℝ :=
  traceForm (Module.finBasis ℝ E) (fun v w => g.inner x v w)
    (fun v w => tensorSquareContraction (I := I) g x B v w)

theorem tensorSquareContraction_apply
    (g : RiemannianMetric (TangentSpace I : M → Type _)) (x : M)
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (v w : E) :
    tensorSquareContraction (I := I) g x B v w =
      traceForm (Module.finBasis ℝ E) (fun a b => g.inner x a b)
        (fun a b => B a v * B b w) := by
  simp only [tensorSquareContraction, traceForm, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul, covectorProduct, LinearMap.coe_mk, AddHom.coe_mk]

/-- The tensor norm can be computed in any basis by contracting twice with the inverse
Gram matrix. This formula also permits the use of smooth coordinate frames. -/
theorem tensorNormSq_eq_basis
    (g : RiemannianMetric (TangentSpace I : M → Type _)) (x : M)
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E) :
    tensorNormSq (I := I) g x B =
      ∑ i, ∑ j, (Matrix.of fun k l => g.inner x (b k) (b l))⁻¹ i j *
        ∑ k, ∑ l, (Matrix.of fun a c => g.inner x (b a) (b c))⁻¹ k l *
          (B (b k) (b i) * B (b l) (b j)) := by
  let G := bil (E := E) (g.inner x)
  have hdet := (gram_posDef (Module.finBasis ℝ E) G (fun v w => g.symm x v w)
    (fun v hv => g.pos x v hv)).det_pos.ne'
  have hout := traceForm_eq_basis (Module.finBasis ℝ E) b G
    (tensorSquareContraction (I := I) g x B) hdet
  change tensorNormSq (I := I) g x B = _ at hout
  rw [hout]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply congrArg (fun z : ℝ => (Matrix.of fun k l => g.inner x (b k) (b l))⁻¹ i j * z)
  rw [tensorSquareContraction_apply]
  exact traceForm_eq_basis (Module.finBasis ℝ E) b G
    (covectorProduct (B.flip (b i)) (B.flip (b j))) hdet

theorem tensorSquareContraction_self
    (g : RiemannianMetric (TangentSpace I : M → Type _)) (x : M)
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (v : E) :
    tensorSquareContraction (I := I) g x B v v =
      covectorNormSq (I := I) g x (B.flip v) := by
  simp only [tensorSquareContraction, covectorNormSq, traceForm, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul, covectorProduct, LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.flip_apply]

/-- The intrinsic norm is the sum of squared matrix entries in every orthonormal frame. -/
theorem tensorNormSq_eq_sum
    (g : RiemannianMetric (TangentSpace I : M → Type _)) (x : M)
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (e : Fin (Module.finrank ℝ E) → TangentSpace I x)
    (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0) :
    tensorNormSq (I := I) g x B = ∑ i, ∑ j, B (e i) (e j) ^ 2 := by
  rw [tensorNormSq, metric_traceForm_eq_sum (I := I) g x _ e he]
  simp_rw [tensorSquareContraction_self, covectorNormSq_eq_sum (I := I) g x _ e he,
    LinearMap.flip_apply]
  rw [Finset.sum_comm]

theorem tensorNormSq_nonneg
    (g : RiemannianMetric (TangentSpace I : M → Type _)) (x : M)
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) : 0 ≤ tensorNormSq (I := I) g x B := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [tensorNormSq_eq_sum (I := I) g x B b b.inner_eq_ite]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _

/-- Intrinsic squared norm of tracefree Ricci in arbitrary dimension. -/
noncomputable def tracefreeRicciSq
    (g : RiemannianMetric (TangentSpace I : M → Type _))
    (R : M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) (x : M) : ℝ :=
  tensorNormSq (I := I) g x
    (ricBil R x - (scalarTrace g R x / (Module.finrank ℝ E : ℝ)) • bil (E := E) (g.inner x))

theorem tracefreeRicciSq_eq_sum
    (g : RiemannianMetric (TangentSpace I : M → Type _))
    (R : M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) (x : M)
    (e : Fin (Module.finrank ℝ E) → TangentSpace I x)
    (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0) :
    tracefreeRicciSq g R x =
      ∑ i, ∑ j, (ricInt R x (e i) (e j) -
        (scalarTrace g R x / (Module.finrank ℝ E : ℝ)) * (if i = j then 1 else 0)) ^ 2 := by
  rw [tracefreeRicciSq, tensorNormSq_eq_sum (I := I) g x _ e he]
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, bil_apply,
    ricBil_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg (fun z : ℝ => (ricInt R x (e i) (e j) - scalarTrace g R x / (Module.finrank ℝ E : ℝ) * z) ^ 2)
    (he i j)

theorem tracefreeRicciSq_nonneg
    (g : RiemannianMetric (TangentSpace I : M → Type _))
    (R : M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) (x : M) : 0 ≤ tracefreeRicciSq g R x :=
  tensorNormSq_nonneg (I := I) g x _

/-- Orthogonal scalar/tracefree decomposition in any positive dimension. -/
theorem tracefreeRicciSq_decomposition
    (g : RiemannianMetric (TangentSpace I : M → Type _))
    (R : M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E)
    (hn : 0 < Module.finrank ℝ E) (x : M) :
    tracefreeRicciSq g R x = tensorNormSq (I := I) g x (ricBil R x) -
      scalarTrace g R x ^ 2 / (Module.finrank ℝ E : ℝ) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
  let e := stdOrthonormalBasis ℝ (TangentSpace I x)
  have h := GradPoint.rt_sq hn (fun i j => ricInt R x (e i) (e j))
  rw [tracefreeRicciSq_eq_sum g R x e e.inner_eq_ite,
    tensorNormSq_eq_sum (I := I) g x (ricBil R x) e e.inner_eq_ite,
    scalarTrace_eq_sum g R x e e.inner_eq_ite]
  exact h

end Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay
