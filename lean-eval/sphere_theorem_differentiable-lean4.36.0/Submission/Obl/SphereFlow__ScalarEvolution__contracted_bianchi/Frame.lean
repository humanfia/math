import Submission.Obl.SphereFlow__ScalarEvolution__contracted_bianchi.Geometry

open Bundle
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__ScalarEvolution__contracted_bianchi

open Submission.Obl.SphereFlow__quarter_pinched_pic2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

/-- Evaluation of a smooth field is real linear. -/
def fieldEval (x : M) : Fields I M →ₗ[ℝ] TangentSpace I x where
  toFun A := A x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma frame_sum (e : Fin (Module.finrank ℝ E) → Fields I M) (x : M)
    (he : ∀ i j, inner ℝ (e i x) (e j x) = if i = j then 1 else 0)
    (A : Fields I M) :
    (∑ i, inner ℝ (e i x) (A x) • e i) x = A x := by
  have hon : Orthonormal ℝ (fun i => e i x) := orthonormal_iff_ite.mpr he
  let b := OrthonormalBasis.mk hon
    (hon.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp only [Fintype.card_fin]; rfl)).ge
  have h := b.sum_repr' (A x)
  change fieldEval x (∑ i, inner ℝ (e i x) (A x) • e i) = A x
  simpa only [map_sum, map_smul, fieldEval, LinearMap.coe_mk, AddHom.coe_mk,
    b, OrthonormalBasis.coe_mk] using h

variable (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]

/-- Connection coefficients in a neighborhood-orthonormal frame are skew. -/
lemma frame_connection_skew
    (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible cov)
    (e : Fin (Module.finrank ℝ E) → Fields I M) (x : M)
    (he : ∀ᶠ y in 𝓝 x, ∀ i j, inner ℝ (e i y) (e j y) = if i = j then 1 else 0)
    (A : Fields I M) (i j : Fin (Module.finrank ℝ E)) :
    inner ℝ (e j x) (nabla cov A (e i) x) =
      -inner ℝ (e i x) (nabla cov A (e j) x) := by
  have hi : (fun y => inner ℝ (e i y) (e j y)) =ᶠ[𝓝 x]
      (fun _ => if i = j then (1 : ℝ) else 0) := he.mono fun y hy => hy i j
  have h := hmet (e i) (e j) (e i).contMDiff (e j).contMDiff x (A x)
  rw [Submission.Obl.constant_curvature_sphere.mvfderiv_eq_zero_of_eventually_const hi] at h
  simp only [zero_apply] at h
  rw [real_inner_comm (e j x) (cov (e i) x (A x))] at h
  change inner ℝ (e j x) (cov (e i) x (A x)) =
    -inner ℝ (e i x) (cov (e j) x (A x))
  linarith

/-- Differentiating both slots of an orthonormal trace contributes zero. -/
lemma frame_correction
    (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible cov)
    (e : Fin (Module.finrank ℝ E) → Fields I M) (x : M)
    (he : ∀ᶠ y in 𝓝 x, ∀ i j, inner ℝ (e i y) (e j y) = if i = j then 1 else 0)
    (A : Fields I M) (Q : Fields I M →ₗ[ℝ] Fields I M →ₗ[ℝ] ℝ)
    (hQ : ∀ U V U' V', U x = U' x → V x = V' x → Q U V = Q U' V') :
    ∑ i, (Q (nabla cov A (e i)) (e i) + Q (e i) (nabla cov A (e i))) = 0 := by
  let c := fun i j => inner ℝ (e j x) (nabla cov A (e i) x)
  have hc : ∀ i j, c i j = -c j i := frame_connection_skew cov hmet e x he A
  have hr (i) : (∑ j, c i j • e j) x = nabla cov A (e i) x :=
    frame_sum e x he.self_of_nhds (nabla cov A (e i))
  have h1 (i) : Q (nabla cov A (e i)) (e i) = ∑ j, c i j * Q (e j) (e i) := by
    calc
      _ = Q (∑ j, c i j • e j) (e i) := hQ _ _ _ _ (hr i).symm rfl
      _ = _ := by simp only [map_sum, LinearMap.sum_apply, map_smul,
        LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply]
  have h2 (i) : Q (e i) (nabla cov A (e i)) = ∑ j, c i j * Q (e i) (e j) := by
    calc
      _ = Q (e i) (∑ j, c i j • e j) := hQ _ _ _ _ rfl (hr i).symm
      _ = _ := by simp only [map_sum, map_smul, smul_eq_mul]
  simp only [h1, h2, Finset.sum_add_distrib]
  have hh : (∑ i, ∑ j, c i j * Q (e j) (e i)) = -(∑ i, ∑ j, c i j * Q (e i) (e j)) := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hc j i, neg_mul]
  rw [hh, neg_add_cancel]

end Submission.Obl.SphereFlow__ScalarEvolution__contracted_bianchi
