import Submission.Obl.SphereFlow__ThreeD__type_one_roundness.FrameDiffusion
import Submission.Obl.SphereFlow__ScalarEvolution__contracted_bianchi.Trace

/-! Contracted Bianchi gives a geometric tracefree-gradient bound in dimension three. -/

set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.SphereFlow__ThreeD__type_one_roundness

open Bundle Filter
open scoped Manifold ContDiff Topology
open Submission.Obl.SphereFlow__quarter_pinched_pic2
open Submission.Obl.SphereFlow__ScalarEvolution__contracted_bianchi

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
  (D : CovariantDerivative I E (TangentSpace I : M → Type _))
  [D.ContMDiffCovariantDerivative ∞]

/-- Covariant derivative of `Ric - (S/3) g`, using a locally orthonormal tracing frame.
Metric compatibility identifies this formula with differentiation of the tracefree tensor. -/
noncomputable def tracefreeRicciDerivative {n : ℕ} (e : Fin n → Fields I M)
    (S : Scalars I M) (A B C : Fields I M) : Scalars I M :=
  smoothDirection A (ric D e B C) - ric D e (nabla D A B) C -
    ric D e B (nabla D A C) - (1 / 3 : ℝ) • (smoothDirection A S * pairing B C)

/-- The tracefree Ricci form on smooth fields in dimension three. -/
noncomputable def tracefreeRicci {n : ℕ} (e : Fin n → Fields I M)
    (S : Scalars I M) (B C : Fields I M) : Scalars I M :=
  ric D e B C - (1 / 3 : ℝ) • (S * pairing B C)

/-- Metric compatibility makes the displayed derivative formula the covariant derivative
of the tracefree Ricci form. -/
theorem tracefreeRicciDerivative_eq
    (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible D)
    {n : ℕ} (e : Fin n → Fields I M) (S : Scalars I M) (A B C : Fields I M) :
    tracefreeRicciDerivative D e S A B C =
      smoothDirection A (tracefreeRicci D e S B C) -
        tracefreeRicci D e S (nabla D A B) C -
        tracefreeRicci D e S B (nabla D A C) := by
  have hp : smoothDirection A (pairing B C) =
      pairing (nabla D A B) C + pairing B (nabla D A C) :=
    direction_pairing D hmet A B C
  simp only [tracefreeRicciDerivative, tracefreeRicci]
  rw [map_sub, Derivation.map_smul, Derivation.leibniz, hp]
  simp only [smul_eq_mul, Algebra.smul_def]
  ring

variable [T2Space M]

/-- The divergence of the tracefree Ricci derivative equals one sixth of the scalar
differential when `S` agrees locally with the frame trace of Ricci. -/
theorem tracefreeRicciDerivative_divergence
    (htor : D.torsion = 0) (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible D)
    (e : Fin (Module.finrank ℝ E) → Fields I M) (S : Scalars I M) (x : M)
    (he : ∀ᶠ y in 𝓝 x, ∀ i j, inner ℝ (e i y) (e j y) = if i = j then 1 else 0)
    (hS : ⇑S =ᶠ[𝓝 x] ⇑(∑ i, ric D e (e i) (e i))) :
    ∀ k, mvfderiv I S x (e k x) =
      6 * ∑ i, tracefreeRicciDerivative D e S (e i) (e i) (e k) x := by
  intro k
  have hh := bianchi_fields D htor hmet e x he (e k)
  have hd : dir (e k) (∑ i, ric D e (e i) (e i)) x = mvfderiv I S x (e k x) := by
    change mvfderiv I _ x (e k x) = _
    unfold mvfderiv
    rw [hS.symm.mfderiv_eq, hS.symm.self_of_nhds]
    rfl
  rw [hd] at hh
  have hs : (∑ i, tracefreeRicciDerivative D e S (e i) (e i) (e k) x) =
      (∑ i, (dir (e i) (ric D e (e i) (e k)) x -
        ric D e (nabla D (e i) (e i)) (e k) x -
        ric D e (e i) (nabla D (e i) (e k)) x)) -
      (1 / 3 : ℝ) * mvfderiv I S x (e k x) := by
    change (∑ i, ((dir (e i) (ric D e (e i) (e k)) x -
        ric D e (nabla D (e i) (e i)) (e k) x -
        ric D e (e i) (nabla D (e i) (e k)) x) -
      (1 / 3 : ℝ) * (mvfderiv I S x (e i x) * inner ℝ (e i x) (e k x)))) = _
    rw [Finset.sum_sub_distrib]
    congr 1
    simp only [he.self_of_nhds, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  rw [hs, hh]
  ring

set_option maxHeartbeats 20000000 in
/-- The scalar-gradient norm is controlled by the full squared norm of the covariant
derivative of tracefree Ricci. This is the geometric source of the constant `108`. -/
theorem scalarGradientSq_le_tracefreeRicciDerivative
    (htor : D.torsion = 0) (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible D)
    (hdim : Module.finrank ℝ E = 3)
    (e : Fin (Module.finrank ℝ E) → Fields I M) (S : Scalars I M) (x : M)
    (he : ∀ᶠ y in 𝓝 x, ∀ i j, inner ℝ (e i y) (e j y) = if i = j then 1 else 0)
    (hS : ⇑S =ᶠ[𝓝 x] ⇑(∑ i, ric D e (e i) (e i))) :
    scalarGradientSq (I := I) (RiemannianBundle.g (E := TangentSpace I)) S x ≤
      108 * ∑ i, ∑ j, ∑ k, (tracefreeRicciDerivative D e S (e i) (e j) (e k) x) ^ 2 := by
  let A := fun i j k => tracefreeRicciDerivative D e S (e i) (e j) (e k) x
  let s := fun k => mvfderiv I S x (e k x)
  have hdiv : ∀ k, s k = 6 * ∑ i, A i i k :=
    tracefreeRicciDerivative_divergence D htor hmet e S x he hS
  have hrow (k : Fin (Module.finrank ℝ E)) : s k ^ 2 ≤ 108 * ∑ i, A i i k ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq
      (Finset.univ : Finset (Fin (Module.finrank ℝ E))) (fun _ => (1 : ℝ)) (fun i => A i i k)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      hdim, nsmul_eq_mul, Nat.cast_ofNat, mul_one] at hcs
    rw [hdiv k]
    nlinarith
  rw [scalarGradientSq, covectorNormSq_eq_sum (I := I)
    (RiemannianBundle.g (E := TangentSpace I)) x _ (fun i => e i x) he.self_of_nhds]
  change (∑ k, s k ^ 2) ≤ 108 * ∑ i, ∑ j, ∑ k, A i j k ^ 2
  calc
    _ ≤ ∑ k, 108 * ∑ i, A i i k ^ 2 := Finset.sum_le_sum fun k _ => hrow k
    _ = 108 * ∑ i, ∑ k, A i i k ^ 2 := by rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Finset.sum_le_sum
      intro i _
      exact Finset.single_le_sum (fun j _ => Finset.sum_nonneg fun k _ => sq_nonneg _)
        (Finset.mem_univ i)

end Submission.Obl.SphereFlow__ThreeD__type_one_roundness
