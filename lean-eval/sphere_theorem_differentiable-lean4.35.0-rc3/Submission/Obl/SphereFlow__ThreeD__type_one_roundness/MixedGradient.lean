import Submission.Obl.SphereFlow__ThreeD__type_one_roundness.TracefreeBianchi
import Submission.Obl.SphereFlow__ThreeD__type_one_roundness.TensorNorm
import Submission.Obl.SphereFlow__Ricci__classical_test_field_bridge.Algebra

/-! Differentiation of a tracefree Ricci norm in a moving orthonormal frame. -/

set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.SphereFlow__ThreeD__type_one_roundness

open Bundle Filter
open scoped Manifold ContDiff Topology
open Submission.Obl.SphereFlow__quarter_pinched_pic2
open Submission.Obl.SphereFlow__ScalarEvolution__contracted_bianchi
open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
  (D : CovariantDerivative I E (TangentSpace I : M → Type _))
  [D.ContMDiffCovariantDerivative ∞]

/-- Differentiating the two orthonormal frames in a squared bilinear tensor norm adds
zero. Only metric compatibility and pointwise tensoriality are needed. -/
theorem frame_tensor_norm_correction
    (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible D)
    (e : Fin (Module.finrank ℝ E) → Fields I M) (x : M)
    (he : ∀ᶠ y in 𝓝 x, ∀ i j, inner ℝ (e i y) (e j y) = if i = j then 1 else 0)
    (A : Fields I M) (Q : Fields I M →ₗ[ℝ] Fields I M →ₗ[ℝ] ℝ)
    (hQ : ∀ U V U' V', U x = U' x → V x = V' x → Q U V = Q U' V') :
    (∑ i, ∑ j, Q (e i) (e j) *
      (Q (nabla D A (e i)) (e j) + Q (e i) (nabla D A (e j)))) = 0 := by
  have hcol (j) : (∑ i, Q (e i) (e j) * Q (nabla D A (e i)) (e j)) = 0 := by
    let B := LinearMap.BilinForm.linMulLin (Q.flip (e j)) (Q.flip (e j))
    have hB : ∀ U V U' V', U x = U' x → V x = V' x → B U V = B U' V' := by
      intro U V U' V' hU hV
      change Q U (e j) * Q V (e j) = Q U' (e j) * Q V' (e j)
      rw [hQ U (e j) U' (e j) hU rfl, hQ V (e j) V' (e j) hV rfl]
    have h := frame_correction D hmet e x he A B hB
    have hh : 2 * (∑ i, Q (e i) (e j) * Q (nabla D A (e i)) (e j)) = 0 := by
      calc
        _ = ∑ i, (B (nabla D A (e i)) (e i) + B (e i) (nabla D A (e i))) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          simp only [B, LinearMap.BilinForm.linMulLin_apply, LinearMap.flip_apply]
          ring
        _ = 0 := h
    linarith
  have hrow (i) : (∑ j, Q (e i) (e j) * Q (e i) (nabla D A (e j))) = 0 := by
    let B := LinearMap.BilinForm.linMulLin (Q (e i)) (Q (e i))
    have hB : ∀ U V U' V', U x = U' x → V x = V' x → B U V = B U' V' := by
      intro U V U' V' hU hV
      change Q (e i) U * Q (e i) V = Q (e i) U' * Q (e i) V'
      rw [hQ (e i) U (e i) U' rfl hU, hQ (e i) V (e i) V' rfl hV]
    have h := frame_correction D hmet e x he A B hB
    have hh : 2 * (∑ j, Q (e i) (e j) * Q (e i) (nabla D A (e j))) = 0 := by
      calc
        _ = ∑ j, (B (nabla D A (e j)) (e j) + B (e j) (nabla D A (e j))) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          simp only [B, LinearMap.BilinForm.linMulLin_apply]
          ring
        _ = 0 := h
    linarith
  simp only [mul_add, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => Q (e i) (e j) * Q (nabla D A (e i)) (e j))]
  simp only [hcol, hrow, Finset.sum_const_zero, add_zero]

variable [T2Space M]

/-- Differentiation of the squared tracefree Ricci norm is twice its pairing with its
covariant derivative. The formula includes all moving-frame corrections. -/
theorem tracefree_frame_norm_derivative
    (htor : D.torsion = 0) (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible D)
    (e : Fin (Module.finrank ℝ E) → Fields I M) (S : Scalars I M) (x : M)
    (he : ∀ᶠ y in 𝓝 x, ∀ i j, inner ℝ (e i y) (e j y) = if i = j then 1 else 0)
    (A : Fields I M) :
    smoothDirection A (∑ i, ∑ j, (tracefreeRicci D e S (e i) (e j)) ^ 2) x =
      2 * ∑ i, ∑ j, tracefreeRicci D e S (e i) (e j) x *
        tracefreeRicciDerivative D e S A (e i) (e j) x := by
  let Q := ricForm D e x - ((1 / 3 : ℝ) * S x) • metricForm (I := I) x
  have hQval (U V : Fields I M) : tracefreeRicci D e S U V x = Q U V := by
    change ric D e U V x - (1 / 3 : ℝ) * (S x * inner ℝ (U x) (V x)) =
      ric D e U V x - ((1 / 3 : ℝ) * S x) * inner ℝ (U x) (V x)
    ring
  have hQ : ∀ U V U' V', U x = U' x → V x = V' x → Q U V = Q U' V' := by
    intro U V U' V' hU hV
    change ric D e U V x - ((1 / 3 : ℝ) * S x) * inner ℝ (U x) (V x) =
      ric D e U' V' x - ((1 / 3 : ℝ) * S x) * inner ℝ (U' x) (V' x)
    rw [ric_congr D htor e x hU hV, hU, hV]
  have hc := frame_tensor_norm_correction D hmet e x he A Q hQ
  have hdiff (i j) : smoothDirection A (tracefreeRicci D e S (e i) (e j)) x =
      tracefreeRicciDerivative D e S A (e i) (e j) x +
        Q (nabla D A (e i)) (e j) + Q (e i) (nabla D A (e j)) := by
    have h := congrArg (fun f : Scalars I M => f x)
      (tracefreeRicciDerivative_eq D hmet e S A (e i) (e j))
    change tracefreeRicciDerivative D e S A (e i) (e j) x =
      smoothDirection A (tracefreeRicci D e S (e i) (e j)) x -
        tracefreeRicci D e S (nabla D A (e i)) (e j) x -
        tracefreeRicci D e S (e i) (nabla D A (e j)) x at h
    rw [hQval, hQval] at h
    linarith
  have hsq (f : Scalars I M) : smoothDirection A (f ^ 2) x =
      2 * f x * smoothDirection A f x := by
    rw [pow_two, Derivation.leibniz]
    change f x * smoothDirection A f x + f x * smoothDirection A f x = _
    ring
  simp only [map_sum, scalar_sum_apply, hsq, hdiff, hQval]
  calc
    _ = 2 * (∑ i, ∑ j, Q (e i) (e j) * tracefreeRicciDerivative D e S A (e i) (e j) x) +
        2 * (∑ i, ∑ j, Q (e i) (e j) *
          (Q (nabla D A (e i)) (e j) + Q (e i) (nabla D A (e j)))) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = _ := by rw [hc]; ring

/-- Cauchy--Schwarz bounds the actual mixed spatial derivative in the Hamilton test
quantity. A local frame expression for `U` suffices. -/
theorem tracefree_frame_mixed_bound
    (htor : D.torsion = 0) (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible D)
    (e : Fin (Module.finrank ℝ E) → Fields I M) (S U : Scalars I M) (x : M)
    (he : ∀ᶠ y in 𝓝 x, ∀ i j, inner ℝ (e i y) (e j y) = if i = j then 1 else 0)
    (hU : ⇑U =ᶠ[𝓝 x] ⇑(∑ i, ∑ j, (tracefreeRicci D e S (e i) (e j)) ^ 2)) :
    (2 * frameGradientProduct (fun i => smoothDirection (e i)) S U x) ^ 2 ≤
      16 * scalarGradientSq (I := I) (RiemannianBundle.g (E := TangentSpace I)) S x * U x *
        ∑ i, ∑ j, ∑ k, (tracefreeRicciDerivative D e S (e i) (e j) (e k) x) ^ 2 := by
  let W : Scalars I M := ∑ i, ∑ j, (tracefreeRicci D e S (e i) (e j)) ^ 2
  let B := fun i j => tracefreeRicci D e S (e i) (e j) x
  let A := fun i j k => tracefreeRicciDerivative D e S (e i) (e j) (e k) x
  let s := fun i => mvfderiv I S x (e i x)
  have hD (i) : mvfderiv I U x (e i x) = 2 * ∑ j, ∑ k, B j k * A i j k := by
    have hsame : smoothDirection (e i) U x = smoothDirection (e i) W x := by
      change mvfderiv I U x (e i x) = mvfderiv I W x (e i x)
      unfold mvfderiv
      rw [hU.mfderiv_eq, hU.self_of_nhds]
      rfl
    exact hsame.trans (tracefree_frame_norm_derivative D htor hmet e S x he (e i))
  have hUval : U x = ∑ i, ∑ j, B i j ^ 2 := by
    calc
      U x = W x := hU.self_of_nhds
      _ = _ := by simp only [W, scalar_sum_apply, ContMDiffMap.coe_pow, Pi.pow_apply]; rfl
  have hG : scalarGradientSq (I := I) (RiemannianBundle.g (E := TangentSpace I)) S x =
      ∑ i, s i ^ 2 :=
    covectorNormSq_eq_sum (I := I) (RiemannianBundle.g (E := TangentSpace I)) x
      (mvfderiv I S x).toLinearMap (fun i => e i x) he.self_of_nhds
  have hP : 2 * frameGradientProduct (fun i => smoothDirection (e i)) S U x =
      4 * ∑ i, s i * ∑ j, ∑ k, B j k * A i j k := by
    rw [frameGradientProduct_apply]
    simp_rw [hD]
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [s]
    ring
  rw [hP, hG, hUval]
  exact scalar_tracefree_mixed_bound B A s

variable (R : M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E)

/-- The smooth-frame Ricci form agrees with the supplied curvature tensor's Ricci form. -/
theorem frame_ricci_eq_ricInt (htor : D.torsion = 0)
    (hR : ∀ X Y Z : Fields I M, ∀ x, R x (X x) (Y x) (Z x) =
      LeanEval.Geometry.SphereTheorem.curv D X Y Z x)
    (e : Fin (Module.finrank ℝ E) → Fields I M) (x : M)
    (he : ∀ i j, inner ℝ (e i x) (e j x) = if i = j then 1 else 0)
    (A B : Fields I M) : ric D e A B x = ricInt R x (A x) (B x) := by
  let Q : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x := R x
  have h := Submission.Obl.SphereFlow__Ricci__classical_test_field_bridge.trace_eq_frame_sum
    (V := TangentSpace I x) ((Q.flip (A x)).flip (B x)) (fun i => e i x) he
  have hric := congrFun (coe_ric D htor e A B) x
  rw [hric]
  change (∑ i, inner ℝ (LeanEval.Geometry.SphereTheorem.curv D (e i) A B x) (e i x)) = _
  calc
    _ = ∑ i, inner ℝ (Q (e i x) (A x) (B x)) (e i x) :=
      Finset.sum_congr rfl fun i _ => congrArg
        (fun v : TangentSpace I x => inner ℝ v (e i x)) (hR (e i) A B x).symm
    _ = _ := h.symm

/-- The canonical scalar trace agrees locally with the smooth orthonormal-frame trace. -/
theorem scalarTrace_local_frame (htor : D.torsion = 0)
    (hR : ∀ X Y Z : Fields I M, ∀ x, R x (X x) (Y x) (Z x) =
      LeanEval.Geometry.SphereTheorem.curv D X Y Z x)
    (e : Fin (Module.finrank ℝ E) → Fields I M) (x : M)
    (he : ∀ᶠ y in 𝓝 x, ∀ i j, inner ℝ (e i y) (e j y) = if i = j then 1 else 0) :
    scalarTrace (RiemannianBundle.g (E := TangentSpace I)) R =ᶠ[𝓝 x]
      ⇑(∑ i, ric D e (e i) (e i)) := by
  filter_upwards [he] with y hy
  rw [scalarTrace_eq_sum (RiemannianBundle.g (E := TangentSpace I)) R y
    (fun i => e i y) hy, scalar_sum_apply]
  exact Finset.sum_congr rfl fun i _ => (frame_ricci_eq_ricInt D R htor hR e y hy (e i) (e i)).symm

/-- The intrinsic tracefree Ricci norm has the local frame expression required by
the mixed-gradient estimate. -/
theorem tracefreeRicciSq_local_frame (htor : D.torsion = 0)
    (hR : ∀ X Y Z : Fields I M, ∀ x, R x (X x) (Y x) (Z x) =
      LeanEval.Geometry.SphereTheorem.curv D X Y Z x)
    (e : Fin (Module.finrank ℝ E) → Fields I M) (S : Scalars I M) (x : M)
    (hS : ∀ y, S y = scalarTrace (RiemannianBundle.g (E := TangentSpace I)) R y)
    (he : ∀ᶠ y in 𝓝 x, ∀ i j, inner ℝ (e i y) (e j y) = if i = j then 1 else 0) :
    tracefreeRicciSq (RiemannianBundle.g (E := TangentSpace I)) R =ᶠ[𝓝 x]
      ⇑(∑ i, ∑ j, (tracefreeRicci D e S (e i) (e j)) ^ 2) := by
  filter_upwards [he] with y hy
  rw [tracefreeRicciSq_eq_sum (RiemannianBundle.g (E := TangentSpace I)) R y
    (fun i => e i y) hy]
  simp only [scalar_sum_apply, ContMDiffMap.coe_pow, Pi.pow_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply congrArg (fun z : ℝ => z ^ 2)
  change ricInt R y (e i y) (e j y) - scalarTrace _ R y / 3 * (if i = j then 1 else 0) =
    ric D e (e i) (e j) y - (1 / 3 : ℝ) * (S y * inner ℝ (e i y) (e j y))
  rw [frame_ricci_eq_ricInt D R htor hR e y hy (e i) (e j), hS y, hy i j]
  ring

/-- Both spatial inequalities in the Hamilton estimate for the actual intrinsic scalar
and tracefree Ricci norms, in any smooth frame orthonormal near the evaluation point. -/
theorem slice_gradient_bounds
    (htor : D.torsion = 0) (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible D)
    (hdim : Module.finrank ℝ E = 3)
    (hR : ∀ X Y Z : Fields I M, ∀ x, R x (X x) (Y x) (Z x) =
      LeanEval.Geometry.SphereTheorem.curv D X Y Z x)
    (e : Fin (Module.finrank ℝ E) → Fields I M) (S U : Scalars I M) (x : M)
    (hS : ∀ y, S y = scalarTrace (RiemannianBundle.g (E := TangentSpace I)) R y)
    (hU : ∀ y, U y = tracefreeRicciSq (RiemannianBundle.g (E := TangentSpace I)) R y)
    (he : ∀ᶠ y in 𝓝 x, ∀ i j, inner ℝ (e i y) (e j y) = if i = j then 1 else 0) :
    let G := scalarGradientSq (I := I) (RiemannianBundle.g (E := TangentSpace I)) S x
    let N := ∑ i, ∑ j, ∑ k, (tracefreeRicciDerivative D e S (e i) (e j) (e k) x) ^ 2
    G ≤ 108 * N ∧
      (2 * frameGradientProduct (fun i => smoothDirection (e i)) S U x) ^ 2 ≤
        16 * G * U x * N := by
  have hSloc : ⇑S =ᶠ[𝓝 x] ⇑(∑ i, ric D e (e i) (e i)) := by
    filter_upwards [scalarTrace_local_frame D R htor hR e x he] with y hy
    exact (hS y).trans hy
  have hUloc : ⇑U =ᶠ[𝓝 x] ⇑(∑ i, ∑ j, (tracefreeRicci D e S (e i) (e j)) ^ 2) := by
    filter_upwards [tracefreeRicciSq_local_frame D R htor hR e S x hS he] with y hy
    exact (hU y).trans hy
  exact ⟨scalarGradientSq_le_tracefreeRicciDerivative D htor hmet hdim e S x he hSloc,
    tracefree_frame_mixed_bound D htor hmet e S U x he hUloc⟩

end Submission.Obl.SphereFlow__ThreeD__type_one_roundness
