import Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay.PinchingRicci
import Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay.GradientFlow
import Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay.ClassicalPinching

set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay

open Bundle Set
open scoped Manifold ContDiff
open Submission.Obl.SphereFlow__PIC2__shifted_cone_step (Alg scal)
open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime
open Submission.Obl.SphereFlow__ThreeD__ricci_pinching
open Submission.Obl.SphereFlow__Ricci__maximalize_classical_flow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M]

/-- Curvature in a pointwise frame, with the algebraic curvature slot convention. -/
noncomputable def pointCurvatureArray
    (g : RiemannianMetric (TangentSpace I : M → Type _))
    (R : M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) (x : M)
    (e : Fin (Module.finrank ℝ E) → TangentSpace I x) : CurvatureArray (Module.finrank ℝ E) :=
  fun i j k l => g.inner x (R x (e i) (e j) (e l)) (e k)

/-- Pointwise formulation of the preserved curvature region. -/
def PointPowerPinching (g : RiemannianMetric (TangentSpace I : M → Type _))
    (R : M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) (ε : ℝ) : Prop :=
  ∀ x (e : Fin (Module.finrank ℝ E) → TangentSpace I x),
    (∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0) →
    pointCurvatureArray g R x e ∈ powerPinchingSet (Module.finrank ℝ E) ε

/-- Strong finite flow hypotheses in the local-coordinate package. -/
theorem classical_FlowHyp {T : ℝ} (hT : 0 < T)
    {g : ℝ → RiemannianMetric (TangentSpace I : M → Type _)}
    {D : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)}
    {R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E}
    (hF : Flow I M (T : WithTop ℝ) g D R) : FlowHyp T g D R := by
  have hdom : {t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < (T : WithTop ℝ)} = Ico 0 T := by
    ext t
    simp only [mem_setOf_eq, WithTop.coe_lt_coe, mem_Ico]
  exact ⟨hT, hdom ▸ hF.1, hdom ▸ hF.2⟩

/-- Smooth test fields realize every orthonormal frame at a point. -/
theorem pointPowerPinching_of_fields {T ε : ℝ}
    {g : ℝ → RiemannianMetric (TangentSpace I : M → Type _)}
    {D : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)}
    {R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E}
    (hF : FlowHyp T g D R)
    (hpinch : ∀ t ∈ Ico 0 T, ∀ X : Fin (Module.finrank ℝ E) → (x : M) → TangentSpace I x,
      (∀ i, ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X i x))) →
      ∀ x, (∀ i j, (g t).inner x (X i x) (X j x) = if i = j then 1 else 0) →
      frameCurvatureArray (g t) (D t) X x ∈ powerPinchingSet (Module.finrank ℝ E) ε) :
    ∀ t ∈ Ico 0 T, PointPowerPinching (g t) (R t) ε := by
  intro t ht x e he
  choose X hX hXe using fun i => Submission.Seed.SphereBridge.exists_smooth_vectorField_eq (e i)
  have hframe : ∀ i j, (g t).inner x (X i x) (X j x) = if i = j then 1 else 0 := by
    intro i j
    rw [hXe, hXe]
    exact he i j
  have h := hpinch t ht X hX x hframe
  have heq : frameCurvatureArray (g t) (D t) X x = pointCurvatureArray (g t) (R t) x e := by
    funext i j k l
    change (g t).inner x (LeanEval.Geometry.SphereTheorem.curv (D t) (X i) (X j) (X l) x) (X k x) = _
    rw [← (hF.flow t ht).2.2.2.1 (X i) (X j) (X l) (hX i) (hX j) (hX l) x]
    simp only [hXe, pointCurvatureArray]
  exact heq ▸ h

/-- The Ricci contraction of a point curvature array is the intrinsic Ricci form. -/
theorem point_ricci_eq_array
    (g : RiemannianMetric (TangentSpace I : M → Type _))
    (R : M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) (x : M)
    (e : Fin (Module.finrank ℝ E) → TangentSpace I x)
    (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0)
    (hAlg : Alg (pointCurvatureArray g R x e)) (i j) :
    ricInt R x (e i) (e j) = ricciArray (pointCurvatureArray g R x e) i j := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
  have htr := Submission.Obl.SphereFlow__Ricci__classical_test_field_bridge.trace_eq_frame_sum
    (V := TangentSpace I x) (((R x).flip (e i)).flip (e j)) e he
  change ricInt R x (e i) (e j) = ∑ k, pointCurvatureArray g R x e k i k j at htr
  rw [htr]
  apply Finset.sum_congr rfl
  intro k _
  have hlast (a b c d) : pointCurvatureArray g R x e a b c d =
      -pointCurvatureArray g R x e a b d c := by
    rw [hAlg.2.1, hAlg.1 c d a b, hAlg.2.1 d c a b]
  rw [hAlg.1 k i k j, hlast i k k j, neg_neg]

/-- Scalar curvature is the scalar trace of every orthonormal curvature array. -/
theorem point_scalar_eq_array
    (g : RiemannianMetric (TangentSpace I : M → Type _))
    (R : M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) (x : M)
    (e : Fin (Module.finrank ℝ E) → TangentSpace I x)
    (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0)
    (hAlg : Alg (pointCurvatureArray g R x e)) :
    scalarTrace g R x = scal (pointCurvatureArray g R x e) := by
  rw [scalarTrace_eq_sum g R x e he]
  exact Finset.sum_congr rfl fun i _ => point_ricci_eq_array g R x e he hAlg i i

/-- The squared tracefree Ricci norm is the algebraic contraction norm. -/
theorem point_tracefreeRicci_eq_array
    (g : RiemannianMetric (TangentSpace I : M → Type _))
    (R : M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) (x : M)
    (e : Fin (Module.finrank ℝ E) → TangentSpace I x)
    (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0)
    (hAlg : Alg (pointCurvatureArray g R x e)) :
    tracefreeRicciSq g R x = ∑ i, ∑ j,
      (ricciArray (pointCurvatureArray g R x e) i j -
        scal (pointCurvatureArray g R x e) / Module.finrank ℝ E * (if i = j then 1 else 0)) ^ 2 := by
  rw [tracefreeRicciSq_eq_sum g R x e he]
  simp only [point_ricci_eq_array g R x e he hAlg, point_scalar_eq_array g R x e he hAlg]

/-- Algebraic curvature pinching gives the scalar and subquadratic Ricci estimates. -/
theorem pointPowerPinching_scalar_ricci (hn : 3 ≤ Module.finrank ℝ E) {ε : ℝ}
    (g : RiemannianMetric (TangentSpace I : M → Type _))
    (R : M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) (hpinch : PointPowerPinching g R ε) (x : M) :
    1 ≤ scalarTrace g R x ∧ tracefreeRicciSq g R x ≤
      ((Module.finrank ℝ E : ℝ) * ε ^ 2) * scalarTrace g R x ^ pinchingExponent (Module.finrank ℝ E) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
  let e := stdOrthonormalBasis ℝ (TangentSpace I x)
  have he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0 := e.inner_eq_ite
  have h := hpinch x e he
  rw [point_tracefreeRicci_eq_array g R x e he h.1, point_scalar_eq_array g R x e he h.1]
  exact ⟨(powerPinching_scalar_lower hn h).1, powerPinching_ricci_energy hn h⟩

/-- Scalar curvature bounds all orthonormal curvature components. -/
theorem pointPowerPinching_curvature_bound (hn : 3 ≤ Module.finrank ℝ E) {ε : ℝ}
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 2)
    (g : RiemannianMetric (TangentSpace I : M → Type _))
    (R : M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) (hpinch : PointPowerPinching g R ε)
    (x : M) (e : Fin (Module.finrank ℝ E) → TangentSpace I x)
    (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0) (i j k l) :
    |g.inner x (R x (e i) (e j) (e k)) (e l)| ≤ scalarTrace g R x := by
  have h := hpinch x e he
  rw [point_scalar_eq_array g R x e he h.1]
  exact powerPinching_component hn hε hε1 h i j l k

/-- A Ricci lower bound in terms of scalar curvature follows from small pinching. -/
theorem pointPowerPinching_ricci_lower (hn : 3 ≤ Module.finrank ℝ E) {ε : ℝ}
    (hε : 0 ≤ ε) (hsmall : 4 * (Module.finrank ℝ E : ℝ) ^ 2 * ε ≤ (Module.finrank ℝ E : ℝ) - 1)
    (g : RiemannianMetric (TangentSpace I : M → Type _))
    (R : M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) (hpinch : PointPowerPinching g R ε)
    (x : M) (v : TangentSpace I x) :
    scalarTrace g R x / (2 * Module.finrank ℝ E) * g.inner x v v ≤ ricInt R x v v := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
  let e := stdOrthonormalBasis ℝ (TangentSpace I x)
  have he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0 := e.inner_eq_ite
  have h := hpinch x e he
  let a : Fin (Module.finrank ℝ E) → ℝ := fun i => inner ℝ (e i) v
  have ha : (∑ i, a i ^ 2) = g.inner x v v := by
    change (∑ i, inner ℝ (e i) v ^ 2) = inner ℝ v v
    rw [e.sum_sq_inner_right v, real_inner_self_eq_norm_sq]
  have hsum : (∑ i, a i • e i) = v := e.sum_repr' v
  have hq : (∑ i, ∑ j, ricInt R x (e i) (e j) * a i * a j) = ricInt R x v v := by
    change (∑ i, ∑ j, ricBil R x (e i) (e j) * a i * a j) = ricBil R x v v
    conv_rhs => rw [← hsum]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hs : ricBil R x (e i) (e j) = ricBil R x (e j) (e i) := by
      simp only [ricBil_apply, point_ricci_eq_array g R x e he h.1]
      exact Submission.Obl.SphereFlow__PIC2__bw_deformation_inverse.ric_symmetric h.1 i j
    rw [hs]
    ring
  have hlow := powerPinching_ricci_lower hn hε hsmall h a
  rw [← point_scalar_eq_array g R x e he h.1, ha] at hlow
  simp only [← point_ricci_eq_array g R x e he h.1] at hlow
  exact hlow.trans_eq hq

/-- Positive Ricci curvature needed by the gradient estimate. -/
theorem pointPowerPinching_ricci_pos (hn : 3 ≤ Module.finrank ℝ E) {ε : ℝ}
    (hε : 0 ≤ ε) (hsmall : 4 * (Module.finrank ℝ E : ℝ) ^ 2 * ε ≤ (Module.finrank ℝ E : ℝ) - 1)
    (g : RiemannianMetric (TangentSpace I : M → Type _))
    (R : M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) (hpinch : PointPowerPinching g R ε)
    (x : M) (v : TangentSpace I x) (hv : v ≠ 0) : 0 < ricInt R x v v := by
  have hS := (pointPowerPinching_scalar_ricci hn g R hpinch x).1
  have hlow := pointPowerPinching_ricci_lower hn hε hsmall g R hpinch x v
  have hg := g.pos x v hv
  have hnR : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast (by omega : 0 < Module.finrank ℝ E)
  exact (mul_pos (div_pos (by linarith : 0 < scalarTrace g R x) (by positivity)) hg).trans_le hlow

/-- The preserved curvature region supplies every hypothesis of Hamilton's estimate. -/
theorem powerPinching_flow_gradient [CompactSpace M]
    (hn : 3 ≤ Module.finrank ℝ E) {T ε : ℝ}
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 2)
    (hsmall : 4 * (Module.finrank ℝ E : ℝ) ^ 2 * ε ≤ (Module.finrank ℝ E : ℝ) - 1)
    {g : ℝ → RiemannianMetric (TangentSpace I : M → Type _)}
    {D : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)}
    {R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E}
    (hF : FlowHyp T g D R)
    (hpinch : ∀ t ∈ Ico 0 T, PointPowerPinching (g t) (R t) ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ico 0 T, ∀ x,
      scalarGradientSq (I := I) (g t) (scalarTrace (g t) (R t)) x ≤
        C * scalarTrace (g t) (R t) x ^ (3 - 3 * (2 - pinchingExponent (Module.finrank ℝ E)) / 4) := by
  have hp := pinchingExponent_bounds hn
  exact GradFlow.gradient_power hF hn hp.1.le hp.2 (B := 1) (by norm_num)
    (fun t ht x v hv => pointPowerPinching_ricci_pos hn hε hsmall (g t) (R t) (hpinch t ht) x v hv)
    (fun t ht x e he i j k l => by simpa only [one_mul] using
      pointPowerPinching_curvature_bound hn hε hε1 (g t) (R t) (hpinch t ht) x e he i j k l)
    (fun t ht x => (pointPowerPinching_scalar_ricci hn (g t) (R t) (hpinch t ht) x).1)
    (fun t ht x => (pointPowerPinching_scalar_ricci hn (g t) (R t) (hpinch t ht) x).2)

end Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay
