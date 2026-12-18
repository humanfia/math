import Mathlib
import Submission.Obl.Clifford__areaFormulas.SphereArea

/-! # Two corrections to a linear vector field

Subtract the radial and normal components separately. For the projected trace,
the derivative of each scalar coefficient is evaluated on the projection of
the vector it multiplies.
-/

open scoped RealInnerProductSpace
open Submission.Obl.Clifford__areaFormulas

noncomputable section
namespace Submission.Obl.Clifford__coneTangentField

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

/-- Remove the normal contribution from the trace. -/
theorem trace_project {n : V} {P : V →L[ℝ] V}
    (hp : ∀ w, P w = w - (⟪n,w⟫ / ⟪n,n⟫) • n) (A : V →L[ℝ] V) :
    LinearMap.trace ℝ V (P.comp A).toLinearMap =
      LinearMap.trace ℝ V A.toLinearMap - ⟪n,A n⟫ / ⟪n,n⟫ := by
  let a : V →L[ℝ] ℝ := ⟪n,n⟫⁻¹ • ((innerSL ℝ n).comp A)
  have ha (w : V) : a w = ⟪n,A w⟫ / ⟪n,n⟫ := by
    change ⟪n,n⟫⁻¹ * ⟪n,A w⟫ = _
    rw [div_eq_mul_inv, mul_comm]
  have h : (P.comp A).toLinearMap = A.toLinearMap - a.toLinearMap.smulRight n := by
    apply LinearMap.ext
    intro w
    change P (A w) = A w - a w • n
    rw [hp, ha]
  rw [h, map_sub, LinearMap.trace_smulRight, ← ha]
  rfl

theorem trace_sub_smul (P : V →L[ℝ] V) {F G : V → V} {c : V → ℝ} {y : V}
    (hF : DifferentiableAt ℝ F y) (hc : DifferentiableAt ℝ c y)
    (hG : DifferentiableAt ℝ G y) :
    LinearMap.trace ℝ V (P.comp (fderiv ℝ (fun z => F z - c z • G z) y)).toLinearMap =
      LinearMap.trace ℝ V (P.comp (fderiv ℝ F y)).toLinearMap -
        (c y * LinearMap.trace ℝ V (P.comp (fderiv ℝ G y)).toLinearMap +
          fderiv ℝ c y (P (G y))) := by
  have h (a : V →L[ℝ] ℝ) (v : V) :
      P.comp (a.smulRight v) = a.smulRight (P v) := by
    apply ContinuousLinearMap.ext
    intro w
    exact map_smul P (a w) v
  rw [(hF.hasFDerivAt.fun_sub (hc.hasFDerivAt.fun_smul hG.hasFDerivAt)).fderiv,
    ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_smul, h]
  change LinearMap.trace ℝ V ((P.comp (fderiv ℝ F y)).toLinearMap -
    (c y • (P.comp (fderiv ℝ G y)).toLinearMap +
     (fderiv ℝ c y).toLinearMap.smulRight (P (G y)))) = _
  rw [map_sub, map_add, map_smul, LinearMap.trace_smulRight]
  rfl

/-- Coefficient of the projection of `L z` on the line through `G z`. -/
def component (L : V →L[ℝ] V) (G : V → V) (z : V) : ℝ :=
  ⟪G z,L z⟫ / ⟪G z,G z⟫

omit [FiniteDimensional ℝ V] in
theorem component_smooth (L : V →L[ℝ] V) {G : V → V} {y : V}
    (hG : ContDiffAt ℝ 1 G y) (hq : ⟪G y,G y⟫ ≠ 0) :
    ContDiffAt ℝ 1 (component L G) y :=
  (hG.inner ℝ L.contDiff.contDiffAt).fun_div (hG.inner ℝ hG) hq

omit [FiniteDimensional ℝ V] in
/-- The radial coefficient has degree zero. After subtracting its value at
`y` it vanishes on the ray, so the radial derivative is zero there. -/
theorem component_radial (L : V →L[ℝ] V) {y : V}
    (hd : DifferentiableAt ℝ (component L id) y) :
    fderiv ℝ (component L id) y y = 0 := by
  have h (t : ℝ) (ht : 0 < t) : component L id (t • y) = component L id y := by
    simp only [component, id_eq, map_smul, real_inner_smul_left, real_inner_smul_right]
    rw [mul_div_mul_left _ _ ht.ne', mul_div_mul_left _ _ ht.ne']
  have he := radial_deriv (hd.sub_const (component L id y)) (fun t ht => by
    rw [h t ht, sub_self, smul_zero])
  rwa [fderiv_sub_const, sub_self] at he

/-- The two directions are orthogonal on the cone. The coefficients can thus
be computed independently, which also defines an ambient extension. -/
def field (L : V →L[ℝ] V) (N : V → V) (z : V) : V :=
  L z - component L id z • z - component L N z • N z

theorem field_spec (L : V →L[ℝ] V) {N : V → V} {y : V}
    (hy : y ≠ 0) (hN : ContDiffAt ℝ 1 N y) (hq : ⟪N y,N y⟫ ≠ 0)
    (ho : ⟪y,N y⟫ = 0) :
    ContDiffAt ℝ 1 (field L N) y ∧ ⟪y,field L N y⟫ = 0 ∧
    ∀ P : V →L[ℝ] V, (∀ w, P w = w - (⟪N y,w⟫ / ⟪N y,N y⟫) • N y) →
      LinearMap.trace ℝ V (P.comp (fderiv ℝ N y)).toLinearMap = 0 →
      P (field L N y) = field L N y ∧
      LinearMap.trace ℝ V (P.comp (fderiv ℝ (field L N) y)).toLinearMap =
        LinearMap.trace ℝ V L.toLinearMap - ((Module.finrank ℝ V : ℝ) - 1) *
          (⟪y,L y⟫ / ⟪y,y⟫) - ⟪N y,L (N y)⟫ / ⟪N y,N y⟫ := by
  have hy' := (real_inner_self_pos.mpr hy).ne'
  have hb := component_smooth L (G := id) (y := y) contDiffAt_id hy'
  have hc := component_smooth L hN hq
  have hW : ContDiffAt ℝ 1 (fun z => L z - component L id z • z) y :=
    L.contDiff.contDiffAt.sub (hb.fun_smul contDiffAt_id)
  refine ⟨hW.sub (hc.fun_smul hN), ?_, ?_⟩
  · simp only [field, component, id_eq, inner_sub_right, real_inner_smul_right,
      ho, mul_zero, div_mul_cancel₀ _ hy', sub_self]
  intro P hp htr
  have ho' : ⟪N y,y⟫ = 0 := (real_inner_comm _ _).trans ho
  have hPy : P y = y := by simp [hp, ho']
  have hPn : P (N y) = 0 := by rw [hp, div_self hq, one_smul, sub_self]
  constructor
  · have hn : ⟪N y,field L N y⟫ = 0 := by
      simp only [field, component, inner_sub_right, real_inner_smul_right, ho',
        mul_zero, sub_zero, div_mul_cancel₀ _ hq, sub_self]
    rw [hp, hn, zero_div, zero_smul, sub_zero]
  · have hdim : LinearMap.trace ℝ V (P.comp (fderiv ℝ id y)).toLinearMap =
        (Module.finrank ℝ V : ℝ) - 1 := by
      rw [fderiv_id, trace_project hp]
      change LinearMap.trace ℝ V LinearMap.id - ⟪N y,N y⟫ / ⟪N y,N y⟫ = _
      rw [LinearMap.trace_id, div_self hq]
    have db := hb.differentiableAt one_ne_zero
    unfold field
    rw [trace_sub_smul P (hW.differentiableAt one_ne_zero) (hc.differentiableAt one_ne_zero)
          (hN.differentiableAt one_ne_zero),
        htr, hPn, map_zero, mul_zero, add_zero, sub_zero]
    erw [trace_sub_smul P L.differentiableAt db differentiableAt_id,
        hdim, id_eq, hPy, component_radial L db, add_zero, L.fderiv, trace_project hp]
    simp only [component, id_eq]
    ring

end Submission.Obl.Clifford__coneTangentField
