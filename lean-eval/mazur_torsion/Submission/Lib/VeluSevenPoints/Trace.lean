import Submission.Lib.VeluSevenPoints.Kernel
namespace Submission.Lib.VeluSevenPoints
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point
open Submission.Lib.Velu Submission.Lib.VeluSevenChart
noncomputable section
variable {F : Type*} [Field F] [CharZero F]
private def pairX (t x r : F) : F :=
  vt (qa t) (qb t) r/(x-r) + vu (qa t) (qb t) (qc t) r/(x-r)^2
private def pairD (t x r : F) : F :=
  vt (qa t) (qb t) r/(x-r)^2 + 2*vu (qa t) (qb t) (qc t) r/(x-r)^3
omit [CharZero F] in
theorem curve_equation (t x y : F) :
    (curve t).toAffine.Equation x y ↔ y^2 = cubic (qa t) (qb t) (qc t) x := by
  rw [equation_iff]; simp [curve,cubic]
variable [DecidableEq F]
omit [CharZero F] in
private theorem pair_trace (t : F) {x y r z : F} (hp : (curve t).toAffine.Nonsingular x y)
    (hq : (curve t).toAffine.Nonsingular r z) (hx : x ≠ r) :
    (coords (some _ _ hp + some _ _ hq) - coords (some _ _ hq)) +
      (coords (some _ _ hp + -some _ _ hq) - coords (-some _ _ hq)) =
      (pairX t x r, -y*pairD t x r) := by
  have hy := (curve_equation t x y).mp hp.1
  have hz := (curve_equation t r z).mp hq.1
  rw [neg_some,add_of_X_ne hx,add_of_X_ne hx]
  simp only [coords,addY,negAddY,slope_of_X_ne hx,addX,negY,curve]
  simp only [Prod.mk_add_mk,Prod.mk_sub_mk,Prod.mk.injEq,pairX,pairD,vt,vu,cubic]
  simp only [cubic] at hy hz
  constructor
  · field_simp [sub_ne_zero.mpr hx]
    linear_combination 2*hy + 2*hz
  · field_simp [sub_ne_zero.mpr hx]
    linear_combination -2*y*hy - 6*y*hz
private theorem distinct_poles (t : F) (hb : tb t ≠ 0)
    (h : (curve t).toAffine.Nonsingular 0 (-4*tb t)) {x y : F}
    (hp : (curve t).toAffine.Nonsingular x y)
    (hout : some _ _ hp ∉ AddSubgroup.zmultiples (some _ _ h)) :
    x ≠ 0 ∧ x ≠ q₁ t ∧ x ≠ q₂ t := by
  let H := AddSubgroup.zmultiples (some _ _ h)
  have distinct {r z : F} {hq : (curve t).toAffine.Nonsingular r z}
      (hm : some _ _ hq ∈ H) : x ≠ r := by
    intro he
    rcases (X_eq_iff (h₁ := hp) (h₂ := hq)).mp he with eq | eq
    · exact hout (eq ▸ hm)
    · exact hout (eq ▸ H.neg_mem hm)
  obtain ⟨h₂,h₃,h2,h3⟩ := kernel_pairs t hb h
  have hR : some _ _ h ∈ H := AddSubgroup.mem_zmultiples _
  exact ⟨distinct hR, distinct (h2 ▸ H.nsmul_mem hR 2), distinct (h3 ▸ H.nsmul_mem hR 3)⟩
theorem den_ne_of_outside (t : F) (hb : tb t ≠ 0)
    (h : (curve t).toAffine.Nonsingular 0 (-4*tb t)) {x y : F}
    (hp : (curve t).toAffine.Nonsingular x y)
    (hout : some _ _ hp ∉ AddSubgroup.zmultiples (some _ _ h)) : den t x ≠ 0 := by
  obtain ⟨hx,hi,hj⟩ := distinct_poles t hb h hp hout
  exact mul_ne_zero (mul_ne_zero hx (sub_ne_zero.mpr hi)) (sub_ne_zero.mpr hj)
omit [CharZero F] [DecidableEq F] in
private theorem combine_terms (t x y : F) (hx : x ≠ 0) (hi : x ≠ q₁ t) (hj : x ≠ q₂ t) :
    (x,y) + (pairX t x 0,-y*pairD t x 0) +
      (pairX t x (q₁ t),-y*pairD t x (q₁ t)) +
      (pairX t x (q₂ t),-y*pairD t x (q₂ t)) = (imageX t x,imageY t x y) := by
  simp only [Prod.mk_add_mk,Prod.mk.injEq,pairX,pairD,imageX,imageY,xNum,yNum,den,
    numTerm,derTerm,sub_zero]
  constructor <;> field_simp [hx,sub_ne_zero.mpr hi,sub_ne_zero.mpr hj]
  ring
/-- Vélu's trace sum on the chart is the rational pair used in the curve
and secant polynomial identities. -/
theorem trace_chart (t : F) (hb : tb t ≠ 0) (h : (curve t).toAffine.Nonsingular 0 (-4*tb t))
    [Fintype (AddSubgroup.zmultiples (some _ _ h))] (h7 : addOrderOf (some _ _ h) = 7)
    {x y : F} (hp : (curve t).toAffine.Nonsingular x y)
    (hout : some _ _ hp ∉ AddSubgroup.zmultiples (some _ _ h)) :
    traceCoords (AddSubgroup.zmultiples (some _ _ h)) (some _ _ hp) = (imageX t x,imageY t x y) := by
  obtain ⟨hx,hi,hj⟩ := distinct_poles t hb h hp hout
  obtain ⟨h₂,h₃,h2,h3⟩ := kernel_pairs t hb h
  unfold traceCoords
  rw [seven_sum _ h7 (fun Q => coords (some _ _ hp + Q) - coords Q)]
  rw [h2,h3,pair_trace t hp h hx,pair_trace t hp h₂ hi,pair_trace t hp h₃ hj]
  simpa [coords] using combine_terms t x y hx hi hj
end
end Submission.Lib.VeluSevenPoints
