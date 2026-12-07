import Submission.Obl.Configuration__poweredAngularComparison.Traces
import Submission.Obl.Configuration__poweredAngularComparison.QuaternionVolume

/-!
# A closed interpolation for the quaternion power

Move a quaternion inserted between two factors along four straight segments
from 1 to the four basis units. Each segment avoids zero. Averaging the four
pullbacks interpolates from the angular form of a product to the sum of the
two angular forms. Add these identities for the successive powers.
-/

namespace Submission.Obl.Configuration__poweredAngularComparison

open NormedSpace Quaternion
open Submission.Lib TetrahedronIntegral TetrahedronDegree DiskAngular
open Submission.Obl.Configuration__existsClutchingPropagator
open scoped ContDiff

noncomputable section

private def unitQuaternion (x : E) : ℍ := linearIsometryEquivTuple.symm (normalize x)

private theorem smooth_unitQuaternion {x : E} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ unitQuaternion x :=
  linearIsometryEquivTuple.symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp x (smooth_normalize hx)

private theorem unitQuaternion_ne {x : E} (hx : x ≠ 0) : unitQuaternion x ≠ 0 := by
  intro h
  exact hx ((normalize_eq_zero_iff _).mp (linearIsometryEquivTuple.symm.injective
    (h.trans (map_zero _).symm)))

private def insertUnit (j : Fin 4) (a : ℝ) : ℍ := (1-a) • 1 + a • units4 j

private theorem insertUnit_smooth (j : Fin 4) : ContDiff ℝ ∞ (insertUnit j) := by
  unfold insertUnit
  fun_prop

private theorem insertUnit_ne (j : Fin 4) (a : ℝ) : insertUnit j a ≠ 0 := by
  intro h
  have h₀ := congrArg QuaternionAlgebra.re h
  have h₁ := congrArg QuaternionAlgebra.imI h
  have h₂ := congrArg QuaternionAlgebra.imJ h
  have h₃ := congrArg QuaternionAlgebra.imK h
  fin_cases j <;> simp [insertUnit,units4] at h₀ h₁ h₂ h₃ <;> linarith

private theorem degreeDirection_ne (d : ℕ) {x : E} (hx : x ≠ 0) : poweredDirection d x ≠ 0 := by
  rw [poweredDirection_eq]
  intro h
  exact (pow_ne_zero d (unitQuaternion_ne hx)) (linearIsometryEquivTuple.injective (h.trans (map_zero _).symm))

private def insertedPower (d : ℕ) (j : Fin 4) (z : ℝ × E) : E :=
  linearIsometryEquivTuple (unitQuaternion z.2 ^ d * insertUnit j z.1 * unitQuaternion z.2)

private theorem smooth_insertedPower (d : ℕ) (j : Fin 4) {z : ℝ × E} (hx : z.2 ≠ 0) :
    ContDiffAt ℝ ∞ (insertedPower d j) z := by
  have hu := (smooth_unitQuaternion hx).comp (f := @Prod.snd ℝ E) z contDiffAt_snd
  exact linearIsometryEquivTuple.toContinuousLinearEquiv.contDiff.contDiffAt.comp z
    (((hu.pow d).mul ((insertUnit_smooth j).contDiffAt.comp z contDiffAt_fst)).mul hu)

private theorem insertedPower_ne (d : ℕ) (j : Fin 4) {z : ℝ × E} (hx : z.2 ≠ 0) :
    insertedPower d j z ≠ 0 := by
  intro h
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero d (unitQuaternion_ne hx)) (insertUnit_ne j _))
    (unitQuaternion_ne hx) (linearIsometryEquivTuple.injective (h.trans (map_zero _).symm))

private def insertionAverage (d : ℕ) : ThreeForm (ℝ × E) :=
  (1/4 : ℝ) • ∑ j : Fin 4, pull (insertedPower d j) normalizedAngular

private def constantPower (d : ℕ) : ThreeForm (ℝ × E) :=
  pull (fun z : ℝ × E ↦ poweredDirection d z.2) normalizedAngular

/-- A closed three-form joining the powered angular form to a multiple
of the standard angular form on the punctured four-space. -/
def angularCylinder : ℕ → ThreeForm (ℝ × E)
  | 0 => 0
  | d+1 => fun z ↦ angularCylinder d z + (insertionAverage d z - constantPower d z)

private theorem average_regular (d : ℕ) {z : ℝ × E} (hx : z.2 ≠ 0) :
    ContDiffAt ℝ ∞ (insertionAverage d) z ∧ extDeriv (insertionAverage d) z = 0 := by
  let F j := pull (insertedPower d j) normalizedAngular
  have hs j : ContDiffAt ℝ ∞ (F j) z := smoothAt_pull
    (smooth_normalizedAngular (insertedPower_ne d j hx)) (smooth_insertedPower d j hx)
  have hd j : extDeriv (F j) z = 0 := closed_pull (smooth_insertedPower d j hx)
    (smooth_normalizedAngular (insertedPower_ne d j hx)) (extDeriv_normalizedAngular (insertedPower_ne d j hx))
  have hh (s : Finset (Fin 4)) :
      ContDiffAt ℝ ∞ (∑ j ∈ s, F j) z ∧ extDeriv (∑ j ∈ s, F j) z = 0 := by
    induction s using Finset.induction_on with
    | empty => simp [extDeriv,← ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply]; exact contDiffAt_const
    | insert i s h ih =>
      rw [Finset.sum_insert h]
      exact ⟨(hs i).add ih.1, (extDeriv_add ((hs i).differentiableAt (by simp))
        (ih.1.differentiableAt (by simp))).trans (by rw [hd,ih.2,add_zero])⟩
  have H := hh Finset.univ
  refine ⟨contDiffAt_const.smul H.1,?_⟩
  rw [insertionAverage,extDeriv_smul,H.2,smul_zero]

theorem angularCylinder_regular (d : ℕ) {z : ℝ × E} (hx : z.2 ≠ 0) :
    ContDiffAt ℝ ∞ (angularCylinder d) z ∧ extDeriv (angularCylinder d) z = 0 := by
  induction d with
  | zero =>
    simp [angularCylinder, extDeriv, ← ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply]
    exact contDiffAt_const
  | succ d ih =>
    obtain ⟨hs,hd⟩ := average_regular d hx
    have hP := (smoothAt_poweredDirection d hx).comp (f := @Prod.snd ℝ E) z contDiffAt_snd
    have hn := degreeDirection_ne d hx
    have hc : ContDiffAt ℝ ∞ (constantPower d) z := smoothAt_pull (smooth_normalizedAngular hn) hP
    have he : extDeriv (constantPower d) z = 0 := closed_pull hP (smooth_normalizedAngular hn)
      (extDeriv_normalizedAngular hn)
    exact ⟨ih.1.add (hs.sub hc), (extDeriv_fun_add (ih.1.differentiableAt (by simp))
      ((hs.sub hc).differentiableAt (by simp))).trans (by
        rw [ih.2, closed_sub (hs.differentiableAt (by simp)) (hc.differentiableAt (by simp)) hd he,add_zero])⟩

private theorem insertionTrace (a : ℝ) (d : ℕ) {x : E} (hx : x ≠ 0) :
    pull (Prod.mk a) (insertionAverage d) x =
      (1/4 : ℝ) • ∑ j : Fin 4, pull (fun y ↦ insertedPower d j (a,y)) normalizedAngular x := by
  let L := ContinuousAlternatingMap.compContinuousLinearMapCLM (ι := Fin 3) (F := ℝ) (fderiv ℝ (Prod.mk a) x)
  change L ((1/4 : ℝ) • ((∑ j : Fin 4, pull (insertedPower d j) normalizedAngular) (a,x))) = _
  rw [Finset.sum_apply,map_smul,map_sum]
  apply congrArg ((1/4 : ℝ) • ·)
  apply Finset.sum_congr rfl
  intro j _
  exact pull_compose _ ((differentiableAt_const a).prodMk differentiableAt_id)
    ((smooth_insertedPower d j (z := (a,x)) hx).differentiableAt (by simp))

private theorem constantPower_trace (a : ℝ) (d : ℕ) {x : E} (hx : x ≠ 0) :
    pull (Prod.mk a) (constantPower d) x = powerAngular d x :=
  pull_compose _ ((differentiableAt_const a).prodMk differentiableAt_id)
    (((smoothAt_poweredDirection d hx).comp (f := @Prod.snd ℝ E) (a,x) contDiffAt_snd).differentiableAt (by simp))

theorem angularCylinder_start (d : ℕ) {x : E} (hx : x ≠ 0) :
    pull (Prod.mk 0) (angularCylinder d) x = powerAngular d x := by
  induction d with
  | zero =>
    have h : poweredDirection 0 = fun _ ↦ linearIsometryEquivTuple 1 := by
      funext y
      rw [poweredDirection_eq,pow_zero]
    ext v
    simp [angularCylinder, powerAngular, pull, h]
  | succ d ih =>
    have h (j : Fin 4) : (fun y ↦ insertedPower d j (0,y)) = poweredDirection (d+1) := by
      funext y
      rw [poweredDirection_eq,pow_succ]
      simp [insertedPower,insertUnit,unitQuaternion]
    change pull (Prod.mk 0) (fun z ↦ angularCylinder d z + (insertionAverage d z - constantPower d z)) x = _
    rw [pull_add,pull_sub,ih,constantPower_trace _ _ hx,insertionTrace _ _ hx]
    simp only [h, Finset.sum_const,Finset.card_univ,Fintype.card_fin]
    change powerAngular d x + ((1/4 : ℝ) • (4 • powerAngular (d+1) x) - powerAngular d x) = _
    module

private theorem pull_unitQuaternion {x : E} (hx : x ≠ 0) :
    pull (fun y ↦ linearIsometryEquivTuple (unitQuaternion y)) normalizedAngular x = normalizedAngular x := by
  have he : (fun y ↦ linearIsometryEquivTuple (unitQuaternion y)) = NormedSpace.normalize := by
    funext y
    exact linearIsometryEquivTuple.apply_symm_apply _
  rw [he]
  have hi : pull id normalizedAngular x = normalizedAngular x  := by
    unfold pull
    rw [fderiv_id]
    rfl
  rw [← hi]
  apply pull_angular_of_direction (S := Set.univ) trivial uniqueDiffWithinAt_univ
    ((smooth_normalize hx).differentiableAt (by simp)) differentiableAt_id
    ((normalize_eq_zero_iff _).not.mpr hx) hx
  intro y _
  exact normalize_normalize _

theorem angularCylinder_finish (d : ℕ) {x : E} (hx : x ≠ 0) :
    pull (Prod.mk 1) (angularCylinder d) x = (d : ℝ) • normalizedAngular x := by
  induction d with
  | zero => ext v; simp [pull,angularCylinder]
  | succ d ih =>
    have hu := (smooth_unitQuaternion hx).differentiableAt (by simp)
    have hn := unitQuaternion_ne hx
    have h (j : Fin 4) : (fun y ↦ insertedPower d j (1,y)) =
        fun y ↦ linearIsometryEquivTuple (unitQuaternion y ^ d * units4 j * unitQuaternion y) := by
      funext y
      simp [insertedPower,insertUnit]
    have hsum : (∑ j : Fin 4, pull (fun y ↦ linearIsometryEquivTuple
        (unitQuaternion y ^ d * units4 j * unitQuaternion y)) normalizedAngular x) =
        (4 : ℝ) • (pull (fun y ↦ linearIsometryEquivTuple (unitQuaternion y ^ d)) normalizedAngular x +
          pull (fun y ↦ linearIsometryEquivTuple (unitQuaternion y)) normalizedAngular x) :=
      sum_pull_products (hu.pow d) hu (pow_ne_zero d hn) hn
    have hp : (fun y ↦ linearIsometryEquivTuple (unitQuaternion y ^ d)) = poweredDirection d :=
      funext (fun y ↦ (poweredDirection_eq d y).symm)
    change pull (Prod.mk 1) (fun z ↦ angularCylinder d z + (insertionAverage d z - constantPower d z)) x = _
    rw [pull_add,pull_sub,ih,constantPower_trace _ _ hx,insertionTrace _ _ hx]
    simp only [h]
    rw [hsum]
    rw [hp,pull_unitQuaternion hx,Nat.cast_succ]
    unfold powerAngular
    module

end
end Submission.Obl.Configuration__poweredAngularComparison
