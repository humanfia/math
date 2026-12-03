/-
Adapted from: here:o012
Original proofs by session x0041.
-/

import Submission.Lib.GaussianStein.GaussianIntegration
import Mathlib.MeasureTheory.Integral.Pi

namespace Submission.Lib.GaussianStein

open MeasureTheory ProbabilityTheory

/-- Coordinatewise Gaussian integration by parts on a finite product.
The derivative is stated along an explicit insertion of the selected coordinate. -/
theorem gaussian_pi_stein {n : ℕ} (i : Fin (n + 1))
    {f df : (Fin (n + 1) → ℝ) → ℝ}
    (hf : ∀ (x : ℝ) (z : Fin n → ℝ),
      HasDerivAt (fun y => f (i.insertNth y z)) (df (i.insertNth x z)) x)
    (h₀ : Integrable f (Measure.pi (fun _ : Fin (n + 1) => gaussianReal 0 1)))
    (h₁ : Integrable df (Measure.pi (fun _ : Fin (n + 1) => gaussianReal 0 1)))
    (hx : Integrable (fun x => x i * f x)
      (Measure.pi (fun _ : Fin (n + 1) => gaussianReal 0 1))) :
    (∫ x, df x ∂Measure.pi (fun _ : Fin (n + 1) => gaussianReal 0 1)) =
      ∫ x, x i * f x ∂Measure.pi (fun _ : Fin (n + 1) => gaussianReal 0 1) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i
  have he := (measurePreserving_piFinSuccAbove
    (fun _ : Fin (n + 1) => gaussianReal 0 1) i).symm
  have h₀' := he.integrable_comp_of_integrable h₀
  have h₁' := he.integrable_comp_of_integrable h₁
  have hx' := he.integrable_comp_of_integrable hx
  have hrepr (z : ℝ × (Fin n → ℝ)) : e.symm z = i.insertNth z.1 z.2 := rfl
  change Integrable (fun z => f (e.symm z)) _ at h₀'
  change Integrable (fun z => df (e.symm z)) _ at h₁'
  change Integrable (fun z => (e.symm z) i * f (e.symm z)) _ at hx'
  have hx'' : Integrable (fun z : ℝ × (Fin n → ℝ) => z.1 * f (e.symm z))
      ((gaussianReal 0 1).prod (Measure.pi (fun _ : Fin n => gaussianReal 0 1))) := by
    simpa only [hrepr, Fin.insertNth_apply_same] using hx'
  calc
    _ = ∫ z, df (e.symm z)
        ∂((gaussianReal 0 1).prod (Measure.pi (fun _ : Fin n => gaussianReal 0 1))) :=
      (he.integral_comp' df).symm
    _ = ∫ z, ∫ x, df (e.symm (x, z)) ∂gaussianReal 0 1
        ∂Measure.pi (fun _ : Fin n => gaussianReal 0 1) :=
      integral_prod_symm _ h₁'
    _ = ∫ z, ∫ x, x * f (e.symm (x, z)) ∂gaussianReal 0 1
        ∂Measure.pi (fun _ : Fin n => gaussianReal 0 1) := by
      apply integral_congr_ae
      filter_upwards [h₀'.prod_left_ae, h₁'.prod_left_ae, hx''.prod_left_ae]
        with z hz₀ hz₁ hzx
      apply gaussian_stein (fun x => ?_) hz₀ hz₁ hzx
      simpa only [hrepr] using hf x z
    _ = ∫ z : ℝ × (Fin n → ℝ), z.1 * f (e.symm z)
        ∂((gaussianReal 0 1).prod (Measure.pi (fun _ : Fin n => gaussianReal 0 1))) :=
      (integral_prod_symm _ hx'').symm
    _ = ∫ x, x i * f x ∂Measure.pi (fun _ : Fin (n + 1) => gaussianReal 0 1) := by
      simpa only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
        Equiv.coe_fn_mk, Fin.insertNth_apply_same] using
        he.integral_comp' (fun x => x i * f x)

end Submission.Lib.GaussianStein

namespace Submission.Lib.GaussianStein

open MeasureTheory ProbabilityTheory

/-- The coordinate version of Stein's identity, stated using function updates. -/
theorem gaussian_fin_stein {n : ℕ} (i : Fin n)
    {f df : (Fin n → ℝ) → ℝ}
    (hf : ∀ x, HasDerivAt (fun y => f (Function.update x i y)) (df x) (x i))
    (h₀ : Integrable f (Measure.pi (fun _ : Fin n => gaussianReal 0 1)))
    (h₁ : Integrable df (Measure.pi (fun _ : Fin n => gaussianReal 0 1)))
    (hx : Integrable (fun x => x i * f x)
      (Measure.pi (fun _ : Fin n => gaussianReal 0 1))) :
    (∫ x, df x ∂Measure.pi (fun _ : Fin n => gaussianReal 0 1)) =
      ∫ x, x i * f x ∂Measure.pi (fun _ : Fin n => gaussianReal 0 1) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    apply gaussian_pi_stein i (fun x z => ?_) h₀ h₁ hx
    simpa only [Fin.update_insertNth, Fin.insertNth_apply_same] using hf (i.insertNth x z)

/-- Stein's identity on a Gaussian product indexed by any finite type. -/
theorem gaussian_product_stein {I : Type*} [Fintype I] [DecidableEq I] (i : I)
    {f df : (I → ℝ) → ℝ}
    (hf : ∀ x, HasDerivAt (fun y => f (Function.update x i y)) (df x) (x i))
    (h₀ : Integrable f (Measure.pi (fun _ : I => gaussianReal 0 1)))
    (h₁ : Integrable df (Measure.pi (fun _ : I => gaussianReal 0 1)))
    (hx : Integrable (fun x => x i * f x)
      (Measure.pi (fun _ : I => gaussianReal 0 1))) :
    (∫ x, df x ∂Measure.pi (fun _ : I => gaussianReal 0 1)) =
      ∫ x, x i * f x ∂Measure.pi (fun _ : I => gaussianReal 0 1) := by
  let e := Fintype.equivFin I
  let E : (Fin (Fintype.card I) → ℝ) ≃ᵐ (I → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ : I => ℝ) e.symm
  have hE : MeasurePreserving E
      (Measure.pi (fun _ : Fin (Fintype.card I) => gaussianReal 0 1))
      (Measure.pi (fun _ : I => gaussianReal 0 1)) :=
    measurePreserving_piCongrLeft (fun _ : I => gaussianReal 0 1) e.symm
  have heval (x : Fin (Fintype.card I) → ℝ) (j : I) : E x j = x (e j) := by
    simpa only [E, e.symm_apply_apply] using
      MeasurableEquiv.piCongrLeft_apply_apply e.symm (β := fun _ : I => ℝ) x (e j)
  have hupdate (x : Fin (Fintype.card I) → ℝ) (y : ℝ) :
      E (Function.update x (e i) y) = Function.update (E x) i y := by
    funext j
    by_cases hj : j = i
    · subst j
      simp [heval]
    · have hji : e j ≠ e i := fun h => hj (e.injective h)
      simp [heval, hj, hji]
  have hd := gaussian_fin_stein (e i)
    (f := f ∘ E) (df := df ∘ E)
    (fun x => by simpa only [Function.comp_def, hupdate, heval] using hf (E x))
    (hE.integrable_comp_of_integrable h₀) (hE.integrable_comp_of_integrable h₁)
    (by simpa only [Function.comp_def, ← heval] using hE.integrable_comp_of_integrable hx)
  calc
    _ = ∫ x, (df ∘ E) x ∂Measure.pi (fun _ : Fin (Fintype.card I) => gaussianReal 0 1) :=
      (hE.integral_comp' df).symm
    _ = ∫ x, x (e i) * (f ∘ E) x
        ∂Measure.pi (fun _ : Fin (Fintype.card I) => gaussianReal 0 1) := hd
    _ = _ := by
      simpa only [Function.comp_def, ← heval] using hE.integral_comp' (fun x => x i * f x)

end Submission.Lib.GaussianStein
