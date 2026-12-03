import Mathlib

/-!
# Calculus for directional viscosity equations

Affine pullbacks, restrictions to a line, the second order condition at a local extremum,
and Hessian identities for negation, constant scaling, and affine subtraction.

Adapted from: here:root
Written for the supplied proof of interior regularity, especially reference NOTES H3/H4.
-/

open Filter
open scoped Topology

namespace Submission.Lib.IHarmCalculus

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma fderiv_affine_comp {φ : F → ℝ} (A : E →L[ℝ] F) (b : F) (x : E)
    (hφ : DifferentiableAt ℝ φ (A x + b)) :
    fderiv ℝ (fun y => φ (A y + b)) x = (fderiv ℝ φ (A x + b)).comp A := by
  exact (hφ.hasFDerivAt.comp x (A.hasFDerivAt.add_const b)).fderiv

lemma fderiv2_affine_comp {φ : F → ℝ} (A : E →L[ℝ] F) (b : F) (x u v : E)
    (hφ : ContDiffAt ℝ 2 φ (A x + b)) :
    fderiv ℝ (fderiv ℝ (fun y => φ (A y + b))) x u v =
      fderiv ℝ (fderiv ℝ φ) (A x + b) (A u) (A v) := by
  have hd : DifferentiableAt ℝ (fderiv ℝ φ) (A x + b) :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have heq : fderiv ℝ (fun y => φ (A y + b)) =ᶠ[𝓝 x]
      fun y => (fderiv ℝ φ (A y + b)).comp A := by
    have ht : Tendsto (fun y => A y + b) (𝓝 x) (𝓝 (A x + b)) :=
      (A.continuous.continuousAt.add continuousAt_const).tendsto
    filter_upwards [ht.eventually (hφ.eventually (by norm_num))] with y hy
    exact fderiv_affine_comp A b y (hy.differentiableAt (by norm_num))
  rw [heq.fderiv_eq]
  have h := ((hd.hasFDerivAt.comp x (A.hasFDerivAt.add_const b)).clm_comp
    (hasFDerivAt_const A x)).fderiv
  simpa [Function.comp_def] using congrArg (fun L : E →L[ℝ] E →L[ℝ] ℝ => L u v) h

end Submission.Lib.IHarmCalculus

namespace Submission.Lib.IHarmCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma deriv_affine_line {φ : E → ℝ} (z v : E) (t : ℝ)
    (hφ : DifferentiableAt ℝ φ (z + t • v)) :
    deriv (fun s : ℝ => φ (z + s • v)) t = fderiv ℝ φ (z + t • v) v := by
  simpa [Function.comp_def, id_eq] using
    (hφ.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).smul_const v |>.const_add z)).deriv

lemma deriv2_affine_line {φ : E → ℝ} (z v : E)
    (hφ : ContDiffAt ℝ 2 φ z) :
    deriv (deriv (fun t : ℝ => φ (z + t • v))) 0 =
      fderiv ℝ (fderiv ℝ φ) z v v := by
  have heq : deriv (fun t : ℝ => φ (z + t • v)) =ᶠ[𝓝 0]
      fun t => fderiv ℝ φ (z + t • v) v := by
    have ht : Tendsto (fun t : ℝ => z + t • v) (𝓝 0) (𝓝 z) := by
      convert (continuousAt_const.add (continuousAt_id.smul continuousAt_const) :
        ContinuousAt (fun t : ℝ => z + t • v) 0).tendsto using 1; simp [Pi.add_apply]
    filter_upwards [ht.eventually (hφ.eventually (by norm_num))] with t ht
    exact deriv_affine_line z v t (ht.differentiableAt (by norm_num))
  rw [heq.deriv_eq]
  have hd : DifferentiableAt ℝ (fderiv ℝ φ) z :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hline : HasDerivAt (fun t : ℝ => z + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v |>.const_add z)
  have hd' : HasFDerivAt (fderiv ℝ φ) (fderiv ℝ (fderiv ℝ φ) z) (z + (0 : ℝ) • v) := by
    simpa only [zero_smul, add_zero] using hd.hasFDerivAt
  have hcomp := hd'.comp_hasDerivAt (0 : ℝ) hline
  simpa using (hcomp.clm_apply (hasDerivAt_const (0 : ℝ) v)).deriv

lemma deriv2_nonpos_of_localMax {f : ℝ → ℝ} {x : ℝ}
    (hmax : IsLocalMax f x) (hc : ContinuousAt f x) : deriv (deriv f) x ≤ 0 := by
  by_contra! hp
  have hmin := isLocalMin_of_deriv_deriv_pos hp hmax.deriv_eq_zero hc
  have heq : f =ᶠ[𝓝 x] fun _ => f x := by
    filter_upwards [hmax, hmin] with y hy hy'
    exact le_antisymm hy hy'
  have hz : deriv (deriv f) x = 0 := by
    convert heq.deriv.deriv_eq using 1
    rw [show deriv (fun _ : ℝ => f x) = fun _ : ℝ => (0 : ℝ) from funext fun y => deriv_const y (f x)]
    exact (deriv_const x (0 : ℝ)).symm
  linarith

lemma fderiv2_nonpos_of_localMax {φ : E → ℝ} {z : E}
    (hφ : ContDiffAt ℝ 2 φ z) (hmax : IsLocalMax φ z) (v : E) :
    fderiv ℝ (fderiv ℝ φ) z v v ≤ 0 := by
  rw [← deriv2_affine_line z v hφ]
  apply deriv2_nonpos_of_localMax
  · have ht : Tendsto (fun t : ℝ => z + t • v) (𝓝 0) (𝓝 z) := by
      convert (continuousAt_const.add (continuousAt_id.smul continuousAt_const) :
        ContinuousAt (fun t : ℝ => z + t • v) 0).tendsto using 1; simp [Pi.add_apply]
    change ∀ᶠ t : ℝ in 𝓝 0, φ (z + t • v) ≤ φ (z + (0 : ℝ) • v)
    simpa only [zero_smul, add_zero] using ht.eventually hmax
  · have hc : ContinuousAt φ (z + (0 : ℝ) • v) := by
      simpa only [zero_smul, add_zero] using hφ.continuousAt
    simpa only [Function.comp_def] using hc.comp (f := fun t : ℝ => z + t • v)
      (show ContinuousAt (fun t : ℝ => z + t • v) 0 by fun_prop)



variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma fderiv2_neg (φ : E → ℝ) (x u v : E) :
    fderiv ℝ (fderiv ℝ (fun y => -φ y)) x u v =
      -fderiv ℝ (fderiv ℝ φ) x u v := by
  have heq : fderiv ℝ (fun y => -φ y) = fun y => -fderiv ℝ φ y := by
    funext y
    exact fderiv_fun_neg
  rw [heq, fderiv_fun_neg]
  simp only [neg_apply]

lemma fderiv2_const_smul {φ : E → ℝ} (c : ℝ) (x u v : E)
    (hφ : ContDiffAt ℝ 2 φ x) :
    fderiv ℝ (fderiv ℝ (fun y => c • φ y)) x u v =
      c * fderiv ℝ (fderiv ℝ φ) x u v := by
  have heq : fderiv ℝ (fun y => c • φ y) =ᶠ[𝓝 x] fun y => c • fderiv ℝ φ y := by
    filter_upwards [hφ.eventually (by norm_num)] with y hy
    exact fderiv_fun_const_smul (hy.differentiableAt (by norm_num)) c
  rw [heq.fderiv_eq]
  have hd : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [fderiv_fun_const_smul hd c]
  rfl

lemma fderiv2_sub_affine {φ : E → ℝ} (A : E →L[ℝ] ℝ) (b : ℝ) (x u v : E)
    (hφ : ContDiffAt ℝ 2 φ x) :
    fderiv ℝ (fderiv ℝ (fun y => φ y - A y - b)) x u v =
      fderiv ℝ (fderiv ℝ φ) x u v := by
  have heq : fderiv ℝ (fun y => φ y - A y - b) =ᶠ[𝓝 x]
      fun y => fderiv ℝ φ y - A := by
    filter_upwards [hφ.eventually (by norm_num)] with y hy
    rw [fderiv_sub_const, fderiv_fun_sub (hy.differentiableAt (by norm_num)) A.differentiableAt,
      A.fderiv]
  rw [heq.fderiv_eq, fderiv_sub_const]


lemma fderiv2_nonneg_of_localMin {φ : E → ℝ} {z : E}
    (hφ : ContDiffAt ℝ 2 φ z) (hmin : IsLocalMin φ z) (v : E) :
    0 ≤ fderiv ℝ (fderiv ℝ φ) z v v := by
  have h := fderiv2_nonpos_of_localMax hφ.neg hmin.neg v
  rw [fderiv2_neg] at h
  linarith

lemma fderiv2_sub {φ ψ : E → ℝ} (x u v : E)
    (hφ : ContDiffAt ℝ 2 φ x) (hψ : ContDiffAt ℝ 2 ψ x) :
    fderiv ℝ (fderiv ℝ (fun y => φ y - ψ y)) x u v =
      fderiv ℝ (fderiv ℝ φ) x u v - fderiv ℝ (fderiv ℝ ψ) x u v := by
  have heq : fderiv ℝ (fun y => φ y - ψ y) =ᶠ[𝓝 x]
      fun y => fderiv ℝ φ y - fderiv ℝ ψ y := by
    filter_upwards [hφ.eventually (by norm_num), hψ.eventually (by norm_num)] with y hy hy'
    exact fderiv_fun_sub (hy.differentiableAt (by norm_num)) (hy'.differentiableAt (by norm_num))
  have hdφ : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hdψ : DifferentiableAt ℝ (fderiv ℝ ψ) x :=
    (hψ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [heq.fderiv_eq, fderiv_fun_sub hdφ hdψ]
  rfl

end Submission.Lib.IHarmCalculus
