import Submission.HypergeometricEvaluation
import Mathlib.Analysis.Complex.TaylorSeries

namespace Submission.Helpers

open Complex Filter Function PowerSeries UpperHalfPlane
open scoped Real Topology

noncomputable def complexTaylorSeries (f : ℂ → ℂ) : ℂ⟦X⟧ :=
  PowerSeries.mk fun n => (Nat.factorial n : ℂ)⁻¹ * iteratedDeriv n f 0

@[simp] lemma coeff_complexTaylorSeries (f : ℂ → ℂ) (n : ℕ) :
    coeff n (complexTaylorSeries f) =
      (Nat.factorial n : ℂ)⁻¹ * iteratedDeriv n f 0 := by
  simp [complexTaylorSeries]

lemma complexTaylorSeries_congr {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 0] g) :
    complexTaylorSeries f = complexTaylorSeries g := by
  ext n
  simp only [coeff_complexTaylorSeries]
  rw [h.iteratedDeriv_eq n]

lemma complexTaylorSeries_zero :
    complexTaylorSeries (fun _ : ℂ => 0) = 0 := by
  ext n
  simp [complexTaylorSeries]

lemma complexTaylorSeries_one :
    complexTaylorSeries (fun _ : ℂ => 1) = 1 := by
  ext n
  cases n <;> simp [complexTaylorSeries, iteratedDeriv_const]

lemma complexTaylorSeries_const (c : ℂ) :
    complexTaylorSeries (fun _ : ℂ => c) = C c := by
  ext n
  cases n <;> simp [complexTaylorSeries, iteratedDeriv_const]

lemma complexTaylorSeries_id :
    complexTaylorSeries (fun z : ℂ => z) = X := by
  ext (_ | _ | n)
  · simp [complexTaylorSeries]
  · simp [complexTaylorSeries, iteratedDeriv_fun_id_zero]
  · rw [PowerSeries.coeff_X]
    simp [complexTaylorSeries, iteratedDeriv_fun_id_zero]

lemma complexTaylorSeries_hasFPowerSeriesAt {f : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0) :
    HasFPowerSeriesAt f
      (FormalMultilinearSeries.ofScalars ℂ fun n =>
        coeff n (complexTaylorSeries f)) 0 := by
  simpa [coeff_complexTaylorSeries, div_eq_mul_inv, mul_comm] using
    hf.hasFPowerSeriesAt

lemma complexTaylorSeries_eq_of_hasFPowerSeriesAt {f : ℂ → ℂ} {c : ℕ → ℂ}
    (hf : HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℂ c) 0) :
    complexTaylorSeries f = PowerSeries.mk c := by
  have hseries :=
    (complexTaylorSeries_hasFPowerSeriesAt hf.analyticAt).eq_formalMultilinearSeries hf
  ext n
  have hcoeff := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ => p.coeff n) hseries
  simpa using hcoeff

lemma complexTaylorSeries_eventuallyEq {f g : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (hseries : complexTaylorSeries f = complexTaylorSeries g) :
    f =ᶠ[𝓝 0] g := by
  let pf := FormalMultilinearSeries.ofScalars ℂ fun n =>
    coeff n (complexTaylorSeries f)
  let pg := FormalMultilinearSeries.ofScalars ℂ fun n =>
    coeff n (complexTaylorSeries g)
  have hp : pf = pg := by
    ext n
    simp [pf, pg, hseries]
  have hzero : HasFPowerSeriesAt (𝕜 := ℂ) (f - g)
      (0 : FormalMultilinearSeries ℂ ℂ ℂ) (0 : ℂ) := by
    have h := (complexTaylorSeries_hasFPowerSeriesAt hf).sub
      (complexTaylorSeries_hasFPowerSeriesAt hg)
    change HasFPowerSeriesAt (f - g) (pf - pg) 0 at h
    simpa [hp] using h
  filter_upwards [hzero.eventually_eq_zero] with z hz
  exact sub_eq_zero.mp hz

lemma complexTaylorSeries_add {f g : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    complexTaylorSeries (fun z => f z + g z) =
      complexTaylorSeries f + complexTaylorSeries g := by
  change complexTaylorSeries (f + g) = _
  ext n
  simp only [coeff_complexTaylorSeries, map_add]
  rw [iteratedDeriv_add hf.contDiffAt hg.contDiffAt]
  ring

lemma complexTaylorSeries_neg {f : ℂ → ℂ} :
    complexTaylorSeries (-f) = -complexTaylorSeries f := by
  ext n
  simp only [coeff_complexTaylorSeries, map_neg]
  rw [iteratedDeriv_neg]
  ring

lemma complexTaylorSeries_sub {f g : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    complexTaylorSeries (fun z => f z - g z) =
      complexTaylorSeries f - complexTaylorSeries g := by
  calc
    complexTaylorSeries (fun z => f z - g z) =
        complexTaylorSeries (fun z => f z + (-g) z) := rfl
    _ = complexTaylorSeries f + complexTaylorSeries (-g) :=
      complexTaylorSeries_add hf hg.neg
    _ = complexTaylorSeries f - complexTaylorSeries g := by
      rw [complexTaylorSeries_neg]
      rfl

lemma complexTaylorSeries_mul {f g : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    complexTaylorSeries (fun z => f z * g z) =
      complexTaylorSeries f * complexTaylorSeries g := by
  change complexTaylorSeries (f * g) = _
  ext n
  simp only [coeff_complexTaylorSeries, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [iteratedDeriv_mul hf.contDiffAt hg.contDiffAt]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Nat.cast_choose ℂ (by grind)]
  field_simp [Nat.factorial_ne_zero]

lemma complexTaylorSeries_const_mul {f : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0) (c : ℂ) :
    complexTaylorSeries (fun z => c * f z) =
      C c * complexTaylorSeries f := by
  rw [complexTaylorSeries_mul analyticAt_const hf,
    complexTaylorSeries_const]

lemma complexTaylorSeries_mul_three {f g h : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (hh : AnalyticAt ℂ h 0) :
    complexTaylorSeries (fun z => f z * g z * h z) =
      complexTaylorSeries f * complexTaylorSeries g * complexTaylorSeries h := by
  calc
    _ = complexTaylorSeries (fun z => f z * g z) *
        complexTaylorSeries h := complexTaylorSeries_mul (hf.mul hg) hh
    _ = _ := by rw [complexTaylorSeries_mul hf hg]

lemma complexTaylorSeries_mul_four {f g h i : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (hh : AnalyticAt ℂ h 0) (hi : AnalyticAt ℂ i 0) :
    complexTaylorSeries (fun z => f z * g z * h z * i z) =
      complexTaylorSeries f * complexTaylorSeries g *
        complexTaylorSeries h * complexTaylorSeries i := by
  calc
    _ = complexTaylorSeries (fun z => f z * g z * h z) *
        complexTaylorSeries i :=
      complexTaylorSeries_mul ((hf.mul hg).mul hh) hi
    _ = _ := by rw [complexTaylorSeries_mul_three hf hg hh]

lemma complexTaylorSeries_sub_four {f g h i : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (hh : AnalyticAt ℂ h 0) (hi : AnalyticAt ℂ i 0) :
    complexTaylorSeries (fun z => f z - g z - h z - i z) =
      complexTaylorSeries f - complexTaylorSeries g -
        complexTaylorSeries h - complexTaylorSeries i := by
  have hfg : AnalyticAt ℂ (fun z => f z - g z) 0 := by fun_prop
  have hfgh : AnalyticAt ℂ (fun z => f z - g z - h z) 0 := by fun_prop
  calc
    _ = complexTaylorSeries (fun z => f z - g z - h z) -
        complexTaylorSeries i :=
      complexTaylorSeries_sub hfgh hi
    _ = (complexTaylorSeries (fun z => f z - g z) -
        complexTaylorSeries h) - complexTaylorSeries i := by
      rw [complexTaylorSeries_sub hfg hh]
    _ = _ := by rw [complexTaylorSeries_sub hf hg]

lemma complexTaylorSeries_inv {f : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0) (h0 : f 0 ≠ 0) :
    complexTaylorSeries f⁻¹ = (complexTaylorSeries f)⁻¹ := by
  have hfinv := hf.inv h0
  have heq :
      (fun z => f z * (f⁻¹) z) =ᶠ[𝓝 0] (fun _ => 1) := by
    filter_upwards [hf.continuousAt.eventually_ne h0] with z hz
    simp [hz]
  have hproduct :
      complexTaylorSeries (fun z => f z * (f⁻¹) z) = 1 := by
    rw [complexTaylorSeries_congr heq]
    exact complexTaylorSeries_one
  have hmul :
      complexTaylorSeries f * complexTaylorSeries f⁻¹ = 1 := by
    rw [← complexTaylorSeries_mul hf hfinv]
    exact hproduct
  have hconst : constantCoeff (complexTaylorSeries f) ≠ 0 := by
    rw [← coeff_zero_eq_constantCoeff]
    simpa using h0
  calc
    complexTaylorSeries f⁻¹ =
        1 * complexTaylorSeries f⁻¹ := by rw [one_mul]
    _ = ((complexTaylorSeries f)⁻¹ * complexTaylorSeries f) *
        complexTaylorSeries f⁻¹ := by
      rw [PowerSeries.inv_mul_cancel _ hconst]
    _ = (complexTaylorSeries f)⁻¹ *
        (complexTaylorSeries f * complexTaylorSeries f⁻¹) := by ring
    _ = (complexTaylorSeries f)⁻¹ := by rw [hmul, mul_one]

lemma complexTaylorSeries_pow {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (n : ℕ) :
    complexTaylorSeries (fun z => f z ^ n) = complexTaylorSeries f ^ n := by
  induction n with
  | zero =>
      ext k
      cases k <;> simp [complexTaylorSeries, iteratedDeriv_const]
  | succ n ih =>
      calc
        complexTaylorSeries (fun z => f z ^ (n + 1)) =
            complexTaylorSeries (fun z => f z ^ n * f z) := by
          congr 1
        _ = complexTaylorSeries (fun z => f z ^ n) * complexTaylorSeries f :=
          complexTaylorSeries_mul (hf.pow n) hf
        _ = complexTaylorSeries f ^ (n + 1) := by rw [ih, pow_succ]

lemma complexTaylorSeries_eulerDeriv {f : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0) :
    complexTaylorSeries (fun z => z * deriv f z) =
      qEulerDeriv (complexTaylorSeries f) := by
  ext n
  rw [coeff_complexTaylorSeries, coeff_qEulerDeriv,
    coeff_complexTaylorSeries]
  cases n with
  | zero => simp
  | succ n =>
      have hid : ContDiffAt ℂ (n + 1) (fun x : ℂ => x) 0 := contDiffAt_id
      have hder : ContDiffAt ℂ (n + 1) (deriv f) 0 :=
        hf.deriv.contDiffAt
      change (↑(n + 1).factorial)⁻¹ *
        iteratedDeriv (n + 1) ((fun x : ℂ => x) * deriv f) 0 = _
      rw [iteratedDeriv_mul hid hder]
      rw [Finset.sum_eq_single 1]
      · rw [iteratedDeriv_fun_id_zero, if_pos rfl, iteratedDeriv_succ']
        simp only [Nat.choose_one_right, Nat.cast_succ, Nat.factorial_succ]
        field_simp
        push_cast
        ring
      · intro i hi hi1
        rw [iteratedDeriv_fun_id_zero, if_neg hi1]
        simp
      · simp

lemma complexTaylorSeries_cuspFunction (f : ℍ → ℂ) :
    complexTaylorSeries (cuspFunction 1 f) = qExpansion 1 f := by
  ext n
  simp [complexTaylorSeries, qExpansion_coeff]

end Submission.Helpers
