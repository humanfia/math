import Mathlib
import Submission.Lib.CliffordSlice

/-! # Parity of the Hessian integrand in the angular variable

Changing `(z, b_z)` to `(-z, -b_z)` leaves the area density unchanged, so the
second variation of an even amplitude is an even function of `z`. The full
angular integral of `CliffordEnergy.pair` is twice the half-strip slice of
`CliffordSlice`.
-/
open MeasureTheory Set Filter
open scoped ContDiff Topology
open Submission.Lib.CliffordAngular.Angular
open Submission.Lib.CliffordTriangle
open Submission.Lib.CliffordWindow
open Submission.Lib.CliffordEnergy
open Submission.Lib.CliffordSlice
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordSlicePositive

variable {A F : ℝ × ℝ → ℝ}

/-- Reflection of the angular coordinate and of the angular derivative. -/
def flip (x : Space) : Space := (-x.1, x.2.1, x.2.2.1, -x.2.2.2)

theorem mass_flip (x : Space) : mass (flip x) = mass x := by
  delta mass
  simp only [flip, Cylinder.area]
  ring

theorem lag_flip (x : Space) : lag (flip x) = lag x := by
  delta lag
  simp only [mass_flip]

theorem flip_line (x v : Space) (s : ℝ) : flip x + s • flip v = flip (x + s • v) := by
  simp only [flip, Prod.smul_mk, Prod.mk_add_mk, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul, Prod.mk.injEq]
  refine ⟨by ring, trivial, trivial, by ring⟩

theorem hess_flip (x v : Space) (hx : 0 < mass x) :
    hess (flip x) (flip v) (flip v) = hess x v v := by
  rw [← second_line _ _ (show 0 < mass (flip x) by rwa [mass_flip]), ← second_line _ _ hx]
  have e : (fun s : ℝ => lag (flip x + s • flip v)) = fun s : ℝ => lag (x + s • v) := by
    funext s
    rw [flip_line, lag_flip]
  rw [e]

/-- First derivatives of a function even in its second variable. -/
theorem deriv_even {G : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ G)
    (he : ∀ r z : ℝ, G (r,-z) = G (r,z)) (r z : ℝ) :
    dr G (r,-z) = dr G (r,z) ∧ dt G (r,-z) = -dt G (r,z) := by
  let ν : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hν (p : ℝ × ℝ) : ν p = (p.1,-p.2) := rfl
  have hc : G ∘ ν = G := by
    funext p
    rw [Function.comp_apply, hν, he]
  have h1 : HasFDerivAt G (fderiv ℝ G (ν (r,z))) (ν (r,z)) :=
    (hg.differentiable (by simp) _).hasFDerivAt
  have h2 : HasFDerivAt (G ∘ ν) ((fderiv ℝ G (ν (r,z))).comp ν) (r,z) :=
    h1.comp (r,z) ν.hasFDerivAt
  rw [hc] at h2
  have h3 : fderiv ℝ G (r,z) = (fderiv ℝ G (ν (r,z))).comp ν := h2.fderiv
  have e1 := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L (1,0)) h3
  have e2 := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L (0,1)) h3
  simp only [ContinuousLinearMap.comp_apply, hν, neg_zero] at e1 e2
  have e3 : fderiv ℝ G (r,-z) (0,-1) = -fderiv ℝ G (r,-z) (0,1) := by
    rw [show ((0:ℝ),(-1:ℝ)) = -((0:ℝ),(1:ℝ)) by simp, map_neg]
  constructor
  · exact e1.symm
  · change fderiv ℝ G (r,-z) (0,1) = -fderiv ℝ G (r,z) (0,1)
    rw [e2, e3, neg_neg]

theorem vel_flip (hf : ContDiff ℝ ∞ F) (he : ∀ r z : ℝ, F (r,-z) = F (r,z)) (r z : ℝ) :
    vel F (r,-z) = flip (vel F (r,z)) := by
  obtain ⟨h1,h2⟩ := deriv_even hf he r z
  delta vel
  simp only [flip, he, h1, h2, neg_zero, mul_neg]

theorem amp_even (h : Triangle.Data A) (r z : ℝ) : amp A (r,-z) = amp A (r,z) := by
  delta amp
  simp only [mul_neg, h.even]

theorem base_flip (h : Triangle.Data A) (r z : ℝ) :
    base A (r,-z) = flip (base A (r,z)) := by
  have hv := vel_flip (amp_smooth h) (amp_even h) r z
  delta base
  simp only [hv, flip]

theorem pair_even (h : Triangle.Data A) (hf : ContDiff ℝ ∞ F)
    (he : ∀ r z : ℝ, F (r,-z) = F (r,z)) {r z : ℝ} (hp : (r,z) ∈ closedStrip) :
    pair A F F (r,-z) = pair A F F (r,z) := by
  delta pair
  rw [base_flip h, vel_flip hf he, hess_flip _ _ (mass_pos h hp)]

/-- Integral of an even continuous function over the symmetric interval. -/
theorem integral_even {φ : ℝ → ℝ} (hc : ContinuousOn φ (Icc (-1) 1))
    (he : ∀ z ∈ Icc (-1:ℝ) 1, φ (-z) = φ z) :
    ∫ z in Ioo (-1:ℝ) 1, φ z = 2 * ∫ z in Ioo (0:ℝ) 1, φ z := by
  rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),
    ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
  have h1 : IntervalIntegrable φ volume (-1) 0 :=
    (hc.mono (by rw [uIcc_of_le (by norm_num)]; exact Icc_subset_Icc_right (by norm_num))).intervalIntegrable
  have h2 : IntervalIntegrable φ volume 0 1 :=
    (hc.mono (by rw [uIcc_of_le (by norm_num)]; exact Icc_subset_Icc_left (by norm_num))).intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have e : ∫ z in (-1:ℝ)..0, φ z = ∫ z in (0:ℝ)..1, φ z := by
    have h3 := intervalIntegral.integral_comp_neg (a := (0:ℝ)) (b := 1) φ
    rw [neg_zero] at h3
    rw [← h3]
    apply intervalIntegral.integral_congr
    intro z hz
    rw [uIcc_of_le (by norm_num)] at hz
    exact he z ⟨by linarith [hz.1], hz.2⟩
  rw [e]
  ring

end Submission.Lib.CliffordSlicePositive
