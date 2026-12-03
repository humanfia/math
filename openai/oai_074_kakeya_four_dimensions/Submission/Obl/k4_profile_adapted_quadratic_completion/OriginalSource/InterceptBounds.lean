/- Adapted from this LOT tree, o289, branch x1048, commit d19f4f04.
Source: Submission/Obl/k4_profile_adapted_potential_completion/Quadratic/InterceptBounds.lean.
Concrete original-law construction; earlier same-tree provenance retained below. -/
/- Adapted from this LOT tree, o283, branch x1017, commit 12abe255e34030f9ba73e13c1fc4628338c19074.
   Source: Submission/Obl/k4_quadratic_original_reference_completion/InterceptBounds.lean.
   Only the concrete helper construction is reused; the refuted o283 theorem is not imported. -/
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.QuadraticRows
import Submission.Lib.K4CubicTests.FinitePolynomialBounds
import Submission.Lib.K4ModelReduction.NativeBounds
import Submission.Lib.K4ScalarCoreTools.Finalization.InterceptAssignments

/-! Actual intercept bins and their fixed original-coordinate coefficient budget. -/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set MvPolynomial
open Submission.Lib.K4ScalarCoreTools.Finalization

noncomputable section

def AtlasData.interceptCode {W : ℕ} {p : OriginalPath W} (a : AtlasData p)
    (v : Fin a.n) (width : ℝ) (l : Trajectory) : ℤ :=
  ⌊a.ownIntercept v l / width⌋

theorem AtlasData.ownIntercept_measurable {W : ℕ} {p : OriginalPath W}
    (a : AtlasData p) (v : Fin a.n) : Measurable (a.ownIntercept v) := by
  let t₀ := (p.bin (a.original v) : ℝ) / (2 : ℝ) ^ p.T a.level
  have hx : Continuous (fun l : Trajectory => point l t₀) := by
    unfold point Submission.Obl.k4_quadratic_finite_greedy_cover.x
    fun_prop
  have hb : Continuous (fun l : Trajectory => point l t₀ ∘ Fin.castSucc) :=
    continuous_pi fun i => (continuous_apply i.castSucc).comp hx
  exact (((p.test (a.original v)).continuous_eval.comp hx).sub
    ((a.potential v).continuous_eval.comp hb)).measurable

theorem AtlasData.interceptCode_measurable {W : ℕ} {p : OriginalPath W}
    (a : AtlasData p) (v : Fin a.n) (width : ℝ) :
    Measurable (a.interceptCode v width) :=
  Int.measurable_floor.comp ((a.ownIntercept_measurable v).div_const width)

section Atlas

variable {W : ℕ} {p : OriginalPath W} {a : AtlasData p}
    {Nk L : ℝ} {ω : Fin W → ℝ} {ν : Fin W → Measure Trajectory}
    {E : Fin W → Set Incidence} {B : Fin W → ℝ}
    {m : ℕ} {s : ℕ → ℝ} {Ξ : ℝ} {Mf Df : ℕ} {α e : ℝ}
    {H : Fin W → Set Incidence}
    (ha : a.Valid Nk L ω ν E B m s Ξ Mf Df 2 α e H)
    {Mp Dp : ℕ} {κ₁ δ₀ σ : ℝ} {f : ℝ → ℝ}
    (hp : p.Valid 0 Nk L ω ν E B f κ₁ m s δ₀ Mp Dp σ)

include hp ha in
/-- The literal atlas coordinate and polynomial bounds control every own
intercept. This uses only the fixed input format exponent. -/
theorem AtlasData.Valid.ownIntercept_bound (hNk : 2 ≤ Nk) (v : Fin a.n)
    (l : Trajectory) (hl : l ∈ a.assigned v) :
    |a.ownIntercept v l| ≤ 300 * (Nk ^ Mf) ^ 3 := by
  have hZ : 1 ≤ Nk ^ Mf := one_le_pow₀ (by linarith : 1 ≤ Nk)
  have hZ0 : 0 ≤ Nk ^ Mf := hZ.trans' (by norm_num)
  have hv := ha.2.2.2.2.2.2.2.2.1 v
  have hc := hv.2.1
  let t₀ := (p.bin (a.original v) : ℝ) / (2 : ℝ) ^ p.T a.level
  have ht : t₀ ∈ Icc (0 : ℝ) 1 := by
    have hj := hp.label_bin (a.original v)
    rw [hv.1] at hj
    have hjR : (p.bin (a.original v) : ℝ) < (2 : ℝ) ^ p.T a.level := by
      exact_mod_cast hj
    exact ⟨by positivity,(div_le_one (by positivity)).mpr hjR.le⟩
  have hcoords := (hc.2.2.2.2.2.2.2.2.2.1 l hl).2.1
  have hpoint : ∀ i : Fin 4, |point l t₀ i| ≤ 2 * Nk ^ Mf := by
    intro i
    fin_cases i
    · change |t₀| ≤ _
      rw [abs_of_nonneg ht.1]
      linarith [ht.2]
    · exact Submission.Lib.K4ModelReduction.raw_affine_coordinate_bound
        (hcoords 0) (hcoords 3) ht
    · exact Submission.Lib.K4ModelReduction.raw_affine_coordinate_bound
        (hcoords 1) (hcoords 4) ht
    · exact Submission.Lib.K4ModelReduction.raw_affine_coordinate_bound
        (hcoords 2) (hcoords 5) ht
  have hR := Submission.Lib.K4CubicTests.finite_polynomial_eval_abs_le
    (p.test (a.original v)) 2 hc.2.2.2.2.1 (2 * Nk ^ Mf) (Nk ^ Mf)
    (by positivity) hZ0 hc.2.2.2.2.2.1 (point l t₀) hpoint
  have hP := Submission.Lib.K4CubicTests.finite_polynomial_eval_abs_le
    (a.potential v) 2 hv.2.2.2.2.2.2.1 (2 * Nk ^ Mf) (Nk ^ Mf)
    (by positivity) hZ0 hv.2.2.2.2.2.2.2.1
    (point l t₀ ∘ Fin.castSucc) (fun i => hpoint i.castSucc)
  norm_num only [Fintype.card_fin, Nat.cast_ofNat] at hR hP
  rw [max_eq_right (by nlinarith : 1 ≤ (4 : ℝ) * (2 * Nk ^ Mf))] at hR
  rw [max_eq_right (by nlinarith : 1 ≤ (3 : ℝ) * (2 * Nk ^ Mf))] at hP
  change |eval (point l t₀) (p.test (a.original v)) -
    eval (point l t₀ ∘ Fin.castSucc) (a.potential v)| ≤ _
  exact (abs_sub _ _).trans ((add_le_add hR hP).trans_eq (by ring))

include hp ha in
/-- A nonempty actual intercept bin gives the fixed coefficient threshold
for the returned quadratic. Its catalogue cardinality is irrelevant. -/
theorem AtlasData.Valid.intercept_residual_coeff_bound (hNk : 2 ≤ Nk)
    (v : Fin a.n) {width : ℝ} (hw : 0 < width) (hw1 : width ≤ 1)
    (g : ℤ) (hbin : ∃ l ∈ a.assigned v, a.interceptCode v width l = g)
    {Mc : ℕ} (hMc : 3 * Mf + 9 ≤ Mc) (d : Fin 4 →₀ ℕ) :
    |(residualTest (p.test (a.original v)) (a.potential v)
      (interceptCenter width g)).coeff d| ≤ Nk ^ Mc := by
  obtain ⟨l,hl,hg⟩ := hbin
  have hcenter := interceptCenter_bound hw g hg (ha.ownIntercept_bound hp hNk v l hl)
  have hZ : 1 ≤ Nk ^ Mf := one_le_pow₀ (by linarith : 1 ≤ Nk)
  have hZ3 : 1 ≤ (Nk ^ Mf) ^ 3 := one_le_pow₀ hZ
  have hZle : Nk ^ Mf ≤ (Nk ^ Mf) ^ 3 := by nlinarith [sq_nonneg (Nk ^ Mf - 1)]
  have hcenter' : |interceptCenter width g| ≤ 301 * (Nk ^ Mf) ^ 3 := by
    linarith
  have hc := (ha.2.2.2.2.2.2.2.2.1 v).2.1
  have hcoeff := residualTest_coeff_bound (p.test (a.original v)) (a.potential v)
    (by positivity : 0 ≤ Nk ^ Mf) hc.2.2.2.2.2.1
    (ha.2.2.2.2.2.2.2.2.1 v).2.2.2.2.2.2.2.1 hcenter' d
  calc
    _ ≤ Nk ^ Mf + Nk ^ Mf + 301 * (Nk ^ Mf) ^ 3 := hcoeff
    _ ≤ 512 * (Nk ^ Mf) ^ 3 := by nlinarith
    _ ≤ Nk ^ 9 * (Nk ^ Mf) ^ 3 := by
      exact mul_le_mul_of_nonneg_right (by norm_num at *; nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hNk 9]) (by positivity)
    _ = Nk ^ (3 * Mf + 9) := by rw [pow_add, pow_mul]; ring
    _ ≤ Nk ^ Mc := pow_le_pow_right₀ (by linarith : 1 ≤ Nk) hMc

end Atlas

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
