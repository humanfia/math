/- Adapted from this LOT tree, o289, branch x1048, commit d19f4f04.
Source: Submission/Obl/k4_profile_adapted_potential_completion/Quadratic/Support/FineOscillation.lean.
Concrete original-law construction; earlier same-tree provenance retained below. -/
/- Adapted from this LOT tree, o283, branch x1015, commit 2dc55c9aa24de2b53dd248fb781998584b975e84.
   Source: Submission/Obl/k4_quadratic_original_reference_completion/Support/FineOscillation.lean.
   Concrete original-law construction; no completion end theorem is used. -/
-- Adapted from this LOT tree, o267, session x1028, commit 4316121bf6f0e665480e4dc793a0b157f9e74aeb,
-- file Submission/Obl/k4_original_potential_reference_completion/FineOscillation.lean. Existing attributions are retained below.
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.Support.NativeCoordinates
import Submission.Lib.K4ContactTransfer.ContactCorrection
import Submission.Obl.k4_quadratic_atlas_normalization.Curvature
import Submission.Lib.K4QuadraticSheetCore.PolyBounds
import Submission.Lib.K4ScalarCoreTools.Simulation.CoefficientMass


/-!
# Signal oscillation inside a fine entry

Two incidences of a fine packet whose hidden derivatives have the same sign and size at least
`L` sit near the same root of the packet's quadratic test: their hidden coordinates differ by at
most `(|R(x)| + |R(y)|) / L` after moving one of them to the other's base point
(`quadratic_root_close`). A tiny base distance costs only the test's coefficient Lipschitz bound.
The old native test then varies by at most its hidden derivative times that distance
(`signal_oscillation`). This is the joint-support oscillation of the paper's "bounded-gradient
graph list", derived from the two charts and coefficient bounds alone.
-/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.Support.Analytic

noncomputable section

open MvPolynomial

/-- Points where a quadratic has derivatives of one sign and size at least `L` are close. -/
theorem quadratic_root_close {a b c w₁ w₂ L : ℝ}
    (h1 : L ≤ |2 * a * w₁ + b|) (h2 : L ≤ |2 * a * w₂ + b|)
    (hsame : 0 < (2 * a * w₁ + b) * (2 * a * w₂ + b)) :
    |w₁ - w₂| * L ≤ |a * w₁ ^ 2 + b * w₁ + c| + |a * w₂ ^ 2 + b * w₂ + c| := by
  have hdiff : (a * w₁ ^ 2 + b * w₁ + c) - (a * w₂ ^ 2 + b * w₂ + c) =
      (w₁ - w₂) * (((2 * a * w₁ + b) + (2 * a * w₂ + b)) / 2) := by ring
  have hsum : 2 * L ≤ |(2 * a * w₁ + b) + (2 * a * w₂ + b)| := by
    rcases lt_or_gt_of_ne (show 2 * a * w₁ + b ≠ 0 by
      intro h; rw [h, zero_mul] at hsame; exact lt_irrefl _ hsame) with hneg | hpos
    · have h2neg : 2 * a * w₂ + b < 0 := by
        by_contra hc
        push Not at hc
        nlinarith
      rw [abs_of_neg hneg] at h1
      rw [abs_of_neg h2neg] at h2
      rw [abs_of_neg (by linarith)]
      linarith
    · have h2pos : 0 < 2 * a * w₂ + b := by
        by_contra hc
        push Not at hc
        nlinarith
      rw [abs_of_pos hpos] at h1
      rw [abs_of_pos h2pos] at h2
      rw [abs_of_pos (by linarith)]
      linarith
  calc |w₁ - w₂| * L ≤ |w₁ - w₂| * (|(2 * a * w₁ + b) + (2 * a * w₂ + b)| / 2) := by
        gcongr; linarith
    _ = |(a * w₁ ^ 2 + b * w₁ + c) - (a * w₂ ^ 2 + b * w₂ + c)| := by
        rw [hdiff, abs_mul, abs_div, abs_two]
    _ ≤ |a * w₁ ^ 2 + b * w₁ + c| + |a * w₂ ^ 2 + b * w₂ + c| := abs_sub _ _

/-- A quadratic in `w` changes by at most `|w₁ - w₂| (|R_w(w₂)| + |a| |w₁ - w₂|)`. -/
theorem quadratic_change_le {a b c w₁ w₂ : ℝ} :
    |(a * w₁ ^ 2 + b * w₁ + c) - (a * w₂ ^ 2 + b * w₂ + c)| ≤
      |w₁ - w₂| * (|2 * a * w₂ + b| + |a| * |w₁ - w₂|) := by
  have h : (a * w₁ ^ 2 + b * w₁ + c) - (a * w₂ ^ 2 + b * w₂ + c) =
      (w₁ - w₂) * ((2 * a * w₂ + b) + a * (w₁ - w₂)) := by ring
  rw [h, abs_mul]
  gcongr
  calc |(2 * a * w₂ + b) + a * (w₁ - w₂)| ≤ |2 * a * w₂ + b| + |a * (w₁ - w₂)| := abs_add_le _ _
    _ = |2 * a * w₂ + b| + |a| * |w₁ - w₂| := by rw [abs_mul]

/-- **Hidden closeness of two incidences of one fine entry.** Both points satisfy a quadratic
test `R` within `V₀`, with hidden derivatives of one sign and size at least `L₀`; moving the first
to the second's base point changes the test and its hidden derivative by at most `e₁ < L₀`.
Then their hidden coordinates differ by at most `(2 V₀ + e₁) / (L₀ - e₁)`. -/
theorem hidden_close {R : Poly} (hR : R.totalDegree ≤ 2) {zx zy : Base} {wx wy V₀ L₀ e₁ : ℝ}
    (hRx : |eval ![zx 0, zx 1, zx 2, wx] R| ≤ V₀) (hRy : |eval ![zy 0, zy 1, zy 2, wy] R| ≤ V₀)
    (hDx : L₀ ≤ |eval ![zx 0, zx 1, zx 2, wx] (pderiv 3 R)|)
    (hDy : L₀ ≤ |eval ![zy 0, zy 1, zy 2, wy] (pderiv 3 R)|)
    (hsame : 0 < eval ![zx 0, zx 1, zx 2, wx] (pderiv 3 R) *
      eval ![zy 0, zy 1, zy 2, wy] (pderiv 3 R))
    (hmoveR : |eval ![zy 0, zy 1, zy 2, wx] R - eval ![zx 0, zx 1, zx 2, wx] R| ≤ e₁)
    (hmoveD : |eval ![zy 0, zy 1, zy 2, wx] (pderiv 3 R) -
      eval ![zx 0, zx 1, zx 2, wx] (pderiv 3 R)| ≤ e₁)
    (he : e₁ < L₀) :
    |wx - wy| * (L₀ - e₁) ≤ 2 * V₀ + e₁ := by
  have he0 : 0 ≤ e₁ := (abs_nonneg _).trans hmoveD
  have hSeq := native_equation R hR 0
  have hSd := native_derivative R hR
  set a := nativeA R
  set b := eval (fun i => zy i) (nativeB R)
  set c := eval (fun i => zy i) (nativeC R 0)
  have hfx : eval ![zy 0, zy 1, zy 2, wx] R = a * wx ^ 2 + b * wx + c := by
    have := hSeq zy wx; simp only [map_zero, sub_zero] at this; exact this
  have hfy : eval ![zy 0, zy 1, zy 2, wy] R = a * wy ^ 2 + b * wy + c := by
    have := hSeq zy wy; simp only [map_zero, sub_zero] at this; exact this
  have hdx : eval ![zy 0, zy 1, zy 2, wx] (pderiv 3 R) = 2 * a * wx + b := hSd zy wx
  have hdy : eval ![zy 0, zy 1, zy 2, wy] (pderiv 3 R) = 2 * a * wy + b := hSd zy wy
  -- the moved point keeps a large derivative with the same sign
  have hdx' : L₀ - e₁ ≤ |2 * a * wx + b| := by
    rw [← hdx]
    have := abs_sub_abs_le_abs_sub (eval ![zx 0, zx 1, zx 2, wx] (pderiv 3 R))
      (eval ![zy 0, zy 1, zy 2, wx] (pderiv 3 R))
    rw [abs_sub_comm] at this
    linarith
  have hdy' : L₀ - e₁ ≤ |2 * a * wy + b| := by rw [← hdy]; linarith
  have hsame' : 0 < (2 * a * wx + b) * (2 * a * wy + b) := by
    rw [← hdx, ← hdy]
    set Dx := eval ![zx 0, zx 1, zx 2, wx] (pderiv 3 R)
    set Dx' := eval ![zy 0, zy 1, zy 2, wx] (pderiv 3 R)
    set Dy := eval ![zy 0, zy 1, zy 2, wy] (pderiv 3 R)
    have hm := abs_le.mp hmoveD
    have hDx0 : Dx ≠ 0 := by
      intro h
      rw [h, zero_mul] at hsame
      exact lt_irrefl _ hsame
    rcases lt_or_gt_of_ne hDx0 with hneg | hpos
    · have hDyneg : Dy < 0 := by
        by_contra hc; push Not at hc; nlinarith
      have : Dx' < 0 := by
        rw [abs_of_neg hneg] at hDx; linarith [hm.2]
      nlinarith
    · have hDypos : 0 < Dy := by
        by_contra hc; push Not at hc; nlinarith
      have : 0 < Dx' := by
        rw [abs_of_pos hpos] at hDx; linarith [hm.1]
      nlinarith
  have hclose := quadratic_root_close (c := c) hdx' hdy' hsame'
  rw [← hfx, ← hfy] at hclose
  have hRx' : |eval ![zy 0, zy 1, zy 2, wx] R| ≤ V₀ + e₁ := by
    have := abs_sub_abs_le_abs_sub (eval ![zy 0, zy 1, zy 2, wx] R)
      (eval ![zx 0, zx 1, zx 2, wx] R)
    linarith
  linarith

/-- **Signal oscillation inside a fine entry.** Two incidences of a fine packet (test `Rd` within
`κ md`, hidden derivatives of one sign and size at least `B / κ`) whose base points are close
enough that moving one costs at most `e₁ ≤ min (B / (2κ)) (κ md)` for `Rd` and its hidden
derivative, and at most `md` for the old test `Ro` (hidden derivative at most `κ B` at the second
incidence, hidden curvature at most `κ B² / mo`, `md ≤ mo`): the old test differs by at most
`(1 + 6 κ³ + 18 κ⁵) md`. -/
theorem signal_oscillation {Rd Ro : Poly} (hRd : Rd.totalDegree ≤ 2) (hRo : Ro.totalDegree ≤ 2)
    {zx zy : Base} {wx wy κ B md mo e₁ : ℝ} (hκ : 1 ≤ κ) (hB : 0 < B) (hmd : 0 < md)
    (hmdo : md ≤ mo)
    (hRx : |eval ![zx 0, zx 1, zx 2, wx] Rd| ≤ κ * md)
    (hRy : |eval ![zy 0, zy 1, zy 2, wy] Rd| ≤ κ * md)
    (hDx : B / κ ≤ |eval ![zx 0, zx 1, zx 2, wx] (pderiv 3 Rd)|)
    (hDy : B / κ ≤ |eval ![zy 0, zy 1, zy 2, wy] (pderiv 3 Rd)|)
    (hsame : 0 < eval ![zx 0, zx 1, zx 2, wx] (pderiv 3 Rd) *
      eval ![zy 0, zy 1, zy 2, wy] (pderiv 3 Rd))
    (hmoveR : |eval ![zy 0, zy 1, zy 2, wx] Rd - eval ![zx 0, zx 1, zx 2, wx] Rd| ≤ e₁)
    (hmoveD : |eval ![zy 0, zy 1, zy 2, wx] (pderiv 3 Rd) -
      eval ![zx 0, zx 1, zx 2, wx] (pderiv 3 Rd)| ≤ e₁)
    (he₁B : e₁ ≤ B / (2 * κ)) (he₁m : e₁ ≤ κ * md)
    (hmoveO : |eval ![zx 0, zx 1, zx 2, wx] Ro - eval ![zy 0, zy 1, zy 2, wx] Ro| ≤ md)
    (hOD : |eval ![zy 0, zy 1, zy 2, wy] (pderiv 3 Ro)| ≤ κ * B)
    (hOC : |eval ![zy 0, zy 1, zy 2, wy] (pderiv 3 (pderiv 3 Ro))| ≤ κ * B ^ 2 / mo) :
    |eval ![zx 0, zx 1, zx 2, wx] Ro - eval ![zy 0, zy 1, zy 2, wy] Ro| ≤
      (1 + 6 * κ ^ 3 + 18 * κ ^ 5) * md := by
  have hκ0 : 0 < κ := by linarith
  have hmo : 0 < mo := hmd.trans_le hmdo
  -- hidden closeness
  have hBk : e₁ < B / κ := by
    calc e₁ ≤ B / (2 * κ) := he₁B
      _ < B / κ := by
          apply div_lt_div_of_pos_left hB hκ0; linarith
  have hclose := hidden_close hRd hRx hRy hDx hDy hsame hmoveR hmoveD hBk
  have hgap : B / (2 * κ) ≤ B / κ - e₁ := by
    have : B / κ - B / (2 * κ) = B / (2 * κ) := by field_simp; ring
    linarith
  have hgap0 : 0 < B / (2 * κ) := by positivity
  have hdw : |wx - wy| ≤ 6 * κ ^ 2 * md / B := by
    have h1 : |wx - wy| * (B / (2 * κ)) ≤ 3 * κ * md := by
      calc |wx - wy| * (B / (2 * κ)) ≤ |wx - wy| * (B / κ - e₁) :=
            mul_le_mul_of_nonneg_left hgap (abs_nonneg _)
        _ ≤ 2 * (κ * md) + e₁ := hclose
        _ ≤ 3 * κ * md := by linarith
    rw [le_div_iff₀ hB]
    have := (le_div_iff₀ hgap0).mpr h1
    calc |wx - wy| * B = (|wx - wy| * (B / (2 * κ))) * (2 * κ) := by field_simp
      _ ≤ (3 * κ * md) * (2 * κ) := by gcongr
      _ = 6 * κ ^ 2 * md := by ring
  -- the old test along the hidden direction at the second base point
  have hSeq := native_equation Ro hRo 0
  have hSd := native_derivative Ro hRo
  set a := nativeA Ro
  set b := eval (fun i => zy i) (nativeB Ro)
  set c := eval (fun i => zy i) (nativeC Ro 0)
  have hfx : eval ![zy 0, zy 1, zy 2, wx] Ro = a * wx ^ 2 + b * wx + c := by
    have := hSeq zy wx; simp only [map_zero, sub_zero] at this; exact this
  have hfy : eval ![zy 0, zy 1, zy 2, wy] Ro = a * wy ^ 2 + b * wy + c := by
    have := hSeq zy wy; simp only [map_zero, sub_zero] at this; exact this
  have hdy : eval ![zy 0, zy 1, zy 2, wy] (pderiv 3 Ro) = 2 * a * wy + b := hSd zy wy
  have hcurv : |a| ≤ κ * B ^ 2 / (2 * mo) := by
    have h2 : eval ![zy 0, zy 1, zy 2, wy] (pderiv 3 (pderiv 3 Ro)) = 2 * a := by
      rw [Submission.Obl.k4_quadratic_atlas_normalization.second_pderiv_eq_curvature Ro hRo 3,
        eval_C]
      simp only [a, nativeA]; ring
    rw [h2, abs_mul, abs_two] at hOC
    have hOC' := (le_div_iff₀ hmo).mp hOC
    rw [le_div_iff₀ (by positivity)]
    calc |a| * (2 * mo) = 2 * |a| * mo := by ring
      _ ≤ κ * B ^ 2 := hOC'
  have hchange := quadratic_change_le (a := a) (b := b) (c := c) (w₁ := wx) (w₂ := wy)
  rw [← hfx, ← hfy, ← hdy] at hchange
  have hstep : |wx - wy| * (|eval ![zy 0, zy 1, zy 2, wy] (pderiv 3 Ro)| + |a| * |wx - wy|) ≤
      (6 * κ ^ 3 + 18 * κ ^ 5) * md := by
    have hdw0 : 0 ≤ |wx - wy| := abs_nonneg _
    calc |wx - wy| * (|eval ![zy 0, zy 1, zy 2, wy] (pderiv 3 Ro)| + |a| * |wx - wy|)
        ≤ (6 * κ ^ 2 * md / B) * (κ * B + (κ * B ^ 2 / (2 * mo)) * (6 * κ ^ 2 * md / B)) := by
          gcongr
      _ = 6 * κ ^ 3 * md + 18 * κ ^ 5 * md * (md / mo) := by field_simp; ring
      _ ≤ 6 * κ ^ 3 * md + 18 * κ ^ 5 * md * 1 := by
          gcongr
          exact (div_le_one hmo).mpr hmdo
      _ = (6 * κ ^ 3 + 18 * κ ^ 5) * md := by ring
  calc |eval ![zx 0, zx 1, zx 2, wx] Ro - eval ![zy 0, zy 1, zy 2, wy] Ro|
      ≤ |eval ![zx 0, zx 1, zx 2, wx] Ro - eval ![zy 0, zy 1, zy 2, wx] Ro| +
        |eval ![zy 0, zy 1, zy 2, wx] Ro - eval ![zy 0, zy 1, zy 2, wy] Ro| := abs_sub_le _ _ _
    _ ≤ md + (6 * κ ^ 3 + 18 * κ ^ 5) * md := add_le_add hmoveO (hchange.trans hstep)
    _ = (1 + 6 * κ ^ 3 + 18 * κ ^ 5) * md := by ring

/-- The coefficient norm of a quadratic test with coefficients at most `Cc`. -/
lemma coeffL1_le_of_quadratic {R : Poly} (hR : R.totalDegree ≤ 2) {Cc : ℝ} (hC : 0 ≤ Cc)
    (hc : ∀ e, |R.coeff e| ≤ Cc) : Submission.Lib.K4ChartLifting.coeffL1 R ≤ 81 * Cc := by
  have h := Submission.Lib.K4ScalarCoreTools.Simulation.CoefficientMass.coefficientMass_le_of_coeff_bound R hR hC hc
  have heq : Submission.Lib.K4ChartLifting.coeffL1 R = Submission.Lib.K4ScalarCoreTools.Simulation.CoefficientMass.coefficientMass R := rfl
  rw [heq]
  calc Submission.Lib.K4ScalarCoreTools.Simulation.CoefficientMass.coefficientMass R ≤ (((2 + 1) ^ 4 : ℕ) : ℝ) * Cc := h
    _ = 81 * Cc := by norm_num

/-- Moving the base point of a quadratic test by `δ` changes the test, and its hidden derivative,
by at most `162 Cc (1 + ρ)² δ`. -/
lemma quadratic_move_le {R : Poly} (hR : R.totalDegree ≤ 2) {Cc ρ δ : ℝ} (hC : 0 ≤ Cc)
    (hc : ∀ e, |R.coeff e| ≤ Cc) (hρ : 0 ≤ ρ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    {x y : Fin 4 → ℝ} (hy : ∀ i, |y i| ≤ ρ) (hxy : ∀ i, |x i - y i| ≤ δ) :
    |eval x R - eval y R| ≤ 162 * Cc * (1 + ρ) ^ 2 * δ ∧
      |eval x (pderiv 3 R) - eval y (pderiv 3 R)| ≤ 162 * Cc * (1 + ρ) ^ 2 * δ := by
  have hL := coeffL1_le_of_quadratic hR hC hc
  have h1 : (1 : ℝ) ≤ 1 + ρ := by linarith
  have hpow : ∀ k : ℕ, k ≤ 2 → (1 + ρ) ^ k ≤ (1 + ρ) ^ 2 := fun k hk =>
    pow_le_pow_right₀ h1 hk
  constructor
  · have h := Submission.Lib.K4ContactTransfer.abs_eval_sub_le R x y hρ hy hδ0 hδ1 hxy
    calc |eval x R - eval y R| ≤ Submission.Lib.K4ChartLifting.coeffL1 R * (1 + ρ) ^ R.totalDegree * δ := h
      _ ≤ (81 * Cc) * (1 + ρ) ^ 2 * δ := by
          apply mul_le_mul_of_nonneg_right _ hδ0
          exact mul_le_mul hL (hpow _ hR) (by positivity) (by positivity)
      _ ≤ 162 * Cc * (1 + ρ) ^ 2 * δ := by
          have : 0 ≤ Cc * (1 + ρ) ^ 2 * δ := by positivity
          nlinarith
  · have hdeg : (pderiv (3 : Fin 4) R).totalDegree ≤ 2 :=
      (Submission.Obl.k4_quadratic_slope_volume.totalDegree_pderiv_le R 3).trans (by omega)
    have hLd : Submission.Lib.K4ChartLifting.coeffL1 (pderiv (3 : Fin 4) R) ≤ 162 * Cc := by
      have := Submission.Lib.K4QuadraticSheetCore.coeffL1_pderiv_le R (3 : Fin 4)
      have hdR : (R.totalDegree : ℝ) ≤ 2 := by exact_mod_cast hR
      calc Submission.Lib.K4ChartLifting.coeffL1 (pderiv (3 : Fin 4) R)
          ≤ R.totalDegree * Submission.Lib.K4ChartLifting.coeffL1 R := this
        _ ≤ 2 * (81 * Cc) := mul_le_mul hdR hL (Submission.Lib.K4ChartLifting.coeffL1_nonneg _)
            (by norm_num)
        _ = 162 * Cc := by ring
    have h := Submission.Lib.K4ContactTransfer.abs_eval_sub_le (pderiv 3 R) x y hρ hy hδ0 hδ1 hxy
    calc |eval x (pderiv 3 R) - eval y (pderiv 3 R)|
        ≤ Submission.Lib.K4ChartLifting.coeffL1 (pderiv 3 R) *
            (1 + ρ) ^ (pderiv (3 : Fin 4) R).totalDegree * δ := h
      _ ≤ (162 * Cc) * (1 + ρ) ^ 2 * δ := by
          apply mul_le_mul_of_nonneg_right _ hδ0
          exact mul_le_mul hLd (hpow _ hdeg) (by positivity) (by positivity)

/-- **Entry oscillation of the old test, at two incidences.** -/
theorem entry_oscillation {Rd Ro : Poly} (hRd : Rd.totalDegree ≤ 2) (hRo : Ro.totalDegree ≤ 2)
    {κ B md mo Cd Co ρ δb : ℝ} (hκ : 1 ≤ κ) (hB : 0 < B) (hmd : 0 < md) (hmdo : md ≤ mo)
    {x y : Event}
    (hxR : |eval (graphPoint x.1 x.2) Rd| ≤ κ * md) (hyR : |eval (graphPoint y.1 y.2) Rd| ≤ κ * md)
    (hxD : B / κ ≤ |eval (graphPoint x.1 x.2) (pderiv 3 Rd)|)
    (hyD : B / κ ≤ |eval (graphPoint y.1 y.2) (pderiv 3 Rd)|)
    (hsame : 0 < eval (graphPoint x.1 x.2) (pderiv 3 Rd) * eval (graphPoint y.1 y.2) (pderiv 3 Rd))
    (hCd : 0 ≤ Cd) (hcd : ∀ e, |Rd.coeff e| ≤ Cd) (hCo : 0 ≤ Co) (hco : ∀ e, |Ro.coeff e| ≤ Co)
    (hρ : 0 ≤ ρ) (hyb : ∀ i, |graphPoint y.1 y.2 i| ≤ ρ) (hxw : |graphPoint x.1 x.2 3| ≤ ρ)
    (hδb : 0 ≤ δb) (hδb1 : δb ≤ 1)
    (hclose : ∀ i : Fin 3, |graphPoint x.1 x.2 i.castSucc - graphPoint y.1 y.2 i.castSucc| ≤ δb)
    (hsmall1 : 162 * Cd * (1 + ρ) ^ 2 * δb ≤ B / (2 * κ))
    (hsmall2 : 162 * Cd * (1 + ρ) ^ 2 * δb ≤ κ * md)
    (hsmall3 : 162 * Co * (1 + ρ) ^ 2 * δb ≤ md)
    (hOD : |eval (graphPoint y.1 y.2) (pderiv 3 Ro)| ≤ κ * B)
    (hOC : |eval (graphPoint y.1 y.2) (pderiv 3 (pderiv 3 Ro))| ≤ κ * B ^ 2 / mo) :
    |eval (graphPoint x.1 x.2) Ro - eval (graphPoint y.1 y.2) Ro| ≤
      (1 + 6 * κ ^ 3 + 18 * κ ^ 5) * md := by
  set zx : Base := WithLp.toLp 2 (fun i : Fin 3 => graphPoint x.1 x.2 i.castSucc)
  set zy : Base := WithLp.toLp 2 (fun i : Fin 3 => graphPoint y.1 y.2 i.castSucc)
  set wx := graphPoint x.1 x.2 3
  set wy := graphPoint y.1 y.2 3
  have hgx : (![zx 0, zx 1, zx 2, wx] : Fin 4 → ℝ) = graphPoint x.1 x.2 := by
    funext i; fin_cases i <;> rfl
  have hgy : (![zy 0, zy 1, zy 2, wy] : Fin 4 → ℝ) = graphPoint y.1 y.2 := by
    funext i; fin_cases i <;> rfl
  -- the moved point `(zy, wx)` is bounded and `δb`-close to `x`
  have hmovedb : ∀ i, |(![zy 0, zy 1, zy 2, wx] : Fin 4 → ℝ) i| ≤ ρ := by
    intro i
    fin_cases i
    · exact hyb 0
    · exact hyb 1
    · exact hyb 2
    · exact hxw
  have hclose' : ∀ i, |(![zx 0, zx 1, zx 2, wx] : Fin 4 → ℝ) i -
      (![zy 0, zy 1, zy 2, wx] : Fin 4 → ℝ) i| ≤ δb := by
    intro i
    fin_cases i
    · exact hclose 0
    · exact hclose 1
    · exact hclose 2
    · simp; exact hδb
  obtain ⟨hmR, hmD⟩ := quadratic_move_le hRd hCd hcd hρ hδb hδb1 hmovedb hclose'
  obtain ⟨hmO, -⟩ := quadratic_move_le hRo hCo hco hρ hδb hδb1 hmovedb hclose'
  have hxR' : |eval ![zx 0, zx 1, zx 2, wx] Rd| ≤ κ * md := by rw [hgx]; exact hxR
  have hyR' : |eval ![zy 0, zy 1, zy 2, wy] Rd| ≤ κ * md := by rw [hgy]; exact hyR
  have hxD' : B / κ ≤ |eval ![zx 0, zx 1, zx 2, wx] (pderiv 3 Rd)| := by rw [hgx]; exact hxD
  have hyD' : B / κ ≤ |eval ![zy 0, zy 1, zy 2, wy] (pderiv 3 Rd)| := by rw [hgy]; exact hyD
  have hsame' : 0 < eval ![zx 0, zx 1, zx 2, wx] (pderiv 3 Rd) *
      eval ![zy 0, zy 1, zy 2, wy] (pderiv 3 Rd) := by rw [hgx, hgy]; exact hsame
  have hOD' : |eval ![zy 0, zy 1, zy 2, wy] (pderiv 3 Ro)| ≤ κ * B := by rw [hgy]; exact hOD
  have hOC' : |eval ![zy 0, zy 1, zy 2, wy] (pderiv 3 (pderiv 3 Ro))| ≤ κ * B ^ 2 / mo := by
    rw [hgy]; exact hOC
  have hmR' : |eval ![zy 0, zy 1, zy 2, wx] Rd - eval ![zx 0, zx 1, zx 2, wx] Rd| ≤
      162 * Cd * (1 + ρ) ^ 2 * δb := by rw [abs_sub_comm]; exact hmR
  have hmD' : |eval ![zy 0, zy 1, zy 2, wx] (pderiv 3 Rd) -
      eval ![zx 0, zx 1, zx 2, wx] (pderiv 3 Rd)| ≤ 162 * Cd * (1 + ρ) ^ 2 * δb := by
    rw [abs_sub_comm]; exact hmD
  have hmO' : |eval ![zx 0, zx 1, zx 2, wx] Ro - eval ![zy 0, zy 1, zy 2, wx] Ro| ≤ md :=
    hmO.trans hsmall3
  have hfinal := signal_oscillation hRd hRo hκ hB hmd hmdo hxR' hyR' hxD' hyD' hsame' hmR' hmD'
    hsmall1 hsmall2 hmO' hOD' hOC'
  rw [hgx, hgy] at hfinal
  exact hfinal

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.Support.Analytic
