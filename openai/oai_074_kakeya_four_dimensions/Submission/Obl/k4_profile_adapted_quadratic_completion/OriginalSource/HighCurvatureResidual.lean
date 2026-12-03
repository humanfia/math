/- Adapted from this LOT tree, o289, branch x1048, commit d19f4f04.
Source: Submission/Obl/k4_profile_adapted_potential_completion/Quadratic/HighCurvatureResidual.lean.
Concrete original-law construction; earlier same-tree provenance retained below. -/
/- Adapted from this LOT tree, o283, branch x1015, commit 2dc55c9aa24de2b53dd248fb781998584b975e84.
   Source: Submission/Obl/k4_quadratic_original_reference_completion/HighCurvatureResidual.lean.
   Concrete original-law construction; no completion end theorem is used. -/
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.QuadraticRows
import Submission.Obl.k4_stable_native_signal_oscillation.BasePolynomials
import Submission.Lib.K4PotentialGroupSources.HiddenError

/-! Actual replacement by the affine critical center in high native curvature. -/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set MvPolynomial
open Submission.Obl.k4_quadratic_atlas_normalization
open Submission.Obl.k4_stable_native_signal_oscillation

noncomputable section

/-- High native curvature bounds the distance to the true affine critical
center in the original hidden unit. No root of the native quadratic is
assumed to exist. -/
theorem native_center_distance (Q : Poly) (x : Fin 4 → ℝ)
    {κ B A δ : ℝ} (hκ : 0 ≤ κ) (hB : 0 < B) (hA : 0 < A) (hδ : 0 < δ)
    (hcurv : B ^ 2 / (A * δ) ≤ |curvature Q 3|)
    (hfirst : |eval x (pderiv 3 Q)| ≤ κ * B) :
    |B * x 3 - B * hiddenCenter Q x 3| ≤ κ * A * δ := by
  have hcurv0 : 0 < |curvature Q 3| :=
    (div_pos (sq_pos_of_pos hB) (mul_pos hA hδ)).trans_le hcurv
  have hdist : |x 3 - hiddenCenter Q x 3| ≤ κ * A * δ / B := by
    calc
      _ = |eval x (pderiv 3 Q)| / |curvature Q 3| := by
        simp only [hiddenCenter,sub_sub_cancel,abs_div]
      _ ≤ (κ * B) / (B ^ 2 / (A * δ)) :=
        div_le_div₀ (mul_nonneg hκ hB.le) hfirst (by positivity) hcurv
      _ = _ := by field_simp
  rw [← mul_sub,abs_mul,abs_of_pos hB]
  exact (mul_le_mul_of_nonneg_left hdist hB.le).trans_eq (by field_simp)

/-- Native-center replacement preserves a quadratic signal to native
thickness scale when its hidden derivatives are controlled at a coarser
original scale. This is an error estimate, not an exact-sheet assertion. -/
theorem native_center_signal_error (Q F : Poly) (hF : F.totalDegree ≤ 2)
    (x : Fin 4 → ℝ) {κ K B A δ δold : ℝ}
    (hκ : 0 ≤ κ) (hK : 0 ≤ K) (hB : 0 < B) (hA : 0 < A) (hδ : 0 < δ)
    (hδold : 0 < δold) (hcurv : B ^ 2 / (A * δ) ≤ |curvature Q 3|)
    (hfirstQ : |eval x (pderiv 3 Q)| ≤ κ * B)
    (hfirstF : |eval x (pderiv 3 F)| ≤ K * B)
    (hsecondF : |eval x (pderiv 3 (pderiv 3 F))| ≤ K * B ^ 2 / δold)
    (hsmall : κ * A * δ ≤ δold) :
    |eval x F - eval (Function.update x 3 (hiddenCenter Q x 3)) F| ≤
      2 * K * κ * A * δ := by
  have hdist := native_center_distance Q x hκ hB hA hδ hcurv hfirstQ
  have hh := Submission.Lib.K4PotentialGroupSources.HiddenError.coordinate_difference_bound F hF x
    (d := κ * A * δ / B) (by
      have hh := hdist
      rw [← mul_sub,abs_mul,abs_of_pos hB] at hh
      exact (le_div_iff₀ hB).mpr (by simpa only [mul_comm] using hh))
    hfirstF hsecondF
  have hmain : K * B * (κ * A * δ / B) +
      (K * B ^ 2 / δold) * (κ * A * δ / B) ^ 2 / 2 ≤ 2 * K * κ * A * δ := by
    have hr : κ * A * δ / δold ≤ 1 := (div_le_one hδold).mpr hsmall
    have heq : K * B * (κ * A * δ / B) +
        (K * B ^ 2 / δold) * (κ * A * δ / B) ^ 2 / 2 =
        K * (κ * A * δ) + K * (κ * A * δ) * (κ * A * δ / δold) / 2 := by
      field_simp
    rw [heq]
    have hp : 0 ≤ K * (κ * A * δ) := by positivity
    have hm := mul_le_mul_of_nonneg_left hr hp
    nlinarith only [hp,hm]
  exact hh.trans hmain

/-- The critical-center signal is a genuine quadratic BASE polynomial. -/
def centeredResidual (Q F : Poly) : MvPolynomial (Fin 3) ℝ := centerSignal Q F

theorem centeredResidual_degree (Q F : Poly) (hQ : Q.totalDegree ≤ 2)
    (hF : F.totalDegree ≤ 2) : (centeredResidual Q F).totalDegree ≤ 2 :=
  (centerSignal_degree Q F hQ).trans hF

theorem eval_centeredResidual (Q F : Poly) (hQ : Q.totalDegree ≤ 2)
    (hcurv : curvature Q 3 ≠ 0) (x : Fin 4 → ℝ) :
    eval (x ∘ Fin.castSucc) (centeredResidual Q F) =
      eval (Function.update x 3 (hiddenCenter Q x 3)) F := by
  have hx : Fin.snoc (x ∘ Fin.castSucc) (x 3) = x := by
    ext j
    fin_cases j <;> rfl
  rw [centeredResidual,eval_centerSignal,eval_centerPoly Q hQ hcurv _ (x 3),hx]
  apply congrArg (fun z => eval z F)
  ext j
  fin_cases j <;> rfl

section Actual

variable {W m Mp Dp : ℕ} {p : OriginalPath W} {Nk L κ₁ δ₀ σp : ℝ}
    {ω : Fin W → ℝ} {ν : Fin W → Measure Trajectory}
    {E : Fin W → Set Incidence} {B : Fin W → ℝ} {f : ℝ → ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 Nk L ω ν E B f κ₁ m s δ₀ Mp Dp σp)
    {a : AtlasData p} {Ξ : ℝ} {Mf Df : ℕ} {α e : ℝ}
    {H : Fin W → Set Incidence}
    (ha : a.Valid Nk L ω ν E B m s Ξ Mf Df 2 α e H)

include hp ha in
/-- This uses the TWO actual charts on the actual assignments. High native
curvature replaces the old residual by a BASE QUADRATIC at native error,
with the original clocks and hidden scale unchanged. -/
theorem actual_high_curvature_center_error (hNk : 0 < Nk)
    (v : Fin a.n) (b : Fin p.C) (hw : p.world (a.original v) = p.world b)
    (hB : 0 < B (p.world b)) (l : Trajectory) (hva : l ∈ a.assigned v)
    (hlb : l ∈ p.assigned b) (t : ℝ)
    (hti : t ∈ Icc ((p.bin (a.original v) : ℝ) / (2 : ℝ) ^ p.T a.level)
      (((p.bin (a.original v) : ℝ)+1) / (2 : ℝ) ^ p.T a.level))
    (htb : t ∈ Icc ((p.bin b : ℝ) / (2 : ℝ) ^ p.T (p.lev b))
      (((p.bin b : ℝ)+1) / (2 : ℝ) ^ p.T (p.lev b))) {A : ℝ} (hA : 0 < A)
    (hcurv : B (p.world b) ^ 2 / (A * delta Nk (p.r (p.lev b))) ≤
      |curvature (p.test b) 3|)
    (hsmall : p.κ * A * delta Nk (p.r (p.lev b)) ≤ delta Nk (p.r a.level)) :
    let F := residualTest (p.test (a.original v)) (a.potential v) 0
    |eval (point l t) F -
      eval (point l t ∘ Fin.castSucc) (centeredResidual (p.test b) F)| ≤
        2 * Nk ^ α * p.κ * A * delta Nk (p.r (p.lev b)) := by
  dsimp only
  let F := residualTest (p.test (a.original v)) (a.potential v) 0
  have hv := ha.2.2.2.2.2.2.2.2.1 v
  have hF : F.totalDegree ≤ 2 := residualTest_degree hv.2.1.2.2.2.2.1 hv.2.2.2.2.2.2.1 _
  have hc := hv.2.1
  have hf := (hc.2.2.2.2.2.2.2.2.2.1 l hva).2.2 t hti
  have hq := ((hp.chart b).2.2.2.2.2.2.2.2.2.1 l hlb).2.2 t htb
  have hfirstF : |eval (point l t) (pderiv 3 F)| ≤ Nk ^ α * B (p.world b) := by
    simpa only [F,residualTest,Submission.Lib.K4ContactNormalization.pderiv_baseCalibratedTest,hw] using hf.2.2.1
  have hsecondF : |eval (point l t) (pderiv 3 (pderiv 3 F))| ≤
      Nk ^ α * B (p.world b) ^ 2 / delta Nk (p.r a.level) := by
    simpa only [F,residualTest,Submission.Lib.K4ContactNormalization.pderiv_baseCalibratedTest,hw] using hf.2.2.2
  have hδ : 0 < delta Nk (p.r (p.lev b)) := by
    unfold delta Submission.Obl.k4_quadratic_finite_greedy_cover.δ
    positivity
  have hδold : 0 < delta Nk (p.r a.level) := by
    unfold delta Submission.Obl.k4_quadratic_finite_greedy_cover.δ
    positivity
  have hcurv0 : curvature (p.test b) 3 ≠ 0 := abs_pos.mp
    ((div_pos (sq_pos_of_pos hB) (mul_pos hA hδ)).trans_le hcurv)
  rw [eval_centeredResidual _ _ (hp.chart b).2.2.2.2.1 hcurv0]
  exact native_center_signal_error (p.test b) F hF (point l t)
    (zero_lt_one.trans_le hp.one_le_slack).le (Real.rpow_nonneg hNk.le _) hB hA hδ hδold
    hcurv hq.2.2.1 hfirstF hsecondF hsmall


include hp ha in
/-- In high native curvature the critical-center BASE QUADRATIC inherits
an actual whole-short-block fit to the line's unchanged own intercept. -/
theorem actual_high_curvature_center_own_fit (hNk : 0 < Nk)
    (v : Fin a.n) (b : Fin p.C) (hw : p.world (a.original v) = p.world b)
    (hB : 0 < B (p.world b)) (l : Trajectory) (hva : l ∈ a.assigned v)
    (hlb : l ∈ p.assigned b)
    (hI : Icc ((p.bin b : ℝ) / (2 : ℝ) ^ p.T (p.lev b))
      (((p.bin b : ℝ)+1) / (2 : ℝ) ^ p.T (p.lev b)) ⊆
      Icc ((p.bin (a.original v) : ℝ) / (2 : ℝ) ^ p.T a.level)
        (((p.bin (a.original v) : ℝ)+1) / (2 : ℝ) ^ p.T a.level))
    {A : ℝ} (hA : 0 < A)
    (hcurv : B (p.world b) ^ 2 / (A * delta Nk (p.r (p.lev b))) ≤
      |curvature (p.test b) 3|)
    (hsmall : p.κ * A * delta Nk (p.r (p.lev b)) ≤ delta Nk (p.r a.level)) :
    ∀ t ∈ Icc ((p.bin b : ℝ) / (2 : ℝ) ^ p.T (p.lev b))
      (((p.bin b : ℝ)+1) / (2 : ℝ) ^ p.T (p.lev b)),
    |eval (point l t ∘ Fin.castSucc)
      (centeredResidual (p.test b) (residualTest (p.test (a.original v)) (a.potential v) 0)) -
        a.ownIntercept v l| ≤
      2 * Nk ^ α * p.κ * A * delta Nk (p.r (p.lev b)) +
        Nk ^ α * delta Nk (p.r a.level + e *
          (Real.log ((2 : ℝ) ^ p.T a.level) / Real.log Nk)) := by
  intro t ht
  have herr := actual_high_curvature_center_error hp ha hNk v b hw hB l hva hlb t
    (hI ht) ht hA hcurv hsmall
  dsimp only at herr
  have hfit := ha.quadratic_own_fit v l hva t (hI ht)
  rw [eval_residualTest] at hfit
  have hfit' : |eval (point l t)
      (residualTest (p.test (a.original v)) (a.potential v) 0) - a.ownIntercept v l| ≤
      Nk ^ α * delta Nk (p.r a.level + e *
        (Real.log ((2 : ℝ) ^ p.T a.level) / Real.log Nk)) := by
    simpa only [eval_residualTest,sub_zero,Function.comp_def] using hfit
  exact (abs_sub_le _
    (eval (point l t) (residualTest (p.test (a.original v)) (a.potential v) 0)) _).trans
      (add_le_add (by simpa only [abs_sub_comm] using herr) hfit')

end Actual

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
