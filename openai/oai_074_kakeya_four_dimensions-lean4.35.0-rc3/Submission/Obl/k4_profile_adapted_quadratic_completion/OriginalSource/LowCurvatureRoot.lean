/- Adapted from this LOT tree, o289, branch x1048, commit d19f4f04.
Source: Submission/Obl/k4_profile_adapted_potential_completion/Quadratic/LowCurvatureRoot.lean.
Concrete original-law construction; earlier same-tree provenance retained below. -/
/- Adapted from this LOT tree, o283, branch x1015, commit 2dc55c9aa24de2b53dd248fb781998584b975e84.
   Source: Submission/Obl/k4_quadratic_original_reference_completion/LowCurvatureRoot.lean.
   Concrete original-law construction; no completion end theorem is used. -/
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.NativeDiscriminant
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.HighCurvatureResidual
import Submission.Obl.k4_stable_native_signal_oscillation.RootCorrection

/-! Actual low-curvature root correction in the unchanged original hidden unit. -/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set MvPolynomial
open Submission.Obl.k4_quadratic_atlas_normalization
open Submission.Obl.k4_stable_native_signal_oscillation

noncomputable section

/-- Rationalized nearest-root correction; the base coordinates are unchanged. -/
def nativeRootPoint (Q : Poly) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  Function.update x 3 (x 3 + rootStep (eval x Q) (eval x (pderiv 3 Q)) (curvature Q 3))

theorem measurable_nativeRootPoint (Q : Poly) : Measurable (nativeRootPoint Q) := by
  let e := (PiLp.homeomorph 2 (fun _ : Fin 4 => ℝ)).toMeasurableEquiv
  have heq : nativeRootPoint Q = e ∘ rootLift Q ∘ e.symm := rfl
  rw [heq]
  exact e.measurable.comp ((measurable_rootLift Q).comp e.symm.measurable)

theorem nativeRootPoint_base (Q : Poly) (x : Fin 4 → ℝ) :
    nativeRootPoint Q x ∘ Fin.castSucc = x ∘ Fin.castSucc := by
  funext j
  fin_cases j <;> rfl

/-- Genuine counted native values with low curvature have a simple exact
root at distance at most two kappa-squared native thicknesses. -/
theorem native_root_correction (Q : Poly) (hQ : Q.totalDegree ≤ 2) (x : Fin 4 → ℝ)
    {B κ δ : ℝ} (hB : 0 < B) (hκ : 0 < κ) (hδ : 0 < δ)
    (hval : |eval x Q| ≤ κ * δ)
    (hfirst : B / κ ≤ |eval x (pderiv 3 Q)|)
    (hsmall : |curvature Q 3| ≤ B ^ 2 / (8 * κ ^ 3 * δ)) :
    eval (nativeRootPoint Q x) Q = 0 ∧
      eval (nativeRootPoint Q x) (pderiv 3 Q) ≠ 0 ∧
      |B * x 3 - B * nativeRootPoint Q x 3| ≤ 2 * κ ^ 2 * δ := by
  have hder0 : eval x (pderiv 3 Q) ≠ 0 := abs_pos.mp ((div_pos hB hκ).trans_le hfirst)
  have hdisc := nativeDiscriminant_floor Q hQ x hB hκ hδ hval hfirst hsmall
  rw [nativeDiscriminant_eval Q hQ B x] at hdisc
  have hdisc' := (le_div_iff₀ (sq_pos_of_pos hB)).mp hdisc
  have hD : 0 < (eval x (pderiv 3 Q)) ^ 2 - 2 * curvature Q 3 * eval x Q :=
    (by positivity : 0 < (1 / (2 * κ ^ 2)) * B ^ 2).trans_le hdisc'
  obtain ⟨hroot,hsimple,hdist⟩ := rootStep_spec hder0 hD
  refine ⟨(quadratic_coordinate_taylor Q hQ x 3 _).trans hroot,?_,?_⟩
  · change eval (Function.update x 3 (x 3 + rootStep _ _ _)) (pderiv 3 Q) ≠ 0
    rw [quadratic_coordinate_derivative Q hQ]
    exact hsimple
  · have hdist' : |rootStep (eval x Q) (eval x (pderiv 3 Q)) (curvature Q 3)| ≤
        2 * κ ^ 2 * δ / B := by
      calc
        _ ≤ 2 * |eval x Q| / |eval x (pderiv 3 Q)| := hdist
        _ ≤ (2 * (κ * δ)) / (B / κ) :=
          div_le_div₀ (by positivity) (by gcongr) (div_pos hB hκ) hfirst
        _ = _ := by field_simp
    simp only [nativeRootPoint,Function.update_self]
    rw [show B * x 3 - B * (x 3 + rootStep (eval x Q) (eval x (pderiv 3 Q))
      (curvature Q 3)) = -B * rootStep (eval x Q) (eval x (pderiv 3 Q))
        (curvature Q 3) by ring,abs_mul,abs_neg,abs_of_pos hB]
    exact (mul_le_mul_of_nonneg_left hdist' hB.le).trans_eq (by field_simp)

/-- Exact-root replacement changes the old signal by native error. This
claim is made only at actual native test points, with its derivative floor. -/
theorem native_root_signal_error (Q F : Poly) (hQ : Q.totalDegree ≤ 2)
    (hF : F.totalDegree ≤ 2) (x : Fin 4 → ℝ) {B κ K δ δold : ℝ}
    (hB : 0 < B) (hκ : 0 < κ) (hK : 0 ≤ K) (hδ : 0 < δ) (hδold : 0 < δold)
    (hval : |eval x Q| ≤ κ * δ)
    (hfirst : B / κ ≤ |eval x (pderiv 3 Q)|)
    (hsmall : |curvature Q 3| ≤ B ^ 2 / (8 * κ ^ 3 * δ))
    (hfirstF : |eval x (pderiv 3 F)| ≤ K * B)
    (hsecondF : |eval x (pderiv 3 (pderiv 3 F))| ≤ K * B ^ 2 / δold)
    (hgap : 2 * κ ^ 2 * δ ≤ δold) :
    |eval x F - eval (nativeRootPoint Q x) F| ≤ 4 * K * κ ^ 2 * δ := by
  have hroot := native_root_correction Q hQ x hB hκ hδ hval hfirst hsmall
  have hdist : |x 3 - nativeRootPoint Q x 3| ≤ (2 * κ ^ 2 * δ) / B := by
    rw [← mul_sub,abs_mul,abs_of_pos hB] at hroot
    exact (le_div_iff₀ hB).mpr (by simpa only [mul_comm] using hroot.2.2)
  have hh := Submission.Lib.K4PotentialGroupSources.HiddenError.coordinate_difference_bound F hF x
    hdist hfirstF hsecondF
  have heq : Function.update x 3 (nativeRootPoint Q x 3) = nativeRootPoint Q x := by
    simp [nativeRootPoint]
  rw [heq] at hh
  apply hh.trans
  have hr : 2 * κ ^ 2 * δ / δold ≤ 1 := (div_le_one hδold).mpr hgap
  have heq' : K * B * (2 * κ ^ 2 * δ / B) +
      (K * B ^ 2 / δold) * (2 * κ ^ 2 * δ / B) ^ 2 / 2 =
      K * (2 * κ ^ 2 * δ) + K * (2 * κ ^ 2 * δ) * (2 * κ ^ 2 * δ / δold) / 2 := by
    field_simp
  rw [heq']
  have hp : 0 ≤ K * (2 * κ ^ 2 * δ) := by positivity
  have hm := mul_le_mul_of_nonneg_left hr hp
  nlinarith only [hp,hm]

section Actual

variable {W m Mp Dp : ℕ} {p : OriginalPath W} {Nk L κ₁ δ₀ σp : ℝ}
    {ω : Fin W → ℝ} {ν : Fin W → Measure Trajectory}
    {E : Fin W → Set Incidence} {B : Fin W → ℝ} {f : ℝ → ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 Nk L ω ν E B f κ₁ m s δ₀ Mp Dp σp)
    {a : AtlasData p} {Ξ : ℝ} {Mf Df : ℕ} {α e : ℝ}
    {H : Fin W → Set Incidence}
    (ha : a.Valid Nk L ω ν E B m s Ξ Mf Df 2 α e H)

include hp ha in
/-- On actual counted intersections the old own-intercept fit transfers to
a measurable exact native root. The native thickness loss stays explicit. -/
theorem actual_low_curvature_root_own_fit (hNk : 0 < Nk)
    (v : Fin a.n) (b : Fin p.C) (hw : p.world (a.original v) = p.world b)
    (hB : 0 < B (p.world b)) (z : Incidence)
    (hzv : z ∈ a.counted v) (hzb : z ∈ p.counted b)
    (hsmall : |curvature (p.test b) 3| ≤
      B (p.world b) ^ 2 / (8 * p.κ ^ 3 * delta Nk (p.r (p.lev b))))
    (hgap : 2 * p.κ ^ 2 * delta Nk (p.r (p.lev b)) ≤ delta Nk (p.r a.level)) :
    let F := residualTest (p.test (a.original v)) (a.potential v) 0
    let x := nativeRootPoint (p.test b) (point z.1 z.2)
    eval x (p.test b) = 0 ∧ eval x (pderiv 3 (p.test b)) ≠ 0 ∧
      |eval x F - a.ownIntercept v z.1| ≤
        4 * Nk ^ α * p.κ ^ 2 * delta Nk (p.r (p.lev b)) +
          Nk ^ α * delta Nk (p.r a.level + e *
            (Real.log ((2 : ℝ) ^ p.T a.level) / Real.log Nk)) := by
  dsimp only
  let F := residualTest (p.test (a.original v)) (a.potential v) 0
  have hv := ha.2.2.2.2.2.2.2.2.1 v
  have hvs := hv.2.1.2.2.2.2.2.2.2.2.2.2.1 z hzv
  have hf := (hv.2.1.2.2.2.2.2.2.2.2.2.1 z.1 hvs.2.1).2.2 z.2 hvs.2.2.1
  have hbs := hp.counted_support b z hzb
  have hq := ((hp.chart b).2.2.2.2.2.2.2.2.2.1 z.1 hbs.2.1).2.2 z.2 hbs.2.2.1
  have hfirstF : |eval (point z.1 z.2) (pderiv 3 F)| ≤ Nk ^ α * B (p.world b) := by
    simpa only [F,residualTest,Submission.Lib.K4ContactNormalization.pderiv_baseCalibratedTest,hw] using hf.2.2.1
  have hsecondF : |eval (point z.1 z.2) (pderiv 3 (pderiv 3 F))| ≤
      Nk ^ α * B (p.world b) ^ 2 / delta Nk (p.r a.level) := by
    simpa only [F,residualTest,Submission.Lib.K4ContactNormalization.pderiv_baseCalibratedTest,hw] using hf.2.2.2
  have hF := residualTest_degree hv.2.1.2.2.2.2.1 hv.2.2.2.2.2.2.1 0
  have hκ : 0 < p.κ := zero_lt_one.trans_le hp.one_le_slack
  have hδ : 0 < delta Nk (p.r (p.lev b)) := Submission.Lib.K4XInterface.gδ_pos _ _
  have hδold : 0 < delta Nk (p.r a.level) := Submission.Lib.K4XInterface.gδ_pos _ _
  have hroot := native_root_correction (p.test b) (hp.chart b).2.2.2.2.1
    (point z.1 z.2) hB hκ hδ hq.2.1 hbs.2.2.2 hsmall
  have herr := native_root_signal_error (p.test b) F (hp.chart b).2.2.2.2.1 hF
    (point z.1 z.2) hB hκ (Real.rpow_nonneg hNk.le _) hδ hδold hq.2.1 hbs.2.2.2
    hsmall hfirstF hsecondF hgap
  have hfit := ha.quadratic_own_fit v z.1 hvs.2.1 z.2 hvs.2.2.1
  have hfit' : |eval (point z.1 z.2) F - a.ownIntercept v z.1| ≤
      Nk ^ α * delta Nk (p.r a.level + e *
        (Real.log ((2 : ℝ) ^ p.T a.level) / Real.log Nk)) := by
    simpa only [F,eval_residualTest,sub_zero,Function.comp_def] using hfit
  refine ⟨hroot.1,hroot.2.1,?_⟩
  exact (abs_sub_le _ (eval (point z.1 z.2) F) _).trans
    (add_le_add (by simpa only [abs_sub_comm] using herr) hfit')

end Actual

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
