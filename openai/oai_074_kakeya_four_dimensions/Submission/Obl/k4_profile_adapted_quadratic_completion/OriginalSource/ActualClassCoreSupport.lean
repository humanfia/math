import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.ClassCoreSlab
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.NativeGraphBounds

/-! Literal source support for the class-cell slab estimate. Both the
nearby original root and its affine critical center manufacture their band
error and native graph derivative bounds from the actual original charts. -/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set Metric MvPolynomial
open Submission.Obl.k4_quadratic_atlas_normalization
open Submission.Lib.K4ScalarCoreTools.Finalization (interceptCenter interceptCenter_sub_bound)

set_option autoImplicit false
noncomputable section

section Actual

variable {W m Mp Dp : ℕ} {p : OriginalPath W} {N L κ₁ δ₀ σp : ℝ}
    {ω : Fin W → ℝ} {ν : Fin W → Measure Trajectory}
    {E : Fin W → Set Incidence} {B : Fin W → ℝ} {f : ℝ → ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 N L ω ν E B f κ₁ m s δ₀ Mp Dp σp)
    {a : AtlasData p} {Ξ : ℝ} {Mf Df : ℕ} {α e : ℝ}
    {H : Fin W → Set Incidence}
    (ha : a.Valid N L ω ν E B m s Ξ Mf Df 2 α e H)

include hp ha in
theorem actual_low_class_core_band (hN : 0 < N)
    (v : Fin a.n) (b : Fin p.C) (hw : p.world (a.original v) = p.world b)
    (hB : 0 < B (p.world b)) (z : Incidence) (hzv : z ∈ a.counted v) (hzb : z ∈ p.counted b)
    (c : Base) {r σ width Uclass γ : ℝ} (hr : 0 < r) (code : ℤ) (hwidth : 0 < width)
    (hcode : a.interceptCode v width z.1 = code)
    (hsign : nativeRootSign (p.test b) (B (p.world b)) (point z.1 z.2) = σ)
    (hsmall : |curvature (p.test b) 3| ≤
      B (p.world b)^2 / (8 * p.κ^3 * delta N (p.r (p.lev b))))
    (hgap : 2 * p.κ^2 * delta N (p.r (p.lev b)) ≤ delta N (p.r a.level))
    (hprecision : N ^ α * delta N (p.r a.level + e *
      (Real.log ((2 : ℝ) ^ p.T a.level) / Real.log N)) + width / 2 ≤
        Uclass * delta N (p.r (p.lev b)))
    (i : Fin 3)
    (hcore : quarterNativePoint p b (hp.chart b).1
      (zero_lt_one.trans_le hp.one_le_slack) c r z ∈ closedBall (0 : Base) 1)
    (hpartial : γ ≤ |signalPartial
      (coreSheetSignal (unitNativeTest p b (B (p.world b)) (p.test b))
        (unitNativeTest p b 1 (a.rulingResidual v)) c r σ) i
          (quarterNativePoint p b (hp.chart b).1 (zero_lt_one.trans_le hp.one_le_slack) c r z)|) :
    quarterNativePoint p b (hp.chart b).1 (zero_lt_one.trans_le hp.one_le_slack) c r z ∈
      regularCoreBand (unitNativeTest p b (B (p.world b)) (p.test b))
        (unitNativeTest p b 1 (a.rulingResidual v)) c r σ i (interceptCenter width code)
          ((4 * N ^ α * p.κ ^ 2 + Uclass) * delta N (p.r (p.lev b)))
          (1 / (2 * p.κ)) (2 * p.κ) γ := by
  have hsignal : coreSheetSignal (unitNativeTest p b (B (p.world b)) (p.test b))
      (unitNativeTest p b 1 (a.rulingResidual v)) c r σ
        (quarterNativePoint p b (hp.chart b).1 (zero_lt_one.trans_le hp.one_le_slack) c r z) =
          eval (nativeRootPoint (p.test b) (point z.1 z.2)) (a.rulingResidual v) := by
    change quarterNativeSignal p b (B (p.world b)) σ (a.rulingResidual v) c r _ = _
    rw [← hsign]
    exact quarter_class_hidden_signal_eq hp b hB c hr _ z hzb hsmall
  have hfit := (actual_low_curvature_root_own_fit hp ha hN v b hw hB z hzv hzb hsmall hgap).2.2
  have hmid : |a.ownIntercept v z.1 - interceptCenter width code| ≤ width / 2 := by
    simpa only [abs_sub_comm] using interceptCenter_sub_bound hwidth code hcode
  have hband : |coreSheetSignal (unitNativeTest p b (B (p.world b)) (p.test b))
      (unitNativeTest p b 1 (a.rulingResidual v)) c r σ
        (quarterNativePoint p b (hp.chart b).1 (zero_lt_one.trans_le hp.one_le_slack) c r z) -
          interceptCenter width code| ≤
        (4 * N ^ α * p.κ ^ 2 + Uclass) * delta N (p.r (p.lev b)) := by
    rw [hsignal]
    apply (abs_sub_le _ (a.ownIntercept v z.1) _).trans
    apply (add_le_add hfit hmid).trans
    nlinarith only [hprecision]
  have hhidden := actual_native_core_hidden_bounds hp b hB c hr z hzb hsign hsmall
  exact ⟨hcore, hband, hpartial, hhidden.1, hhidden.2⟩

include hp ha in
theorem actual_high_class_core_band (hN : 0 < N)
    (v : Fin a.n) (b : Fin p.C) (hw : p.world (a.original v) = p.world b)
    (hB : 0 < B (p.world b)) (z : Incidence) (hzv : z ∈ a.counted v) (hzb : z ∈ p.counted b)
    (c : Base) {r width Uclass γ Ac : ℝ} (hr : 0 < r) (code : ℤ) (hwidth : 0 < width)
    (hcode : a.interceptCode v width z.1 = code) (hAc : 0 < Ac)
    (hcurv : B (p.world b)^2 / (Ac * delta N (p.r (p.lev b))) ≤ |curvature (p.test b) 3|)
    (hgap : p.κ * Ac * delta N (p.r (p.lev b)) ≤ delta N (p.r a.level))
    (hprecision : N ^ α * delta N (p.r a.level + e *
      (Real.log ((2 : ℝ) ^ p.T a.level) / Real.log N)) + width / 2 ≤
        Uclass * delta N (p.r (p.lev b)))
    (i : Fin 3)
    (hcore : quarterNativePoint p b (hp.chart b).1
      (zero_lt_one.trans_le hp.one_le_slack) c r z ∈ closedBall (0 : Base) 1)
    (hpartial : γ ≤ |signalPartial (coreSheetSignal (nativeCenterTest p b)
      (unitNativeTest p b 1 (a.rulingResidual v)) c r 1) i
        (quarterNativePoint p b (hp.chart b).1 (zero_lt_one.trans_le hp.one_le_slack) c r z)|) :
    quarterNativePoint p b (hp.chart b).1 (zero_lt_one.trans_le hp.one_le_slack) c r z ∈
      regularCoreBand (nativeCenterTest p b) (unitNativeTest p b 1 (a.rulingResidual v))
        c r 1 i (interceptCenter width code)
          ((2 * N ^ α * p.κ * Ac + Uclass) * delta N (p.r (p.lev b)))
          (1 / (2 * p.κ)) (2 * p.κ) γ := by
  have hκ : 0 < p.κ := zero_lt_one.trans_le hp.one_le_slack
  have hδ : 0 < delta N (p.r (p.lev b)) := Submission.Lib.K4XInterface.gδ_pos _ _
  have hc : curvature (p.test b) 3 ≠ 0 := abs_pos.mp
    ((div_pos (sq_pos_of_pos hB) (mul_pos hAc hδ)).trans_le hcurv)
  have hvs := (ha.2.2.2.2.2.2.2.2.1 v).2.1.2.2.2.2.2.2.2.2.2.2.1 z hzv
  have hbs := hp.counted_support b z hzb
  have herr := actual_high_curvature_center_error hp ha hN v b hw hB z.1 hvs.2.1 hbs.2.1
    z.2 hvs.2.2.1 hbs.2.2.1 hAc hcurv hgap
  have hown := ha.quadratic_own_fit v z.1 hvs.2.1 z.2 hvs.2.2.1
  have hown' : |eval (point z.1 z.2) (a.rulingResidual v) - a.ownIntercept v z.1| ≤
      N ^ α * delta N (p.r a.level + e *
        (Real.log ((2 : ℝ) ^ p.T a.level) / Real.log N)) := by
    simpa only [AtlasData.rulingResidual, eval_residualTest, sub_zero, Function.comp_def] using hown
  have hsig := center_core_signal_eq_centeredResidual p b (hp.chart b).1
    (zero_lt_one.trans_le hp.one_le_slack) (hp.chart b).2.2.2.2.1 hc c hr 1 (a.rulingResidual v) z
  have hfit : |coreSheetSignal (nativeCenterTest p b) (unitNativeTest p b 1 (a.rulingResidual v))
      c r 1 (quarterNativePoint p b (hp.chart b).1 (zero_lt_one.trans_le hp.one_le_slack) c r z) -
        a.ownIntercept v z.1| ≤
      2 * N ^ α * p.κ * Ac * delta N (p.r (p.lev b)) + N ^ α * delta N (p.r a.level + e *
        (Real.log ((2 : ℝ) ^ p.T a.level) / Real.log N)) := by
    rw [hsig]
    apply (abs_sub_le _ (eval (point z.1 z.2) (a.rulingResidual v)) _).trans
    exact add_le_add (by simpa only [AtlasData.rulingResidual, abs_sub_comm] using herr) hown'
  have hmid : |a.ownIntercept v z.1 - interceptCenter width code| ≤ width / 2 := by
    simpa only [abs_sub_comm] using interceptCenter_sub_bound hwidth code hcode
  have hband : |coreSheetSignal (nativeCenterTest p b) (unitNativeTest p b 1 (a.rulingResidual v))
      c r 1 (quarterNativePoint p b (hp.chart b).1 (zero_lt_one.trans_le hp.one_le_slack) c r z) -
        interceptCenter width code| ≤
      (2 * N ^ α * p.κ * Ac + Uclass) * delta N (p.r (p.lev b)) := by
    apply (abs_sub_le _ (a.ownIntercept v z.1) _).trans
    apply (add_le_add hfit hmid).trans
    nlinarith only [hprecision]
  have hhidden (x : Base) : |coreSheetSignal (nativeCenterTest p b)
      (pderiv (3 : Fin 4) (nativeCenterTest p b)) c r 1 x| = 1 := by
    rw [pderiv_nativeCenterTest p b (hp.chart b).2.2.2.2.1 hc]
    simp only [coreSheetSignal, map_one, abs_one]
  refine ⟨hcore, hband, hpartial, ?_, ?_⟩
  · rw [hhidden]
    apply (div_le_iff₀ (by positivity : 0 < 2 * p.κ)).mpr
    nlinarith [hp.one_le_slack]
  · rw [hhidden]
    nlinarith [hp.one_le_slack]

end Actual
end
end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
