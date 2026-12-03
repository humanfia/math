import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.ActualClassCoreSupport
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.ActualClassWindow

/-! One actual graph per original packet, fixed before every class. The
curvature split shares a single error, hidden-derivative and window budget. -/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set Metric MvPolynomial
open Submission.Obl.k4_quadratic_atlas_normalization
open Submission.Lib.K4ScalarCoreTools.Finalization (interceptCenter)

set_option autoImplicit false
noncomputable section

def packetLowCurvature {W : ℕ} (p : OriginalPath W) (b : Fin p.C) (N B : ℝ) : Prop :=
  |curvature (p.test b) 3| ≤ B ^ 2 / (8 * p.κ ^ 3 * delta N (p.r (p.lev b)))

def packetCoreGraph {W : ℕ} (p : OriginalPath W) (b : Fin p.C) (N B : ℝ) : Poly := by
  classical
  exact if packetLowCurvature p b N B then unitNativeTest p b B (p.test b) else nativeCenterTest p b

def packetCoreSign {W : ℕ} (p : OriginalPath W) (b : Fin p.C) (N B : ℝ) (z : Incidence) : ℝ := by
  classical
  exact if packetLowCurvature p b N B then nativeRootSign (p.test b) B (point z.1 z.2) else 1

theorem packetCoreSign_sq {W : ℕ} (p : OriginalPath W) (b : Fin p.C) (N B : ℝ) (z : Incidence) :
    packetCoreSign p b N B z ^ 2 = 1 := by
  classical
  unfold packetCoreSign
  split_ifs
  · exact nativeRootSign_sq _ _ _
  · norm_num

def packetCoreError (κ N α Uclass : ℝ) : ℝ := 16 * N ^ α * κ ^ 4 + Uclass

def packetCoreNear (κ : ℝ) : ℝ := 8 * κ ^ 4

theorem square_le_fourth_of_one_le {κ : ℝ} (hκ : 1 ≤ κ) : κ ^ 2 ≤ κ ^ 4 := by
  have hh : 1 ≤ κ ^ 2 := one_le_pow₀ hκ
  nlinarith [sq_nonneg (κ ^ 2 - 1)]

section Actual

variable {W m Mp Dp : ℕ} {p : OriginalPath W} {N L κ₁ δ₀ σp : ℝ}
    {ω : Fin W → ℝ} {ν : Fin W → Measure Trajectory}
    {E : Fin W → Set Incidence} {B : Fin W → ℝ} {f : ℝ → ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 N L ω ν E B f κ₁ m s δ₀ Mp Dp σp)
    {a : AtlasData p} {Ξ : ℝ} {Mf Df : ℕ} {α e : ℝ}
    {H : Fin W → Set Incidence}
    (ha : a.Valid N L ω ν E B m s Ξ Mf Df 2 α e H)

include hp in
theorem packetCoreGraph_degree (b : Fin p.C) (Bw : ℝ) :
    (packetCoreGraph p b N Bw).totalDegree ≤ 2 := by
  classical
  unfold packetCoreGraph
  split_ifs
  · exact (unitNativeTest_degree _ _ _ _).trans (hp.chart b).2.2.2.2.1
  · exact (nativeCenterTest_degree p b (hp.chart b).2.2.2.2.1).trans (by norm_num)

include hp ha in
/-- Actual root and center source support with ONE uniform error and
hidden-derivative budget. Only the retained partial and core location enter. -/
theorem actual_packet_class_core_band (hN : 0 < N)
    (v : Fin a.n) (b : Fin p.C) (hw : p.world (a.original v) = p.world b)
    (hB : 0 < B (p.world b)) (z : Incidence) (hzv : z ∈ a.counted v) (hzb : z ∈ p.counted b)
    (c : Base) {r σ width Uclass γ : ℝ} (hr : 0 < r) (code : ℤ) (hwidth : 0 < width)
    (hcode : a.interceptCode v width z.1 = code)
    (hsign : packetCoreSign p b N (B (p.world b)) z = σ)
    (hgap : packetCoreNear p.κ * delta N (p.r (p.lev b)) ≤ delta N (p.r a.level))
    (hprecision : N ^ α * delta N (p.r a.level + e *
      (Real.log ((2 : ℝ) ^ p.T a.level) / Real.log N)) + width / 2 ≤
        Uclass * delta N (p.r (p.lev b)))
    (i : Fin 3)
    (hcore : quarterNativePoint p b (hp.chart b).1
      (zero_lt_one.trans_le hp.one_le_slack) c r z ∈ closedBall (0 : Base) 1)
    (hpartial : γ ≤ |signalPartial
      (coreSheetSignal (packetCoreGraph p b N (B (p.world b)))
        (unitNativeTest p b 1 (a.rulingResidual v)) c r σ) i
          (quarterNativePoint p b (hp.chart b).1 (zero_lt_one.trans_le hp.one_le_slack) c r z)|) :
    quarterNativePoint p b (hp.chart b).1 (zero_lt_one.trans_le hp.one_le_slack) c r z ∈
      regularCoreBand (packetCoreGraph p b N (B (p.world b)))
        (unitNativeTest p b 1 (a.rulingResidual v)) c r σ i (interceptCenter width code)
          (packetCoreError p.κ N α Uclass * delta N (p.r (p.lev b)))
          (1 / (2 * p.κ)) (2 * p.κ) γ := by
  classical
  have hκ : 0 < p.κ := zero_lt_one.trans_le hp.one_le_slack
  have hsquare := square_le_fourth_of_one_le hp.one_le_slack
  have hδ : 0 < delta N (p.r (p.lev b)) := Submission.Lib.K4XInterface.gδ_pos _ _
  by_cases hsmall : packetLowCurvature p b N (B (p.world b))
  · simp only [packetCoreGraph, if_pos hsmall] at hpartial ⊢
    have hs : nativeRootSign (p.test b) (B (p.world b)) (point z.1 z.2) = σ := by
      simpa only [packetCoreSign, if_pos hsmall] using hsign
    have hgap' : 2 * p.κ ^ 2 * delta N (p.r (p.lev b)) ≤ delta N (p.r a.level) := by
      apply le_trans ?_ hgap
      unfold packetCoreNear
      nlinarith
    have hh := actual_low_class_core_band hp ha hN v b hw hB z hzv hzb c hr code hwidth hcode
      hs hsmall hgap' hprecision i hcore hpartial
    refine ⟨hh.1, hh.2.1.trans ?_, hh.2.2⟩
    apply mul_le_mul_of_nonneg_right ?_ hδ.le
    unfold packetCoreError
    calc
      _ ≤ 4 * N ^ α * p.κ ^ 4 + Uclass := by
        have hh : (4 * N ^ α) * p.κ ^ 2 ≤ (4 * N ^ α) * p.κ ^ 4 :=
          mul_le_mul_of_nonneg_left hsquare (by positivity : 0 ≤ 4 * N ^ α)
        exact add_le_add hh le_rfl
      _ ≤ _ := by
        nlinarith [mul_nonneg (Real.rpow_nonneg hN.le α) (pow_nonneg hκ.le 4)]
  · simp only [packetCoreGraph, if_neg hsmall] at hpartial ⊢
    have hs : (1 : ℝ) = σ := by simpa only [packetCoreSign, if_neg hsmall] using hsign
    rw [← hs] at hpartial ⊢
    have hAc : 0 < 8 * p.κ ^ 3 := by positivity
    have hcurv : B (p.world b)^2 / ((8 * p.κ ^ 3) * delta N (p.r (p.lev b))) ≤
        |curvature (p.test b) 3| := (lt_of_not_ge hsmall).le
    have hgap' : p.κ * (8 * p.κ ^ 3) * delta N (p.r (p.lev b)) ≤ delta N (p.r a.level) := by
      convert hgap using 1 <;> unfold packetCoreNear <;> ring
    have hh := actual_high_class_core_band hp ha hN v b hw hB z hzv hzb c hr code hwidth hcode
      hAc hcurv hgap' hprecision i hcore hpartial
    exact ⟨hh.1, hh.2.1.trans_eq (by unfold packetCoreError; ring), hh.2.2⟩

include hp in
/-- EVERY original marked reference point uses the SAME near-sheet budget
on either curvature branch, before any class is selected. -/
theorem original_reference_near_packet_core (b : Fin p.C) (hB : 0 < B (p.world b))
    (c : Base) {r σ : ℝ} (hr : 0 < r) (z : Incidence) (hz : z ∈ p.counted b)
    (hsign : packetCoreSign p b N (B (p.world b)) z = σ) :
    |B (p.world b) * point z.1 z.2 3 - B (p.world b) *
      realCoreSheet (packetCoreGraph p b N (B (p.world b))) c r σ
        (quarterNativePoint p b (hp.chart b).1 (zero_lt_one.trans_le hp.one_le_slack) c r z)| ≤
          packetCoreNear p.κ * delta N (p.r (p.lev b)) := by
  classical
  have hκ : 0 < p.κ := zero_lt_one.trans_le hp.one_le_slack
  have hsquare := square_le_fourth_of_one_le hp.one_le_slack
  have hδ : 0 < delta N (p.r (p.lev b)) := Submission.Lib.K4XInterface.gδ_pos _ _
  by_cases hsmall : packetLowCurvature p b N (B (p.world b))
  · rw [packetCoreGraph, if_pos hsmall]
    have hs : nativeRootSign (p.test b) (B (p.world b)) (point z.1 z.2) = σ := by
      simpa only [packetCoreSign, if_pos hsmall] using hsign
    apply (original_reference_near_low_curvature_core hp b hB c hr z hz hs hsmall).trans
    unfold packetCoreNear
    nlinarith
  · rw [packetCoreGraph, if_neg hsmall]
    have hAc : 0 < 8 * p.κ ^ 3 := by positivity
    have hcurv : B (p.world b)^2 / ((8 * p.κ ^ 3) * delta N (p.r (p.lev b))) ≤
        |curvature (p.test b) 3| := (lt_of_not_ge hsmall).le
    exact (original_reference_near_high_curvature_core hp b hB hAc hcurv c hr σ z hz).trans_eq
      (by unfold packetCoreNear; ring)

end Actual
end
end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
