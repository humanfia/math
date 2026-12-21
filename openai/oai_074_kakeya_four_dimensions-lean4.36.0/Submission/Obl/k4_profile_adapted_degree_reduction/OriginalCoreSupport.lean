import Submission.Obl.k4_profile_adapted_degree_reduction.OriginalHiddenCores

/-! Actual root/center bands for an arbitrary polynomial potential.
The change in the residual under a hidden-coordinate correction is the
change in the quadratic parent, since the potential uses only the base. -/

namespace Submission.Obl.k4_profile_adapted_degree_reduction.OriginalCoreSupport

open MeasureTheory Set Metric MvPolynomial
open Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
open Submission.Obl.k4_profile_adapted_degree_reduction.OriginalPotentialCores
open Submission.Obl.k4_profile_adapted_degree_reduction.OriginalHiddenCores

noncomputable section
set_option autoImplicit false

theorem residual_update_difference (R : Poly) (P : MvPolynomial (Fin 3) ℝ)
    (x : Fin 4 → ℝ) (w : ℝ) :
    eval (Function.update x 3 w) (residual R P)-eval x (residual R P)=
      eval (Function.update x 3 w) R-eval x R := by
  have heq : (fun i : Fin 3 => Function.update x (3 : Fin 4) w i.castSucc)=
      (fun i : Fin 3 => x i.castSucc) := by
    funext i
    fin_cases i <;> rfl
  simp only [OriginalPotentialCores.residual,map_sub,eval_rename,Function.comp_def,heq]
  ring

theorem quadratic_value_error_of_near (R : Poly) (hR : R.totalDegree ≤ 2)
    (x : Fin 4 → ℝ) (w : ℝ) {B κ δ η : ℝ} (hB : 0 < B) (hκ : 0 ≤ κ)
    (hδ : 0 < δ) (hη : 0 ≤ η) (hηδ : η ≤ δ)
    (hfirst : |eval x (pderiv (3 : Fin 4) R)| ≤ κ*B)
    (hsecond : |eval x (pderiv (3 : Fin 4) (pderiv (3 : Fin 4) R))| ≤ κ*B^2/δ)
    (hnear : B*|w-x 3| ≤ η) :
    |eval (Function.update x 3 w) R-eval x R| ≤ 2*κ*η := by
  let d := w-x 3
  have ht := Submission.Lib.K4HiddenQuadratic.eval_update_add R hR x 3 d
  have hxd : x 3+d=w := by dsimp only [d]; ring
  rw [hxd] at ht
  have hlin : |d| *|eval x (pderiv (3 : Fin 4) R)| ≤ κ*η := by
    calc _ ≤ |d| *(κ*B) := mul_le_mul_of_nonneg_left hfirst (abs_nonneg d)
         _ = κ*(B*|d|) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_left hnear hκ
  have hsq : d^2*B^2 ≤ η^2 := by
    have hh := mul_self_le_mul_self (mul_nonneg hB.le (abs_nonneg d)) hnear
    nlinarith only [hh,sq_abs d]
  have hquad : d^2/2*|eval x (pderiv (3 : Fin 4) (pderiv (3 : Fin 4) R))| ≤ κ*η/2 := by
    calc _ ≤ d^2/2*(κ*B^2/δ) := mul_le_mul_of_nonneg_left hsecond (by positivity)
         _ = (κ/(2*δ))*(d^2*B^2) := by ring
         _ ≤ (κ/(2*δ))*η^2 := mul_le_mul_of_nonneg_left hsq (by positivity)
         _ = κ*η^2/(2*δ) := by ring
         _ ≤ κ*η/2 := by
           apply (div_le_iff₀ (by positivity : 0 < 2*δ)).mpr
           have hh := mul_le_mul_of_nonneg_left hηδ (mul_nonneg hκ hη)
           nlinarith only [hh]
  rw [ht]
  calc |eval x R+d*eval x (pderiv (3 : Fin 4) R)+
        d^2/2*eval x (pderiv (3 : Fin 4) (pderiv (3 : Fin 4) R))-eval x R|
      = |d*eval x (pderiv (3 : Fin 4) R)+
          d^2/2*eval x (pderiv (3 : Fin 4) (pderiv (3 : Fin 4) R))| := by congr 1; ring
    _ ≤ |d| *|eval x (pderiv (3 : Fin 4) R)|+
          d^2/2*|eval x (pderiv (3 : Fin 4) (pderiv (3 : Fin 4) R))| := by
      have hh := abs_add_le (d*eval x (pderiv (3 : Fin 4) R))
        (d^2/2*eval x (pderiv (3 : Fin 4) (pderiv (3 : Fin 4) R)))
      rw [abs_mul d,abs_mul (d^2/2),abs_of_nonneg (by positivity : 0 ≤ d^2/2)] at hh
      exact hh
    _ ≤ 2*κ*η := by nlinarith only [hlin,hquad,mul_nonneg hκ hη]

section Actual

variable {W m Mp Dp : ℕ} {p : OriginalPath W} {N L κ₁ δ₀ σp : ℝ}
    {ω : Fin W → ℝ} {ν : Fin W → Measure Trajectory}
    {E : Fin W → Set Incidence} {B : Fin W → ℝ} {f : ℝ → ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 N L ω ν E B f κ₁ m s δ₀ Mp Dp σp)

include hp in
theorem packet_core_hidden_bounds (b : Fin p.C) (hB : 0 < B (p.world b))
    (c : Base) {r σ : ℝ} (hr : 0 < r) (z : Incidence) (hz : z ∈ p.counted b)
    (hsign : packetCoreSign p b N (B (p.world b)) z=σ) :
    let x := quarterNativePoint p b (hp.chart b).1 (zero_lt_one.trans_le hp.one_le_slack) c r z
    let Q := packetCoreGraph p b N (B (p.world b))
    let y := Fin.snoc (fun j => (c+(4*r) • x) j) (realCoreSheet Q c r σ x)
    1/(2*p.κ) ≤ |eval y (pderiv (3 : Fin 4) Q)| ∧
      |eval y (pderiv (3 : Fin 4) Q)| ≤ 2*p.κ := by
  classical
  have hκ : 0 < p.κ := zero_lt_one.trans_le hp.one_le_slack
  dsimp only
  by_cases hsmall : packetLowCurvature p b N (B (p.world b))
  · simp only [packetCoreGraph,if_pos hsmall]
    have hs : nativeRootSign (p.test b) (B (p.world b)) (point z.1 z.2)=σ := by
      simpa only [packetCoreSign,if_pos hsmall] using hsign
    exact actual_native_core_hidden_bounds hp b hB c hr z hz hs hsmall
  · simp only [packetCoreGraph,if_neg hsmall]
    have hδ : 0 < delta N (p.r (p.lev b)) := Submission.Lib.K4XInterface.gδ_pos _ _
    have hc : Submission.Obl.k4_quadratic_atlas_normalization.curvature (p.test b) 3 ≠ 0 :=
      abs_pos.mp ((by positivity : 0 < B (p.world b)^2/(8*p.κ^3*delta N (p.r (p.lev b)))).trans
        (lt_of_not_ge hsmall))
    rw [pderiv_nativeCenterTest p b (hp.chart b).2.2.2.2.1 hc]
    simp only [map_one,abs_one]
    constructor
    · exact (div_le_one (by positivity : 0 < 2*p.κ)).mpr (by linarith [hp.one_le_slack])
    · linarith [hp.one_le_slack]

include hp in
theorem packet_core_residual_value_error (old b : Fin p.C) (hw : p.world old=p.world b)
    (hparent : p.counted b ⊆ p.counted old) (hB : 0 < B (p.world b))
    (P : MvPolynomial (Fin 3) ℝ) (c : Base) {r σ : ℝ} (hr : 0 < r)
    (z : Incidence) (hz : z ∈ p.counted b)
    (hsign : packetCoreSign p b N (B (p.world b)) z=σ)
    (hgap : packetCoreNear p.κ*delta N (p.r (p.lev b)) ≤ delta N (p.r (p.lev old))) :
    |coreSheetSignal (packetCoreGraph p b N (B (p.world b)))
      (unitNativeTest p b 1 (residual (p.test old) P)) c r σ
        (quarterNativePoint p b (hp.chart b).1 (zero_lt_one.trans_le hp.one_le_slack) c r z)-
      eval (point z.1 z.2) (residual (p.test old) P)| ≤
        16*p.κ^5*delta N (p.r (p.lev b)) := by
  rw [core_signal_at_original p b (hp.chart b).1 (zero_lt_one.trans_le hp.one_le_slack) _ _ c hr,
    residual_update_difference]
  have hκ : 0 < p.κ := zero_lt_one.trans_le hp.one_le_slack
  have hδfine : 0 < delta N (p.r (p.lev b)) := Submission.Lib.K4XInterface.gδ_pos _ _
  have hs := hp.counted_support old z (hparent hz)
  have hb := ((hp.chart old).2.2.2.2.2.2.2.2.2.1 z.1 hs.2.1).2.2 z.2 hs.2.2.1
  have hfirst := hb.2.2.1
  have hsecond := hb.2.2.2
  rw [hw] at hfirst hsecond
  have hn := original_reference_near_packet_core hp b hB c hr z hz hsign
  rw [← mul_sub,abs_mul,abs_of_pos hB,abs_sub_comm] at hn
  have hh := quadratic_value_error_of_near (p.test old) (hp.chart old).2.2.2.2.1
    (point z.1 z.2) _ hB (zero_lt_one.trans_le hp.one_le_slack).le
    (Submission.Lib.K4XInterface.gδ_pos _ _) (by unfold packetCoreNear; positivity)
    hgap hfirst hsecond hn
  exact hh.trans_eq (by unfold packetCoreNear; ring)

include hp in
theorem packet_core_residual_band (old b : Fin p.C) (hw : p.world old=p.world b)
    (hparent : p.counted b ⊆ p.counted old) (hB : 0 < B (p.world b))
    (P : MvPolynomial (Fin 3) ℝ) (c : Base) {r σ offset U γ : ℝ} (hr : 0 < r)
    (z : Incidence) (hz : z ∈ p.counted b)
    (hsign : packetCoreSign p b N (B (p.world b)) z=σ)
    (hgap : packetCoreNear p.κ*delta N (p.r (p.lev b)) ≤ delta N (p.r (p.lev old)))
    (hfit : |eval (point z.1 z.2) (residual (p.test old) P)-offset| ≤ U*delta N (p.r (p.lev b)))
    (i : Fin 3)
    (hcore : quarterNativePoint p b (hp.chart b).1 (zero_lt_one.trans_le hp.one_le_slack) c r z ∈
      closedBall (0 : Base) 1)
    (hpartial : γ ≤ |signalPartial (coreSheetSignal (packetCoreGraph p b N (B (p.world b)))
      (unitNativeTest p b 1 (residual (p.test old) P)) c r σ) i
        (quarterNativePoint p b (hp.chart b).1 (zero_lt_one.trans_le hp.one_le_slack) c r z)|) :
    quarterNativePoint p b (hp.chart b).1 (zero_lt_one.trans_le hp.one_le_slack) c r z ∈
      regularCoreBand (packetCoreGraph p b N (B (p.world b)))
        (unitNativeTest p b 1 (residual (p.test old) P)) c r σ i offset
          ((16*p.κ^5+U)*delta N (p.r (p.lev b))) (1/(2*p.κ)) (2*p.κ) γ := by
  have herr := packet_core_residual_value_error hp old b hw hparent hB P c hr z hz hsign hgap
  have hhidden := packet_core_hidden_bounds hp b hB c hr z hz hsign
  refine ⟨hcore,?_,hpartial,hhidden.1,hhidden.2⟩
  exact (abs_sub_le _ (eval (point z.1 z.2) (residual (p.test old) P)) offset).trans
    ((add_le_add herr hfit).trans_eq (by ring))

end Actual
end
end Submission.Obl.k4_profile_adapted_degree_reduction.OriginalCoreSupport
