import Submission.Obl.k4_profile_adapted_degree_reduction.ActualEngineTests
import Submission.Obl.k4_profile_adapted_degree_reduction.PoweredDiscovery
import Submission.Obl.k4_profile_adapted_degree_reduction.EngineBudgets

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open Set MeasureTheory MvPolynomial Filter
open Submission.Lib.K4ChartLifting Submission.Lib.K4PotentialPlaneMenus
open ConicEngine

noncomputable section

set_option maxHeartbeats 2000000 in
/-- One cutoff before every future path, atlas and source restores two
global tests on any actual coarse source. The coefficient exponent is
fixed by the old format and problem scale, and the loss has gain size. -/
theorem eventually_powered_engine_tests (q : ℕ) (hq : 3 ≤ q)
    (Cmk : ℝ) (hCmk : 0 < Cmk) (hMK : Submission.Lib.K4ContinuousKakeya.FiniteMK 3 Cmk)
    {α g t lower upper : ℝ} (hα : 0 < α) (hαg : α ≤ g) (hg : 0 < g) (ht : 0 < t)
    (hgt : (2*(q : ℝ)+1)*g ≤ t/(8*(q : ℝ)))
    (hlower : 0 < lower)
    (hbudget : (discoveryConditionCost q : ℝ)*engineConstant q hq*g < lower)
    (hprecision : upper < t/(16*(q : ℝ)*engineConstant q hq)) :
    ∀ᶠ N : ℝ in atTop, ∀ (W C : ℕ) (d : AtlasData W C)
      (L : ℝ) (ω : Fin W → ℝ) (ν : Fin W → Measure Ln)
      (E : Fin W → Set Ev) (B : Fin W → ℝ) (m : ℕ) (s r : ℕ → ℝ)
      (T : ℕ → ℕ) (nw : ℕ → ℝ) (gain κ e : ℝ) (Mf Df MBpb : ℕ)
      (lev : Fin C → ℕ) (γ : Fin C → Fin W) (j : Fin C → ℕ)
      (R : Fin C → Po) (A : Fin C → Set Ln) (F : Fin C → Set Ev) (H : Fin W → Set Ev)
      [∀ w, IsFiniteMeasure (ν w)] [∀ w, IsFiniteMeasure (originalLaw ν E w)],
      d.Valid N L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H →
      (∀ w, 0 < B w) → (∀ w, B w ≤ N^MBpb) → g ≤ L → r d.i ≤ L →
      (∀ a, j (d.Χ a) < 2^T d.i) →
      t ≤ (e/2)*(Real.log ((2 : ℝ)^T d.i)/Real.log N) →
      (∀ a : Fin d.C₂, (d.F₂ a).Nonempty →
        δ N (r d.i+(e/2)*(Real.log ((2 : ℝ)^T d.i)/Real.log N)) <
          4*2^q*N^((2*q : ℝ)*α)*d.higherMass T j a) →
      ∃ meshMax : ℝ, 0 < meshMax ∧
        ∀ mesh : ℝ, 0 < mesh → mesh ≤ meshMax →
        ∀ (a : Fin d.C₂) (aL : ℝ) (Source : Set Ev) (Lines : Set Ln)
          (coarse width query : ℝ),
          Source ⊆ d.F₂ a → Lines ⊆ d.A₂ a → Source ⊆ Prod.fst ⁻¹' Lines →
          (∀ l ∈ Lines, ∀ time ∈ Icc ((j (d.Χ a) : ℝ)/(2 : ℝ)^T d.i)
            (((j (d.Χ a) : ℝ)+1)/(2 : ℝ)^T d.i),
            |eval (graphPoint l time) (R (d.Χ a))-
              eval (fun i : Fin 3 => graphPoint l time i.castSucc) (d.P₂ a)-coarse| ≤
                d.originalFitError N r T α e+width) →
          d.FineOriginalPiece N α e g q r T j γ R H B ν E aL mesh a Source →
          lower ≤ query-r d.i → query-r d.i ≤ upper →
          δ N query ≤ width → width ≤ 2*δ N query →
          let Aeng := N^((discoveryConditionCost q : ℝ)*g)
          let Ceng := engineConstant q hq
          let eta := N^(-t/(16*(q : ℝ)))
          let ratio := width/δ N (r d.i)
          let Cr := 1280*Ceng*Aeng^Ceng
          SourceTestPair (d.frameOf T j a) (δ N (r d.i)) (B (γ (d.Χ a))) (4*N^α)
            Ceng Aeng (N^(originalEngineCoefficientPower (discoveryConditionCost q) L MBpb Mf))
            (eta^(1/Ceng)) ratio Source (d.nativeTime T j a) ∧
          4 ≤ Aeng ∧ 0 < Cr ∧ 2*Aeng ≤ Cr ∧ Cr ≤ N^(((discoveryConditionCost q : ℝ)*Ceng+1)*g) ∧
          eta^(1/Ceng) ≤ ratio ∧ ratio ≤ 1 := by
  have hq2 : 2 ≤ q := by omega
  have hQ : (2 : ℝ) ≤ q := by exact_mod_cast hq2
  have hQ0 : (0 : ℝ) < q := by linarith
  have hH : (0 : ℝ) ≤ discoveryConditionCost q := Nat.cast_nonneg _
  have hC : 1 ≤ engineConstant q hq := engineConstant_one_le q hq
  have h4g : 4*g ≤ t := by
    have hh := (le_div_iff₀ (show 0 < 8*(q : ℝ) by positivity)).mp hgt
    have hc : 4 ≤ (2*(q : ℝ)+1)*(8*(q : ℝ)) := by nlinarith
    nlinarith only [hh,mul_le_mul_of_nonneg_right hc hg.le]
  have hPowered := eventually_powered_discovery q hq2 Cmk hCmk hMK hα hαg hg ht hgt
  have hErrors := eventually_discovery_test_errors q hq2 hg ht h4g
  have hCondition := eventually_discovery_conditioning q hq2 Cmk hCmk hα.le hg hαg
  have hWindow := eventually_engine_window_powers q hq2 hH hC hg ht hlower hbudget hprecision
    (show (2 : ℝ) ≤ 1280 by norm_num)
  filter_upwards [eventually_ge_atTop (2 : ℝ),
    eventually_ge_atTop (engineCoefficientConstant q),hPowered,hErrors,hCondition,hWindow]
    with N hN2 hCq hPowered hErrors hCondition hWindow
  have hN : 1 ≤ N := by linarith
  have hN0 : 0 < N := by linarith
  intro W C d L ω ν E B m s r T nw gain κ e Mf Df MBpb lev γ j R A F H _ _ hd hB hBpow hgL hrL hj hClock hHigh
  obtain ⟨meshMax,hmMax,hm4,hFactory⟩ := hPowered W C d L ω ν E B m s r T nw gain κ e
    Mf Df lev γ j R A F H hd hB hj hClock hHigh
  refine ⟨meshMax,hmMax,?_⟩
  intro mesh hm hsmall a aL Source Lines coarse width query hSource hLines hSourceLines
    hCoarse hFine hgap hgapUpper hwlo hwhi
  dsimp only
  let Aeng := N^((discoveryConditionCost q : ℝ)*g)
  let eta := N^(-t/(16*(q : ℝ)))
  let Ceng := engineConstant q hq
  let ratio := width/δ N (r d.i)
  obtain ⟨hEtaRoot,hRootRatio,hRatio1,hSmall,hCr0,hCrA,hCr⟩ :=
    hWindow (r d.i) query width hgap hgapUpper hwlo hwhi
  have hEta1 : eta ≤ 1 := hEtaRoot.trans (hRootRatio.trans hRatio1)
  obtain ⟨fine,hContact,input,hInputHeight⟩ := hFactory mesh hm hsmall a aL Source hFine
  obtain ⟨hbc,hQc,hPc,hKc,hHeight,hG⟩ := input.original_coefficient_format
    hH hgL hN2 hCq (hB (γ (d.Χ a))).le (hBpow (γ (d.Χ a))) hrL hEta1 hInputHeight
  obtain ⟨hRow,hCubic,hFit5⟩ := hErrors α (r d.i) e
    (Real.log ((2 : ℝ)^T d.i)/Real.log N) hα.le hαg hClock
  have hFit0 : 0 ≤ d.originalFitError N r T α e/δ N (r d.i) := by
    dsimp [AtlasData.originalFitError,δ]
    positivity
  have hFit : d.originalFitError N r T α e/δ N (r d.i) ≤ eta := by
    change 5*d.originalFitError N r T α e/δ N (r d.i)+N^(-t) ≤ eta at hFit5
    have heps : 0 < N^(-t) := Real.rpow_pos_of_pos hN0 _
    rw [mul_div_assoc] at hFit5
    linarith only [hFit5,hFit0,heps]
  have hNorm : 1+4*N^α ≤ Aeng := by
    have hh : 2*(1+4*N^α) ≤ Aeng := hCondition.hnorm
    have hp : 0 ≤ N^α := Real.rpow_nonneg hN0.le _
    linarith only [hh,hp]
  have hw : 0 < width := (show 0 < δ N query by dsimp [δ]; positivity).trans_le hwlo
  refine ⟨hd.actual_source_test_pair hq hN hB hα.le hj a Source Lines hSource hLines hSourceLines
    width coarse fine Aeng eta _ hCoarse
    (by obtain ⟨p,hp,hpF,hpFit⟩ := hContact; exact ⟨p,hp,hpFit⟩)
    hNorm hFit (hEtaRoot.trans hRootRatio) hw.le hKc hG input hHeight hbc hQc hPc hSmall,
    hCondition.hA4,hCr0,hCrA,hCr,hRootRatio,hRatio1⟩

end
end Submission.Obl.k4_profile_adapted_degree_reduction
