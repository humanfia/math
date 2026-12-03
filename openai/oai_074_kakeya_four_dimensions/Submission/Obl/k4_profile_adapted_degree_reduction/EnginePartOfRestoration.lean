import Submission.Obl.k4_profile_adapted_degree_reduction.NativeSourceRestoration
import Submission.Obl.k4_profile_adapted_degree_reduction.PoweredEngineTests
import Submission.Obl.k4_profile_adapted_degree_reduction.PhysicalEngineFormat
import Submission.Obl.k4_profile_adapted_degree_reduction.OriginalPathScale
import Submission.Obl.k4_profile_adapted_degree_reduction.AssemblyParts
import Submission.Obl.k4_compatible_pair_frame_preparation.Construction.Thickness

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open Set MeasureTheory MvPolynomial Filter
open ConicEngine
open Submission.Lib.K4ChartLifting Submission.Lib.K4PotentialPlaneMenus

noncomputable section

set_option maxHeartbeats 2400000 in
/-- The actual powered source construction, with its fixed physical
coefficient format, proves B once the literal native selection and lift
bridge is supplied. -/
theorem engine_part_of_native_restoration
    (restore : NativeSourceRestoration) : IncoherentAssembly.EnginePart := by
  intro hmk q hq
  have hq2 : 2 ≤ q := by omega
  let Hq : ℝ := discoveryConditionCost q
  let Ceng := engineConstant q hq
  let cB := engineSmallConstant q Hq Ceng
  let CB := Hq*Ceng+1
  have hH : 0 ≤ Hq := Nat.cast_nonneg _
  have hC : 1 ≤ Ceng := engineConstant_one_le q hq
  obtain ⟨hcB,hcB1,hHC,hP,hV⟩ := engineSmallConstant_bounds q hq2 hH hC
  have hc64 : cB ≤ 1/64 := by
    have hh : cB ≤ 1/(102400*((q : ℝ)+1)*(Ceng+1)) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hden : (64 : ℝ) ≤ 102400*((q : ℝ)+1)*(Ceng+1) := by
      calc
        _ ≤ 102400*(1 : ℝ)*2 := by norm_num
        _ ≤ _ := by
          have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
          gcongr <;> linarith only [hq0,hC]
    exact hh.trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden)
  refine ⟨CB,cB,by dsimp [CB]; positivity,hcB,?_⟩
  intro κ₁ S η ρ e step hκ hκ1 hS hη he he8 hstep hstepSmall
    m s gain δ₀ u0 hO hgainSmall N K L dd W ω ν E P B f g G hp Mp Dp Mf Df
  have hp' := hp
  obtain ⟨hNs,hNto,hK,hL,hdd,hdd1,hSS,hηη,⟨Mpb,Dpb,hpbFmt⟩,hRest⟩ := hp'
  obtain ⟨Cmk,hCmk,hMK⟩ := hmk 3 (by norm_num) (by norm_num)
  have hFiniteMK : Submission.Lib.K4ContinuousKakeya.FiniteMK 3 Cmk := hMK
  obtain ⟨hgrid,hgain,hgain8,hδ,hδρ,hEven,hm2,hs,hspacing,hδg,hδu,hδρg,hu,hu4⟩ := hO
  have hge : gain ≤ e*κ₁^2/64 := by
    have hκ3 : κ₁^3 ≤ κ₁^2 := by nlinarith
    calc
      _ ≤ cB*e*κ₁^3 := hgainSmall
      _ ≤ (1/64)*e*κ₁^2 := by gcongr
      _ = _ := by ring
  obtain ⟨hδ1,hδκ,hRoom⟩ := option_scale_bounds hκ hκ1 hgain hgain8 hδ hδg he he8 hge
  have hstep1 : step ≤ 1 := hstepSmall.trans hcB1
  let gg := step*(gain*L)
  let tt := e*κ₁*L/32
  obtain ⟨hgg,htt,hgt,hSmallBudget,hPrecision⟩ :=
    engine_parameter_budgets q hq2 hH hC hκ hκ1 he hL hstep hstepSmall hgain hgainSmall
  have hggL : gg ≤ L := by
    calc
      _ ≤ gain*L := mul_le_of_le_one_left (by positivity) hstep1
      _ ≤ 1*L := mul_le_mul_of_nonneg_right (by linarith only [hgain8]) hL.le
      _ = L := one_mul _
  let Mt := ⌈2*L⌉₊
  let MA := ⌈Hq*L⌉₊
  let MK := originalEngineCoefficientPower Hq L Mpb Mf
  let ML := engineLiftPower L Mpb Mf Mt
  let MB := enginePhysicalFormatPower Ceng MA MK ML
  refine ⟨MB,?_⟩
  intro α hα hαSmall
  have h2α : 0 < 2*α := by positivity
  have hαg : 2*α ≤ gg := hαSmall.trans (mul_le_of_le_one_left hgg.le hcB1)
  have hPowered := eventually_powered_engine_tests q hq Cmk hCmk hFiniteMK
    h2α hαg hgg htt hgt (by positivity : 0 < gain*L) hSmallBudget hPrecision
  have hEvent := (hNto.eventually hPowered).and
    (hNto.eventually (eventually_ge_atTop Ceng))
  obtain ⟨kB,hkB⟩ := eventually_atTop.mp hEvent
  refine ⟨kB,?_⟩
  intro k hk r T nw κ C lev par γ j c u Q R A F lst σ hσ hpath H hHm hHs atl hd hclock hHigh
  have hN : 2 ≤ N k := hNs k
  have hN1 : 1 ≤ N k := by linarith
  have hN0 : 0 < N k := by linarith
  have hNC : Ceng ≤ N k := (hkB k hk).2
  obtain ⟨hprob,hω,hsum,hB,hE,hEsub⟩ := problem_original_world_facts hp k
  letI : ∀ w, IsProbabilityMeasure (ν k w) := hprob
  letI : ∀ w, IsFiniteMeasure (originalLaw (ν k) (E k) w) := problem_original_law_finite hp k
  have hBpow (w) : B k w ≤ (N k)^Mpb := ((hpbFmt k).2.2.2.1 w).2.2.1
  obtain ⟨hj,hrL,hOldRoom,hTime,hClockLo,hClockHi⟩ :=
    hd.original_path_scales hpath hN hL.le hκ hκ1 hδ.le hδ1 hδκ hRoom
  have hr0 : 0 < r atl.i := (hpath.2.2.2.2.1 atl.i hd.1).2.1
  have hEngineClock : tt ≤ (e/2)*(Real.log ((2 : ℝ)^T atl.i)/Real.log (N k)) :=
    engine_time_from_clock he hκ hL hclock
  obtain ⟨meshMax,hmMax,hFactory⟩ :=
    (hkB k hk).1 (W k) C atl L (ω k) (ν k) (E k) (B k) m s r T nw gain κ e Mf Df Mpb
      lev γ j R A F H hd hB hBpow hggL hrL hj hEngineClock hHigh
  refine ⟨meshMax,hmMax,?_⟩
  intro bad mesh width thr dens capRatio queryDepth hm hMesh hGap hGapUp hQueryL hwlo hwhi hHeavy
  obtain ⟨a,code,Source,U,Lines,hSourceMeas,hUMeas,hLinesMeas,hSourceFH,hUFH,hLines,
    hSourceLines,hSU,hFloor,hPositive,hCoarse,hJets,hAvoid,hCap,hStrip,hFine,hDuration⟩ := hHeavy
  obtain ⟨hPair,hA4,hCr0,hCrA,hCr,hRootRatio,hRatio1⟩ :=
    hFactory mesh hm hMesh a (δ (N k) L) Source Lines ((code : ℝ)*width) width queryDepth
      (fun p hp => (hSourceFH hp).1) hLines hSourceLines hCoarse hFine hGap hGapUp hwlo hwhi
  let Aeng := (N k)^(Hq*gg)
  let Kc := (N k)^MK
  let eta := (N k)^(-tt/(16*(q : ℝ)))
  let Cr := 1280*Ceng*Aeng^Ceng
  let Fr := atl.frameOf T j a
  let delta := δ (N k) (r atl.i)
  let Kbox := 4*(N k)^(2*α)
  have hdelta : 0 < delta := by dsimp [delta,δ]; positivity
  have hw : 0 < width := (show 0 < δ (N k) queryDepth by dsimp [δ]; positivity).trans_le hwlo
  have hAFormat : Aeng ≤ (N k)^MA := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hN1
      ((mul_le_mul_of_nonneg_left hggL hH).trans (Nat.le_ceil _))
  have hLift : liftBound Fr delta (B k (γ (atl.Χ a))) Kbox ≤ (N k)^ML :=
    hd.engine_liftBound_power hN h2α.le (fun w => (hB w).le) hBpow hrL hTime hj a
  have hdelta1 : |delta| ≤ 1 := by
    rw [abs_of_pos hdelta]
    exact Submission.Obl.k4_compatible_pair_frame_preparation.Construction.delta_le_one hN1 hr0.le
  have hCoeff (Test : Po) (hDeg : Test.totalDegree ≤ 2)
      (hTestCoeff : ∀ b, |Test.coeff b| ≤ Ceng*(Aeng*Kc)^Ceng) (b : Fin 4 →₀ ℕ) :
      |(liftOrig Fr delta (B k (γ (atl.Χ a))) Kbox Test).coeff b| ≤ (N k)^MB :=
    engine_lift_coefficients Fr hN (zero_le_one.trans hC) hNC (by positivity)
      (by positivity : 0 ≤ Kc) hAFormat (le_rfl : Kc ≤ (N k)^MK) hdelta1 hLift
      Test hDeg hTestCoeff b
  have hEvents (p : Ev) (hp : p ∈ Source) :
      p.1 ∈ Lines ∧ p.2 ∈ Icc ((j (atl.Χ a) : ℝ)/(2 : ℝ)^T atl.i)
        (((j (atl.Χ a) : ℝ)+1)/(2 : ℝ)^T atl.i) := by
    have hchart := (hd.2.2.2.2.2.2.2.2.1 a).2.1
    have hinc := hchart.2.2.2.2.2.2.2.2.2.2.1 p (hSourceFH hp).1
    exact ⟨hSourceLines hp,hinc.2.2.1⟩
  have hRestored := restore (ν k (γ (atl.Χ a))) Fr delta (B k (γ (atl.Χ a))) Kbox
    Ceng Aeng Kc (eta^(1/Ceng)) width ((N k)^MB) (T atl.i) (j (atl.Χ a)) Lines Source
    rfl rfl hdelta (hB _) hw hRatio1 hC (by linarith only [hA4]) hRootRatio hSourceMeas hEvents
    hPair hCoeff
  refine ⟨a,code,Source,Lines,Cr,(N k)^MB,hSourceMeas,hSourceFH,hFloor,hAvoid,?_,
    hCr0,hCr,le_rfl,hRestored⟩
  intro p hp
  exact hCoarse p.1 (hSourceLines hp) p.2 (hEvents p hp).2

end
end Submission.Obl.k4_profile_adapted_degree_reduction
