import Submission.Obl.k4_profile_adapted_degree_reduction.AssemblyParts
import Submission.Obl.k4_profile_adapted_degree_reduction.OriginalPureGrid
import Submission.Obl.k4_profile_adapted_degree_reduction.OriginalGeometryPowers
import Submission.Obl.k4_profile_adapted_degree_reduction.OriginalEnvelopeBudget

namespace Submission.Obl.k4_profile_adapted_degree_reduction.ActualGeometryPart

open MeasureTheory Set Filter MvPolynomial
open scoped ENNReal
open Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
open Submission.Obl.k4_profile_adapted_degree_reduction.IncoherentAssembly
open Submission.Obl.k4_profile_adapted_degree_reduction.OriginalGeometryPowers
open Submission.Obl.k4_profile_adapted_degree_reduction.OriginalWorldMass

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000

set_option maxRecDepth 4096 in
theorem geometry_part : GeometryPart := by
  intro q hq d₁ κ₁ S η ρ e hd₁ hd₁1 hκ₁ hκ₁1 hS hη hρ hdρ he he8
  refine ⟨24*(24+q)+2,?_⟩
  intro D hD J hJ hjet step hstep hstep1
  refine ⟨1,by norm_num,?_⟩
  intro m s gain δ₀ u0 hgrid hgain1 N K L dd W ω ν E P B f g G hpb hlinear Mp Dp Mf Df
  have hgain : 0 < gain := hgrid.2.1
  have hδg : δ₀ ≤ gain/100 := hgrid.2.2.2.2.2.2.2.2.2.1
  have hL : 0 < L := hpb.2.2.2.1
  have hρ1 : ρ < 1 := by linarith only [hd₁,hdρ]
  let budget := (1-d₁)*(ρ*gain*L)/64
  have hbudget : 0 < budget := by dsimp [budget]; positivity
  let lam := budget/(2*((geometryPower J : ℝ)+100))
  have hlam : 0 < lam := by dsimp [lam]; positivity
  have hlamBudget : lam ≤ budget := by
    dsimp only [lam]
    exact div_le_self hbudget.le (by have hP : 0 ≤ (geometryPower J : ℝ) := Nat.cast_nonneg _; linarith)
  have hbudgetρ : budget ≤ ρ*gain*L/64 := by
    dsimp only [budget]
    nlinarith [mul_nonneg hd₁ (mul_nonneg (mul_nonneg hρ.le hgain.le) hL.le)]
  have hlamGain : 7*lam ≤ 3*gain*L := by
    have hρG := mul_le_mul_of_nonneg_right hρ1.le (mul_nonneg hgain.le hL.le)
    nlinarith only [hlamBudget,hbudgetρ,hρG,hlam]
  have hbase : 12*lam ≤ ρ*gain*L := by linarith only [hlamBudget,hbudgetρ,hlam]
  have hpower : (geometryPower J : ℝ)*lam ≤ budget := by
    have hden : 0 < 2*((geometryPower J : ℝ)+100) := by positivity
    have hid : ((geometryPower J : ℝ)+100)*lam=budget/2 := by dsimp [lam]; field_simp
    have hh := mul_le_mul_of_nonneg_right
      (by linarith : (geometryPower J : ℝ) ≤ (geometryPower J : ℝ)+100) hlam.le
    linarith only [hh,hid,hbudget]
  refine ⟨lam,hlam,?_⟩
  intro τ loss hτ hτlam hloss hlosslam
  let data := OriginalDataBridge.problem N K L dd W ω ν E P B f g G
  have hd : data.Valid S η := OriginalDataBridge.problem_valid hpb
  obtain ⟨c₀,hc₀,hpure⟩ := OriginalPureGrid.eventually_pure_grid hd hloss hτ
  obtain ⟨H₀,hH₀,hfactory⟩ := OriginalEnvelopePreparation.exists_envelope_constant
  let Hmin := max H₀ (max (64*(m : ℝ)) (slabDegreeConstant (max 2 q)))
  have henv : ∀ᶠ k in atTop, Hmin ≤ N k ^ lam :=
    ((tendsto_rpow_atTop hlam).comp hpb.2.1).eventually_ge_atTop Hmin
  refine ⟨min (lam/1000) (c₀/2000),by positivity,?_⟩
  intro α hα hαmax
  have hαlam : α ≤ lam/1000 := hαmax.trans (min_le_left _ _)
  have hαc : α ≤ c₀/2000 := hαmax.trans (min_le_right _ _)
  have htwo : ∀ᶠ k in atTop, 2 ≤ N k ^ (1200*α) :=
    ((tendsto_rpow_atTop (by positivity : 0 < 1200*α)).comp hpb.2.1).eventually_ge_atTop _
  apply Filter.eventually_atTop.mp
  filter_upwards [hpure,henv,htwo] with k hpurek henvk htwok
  intro r T nw κ C lev par γ j c u Q R A F lst σ hσ hpath H hHm hHfine atl hat
  let path := OriginalPathBridge.path r T nw κ lev j par γ c u Q R A F lst
  have hp : path.Valid 0 (N k) L (ω k) (ν k) (E k) (B k) f κ₁ m s δ₀ Mp Dp σ :=
    OriginalPathBridge.valid hpath
  let atlas := OriginalDataBridge.atlas path atl
  have ha : atlas.Valid (N k) L (ω k) (ν k) (E k) (B k) m s gain Mf Df q (2*α) e H :=
    OriginalDataBridge.atlas_valid hat
  have hN : 1 ≤ N k := (by norm_num : (1 : ℝ)≤2).trans (hpb.1 k)
  have hN0 : 0 < N k := zero_lt_one.trans_le hN
  let Henv := N k ^ lam
  have hHenv0 : 0 < Henv := Real.rpow_pos_of_pos hN0 _
  have hHenvH₀ : H₀ ≤ Henv := (le_max_left _ _).trans henvk
  have hHenv1936 : 1936 ≤ Henv := hH₀.trans hHenvH₀
  have hHenv729 : 729 ≤ Henv := by linarith only [hHenv1936]
  have hHenv1 : 1 ≤ Henv := by linarith only [hHenv1936]
  have hmH : 64*(m : ℝ) ≤ Henv := (le_max_left _ _).trans ((le_max_right _ _).trans henvk)
  have hdegreeH : slabDegreeConstant (max 2 q) ≤ Henv :=
    (le_max_right _ _).trans ((le_max_right _ _).trans henvk)
  have hαH : N k ^ (2*α) ≤ Henv := Real.rpow_le_rpow_of_exponent_le hN (by linarith only [hαlam,hα])
  have hκα : κ ≤ N k ^ (2*α) := hpath.2.1.trans (Real.rpow_le_rpow_of_exponent_le hN hσ)
  have hκH : path.κ ≤ Henv := hκα.trans hαH
  have hlossH : N k ^ loss ≤ Henv := Real.rpow_le_rpow_of_exponent_le hN hlosslam
  have hτH : N k ^ τ ≤ Henv := Real.rpow_le_rpow_of_exponent_le hN hτlam
  obtain ⟨Good,hGood,hGoodPure,hGoodBad⟩ := hpurek
  obtain ⟨hr,ht,⟨cuts⟩⟩ := hfactory hd hp ha hloss Good hGood hGoodPure hD hjet Henv
    hHenvH₀ hκH hlossH hτH
  have hcost := OriginalEnvelopeBudget.exception_cost_envelope hd cuts hHenv729 hmH hκH hαH hlossH hτH
  have hcutCost : worldMass data k (OriginalMarkGeometry.exception cuts) ≤ ENNReal.ofReal (N k ^ (-800*α)) := by
    have hInv : (Henv^2)⁻¹=N k ^ (-2*lam) := by
      dsimp only [Henv]
      rw [← Real.rpow_mul_natCast hN0.le,← Real.rpow_neg hN0.le]
      congr 1
      ring
    have hcPow : N k ^ (-c₀) ≤ N k ^ (-2000*α) :=
      Real.rpow_le_rpow_of_exponent_le hN (by linarith only [hαc])
    have hlPow : N k ^ (-2*lam) ≤ N k ^ (-2000*α) :=
      Real.rpow_le_rpow_of_exponent_le hN (by linarith only [hαlam,hα])
    have hTwoPow : 2*N k ^ (-2000*α) ≤ N k ^ (-800*α) := by
      apply two_mul_rpow_le hN0
      convert htwok using 1 <;> congr 1 <;> ring
    calc
      _ ≤ ENNReal.ofReal (N k ^ (-c₀))+ENNReal.ofReal (Henv^2)⁻¹ :=
        hcost.trans (add_le_add hGoodBad le_rfl)
      _ ≤ ENNReal.ofReal (N k ^ (-2000*α))+ENNReal.ofReal (N k ^ (-2000*α)) := by
        rw [hInv]
        exact add_le_add (ENNReal.ofReal_le_ofReal hcPow) (ENNReal.ofReal_le_ofReal hlPow)
      _ = ENNReal.ofReal (2*N k ^ (-2000*α)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring
      _ ≤ _ := ENNReal.ofReal_le_ofReal hTwoPow
  refine ⟨fun _ => OriginalMarkGeometry.exception cuts,
    fun _ w => OriginalMarkGeometry.exception_measurable cuts hGood w,fun _ => hcutCost,?_⟩
  intro iFine hideep hsGap hsGap' hclock hrFineL a hω ag width Ufit hag hag8 hroom hwidthLo hwidthHi
    hUfit hUfitUpper hprecision hp1 hκ
  have hdepthGap : r atl.i+3*gain*L ≤ r iFine := by
    have hri : |r atl.i-s atl.i*L| ≤ δ₀*L := (hp.level_bounds atlas.level ha.1).1
    have hrj : |r iFine-s iFine*L| ≤ δ₀*L := (hp.level_bounds iFine iFine.isLt).1
    have hs0 : 0 ≤ s iFine-s atl.i :=
      (div_nonneg (by positivity : 0 ≤ 4*gain) hκ₁.le).trans hsGap
    have hsMul := (div_le_iff₀ hκ₁).mp hsGap
    have hsScale := mul_le_mul_of_nonneg_left hκ₁1 hs0
    have hs4 : 4*gain ≤ s iFine-s atl.i := by nlinarith only [hsMul,hsScale]
    have hsL := mul_le_mul_of_nonneg_right hs4 hL.le
    have hdL := mul_le_mul_of_nonneg_right hδg hL.le
    have ho := (abs_le.mp hri).2
    have hf := (abs_le.mp hrj).1
    nlinarith only [hsL,hdL,ho,hf,mul_nonneg hgain.le hL.le]
  have hhiddenGap : 2*κ^2*(packetCoreNear κ*delta (N k) (r iFine)) ≤ delta (N k) (r atl.i) := by
    have hh := original_hidden_gap_from_envelope hN (by linarith only [hHenv1936]) hκ.le
      hκH hαH hdepthGap hlamGain
    apply le_trans ?_ hh
    unfold packetCoreNear
    have hsq := pow_le_pow_left₀ hκ.le hκα 2
    have hδ : 0 < delta (N k) (r iFine) := Submission.Lib.K4XInterface.gδ_pos _ _
    nlinarith [mul_le_mul_of_nonneg_right hsq (mul_nonneg (pow_nonneg hκ.le 4) hδ.le)]
  have hUfitH : Ufit ≤ 4*Henv^2 := by
    have hsq : Henv ≤ Henv^2 := by nlinarith only [hHenv1]
    nlinarith only [hUfitUpper,hαH,hHenv1,hsq]
  let MG := OriginalEnvelopeGeometry.geometry hd hp ha hloss hlam.le hHenv1936 hκH hlossH hτH
    hGood hGoodPure cuts hjet (by omega : 578 ≤ D) a iFine hideep hclock hrFineL hhiddenGap
    (fun w => by
      obtain ⟨Mν,Dν,hdata⟩ := hpb.2.2.2.2.2.2.2.2.1
      exact ((hdata k).2.2.2.1 w).2.1)
    hω Ufit hUfit hUfitH (fun code => (code : ℝ)*width) (ρ*gain*L) hbase
  have hV : N k ^ (12*lam) ≤ Henv^12 := by
    dsimp only [Henv]
    rw [← Real.rpow_mul_natCast hN0.le]
    apply le_of_eq
    congr 1
    ring
  have hcore := core_budgets (max 2 q) J hκ.le hHenv729 hκH hUfit hUfitH
    (Real.rpow_nonneg hN0.le (12*lam)) hV hdegreeH
  have hHPow : Henv^geometryPower J ≤ N k ^ budget := by
    dsimp only [Henv]
    rw [← Real.rpow_mul_natCast hN0.le]
    exact Real.rpow_le_rpow_of_exponent_le hN (by simpa only [mul_comm] using hpower)
  refine ⟨(Henv^preclassMarkedPower J)⁻¹,MG,Subset.refl _,?_,?_,?_,?_⟩
  · intro code z hz hfit
    change z ∈ atlas.counted a ∧
      |eval (point z.1 z.2) (OriginalPotentialCores.residual (path.test (atlas.original a))
        (atlas.potential a))-(code : ℝ)*width| ≤ Ufit*delta (N k) (r iFine)
    refine ⟨hz,?_⟩
    have hδ : δ (N k) (r iFine+ag*L) ≤ δ (N k) (r iFine) :=
      Submission.Obl.k4_clean_cover_graph_atlas.delta_antitone hN
      (le_add_of_nonneg_right (mul_nonneg (hgain.le.trans hag) hL.le))
    have hh := hfit.trans (hprecision.trans (mul_le_mul_of_nonneg_left hδ hUfit))
    simpa only [OriginalPotentialCores.residual,map_sub,eval_rename,Function.comp_def,
      atlas,path,OriginalDataBridge.atlas,OriginalPathBridge.path,point,delta,
      Submission.Obl.k4_quadratic_finite_greedy_cover.x,
      Submission.Obl.k4_quadratic_finite_greedy_cover.δ] using hh
  · have hInv : N k ^ (-budget) ≤ (Henv^preclassMarkedPower J)⁻¹ := by
      rw [Real.rpow_neg hN0.le]
      have hTheta : Henv^preclassMarkedPower J ≤ Henv^geometryPower J := by
        simpa only [inv_inv] using hcore.1
      have invBound (n : ℕ) (h : Henv ^ n ≤ N k ^ budget) :
          (N k ^ budget)⁻¹ ≤ (Henv ^ n)⁻¹ :=
        inv_anti₀ (pow_pos hHenv0 n) h
      exact invBound (preclassMarkedPower J) (hTheta.trans hHPow)
    exact hInv
  · exact hcore.2.1.trans hHPow
  · exact hcore.2.2.trans hHPow

end
end Submission.Obl.k4_profile_adapted_degree_reduction.ActualGeometryPart
