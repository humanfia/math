import Submission.Obl.k4_profile_adapted_degree_reduction.ActualGeometryPart
import Submission.Obl.k4_profile_adapted_degree_reduction.ActualEnginePart
import Submission.Obl.k4_profile_adapted_degree_reduction.AssemblyGeometryFacts
import Submission.Obl.k4_profile_adapted_degree_reduction.AssemblyFacts
import Submission.Obl.k4_profile_adapted_degree_reduction.ReturnGeometryNumerics
import Submission.Obl.k4_profile_adapted_degree_reduction.ReturnCutoff
import Submission.Obl.k4_profile_adapted_degree_reduction.ZeroWeightException

/-! The original heavy-source preparation, the actual engine and the core
geometry give the incoherent step, with every format and cutoff chosen
before the future path. The original incidence law is preserved throughout. -/

namespace Submission.Obl.k4_profile_adapted_degree_reduction.IndependentAssembly
open Set MeasureTheory Filter MvPolynomial
open IncoherentAssembly
open Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
open scoped ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
attribute [local instance] MarkGeometry.fintypeI

/-- The two uniform interfaces close the literal incoherent step. -/
theorem incoherent_step_of_parts (engine : EnginePart) (geometry : GeometryPart) :
    Incoherent.IncoherentStep := by
  classical
  intro hmk cc hcc d₁ κ₁ S η ρ hd₁ hd₁1 hκ₁ hκ₁1 hS hη hρ hdρ q hq e he he8
  obtain ⟨CB,cB,hCB,hcB,hEngine⟩ := engine hmk q hq
  obtain ⟨Dc,hGeomD⟩ := geometry q hq d₁ κ₁ S η ρ e hd₁ hd₁1 hκ₁ hκ₁1 hS hη hρ hdρ he he8
  obtain ⟨Cmk,hCmk,hMK⟩ := hmk 3 (by norm_num) (by norm_num)
  have hFiniteMK : Submission.Lib.K4ContinuousKakeya.FiniteMK 3 Cmk := hMK
  let Hq : ℝ := coarseGroupMassPower q
  have hHq : 0 ≤ Hq := Nat.cast_nonneg _
  let b0 := (1-d₁)*ρ/64
  have hb0 : 0 < b0 := by dsimp [b0]; positivity
  let Cstep := Hq+3*CB+2
  have hCstep : 0 < Cstep := by dsimp [Cstep]; positivity
  let step := min 1 (min cB (b0/Cstep))
  have hstep : 0 < step := by dsimp [step]; positivity
  have hstep1 : step ≤ 1 := min_le_left _ _
  have hstepB : step ≤ cB := (min_le_right _ _).trans (min_le_left _ _)
  have hstepBudget : Cstep*step ≤ b0 := by
    have hh : step ≤ b0/Cstep := (min_le_right _ _).trans (min_le_right _ _)
    have hh' := (le_div_iff₀ hCstep).mp hh
    nlinarith only [hh']
  refine ⟨Dc,?_⟩
  intro D hD J hJ hjet
  obtain ⟨e0G,he0G,hGeomGrid⟩ := hGeomD D hD J hJ hjet step hstep hstep1
  obtain ⟨e0A,he0A,hPrepGrid⟩ := large_tail_coarse_original_preparation_with_level_preparation
    q (by omega) Cmk hCmk.le hFiniteMK hκ₁ hκ₁1 hS hη he he8 hstep hstep1
  let e0 := min e0A (min e0G (cB*e*κ₁^3))
  let θ := min (1/100) (b0/144)
  have he0 : 0 < e0 := by dsimp [e0]; positivity
  have hθ : 0 < θ := by dsimp [θ]; positivity
  refine ⟨step,e/2,e0,θ,hstep,hstep1,by positivity,le_rfl,he0,hθ,?_⟩
  intro m s gain δ₀ u0 hgrid hδθ hgain0 hge N K L dd W ω ν E P B f g G hpb hprof Mp Dp Mf Df
  have hgain : 0 < gain := hgrid.2.1
  have hδ : 0 < δ₀ := hgrid.2.2.2.1
  have hδg : δ₀ ≤ gain/100 := hgrid.2.2.2.2.2.2.2.2.2.1
  have hL : 0 < L := hpb.2.2.2.1
  have hNto : Tendsto N atTop atTop := hpb.2.1
  have hgainA : gain ≤ e0A := hgain0.trans (min_le_left _ _)
  have hgainG : gain ≤ e0G := hgain0.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hgainB : gain ≤ cB*e*κ₁^3 := hgain0.trans ((min_le_right _ _).trans (min_le_right _ _))
  let gS := step*(gain*L)
  let budget := (1-d₁)*(ρ*gain*L)/64
  have hgS : 0 < gS := by dsimp [gS]; positivity
  have hb : 0 < budget := by dsimp [budget]; positivity
  have hbEq : budget=b0*(gain*L) := by dsimp [budget,b0]; ring
  have hgBudget : (Hq+3*CB+1)*gS ≤ 3*budget/2 := by
    have hh := mul_le_mul_of_nonneg_right hstepBudget (mul_nonneg hgain.le hL.le)
    have hh' : (Hq+3*CB+1)*gS ≤ Cstep*step*(gain*L) := by
      dsimp only [gS,Cstep]
      nlinarith only [mul_nonneg hstep.le (mul_nonneg hgain.le hL.le)]
    rw [hbEq]
    nlinarith only [hh,hh',mul_pos hb0 (mul_pos hgain hL)]
  have hδBudget : 18*(δ₀*L) ≤ budget/8 := by
    have hθb : θ ≤ b0/144 := min_le_right _ _
    have hh : δ₀ ≤ b0*gain/144 := by nlinarith only [hδθ,hθb,hgain]
    have hhL := mul_le_mul_of_nonneg_right hh hL.le
    rw [hbEq]
    nlinarith only [hhL]
  obtain ⟨MB,hEngineAlpha⟩ := hEngine κ₁ S η ρ e step hκ₁ hκ₁1 hS hη he he8 hstep hstepB
    m s gain δ₀ u0 hgrid hgainB N K L dd W ω ν E P B f g G hpb Mp Dp Mf Df
  obtain ⟨lamG,hlamG,hGeomLoss⟩ := hGeomGrid m s gain δ₀ u0 hgrid hgainG
    N K L dd W ω ν E P B f g G hpb hprof Mp Dp Mf Df
  refine ⟨0,0,MB,0,?_⟩
  intro Mi Di hMi hDi τ hτ α2 hα2 hα21 αMax hαMax
  let τp := min τ (min lamG budget)
  have hτp : 0 < τp := by dsimp [τp]; positivity
  have hτpτ : τp ≤ τ := min_le_left _ _
  have hτplam : τp ≤ lamG := (min_le_right _ _).trans (min_le_left _ _)
  have hτpb : τp ≤ budget := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨αG,hαG,hGeomAlpha⟩ := hGeomLoss τp τp hτp hτplam hτp hτplam
  let aMax := min αMax (min αG (min (cB*gS/2) (budget/80000)))
  have haMax : 0 < aMax := by dsimp [aMax]; positivity
  obtain ⟨α,hα,hα1,hαmax,hαg,σ,hσ,hσ2,kA,hPrep⟩ :=
    hPrepGrid m s gain δ₀ u0 hgrid hgainA hge N K L dd W ω ν E P B f g G hpb
      Mp Dp Mf Df aMax haMax
  have hαM : α ≤ αMax := hαmax.trans (min_le_left _ _)
  have hαG' : α ≤ αG := hαmax.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hαB' : 2*α ≤ cB*gS := by
    have hh := hαmax.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    linarith only [hh]
  have hαb : α ≤ budget/80000 :=
    hαmax.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨kB,hEnginePath⟩ := hEngineAlpha α hα hαB'
  obtain ⟨kG,hGeomPath⟩ := hGeomAlpha α hα hαG'
  have hDen : 0 < 1-(2 : ℝ)^(-((1-d₁)/2)) := by
    have hh : (2 : ℝ)^(-((1-d₁)/2)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    linarith only [hh]
  have hR : 64*budget ≤ ρ*gain*L := by
    dsimp only [budget]
    nlinarith only [mul_nonneg hd₁ (mul_nonneg (mul_nonneg hρ.le hgain.le) hL.le)]
  have hCrExp : CB*gS < ρ*gain*L :=
    ReturnCutoff.engine_exponent_lt hb hR hHq hgS.le hgBudget
  obtain ⟨kC,hCutoff⟩ := ReturnCutoff.exists_return_cutoff hNto hpb.2.2.1.2 hb hCrExp
    (122500*65536000*16*5/(1-(2 : ℝ)^(-((1-d₁)/2))))
  refine ⟨α,hα,hα1,hαM,σ,hσ,max kA (max kB (max kG kC)),?_⟩
  intro k hk r T nw κ C lev par γ j c u Q R A F lst hpath H hH hHm atl hat keep hhigh hmass hno
  have hkA : kA ≤ k := (le_max_left _ _).trans hk
  have hkB : kB ≤ k := (le_max_left _ _).trans ((le_max_right _ _).trans hk)
  have hkG : kG ≤ k := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hk))
  have hkC : kC ≤ k := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hk))
  obtain ⟨hN2,hRound,hK,hBig,hLoss⟩ := hCutoff k hkC
  have hN : 1 ≤ N k := by linarith only [hN2]
  have hNgt : 1 < N k := by linarith only [hN2]
  have hN0 : 0 < N k := by linarith only [hN2]
  have hκ : 0 < κ := zero_lt_one.trans_le hpath.1
  have hω : ∀ w, 0 ≤ ω k w := (problem_original_world_facts hpb k).2.1
  have hB : ∀ w, 0 < B k w := (problem_original_world_facts hpb k).2.2.2.1
  have hK0 : 0 ≤ K k := zero_le_one.trans (hpb.2.2.1.1 k)
  have hκα : κ ≤ N k^(2*α) := hpath.2.1.trans (Real.rpow_le_rpow_of_exponent_le hN hσ2)
  have hκb : κ ≤ N k^budget := hκα.trans (Real.rpow_le_rpow_of_exponent_le hN (by linarith only [hαb,hb]))
  have hEmptyMeas : ∀ (i : Fin m) (w : Fin (W k)), MeasurableSet (∅ : Set Ev) := fun _ _ => MeasurableSet.empty
  have hEmptyMass : ∀ i : Fin m, (∑ w : Fin (W k), ENNReal.ofReal (ω k w)*originalLaw (ν k) (E k) w ∅) ≤
      ENNReal.ofReal (N k^(-400*α)) := by intro i; simp
  obtain ⟨hMask,hMaskHigh,_⟩ := hPrep k hkA r T nw κ C lev par γ j c u Q R A F lst hpath H
    (fun w => (hH w).1) (fun w => (hH w).2) atl hat keep hhigh hmass
    (fun _ _ => ∅) hEmptyMeas hEmptyMass (fun _ => 1) (fun _ => one_pos)
  let masked := atl.mask keep
  have hclock := clock_lower hpath hNgt hMask.1
  have hgκ : gain ≤ κ₁/100 := by nlinarith only [hge,he8,sq_nonneg (κ₁-1),hκ₁,hκ₁1]
  have hδκ : δ₀ ≤ κ₁/10000 := by linarith only [hδg,hgκ]
  have hclockB : κ₁*L/8 ≤ Real.log ((2 : ℝ)^T masked.i)/Real.log (N k) := by
    have hh : κ₁/8 ≤ κ₁*s masked.i-δ₀ := by nlinarith only [hMask.2.1,hκ₁,hδκ]
    have hhL := mul_le_mul_of_nonneg_right hh hL.le
    dsimp only [masked] at *
    nlinarith only [hhL,hclock]
  obtain ⟨meshCeiling,hMeshCeiling,hRestore⟩ := hEnginePath k hkB r T nw κ C lev par γ j c u Q R A F lst
    σ hσ2 hpath H (fun w => (hH w).1) (fun w => (hH w).2) masked hMask hclockB hMaskHigh
  obtain ⟨extraG,hExtraMeas,hExtraMass,hMarks⟩ := hGeomPath k hkG r T nw κ C lev par γ j c u Q R A F lst
    σ hσ2 hpath H (fun w => (hH w).1) (fun w => (hH w).2) masked hMask
  let extraBad := fun (i : Fin m) (w : Fin (W k)) => extraG i w ∪ zeroWeightException (ω k) w
  have hExtraMeas' : ∀ i w, MeasurableSet (extraBad i w) := fun i w =>
    (hExtraMeas i w).union (measurableSet_zeroWeightException (ω k) w)
  have hExtraMass' : ∀ i, (∑ w,ENNReal.ofReal (ω k w)*originalLaw (ν k) (E k) w (extraBad i w)) ≤
      ENNReal.ofReal (N k^(-400*α)) := by
    intro i
    apply (union_zeroWeightException_weighted_mass_le (ω k) (originalLaw (ν k) (E k)) (extraG i) (hExtraMass i)).trans
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le hN (by linarith only [hα]))
  obtain ⟨_,_,hPrepared⟩ := hPrep k hkA r T nw κ C lev par γ j c u Q R A F lst hpath H
    (fun w => (hH w).1) (fun w => (hH w).2) atl hat keep hhigh hmass extraBad hExtraMeas' hExtraMass'
    (fun _ => meshCeiling) (fun _ => hMeshCeiling)
  rcases hPrepared with hcoherent | hheavy
  · exact False.elim (hno (by
      simpa only [show (32 : ℝ)*(2*α)=64*α by ring,gS,mul_assoc] using hcoherent))
  obtain ⟨iFine,hiFine,hgap,hgap',hdeep,bad,hbadMeas,hbadBase,mesh,width,hmesh,hmeshCeil,
    hwidthLo,hwidthHi,hSource⟩ := hheavy
  have hQuery := AssemblyGeometryFacts.query_bounds hκ₁ hκ₁1 hgain hδ.le hδg he he8 hge hL
    hMask.2.1 hMask.2.2.1 hgap hgap' (hpath.2.2.2.2.1 masked.i hMask.1).1
    (hpath.2.2.2.2.1 iFine iFine.isLt).1 hclock
  let query := min L ((s iFine+gain+δ₀)*L)
  let ag := (query-r iFine)/L
  obtain ⟨hQueryEq,_,hQueryLo,hQueryHi,hag,hag8,hroom,hclassDepth,hQuery0,hQueryL,hrFineL,hFitDepth⟩ := hQuery
  change r iFine+ag*L=query at hclassDepth
  obtain ⟨a,code,Source,LinesH,Cr,Mcoef,hSm,hSF,hSourceMass,hAvoid,hClass,hCr,hCrBound,hFormat,hRestored⟩ :=
    hRestore bad mesh width (N k^(-Hq*gS)) (N k^(-f query-min (S*(min gS (η*L)/2)/100) gS))
      (N k^((Hq+5)*gS)) query hmesh (hmeshCeil.trans (min_le_right _ _)) hQueryLo hQueryHi hQueryL hwidthLo hwidthHi hSource
  have hSourcePos : originalLaw (ν k) (E k) (γ (masked.Χ a)) Source ≠ 0 := by
    have hdQ := abs_pos.mpr (atlas_det_ne hMask a)
    exact ne_of_gt (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by positivity)) hSourceMass)
  have hWeight : 0 < ω k (γ (masked.Χ a)) := positive_weight_of_avoids_zeroWeightException
    (hω _) (nonempty_of_measure_ne_zero hSourcePos) (fun z hz hzero => hAvoid z hz
      (hbadBase _ (Or.inr (Or.inr hzero))))
  have hPrecision := AssemblyGeometryFacts.class_precision (α := 2*α) hN hFitDepth hwidthHi
  obtain ⟨theta,MG,hMGbad,hMGclass,hTheta,hCard,hSlab⟩ := hMarks iFine hiFine hgap hgap' hdeep hrFineL
    a hWeight ag width (2+N k^(2*α)) hag hag8 hroom
    (by simpa only [hclassDepth] using hwidthLo) (by simpa only [hclassDepth] using hwidthHi)
    (by positivity) (by linarith only [Real.rpow_nonneg hN0.le (2*α)]) (by simpa only [AtlasData.originalFitError,hclassDepth] using hPrecision)
    (fun b => path_det_ne hpath b) hκ
  letI : Fintype MG.I := MG.fintypeI
  have hThetaPos : 0 < theta := (Real.rpow_pos_of_pos hN0 _).trans_le hTheta
  have hThetaInv : theta⁻¹ ≤ N k^budget := by
    calc
      _ ≤ (N k^(-budget))⁻¹ := inv_anti₀ (Real.rpow_pos_of_pos hN0 _) hTheta
      _ = _ := by rw [← Real.rpow_neg hN0.le,neg_neg]
  have hTle : T masked.i ≤ T iFine := by
    have h1 : 1 ≤ N k^(masked.β*L+|nw masked.i|+4*(2*α)) :=
      Real.one_le_rpow hN (by nlinarith only [hMask.2.2.2.1,hL,abs_nonneg (nw masked.i),hα])
    have hpow : (2 : ℝ)^T masked.i ≤ (2 : ℝ)^T iFine :=
      (le_mul_of_one_le_right (by positivity) h1).trans hdeep
    by_contra hh
    have hlt : T iFine < T masked.i := by omega
    exact (not_lt_of_ge hpow) (pow_lt_pow_right₀ (by norm_num : (1 : ℝ)<2) hlt)
  let p := OriginalPathBridge.path r T nw κ lev j par γ c u Q R A F lst
  let data := OriginalDataBridge.problem N K L dd W ω ν E P B f g G
  have hp : p.Valid 0 (N k) L (ω k) (ν k) (E k) (B k) f κ₁ m s δ₀ Mp Dp σ := OriginalPathBridge.valid hpath
  have hSmall : 2*(2*Cr) ≤ N k^(ρ*gain*L+τ) := by
    apply (show 2*(2*Cr) ≤ N k^(ρ*gain*L) by simpa only [show (2 : ℝ)*(2*Cr)=4*Cr by ring] using hLoss Cr hCrBound).trans
    apply Real.rpow_le_rpow_of_exponent_le hN
    linarith only [hτ]
  have hFormatMi : Mcoef ≤ N k^Mi := hFormat.trans (by
    rw [← Real.rpow_natCast,← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hN (by exact_mod_cast hMi))
  have hkey := actual_hkey_from_geometry_budgets p (N := N k) (b := budget) (α := 2*α)
    (τp := τp) (loss := τp) (δ₀ := δ₀) (L := L) (g := gS) (Hq := Hq) (CB := CB)
    (nwi := nw masked.i) (fQ := f query) (ζ := min (S*(min gS (η*L)/2)/100) gS) (d₁ := d₁)
    (Kworld := K k) (K := K k) (θ := theta) (Cr := Cr) (nI := (Fintype.card MG.I : ℝ))
    hN hb (by positivity) hd₁1.le hCard hpath.1 hκb hK0 hK hK0 hK hThetaPos hThetaInv
    (by positivity) hSlab hCr hCrBound rfl rfl (min_le_right _ _) (by
      have hh := (hpath.2.2.2.2.1 masked.i hMask.1).2.2.2.2.1
      simpa only [zero_mul,sub_zero] using (abs_le.mp hh).2)
    hτpb hτp.le hτpb (by linarith only [hαb,hb]) hδBudget hgS.le hCB hgBudget hDen hBig
  have hb32 : 32*budget=(1-d₁)*(ρ*(gain*L))/2 := by dsimp [budget]; ring
  have hCD := cd_of_heavy_restoration (d := data) (ag := ag) (Mc := Mi)
    (cc := cc) (J := J) (D' := D) (τcd := τ) (pad := budget) (Kc := K k)
    (thr := N k^(-Hq*gS)) (dens := N k^(-f query-min (S*(min gS (η*L)/2)/100) gS)) (OriginalDataBridge.problem_valid hpb) hp
    (fun w => (hH w).2) hMask hN hB hκα a iFine hiFine iFine.isLt hdeep hTle code Source hSm hSF
    (by positivity) (by positivity) (by simpa only [data,p,OriginalDataBridge.problem,OriginalPathBridge.path,originalLaw,
      Submission.Obl.k4_balanced_native_packet_transport.UWE.Problem.incidenceMeasure,mul_assoc] using hSourceMass) (bad _) (fun z hz => hAvoid z hz) hCr
    (by
      have hpos : 0 < δ (N k) query := by unfold δ; positivity
      exact hpos.trans_le hwidthLo)
    hRestored hFormatMi MG (fun z hz => hbadBase _ (Or.inr (Or.inl (hMGbad hz))))
    (fun z hz => hMGclass code z (hSF hz).1 (hClass z hz)) hag hag8 hroom hrFineL
    (by simpa only [data,p,OriginalDataBridge.problem,OriginalPathBridge.path,hclassDepth] using hwidthLo) (by simpa only [data,p,OriginalDataBridge.problem,OriginalPathBridge.path,hclassDepth] using hwidthHi)
    hτpτ hSmall hd₁ hd₁1 hτp.le hprof (by simpa only [data,p,OriginalDataBridge.problem,OriginalPathBridge.path,hclassDepth] using hQuery0)
    (by simpa only [data,p,OriginalDataBridge.problem,OriginalPathBridge.path,hclassDepth] using hQueryL) hτp hb.le hRound (ae_planarVelocity_le hpb k _)
    hK0 hThetaPos hWeight (by
      simpa only [data,p,OriginalDataBridge.problem,OriginalPathBridge.path,hclassDepth,← hb32,mul_assoc] using hkey)
  exact Or.inl (Or.inr hCD)

/-- The checked original core geometry removes the geometric interface. -/
theorem incoherent_step_of_engine (engine : EnginePart) : Incoherent.IncoherentStep :=
  incoherent_step_of_parts engine ActualGeometryPart.geometry_part

/-- The literal frozen degree-reduction statement from the uniform engine. -/
theorem statement_of_engine (engine : EnginePart) : Statement :=
  Incoherent.statement_of_incoherent (incoherent_step_of_engine engine)

/-- All inputs are supplied by the checked original-source constructions. -/
theorem incoherent_step : Incoherent.IncoherentStep :=
  incoherent_step_of_engine IncoherentAssembly.engine_part

/-- The exact frozen degree-reduction statement, with no remaining interface. -/
theorem statement : Statement :=
  statement_of_engine IncoherentAssembly.engine_part

end
end Submission.Obl.k4_profile_adapted_degree_reduction.IndependentAssembly
