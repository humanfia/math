import Submission.Obl.k4_profile_adapted_degree_reduction.NativeCoarseStep
import Submission.Obl.k4_profile_adapted_degree_reduction.CoarsePowerBudget
import Submission.Obl.k4_profile_adapted_degree_reduction.CoarseOriginalCuts
import Submission.Obl.k4_profile_adapted_degree_reduction.CoarseQueryScales
import Submission.Obl.k4_profile_adapted_degree_reduction.DeepOriginalLevel
import Submission.Obl.k4_profile_adapted_degree_reduction.LargeTailPreparationNumerics

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open Set MeasureTheory Filter

noncomputable section

set_option maxHeartbeats 1200000 in
/-- Full ORIGINAL-problem preparation at an arbitrarily small fixed
fraction of the advertised gain. All queries are in a fixed finite menu;
all mass, witnesses, MK filling and normalized caps are derived from pb,
Psi and the literal higher-tail atlas, with the frozen quantifier order. -/
theorem large_tail_coarse_original_preparation_with_level_preparation (q : ℕ) (hq : 2 ≤ q)
    (Cmk : ℝ) (hCmk : 0 ≤ Cmk) (hMK : Submission.Lib.K4ContinuousKakeya.FiniteMK 3 Cmk)
    {κ₁ S η ρ e step : ℝ} (hκ₁ : 0 < κ₁) (hκ₁1 : κ₁ ≤ 1)
    (hS : 0 < S) (hη : 0 < η) (he : 0 < e) (he8 : e ≤ 1/8)
    (hstep0 : 0 < step) (hstep1 : step ≤ 1) :
    ∃ e0 : ℝ, 0 < e0 ∧ ∀ (m : ℕ) (s : ℕ → ℝ) (gain δ₀ u0 : ℝ),
      Ο κ₁ ρ m s gain δ₀ u0 → gain ≤ e0 → gain ≤ e*κ₁^2/64 →
    ∀ N K L d W ω ν E P B f g G, pb N K L d S η W ω ν E P B f g G →
    let gStep := step*(gain*L)
    let uAng := min gStep (η*L)/2
    let ζ := min (S*uAng/100) gStep
    let queryDepth := fun i : Fin m => min L ((s i+gain+δ₀)*L)
    ∀ Mp Dp Mf Df : ℕ, ∀ αMax : ℝ, 0 < αMax →
    ∃ α : ℝ, 0 < α ∧ α ≤ 1 ∧ α ≤ αMax ∧ 2*α ≤ gStep/100 ∧
    ∃ σ : ℝ, 0 < σ ∧ σ ≤ 2*α ∧
    ∃ k₀ : ℕ, ∀ k, k₀ ≤ k →
    ∀ r T nw κ C lev par γ j c uChart Q R A F lst,
      Ψ (N k) L (W k) (ω k) (ν k) (E k) (B k) f κ₁ m s δ₀ Mp Dp σ r T nw κ C
        lev par γ j c uChart Q R A F lst →
    ∀ H : Fin (W k) → Set Ev, (∀ w, MeasurableSet (H w)) →
    (∀ w, H w ⊆ {p | ∃ b : Fin C, lev b = m-1 ∧ γ b = w ∧ p ∈ F b}) →
    ∀ dd : AtlasData (W k) C,
      dd.Valid (N k) L (W k) (ω k) (ν k) (E k) (B k) m s r T nw gain κ Mf Df q α e
        C lev γ j R A F H →
    ∀ keep : Fin dd.C₂ → Prop,
      (∀ b, keep b → δ (N k) (r dd.i+(e/2)*(Real.log ((2 : ℝ)^T dd.i)/Real.log (N k))) <
        4*2^q*(N k)^((2*q : ℝ)*α)*dd.higherMass T j b) →
      ENNReal.ofReal ((N k)^(-α)*κ⁻¹/32) ≤ (dd.mask keep).mass (ω k) (ν k) γ H →
    ∀ extraBad : Fin m → Fin (W k) → Set Ev, (∀ i w, MeasurableSet (extraBad i w)) →
      (∀ i, (∑ w,ENNReal.ofReal (ω k w)*originalLaw (ν k) (E k) w (extraBad i w)) ≤
        ENNReal.ofReal ((N k)^(-400*α))) →
    ∀ meshCeiling : Fin m → ℝ, (∀ i, 0 < meshCeiling i) →
    (dd.mask keep).Valid (N k) L (W k) (ω k) (ν k) (E k) (B k) m s r T nw gain κ
      Mf Df q (2*α) e C lev γ j R A F H ∧
      (∀ b, ((dd.mask keep).F₂ b).Nonempty →
        δ (N k) (r (dd.mask keep).i+(e/2)*(Real.log ((2 : ℝ)^T (dd.mask keep).i)/Real.log (N k))) <
          4*2^q*(N k)^((2*q : ℝ)*(2*α))*(dd.mask keep).higherMass T j b) ∧
      ((dd.mask keep).CoherentSource (N k) (32*(2*α)) κ ((1+2*(N k)^(2*α))/((N k)^(2*gStep)))
        T j γ H (ω k) (ν k) ∨
      ∃ iFine : Fin m, dd.i < iFine ∧
        4*gain/κ₁ ≤ s iFine-s dd.i ∧ s iFine-s dd.i ≤ 5*gain/κ₁ ∧
        (2 : ℝ)^T dd.i*(N k)^((dd.mask keep).β*L+|nw dd.i|+4*(2*α)) ≤ (2 : ℝ)^T iFine ∧
        ∃ bad : Fin (W k) → Set Ev, (∀ w, MeasurableSet (bad w)) ∧
          (∀ w, coarseOriginalBad (N k) L S uAng ζ (B k) f queryDepth (g k) (G k) w ∪ extraBad iFine w ⊆ bad w) ∧
          ∃ mesh width : ℝ, 0 < mesh ∧ mesh ≤ min ((N k)^(-(narrowPowerCost q : ℝ)*gStep)) (meshCeiling iFine) ∧
            δ (N k) (queryDepth iFine) ≤ width ∧ width ≤ 2*δ (N k) (queryDepth iFine) ∧
            (dd.mask keep).HeavyOriginalSource (N k) (2*α) e gStep q r T j γ R H (B k) (ν k) (E k)
              (δ (N k) L) mesh width ((N k)^(-(coarseGroupMassPower q : ℝ)*gStep))
              ((N k)^(-f (queryDepth iFine)-ζ))
              ((N k)^(((coarseGroupMassPower q : ℝ)+5)*gStep)) bad) := by
  let e0 := e*κ₁/(100*(narrowPowerCost q : ℝ))
  have hcost : 0 < (narrowPowerCost q : ℝ) := by unfold narrowPowerCost; positivity
  refine ⟨e0,by dsimp [e0]; positivity,?_⟩
  intro m s gain δ₀ u0 hgrid hgain0 hge N K L d W ω ν E P B f g G hp
  dsimp only
  obtain ⟨hgridFirst,hgain,hgain8,hδ,hδρ,heven,hm2,hs,hstep,hδg,hδu,hδρ100,hu0,hu0cap⟩ := hgrid
  have hL : 0 < L := hp.2.2.2.1
  let gainL := gain*L
  let gStep := step*gainL
  let uAng := min gStep (η*L)/2
  let ζ := min (S*uAng/100) gStep
  let depth := fun i : Fin m => min L ((s i+gain+δ₀)*L)
  let t := e*κ₁*L/10
  have hgL : 0 < gainL := mul_pos hgain hL
  have hg : 0 < gStep := mul_pos hstep0 hgL
  have hggain : gStep ≤ gainL := by dsimp [gStep]; nlinarith
  have hu : 0 < uAng := by dsimp [uAng]; positivity
  have hug : uAng ≤ gStep := by dsimp [uAng]; have hh := min_le_left gStep (η*L); linarith
  have huη : uAng ≤ η*L := by dsimp [uAng]; have hh := min_le_right gStep (η*L); nlinarith [mul_pos hη hL]
  have hζ : 0 < ζ := by dsimp [ζ]; positivity
  have hζOld : ζ ≤ S*uAng/100 := min_le_left _ _
  have hζg : ζ ≤ gStep := min_le_right _ _
  have hgap : (narrowPowerCost q : ℝ)*gStep < t :=
    (mul_le_mul_of_nonneg_left hggain hcost.le).trans_lt (narrow_time_gain_budget q he hκ₁ hL hgain0)
  have ht : 0 < t := by dsimp [t]; positivity
  have hoption := option_scale_bounds hκ₁ hκ₁1 hgain hgain8 hδ hδg he he8 hge
  have hgκ : gain ≤ κ₁/100 := by
    have hsκ : κ₁^2 ≤ κ₁ := by nlinarith
    nlinarith
  have hdepth : ∀ i, depth i ∈ Icc (0 : ℝ) L := by
    intro i
    have hsi : 0 ≤ s i := by rw [hs]; positivity
    exact ⟨le_min hL.le (mul_nonneg (by linarith) hL.le),min_le_left _ _⟩
  obtain ⟨cCut,hcCut,hcuts⟩ := problem_eventually_coarse_original_cuts hp hu huη hζ depth hdepth
  intro Mp Dp Mf Df αMax hαMax
  obtain ⟨a,ha,ha1,haτ,hag,hau,haball,hac,hagSmall⟩ :=
    exists_group_preparation_slack hg hu hαMax (by positivity : 0 < cCut/10) hS
  let α := a/2
  have hα : 0 < α := by dsimp [α]; positivity
  have hαa : 2*α = a := by dsimp [α]; ring
  have hball : 60*a+2*ζ < S*uAng := by linarith
  have hProto := eventually_native_coarse_step_below_mesh q hq Mf Df hg hgap ha ha1 hag hu hau hug hball
  have hsmall := eventually_coarse_census_small q Cmk ha.le hg (by linarith : a ≤ gStep)
  have hcap := eventually_coarse_normalized_cap_power q ha.le hg (by linarith : a ≤ gStep) hζg
  have hfitMargin : 0 < t-a := by
    have hcost1 : 1 ≤ (narrowPowerCost q : ℝ) := by
      exact_mod_cast (show 1 ≤ narrowPowerCost q by unfold narrowPowerCost; omega)
    have hgt : gStep ≤ (narrowPowerCost q : ℝ)*gStep := le_mul_of_one_le_left hg.le hcost1
    linarith only [hgap,hgt,hag,ha]
  have hpower : ∀ᶠ k in atTop, 2 ≤ (N k)^α := ((tendsto_rpow_atTop hα).comp hp.2.1).eventually_ge_atTop _
  have hfitPower : ∀ᶠ k in atTop, 8 ≤ (N k)^(t-a) :=
    ((tendsto_rpow_atTop hfitMargin).comp hp.2.1).eventually_ge_atTop _
  obtain ⟨k₀,hk₀⟩ := eventually_atTop.mp
    ((hp.2.1.eventually hProto).and (hcuts.and (hpower.and (hfitPower.and
      ((hp.2.1.eventually hsmall).and (hp.2.1.eventually hcap))))))
  refine ⟨α,hα,(by dsimp [α]; linarith),(by dsimp [α]; linarith),?_,α,hα,(by linarith),k₀,?_⟩
  · rw [hαa]
    exact hagSmall
  intro k hk r T nw κ C lev par γ j c uChart Q R A F lst hpath H hHm hH dd hd keep hhigh hmass
    extraBad hExtraMeas hExtraMass meshCeiling hMeshCeiling
  have hkFacts := hk₀ k hk
  have hN2 : 2 ≤ N k := hp.1 k
  have hN : 1 ≤ N k := by linarith
  have hN0 : 0 < N k := by linarith
  have hκ : 0 < κ := zero_lt_one.trans_le hpath.1
  obtain ⟨hprob,hω,hωsum,hB,hEm,hEs⟩ := problem_original_world_facts hp k
  letI : ∀ w, IsFiniteMeasure (originalLaw (ν k) (E k) w) := fun w => problem_original_law_finite hp k w
  have hMask := hd.mask_of_half_mass hN hκ.le (fun w => (hB w).le) hα.le hkFacts.2.2.1 keep hmass
  rw [hαa] at hMask
  have hMaskHigh := dd.mask_large_tail T j r keep hN hα.le hhigh
  rw [hαa] at hMaskHigh
  have hscales := hMask.original_path_scales hpath hN2 hL.le hκ₁ hκ₁1 hδ.le hoption.1 hoption.2.1 hoption.2.2
  have hwindow := hMask.original_fit_depth_le hpath hN2 hL.le hκ₁ hκ₁1 hδ.le hoption.2.1 hoption.2.2 he8
  have hprecision : t ≤ (e/2)*(Real.log ((2 : ℝ)^T (dd.mask keep).i)/Real.log (N k)) := by
    have hh := mul_le_mul_of_nonneg_left hscales.2.2.2.2.1 (show 0 ≤ e/2 by positivity)
    dsimp [t]
    nlinarith
  have hκa : κ ≤ (N k)^a := hpath.2.1.trans (Real.rpow_le_rpow_of_exponent_le hN (by dsimp [α]; linarith))
  obtain ⟨iFine,hiFine,hideep,hFineGap,hFineGap',hdeep⟩ := hMask.exists_deep_original_level hpath hN hL.le
    (by omega) hκ₁ hgain hgκ hδg (by nlinarith [hggain]) hs hgridFirst.2.2.2 hstep
  let iF : Fin m := ⟨iFine,hiFine⟩
  have hqueryBounds := coarse_query_depth_budget hκ₁ hκ₁1 hgain hgκ hδ.le hδg he he8 hge hL.le hMask.2.2.1
    hFineGap hFineGap' (hpath.2.2.2.2.1 (dd.mask keep).i hMask.1).1
    (hpath.2.2.2.2.1 iFine hiFine).1 hscales.2.2.2.2.1
  have hdepthEq : depth iF = (s iFine+gain+δ₀)*L := min_eq_right hqueryBounds.2.2.1
  have hfitWidth : 4*(dd.mask keep).originalFitError (N k) r T a e ≤ δ (N k) (depth iF) := by
    apply (dd.mask keep).original_fit_le_query r T hN _ hkFacts.2.2.2.1
    rw [hdepthEq]
    exact hqueryBounds.2.2.2
  have hqueryLaw w := hp.2.2.2.2.2.2.2.2.2.1 k w (depth iF) (hdepth iF).1 (hdepth iF).2
  let badOriginal := coarseOriginalBad (N k) L S uAng ζ (B k) f depth (g k) (G k)
  let badBase w := badOriginal w ∪ extraBad iF w
  have hbadMeas w : MeasurableSet (badBase w) := (hkFacts.2.1.1 w).union (hExtraMeas iF w)
  have hOriginalMass : (∑ w,ENNReal.ofReal (ω k w)*originalLaw (ν k) (E k) w (badOriginal w)) ≤
      ENNReal.ofReal ((N k)^(-200*a)) := by
    apply hkFacts.2.1.2.trans
    apply ENNReal.ofReal_le_ofReal
    exact Real.rpow_le_rpow_of_exponent_le hN (by linarith)
  have hExtraMass' : (∑ w,ENNReal.ofReal (ω k w)*originalLaw (ν k) (E k) w (extraBad iF w)) ≤
      ENNReal.ofReal ((N k)^(-200*a)) := by
    convert hExtraMass iF using 1 <;> congr 2 <;> dsimp [α] <;> ring
  have htwo : 2 ≤ (N k)^(100*a) := hkFacts.2.2.1.trans
    (Real.rpow_le_rpow_of_exponent_le hN (by dsimp [α]; linarith))
  have hbadMass : (∑ w,ENNReal.ofReal (ω k w)*originalLaw (ν k) (E k) w (badBase w)) ≤
      ENNReal.ofReal ((N k)^(-100*a)) := by
    calc
      _ ≤ ∑ w,ENNReal.ofReal (ω k w)*
          (originalLaw (ν k) (E k) w (badOriginal w)+originalLaw (ν k) (E k) w (extraBad iF w)) :=
        Finset.sum_le_sum (fun w _ => mul_le_mul' le_rfl (measure_union_le _ _))
      _ = _+_ := by simp only [mul_add,Finset.sum_add_distrib]
      _ ≤ ENNReal.ofReal ((N k)^(-200*a))+ENNReal.ofReal ((N k)^(-200*a)) :=
        add_le_add hOriginalMass hExtraMass'
      _ = ENNReal.ofReal (2*(N k)^(-200*a)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring
      _ ≤ ENNReal.ofReal ((N k)^(100*a)*(N k)^(-200*a)) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right htwo (by positivity))
      _ = _ := by rw [← Real.rpow_add hN0]; congr 2; ring
  have hresult := hkFacts.1 (meshCeiling iF) (hMeshCeiling iF) (dd.mask keep) hpath hMask hL.le hB hscales.1 hHm hH hwindow hprecision
    hMaskHigh hκ hκa hprob hω hωsum (problem_original_mass_le_one hp k)
    (fun w => g k w L) (fun w => (hp.2.2.2.2.2.2.2.2.2.1 k w L hL.le le_rfl).1)
    (fun w => (hp.2.2.2.2.2.2.2.2.2.1 k w L hL.le le_rfl).2)
    (fun w => G k w uAng) (fun w => (hp.2.2.2.2.2.2.2.2.2.2.1 k w uAng hu huη).1)
    (fun w => (hp.2.2.2.2.2.2.2.2.2.2.1 k w uAng hu huη).2)
    badBase hbadMeas hbadMass
    (fun w p hn => coarseOriginalBad_terminal_good _ _ _ _ _ _ _ _ _ _ w p (fun h => hn (Or.inl h)))
    iFine hiFine hideep hdeep (depth iF) (hpath.2.2.2.2.1 iFine hiFine).2.1.le
    (by rw [hdepthEq]; exact hqueryBounds.1)
    (Submission.Obl.k4_clean_cover_graph_atlas.delta_antitone hN (by rw [hdepthEq]; exact hqueryBounds.2.1)) hfitWidth
    (fun w => g k w (depth iF)) ((N k)^(-f (depth iF)-ζ)) ((N k)^(-f (depth iF)+ζ))
    (by positivity) (by positivity) (fun w => (hqueryLaw w).1) (fun w => (hqueryLaw w).2)
    (fun w p hn => coarseOriginalBad_query_good _ _ _ _ _ _ _ _ _ _ w p (fun h => hn (Or.inl h)) iF)
    Cmk hCmk hMK ((N k)^(-(coarseGroupMassPower q : ℝ)*gStep)) (by positivity) hkFacts.2.2.2.2.1
  rw [hαa]
  refine ⟨hMask,hMaskHigh,?_⟩
  rcases hresult with hnarrow | hheavy
  · exact Or.inl hnarrow
  · right
    obtain ⟨bad,hbad,hbase,hmassBad,mesh,width,hmesh,hmeshStrip,hwidth,hwidthMax,hSource⟩ := hheavy
    exact ⟨iF,hideep,hFineGap,hFineGap',hdeep,bad,hbad,hbase,mesh,width,hmesh,hmeshStrip,hwidth,hwidthMax,
      hSource.mono_cap (hkFacts.2.2.2.2.2 (f (depth iF)))⟩

set_option maxHeartbeats 400000 in
/-- Compatibility interface for a level-independent exception and ceiling. -/
theorem large_tail_coarse_original_preparation_with_extra_bad (q : ℕ) (hq : 2 ≤ q)
    (Cmk : ℝ) (hCmk : 0 ≤ Cmk) (hMK : Submission.Lib.K4ContinuousKakeya.FiniteMK 3 Cmk)
    {κ₁ S η ρ e step : ℝ} (hκ₁ : 0 < κ₁) (hκ₁1 : κ₁ ≤ 1)
    (hS : 0 < S) (hη : 0 < η) (he : 0 < e) (he8 : e ≤ 1/8)
    (hstep0 : 0 < step) (hstep1 : step ≤ 1) :
    ∃ e0 : ℝ, 0 < e0 ∧ ∀ (m : ℕ) (s : ℕ → ℝ) (gain δ₀ u0 : ℝ),
      Ο κ₁ ρ m s gain δ₀ u0 → gain ≤ e0 → gain ≤ e*κ₁^2/64 →
    ∀ N K L d W ω ν E P B f g G, pb N K L d S η W ω ν E P B f g G →
    let gStep := step*(gain*L)
    let uAng := min gStep (η*L)/2
    let ζ := min (S*uAng/100) gStep
    let queryDepth := fun i : Fin m => min L ((s i+gain+δ₀)*L)
    ∀ Mp Dp Mf Df : ℕ, ∀ αMax : ℝ, 0 < αMax →
    ∃ α : ℝ, 0 < α ∧ α ≤ 1 ∧ α ≤ αMax ∧ 2*α ≤ gStep/100 ∧
    ∃ σ : ℝ, 0 < σ ∧ σ ≤ 2*α ∧
    ∃ k₀ : ℕ, ∀ k, k₀ ≤ k →
    ∀ r T nw κ C lev par γ j c uChart Q R A F lst,
      Ψ (N k) L (W k) (ω k) (ν k) (E k) (B k) f κ₁ m s δ₀ Mp Dp σ r T nw κ C
        lev par γ j c uChart Q R A F lst →
    ∀ H : Fin (W k) → Set Ev, (∀ w, MeasurableSet (H w)) →
    (∀ w, H w ⊆ {p | ∃ b : Fin C, lev b = m-1 ∧ γ b = w ∧ p ∈ F b}) →
    ∀ dd : AtlasData (W k) C,
      dd.Valid (N k) L (W k) (ω k) (ν k) (E k) (B k) m s r T nw gain κ Mf Df q α e
        C lev γ j R A F H →
    ∀ keep : Fin dd.C₂ → Prop,
      (∀ b, keep b → δ (N k) (r dd.i+(e/2)*(Real.log ((2 : ℝ)^T dd.i)/Real.log (N k))) <
        4*2^q*(N k)^((2*q : ℝ)*α)*dd.higherMass T j b) →
      ENNReal.ofReal ((N k)^(-α)*κ⁻¹/32) ≤ (dd.mask keep).mass (ω k) (ν k) γ H →
    ∀ extraBad : Fin (W k) → Set Ev, (∀ w, MeasurableSet (extraBad w)) →
      (∑ w,ENNReal.ofReal (ω k w)*originalLaw (ν k) (E k) w (extraBad w)) ≤
        ENNReal.ofReal ((N k)^(-400*α)) →
    ∀ meshCeiling : ℝ, 0 < meshCeiling →
    (dd.mask keep).Valid (N k) L (W k) (ω k) (ν k) (E k) (B k) m s r T nw gain κ
      Mf Df q (2*α) e C lev γ j R A F H ∧
      (∀ b, ((dd.mask keep).F₂ b).Nonempty →
        δ (N k) (r (dd.mask keep).i+(e/2)*(Real.log ((2 : ℝ)^T (dd.mask keep).i)/Real.log (N k))) <
          4*2^q*(N k)^((2*q : ℝ)*(2*α))*(dd.mask keep).higherMass T j b) ∧
      ((dd.mask keep).CoherentSource (N k) (32*(2*α)) κ ((1+2*(N k)^(2*α))/((N k)^(2*gStep)))
        T j γ H (ω k) (ν k) ∨
      ∃ iFine : Fin m, dd.i < iFine ∧
        4*gain/κ₁ ≤ s iFine-s dd.i ∧ s iFine-s dd.i ≤ 5*gain/κ₁ ∧
        (2 : ℝ)^T dd.i*(N k)^((dd.mask keep).β*L+|nw dd.i|+4*(2*α)) ≤ (2 : ℝ)^T iFine ∧
        ∃ bad : Fin (W k) → Set Ev, (∀ w, MeasurableSet (bad w)) ∧
          (∀ w, coarseOriginalBad (N k) L S uAng ζ (B k) f queryDepth (g k) (G k) w ∪ extraBad w ⊆ bad w) ∧
          ∃ mesh width : ℝ, 0 < mesh ∧ mesh ≤ min ((N k)^(-(narrowPowerCost q : ℝ)*gStep)) meshCeiling ∧
            δ (N k) (queryDepth iFine) ≤ width ∧ width ≤ 2*δ (N k) (queryDepth iFine) ∧
            (dd.mask keep).HeavyOriginalSource (N k) (2*α) e gStep q r T j γ R H (B k) (ν k) (E k)
              (δ (N k) L) mesh width ((N k)^(-(coarseGroupMassPower q : ℝ)*gStep))
              ((N k)^(-f (queryDepth iFine)-ζ))
              ((N k)^(((coarseGroupMassPower q : ℝ)+5)*gStep)) bad) := by
  obtain ⟨e0,he0,hStrong⟩ := large_tail_coarse_original_preparation_with_level_preparation q hq Cmk hCmk hMK
    hκ₁ hκ₁1 hS hη he he8 hstep0 hstep1
  refine ⟨e0,he0,?_⟩
  intro m s gain δ₀ u0 hgrid hgain0 hgainE N K L d W ω ν E P B f g G hp
  dsimp only
  intro Mp Dp Mf Df αMax hαMax
  obtain ⟨α,hα,hα1,hαMax',hαg,σ,hσ,hσα,k₀,hPoint⟩ :=
    hStrong m s gain δ₀ u0 hgrid hgain0 hgainE N K L d W ω ν E P B f g G hp
      Mp Dp Mf Df αMax hαMax
  refine ⟨α,hα,hα1,hαMax',hαg,σ,hσ,hσα,k₀,?_⟩
  intro k hk r T nw κ C lev par γ j c uChart Q R A F lst hpath H hHm hH dd hd keep hhigh hmass
    extraBad hExtraMeas hExtraMass meshCeiling hMeshCeiling
  exact hPoint k hk r T nw κ C lev par γ j c uChart Q R A F lst hpath H hHm hH dd hd
    keep hhigh hmass (fun _ => extraBad) (fun _ => hExtraMeas) (fun _ => hExtraMass)
    (fun _ => meshCeiling) (fun _ => hMeshCeiling)



set_option maxHeartbeats 400000 in
/-- Compatibility interface without an additional original-law exception
or an extra mesh constraint. -/
theorem large_tail_coarse_original_preparation_with_metadata (q : ℕ) (hq : 2 ≤ q)
    (Cmk : ℝ) (hCmk : 0 ≤ Cmk) (hMK : Submission.Lib.K4ContinuousKakeya.FiniteMK 3 Cmk)
    {κ₁ S η ρ e step : ℝ} (hκ₁ : 0 < κ₁) (hκ₁1 : κ₁ ≤ 1)
    (hS : 0 < S) (hη : 0 < η) (he : 0 < e) (he8 : e ≤ 1/8)
    (hstep0 : 0 < step) (hstep1 : step ≤ 1) :
    ∃ e0 : ℝ, 0 < e0 ∧ ∀ (m : ℕ) (s : ℕ → ℝ) (gain δ₀ u0 : ℝ),
      Ο κ₁ ρ m s gain δ₀ u0 → gain ≤ e0 → gain ≤ e*κ₁^2/64 →
    ∀ N K L d W ω ν E P B f g G, pb N K L d S η W ω ν E P B f g G →
    let gStep := step*(gain*L)
    let uAng := min gStep (η*L)/2
    let ζ := min (S*uAng/100) gStep
    let queryDepth := fun i : Fin m => min L ((s i+gain+δ₀)*L)
    ∀ Mp Dp Mf Df : ℕ, ∀ αMax : ℝ, 0 < αMax →
    ∃ α : ℝ, 0 < α ∧ α ≤ 1 ∧ α ≤ αMax ∧ 2*α ≤ gStep/100 ∧
    ∃ σ : ℝ, 0 < σ ∧ σ ≤ 2*α ∧
    ∃ k₀ : ℕ, ∀ k, k₀ ≤ k →
    ∀ r T nw κ C lev par γ j c uChart Q R A F lst,
      Ψ (N k) L (W k) (ω k) (ν k) (E k) (B k) f κ₁ m s δ₀ Mp Dp σ r T nw κ C
        lev par γ j c uChart Q R A F lst →
    ∀ H : Fin (W k) → Set Ev, (∀ w, MeasurableSet (H w)) →
    (∀ w, H w ⊆ {p | ∃ b : Fin C, lev b = m-1 ∧ γ b = w ∧ p ∈ F b}) →
    ∀ dd : AtlasData (W k) C,
      dd.Valid (N k) L (W k) (ω k) (ν k) (E k) (B k) m s r T nw gain κ Mf Df q α e
        C lev γ j R A F H →
    ∀ keep : Fin dd.C₂ → Prop,
      (∀ b, keep b → δ (N k) (r dd.i+(e/2)*(Real.log ((2 : ℝ)^T dd.i)/Real.log (N k))) <
        4*2^q*(N k)^((2*q : ℝ)*α)*dd.higherMass T j b) →
      ENNReal.ofReal ((N k)^(-α)*κ⁻¹/32) ≤ (dd.mask keep).mass (ω k) (ν k) γ H →
    (dd.mask keep).Valid (N k) L (W k) (ω k) (ν k) (E k) (B k) m s r T nw gain κ
      Mf Df q (2*α) e C lev γ j R A F H ∧
      (∀ b, ((dd.mask keep).F₂ b).Nonempty →
        δ (N k) (r (dd.mask keep).i+(e/2)*(Real.log ((2 : ℝ)^T (dd.mask keep).i)/Real.log (N k))) <
          4*2^q*(N k)^((2*q : ℝ)*(2*α))*(dd.mask keep).higherMass T j b) ∧
      ((dd.mask keep).CoherentSource (N k) (32*(2*α)) κ ((1+2*(N k)^(2*α))/((N k)^(2*gStep)))
        T j γ H (ω k) (ν k) ∨
      ∃ iFine : Fin m, dd.i < iFine ∧
        4*gain/κ₁ ≤ s iFine-s dd.i ∧ s iFine-s dd.i ≤ 5*gain/κ₁ ∧
        (2 : ℝ)^T dd.i*(N k)^((dd.mask keep).β*L+|nw dd.i|+4*(2*α)) ≤ (2 : ℝ)^T iFine ∧
        ∃ bad : Fin (W k) → Set Ev, (∀ w, MeasurableSet (bad w)) ∧
          (∀ w, coarseOriginalBad (N k) L S uAng ζ (B k) f queryDepth (g k) (G k) w ⊆ bad w) ∧
          ∃ mesh width : ℝ, 0 < mesh ∧ mesh ≤ (N k)^(-(narrowPowerCost q : ℝ)*gStep) ∧
            δ (N k) (queryDepth iFine) ≤ width ∧ width ≤ 2*δ (N k) (queryDepth iFine) ∧
            (dd.mask keep).HeavyOriginalSource (N k) (2*α) e gStep q r T j γ R H (B k) (ν k) (E k)
              (δ (N k) L) mesh width ((N k)^(-(coarseGroupMassPower q : ℝ)*gStep))
              ((N k)^(-f (queryDepth iFine)-ζ))
              ((N k)^(((coarseGroupMassPower q : ℝ)+5)*gStep)) bad) := by
  obtain ⟨e0,he0,hStrong⟩ := large_tail_coarse_original_preparation_with_extra_bad q hq Cmk hCmk hMK
    hκ₁ hκ₁1 hS hη he he8 hstep0 hstep1
  refine ⟨e0,he0,?_⟩
  intro m s gain δ₀ u0 hgrid hgain0 hgainE N K L d W ω ν E P B f g G hp
  dsimp only
  intro Mp Dp Mf Df αMax hαMax
  obtain ⟨α,hα,hα1,hαMax',hαg,σ,hσ,hσα,k₀,hPoint⟩ :=
    hStrong m s gain δ₀ u0 hgrid hgain0 hgainE N K L d W ω ν E P B f g G hp
      Mp Dp Mf Df αMax hαMax
  refine ⟨α,hα,hα1,hαMax',hαg,σ,hσ,hσα,k₀,?_⟩
  intro k hk r T nw κ C lev par γ j c uChart Q R A F lst hpath H hHm hH dd hd keep hhigh hmass
  have hN : 1 ≤ N k := by linarith [hp.1 k]
  have hg : 0 < step*(gain*L) := mul_pos hstep0 (mul_pos hgrid.2.1 hp.2.2.2.1)
  have hstrip : (N k)^(-(narrowPowerCost q : ℝ)*(step*(gain*L))) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hN
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) hg.le)
  have hh := hPoint k hk r T nw κ C lev par γ j c uChart Q R A F lst hpath H hHm hH dd hd
    keep hhigh hmass (fun _ => ∅) (fun _ => MeasurableSet.empty) (by simp) 1 one_pos
  simpa only [union_empty,min_eq_left hstrip] using hh

set_option maxHeartbeats 400000 in
/-- The original source-preparation API, forgetting only the explicitly
exported higher-tail and deep-clock metadata of the stronger constructor. -/
theorem large_tail_coarse_original_preparation (q : ℕ) (hq : 2 ≤ q)
    (Cmk : ℝ) (hCmk : 0 ≤ Cmk) (hMK : Submission.Lib.K4ContinuousKakeya.FiniteMK 3 Cmk)
    {κ₁ S η ρ e step : ℝ} (hκ₁ : 0 < κ₁) (hκ₁1 : κ₁ ≤ 1)
    (hS : 0 < S) (hη : 0 < η) (he : 0 < e) (he8 : e ≤ 1/8)
    (hstep0 : 0 < step) (hstep1 : step ≤ 1) :
    ∃ e0 : ℝ, 0 < e0 ∧ ∀ (m : ℕ) (s : ℕ → ℝ) (gain δ₀ u0 : ℝ),
      Ο κ₁ ρ m s gain δ₀ u0 → gain ≤ e0 → gain ≤ e*κ₁^2/64 →
    ∀ N K L d W ω ν E P B f g G, pb N K L d S η W ω ν E P B f g G →
    let gStep := step*(gain*L)
    let uAng := min gStep (η*L)/2
    let ζ := min (S*uAng/100) gStep
    let queryDepth := fun i : Fin m => min L ((s i+gain+δ₀)*L)
    ∀ Mp Dp Mf Df : ℕ, ∀ αMax : ℝ, 0 < αMax →
    ∃ α : ℝ, 0 < α ∧ α ≤ 1 ∧ α ≤ αMax ∧ 2*α ≤ gStep/100 ∧
    ∃ σ : ℝ, 0 < σ ∧ σ ≤ 2*α ∧
    ∃ k₀ : ℕ, ∀ k, k₀ ≤ k →
    ∀ r T nw κ C lev par γ j c uChart Q R A F lst,
      Ψ (N k) L (W k) (ω k) (ν k) (E k) (B k) f κ₁ m s δ₀ Mp Dp σ r T nw κ C
        lev par γ j c uChart Q R A F lst →
    ∀ H : Fin (W k) → Set Ev, (∀ w, MeasurableSet (H w)) →
    (∀ w, H w ⊆ {p | ∃ b : Fin C, lev b = m-1 ∧ γ b = w ∧ p ∈ F b}) →
    ∀ dd : AtlasData (W k) C,
      dd.Valid (N k) L (W k) (ω k) (ν k) (E k) (B k) m s r T nw gain κ Mf Df q α e
        C lev γ j R A F H →
    ∀ keep : Fin dd.C₂ → Prop,
      (∀ b, keep b → δ (N k) (r dd.i+(e/2)*(Real.log ((2 : ℝ)^T dd.i)/Real.log (N k))) <
        4*2^q*(N k)^((2*q : ℝ)*α)*dd.higherMass T j b) →
      ENNReal.ofReal ((N k)^(-α)*κ⁻¹/32) ≤ (dd.mask keep).mass (ω k) (ν k) γ H →
    (dd.mask keep).Valid (N k) L (W k) (ω k) (ν k) (E k) (B k) m s r T nw gain κ
      Mf Df q (2*α) e C lev γ j R A F H ∧
      ((dd.mask keep).CoherentSource (N k) (32*(2*α)) κ ((1+2*(N k)^(2*α))/((N k)^(2*gStep)))
        T j γ H (ω k) (ν k) ∨
      ∃ iFine : Fin m, dd.i < iFine ∧
        4*gain/κ₁ ≤ s iFine-s dd.i ∧ s iFine-s dd.i ≤ 5*gain/κ₁ ∧
        ∃ bad : Fin (W k) → Set Ev, (∀ w, MeasurableSet (bad w)) ∧
          (∀ w, coarseOriginalBad (N k) L S uAng ζ (B k) f queryDepth (g k) (G k) w ⊆ bad w) ∧
          ∃ mesh width : ℝ, 0 < mesh ∧ mesh ≤ (N k)^(-(narrowPowerCost q : ℝ)*gStep) ∧
            δ (N k) (queryDepth iFine) ≤ width ∧ width ≤ 2*δ (N k) (queryDepth iFine) ∧
            (dd.mask keep).HeavyOriginalSource (N k) (2*α) e gStep q r T j γ R H (B k) (ν k) (E k)
              (δ (N k) L) mesh width ((N k)^(-(coarseGroupMassPower q : ℝ)*gStep))
              ((N k)^(-f (queryDepth iFine)-ζ))
              ((N k)^(((coarseGroupMassPower q : ℝ)+5)*gStep)) bad) := by
  obtain ⟨e0,he0,hStrong⟩ := large_tail_coarse_original_preparation_with_metadata q hq Cmk hCmk hMK
    hκ₁ hκ₁1 hS hη he he8 hstep0 hstep1
  refine ⟨e0,he0,?_⟩
  intro m s gain δ₀ u0 hgrid hgain0 hge N K L d W ω ν E P B f g G hp
  dsimp only
  intro Mp Dp Mf Df αMax hαMax
  obtain ⟨α,hα,hα1,hαMax',hαg,σ,hσ,hσα,k₀,hprep⟩ :=
    hStrong m s gain δ₀ u0 hgrid hgain0 hge N K L d W ω ν E P B f g G hp Mp Dp Mf Df αMax hαMax
  refine ⟨α,hα,hα1,hαMax',hαg,σ,hσ,hσα,k₀,?_⟩
  intro k hk r T nw κ C lev par γ j c uChart Q R A F lst hpath H hHm hH dd hd keep hhigh hmass
  obtain ⟨hvalid,higher,hresult⟩ := hprep k hk r T nw κ C lev par γ j c uChart Q R A F lst
    hpath H hHm hH dd hd keep hhigh hmass
  refine ⟨hvalid,?_⟩
  rcases hresult with hnarrow | hheavy
  · exact Or.inl hnarrow
  · right
    obtain ⟨iFine,hideep,hgap,hgap',hclock,bad,hbad,hbase,mesh,width,hm,hm',hw,hw',hsource⟩ := hheavy
    exact ⟨iFine,hideep,hgap,hgap',bad,hbad,hbase,mesh,width,hm,hm',hw,hw',hsource⟩

end
end Submission.Obl.k4_profile_adapted_degree_reduction
