import Submission.Obl.k4_profile_adapted_degree_reduction.LargeTailCoarsePreparation
import Submission.Obl.k4_profile_adapted_degree_reduction.OriginalPacketPreparation

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open Set MeasureTheory Filter

noncomputable section

set_option maxHeartbeats 1600000 in
/-- Actual coarse-source preparation with original BASE-cell packet
menus and unchanged full-reference root-branch floors at the selected
fine level. All packet cleanup precedes source/window selection. Extra
level-dependent cuts and mesh ceilings remain available to the caller. -/
theorem large_tail_coarse_original_preparation_with_packet_data (q : ℕ) (hq : 2 ≤ q)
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
        ENNReal.ofReal ((N k)^(-800*α))) →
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
              ((N k)^(((coarseGroupMassPower q : ℝ)+5)*gStep)) bad ∧
            (dd.mask keep).OriginalPacketMenusAt (N k) (2*α) κ (queryDepth iFine) (δ (N k) L)
              mesh T lev j γ R (B k) F iFine bad ∧
            OriginalBranchFloorsAt (ν k) (E k) T lev γ R A F iFine
              (ENNReal.ofReal ((N k)^(-800*α)/4)) bad) := by
  obtain ⟨e0,he0,hStrong⟩ := large_tail_coarse_original_preparation_with_level_preparation
    q hq Cmk hCmk hMK hκ₁ hκ₁1 hS hη he he8 hstep0 hstep1
  refine ⟨e0,he0,?_⟩
  intro m s gain δ₀ u0 hgrid hgain0 hgainE N K L d W ω ν E P B f g G hp
  dsimp only
  have hgrid0 := hgrid
  obtain ⟨hFirst,hgain,hgain8,hδ,hδρ,heven,hm2,hs,hstep,hδg,hδu,hδρ100,hu0,hu0cap⟩ := hgrid
  have hL : 0 < L := hp.2.2.2.1
  have hoption := option_scale_bounds hκ₁ hκ₁1 hgain hgain8 hδ hδg he he8 hgainE
  have hgκ : gain ≤ κ₁/100 := by
    have hsκ : κ₁^2 ≤ κ₁ := by nlinarith
    nlinarith
  let depth := fun i : Fin m => min L ((s i+gain+δ₀)*L)
  intro Mp Dp Mf Df αMax hαMax
  obtain ⟨α,hα,hα1,hαMax',hαg,σ,hσ,hσα,k₀,hPoint⟩ :=
    hStrong m s gain δ₀ u0 hgrid0 hgain0 hgainE N K L d W ω ν E P B f g G hp
      Mp Dp Mf Df αMax hαMax
  obtain ⟨kExtra,hExtra⟩ := eventually_atTop.mp
    (((tendsto_rpow_atTop hα).comp hp.2.1).eventually_ge_atTop (2 : ℝ))
  refine ⟨α,hα,hα1,hαMax',hαg,σ,hσ,hσα,max k₀ kExtra,?_⟩
  intro k hk r T nw κ C lev par γ j c uChart Q R A F lst hpath H hHm hH dd hd keep hhigh hmass
    extraBad hExtraMeas hExtraMass meshCeiling hMeshCeiling
  have hN2 : 2 ≤ N k := hp.1 k
  have hN : 1 ≤ N k := by linarith
  have hN0 : 0 < N k := by linarith
  have hPow := hExtra k ((le_max_right _ _).trans hk)
  have hκ : 0 < κ := zero_lt_one.trans_le hpath.1
  obtain ⟨hprob,hω,hωsum,hB,hEm,hEs⟩ := problem_original_world_facts hp k
  letI : ∀ w, IsFiniteMeasure (originalLaw (ν k) (E k) w) := fun w => problem_original_law_finite hp k w
  have hMask := hd.mask_of_half_mass hN hκ.le (fun w => (hB w).le) hα.le hPow keep hmass
  have hscales := hMask.original_path_scales hpath hN2 hL.le hκ₁ hκ₁1 hδ.le
    hoption.1 hoption.2.1 hoption.2.2
  let eligible (i : Fin m) := r i ≤ depth i
  have hdata (i : Fin m) : ∃ bad : Fin (W k) → Set Ev,
      (∀ w, MeasurableSet (bad w)) ∧
      (∑ w,ENNReal.ofReal (ω k w)*originalLaw (ν k) (E k) w (bad w)) ≤
        ENNReal.ofReal ((N k)^(-800*α)) ∧
      ∃ meshMax : ℝ, 0 < meshMax ∧
        (eligible i →
          OriginalBranchFloorsAt (ν k) (E k) T lev γ R A F i
            (ENNReal.ofReal ((N k)^(-800*α)/4)) bad ∧
          ∀ mesh : ℝ, 0 < mesh → mesh ≤ meshMax →
            (dd.mask keep).OriginalPacketMenusAt (N k) (2*α) κ (depth i) (δ (N k) L)
              mesh T lev j γ R (B k) F i bad) := by
    by_cases hi : eligible i
    · obtain ⟨bad,hm,hMass,hFloor,meshMax,hmMax,hMenu⟩ :=
        hMask.original_packet_preparation hpath hN hB (by positivity) hprob hω hωsum hscales.1 i
          (hpath.2.2.2.2.1 i i.isLt).2.1.le (depth i) hi (δ (N k) L)
          (loss := (N k)^(-800*α)) (by positivity)
      exact ⟨bad,hm,hMass,meshMax,hmMax,fun _ => ⟨hFloor,hMenu⟩⟩
    · exact ⟨fun _ => ∅,fun _ => MeasurableSet.empty,by simp,1,one_pos,fun h => (hi h).elim⟩
  choose badPacket hPacketMeas hPacketMass mPacket hmPacket hPacketData using hdata
  let combined i w := extraBad i w ∪ badPacket i w
  have hCombinedMeas i w : MeasurableSet (combined i w) :=
    (hExtraMeas i w).union (hPacketMeas i w)
  have hDouble : 2*(N k)^(-800*α) ≤ (N k)^(-400*α) := by
    have h400 : 2 ≤ (N k)^(400*α) := hPow.trans
      (Real.rpow_le_rpow_of_exponent_le hN (by linarith))
    have hh := mul_le_mul_of_nonneg_right h400 (by positivity : 0 ≤ (N k)^(-800*α))
    rw [← Real.rpow_add hN0] at hh
    convert hh using 1 <;> congr 1 <;> ring
  have hCombinedMass i : (∑ w,ENNReal.ofReal (ω k w)*originalLaw (ν k) (E k) w (combined i w)) ≤
      ENNReal.ofReal ((N k)^(-400*α)) := by
    calc
      _ ≤ ∑ w,ENNReal.ofReal (ω k w)*
          (originalLaw (ν k) (E k) w (extraBad i w)+originalLaw (ν k) (E k) w (badPacket i w)) :=
        Finset.sum_le_sum (fun w _ => mul_le_mul' le_rfl (measure_union_le _ _))
      _ = _+_ := by simp only [mul_add,Finset.sum_add_distrib]
      _ ≤ ENNReal.ofReal ((N k)^(-800*α))+ENNReal.ofReal ((N k)^(-800*α)) :=
        add_le_add (hExtraMass i) (hPacketMass i)
      _ = ENNReal.ofReal (2*(N k)^(-800*α)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring
      _ ≤ _ := ENNReal.ofReal_le_ofReal hDouble
  obtain ⟨hValid,hHigh,hResult⟩ := hPoint k ((le_max_left _ _).trans hk)
    r T nw κ C lev par γ j c uChart Q R A F lst hpath H hHm hH dd hd keep hhigh hmass
    combined hCombinedMeas hCombinedMass (fun i => min (meshCeiling i) (mPacket i))
    (fun i => lt_min (hMeshCeiling i) (hmPacket i))
  refine ⟨hValid,hHigh,?_⟩
  rcases hResult with hnarrow | hheavy
  · exact Or.inl hnarrow
  · right
    obtain ⟨iFine,hideep,hgap,hgap',hclock,bad,hbad,hbase,mesh,width,hm,hmStrip,hw,hw',hSource⟩ := hheavy
    have hqueryBounds := coarse_query_depth_budget hκ₁ hκ₁1 hgain hgκ hδ.le hδg he he8 hgainE hL.le
      hMask.2.2.1 hgap hgap' (hpath.2.2.2.2.1 (dd.mask keep).i hMask.1).1
      (hpath.2.2.2.2.1 iFine iFine.isLt).1 hscales.2.2.2.2.1
    have hdepthEq : depth iFine = (s iFine+gain+δ₀)*L := min_eq_right hqueryBounds.2.2.1
    have hiEligible : eligible iFine := by
      dsimp only [eligible]
      rw [hdepthEq]
      exact hqueryBounds.1
    have hmPacket' : mesh ≤ mPacket iFine := hmStrip.trans
      ((min_le_right _ _).trans (min_le_right _ _))
    have hMenus := (hPacketData iFine hiEligible).2 mesh hm hmPacket'
    have hRoot := (hPacketData iFine hiEligible).1
    have hPacketAvoid w p (hn : p ∉ bad w) : p ∉ badPacket iFine w :=
      fun hp => hn (hbase w (Or.inr (Or.inr hp)))
    refine ⟨iFine,hideep,hgap,hgap',hclock,bad,hbad,?_,mesh,width,hm,?_,hw,hw',hSource,?_,?_⟩
    · intro w p hp
      apply hbase w
      rcases hp with hp | hp
      · exact Or.inl hp
      · exact Or.inr (Or.inl hp)
    · exact le_min (hmStrip.trans (min_le_left _ _))
        (hmStrip.trans ((min_le_right _ _).trans (min_le_left _ _)))
    · intro a Source center hSF hfit
      obtain ⟨menus,hcard,hknown⟩ := hMenus a Source center hSF hfit
      exact ⟨menus,hcard,fun b hb hw p hp hn => hknown b hb hw p hp (hPacketAvoid _ _ hn)⟩
    · intro b hb sign p hp hn
      exact hRoot b hb sign p hp (hPacketAvoid _ _ hn)

end
end Submission.Obl.k4_profile_adapted_degree_reduction
