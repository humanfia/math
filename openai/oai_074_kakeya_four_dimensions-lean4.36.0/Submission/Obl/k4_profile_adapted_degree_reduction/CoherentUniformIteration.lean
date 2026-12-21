import Submission.Obl.k4_profile_adapted_degree_reduction.CoherentStageCompletion
import Submission.Obl.k4_profile_adapted_degree_reduction.CoherentStageSchedule
import Submission.Obl.k4_profile_adapted_degree_reduction.StageBudgets

/-! The full frozen quantifier assembly from uniform actual one-step
sources. Output formats precede both requested losses; all stage slacks,
path slacks and eventual cutoffs precede every future path and atlas. -/

noncomputable section

namespace Submission.Obl.k4_profile_adapted_degree_reduction.CoherentUniformIteration

open Set MeasureTheory Filter
open CoherentIteration CoherentStageSchedule CoherentQuadraticStop CoherentStageCompletion

/-- The one-step geometric input. It supplies original coherent sources,
not new atlas-validity certificates. All three final exits are permitted
on its large-tail branch. The small-tail branch is supplied internally. -/
def UniformSourceStep : Prop :=
  mk → ∀ cc : ℕ, 1 ≤ cc → ∀ d₁ κ₁ S η ρ : ℝ, 0 ≤ d₁ → d₁ < 1 →
    0 < κ₁ → κ₁ ≤ 1 → 0 < S → 0 < η → 0 < ρ → d₁+ρ < 1 →
    ∀ q : ℕ, 3 ≤ q → ∀ e : ℝ, 0 < e → e ≤ 1/8 →
    ∃ Dc : ℕ, ∀ D : ℕ, Dc ≤ D → ∀ J : ℕ, 1 ≤ J → Α D J →
    ∃ step e1 e0 θ : ℝ, 0 < step ∧ step ≤ 1 ∧ 0 < e1 ∧ e1 ≤ e/2 ∧ 0 < e0 ∧ 0 < θ ∧
    ∀ (m : ℕ) (s : ℕ → ℝ) (gain δ₀ u0 : ℝ),
      Ο κ₁ ρ m s gain δ₀ u0 → δ₀ ≤ θ*gain → gain ≤ e0 → gain ≤ e*κ₁^2/64 →
    ∀ N K L d W ω ν E P B f g G, pb N K L d S η W ω ν E P B f g G →
      (∀ r : ℝ, 0 ≤ r → r ≤ L → |f r-f 0-d₁*r| ≤ δ₀*L) →
    ∀ Mp Dp Mf Df : ℕ, ∃ M2 D2 M₀ D₀ : ℕ,
    ∀ Mi Di : ℕ, M₀ ≤ Mi → D₀ ≤ Di → ∀ τ : ℝ, 0 < τ →
    ∀ α2 : ℝ, 0 < α2 → α2 ≤ 1 → ∀ αMax : ℝ, 0 < αMax →
    ∃ α : ℝ, 0 < α ∧ α ≤ 1 ∧ α ≤ αMax ∧ ∃ σ : ℝ, 0 < σ ∧ ∃ k₀ : ℕ,
    ∀ k, k₀ ≤ k → ∀ r T nw κ C lev par γ j c u Q R A F lst,
      Ψ (N k) L (W k) (ω k) (ν k) (E k) (B k) f κ₁ m s δ₀ Mp Dp σ r T nw κ C
        lev par γ j c u Q R A F lst →
    ∀ H : Fin (W k) → Set Ev,
      (∀ w, MeasurableSet (H w) ∧ H w ⊆ {p | ∃ b : Fin C, lev b=m-1 ∧ γ b=w ∧ p ∈ F b}) →
      ENNReal.ofReal (κ⁻¹/2) ≤ ∑ w, ENNReal.ofReal (ω k w)*((ν k w).prod volume) (H w) →
    ∀ a : AtlasData (W k) C,
      a.Valid (N k) L (W k) (ω k) (ν k) (E k) (B k) m s r T nw gain κ Mf Df q α e
        C lev γ j R A F H →
    ∀ keep : Fin a.C₂ → Prop,
      (∀ b, keep b → δ (N k) (r a.i+(e/2)*(Real.log ((2 : ℝ)^T a.i)/Real.log (N k))) <
        4*2^q*(N k)^((2*q : ℝ)*α)*chartHigherMass a T j b) →
      ENNReal.ofReal ((N k)^(-α)*κ⁻¹/32) ≤ (a.mask keep).mass (ω k) (ν k) γ H →
      ((wi (N k) L (W k) (ω k) (ν k) (E k) (B k) m r T nw gain Mi Di τ ∨
        cd cc J D (N k) L (W k) (ν k) (B k) Mi d₁ ρ gain τ r T C lev γ j A H) ∨
        Δ (N k) L (W k) (ω k) (ν k) (E k) (B k) m s r T nw gain κ M2 D2 2 α2 e1
          C lev γ j R A F H) ∨
      (a.mask keep).CoherentSource (N k) (64*α) κ
        ((1+2*(N k)^(2*α))/(N k)^(2*(step*gain*L))) T j γ H (ω k) (ν k)

set_option maxHeartbeats 1200000 in
/-- A uniform actual one-step source theorem implies the complete frozen
degree reduction, with every requested quantifier in its original order. -/
theorem statement_of_uniform_source_step (hStep : UniformSourceStep) : Statement := by
  classical
  intro hmk cc hcc d₁ κ₁ S η ρ hd₁0 hd₁1 hκ₁ hκ₁1 hS hη hρ hd₁ρ q e he he8
  by_cases hq : q ≤ 2
  · refine ⟨0,fun D _ J _ _ => ⟨e,e,1,he,le_rfl,he8,he,one_pos,?_⟩⟩
    intro m s gain δ₀ u0 _ _ _ _
    exact reduction_of_degree_le_two cc J D q d₁ κ₁ S η ρ e m s gain δ₀ u0 hq
  obtain ⟨Dc,hDc⟩ := hStep hmk cc hcc d₁ κ₁ S η ρ hd₁0 hd₁1 hκ₁ hκ₁1 hS hη hρ hd₁ρ
    q (by omega) e he he8
  refine ⟨Dc,fun D hD J hJ hΑ => ?_⟩
  obtain ⟨step,e1,e0,θ,hstep,hstep1,he1,he1half,he0,hθ,hAll⟩ := hDc D hD J hJ hΑ
  refine ⟨e1,e0,θ,he1,by linarith,by linarith,he0,hθ,?_⟩
  intro m s gain δ₀ u0 hgrid hδθ hgain0 hgainE
  intro N K L d W ω ν E P B f g G hpb hprofile Mp Dp Mf Df
  have hN2 : ∀ k, 2 ≤ N k := hpb.1
  have hNs : Tendsto N atTop atTop := hpb.2.1
  have hL : 0 < L := hpb.2.2.2.1
  have hB : ∀ k w, 0 < B k w := by
    obtain ⟨M,D',hMD⟩ := hpb.2.2.2.2.2.2.2.2.1
    intro k w
    exact ((hMD k).2.2.2.1 w).2.1
  have hStages := hAll m s gain δ₀ u0 hgrid hδθ hgain0 hgainE
    N K L d W ω ν E P B f g G hpb hprofile Mp Dp
  obtain ⟨_,hgain,hgain8,hδ,_,_,_,_,_,hδg,_,_,_,_⟩ := hgrid
  let count : ℕ := ⌈step⁻¹⌉₊
  let increment : ℝ := step*gain
  let U : ℕ := ⌈gain*L⌉₊+2
  let fm : ℕ → ℕ := formatAt Mf U
  let fd : ℕ → ℕ := degreeAt Df
  have hinc : 0 < increment := mul_pos hstep hgain
  have hcount : gain ≤ (count : ℝ)*increment := relative_steps_bound hstep hgain.le
  have hg : 0 < increment*L := mul_pos hinc hL
  choose mq dq mw dw hStage using (fun n : Fin (count+1) => hStages (fm n) (fd n))
  let M2 := max (Finset.univ.sup mq) (quadraticFormat (fm count) ⌈2*L⌉₊ q)
  let D2 := max (Finset.univ.sup dq) (fd count)
  let M₀ := max (Finset.univ.sup mw) (fm count)
  let D₀ := max (Finset.univ.sup dw) (fd count)
  refine ⟨M2,D2,M₀,D₀,?_⟩
  intro Mi Di hMi hDi τ hτ α2 hα2 hα21
  have hMstage (n : Fin (count+1)) : mw n ≤ Mi :=
    (Finset.le_sup (f := mw) (Finset.mem_univ n)).trans ((le_max_left _ _).trans hMi)
  have hDstage (n : Fin (count+1)) : dw n ≤ Di :=
    (Finset.le_sup (f := dw) (Finset.mem_univ n)).trans ((le_max_left _ _).trans hDi)
  have hMq (n : Fin (count+1)) : mq n ≤ M2 :=
    (Finset.le_sup (f := mq) (Finset.mem_univ n)).trans (le_max_left _ _)
  have hDq (n : Fin (count+1)) : dq n ≤ D2 :=
    (Finset.le_sup (f := dq) (Finset.mem_univ n)).trans (le_max_left _ _)
  let idx (n : ℕ) : Fin (count+1) := ⟨min n count,by omega⟩
  let Exit (k : ℕ) (r : ℕ → ℝ) (T : ℕ → ℕ) (nw : ℕ → ℝ) (κ : ℝ) (C : ℕ)
      (lev : Fin C → ℕ) (γ : Fin C → Fin (W k)) (j : Fin C → ℕ)
      (R : Fin C → Po) (A : Fin C → Set Ln) (F : Fin C → Set Ev) (H : Fin (W k) → Set Ev) : Prop :=
    (wi (N k) L (W k) (ω k) (ν k) (E k) (B k) m r T nw gain Mi Di τ ∨
      cd cc J D (N k) L (W k) (ν k) (B k) Mi d₁ ρ gain τ r T C lev γ j A H) ∨
    Δ (N k) L (W k) (ω k) (ν k) (E k) (B k) m s r T nw gain κ M2 D2 2 α2 e1
      C lev γ j R A F H
  let Ready (n : ℕ) (α σ : ℝ) (k₀ : ℕ) : Prop :=
    ∀ k, k₀ ≤ k → ∀ r T nw κ C lev par γ j c u Q R A F lst,
      Ψ (N k) L (W k) (ω k) (ν k) (E k) (B k) f κ₁ m s δ₀ Mp Dp σ r T nw κ C
        lev par γ j c u Q R A F lst →
    ∀ H : Fin (W k) → Set Ev,
      (∀ w, MeasurableSet (H w) ∧ H w ⊆ {p | ∃ b : Fin C, lev b=m-1 ∧ γ b=w ∧ p ∈ F b}) →
      ENNReal.ofReal (κ⁻¹/2) ≤ ∑ w, ENNReal.ofReal (ω k w)*((ν k w).prod volume) (H w) →
    ∀ a : AtlasData (W k) C,
      a.Valid (N k) L (W k) (ω k) (ν k) (E k) (B k) m s r T nw gain κ
        (fm (idx n)) (fd (idx n)) q α e C lev γ j R A F H →
    ∀ keep : Fin a.C₂ → Prop,
      (∀ b, keep b → δ (N k) (r a.i+(e/2)*(Real.log ((2 : ℝ)^T a.i)/Real.log (N k))) <
        4*2^q*(N k)^((2*q : ℝ)*α)*chartHigherMass a T j b) →
      ENNReal.ofReal ((N k)^(-α)*κ⁻¹/32) ≤ (a.mask keep).mass (ω k) (ν k) γ H →
      Exit k r T nw κ C lev γ j R A F H ∨
      (a.mask keep).CoherentSource (N k) (64*α) κ
        ((1+2*(N k)^(2*α))/(N k)^(2*(increment*L))) T j γ H (ω k) (ν k)
  have chooseStage : ∀ n, ∀ upper : ℝ, 0 < upper → ∃ α σ : ℝ, ∃ k₀ : ℕ,
      0 < α ∧ α ≤ upper ∧ 0 < σ ∧ Ready n α σ k₀ := by
    intro n upper hupper
    obtain ⟨α,hα,hα1,hαU,σ,hσ,k₀,hPoint⟩ := hStage (idx n) Mi Di (hMstage _) (hDstage _)
      τ hτ α2 hα2 hα21 upper hupper
    refine ⟨α,σ,k₀,hα,hαU,hσ,?_⟩
    intro k hk r T nw κ C lev par γ j c u Q R A F lst hpath H hH hHm a ha keep hhigh hmass
    rcases hPoint k hk r T nw κ C lev par γ j c u Q R A F lst hpath H hH hHm a ha keep hhigh hmass
      with h | hs
    · left
      rcases h with h | hq2
      · exact Or.inl h
      · exact Or.inr (atlas_mono (by linarith [hN2 k]) (by linarith [hpath.1])
          (fun w => (hB k w).le) (hMq _) (hDq _) le_rfl le_rfl hq2)
    · exact Or.inr hs
  obtain ⟨upper,hupper,hupper1,hupperτ,hupper2,hupperg⟩ := exists_final_bound hτ hα2 hg
  obtain ⟨slack,σStage,kStage,σCommon,kCommon,hmono,hslack,hσCommon,hready,hnext,_⟩ :=
    exists_schedule Ready chooseStage hupper count
  have ha0 : 0 < slack 0 := (hslack 0).1
  have haEnd : slack count ≤ upper := (hslack count).2
  have hpower := eventually_iteration_budgets (aEnd := slack count) (g := increment*L) (τ := τ)
    hNs ha0 (by linarith) (by linarith)
  have hqpower := ((tendsto_rpow_atTop (by linarith : 0 < α2-2*slack count)).comp hNs).eventually_ge_atTop (2 : ℝ)
  obtain ⟨kPower,hkPower⟩ := eventually_atTop.mp (hpower.and hqpower)
  let σ := min σCommon (slack 0)
  refine ⟨slack 0,ha0,(hslack 0).2.trans hupper1,σ,lt_min hσCommon ha0,max kCommon kPower,?_⟩
  intro k hk r T nw κ C lev par γ j c u Q R A F lst hpath H hH hHm hΔ
  have hNk : 2 ≤ N k := hN2 k
  have hNk1 : 1 ≤ N k := by linarith
  have hκ : κ ≤ (N k)^(slack 0) := hpath.2.1.trans
    (Real.rpow_le_rpow_of_exponent_le hNk1 (min_le_right _ _))
  have hpowers := hkPower k (le_of_max_le_right hk)
  obtain ⟨initial,hInitial⟩ := (atlas_iff_exists_data (N k) L (W k) (ω k) (ν k) (E k) (B k)
    m s r T nw gain κ Mf Df q (slack 0) e C lev γ j R A F H).mp hΔ
  have hdepth : r initial.i+2*gain*L ≤ L := by
    have hr := (abs_le.mp (hpath.2.2.2.2.1 initial.i hInitial.1).1).2
    have hs := hInitial.2.2.1
    have hroom : δ₀+2*gain ≤ 1/2 := by linarith only [hδg,hgain8]
    have hroomL := mul_le_mul_of_nonneg_right hroom hL.le
    have hsL := mul_le_mul_of_nonneg_right hs hL.le
    nlinarith only [hr,hroomL,hsL]
  have hprepare : ∀ n, n < count → ∀ a : AtlasData (W k) C,
      a.Valid (N k) L (W k) (ω k) (ν k) (E k) (B k) m s r T nw gain κ
        (formatAt Mf (⌈gain*L⌉₊+2) n) (degreeAt Df n) q (slack n) e C lev γ j R A F H →
      a.β < gain → ∀ keep : Fin a.C₂ → Prop,
      (∀ b, keep b → δ (N k) (r a.i+(e/2)*(Real.log ((2 : ℝ)^T a.i)/Real.log (N k))) <
        4*2^q*(N k)^((2*q : ℝ)*slack n)*chartHigherMass a T j b) →
      ENNReal.ofReal ((N k)^(-slack n)*κ⁻¹/32) ≤ (a.mask keep).mass (ω k) (ν k) γ H →
      Exit k r T nw κ C lev γ j R A F H ∨
      (a.mask keep).CoherentSource (N k) (64*slack n) κ
        ((1+2*(N k)^(2*slack n))/(N k)^(2*(increment*L))) T j γ H (ω k) (ν k) := by
    intro n hn a ha _ keep hhigh hmass
    have hncount : n ≤ count := by omega
    obtain ⟨hσn,hσbound,hkn,hReady⟩ := hready n hncount
    have hpathStage := original_path_mono_sigma hpath hNk1
      ((min_le_left σCommon (slack 0)).trans hσbound)
    have hidx : (idx n : ℕ) = n := min_eq_left hncount
    have hValid : a.Valid (N k) L (W k) (ω k) (ν k) (E k) (B k) m s r T nw gain κ
        (fm (idx n)) (fd (idx n)) q (slack n) e C lev γ j R A F H := by
      simpa only [hidx] using ha
    exact hReady k (hkn.trans (le_of_max_le_left hk)) r T nw κ C lev par γ j c u Q R A F lst
      hpathStage H hH hHm a hValid keep hhigh hmass
  have hpoint := CoherentStageCompletion.width_or_quadratic hpath count slack hinc hcount hNk hL
    (fun w => (hB k w).le) hκ₁.le hκ₁1 (by linarith : δ₀ ≤ 1) ha0.le hmono hnext
    (haEnd.trans hupper1) hκ hpowers.1.2.1 hpowers.1.2.2.1 (fun w => (hH w).1)
    hInitial hdepth (by linarith) hpowers.1.2.2.2 (by linarith) hpowers.2 he.le (by omega) hprepare
  have hfinal := outputs_mono (Mi := Mi) (Di := Di) (M2 := M2) (D2 := D2) (eOut := e1) hNk (by linarith [hpath.1]) (fun w => (hB k w).le)
    ((le_max_right _ _).trans hMi) ((le_max_right _ _).trans hDi)
    (le_max_right _ _) (le_max_right _ _) he1half hpoint
  rcases hfinal with h | hw | hq2
  · exact h
  · exact Or.inl (Or.inl hw)
  · exact Or.inr hq2

end Submission.Obl.k4_profile_adapted_degree_reduction.CoherentUniformIteration
