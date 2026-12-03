import Submission.Obl.k4_profile_adapted_degree_reduction.CoherentAtlasStep
import Submission.Obl.k4_profile_adapted_degree_reduction.CoherentStepNumerics
import Submission.Obl.k4_profile_adapted_degree_reduction.FullGainWidth
import Submission.Obl.k4_profile_adapted_degree_reduction.AtlasSelection

/- Adapted from this LOT tree, o289, session x1051, commit 8fa22b931,
   file CoherentAtlasIteration.lean. Generalized to the actual o291
   small-step source (64 times the input slack), with an arbitrary
   increasing slack table chosen backwards from its final budget. -/

noncomputable section

namespace Submission.Obl.k4_profile_adapted_degree_reduction.CoherentIteration

open Set MeasureTheory
open Submission.Lib.K4PotentialAtlasUpgrade

abbrev upgradeExponent := CoherentStripAtlas.outputExponent

/-- A finite capped advance reaches the target or stops at its supplied
geometric exit. The state type may change after every advance. -/
theorem finite_advances {S : ℕ → Type*} (height : ∀ j, S j → ℝ)
    {Done : Prop} {target Δ : ℝ} {steps : ℕ} (_hΔ : 0 < Δ)
    (hsteps : target ≤ (steps : ℝ) * Δ) (start : S 0)
    (hstart : 0 ≤ height 0 start)
    (hstep : ∀ j, j < steps → ∀ a : S j, height j a < target →
      Done ∨ ∃ b : S (j + 1), min target (height j a + Δ) ≤ height (j + 1) b) :
    Done ∨ ∃ j, j ≤ steps ∧ ∃ a : S j, target ≤ height j a := by
  classical
  by_contra h
  push Not at h
  obtain ⟨hDone, hterminal⟩ := h
  have hlt (j : ℕ) (hj : j ≤ steps) (a : S j) : height j a < target := hterminal j hj a
  have hprogress : ∀ j, j ≤ steps → ∃ a : S j, (j : ℝ) * Δ ≤ height j a := by
    intro j
    induction j with
    | zero => intro _; exact ⟨start, by simpa using hstart⟩
    | succ j ih =>
      intro hj
      obtain ⟨a, ha⟩ := ih (by omega)
      obtain hd | ⟨b, hb⟩ := hstep j (by omega) a (hlt j (by omega) a)
      · exact (hDone hd).elim
      · have hsum : height j a + Δ < target :=
          (min_lt_iff.mp (hb.trans_lt (hlt (j + 1) hj b))).resolve_left (lt_irrefl _)
        rw [min_eq_right hsum.le] at hb
        refine ⟨b, ?_⟩
        push_cast
        nlinarith
  obtain ⟨a, ha⟩ := hprogress steps le_rfl
  exact (not_le_of_gt (hlt steps le_rfl a)) (hsteps.trans ha)

def formatAt (M U : ℕ) : ℕ → ℕ
  | 0 => M
  | j + 1 => upgradeExponent (formatAt M U j) U

def degreeAt (D j : ℕ) : ℕ := if j = 0 then D else max D 1

theorem formatAt_mono (M U : ℕ) : Monotone (formatAt M U) := by
  apply monotone_nat_of_le_succ
  intro j
  dsimp [formatAt, upgradeExponent, CoherentStripAtlas.outputExponent]
  omega

theorem degreeAt_succ (D j : ℕ) : degreeAt D (j + 1) = max (degreeAt D j) 1 := by
  cases j <;> simp [degreeAt]

theorem degreeAt_mono (D : ℕ) : Monotone (degreeAt D) := by
  apply monotone_nat_of_le_succ
  intro j
  rw [degreeAt_succ]
  exact le_max_left _ _

theorem relative_steps_bound {c gain : ℝ} (hc : 0 < c) (hgain : 0 ≤ gain) :
    gain ≤ (⌈c⁻¹⌉₊ : ℝ) * (c * gain) := by
  have hceil : 1 ≤ (⌈c⁻¹⌉₊ : ℝ) * c := by
    apply (div_le_iff₀ hc).mp
    simpa only [one_div] using (Nat.le_ceil c⁻¹)
  nlinarith [mul_le_mul_of_nonneg_right hceil hgain]

/-- A coherent source found after emptying some old labels is still a
source on the unmasked old atlas. No arbitrary counted-set cut is made. -/
theorem source_of_mask {W C : ℕ} {d : AtlasData W C} (keep : Fin d.C₂ → Prop)
    {Nk loss κ radius : ℝ} {T : ℕ → ℕ} {j : Fin C → ℕ} {γ : Fin C → Fin W}
    {H : Fin W → Set Ev} {ω : Fin W → ℝ} {ν : Fin W → Measure Ln}
    (hs : (d.mask keep).CoherentSource Nk loss κ radius T j γ H ω ν) :
    d.CoherentSource Nk loss κ radius T j γ H ω ν := by
  obtain ⟨V,n,b,hVm,hV,hn,hstrip,hmass⟩ := hs
  refine ⟨V,n,b,hVm,?_,hn,hstrip,hmass⟩
  intro a z hz
  exact ⟨d.mask_events_subset keep a (hV a hz).1,(hV a hz).2⟩

/-- All eventual power budgets depend only on the finite slack schedule,
not on a later path, atlas, or source. -/
theorem eventually_iteration_budgets {Ns : ℕ → ℝ}
    (hNs : Filter.Tendsto Ns Filter.atTop Filter.atTop) {a0 aEnd g τ : ℝ}
    (ha0 : 0 < a0) (hg : 18*aEnd < g) (hτ : 2*aEnd < τ) :
    ∀ᶠ k in Filter.atTop, 2 ≤ Ns k ∧ 4 ≤ Ns k^a0 ∧
      6 ≤ Ns k^(g-18*aEnd) ∧ 16*Ns k^(-τ) ≤ Ns k^(-2*aEnd) := by
  have h4 := ((tendsto_rpow_atTop ha0).comp hNs).eventually_ge_atTop (4 : ℝ)
  have h6 := ((tendsto_rpow_atTop (by linarith : 0 < g-18*aEnd)).comp hNs).eventually_ge_atTop (6 : ℝ)
  have h16 := ((tendsto_rpow_atTop (by linarith : 0 < τ-2*aEnd)).comp hNs).eventually_ge_atTop (16 : ℝ)
  filter_upwards [hNs.eventually_ge_atTop (2 : ℝ),h4,h6,h16] with k hN h4 h6 h16
  refine ⟨hN,h4,h6,?_⟩
  simp only [Function.comp_apply] at h16 h4 h6
  have hh := mul_le_mul_of_nonneg_right h16 (Real.rpow_nonneg (by linarith : 0 ≤ Ns k) (-τ))
  rw [← Real.rpow_add (by linarith : 0 < Ns k)] at hh
  convert hh using 1 <;> congr 1 <;> ring

section Actual

variable {Nk L : ℝ} {W : ℕ} {ω : Fin W → ℝ} {ν : Fin W → Measure Ln}
    {E : Fin W → Set Ev} {B : Fin W → ℝ} {m : ℕ} {s r : ℕ → ℝ}
    {T : ℕ → ℕ} {nw : ℕ → ℝ} {gain κ : ℝ}
    {Mf Df q : ℕ} {e : ℝ} {C : ℕ}
    {lev : Fin C → ℕ} {γ : Fin C → Fin W} {j : Fin C → ℕ}
    {R : Fin C → Po} {A : Fin C → Set Ln} {F : Fin C → Set Ev}
    {H : Fin W → Set Ev} {d : AtlasData W C}
    {f : ℝ → ℝ} {κ₁ δ₀ σ : ℝ} {Mp Dp : ℕ}
    {par : Fin C → Fin C} {c u : Fin C → P2}
    {Q : Fin C → Matrix (Fin 2) (Fin 2) ℝ}
    {lst : ℕ → Fin W → Ob → Finset (Fin C)}
    (hpath : Ψ Nk L W ω ν E B f κ₁ m s δ₀ Mp Dp σ r T nw κ C
      lev par γ j c u Q R A F lst)

include hpath in
/-- The actual small-step source advances beta, retaining the old level.
Stage slacks need only dominate 64 times the preceding input slack;
they need not form a geometric progression. This permits backwards
choices of the source-preparation cutoffs. -/
theorem terminal_or_exit {Done : Prop} {Δ : ℝ} (steps : ℕ) (slack : ℕ → ℝ)
    (hΔ : 0 < Δ) (hsteps : gain ≤ (steps : ℝ) * Δ)
    (hN : 2 ≤ Nk) (hL : 0 < L) (hB : ∀ w, 0 ≤ B w)
    (hslack0 : 0 ≤ slack 0) (hmono : Monotone slack)
    (hnext : ∀ k, k < steps → 64 * slack k ≤ slack (k+1))
    (hslack1 : slack steps ≤ 1) (hκ : κ ≤ Nk^(slack 0)) (hκ4 : 4 ≤ Nk^(slack 0))
    (hmargin : 6 ≤ Nk^(Δ*L-18*slack steps)) (hH : ∀ w, MeasurableSet (H w))
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q (slack 0) e
      C lev γ j R A F H)
    (producer : ∀ k, k < steps → ∀ a : AtlasData W C,
      a.Valid Nk L W ω ν E B m s r T nw gain κ
        (formatAt Mf (⌈gain*L⌉₊+2) k) (degreeAt Df k) q (slack k) e C lev γ j R A F H →
      a.β < gain → Done ∨
        a.CoherentSource Nk (64*slack k) κ
          ((1+2*Nk^(2*slack k))/Nk^(2*(Δ*L))) T j γ H ω ν) :
    Done ∨ ∃ k, k ≤ steps ∧ ∃ a : AtlasData W C, a.i = d.i ∧
      a.Valid Nk L W ω ν E B m s r T nw gain κ
        (formatAt Mf (⌈gain*L⌉₊+2) k) (degreeAt Df k) q (slack k) e C lev γ j R A F H ∧
      gain ≤ a.β := by
  have hN1 : 1 ≤ Nk := by linarith
  have ha0 (k : ℕ) : 0 ≤ slack k := hslack0.trans (hmono (Nat.zero_le k))
  let S : ℕ → Type := fun k => {a : AtlasData W C // a.i = d.i ∧
    a.Valid Nk L W ω ν E B m s r T nw gain κ
      (formatAt Mf (⌈gain*L⌉₊+2) k) (degreeAt Df k) q (slack k) e C lev γ j R A F H}
  let start : S 0 := ⟨d,rfl,by simpa [formatAt,degreeAt] using hd⟩
  have hs := finite_advances (S := S) (Done := Done) (fun _ a => a.val.β) hΔ hsteps start
    hd.2.2.2.1.le ?_
  · rcases hs with h | ⟨k,hk,a,hg⟩
    · exact Or.inl h
    · exact Or.inr ⟨k,hk,a.val,a.property.1,a.property.2,hg⟩
  · intro k hk a hgain
    have hv := a.property.2
    rcases producer k hk a.val hv hgain with h | hs
    · exact Or.inl h
    · have hka : 64*slack k ≤ slack steps := (hnext k hk).trans (hmono (by omega))
      have hα2 : 2*slack k ≤ 1 := by linarith [ha0 k]
      have hα16 : 8*(2*slack k) ≤ 1 := by linarith [ha0 k]
      have h2 : slack k ≤ 2*slack k := by linarith [ha0 k]
      have hv2 := hv.mono_slack hN1 (by linarith [hpath.1]) hB h2
      have hpow : Nk^(slack 0) ≤ Nk^(2*slack k) :=
        Real.rpow_le_rpow_of_exponent_le hN1 (by linarith [hmono (Nat.zero_le k)])
      have hpow16 : Nk^(slack 0) ≤ Nk^(8*(2*slack k)) :=
        Real.rpow_le_rpow_of_exponent_le hN1 (by linarith [hmono (Nat.zero_le k),ha0 k])
      let β := min gain (a.val.β+Δ)
      have hβ : a.val.β ≤ β := le_min hv.2.2.2.2.1 (by linarith)
      have hβgain : β ≤ gain := min_le_left _ _
      have hinc : (β-a.val.β)*L ≤ Δ*L := by
        have hh : β ≤ a.val.β+Δ := min_le_right _ _
        nlinarith
      have hmar : 6 ≤ Nk^(Δ*L-9*(2*slack k)) := hmargin.trans
        (Real.rpow_le_rpow_of_exponent_le hN1 (by nlinarith [hmono (by omega : k ≤ steps)]))
      have hradius := coherent_strip_radius_budget hN1 (by linarith [ha0 k] : 0 ≤ 2*slack k) hinc hmar
      obtain ⟨a',hi,hβ',hv',_⟩ := hv2.small_step_upgrade hpath hN hL hB
        (by linarith [ha0 k] : 0 ≤ 2*slack k) hα16 (hκ.trans hpow) (hκ4.trans hpow16)
        hβ hβgain hH (by convert hs using 1 <;> ring) (by simpa only [neg_mul] using hradius)
      have hv'' := hv'.mono_slack hN1 (by linarith [hpath.1]) hB (by
        convert hnext k hk using 1 <;> ring)
      refine Or.inr ⟨⟨a',hi.trans a.property.1,?_⟩,hβ'.ge⟩
      simpa only [formatAt,degreeAt_succ] using hv''

include hpath in
/-- Every earlier terminal stage fits the fixed final formats. The result
is the exact frozen width exit, on the original path and original laws. -/
theorem width_or_exit {Done : Prop} {Δ τ : ℝ} (steps : ℕ) (slack : ℕ → ℝ)
    (hΔ : 0 < Δ) (hsteps : gain ≤ (steps : ℝ) * Δ)
    (hN : 2 ≤ Nk) (hL : 0 < L) (hB : ∀ w, 0 ≤ B w)
    (hslack0 : 0 ≤ slack 0) (hmono : Monotone slack)
    (hnext : ∀ k, k < steps → 64 * slack k ≤ slack (k+1))
    (hslack1 : slack steps ≤ 1) (hκ : κ ≤ Nk^(slack 0)) (hκ4 : 4 ≤ Nk^(slack 0))
    (hmargin : 6 ≤ Nk^(Δ*L-18*slack steps)) (hH : ∀ w, MeasurableSet (H w))
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q (slack 0) e
      C lev γ j R A F H)
    (hdepth : r d.i+2*gain*L ≤ L) (hτ : slack steps ≤ τ)
    (hmass : 16*Nk^(-τ) ≤ Nk^(-2*slack steps))
    (producer : ∀ k, k < steps → ∀ a : AtlasData W C,
      a.Valid Nk L W ω ν E B m s r T nw gain κ
        (formatAt Mf (⌈gain*L⌉₊+2) k) (degreeAt Df k) q (slack k) e C lev γ j R A F H →
      a.β < gain → Done ∨
        a.CoherentSource Nk (64*slack k) κ
          ((1+2*Nk^(2*slack k))/Nk^(2*(Δ*L))) T j γ H ω ν) :
    Done ∨ wi Nk L W ω ν E B m r T nw gain
      (formatAt Mf (⌈gain*L⌉₊+2) steps) (degreeAt Df steps) τ := by
  obtain h | ⟨k,hk,a,hi,hv,hg⟩ := terminal_or_exit hpath steps slack hΔ hsteps
    hN hL hB hslack0 hmono hnext hslack1 hκ hκ4 hmargin hH hd producer
  · exact Or.inl h
  · right
    have hN1 : 1 ≤ Nk := by linarith
    have hpow : Nk^(slack 0) ≤ Nk^(slack k) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (hmono (Nat.zero_le k))
    have hbins (b : Fin a.C₂) : j (a.Χ b) < 2^T a.i := by
      have hlev := (hv.2.2.2.2.2.2.2.2.1 b).1
      have hj := (hpath.2.2.2.2.2.2.2 (a.Χ b)).2.1
      rwa [hlev] at hj
    have hmassk : 16*Nk^(-τ) ≤ Nk^(-2*slack k) := hmass.trans
      (Real.rpow_le_rpow_of_exponent_le hN1 (by nlinarith [hmono hk]))
    exact hv.wi_of_full_gain hN1 hL.le hB (by linarith [hpath.1]) (hκ.trans hpow) hg
      hbins (by simpa only [hi] using hdepth)
      (formatAt_mono Mf (⌈gain*L⌉₊+2) hk) (degreeAt_mono Df hk)
      ((hmono hk).trans hτ) hmassk

end Actual

end Submission.Obl.k4_profile_adapted_degree_reduction.CoherentIteration
