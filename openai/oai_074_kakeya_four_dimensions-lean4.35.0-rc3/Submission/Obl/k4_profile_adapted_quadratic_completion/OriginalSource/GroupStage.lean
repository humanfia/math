/- Adapted from this LOT tree, o289, branch x1048, commit d19f4f04.
Source: Submission/Obl/k4_profile_adapted_potential_completion/Quadratic/GroupStage.lean.
Concrete original-law construction; earlier same-tree provenance retained below. -/
/- Adapted from this LOT tree, o283, branch x1015, commit 2dc55c9aa24de2b53dd248fb781998584b975e84.
   Source: Submission/Obl/k4_quadratic_original_reference_completion/GroupStage.lean.
   Concrete original-law construction; no completion end theorem is used. -/
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.GroupDepth
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.GroupWidthBudget
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.LocalGroupCandidate

/-! The actual local-candidate branch with its scalar stage budgets discharged. -/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

def groupToleranceBound (L ρ Ξ : ℝ) : ℝ :=
  min 1 (min (ρ * Ξ * L) (Ξ * L / 16))

theorem groupToleranceBound_pos {L ρ Ξ : ℝ}
    (hL : 0 < L) (hρ : 0 < ρ) (hΞ : 0 < Ξ) :
    0 < groupToleranceBound L ρ Ξ := by unfold groupToleranceBound; positivity

section Actual

variable {W m Mp Dp : ℕ} {p : OriginalPath W} {Nk L κ₁ δ₀ σ : ℝ}
    {ω : Fin W → ℝ} {ν : Fin W → Measure Trajectory}
    {E : Fin W → Set Incidence} {B : Fin W → ℝ} {f : ℝ → ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 Nk L ω ν E B f κ₁ m s δ₀ Mp Dp σ)
    {a : AtlasData p} {Ξ : ℝ} {Mf Df : ℕ} {α e : ℝ}
    {H : Fin W → Set Incidence}
    (ha : a.Valid Nk L ω ν E B m s Ξ Mf Df 2 α e H)

include hp ha in
/-- The same chosen level satisfies the ACTUAL frozen deep-menu clock gap.
This leaves the original pair-floor preparations available at that level. -/
theorem groupDepth_deep {ρ u0 : ℝ} (hNk : 2 ≤ Nk) (hL : 0 < L)
    (hgrid : Grid κ₁ ρ m s Ξ δ₀ u0) (hκ : 0 < κ₁) (hκ1 : κ₁ ≤ 1)
    (he : 0 < e) (he1 : e ≤ 1 / 8) (hfitSmall : Ξ ≤ e * κ₁ ^ 2 / 64)
    (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hα : α ≤ groupToleranceBound L ρ Ξ)
    (b : Fin p.C) (hb : p.lev b = groupDepth m s κ₁ Ξ a.level) :
    a.deep Nk L α b := by
  have hg := groupDepth_actual hp ha hNk hL hgrid hκ hκ1 he he1 hfitSmall hρ hρ1
  have hδΞ : δ₀ ≤ Ξ / 100 := hgrid.2.2.2.2.2.2.2.2.2.1
  have hΞ : 0 < Ξ := hgrid.2.1
  have hβ : a.gain ≤ Ξ := ha.2.2.2.2.1
  have hαΞ : α ≤ Ξ * L / 16 := hα.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hi := hp.level_bounds a.level ha.1
  have hj := hp.level_bounds (groupDepth m s κ₁ Ξ a.level) hg.2.1
  have hnw : |p.nw a.level| ≤ δ₀ * L := by
    simpa only [zero_mul,sub_zero] using hi.2.2.2.2.1
  have hβL := mul_le_mul_of_nonneg_right hβ hL.le
  have hδL := mul_le_mul_of_nonneg_right hδΞ hL.le
  have hsum : a.gain * L + |p.nw a.level| + 4 * α ≤ 2 * Ξ * L := by
    nlinarith only [hβL,hnw,hδL,hαΞ,hΞ,hL]
  refine ⟨by rw [hb]; exact hg.1,?_⟩
  rw [hb]
  calc
    _ ≤ Nk ^ ((κ₁ * s a.level + δ₀) * L) *
        Nk ^ (a.gain * L + |p.nw a.level| + 4 * α) :=
      mul_le_mul_of_nonneg_right hi.2.2.2.1 (Real.rpow_nonneg (by linarith only [hNk]) _)
    _ = Nk ^ (((κ₁ * s a.level + δ₀) * L) +
        (a.gain * L + |p.nw a.level| + 4 * α)) :=
      (Real.rpow_add (by linarith only [hNk] : 0 < Nk) _ _).symm
    _ ≤ Nk ^ ((κ₁ * s (groupDepth m s κ₁ Ξ a.level) - δ₀) * L) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith only [hNk])
        (by nlinarith only [hg.2.2.2.2.1,hsum])
    _ ≤ _ := hj.2.2.1

include hp ha in
/-- Heavy at the prescribed original depth is the direct frozen exit.
All scale, fit, derivative and original-reference budgets are derived here;
the one-packet heavy-group assertion is the only branch condition. -/
theorem direct_candidate_at_groupDepth {ρ u0 : ℝ} (hNk : 2 ≤ Nk) (hL : 0 < L)
    (hgrid : Grid κ₁ ρ m s Ξ δ₀ u0) (hκ : 0 < κ₁) (hκ1 : κ₁ ≤ 1)
    (he : 0 < e) (he1 : e ≤ 1 / 8) (hfitSmall : Ξ ≤ e * κ₁ ^ 2 / 64)
    (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hα : α ≤ groupToleranceBound L ρ Ξ)
    (hfour : 4 ≤ Nk ^ (Ξ * L / 2)) (htwo : 2 ≤ Nk ^ (L / 8))
    (hν : ∀ w,IsProbabilityMeasure (ν w)) (hB : ∀ w,0 < B w)
    {Mc : ℕ} (hMc : 3 * Mf + 9 ≤ Mc) (d₁ τ : ℝ) (hτ : 0 ≤ τ)
    (v : Fin a.n) (b : Fin p.C)
    (hw : p.world (a.original v) = p.world b)
    (hb : p.lev b = groupDepth m s κ₁ Ξ a.level) (g : ℤ)
    (hmass : ENNReal.ofReal
      (Nk ^ (-((d₁ * Ξ + ρ * Ξ) * L) - τ) / (2 : ℝ) ^ p.T (p.lev b)) *
        ν (p.world b) (p.assigned b) ≤
      ((ν (p.world b)).prod volume)
        (a.localGroupEvent H v b (groupWidth Nk L ρ Ξ (p.r (p.lev b))) g)) :
    DirectCandidate Nk L W ν B Mc d₁ ρ Ξ τ p.r p.T p.C p.lev p.world p.bin p.assigned H := by
  have hg := groupDepth_actual hp ha hNk hL hgrid hκ hκ1 he he1 hfitSmall hρ hρ1
  have hΞ : 0 < Ξ := hgrid.2.1
  have hα0 : α ≤ ρ * Ξ * L := hα.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hαΞ : α ≤ Ξ * L / 4 := by
    have hh : α ≤ Ξ * L / 16 := hα.trans ((min_le_right _ _).trans (min_le_right _ _))
    nlinarith only [hh,hΞ,hL]
  rw [← hb] at hg
  obtain ⟨hwpos,hwone,hbud⟩ := groupWidth_budget hNk hL hΞ hρ hα0 hαΞ
    (show p.r (p.lev b) + 2 * Ξ * L ≤ p.r a.level + e *
      (Real.log ((2 : ℝ) ^ p.T a.level) / Real.log Nk) by
        nlinarith only [hg.2.2.2.2.2.1])
    hg.2.2.2.2.2.2 hfour htwo
  exact direct_candidate_of_local_heavy_group hp ha hNk hν hB v b hw hg.1.le
    hMc d₁ ρ τ Ξ (groupWidth Nk L ρ Ξ (p.r (p.lev b))) g le_rfl
    hgrid.2.2.1 hg.2.2.2.1 hwpos hwone (hbud τ hτ).1 hg.2.2.1 (hbud τ hτ).2 hmass

end Actual

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
