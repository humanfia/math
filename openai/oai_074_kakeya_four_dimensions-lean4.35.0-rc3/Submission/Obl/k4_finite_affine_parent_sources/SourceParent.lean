-- Adapted from o232 (k4_finite_positive_prepared_models), session branches merged: x0891 1eea2098, x0807 96b53fe0, x0812 ed32fd12, x0923 e804508c; namespace and module path renamed to k4_finite_affine_parent_sources.
import Submission.Obl.k4_finite_affine_parent_sources.SourceSet

/-!
# A dense parent at any level

If a terminal residual `H'` has weighted original mass at least `β`, then at every level `i`
some label `a` has at least the fraction `β / 2` of its counted set in `H'`: the level-`i`
counted sets cover the terminal incidences, and the level-`i` packets weigh at most one
(`assignment_time_budget`). This is the density `c₀` of `SourceSelectionSpec`.

Written by x0891 for o232.
-/

namespace Submission.Obl.k4_finite_affine_parent_sources

open MeasureTheory Set
open Submission.Obl.k4_finite_forest_width_selection

noncomputable section

section Path

variable {W m Mp Dp : ℕ} {p : PathData W} {ℓ Nk L κ₁ δ₀ σ : ℝ}
    {ω : Fin W → ℝ} {ν : Fin W → Measure Trajectory}
    {E : Fin W → Set Incidence} {B : Fin W → ℝ} {f : ℝ → ℝ} {sg : ℕ → ℝ}
    (hp : p.Valid ℓ Nk L ω ν E B f κ₁ m sg δ₀ Mp Dp σ)

include hp

/-- **A dense parent at any level.** -/
theorem exists_dense_parent (hν : ∀ w, IsProbabilityMeasure (ν w))
    (hω₀ : ∀ w, 0 ≤ ω w) (hω : ∑ w, ω w = 1)
    (H' : Fin W → Set Incidence)
    (hH'T : ∀ w, H' w ⊆ TerminalInc W p.C m p.lev p.world p.counted w)
    {β : ℝ} (hβ : 0 < β)
    (hmass : ENNReal.ofReal β ≤ ∑ w, ENNReal.ofReal (ω w) * ((ν w).prod volume) (H' w))
    (i : ℕ) (hi : i < m) :
    ∃ a : Fin p.C, p.lev a = i ∧
      ENNReal.ofReal (β / 2) * ((ν (p.world a)).prod volume) (p.counted a) ≤
        ((ν (p.world a)).prod volume) (H' (p.world a) ∩ p.counted a) := by
  classical
  by_contra hcon
  push Not at hcon
  -- the level-`i` counted sets cover each world's residual
  have hcover : ∀ w, ((ν w).prod volume) (H' w) ≤
      ∑ b ∈ Finset.univ.filter (fun b => p.world b = w ∧ p.lev b = i),
        ((ν w).prod volume) (H' w ∩ p.counted b) := by
    intro w
    have hsub : H' w ⊆ ⋃ b ∈ Finset.univ.filter (fun b => p.world b = w ∧ p.lev b = i),
        (H' w ∩ p.counted b) := by
      intro z hz
      obtain ⟨old, hold, hw, hzold⟩ := hH'T w hz
      have hil : i ≤ p.lev old := by rw [hold]; omega
      obtain ⟨hal, haw, hsubc⟩ := hp.ancestor old i hil
      simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨forestAncestor p.lev p.par old i, ⟨haw.trans hw, hal⟩, hz, hsubc hzold⟩
    exact (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
  -- regroup the weighted residual mass by labels of level `i`
  have hregroup : ∑ w, ENNReal.ofReal (ω w) * ((ν w).prod volume) (H' w) ≤
      ∑ b, if p.lev b = i then ENNReal.ofReal (ω (p.world b)) *
        ((ν (p.world b)).prod volume) (H' (p.world b) ∩ p.counted b) else 0 := by
    calc ∑ w, ENNReal.ofReal (ω w) * ((ν w).prod volume) (H' w)
        ≤ ∑ w, ENNReal.ofReal (ω w) *
            ∑ b ∈ Finset.univ.filter (fun b => p.world b = w ∧ p.lev b = i),
              ((ν w).prod volume) (H' w ∩ p.counted b) := by
          gcongr with w
          exact hcover w
      _ = ∑ w, ∑ b ∈ Finset.univ.filter (fun b => p.world b = w),
            (if p.lev b = i then ENNReal.ofReal (ω (p.world b)) *
              ((ν (p.world b)).prod volume) (H' (p.world b) ∩ p.counted b) else 0) := by
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [Finset.mul_sum, ← Finset.filter_filter, Finset.sum_filter]
          refine Finset.sum_congr rfl fun b hb => ?_
          have hbw : p.world b = w := (Finset.mem_filter.mp hb).2
          subst hbw
          rfl
      _ = ∑ b, if p.lev b = i then ENNReal.ofReal (ω (p.world b)) *
            ((ν (p.world b)).prod volume) (H' (p.world b) ∩ p.counted b) else 0 :=
          Finset.sum_fiberwise _ _ _
  -- every level-`i` label is sparse, so the regrouped mass is at most `β / 2`
  have hbound : (∑ b, if p.lev b = i then ENNReal.ofReal (ω (p.world b)) *
        ((ν (p.world b)).prod volume) (H' (p.world b) ∩ p.counted b) else 0) ≤
      ENNReal.ofReal (β / 2) * ∑ b, if p.lev b = i then ENNReal.ofReal (ω (p.world b)) *
        (ν (p.world b)).prod volume (p.packet b) else 0 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro b _
    split_ifs with hb
    · have h2 : ((ν (p.world b)).prod volume) (p.counted b) ≤
          ((ν (p.world b)).prod volume) (p.packet b) :=
        measure_mono fun z hz =>
          ⟨(hp.counted_support b z hz).2.1, (hp.counted_support b z hz).2.2.1⟩
      calc ENNReal.ofReal (ω (p.world b)) *
            ((ν (p.world b)).prod volume) (H' (p.world b) ∩ p.counted b)
          ≤ ENNReal.ofReal (ω (p.world b)) *
              (ENNReal.ofReal (β / 2) * ((ν (p.world b)).prod volume) (p.packet b)) :=
            mul_le_mul' le_rfl ((hcon b hb).le.trans (mul_le_mul' le_rfl h2))
        _ = ENNReal.ofReal (β / 2) * (ENNReal.ofReal (ω (p.world b)) *
              (ν (p.world b)).prod volume (p.packet b)) := by ring
    · simp
  have hbudget := hp.assignment_time_budget hν hω₀ hω i
  have hle : ENNReal.ofReal β ≤ ENNReal.ofReal (β / 2) :=
    calc ENNReal.ofReal β ≤ _ := hmass
      _ ≤ _ := hregroup
      _ ≤ _ := hbound
      _ ≤ ENNReal.ofReal (β / 2) * 1 := mul_le_mul' le_rfl hbudget
      _ = ENNReal.ofReal (β / 2) := mul_one _
  rw [ENNReal.ofReal_le_ofReal_iff (by linarith)] at hle
  linarith

end Path

end

end Submission.Obl.k4_finite_affine_parent_sources
