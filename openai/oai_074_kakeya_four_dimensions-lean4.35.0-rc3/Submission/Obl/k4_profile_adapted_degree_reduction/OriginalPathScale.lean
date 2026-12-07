import Submission.Obl.k4_profile_adapted_degree_reduction.AtlasData

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open MeasureTheory Set

noncomputable section

variable {Nk L : ℝ} {W : ℕ} {ω : Fin W → ℝ} {ν : Fin W → Measure Ln}
    {E : Fin W → Set Ev} {B : Fin W → ℝ} {m : ℕ} {s r : ℕ → ℝ}
    {T : ℕ → ℕ} {nw : ℕ → ℝ} {gain κ : ℝ}
    {Mf Df q : ℕ} {α e : ℝ} {C : ℕ}
    {lev : Fin C → ℕ} {γ : Fin C → Fin W} {j : Fin C → ℕ}
    {R : Fin C → Po} {A : Fin C → Set Ln} {F : Fin C → Set Ev}
    {H : Fin W → Set Ev} {d : AtlasData W C}
    {f : ℝ → ℝ} {κ₁ δ₀ σ : ℝ} {Mp Dp : ℕ}
    {par : Fin C → Fin C} {c u : Fin C → P2}
    {Q : Fin C → Matrix (Fin 2) (Fin 2) ℝ}
    {lst : ℕ → Fin W → Ob → Finset (Fin C)}

/-- At the actual atlas level the original path supplies its exact time block,
room for the full width gain, and a positive normalized clock lower bound. -/
theorem AtlasData.Valid.original_path_scales
    (hpath : Ψ Nk L W ω ν E B f κ₁ m s δ₀ Mp Dp σ r T nw κ C
      lev par γ j c u Q R A F lst)
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    (hN : 2 ≤ Nk) (hL : 0 ≤ L) (hκ₁ : 0 < κ₁) (hκ₁1 : κ₁ ≤ 1)
    (hδ : 0 ≤ δ₀) (hδ1 : δ₀ ≤ 1) (hδκ : δ₀ ≤ κ₁/100)
    (hroom : δ₀+2*gain ≤ 1/2) :
    (∀ b, j (d.Χ b) < 2^T d.i) ∧
      r d.i ≤ L ∧ r d.i+2*gain*L ≤ L ∧
      (2 : ℝ)^T d.i ≤ Nk^⌈2*L⌉₊ ∧
      κ₁*L/5 ≤ Real.log ((2 : ℝ)^T d.i)/Real.log Nk ∧
      Real.log ((2 : ℝ)^T d.i)/Real.log Nk ≤ 2*L := by
  have hN0 : 0 < Nk := by linarith
  have hN1 : 1 ≤ Nk := by linarith
  have hlog : 0 < Real.log Nk := Real.log_pos (by linarith)
  have hlevel := hpath.2.2.2.2.1 d.i hd.1
  obtain ⟨hr, hrpos, hTlo, hTup, hnw, hmass⟩ := hlevel
  have hslo : 1/4 ≤ s d.i := hd.2.1
  have hshi : s d.i ≤ 1/2 := hd.2.2.1
  have hrup : r d.i ≤ (s d.i+δ₀)*L := by
    have hh := (abs_le.mp hr).2
    nlinarith
  have hclocklo : (κ₁*s d.i-δ₀)*L ≤ Real.log ((2 : ℝ)^T d.i)/Real.log Nk := by
    apply (le_div_iff₀ hlog).mpr
    have hh := Real.log_le_log (Real.rpow_pos_of_pos hN0 _) hTlo
    rwa [Real.log_rpow hN0] at hh
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro b
    have hlev : lev (d.Χ b) = d.i := (hd.2.2.2.2.2.2.2.2.1 b).1
    have hj := (hpath.2.2.2.2.2.2.2 (d.Χ b)).2.1
    rwa [hlev] at hj
  · nlinarith
  · nlinarith
  · apply hTup.trans
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le hN1
    have hs : κ₁*s d.i+δ₀ ≤ 2 := by nlinarith
    exact (mul_le_mul_of_nonneg_right hs hL).trans (Nat.le_ceil _)
  · apply le_trans _ hclocklo
    have hh : κ₁/5 ≤ κ₁*s d.i-δ₀ := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hh hL]
  · have hh : Real.log ((2 : ℝ)^T d.i)/Real.log Nk ≤ (κ₁*s d.i+δ₀)*L := by
      apply (div_le_iff₀ hlog).mpr
      have hh := Real.log_le_log (by positivity : (0 : ℝ) < 2^T d.i) hTup
      rwa [Real.log_rpow hN0] at hh
    have hs : κ₁*s d.i+δ₀ ≤ 2 := by nlinarith
    exact hh.trans (by nlinarith [mul_le_mul_of_nonneg_right hs hL])

/-- The original own-fit scale lies before the terminal observation scale. -/
theorem AtlasData.Valid.original_fit_depth_le
    (hpath : Ψ Nk L W ω ν E B f κ₁ m s δ₀ Mp Dp σ r T nw κ C
      lev par γ j c u Q R A F lst)
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    (hN : 2 ≤ Nk) (hL : 0 ≤ L) (hκ₁ : 0 < κ₁) (hκ₁1 : κ₁ ≤ 1)
    (hδ : 0 ≤ δ₀) (hδκ : δ₀ ≤ κ₁/100) (hroom : δ₀+2*gain ≤ 1/2)
    (he : e ≤ 1/8) :
    r d.i+e*(Real.log ((2 : ℝ)^T d.i)/Real.log Nk) ≤ L := by
  have hδ100 : δ₀ ≤ 1/100 := by linarith
  have hs := hd.original_path_scales hpath hN hL hκ₁ hκ₁1 hδ (by linarith) hδκ hroom
  have hclock0 : 0 ≤ Real.log ((2 : ℝ)^T d.i)/Real.log Nk := by
    nlinarith [hs.2.2.2.2.1]
  have hmul := mul_le_mul he hs.2.2.2.2.2 hclock0 (by norm_num : (0 : ℝ) ≤ 1/8)
  have hr := (abs_le.mp (hpath.2.2.2.2.1 d.i hd.1).1).2
  have hδL := mul_le_mul_of_nonneg_right hδ100 hL
  have hsL := mul_le_mul_of_nonneg_right hd.2.2.1 hL
  nlinarith

/-- The original option bounds alone imply all small-error hypotheses above.
No grid, path, atlas, or ambient polynomial budget enters these estimates. -/
theorem option_scale_bounds {κ₁ gain δ₀ e : ℝ}
    (hκ₁ : 0 < κ₁) (hκ₁1 : κ₁ ≤ 1) (hg : 0 < gain) (hg8 : gain ≤ 1/8)
    (hδ : 0 < δ₀) (hδg : δ₀ ≤ gain/100)
    (he : 0 < e) (he8 : e ≤ 1/8) (hge : gain ≤ e*κ₁^2/64) :
    δ₀ ≤ 1 ∧ δ₀ ≤ κ₁/100 ∧ δ₀+2*gain ≤ 1/2 := by
  have hκsq : κ₁^2 ≤ κ₁ := by nlinarith
  have hgain : gain ≤ κ₁/512 := by nlinarith
  refine ⟨by linarith, by linarith, by linarith⟩

end
end Submission.Obl.k4_profile_adapted_degree_reduction
