import Submission.Obl.k4_profile_adapted_degree_reduction.StripWidth

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open Set MeasureTheory
open Submission.Lib.K4XInterface

noncomputable section

variable {Nk L : ℝ} {W : ℕ} {ω : Fin W → ℝ} {ν : Fin W → Measure Ln}
    {E : Fin W → Set Ev} {B : Fin W → ℝ} {m : ℕ} {s r : ℕ → ℝ}
    {T : ℕ → ℕ} {nw : ℕ → ℝ} {gain κ : ℝ}
    {Mf Df q : ℕ} {α e : ℝ} {C : ℕ}
    {lev : Fin C → ℕ} {γ : Fin C → Fin W} {j : Fin C → ℕ}
    {R : Fin C → Po} {A : Fin C → Set Ln} {F : Fin C → Set Ev}
    {H : Fin W → Set Ev} {d : AtlasData W C}

/-- Once the actual atlas has reached full beta, its unchanged original
charts and terminal lists are the full frozen Width exit. -/
theorem AtlasData.Valid.wi_of_full_gain
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    (hN : 1 ≤ Nk) (hL : 0 ≤ L) (hB : ∀ w, 0 ≤ B w)
    (hκ : 0 < κ) (hκcap : κ ≤ Nk^α) (hβ : gain ≤ d.β)
    (hj : ∀ b, j (d.Χ b) < 2^T d.i) (hdepth : r d.i+2*gain*L ≤ L)
    {Mi Di : ℕ} {τ : ℝ} (hM : Mf ≤ Mi) (hD : Df ≤ Di) (hα : α ≤ τ)
    (hmargin : 16*Nk^(-τ) ≤ Nk^(-2*α)) :
    wi Nk L W ω ν E B m r T nw gain Mi Di τ := by
  classical
  have hN0 : 0 < Nk := zero_lt_one.trans_le hN
  have hαpow : Nk^α ≤ Nk^τ := Real.rpow_le_rpow_of_exponent_le hN hα
  have hMpow : Nk^Mf ≤ Nk^Mi := pow_le_pow_right₀ hN hM
  have hcharts := hd.2.2.2.2.2.2.2.2.1
  let j₂ (a : Fin d.C₂) : Fin (2^T d.i) := ⟨j (d.Χ a),hj a⟩
  apply wi_of_family d.i hd.1 hdepth (γ ∘ d.Χ) j₂ d.c₂ d.u₂ d.Q₂ (R ∘ d.Χ) d.A₂ d.F₂
  · simpa only [Fintype.card_fin] using hd.2.2.2.2.2.1.trans hMpow
  · intro a a' hne hw ht
    exact hd.2.2.2.2.2.2.1 a a' hne hw (congrArg Fin.val ht)
  · intro w o
    have hsub : (Finset.univ.filter fun a => γ (d.Χ a) = w ∧
        ∃ x ∈ d.F₂ a, obs (B w) (δ Nk L) x = o) ⊆ d.lst₂ w o := by
      intro a ha
      obtain ⟨hw,x,hx,ho⟩ := (Finset.mem_filter.mp ha).2
      have hh := hd.stripParent_known hj a x hx
      change a ∈ d.lst₂ (γ (d.Χ a)) (obs (B (γ (d.Χ a))) (δ Nk L) x) at hh
      simpa only [hw,ho] using hh
    exact (show (_ : ℝ) ≤ ((d.lst₂ w o).card : ℝ) by
      exact_mod_cast Finset.card_le_card hsub).trans
        ((hd.2.2.2.2.2.2.2.1 w o).trans hαpow)
  · intro a
    exact gchart_mono (hcharts a).2.1 hN hM hD (Real.rpow_pos_of_pos hN0 α)
      hαpow (hB _) (fun _ => True.intro)
  · intro a
    exact (hcharts a).2.2.2.2.2.1.trans
      (Real.rpow_le_rpow_of_exponent_le hN (by nlinarith))
  · have hinv : Nk^(-α) ≤ κ⁻¹ := by
      rw [Real.rpow_neg hN0.le]
      exact (inv_le_inv₀ (Real.rpow_pos_of_pos hN0 α) hκ).mpr hκcap
    have hprod : Nk^(-α)*Nk^(-α) = Nk^(-2*α) := by
      rw [← Real.rpow_add hN0]
      congr 1
      ring
    have hreal : Nk^(-τ) ≤ Nk^(-α)*κ⁻¹/16 := by
      have hh := mul_le_mul_of_nonneg_left hinv (Real.rpow_nonneg hN0.le (-α))
      rw [hprod] at hh
      linarith
    apply (ENNReal.ofReal_le_ofReal hreal).trans
    apply hd.2.2.2.2.2.2.2.2.2.2.trans
    apply Finset.sum_le_sum
    intro a _
    exact mul_le_mul' le_rfl (measure_mono inter_subset_left)

end
end Submission.Obl.k4_profile_adapted_degree_reduction
