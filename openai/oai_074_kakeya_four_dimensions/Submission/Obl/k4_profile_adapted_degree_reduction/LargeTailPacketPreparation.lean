import Submission.Obl.k4_profile_adapted_degree_reduction.LargeTailPreparation
import Submission.Obl.k4_profile_adapted_degree_reduction.OriginalBroadPacket

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open Set MeasureTheory Filter

noncomputable section

set_option maxHeartbeats 2000000 in
/-- The entire original large-tail branch reduces to the genuine Width exit
or a concrete broad original PACKET source, with normalized native cap,
full original prior reference, original time blocks and same-group witnesses. -/
theorem large_tail_original_packet_preparation (q : ℕ) (hq : 2 ≤ q)
    {κ₁ S η ρ e : ℝ} (hκ₁ : 0 < κ₁) (hκ₁1 : κ₁ ≤ 1)
    (hS : 0 < S) (hη : 0 < η) (he : 0 < e) (he8 : e ≤ 1/8) :
    ∃ e0 : ℝ, 0 < e0 ∧ ∀ (m : ℕ) (s : ℕ → ℝ) (gain δ₀ u0 : ℝ),
      Ο κ₁ ρ m s gain δ₀ u0 → gain ≤ e0 → gain ≤ e*κ₁^2/64 →
    ∀ N K L d W ω ν E P B f g G, pb N K L d S η W ω ν E P B f g G →
    ∀ Mp Dp Mf Df : ℕ, ∃ M₀ D₀ : ℕ, ∀ Mi Di : ℕ, M₀ ≤ Mi → D₀ ≤ Di →
    ∀ τ : ℝ, 0 < τ → ∃ α : ℝ, 0 < α ∧ α ≤ 1 ∧ 2*α ≤ gain*L/100 ∧
    ∃ σ : ℝ, 0 < σ ∧ σ ≤ 2*α ∧ ∃ k₀ : ℕ, ∀ k, k₀ ≤ k →
    ∀ r T nw κ C lev par γ j c u Q R A F lst,
      Ψ (N k) L (W k) (ω k) (ν k) (E k) (B k) f κ₁ m s δ₀ Mp Dp σ r T nw κ C
        lev par γ j c u Q R A F lst →
    ∀ H : Fin (W k) → Set Ev,
      (∀ w, MeasurableSet (H w) ∧ H w ⊆ {p | ∃ b : Fin C, lev b = m-1 ∧ γ b = w ∧ p ∈ F b}) →
    ∀ dd : AtlasData (W k) C,
      dd.Valid (N k) L (W k) (ω k) (ν k) (E k) (B k) m s r T nw gain κ Mf Df q α e
        C lev γ j R A F H →
    ∀ keep : Fin dd.C₂ → Prop,
      (∀ b, keep b → δ (N k) (r dd.i+(e/2)*(Real.log ((2 : ℝ)^T dd.i)/Real.log (N k))) <
        4*2^q*(N k)^((2*q : ℝ)*α)*dd.higherMass T j b) →
      ENNReal.ofReal ((N k)^(-α)*κ⁻¹/32) ≤ (dd.mask keep).mass (ω k) (ν k) γ H →
    wi (N k) L (W k) (ω k) (ν k) (E k) (B k) m r T nw gain Mi Di τ ∨
      ∃ hj : (∀ b, j ((dd.mask keep).Χ b) < 2^T (dd.mask keep).i),
        (dd.mask keep).Valid (N k) L (W k) (ω k) (ν k) (E k) (B k) m s r T nw gain κ
          Mf Df q (2*α) e C lev γ j R A F H ∧
        (∀ b, ((dd.mask keep).F₂ b).Nonempty →
          δ (N k) (r (dd.mask keep).i+(e/2)*
            (Real.log ((2 : ℝ)^T (dd.mask keep).i)/Real.log (N k))) <
          4*2^q*(N k)^((2*q : ℝ)*(2*α))*(dd.mask keep).higherMass T j b) ∧
        (dd.mask keep).BroadPacketSource (N k) L (2*α) e gain κ₁ S q hq m s r T lev j γ
          R A F H (B k) (ω k) (ν k) (E k) hj := by
  obtain ⟨e0, he0, hPrepare⟩ := large_tail_original_preparation (ρ := ρ) q hq hκ₁ hκ₁1 hS hη he he8
  refine ⟨e0, he0, ?_⟩
  intro m s gain δ₀ u0 hgrid hgain0 hge N K L d W ω ν E P B f g G hp Mp Dp Mf Df
  obtain ⟨M₀, D₀, hFormats⟩ := hPrepare m s gain δ₀ u0 hgrid hgain0 hge
    N K L d W ω ν E P B f g G hp Mp Dp Mf Df
  refine ⟨M₀, D₀, ?_⟩
  intro Mi Di hMi hDi τ hτ
  obtain ⟨α, hα, hα1, hαg, σ, hσ, hσa, kSource, hSource⟩ := hFormats Mi Di hMi hDi τ hτ
  obtain ⟨kPower, hPower⟩ := eventually_atTop.mp
    (((tendsto_rpow_atTop (by positivity : 0 < 2*α)).comp hp.2.1).eventually_ge_atTop (32 : ℝ))
  refine ⟨α, hα, hα1, hαg, σ, hσ, hσa, max kSource kPower, ?_⟩
  intro k hk r T nw κ C lev par γ j c u Q R A F lst hpath H hH dd hd keep hlarge hmass
  rcases hSource k (le_of_max_le_left hk) r T nw κ C lev par γ j c u Q R A F lst hpath H
    (fun w => (hH w).1) dd hd keep hlarge hmass with hwi | ⟨hj, hMask, hHigh, hBroad⟩
  · exact Or.inl hwi
  · have hN : 1 ≤ N k := by linarith [hp.1 k]
    have hκa : κ ≤ (N k)^(2*α) := hpath.2.1.trans
      (Real.rpow_le_rpow_of_exponent_le hN hσa)
    let uAng := min (gain*L) (η*L)/2
    let ζ := S*uAng/100
    have hL : 0 < L := hp.2.2.2.1
    have hg : 0 < gain := hgrid.2.1
    have hgainL : 0 < gain*L := mul_pos hg hL
    have hu : 0 < uAng := by dsimp only [uAng]; positivity
    have hug : uAng ≤ gain*L := by
      have hh := min_le_left (gain*L) (η*L)
      dsimp only [uAng]
      linarith
    have hζ : ζ ≤ S*(gain*L) := by
      have hh := mul_le_mul_of_nonneg_left hug hS.le
      dsimp only [ζ]
      nlinarith [mul_pos hS hu]
    have hPacket := original_broad_deep_source_cap (uAng := uAng) (ζ := ζ) hp k hpath hMask
      hq hκ₁ hκ₁1 he he8 hgrid hge (by positivity) hαg hκa
      (hPower k (le_of_max_le_right hk)) hζ hj (fun w => (hH w).2) hBroad
    exact Or.inr ⟨hj, hMask, hHigh, hPacket⟩

end
end Submission.Obl.k4_profile_adapted_degree_reduction
