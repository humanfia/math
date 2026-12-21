import Submission.Obl.k4_profile_adapted_degree_reduction.CoherentUniformIteration
import Submission.Obl.k4_profile_adapted_degree_reduction.AtlasFitMono

/-!
# The incoherent large-tail step (session x1098)

`IncoherentStep` is x1099's `UniformSourceStep` with the coherent alternative moved into the
hypotheses. On a large-tail mask that has no original coherent native-velocity strip source, one
of the three frozen exits must hold. With x1099's iteration it is exactly what the frozen degree
reduction still needs:

* `step_of_incoherent`: a classical case split on the coherent source gives `UniformSourceStep`;
* `statement_of_incoherent`: hence the frozen statement (`Statement`, definitionally the type of
  `Submission.k4_profile_adapted_degree_reduction`);
* `incoherent_of_statement`: conversely the frozen statement implies `IncoherentStep`, so this
  step can fail only if o291 fails.

Expected proof: x1055's `large_tail_coarse_original_preparation` turns a large-tail mask without a
coherent source into an actual heavy original source; x1057's engine restores a quadratic test on
it; the return to a full original packet (capacity) is the open part.
-/

namespace Submission.Obl.k4_profile_adapted_degree_reduction.Incoherent

open MeasureTheory
open Submission.Obl.k4_profile_adapted_degree_reduction
open Submission.Obl.k4_profile_adapted_degree_reduction.CoherentUniformIteration

noncomputable section

/-- The large-tail step when the large-tail mask has no coherent source. All three frozen exits
are allowed. The quantifier order is the one of `UniformSourceStep`. -/
def IncoherentStep : Prop :=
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
      ¬ (a.mask keep).CoherentSource (N k) (64*α) κ
        ((1+2*(N k)^(2*α))/(N k)^(2*(step*gain*L))) T j γ H (ω k) (ν k) →
      (wi (N k) L (W k) (ω k) (ν k) (E k) (B k) m r T nw gain Mi Di τ ∨
        cd cc J D (N k) L (W k) (ν k) (B k) Mi d₁ ρ gain τ r T C lev γ j A H) ∨
        Δ (N k) L (W k) (ω k) (ν k) (E k) (B k) m s r T nw gain κ M2 D2 2 α2 e1
          C lev γ j R A F H

/-- The coherent/incoherent case split. -/
theorem step_of_incoherent (h : IncoherentStep) : UniformSourceStep := by
  classical
  intro hmk cc hcc d₁ κ₁ S η ρ hd₁0 hd₁1 hκ₁ hκ₁1 hS hη hρ hd₁ρ q hq e he he8
  obtain ⟨Dc, hDc⟩ := h hmk cc hcc d₁ κ₁ S η ρ hd₁0 hd₁1 hκ₁ hκ₁1 hS hη hρ hd₁ρ q hq e he he8
  refine ⟨Dc, fun D hD J hJ hA => ?_⟩
  obtain ⟨step, e1, e0, θ, h1, h2, h3, h4, h5, h6, hred⟩ := hDc D hD J hJ hA
  refine ⟨step, e1, e0, θ, h1, h2, h3, h4, h5, h6, ?_⟩
  intro m s gain δ₀ u0 hgrid hδ hg0 hge N K L d W ω ν E P B f g G hpb hprof Mp Dp Mf Df
  obtain ⟨M2, D2, M₀, D₀, hred2⟩ := hred m s gain δ₀ u0 hgrid hδ hg0 hge N K L d W ω ν E P B
    f g G hpb hprof Mp Dp Mf Df
  refine ⟨M2, D2, M₀, D₀, fun Mi Di hMi hDi τ hτ α2 hα2 hα21 αMax hαMax => ?_⟩
  obtain ⟨α, hα, hα1, hαM, σ, hσ, k₀, hk⟩ := hred2 Mi Di hMi hDi τ hτ α2 hα2 hα21 αMax hαMax
  refine ⟨α, hα, hα1, hαM, σ, hσ, k₀, ?_⟩
  intro k hk0 r T nw κ C lev par γ j c u Q R A F lst hΨ H hH hHm a ha keep hhigh hmass
  by_cases hcoh : (a.mask keep).CoherentSource (N k) (64*α) κ
      ((1+2*(N k)^(2*α))/(N k)^(2*(step*gain*L))) T j γ H (ω k) (ν k)
  · exact Or.inr hcoh
  · exact Or.inl (hk k hk0 r T nw κ C lev par γ j c u Q R A F lst hΨ H hH hHm a ha keep hhigh
      hmass hcoh)

/-- With x1099's iteration, the incoherent step proves the frozen degree reduction. -/
theorem statement_of_incoherent (h : IncoherentStep) : Statement :=
  statement_of_uniform_source_step (step_of_incoherent h)

/-- Conversely the frozen degree reduction implies the incoherent step (slack and fit-exponent
monotonicity of the frozen atlas), so the step is no stronger than o291. -/
theorem incoherent_of_statement (h : Statement) : IncoherentStep := by
  intro hmk cc hcc d₁ κ₁ S η ρ hd₁0 hd₁1 hκ₁ hκ₁1 hS hη hρ hd₁ρ q hq3 e he he8
  obtain ⟨Dc, hDc⟩ := h hmk cc hcc d₁ κ₁ S η ρ hd₁0 hd₁1 hκ₁ hκ₁1 hS hη hρ hd₁ρ q e he he8
  refine ⟨Dc, fun D hD J hJ hA => ?_⟩
  obtain ⟨e1, e0, θ, he1, he1e, he18, he0, hθ, hred⟩ := hDc D hD J hJ hA
  refine ⟨1, min e1 (e/2), e0, θ, one_pos, le_rfl, lt_min he1 (by linarith), min_le_right _ _,
    he0, hθ, ?_⟩
  intro m s gain δ₀ u0 hgrid hδ hg0 hge N K L d W ω ν E P B f g G hpb hprof Mp Dp Mf Df
  obtain ⟨M2, D2, M₀, D₀, hred2⟩ := hred m s gain δ₀ u0 hgrid hδ hg0 hge N K L d W ω ν E P B
    f g G hpb hprof Mp Dp Mf Df
  refine ⟨M2, D2, M₀, D₀, fun Mi Di hMi hDi τ hτ α2 hα2 hα21 αMax hαMax => ?_⟩
  obtain ⟨α, hα, hα1, σ, hσ, k₀, hk⟩ := hred2 Mi Di hMi hDi τ hτ α2 hα2 hα21
  refine ⟨min α αMax, lt_min hα hαMax, (min_le_left _ _).trans hα1, min_le_right _ _, σ, hσ,
    k₀, ?_⟩
  intro k hk0 r T nw κ C lev par γ j c u Q R A F lst hΨ H hH hHm a ha _ _ _ _
  have hN2 : 2 ≤ N k := hpb.1 k
  have hN : 1 ≤ N k := by linarith
  have hκ : (0 : ℝ) ≤ κ := by linarith [hΨ.1]
  have hB : ∀ w, 0 ≤ B k w := by
    obtain ⟨M, D', hMD⟩ := hpb.2.2.2.2.2.2.2.2.1
    exact fun w => ((hMD k).2.2.2.1 w).2.1.le
  have hΔ := atlas_mono hN hκ hB le_rfl le_rfl le_rfl (min_le_left α αMax)
    ((atlas_iff_exists_data _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mpr ⟨a, ha⟩)
  rcases hk k hk0 r T nw κ C lev par γ j c u Q R A F lst hΨ H hH hHm hΔ with hx | hq2
  · exact Or.inl hx
  · exact Or.inr (atlas_fit_mono hN2 hκ hB (min_le_left _ _) hq2)

end

end Submission.Obl.k4_profile_adapted_degree_reduction.Incoherent
