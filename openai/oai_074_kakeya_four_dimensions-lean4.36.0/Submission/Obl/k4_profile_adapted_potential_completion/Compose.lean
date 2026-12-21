import Submission.Obl.k4_profile_adapted_potential_completion.SplitInterfaces

set_option linter.unusedVariables false

namespace Submission.Obl.k4_profile_adapted_potential_completion

/-- Increasing the path slack preserves all original objects. -/
theorem path_mono_slack
    {Nk L : ℝ} {W : ℕ} {ω : Fin W → ℝ}
    {ν : Fin W → MeasureTheory.Measure Ln} {E : Fin W → Set Ev}
    {B : Fin W → ℝ} {f : ℝ → ℝ} {κ₁ : ℝ} {m : ℕ} {s : ℕ → ℝ}
    {δ₀ : ℝ} {Mp Dp : ℕ} {σa σb : ℝ} {r : ℕ → ℝ} {T : ℕ → ℕ}
    {nw : ℕ → ℝ} {κ : ℝ} {C : ℕ} {lev : Fin C → ℕ} {par : Fin C → Fin C}
    {γ : Fin C → Fin W} {j : Fin C → ℕ} {c u : Fin C → P2}
    {Q : Fin C → Matrix (Fin 2) (Fin 2) ℝ} {R : Fin C → Po}
    {A : Fin C → Set Ln} {F : Fin C → Set Ev}
    {lst : ℕ → Fin W → Ob → Finset (Fin C)}
    (hN : 1 ≤ Nk) (hσ : σa ≤ σb)
    (hp : path Nk L W ω ν E B f κ₁ m s δ₀ Mp Dp σa
      r T nw κ C lev par γ j c u Q R A F lst) :
    path Nk L W ω ν E B f κ₁ m s δ₀ Mp Dp σb
      r T nw κ C lev par γ j c u Q R A F lst :=
  ⟨hp.1, hp.2.1.trans (Real.rpow_le_rpow_of_exponent_le hN hσ), hp.2.2⟩

/-- The two repaired geometric assertions imply the exact profile-adapted
completion assertion. This helper makes no geometric assumption beyond them. -/
theorem completion_of_parts
    (hquadratic : QuadraticAssertion) (hreduction : ReductionAssertion) :
    AdaptedCompletionAssertion := by
  intro hmk cc hcc d₁ κ₁ S η ρ hd₁ hd₁one hκ₁ hκ₁one hS hη hρ hgap q e he he8
  obtain ⟨Dq, hquadratic⟩ :=
    hquadratic hmk cc hcc d₁ κ₁ S η ρ hd₁ hd₁one hκ₁ hκ₁one hS hη hρ hgap
  obtain ⟨Dr, hreduction⟩ :=
    hreduction hmk cc hcc d₁ κ₁ S η ρ hd₁ hd₁one hκ₁ hκ₁one hS hη hρ hgap q e he he8
  refine ⟨max Dq Dr, ?_⟩
  intro D hD J hJ hjet
  obtain ⟨e1, er, θr, he1, _, he18, her, hθr, hreduction⟩ :=
    hreduction D ((le_max_right _ _).trans hD) J hJ hjet
  obtain ⟨eq, θq, heq, heq8, hθq, hθqbudget, hquadratic⟩ :=
    hquadratic D ((le_max_left _ _).trans hD) J hJ hjet e1 he1 he18
  have hlocal : 0 < e1*κ₁^2/64 := by positivity
  refine ⟨min er (min eq (e1*κ₁^2/64)), min θr θq,
    lt_min her (lt_min heq hlocal),
    ((min_le_right _ _).trans (min_le_left _ _)).trans heq8,
    lt_min hθr hθq, (min_le_right _ _).trans hθqbudget, ?_⟩
  intro m s gain δ₀ u0 hgrid htol hgain hgainlocal
  have hgainpos : 0 < gain := hgrid.2.1
  have htolr : δ₀ ≤ θr*gain :=
    htol.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hgainpos.le)
  have htolq : δ₀ ≤ θq*gain :=
    htol.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hgainpos.le)
  have hgainr : gain ≤ er := hgain.trans (min_le_left _ _)
  have hgainq : gain ≤ eq :=
    hgain.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hgain1 : gain ≤ e1*κ₁^2/64 :=
    hgain.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hreduction := hreduction m s gain δ₀ u0 hgrid htolr hgainr hgainlocal
  have hquadratic := hquadratic m s gain δ₀ u0 hgrid htolq hgainq hgain1
  intro N K L d W ω ν E P B f g G hprob hprofile Mp Dp Mf Df
  obtain ⟨M2, D2, Mr, Dr, hreduction⟩ :=
    hreduction N K L d W ω ν E P B f g G hprob hprofile Mp Dp Mf Df
  obtain ⟨Mq, Dq, hquadratic⟩ :=
    hquadratic N K L d W ω ν E P B f g G hprob hprofile Mp Dp M2 D2
  refine ⟨max Mr Mq, max Dr Dq, ?_⟩
  intro Mi Di hMi hDi τ hτ
  obtain ⟨α2, hα2, hα2one, σq, hσq, kq, hquadratic⟩ :=
    hquadratic Mi Di ((le_max_right _ _).trans hMi) ((le_max_right _ _).trans hDi) τ hτ
  obtain ⟨α, hα, hαone, σr, hσr, kr, hreduction⟩ :=
    hreduction Mi Di ((le_max_left _ _).trans hMi) ((le_max_left _ _).trans hDi)
      τ hτ α2 hα2 hα2one
  refine ⟨α, hα, hαone, min σr σq, lt_min hσr hσq, max kr kq, ?_⟩
  intro k hk r T nw κ C lev par γ j c u Q R A F lst hp H hH hmass hfield
  have hN : 1 ≤ N k := (by norm_num : (1 : ℝ) ≤ 2).trans (hprob.1 k)
  have hpr := path_mono_slack hN (min_le_left σr σq) hp
  have hpq := path_mono_slack hN (min_le_right σr σq) hp
  obtain hdone | hquadraticfield := hreduction k ((le_max_left _ _).trans hk)
    r T nw κ C lev par γ j c u Q R A F lst hpr H hH hmass hfield
  · exact hdone
  exact hquadratic k ((le_max_right _ _).trans hk)
    r T nw κ C lev par γ j c u Q R A F lst hpq H hH hmass hquadraticfield

end Submission.Obl.k4_profile_adapted_potential_completion
