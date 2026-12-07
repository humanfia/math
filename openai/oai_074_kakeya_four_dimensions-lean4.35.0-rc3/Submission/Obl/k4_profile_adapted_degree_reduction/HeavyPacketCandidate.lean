import Submission.Obl.k4_profile_adapted_degree_reduction.BandedCapacity

/-!
# A heavy original packet is a literal candidate (x1100, for the original-packet return)

A quadratic test `Rt` fits a family `Aold` of lines over an old block, with the hidden
derivative bounds, and is regular on a retained source `S0 ⊆ H`. If one original packet `b`
whose block lies in the old block carries the literal candidate share of `S0`, against its
FULL prior `ν(A_b) / 2^{T_b}`, then `cd` holds at `b` with `A' = Aold ∩ A_b`
(`cd_of_heavy_original_packet`).

Contrapositively, without `cd` every such packet is light (`light_of_not_cd`). This is the
per-packet lightness input of the amplitude-decay route; no capacity or band enclosure is used.
The packaging follows the end of `cd_of_restoration_and_compatible_capacity` (x1055).
-/

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open MeasureTheory Set MvPolynomial

noncomputable section

variable {Nk L κ₁ δ₀ σ κ : ℝ} {W m Mp Dp C : ℕ}
    {ω : Fin W → ℝ} {ν : Fin W → Measure Ln}
    {E : Fin W → Set Ev} {B : Fin W → ℝ} {f : ℝ → ℝ}
    {s r : ℕ → ℝ} {T : ℕ → ℕ} {nw : ℕ → ℝ}
    {lev : Fin C → ℕ} {par : Fin C → Fin C} {γ : Fin C → Fin W}
    {j : Fin C → ℕ} {c u : Fin C → P2} {Q : Fin C → Matrix (Fin 2) (Fin 2) ℝ}
    {R : Fin C → Po} {A : Fin C → Set Ln} {F : Fin C → Set Ev}
    {lst : ℕ → Fin W → Ob → Finset (Fin C)}

/-- **A heavy original packet gives the literal candidate.** -/
theorem cd_of_heavy_original_packet
    (hpath : Ψ Nk L W ω ν E B f κ₁ m s δ₀ Mp Dp σ r T nw κ C lev par γ j c u Q R A F lst)
    (hB : ∀ w, 0 < B w) (H : Fin W → Set Ev) (w₀ : Fin W)
    {Mc cc J D : ℕ} (Rt : Po) (hdeg : Rt.totalDegree ≤ 2) (hcoef : ∀ e, |Rt.coeff e| ≤ Nk^Mc)
    (Aold : Set Ln) (hAold : MeasurableSet Aold) (S0 : Set Ev)
    (hS0A : ∀ p ∈ S0, p.1 ∈ Aold) (hS0H : S0 ⊆ H w₀)
    {T₀ j₀ : ℕ} {Cr width : ℝ} (hCr : 0 < Cr)
    (hwhole : ∀ l ∈ Aold, ∀ t ∈ Icc ((j₀ : ℝ)/(2 : ℝ)^T₀) (((j₀ : ℝ)+1)/(2 : ℝ)^T₀),
      |eval (xp l t) Rt| ≤ Cr*width ∧ |eval (xp l t) (pderiv 3 Rt)| ≤ Cr*B w₀ ∧
        |eval (xp l t) (pderiv 3 (pderiv 3 Rt))| ≤ Cr*(B w₀)^2/width)
    (hregular : ∀ p ∈ S0, B w₀/Cr ≤ |eval (xp p.1 p.2) (pderiv 3 Rt)|)
    (b : Fin C) (hbw : γ b = w₀)
    (hblock : Icc ((j b : ℝ)/(2 : ℝ)^T (lev b)) (((j b : ℝ)+1)/(2 : ℝ)^T (lev b)) ⊆
      Icc ((j₀ : ℝ)/(2 : ℝ)^T₀) (((j₀ : ℝ)+1)/(2 : ℝ)^T₀))
    {d₁ ρ gain τ ag : ℝ} (hgain : gain ≤ ag) (hag : ag ≤ 1/8)
    (hroom : r (lev b)+2*ag*L ≤ L)
    (hwidthLo : δ Nk (r (lev b)+ag*L) ≤ width) (hwidthHi : width ≤ 2*δ Nk (r (lev b)+ag*L))
    (hsmall : 2*Cr ≤ Nk^(ρ*gain*L+τ))
    (hheavy : ENNReal.ofReal (Nk^(-((d₁*ag+ρ*gain)*L)-τ)/(2 : ℝ)^T (lev b))*ν w₀ (A b) ≤
      ((ν w₀).prod volume) (S0 ∩ F b)) :
    cd cc J D Nk L W ν B Mc d₁ ρ gain τ r T C lev γ j A H := by
  have hAb : MeasurableSet (A b) := (hpath.2.2.2.2.2.2.2 b).2.2.2.2.2.2.2.2.1
  have hCrSmall : Cr ≤ Nk^(ρ*gain*L+τ) := by linarith
  have hdelta : 0 < δ Nk (r (lev b)+ag*L) := by dsimp [δ]; positivity
  have hvalue : Cr*width ≤ Nk^(ρ*gain*L+τ)*δ Nk (r (lev b)+ag*L) := by
    have hh := mul_le_mul_of_nonneg_left hwidthHi hCr.le
    nlinarith [mul_le_mul_of_nonneg_right hsmall hdelta.le]
  have hcurv : Cr*(B w₀)^2/width ≤ Nk^(ρ*gain*L+τ)*(B w₀)^2/δ Nk (r (lev b)+ag*L) := by
    calc Cr*(B w₀)^2/width ≤ Cr*(B w₀)^2/δ Nk (r (lev b)+ag*L) :=
          div_le_div_of_nonneg_left (by positivity) hdelta hwidthLo
      _ ≤ _ := by gcongr
  apply Or.inl
  refine ⟨b, ag, hgain, hag, hroom, Rt, Aold ∩ A b, hdeg, hcoef, hAold.inter hAb,
    inter_subset_right, ?_, ?_⟩
  · intro l hl t ht
    have hh := hwhole l hl.1 t (hblock ht)
    refine ⟨hh.1.trans hvalue, ?_, ?_⟩
    · rw [hbw]; exact hh.2.1.trans (mul_le_mul_of_nonneg_right hCrSmall (hB w₀).le)
    · rw [hbw]; exact hh.2.2.trans hcurv
  · rw [hbw]
    apply hheavy.trans
    apply measure_mono
    intro p hp
    have hsupp := packet_incidence_support hpath b hp.2
    refine ⟨hS0H hp.1, ⟨hS0A p hp.1, hsupp.2.1⟩, hsupp.2.2, ?_⟩
    have hh := hregular p hp.1
    exact (div_le_div_of_nonneg_left (hB w₀).le hCr hCrSmall).trans hh

/-- **Without a candidate every original packet is light.** This is the per-packet lightness
input of the amplitude-decay route, against the FULL original prior of the packet. -/
theorem light_of_not_cd
    (hpath : Ψ Nk L W ω ν E B f κ₁ m s δ₀ Mp Dp σ r T nw κ C lev par γ j c u Q R A F lst)
    (hB : ∀ w, 0 < B w) (H : Fin W → Set Ev) (w₀ : Fin W)
    {Mc cc J D : ℕ} {d₁ ρ gain τ : ℝ}
    (hnot : ¬ cd cc J D Nk L W ν B Mc d₁ ρ gain τ r T C lev γ j A H)
    (Rt : Po) (hdeg : Rt.totalDegree ≤ 2) (hcoef : ∀ e, |Rt.coeff e| ≤ Nk^Mc)
    (Aold : Set Ln) (hAold : MeasurableSet Aold) (S0 : Set Ev)
    (hS0A : ∀ p ∈ S0, p.1 ∈ Aold) (hS0H : S0 ⊆ H w₀)
    {T₀ j₀ : ℕ} {Cr width : ℝ} (hCr : 0 < Cr)
    (hwhole : ∀ l ∈ Aold, ∀ t ∈ Icc ((j₀ : ℝ)/(2 : ℝ)^T₀) (((j₀ : ℝ)+1)/(2 : ℝ)^T₀),
      |eval (xp l t) Rt| ≤ Cr*width ∧ |eval (xp l t) (pderiv 3 Rt)| ≤ Cr*B w₀ ∧
        |eval (xp l t) (pderiv 3 (pderiv 3 Rt))| ≤ Cr*(B w₀)^2/width)
    (hregular : ∀ p ∈ S0, B w₀/Cr ≤ |eval (xp p.1 p.2) (pderiv 3 Rt)|)
    (b : Fin C) (hbw : γ b = w₀)
    (hblock : Icc ((j b : ℝ)/(2 : ℝ)^T (lev b)) (((j b : ℝ)+1)/(2 : ℝ)^T (lev b)) ⊆
      Icc ((j₀ : ℝ)/(2 : ℝ)^T₀) (((j₀ : ℝ)+1)/(2 : ℝ)^T₀))
    {ag : ℝ} (hgain : gain ≤ ag) (hag : ag ≤ 1/8) (hroom : r (lev b)+2*ag*L ≤ L)
    (hwidthLo : δ Nk (r (lev b)+ag*L) ≤ width) (hwidthHi : width ≤ 2*δ Nk (r (lev b)+ag*L))
    (hsmall : 2*Cr ≤ Nk^(ρ*gain*L+τ)) :
    ((ν w₀).prod volume) (S0 ∩ F b) <
      ENNReal.ofReal (Nk^(-((d₁*ag+ρ*gain)*L)-τ)/(2 : ℝ)^T (lev b))*ν w₀ (A b) := by
  by_contra hle
  exact hnot (cd_of_heavy_original_packet hpath hB H w₀ Rt hdeg hcoef Aold hAold S0 hS0A hS0H
    hCr hwhole hregular b hbw hblock hgain hag hroom hwidthLo hwidthHi hsmall (not_lt.mp hle))

/-- **Weighted lightness without a candidate.** A current law dominated by the weighted original
world law and supported, on `parts`, in the retained source of one original packet, is at most
`N^{-d₁ ag L - ρ gain L - τ}` times the packet's FULL weighted prior
`ω · 2^{-T_b} · ν(A_b)`. This is the shape `current (parts b) ≤ N^{…} * originalReference p ω ν b`
used by the amplitude cell caps (`originalReference_eq`). -/
theorem light_weighted_of_not_cd
    (hpath : Ψ Nk L W ω ν E B f κ₁ m s δ₀ Mp Dp σ r T nw κ C lev par γ j c u Q R A F lst)
    (hN : 0 < Nk) (hB : ∀ w, 0 < B w) (H : Fin W → Set Ev) (w₀ : Fin W)
    {Mc cc J D : ℕ} {d₁ ρ gain τ : ℝ}
    (hnot : ¬ cd cc J D Nk L W ν B Mc d₁ ρ gain τ r T C lev γ j A H)
    (Rt : Po) (hdeg : Rt.totalDegree ≤ 2) (hcoef : ∀ e, |Rt.coeff e| ≤ Nk^Mc)
    (Aold : Set Ln) (hAold : MeasurableSet Aold) (S0 : Set Ev)
    (hS0A : ∀ p ∈ S0, p.1 ∈ Aold) (hS0H : S0 ⊆ H w₀)
    {T₀ j₀ : ℕ} {Cr width : ℝ} (hCr : 0 < Cr)
    (hwhole : ∀ l ∈ Aold, ∀ t ∈ Icc ((j₀ : ℝ)/(2 : ℝ)^T₀) (((j₀ : ℝ)+1)/(2 : ℝ)^T₀),
      |eval (xp l t) Rt| ≤ Cr*width ∧ |eval (xp l t) (pderiv 3 Rt)| ≤ Cr*B w₀ ∧
        |eval (xp l t) (pderiv 3 (pderiv 3 Rt))| ≤ Cr*(B w₀)^2/width)
    (hregular : ∀ p ∈ S0, B w₀/Cr ≤ |eval (xp p.1 p.2) (pderiv 3 Rt)|)
    (b : Fin C) (hbw : γ b = w₀)
    (hblock : Icc ((j b : ℝ)/(2 : ℝ)^T (lev b)) (((j b : ℝ)+1)/(2 : ℝ)^T (lev b)) ⊆
      Icc ((j₀ : ℝ)/(2 : ℝ)^T₀) (((j₀ : ℝ)+1)/(2 : ℝ)^T₀))
    {ag : ℝ} (hgain : gain ≤ ag) (hag : ag ≤ 1/8) (hroom : r (lev b)+2*ag*L ≤ L)
    (hwidthLo : δ Nk (r (lev b)+ag*L) ≤ width) (hwidthHi : width ≤ 2*δ Nk (r (lev b)+ag*L))
    (hsmall : 2*Cr ≤ Nk^(ρ*gain*L+τ))
    (current : Measure Ev) (hcur : current ≤ ENNReal.ofReal (ω w₀) • (ν w₀).prod volume)
    (parts : Set Ev) (hparts : parts ⊆ S0 ∩ F b) :
    current parts ≤ ENNReal.ofReal (Nk^(-d₁*ag*L-ρ*gain*L-τ))*
      (ENNReal.ofReal (ω w₀)*ENNReal.ofReal (((2 : ℝ)^T (lev b))⁻¹)*ν w₀ (A b)) := by
  have hl := light_of_not_cd hpath hB H w₀ hnot Rt hdeg hcoef Aold hAold S0 hS0A hS0H hCr
    hwhole hregular b hbw hblock hgain hag hroom hwidthLo hwidthHi hsmall
  have hexp : Nk^(-((d₁*ag+ρ*gain)*L)-τ)/(2 : ℝ)^T (lev b) =
      Nk^(-d₁*ag*L-ρ*gain*L-τ)*((2 : ℝ)^T (lev b))⁻¹ := by
    rw [show -((d₁*ag+ρ*gain)*L)-τ = -d₁*ag*L-ρ*gain*L-τ by ring, div_eq_mul_inv]
  rw [hexp, ENNReal.ofReal_mul (Real.rpow_nonneg hN.le _)] at hl
  calc current parts ≤ (ENNReal.ofReal (ω w₀) • (ν w₀).prod volume) parts := hcur parts
    _ = ENNReal.ofReal (ω w₀) * ((ν w₀).prod volume) parts := by
        rw [Measure.smul_apply, smul_eq_mul]
    _ ≤ ENNReal.ofReal (ω w₀) * ((ν w₀).prod volume) (S0 ∩ F b) :=
        mul_le_mul' le_rfl (measure_mono hparts)
    _ ≤ ENNReal.ofReal (ω w₀) * (ENNReal.ofReal (Nk^(-d₁*ag*L-ρ*gain*L-τ)) *
          ENNReal.ofReal (((2 : ℝ)^T (lev b))⁻¹) * ν w₀ (A b)) := mul_le_mul' le_rfl hl.le
    _ = _ := by ring

end

end Submission.Obl.k4_profile_adapted_degree_reduction
