-- Adapted from this LOT tree, o265 (k4_staged_weak_breadth_discovery), branch x1031,
-- commit 2bb8b824, file Submission/Obl/k4_staged_weak_breadth_discovery/Broad/GroupSampledExit.lean;
-- namespace renamed to this obligation. Attributions in the file are kept.
import Submission.Obl.k4_physical_parent_potential_candidates.Broad.Restoration.PhysicalExit
import Submission.Obl.k4_physical_parent_potential_candidates.Broad.Restoration.GridSeven
import Submission.Obl.k4_physical_parent_potential_candidates.Interface

/-!
# The frozen exit of a physical group with grid strip breadth

`sampled_exit_of_physical_group` (adapted from x0945, o267) needs, at every zoom centre carrying
enough localized group mass, seven directions with certified tube witnesses.
`seven_directions_near_centre` (same source) produces them from strip breadth on a fixed grid
of normalized cube cells. This file composes the two at the exit's zoom parameters
`λ = (A_R^q)^Mexp`, radius `λ⁻¹ (A_R^q)⁻¹` and local mass floor `mG / (A_R^q)^(3(Mexp+2)+14)`.
It concludes the frozen `cd` (sampled alternative). The restoration (o144) is inside the
exit, so the directions may lie on a conic.
-/

namespace Submission.Obl.k4_physical_parent_potential_candidates.Broad

open Metric Set MeasureTheory MvPolynomial
open Submission.Obl.k4_physical_parent_potential_candidates.Analytic
open scoped ENNReal

noncomputable section

/-- **The frozen exit of a physical group with grid strip breadth.** -/
theorem cd_of_physical_group (d : ℕ) (hd : 2 ≤ d) :
    ∃ Mexp q : ℕ, 1 ≤ Mexp ∧ 1 ≤ q ∧ ∃ K C : ℝ, 0 < K ∧ 1 ≤ C ∧
    ∀ (Cloc J : ℕ), DenseJetBound (864 * (2 * (d + 1)) + 2) J →
    ∀ (A_R : ℝ), 2 ≤ A_R →
    ∀ {Nk L : ℝ} {W : ℕ} {ν : Fin W → Measure Line} {B : Fin W → ℝ} {Mc : ℕ}
      {d₁ ρ gain ε : ℝ} {r : ℕ → ℝ} {T : ℕ → ℕ} {Cn : ℕ} {lev : Fin Cn → ℕ}
      {γ : Fin Cn → Fin W} {j : Fin Cn → ℕ} {Aset : Fin Cn → Set Line} {H : Fin W → Set Event}
      (b : Fin Cn) (ag : ℝ), gain ≤ ag → ag ≤ 1 / 8 → r (lev b) + 2 * ag * L ≤ L →
      0 < B (γ b) → IsFiniteMeasure (ν (γ b)) →
    ∀ (c₁ c₁' : Fin 3 → ℝ) (M₁ M₁' : Matrix (Fin 3) (Fin 3) ℝ) (B' : ℝ),
      M₁' * M₁ = 1 → (∀ k, c₁' k = -∑ i : Fin 3, M₁' k i * c₁ i) → B' * B (γ b) = 1 →
    ∀ (R0 Rc : Poly) (Pot : MvPolynomial (Fin 3) ℝ), R0.totalDegree ≤ 2 → Rc.totalDegree ≤ 2 →
      Pot.totalDegree ≤ d →
    ∀ (σ εfit A₁ Vc : ℝ), σ ≠ 0 → 2 ≤ A₁ → 2 * A₁ ^ 2 ≤ A_R ^ 2 →
      4 * |nativeA (transportPolynomial c₁' M₁' B' R0)| * εfit ≤ (2 * A₁ ^ 2)⁻¹ →
      (∀ m, |(nativeBaseDiscriminant (nativeA (transportPolynomial c₁' M₁' B' R0))
        (nativeB (transportPolynomial c₁' M₁' B' R0))
        (nativeC (transportPolynomial c₁' M₁' B' R0) (basePullback c₁' M₁' Pot))).coeff m| ≤
          A_R) →
    ∀ (Gev : Set Event) (Wmax β mG τw Vmax : ℝ), MeasurableSet Gev → 0 < mG →
      (∀ p ∈ Gev, p ∈ H (γ b) ∧ p.1 ∈ Aset b ∧
        p.2 ∈ Icc ((j b : ℝ) / (2 : ℝ) ^ T (lev b)) (((j b : ℝ) + 1) / (2 : ℝ) ^ T (lev b)) ∧
        normalizedBase c₁ M₁ (B (γ b)) (graphPoint p.1 p.2) ∈ closedBall (0 : Base) 1 ∧
        |B (γ b) * graphPoint p.1 p.2 3| ≤ Wmax ∧
        ∀ t, |t - p.2| ≤ τw →
          PhysicalGroupPoint B' R0 Rc Pot εfit A₁ σ Vc (graphPoint p.1 t) ∧
          ‖normalizedBase c₁ M₁ (B (γ b)) (graphPoint p.1 t) -
            normalizedBase c₁ M₁ (B (γ b)) (graphPoint p.1 p.2)‖ ≤ Vmax * |t - p.2|) →
      (∀ U : Set Base, MeasurableSet U →
        ((ν (γ b)).prod volume) (Gev ∩
          (fun p : Event => normalizedBase c₁ M₁ (B (γ b)) (graphPoint p.1 p.2)) ⁻¹' U) ≤
          ENNReal.ofReal β * volume U) →
      ENNReal.ofReal mG ≤ ((ν (γ b)).prod volume) Gev →
    ∀ (Mz MH : ℕ) (A0 Z a0 b0 At θ h Vr η Av τs ZR HR : ℝ),
    ∀ (Mtot ℓ δ R w : ℝ) (κ τ : ℝ≥0∞),
      ((ν (γ b)).prod volume) Gev ≤ ENNReal.ofReal Mtot →
      (∀ p ∈ Gev, 0 < lineDir M₁ p.1 0 ∧
        (8 * At * ((A_R ^ q) ^ Mexp * lineDir M₁ p.1 0))⁻¹ ≤ τw) →
      0 < ℓ → 0 < δ → 0 < w →
      (∀ (k : Fin 3 → ℤ) (m : EuclideanSpace ℝ (Fin 2)) (c₀ : ℝ), ‖m‖ = 1 →
        ((ν (γ b)).prod volume) (Gev ∩ (fun p : Event =>
            normalizedBase c₁ M₁ (B (γ b)) (graphPoint p.1 p.2)) ⁻¹' gridCell ℓ k ∩
          (fun p : Event => lineVelocity M₁ p.1) ⁻¹' {x | |inner ℝ m x - c₀| ≤ δ}) ≤
        κ * ((ν (γ b)).prod volume) (Gev ∩ (fun p : Event =>
            normalizedBase c₁ M₁ (B (γ b)) (graphPoint p.1 p.2)) ⁻¹' gridCell ℓ k)) →
      (∀ k : Fin 3 → ℤ,
        ((ν (γ b)).prod volume) (Gev ∩ (fun p : Event =>
            normalizedBase c₁ M₁ (B (γ b)) (graphPoint p.1 p.2)) ⁻¹' gridCell ℓ k ∩
          (fun p : Event => lineVelocity M₁ p.1) ⁻¹' {v | R < ‖v‖}) ≤
        τ * ((ν (γ b)).prod volume) (Gev ∩ (fun p : Event =>
            normalizedBase c₁ M₁ (B (γ b)) (graphPoint p.1 p.2)) ⁻¹' gridCell ℓ k)) →
      686 * κ + 7 * τ < 1 →
      1 + 2 * (R + w) ^ 2 ≤ At ^ 2 → Real.sqrt 3 * ((A_R ^ q) ^ Mexp * ℓ) ≤ h → w ≤ h →
      A0⁻¹ ≤ δ ^ 2 - 4 * w * (2 * R + w / 2) →
      Real.sqrt 3 * ((A_R ^ q) ^ Mexp * (((A_R ^ q) ^ (Mexp + 1))⁻¹ + ℓ)) ≤ 1 →
      2 * ENNReal.ofReal (2 * (2 * ((A_R ^ q) ^ (Mexp + 1))⁻¹ / ℓ + 2) ^ 3 /
          (mG / (A_R ^ q) ^ (3 * (1 + (Mexp + 1)) + 14))) ^ 7 *
        (ENNReal.ofReal (β / ((A_R ^ q) ^ Mexp) ^ 3) * ENNReal.ofReal A0⁻¹) *
          ENNReal.ofReal Mtot ^ 6 ≤ 1 - (686 * κ + 7 * τ) →
    A₁ ≤ At → At ≤ A0 → 0 < εfit → 0 < b0 → b0 ≤ a0 → a0 ≤ 1 → 0 < θ → θ ≤ 1 →
    0 ≤ h → 0 ≤ Vr → Vr ≤ A0 → 0 ≤ Wmax → 0 ≤ Vc → 0 < β → 0 ≤ Vmax →
    0 ≤ τs → τs ≤ τw → (A_R ^ q) ^ Mexp * Vmax * τs ≤ 1 / 2 →
    εfit * A₁ ^ 19 ≤ At * b0 →
    (∀ x : Fin 4 → ℝ, |B' ^ 2 * eval x (pderiv 3 (pderiv 3 Rc))| ≤ At / a0) →
    1 ≤ HR → (∀ i, |c₁' i| ≤ HR) → (∀ i k, |M₁' i k| ≤ HR) → |B'| ≤ HR →
    (∀ e, |Rc.coeff e| ≤ ZR) → 0 ≤ ZR → 1296 * ZR * (4 * HR) ^ 2 ≤ Z →
    A0 ^ (J + 1) ≤ Z → b0⁻¹ ≤ Z → 2 ≤ Av → Av ^ J * (Wmax + At * b0) ≤ Z →
    K * θ ^ (-C) * At ^ 28 ≤ A0 / 2 →
    At ^ (J + 9) * h * ((A0 ^ (J + 1)) ^ Cloc * a0) ≤ A0 * b0 →
    A0 ^ J * Vr * At ^ 9 * h ≤ A0 / 2 * (b0 / a0) →
    Av⁻¹ ≤ (mG / (A_R ^ q) ^ (3 * (1 + (Mexp + 1)) + 14)) / (β / ((A_R ^ q) ^ Mexp) ^ 3) →
    Av ^ J * (Vc / a0 + At ^ 4 * b0 / a0) ≤ Vr →
    Mz * Cloc + 2 * MH + 11 ≤ Mc → Z ≤ Nk ^ Mz →
    (∀ i, (A_R ^ q) ^ Mexp * (|c₁ i| + 1) ≤ Nk ^ MH) →
    (∀ i k, (A_R ^ q) ^ Mexp * |M₁ i k| ≤ Nk ^ MH) → |B (γ b)| ≤ Nk ^ MH →
    b0 = dyadicThickness Nk (r (lev b) + ag * L) →
    0 < η → η ≤ min ((2 : ℝ) ^ T (lev b) * τs) (1 / 2) →
    restorationRemezFactor η * (A0 ^ (J + 1)) ^ Cloc ≤ Nk ^ (ρ * gain * L + ε) →
    ENNReal.ofReal (Nk ^ (-((d₁ * ag + ρ * gain) * L) - ε) / (2 : ℝ) ^ T (lev b)) *
        ν (γ b) (Aset b) ≤
      ENNReal.ofReal (mG / (A_R ^ q) ^ (3 * (1 + (Mexp + 1)) + 14)) →
    cd Cloc J (864 * (2 * (d + 1)) + 2) Nk L W ν B Mc d₁ ρ gain ε r T Cn lev γ j Aset H := by
  obtain ⟨Mexp, q, hMexp, hq, K, C, hK, hC, hexit⟩ := sampled_exit_of_physical_group d hd
  refine ⟨Mexp, q, hMexp, hq, K, C, hK, hC, ?_⟩
  intro Cloc J hjet A_R hAR Nk L W ν B Mc d₁ ρ gain ε r T Cn lev γ j Aset H b ag hg hg8 hroom
    hBpos hνfin c₁ c₁' M₁ M₁' B' hM hc hB R0 Rc Pot hR0 hRc hPot σ εfit A₁ Vc hσ hA₁ hA₁R hsmall
    hcoeff Gev Wmax β mG τw Vmax hGm hmG hGev hdom hmass Mz MH A0 Z a0 b0 At θ h Vr η Av τs ZR HR
    Mtot ℓ δ R w κ τ htot hdir hℓ hδ hw hb htail hgood hR hch hwh hdetA hball hvolA
    hA₁t hAtA0 hε hb0 hba ha1 hθ hθ1 hh hVr hVrA hWmax hVc hβ hV hτs hτsw hspeed hband
    hcurv hHR hc'H hM'H hB'H hZR hZR0 hSZ hAZ hbZ hAv hfZ hconst hsmall2 hsmall3 hvolμ hVcr
    hformat hZN hcN hMN hBN hb0eq hη hηmin hbudget hfloor
  have hA : (2:ℝ) ≤ A_R ^ q := hAR.trans (by
    simpa only [pow_one] using pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ A_R) hq)
  have hlam : 0 < (A_R ^ q) ^ Mexp := by positivity
  have hρ : 0 < ((A_R ^ q) ^ (Mexp + 1))⁻¹ := by positivity
  have hMloc : 0 < mG / (A_R ^ q) ^ (3 * (1 + (Mexp + 1)) + 14) := by positivity
  have hAt0 : 0 ≤ At := by linarith
  refine Or.inr (hexit Cloc J hjet A_R hAR b ag hg hg8 hroom hBpos hνfin c₁ c₁' M₁ M₁' B' hM hc
    hB R0 Rc Pot hR0 hRc hPot σ εfit A₁ Vc hσ hA₁ hA₁R hsmall hcoeff Gev Wmax β mG τw Vmax hGm
    hmG hGev hdom hmass Mz MH A0 Z a0 b0 At θ h Vr η Av τs ZR HR ?_ hA₁t hAtA0 hε hb0 hba ha1 hθ
    hθ1 hh hVr hVrA hWmax hVc hβ hV hτs hτsw hspeed hband hcurv hHR hc'H hM'H hB'H hZR hZR0 hSZ
    hAZ hbZ hAv hfZ hconst hsmall2 hsmall3 hvolμ hVcr hformat hZN hcN hMN hBN hb0eq hη hηmin
    hbudget hfloor)
  intro cz hcz hloc
  refine seven_directions_near_centre (τw := τw) (εfit := εfit) (A₁ := A₁) (σ := σ) (Vc := Vc)
    (R0 := R0) (Rc := Rc) (Pot := Pot) hM hc hB cz hlam hℓ hρ hMloc hβ ((ν (γ b)).prod volume)
    Gev hGm ?_ hdom htot hloc hδ hw hb htail hgood hAt0 hR hch hwh hθ1 hdetA hball hvolA
  intro p hp
  exact ⟨(hdir p hp).1, (hdir p hp).2, fun s hs => ((hGev p hp).2.2.2.2.2 s hs).1⟩

end

end Submission.Obl.k4_physical_parent_potential_candidates.Broad
