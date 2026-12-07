/-
Adapted from: here:o088

Original-law simultaneous cell preparation, x0331, using accepted
BR3FiniteCore and the event-mass lemmas of same-obligation x0509/09af234.
-/
import Submission.Lib.BR3Transport
import Submission.Lib.BR3ABCTools.EventMass
import Submission.Lib.BR3ABCTools.LikelihoodNC
import Submission.Lib.BR3ABCTools.SimultaneousConditional

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Submission.Lib.BR3ABCTools

open Submission.Lib.BR3PacketFinite.Information

/-- Small original information and a buffered sublaw with conditional NC give
one dense event for the ORIGINAL reference law with all conditional bounds.
The information tolerance and scale threshold precede every finite law. -/
theorem exists_dense_conditional_nc_event (h ε τ : ℝ)
    (hh : 0 < h) (hε : 0 < ε) (hτ : 0 < τ) :
    ∃ κ D : ℝ, 0 < κ ∧ 0 < D ∧
      ∀ δ : ℝ, 0 < δ → δ < D →
        ∀ {Ω Y Z : Type*} [Fintype Ω] [DecidableEq Y] [DecidableEq Z]
          (p q u f : Ω → ℝ) (c : Ω → Y) (d : Ω → Z) (b : ℝ),
          (∀ ω, 0 ≤ p ω) → (∀ ω, 0 ≤ q ω) → (∀ ω, 0 ≤ u ω) →
          (∀ ω, u ω ≤ p ω) → (∑ ω, p ω = 1) → (∑ ω, q ω ≤ 1) →
          (∀ ω, q ω = 0 → p ω = 0) → τ ≤ ∑ ω, u ω →
          relativeEntropy q p ≤ κ * Real.log (1 / δ) →
          (∀ (i : Y) (z R : ℝ), δ ≤ R → R ≤ 1 →
            (∑ ω ∈ Finset.univ.filter (fun ω => c ω = i ∧ |f ω - z| ≤ R), u ω) ≤
              δ ^ (-(h / 2)) * R ^ b *
                (∑ ω ∈ Finset.univ.filter (fun ω => c ω = i), u ω)) →
          ∃ G : Finset Ω,
            (3 / 4 : ℝ) * τ ≤ ∑ ω ∈ G, u ω ∧
            δ ^ ε ≤ ∑ ω ∈ G, q ω ∧
            (∀ ω ∈ G, u ω ≤ δ ^ (-ε) * q ω ∧ q ω ≤ δ ^ (-ε) * u ω) ∧
            (∀ i : Y, (∑ ω ∈ G.filter (fun ω => c ω = i), q ω) = 0 ∨
              δ ^ ε * (∑ ω ∈ Finset.univ.filter (fun ω => c ω = i), u ω) ≤
                ∑ ω ∈ G.filter (fun ω => c ω = i), q ω) ∧
            (∀ i : Z, (∑ ω ∈ G.filter (fun ω => d ω = i), q ω) = 0 ∨
              δ ^ ε * (∑ ω ∈ Finset.univ.filter (fun ω => d ω = i), p ω) ≤
                ∑ ω ∈ G.filter (fun ω => d ω = i), q ω) ∧
            ∀ (i : Y) (z R : ℝ), δ ≤ R → R ≤ 1 →
              (∑ ω ∈ G.filter (fun ω => c ω = i ∧ |f ω - z| ≤ R), q ω) ≤
                δ ^ (-h) * R ^ b * (∑ ω ∈ G.filter (fun ω => c ω = i), q ω) := by
  classical
  let lam := min (h / 16) (ε / 16)
  have hlam : 0 < lam := lt_min (by positivity) (by positivity)
  have hlamh : lam ≤ h / 16 := min_le_left _ _
  have hlame : lam ≤ ε / 16 := min_le_right _ _
  let κ := min (τ * lam / 64) (τ * ε / 16)
  have hκ : 0 < κ := lt_min (by positivity) (by positivity)
  have hκlam : κ ≤ τ * lam / 64 := min_le_left _ _
  have hκε : κ ≤ τ * ε / 16 := min_le_right _ _
  obtain ⟨D₁, hD₁, hsmall⟩ :=
    Submission.Lib.BR3Transport.exists_precision_threshold
      (C := 1 + Real.log 2) hκ
  let D₂ : ℝ := (τ / 16) ^ (1 / lam)
  have hD₂ : 0 < D₂ := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨κ, min D₂ (min D₁ 1), hκ, by positivity, ?_⟩
  intro δ hδ hδD Ω Y Z instΩ instY instZ p q u f c d b hp hq hu hup hprob hqmass hac
    hret hinfo hNC
  have hδD₂ : δ ≤ D₂ := (hδD.trans_le (min_le_left _ _)).le
  have hδD₁ : δ < min D₁ 1 := hδD.trans_le (min_le_right _ _)
  have hδ1 : δ < 1 := hδD₁.trans_le (min_le_right _ _)
  have hlog : 0 < Real.log (1 / δ) := Real.log_pos ((one_lt_div hδ).mpr hδ1)
  have hsmall' : 1 + Real.log 2 ≤ κ * Real.log (1 / δ) :=
    ((div_lt_iff₀ hlog).mp (hsmall δ hδ hδD₁)).le
  have hlog2pos : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hone : 1 ≤ κ * Real.log (1 / δ) := by linarith only [hsmall', hlog2pos]
  have hlog2 : Real.log 2 ≤ κ * Real.log (1 / δ) := by linarith only [hsmall']
  have hpower : δ ^ lam ≤ τ / 16 := by
    have heq : D₂ ^ lam = τ / 16 := by
      dsimp only [D₂]
      rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ τ / 16),
        one_div_mul_cancel hlam.ne', Real.rpow_one]
    exact (Real.rpow_le_rpow hδ.le hδD₂ hlam.le).trans_eq heq
  have hpower2 : δ ^ (2 * lam) ≤ τ / 16 :=
    (Real.rpow_le_rpow_of_exponent_ge hδ hδ1.le (by linarith : lam ≤ 2 * lam)).trans hpower
  have hexp : Real.exp (lam * Real.log (1 / δ)) = δ ^ (-lam) := by
    rw [Real.rpow_def_of_pos hδ, one_div, Real.log_inv]
    congr 1
    ring
  have hinv : 1 / δ ^ (-lam) = δ ^ lam := by
    rw [Real.rpow_neg hδ.le, one_div, inv_inv]
  have hexpθ : Real.exp (lam * Real.log (1 / δ)) * δ ^ (3 * lam) = δ ^ (2 * lam) := by
    rw [hexp, ← Real.rpow_add hδ]
    congr 1
    ring
  have herr : (relativeEntropy q p + 1) / (lam * Real.log (1 / δ)) ≤ τ / 16 := by
    apply (div_le_iff₀ (mul_pos hlam hlog)).mpr
    have hk := mul_le_mul_of_nonneg_right hκlam hlog.le
    nlinarith only [hinfo, hone, hk, mul_pos hlam hlog]
  have hlast : 2 * Real.exp (lam * Real.log (1 / δ)) * δ ^ (3 * lam) ≤
      τ / 8 := by
    calc
      _ = 2 * (Real.exp (lam * Real.log (1 / δ)) * δ ^ (3 * lam)) := by ring
      _ = 2 * δ ^ (2 * lam) := by rw [hexpθ]
      _ ≤ _ := by linarith only [hpower2]
  obtain ⟨G, hGmass, hlike, hcFloor, hdFloor, hGNC⟩ := exists_two_cell_likelihood_nc
    p q u f c d hp hq hu hup hqmass hprob.le hac
    hδ (Real.rpow_pos_of_pos hδ (-lam)) (mul_pos hlam hlog)
    (Real.rpow_pos_of_pos hδ (3 * lam)) (Real.rpow_nonneg hδ.le (-(h / 2))) hNC
  have hGret : (3 / 4 : ℝ) * τ ≤ ∑ ω ∈ G, u ω := by
    change (∑ ω, u ω) - (relativeEntropy q p + 1) / (lam * Real.log (1 / δ)) -
      1 / δ ^ (-lam) - 2 * Real.exp (lam * Real.log (1 / δ)) * δ ^ (3 * lam) ≤ _ at hGmass
    rw [hinv] at hGmass
    linarith only [hGmass, hret, herr, hpower, hlast]
  have hfloorfactor : δ ^ ε ≤ δ ^ (3 * lam) :=
    Real.rpow_le_rpow_of_exponent_ge hδ hδ1.le (by linarith only [hlame, hε])
  refine ⟨G, hGret, ?_, ?_, ?_, ?_, ?_⟩
  · have hsupp : ∀ ω, 0 < p ω → 0 < q ω := by
      intro ω hω
      exact lt_of_le_of_ne (hq ω) (fun he => hω.ne' (hac ω he.symm))
    apply event_mass_ge_rpow_of_relative_entropy q p hq hp hqmass hprob hsupp G
      (show (0 : ℝ) < τ / 2 by positivity) hδ
    · exact (show τ / 2 ≤ ∑ ω ∈ G, u ω by linarith only [hGret, hτ]).trans
        (Finset.sum_le_sum (fun ω _ => hup ω))
    · have hk := mul_le_mul_of_nonneg_right hκε hlog.le
      nlinarith only [hinfo, hlog2, hk, mul_pos hτ (mul_pos hε hlog)]
  · intro ω hω
    have hfactor : δ ^ (-lam) ≤ δ ^ (-ε) :=
      Real.rpow_le_rpow_of_exponent_ge hδ hδ1.le (by linarith only [hlame, hε])
    have hlik := hlike ω hω
    rw [hexp] at hlik
    exact ⟨hlik.1.trans (mul_le_mul_of_nonneg_right hfactor (hq ω)),
      hlik.2.trans (mul_le_mul_of_nonneg_right hfactor (hu ω))⟩
  · intro i
    obtain hz | hf := hcFloor i
    · exact Or.inl hz
    · exact Or.inr ((mul_le_mul_of_nonneg_right hfloorfactor
        (Finset.sum_nonneg (fun ω _ => hu ω))).trans hf)
  · intro i
    obtain hz | hf := hdFloor i
    · exact Or.inl hz
    · exact Or.inr ((mul_le_mul_of_nonneg_right hfloorfactor
        (Finset.sum_nonneg (fun ω _ => hp ω))).trans hf)
  · intro i z R hδR hR1
    have hfactor : (δ ^ (-lam) * δ ^ (-(h / 2))) / δ ^ (3 * lam) ≤ δ ^ (-h) := by
      rw [← Real.rpow_add hδ, ← Real.rpow_sub hδ]
      apply Real.rpow_le_rpow_of_exponent_ge hδ hδ1.le
      linarith only [hlamh, hh]
    exact (hGNC i z R hδR hR1).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfactor
        (Real.rpow_nonneg (hδ.trans_le hδR).le b))
        (Finset.sum_nonneg (fun ω _ => hq ω)))

end Submission.Lib.BR3ABCTools
