/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/LocalizationEntropy.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0448, commit 46fd597623c5.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/LocalizationEntropy.lean.
The source includes the work of x0291 and the attributed x0237 standardization adapters.
Relocated to o134 by x0483; the imports and namespace now belong to this obligation.
-/

import Submission.Lib.BR3PacketFinite.CoarseLabels

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open MeasureTheory
open Submission.Lib.BR3PacketFinite.Information

variable {Ω P Q R S : Type*} [MeasurableSpace Ω]
  [MeasurableSpace P] [MeasurableSpace Q] [MeasurableSpace R] [MeasurableSpace S]
  [Fintype P] [Fintype Q] [Fintype R] [Fintype S]
  [MeasurableSingletonClass P] [MeasurableSingletonClass Q]
  [MeasurableSingletonClass R] [MeasurableSingletonClass S]

/-- Exact recoding of the observed variable preserves its conditional entropy. -/
theorem conditional_observation_maps (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → P} {Y : Ω → Q} {Z : Ω → R}
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    (f : P → Q) (g : Q → P)
    (hf : ∀ ω, f (X ω) = Y ω) (hg : ∀ ω, g (Y ω) = X ω) :
    conditional μ X Z = conditional μ Y Z := by
  have hp := entropy_eq_of_maps μ (hX.prodMk hZ) (hY.prodMk hZ)
    (fun p : P × R => (f p.1, p.2)) (fun p : Q × R => (g p.1, p.2))
    (fun ω => Prod.ext (hf ω) rfl) (fun ω => Prod.ext (hg ω) rfl)
  unfold conditional
  rw [hp]

/-- Exact recoding of the conditioning variable also preserves entropy. -/
theorem conditional_conditioning_maps (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → P} {Y : Ω → Q} {Z : Ω → R}
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    (f : Q → R) (g : R → Q)
    (hf : ∀ ω, f (Y ω) = Z ω) (hg : ∀ ω, g (Z ω) = Y ω) :
    conditional μ X Y = conditional μ X Z := by
  have hb := entropy_eq_of_maps μ hY hZ f g hf hg
  have hp := entropy_eq_of_maps μ (hX.prodMk hY) (hX.prodMk hZ)
    (fun p : P × Q => (p.1, f p.2)) (fun p : P × R => (p.1, g p.2))
    (fun ω => Prod.ext rfl (hf ω)) (fun ω => Prod.ext rfl (hg ω))
  unfold conditional
  rw [hb, hp]

/-- A deterministic earlier localizer containing the coarse time leaves
exactly the original fine-minus-coarse conditional time entropy. -/
theorem localization_time_entropy (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : Ω → P) (C : Ω → Q) (C₀ : Ω → R) (J : Ω → S)
    (hT : Measurable T) (hC : Measurable C) (hC₀ : Measurable C₀) (hJ : Measurable J)
    (coarsen : Q → R) (decode : P × R → S) (timeOf : S → R)
    (hcoarse : ∀ ω, coarsen (C ω) = C₀ ω)
    (hdecode : ∀ ω, decode (T ω, C₀ ω) = J ω)
    (htime : ∀ ω, timeOf (J ω) = C₀ ω) :
    conditional μ C T = conditional μ C₀ T +
      conditional μ C (fun ω => (T ω, J ω)) := by
  have hobs := conditional_observation_maps μ (hC.prodMk hC₀) hC hT
    Prod.fst (fun q => (q, coarsen q)) (fun _ => rfl)
    (fun ω => Prod.ext rfl (hcoarse ω))
  have hctx := conditional_conditioning_maps μ hC (hT.prodMk hJ) (hC₀.prodMk hT)
    (fun p : P × S => (timeOf p.2, p.1))
    (fun p : R × P => (p.2, decode (p.2, p.1)))
    (fun ω => Prod.ext (htime ω) rfl) (fun ω => Prod.ext rfl (hdecode ω))
  have hc := conditional_chain μ hC hC₀ hT
  rwa [hobs, ← hctx] at hc

/-- The two orders of revealing endpoint and earlier aperture differ by
their conditional particle information. -/
theorem localization_information_exchange (μ : Measure Ω)
    (T : Ω → P) (G : Ω → Q) (J : Ω → R)
    (hT : Measurable T) (hG : Measurable G) (hJ : Measurable J) :
    mutualInformation μ T J + information μ T G J =
      mutualInformation μ T G + information μ T J G := by
  have hp := entropy_comp_injective μ (hT.prodMk (hG.prodMk hJ))
    (fun p : P × Q × R => (p.1, p.2.2, p.2.1)) (by
      intro a b h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 (Prod.ext h.2.2 h.2.1))
  change entropy μ (fun ω => (T ω, J ω, G ω)) =
    entropy μ (fun ω => (T ω, G ω, J ω)) at hp
  unfold mutualInformation information
  rw [hp, entropy_swap μ hJ hG]
  ring

theorem localization_information_le (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : Ω → P) (G : Ω → Q) (J : Ω → R)
    (hT : Measurable T) (hG : Measurable G) (hJ : Measurable J) :
    information μ T J G ≤ conditional μ J G := by
  have hn := conditional_nonneg μ hJ (hT.prodMk hG)
  unfold information conditional at hn ⊢
  rw [entropy_swap_front μ hT hJ hG]
  linarith

omit [Fintype S] [MeasurableSingletonClass S] in
/-- Exact endpoint/local score comparison. The only score loss is the
particle information in the new label conditional on the old endpoint. -/
theorem localization_score_identity {U : Type*} [MeasurableSpace U] (μ : Measure Ω)
    (T : Ω → P) (G : Ω → Q) (J : Ω → R) (C : Ω → S) (C₀ : Ω → U)
    (hT : Measurable T) (hG : Measurable G) (hJ : Measurable J)
    (htime : conditional μ C T = conditional μ C₀ T +
      conditional μ C (fun ω => (T ω, J ω))) (ℓ w w₀ : ℝ) :
    (w₀ - mutualInformation μ T J / ℓ + 2 * conditional μ C₀ T / ℓ) +
      (w - w₀ - information μ T G J / ℓ +
        2 * conditional μ C (fun ω => (T ω, J ω)) / ℓ) =
      w - mutualInformation μ T G / ℓ + 2 * conditional μ C T / ℓ -
        information μ T J G / ℓ := by
  have hi := congrArg (fun x : ℝ => x / ℓ)
    (localization_information_exchange μ T G J hT hG hJ)
  have ht := congrArg (fun x : ℝ => x / ℓ) htime
  simp only [add_div] at hi ht
  simp only [mul_div_assoc]
  linarith

omit [Fintype S] [MeasurableSingletonClass S] in
/-- An explicit coarse-label list gives the finite localization loss in
normalized score. Its size does not depend on either original alphabet. -/
theorem localization_score_le {U : Type*} [MeasurableSpace U]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : Ω → P) (G : Ω → Q) (J : Ω → R) (C : Ω → S) (C₀ : Ω → U)
    (hT : Measurable T) (hG : Measurable G) (hJ : Measurable J)
    (htime : conditional μ C T = conditional μ C₀ T +
      conditional μ C (fun ω => (T ω, J ω)))
    {ℓ B : ℝ} (hℓ : 0 < ℓ) (hlist : conditional μ J G ≤ B) (w w₀ : ℝ) :
    w - mutualInformation μ T G / ℓ + 2 * conditional μ C T / ℓ ≤
      (w₀ - mutualInformation μ T J / ℓ + 2 * conditional μ C₀ T / ℓ) +
      (w - w₀ - information μ T G J / ℓ +
        2 * conditional μ C (fun ω => (T ω, J ω)) / ℓ) + B / ℓ := by
  have hi := (localization_information_le μ T G J hT hG hJ).trans hlist
  have hd := div_le_div_of_nonneg_right hi hℓ.le
  have heq := localization_score_identity μ T G J C C₀ hT hG hJ htime ℓ w w₀
  linarith

end Submission.Obl.br3_selected_profile_affine_block_laws
