/-
Adapted from: here:o044

Finite packet-score calculus of Sections 9-10, developed by x0159 on o044 branch x0159.
-/

import Mathlib
import Submission.Lib.BR3PacketFinite.Information
import Submission.Lib.BR3PacketFinite.CoarseLabels

/-!
# The contributor calculation (Section 9, (packet-contributor-identity))

In the proof of Proposition 9.6 (and again in Lemma 10.3) a coarse output
observation `Z` with aperture label `D` is given, and a contributor `T` is
chosen conditionally on `Z`, independently of `D` given `Z`.  The time label
`C` is determined both by `Z` and by `D`.  The chain rule then gives

  `H(Z) + ½ H(Z|D) + (3/2) H(T|Z)
     = H(T) + ½ H(T|D) + H(Z|T) + ½ H(Z|T,D)
     ≤ H(T) + ½ H(T|D) + H(C|T) + (3/2) H(Z|T,C)`,

keeping exactly one conditional time entropy.  Conditional independence enters
only through `H(T|Z,D) = H(T|Z)`.
-/

open MeasureTheory ProbabilityTheory

namespace Submission.Lib.BR3PacketScore

open Submission.Lib.BR3PacketFinite.Information

variable {Ω S U V W : Type*} [MeasurableSpace Ω]
  [MeasurableSpace S] [MeasurableSpace U] [MeasurableSpace V] [MeasurableSpace W]
  [Fintype S] [Fintype U] [Fintype V] [Fintype W]
  [MeasurableSingletonClass S] [MeasurableSingletonClass U]
  [MeasurableSingletonClass V] [MeasurableSingletonClass W]

/-- Conditioning on labels in bijection gives the same conditional entropy. -/
theorem conditional_congr_right (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → S} {Y : Ω → U} {Y' : Ω → V}
    (hX : Measurable X) (hY : Measurable Y) (hY' : Measurable Y')
    (f : U → V) (g : V → U) (hf : ∀ ω, f (Y ω) = Y' ω) (hg : ∀ ω, g (Y' ω) = Y ω) :
    conditional μ X Y = conditional μ X Y' := by
  unfold conditional
  rw [entropy_eq_of_maps μ (hX.prodMk hY) (hX.prodMk hY')
      (fun p => (p.1, f p.2)) (fun p => (p.1, g p.2))
      (fun ω => by simp [hf]) (fun ω => by simp [hg]),
    entropy_eq_of_maps μ hY hY' f g hf hg]

/-- **The contributor calculation (packet-contributor-identity).** -/
theorem contributor_score_le (μ : Measure Ω) [IsProbabilityMeasure μ]
    {T : Ω → S} {Z : Ω → U} {D : Ω → V} {C : Ω → W}
    (hT : Measurable T) (hZ : Measurable Z) (hD : Measurable D) (hC : Measurable C)
    (fZ : U → W) (hCZ : ∀ ω, C ω = fZ (Z ω))
    (gD : V → W) (hCD : ∀ ω, C ω = gD (D ω))
    (hind : conditional μ T (fun ω => (Z ω, D ω)) = conditional μ T Z) :
    entropy μ Z + (1 / 2 : ℝ) * conditional μ Z D + (3 / 2 : ℝ) * conditional μ T Z ≤
      entropy μ T + (1 / 2 : ℝ) * conditional μ T D + conditional μ C T +
        (3 / 2 : ℝ) * conditional μ Z (fun ω => (T ω, C ω)) := by
  -- (1) `H(Z) + H(T|Z) = H(T) + H(Z|T)`
  have h1 : entropy μ Z + conditional μ T Z = entropy μ T + conditional μ Z T := by
    unfold conditional
    rw [entropy_swap μ hT hZ]
    ring
  -- (2) `H(Z|D) + H(T|Z,D) = H(T|D) + H(Z|T,D)`
  have h2 : conditional μ Z D + conditional μ T (fun ω => (Z ω, D ω)) =
      conditional μ T D + conditional μ Z (fun ω => (T ω, D ω)) := by
    unfold conditional
    have hperm : entropy μ (fun ω => (T ω, Z ω, D ω)) =
        entropy μ (fun ω => (Z ω, T ω, D ω)) :=
      entropy_eq_of_maps μ (hT.prodMk (hZ.prodMk hD)) (hZ.prodMk (hT.prodMk hD))
        (fun p => (p.2.1, p.1, p.2.2)) (fun p => (p.2.1, p.1, p.2.2))
        (fun _ => rfl) (fun _ => rfl)
    rw [hperm]
    ring
  -- (3) `H(Z|T) = H(C|T) + H(Z|T,C)` since `C` is a function of `Z`
  have h3 : conditional μ Z T = conditional μ C T +
      conditional μ Z (fun ω => (T ω, C ω)) := by
    unfold conditional
    have hZTC : entropy μ (fun ω => (Z ω, T ω, C ω)) = entropy μ (fun ω => (Z ω, T ω)) :=
      entropy_eq_of_maps μ (hZ.prodMk (hT.prodMk hC)) (hZ.prodMk hT)
        (fun p => (p.1, p.2.1)) (fun p => (p.1, p.2, fZ p.1))
        (fun _ => rfl) (fun ω => by simp [hCZ])
    rw [hZTC, entropy_swap μ hC hT]
    ring
  -- (4) `H(Z|T,D) ≤ H(Z|T,C)` since `C` is a function of `D`
  have h4 : conditional μ Z (fun ω => (T ω, D ω)) ≤
      conditional μ Z (fun ω => (T ω, C ω)) := by
    have hcongr : conditional μ Z (fun ω => (T ω, D ω)) =
        conditional μ Z (fun ω => (D ω, T ω, C ω)) :=
      conditional_congr_right μ hZ (hT.prodMk hD) (hD.prodMk (hT.prodMk hC))
        (fun p => (p.2, p.1, gD p.2)) (fun p => (p.2.1, p.1))
        (fun ω => by simp [hCD]) (fun _ => rfl)
    rw [hcongr]
    exact conditional_monotone μ hZ hD (hT.prodMk hC)
  rw [← hind] at h1 ⊢
  linarith

/-- **The contributor calculation, with the aperture time only almost surely.**
Here `C` is a function of `Z` everywhere, and agrees with a function of `D`
almost surely (on the support of the law). -/
theorem contributor_score_le_ae (μ : Measure Ω) [IsProbabilityMeasure μ]
    {T : Ω → S} {Z : Ω → U} {D : Ω → V} {C : Ω → W}
    (hT : Measurable T) (hZ : Measurable Z) (hD : Measurable D) (hC : Measurable C)
    (fZ : U → W) (hCZ : ∀ ω, C ω = fZ (Z ω))
    (gD : V → W) (hgD : Measurable gD) (hCD : C =ᵐ[μ] fun ω => gD (D ω))
    (hind : conditional μ T (fun ω => (Z ω, D ω)) = conditional μ T Z) :
    entropy μ Z + (1 / 2 : ℝ) * conditional μ Z D + (3 / 2 : ℝ) * conditional μ T Z ≤
      entropy μ T + (1 / 2 : ℝ) * conditional μ T D + conditional μ C T +
        (3 / 2 : ℝ) * conditional μ Z (fun ω => (T ω, C ω)) := by
  have h1 : entropy μ Z + conditional μ T Z = entropy μ T + conditional μ Z T := by
    unfold conditional
    rw [entropy_swap μ hT hZ]
    ring
  have h2 : conditional μ Z D + conditional μ T (fun ω => (Z ω, D ω)) =
      conditional μ T D + conditional μ Z (fun ω => (T ω, D ω)) := by
    unfold conditional
    have hperm : entropy μ (fun ω => (T ω, Z ω, D ω)) =
        entropy μ (fun ω => (Z ω, T ω, D ω)) :=
      entropy_eq_of_maps μ (hT.prodMk (hZ.prodMk hD)) (hZ.prodMk (hT.prodMk hD))
        (fun p => (p.2.1, p.1, p.2.2)) (fun p => (p.2.1, p.1, p.2.2))
        (fun _ => rfl) (fun _ => rfl)
    rw [hperm]
    ring
  have h3 : conditional μ Z T = conditional μ C T +
      conditional μ Z (fun ω => (T ω, C ω)) := by
    unfold conditional
    have hZTC : entropy μ (fun ω => (Z ω, T ω, C ω)) = entropy μ (fun ω => (Z ω, T ω)) :=
      entropy_eq_of_maps μ (hZ.prodMk (hT.prodMk hC)) (hZ.prodMk hT)
        (fun p => (p.1, p.2.1)) (fun p => (p.1, p.2, fZ p.1))
        (fun _ => rfl) (fun ω => by simp [hCZ])
    rw [hZTC, entropy_swap μ hC hT]
    ring
  -- with the everywhere-defined aperture time `C' = gD ∘ D`
  have hC' : Measurable (fun ω => gD (D ω)) := hgD.comp hD
  have h4' : conditional μ Z (fun ω => (T ω, D ω)) ≤
      conditional μ Z (fun ω => (T ω, gD (D ω))) := by
    have hcongr : conditional μ Z (fun ω => (T ω, D ω)) =
        conditional μ Z (fun ω => (D ω, T ω, gD (D ω))) :=
      conditional_congr_right μ hZ (hT.prodMk hD) (hD.prodMk (hT.prodMk hC'))
        (fun p => (p.2, p.1, gD p.2)) (fun p => (p.2.1, p.1))
        (fun _ => rfl) (fun _ => rfl)
    rw [hcongr]
    exact conditional_monotone μ hZ hD (hT.prodMk hC')
  have h4 : conditional μ Z (fun ω => (T ω, D ω)) ≤
      conditional μ Z (fun ω => (T ω, C ω)) := by
    have hae : (fun ω => (T ω, gD (D ω))) =ᵐ[μ] (fun ω => (T ω, C ω)) := by
      filter_upwards [hCD] with ω hω
      rw [hω]
    rw [← conditional_congr_ae μ (Filter.EventuallyEq.refl _ Z) hae]
    exact h4'
  rw [← hind] at h1 ⊢
  linarith

end Submission.Lib.BR3PacketScore
