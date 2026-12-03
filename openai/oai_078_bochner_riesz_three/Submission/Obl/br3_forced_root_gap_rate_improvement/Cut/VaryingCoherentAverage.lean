-- Adapted from this LOT tree, obligation o139, session x0595, commit 4035ac9a
-- Source: Submission/Obl/br3_critical_rate_exclusion_of_moving_coherence/Cut/SigmaCoherentAverage.lean
-- Extends the owned coherent averaging calculation to varying aperture maps and clock alphabets.
-- Entropy identities are imported from accepted BR3SigmaCandidates.

import Submission.Lib.BR3SigmaCandidates

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Cut

open Submission.Lib.BR3SigmaCandidates
open scoped BigOperators Classical
open Submission.Lib.BR3PacketFinite.Information

set_option backward.isDefEq.respectTransparency false in
/-- Actual local coherent score bounds average to the single candidate
law used by global before-credit transport. The native localizer entropy
is retained exactly. Only positive-current components need a score bound. -/
theorem sigmaCandidate_coherent_average_varying
    {Ω J D : Type} [Fintype Ω] [Fintype J] [Fintype D]
    {C : J → Type} [∀ j, Fintype (C j)]
    {T : J → Type} [∀ j, Fintype (T j)]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [MeasurableSpace J] [MeasurableSingletonClass J]
    [MeasurableSpace D] [MeasurableSingletonClass D]
    [∀ j, MeasurableSpace (C j)] [∀ j, MeasurableSingletonClass (C j)]
    [∀ j, MeasurableSpace (T j)] [∀ j, MeasurableSingletonClass (T j)]
    (p : Ω → ℝ) (tag : Ω → J) (π : J → ℝ) (q : J → Ω → ℝ)
    (pc : ∀ j, Ω × T j → ℝ)
    (hp : ∀ ω, 0 ≤ p ω) (hsum : ∑ ω, p ω = 1)
    (hπ : ∀ j, 0 ≤ π j) (hπsum : ∑ j, π j = 1)
    (hpc : ∀ j z, 0 ≤ pc j z) (hpcsum : ∀ j, ∑ z, pc j z = 1)
    (hjoint : ∀ ω j, (if tag ω = j then p ω else 0) = π j * q j ω)
    (hrow : ∀ j ω, ∑ t, pc j (ω, t) = q j ω)
    (oldD : J → Ω → D) (clock : ∀ j, Ω × T j → C j)
    (score logm weight credit error : J → ℝ) (ell saving : ℝ)
    (hlocal : ∀ j, 0 < π j →
      score j ≤ entropy (tableMeasure (pc j)) Prod.snd + (3 / 2 : ℝ) * logm j +
        (1 / 2 : ℝ) * (ell * weight j +
          conditional (tableMeasure (pc j)) Prod.snd (fun z => oldD j z.1) +
          2 * conditional (tableMeasure (pc j)) (clock j) Prod.snd + credit j - saving) + error j) :
    entropy (tableMeasure p) tag + (∑ j, π j * score j) ≤
      entropy (tableMeasure (sigmaMixture π pc))
          (fun z : Σ j, Ω × T j => (⟨z.1, z.2.2⟩ : Σ j, T j)) +
        (3 / 2 : ℝ) * (∑ j, π j * logm j) +
        (1 / 2 : ℝ) * (ell * (∑ j, π j * weight j) +
          conditional (tableMeasure (sigmaMixture π pc))
            (fun z : Σ j, Ω × T j => (⟨z.1, z.2.2⟩ : Σ j, T j))
            (fun z => (z.1, oldD z.1 z.2.1)) +
          2 * conditional (tableMeasure (sigmaMixture π pc))
            (fun z : Σ j, Ω × T j => (⟨z.1, clock z.1 z.2⟩ : Σ j, C j))
            (fun z => (⟨z.1, z.2.2⟩ : Σ j, T j)) +
          (∑ j, π j * credit j) - saving) + (∑ j, π j * error j) := by
  let HT := fun j => entropy (tableMeasure (pc j)) Prod.snd
  let HD := fun j => conditional (tableMeasure (pc j)) Prod.snd (fun z => oldD j z.1)
  let HC := fun j => conditional (tableMeasure (pc j)) (clock j) Prod.snd
  have hmean : (∑ j, π j * score j) ≤
      ∑ j, π j * (HT j + (3 / 2 : ℝ) * logm j +
        (1 / 2 : ℝ) * (ell * weight j + HD j + 2 * HC j + credit j - saving) + error j) := by
    apply Finset.sum_le_sum
    intro j _
    rcases (hπ j).eq_or_lt with hj | hj
    · simp only [← hj, zero_mul, le_refl]
    · exact mul_le_mul_of_nonneg_left (hlocal j hj) hj.le
  have hconst : ∑ j, π j * saving = saving := by
    rw [← Finset.sum_mul, hπsum, one_mul]
  have hid : (∑ j, π j * (HT j + (3 / 2 : ℝ) * logm j +
      (1 / 2 : ℝ) * (ell * weight j + HD j + 2 * HC j + credit j - saving) + error j)) =
      (∑ j, π j * HT j) + (3 / 2 : ℝ) * (∑ j, π j * logm j) +
        (1 / 2 : ℝ) * (ell * (∑ j, π j * weight j) + (∑ j, π j * HD j) +
          2 * (∑ j, π j * HC j) + (∑ j, π j * credit j) - saving) + (∑ j, π j * error j) := by
    calc
      _ = ∑ j, (π j * HT j + (3 / 2 : ℝ) * (π j * logm j) +
          (1 / 2 : ℝ) * (ell * (π j * weight j) + π j * HD j +
            2 * (π j * HC j) + π j * credit j - π j * saving) + π j * error j) := by
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, hconst]
  rw [hid] at hmean
  have hD : conditional (tableMeasure (sigmaMixture π pc))
      (fun z : Σ j, Ω × T j => (⟨z.1, z.2.2⟩ : Σ j, T j))
      (fun z => (z.1, oldD z.1 z.2.1)) =
      ∑ j, π j * conditional (tableMeasure (pc j)) Prod.snd (fun z => oldD j z.1) := by
    have H := conditional_sigmaMixture_common_right (X := T) π pc hπ hπsum hpc hpcsum
      (fun j (z : Ω × T j) => z.2) (fun j z => oldD j z.1)
    convert H using 1 <;> rfl
  have hC : conditional (tableMeasure (sigmaMixture π pc))
      (fun z : Σ j, Ω × T j => (⟨z.1, clock z.1 z.2⟩ : Σ j, C j))
      (fun z : Σ j, Ω × T j => (⟨z.1, z.2.2⟩ : Σ j, T j)) =
      ∑ j, π j * conditional (tableMeasure (pc j)) (clock j) Prod.snd := by
    have H := conditional_sigmaMixture (X := C) (Y := T) π pc hπ hπsum hpc hpcsum
      clock (fun j (z : Ω × T j) => z.2)
    convert H using 1 <;> rfl
  rw [sigmaCandidate_source_entropy p tag π q pc hp hsum hπ hπsum hpc hpcsum hjoint hrow, hD, hC]
  dsimp only [HT, HD, HC] at hmean
  linarith only [hmean]

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut
