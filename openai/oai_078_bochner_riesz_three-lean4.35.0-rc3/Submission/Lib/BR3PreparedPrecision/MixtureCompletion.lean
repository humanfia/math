/- Adapted from: here:o084
Unused mixture component completion and same-law prepared score averages. -/
/- Unused-component completion is new here. Entropy identities import
accepted BR3SigmaCandidates; local coherent-average provenance is below. -/
import Submission.Lib.BR3SigmaCandidates

namespace Submission.Lib.BR3PreparedPrecision

open scoped BigOperators Classical
open Submission.Lib.BR3PacketFinite.Information
open Submission.Lib.BR3SigmaCandidates

/-- Complete unused mixture components to probability laws. The actual
weighted law stays unchanged, including every original sample coordinate. -/
noncomputable def completedMixtureRows {J : Type*} {K : J → Type*}
    (π : J → ℝ) (pc : ∀ j, K j → ℝ) (base : ∀ j, K j) : ∀ j, K j → ℝ :=
  fun j z => if 0 < π j then pc j z else if z = base j then 1 else 0

theorem completedMixtureRows_positive {J : Type*} {K : J → Type*}
    (π : J → ℝ) (pc : ∀ j, K j → ℝ) (base : ∀ j, K j) (j : J) (hj : 0 < π j) :
    completedMixtureRows π pc base j = pc j := by
  funext z
  simp only [completedMixtureRows, ite_eq_left hj]

theorem completedMixtureRows_nonneg {J : Type*} {K : J → Type*}
    (π : J → ℝ) (pc : ∀ j, K j → ℝ) (base : ∀ j, K j)
    (hpc : ∀ j, 0 < π j → ∀ z, 0 ≤ pc j z) :
    ∀ j z, 0 ≤ completedMixtureRows π pc base j z := by
  intro j z
  unfold completedMixtureRows
  split_ifs with hj hz
  · exact hpc j hj z
  · norm_num
  · exact le_rfl

theorem completedMixtureRows_sum {J : Type*} {K : J → Type*}
    [∀ j, Fintype (K j)] (π : J → ℝ) (pc : ∀ j, K j → ℝ) (base : ∀ j, K j)
    (hpcsum : ∀ j, 0 < π j → ∑ z, pc j z = 1) :
    ∀ j, ∑ z, completedMixtureRows π pc base j z = 1 := by
  intro j
  by_cases hj : 0 < π j
  · rw [completedMixtureRows_positive π pc base j hj]
    exact hpcsum j hj
  · simp only [completedMixtureRows, ite_eq_right hj]
    simp

theorem sigmaMixture_completed_rows {J : Type*} {K : J → Type*}
    (π : J → ℝ) (hπ : ∀ j, 0 ≤ π j) (pc : ∀ j, K j → ℝ) (base : ∀ j, K j) :
    sigmaMixture π (completedMixtureRows π pc base) = sigmaMixture π pc := by
  funext z
  by_cases hj : 0 < π z.1
  · simp only [sigmaMixture, completedMixtureRows, ite_eq_left hj]
  · have hz : π z.1 = 0 := le_antisymm (not_lt.mp hj) (hπ _)
    simp only [sigmaMixture, hz, zero_mul]

theorem weighted_completed_rows {J : Type*} [Fintype J] {K : J → Type*}
    (π : J → ℝ) (hπ : ∀ j, 0 ≤ π j) (pc : ∀ j, K j → ℝ) (base : ∀ j, K j)
    (f : ∀ j, (K j → ℝ) → ℝ) :
    (∑ j, π j * f j (completedMixtureRows π pc base j)) = ∑ j, π j * f j (pc j) := by
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : 0 < π j
  · rw [completedMixtureRows_positive π pc base j hj]
  · have hz : π j = 0 := le_antisymm (not_lt.mp hj) (hπ j)
    simp only [hz, zero_mul]

section Entropy

variable {Ω J : Type*} [Fintype Ω] [Fintype J] {T : J → Type*}
  [∀ j, Fintype (T j)] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [MeasurableSpace J] [MeasurableSingletonClass J]
  [∀ j, MeasurableSpace (T j)] [∀ j, MeasurableSingletonClass (T j)]
  (π : J → ℝ) (pc : ∀ j, Ω × T j → ℝ) (base : ∀ j, Ω × T j)
  (hπ : ∀ j, 0 ≤ π j) (hπsum : ∑ j, π j = 1)
  (hpc : ∀ j z, 0 ≤ pc j z) (hpcsum : ∀ j, 0 < π j → ∑ z, pc j z = 1)

include base hπ hπsum hpc hpcsum

/-- Source entropy needs normalized components only at positive weights.
Zero rows on unused numerical classes require no change to the full law. -/
theorem sigmaCandidate_source_entropy_on_positive
    (p : Ω → ℝ) (tag : Ω → J) (q : J → Ω → ℝ)
    (hp : ∀ ω, 0 ≤ p ω) (hsum : ∑ ω, p ω = 1)
    (hjoint : ∀ ω j, (if tag ω = j then p ω else 0) = π j * q j ω)
    (hrow : ∀ j ω, ∑ t, pc j (ω, t) = q j ω) :
    entropy (tableMeasure (sigmaMixture π pc))
        (fun z : Σ j, Ω × T j => (⟨z.1, z.2.2⟩ : Σ j, T j)) =
      entropy (tableMeasure p) tag +
        ∑ j, π j * entropy (tableMeasure (pc j)) Prod.snd := by
  let pc' := completedMixtureRows π pc base
  let q' := fun j ω => ∑ t, pc' j (ω, t)
  have hp' := completedMixtureRows_nonneg π pc base (fun j _ => hpc j)
  have hs' := completedMixtureRows_sum π pc base hpcsum
  have hjoint' (ω : Ω) (j : J) :
      (if tag ω = j then p ω else 0) = π j * q' j ω := by
    by_cases hj : 0 < π j
    · dsimp only [q', pc']
      rw [completedMixtureRows_positive π pc base j hj, hrow]
      exact hjoint ω j
    · have hz : π j = 0 := le_antisymm (not_lt.mp hj) (hπ j)
      simpa only [hz, zero_mul] using hjoint ω j
  have h := sigmaCandidate_source_entropy p tag π q' pc' hp hsum hπ hπsum hp' hs'
    hjoint' (fun _ _ => rfl)
  rw [sigmaMixture_completed_rows π hπ pc base,
    weighted_completed_rows π hπ pc base (fun _ law => entropy (tableMeasure law) Prod.snd)] at h
  exact h

/-- The same full-law aperture conditional entropy with zero unused rows. -/
theorem sigmaCandidate_source_aperture_entropy_on_positive {D : Type*} [Fintype D]
    [MeasurableSpace D] [MeasurableSingletonClass D] (oldD : Ω → D) :
    conditional (tableMeasure (sigmaMixture π pc))
        (fun z : Σ j, Ω × T j => (⟨z.1, z.2.2⟩ : Σ j, T j))
        (fun z => (z.1, oldD z.2.1)) =
      ∑ j, π j * conditional (tableMeasure (pc j)) Prod.snd (fun z => oldD z.1) := by
  have h := sigmaCandidate_source_aperture_entropy π (completedMixtureRows π pc base)
    hπ hπsum (completedMixtureRows_nonneg π pc base (fun j _ => hpc j))
    (completedMixtureRows_sum π pc base hpcsum) oldD
  rw [sigmaMixture_completed_rows π hπ pc base,
    weighted_completed_rows π hπ pc base
      (fun _ law => conditional (tableMeasure law) Prod.snd (fun z => oldD z.1))] at h
  exact h

/-- The actual clock conditional entropy also ignores unused components. -/
theorem sigmaCandidate_clock_source_entropy_on_positive {C : Type*} [Fintype C]
    [MeasurableSpace C] [MeasurableSingletonClass C] (clock : ∀ j, Ω × T j → C) :
    conditional (tableMeasure (sigmaMixture π pc))
        (fun z : Σ j, Ω × T j => clock z.1 z.2)
        (fun z => (⟨z.1, z.2.2⟩ : Σ j, T j)) =
      ∑ j, π j * conditional (tableMeasure (pc j)) (clock j) Prod.snd := by
  have h := sigmaCandidate_clock_source_entropy π (completedMixtureRows π pc base)
    hπ hπsum (completedMixtureRows_nonneg π pc base (fun j _ => hpc j))
    (completedMixtureRows_sum π pc base hpcsum) clock
  rw [sigmaMixture_completed_rows π hπ pc base,
    weighted_completed_rows π hπ pc base
      (fun j law => conditional (tableMeasure law) (clock j) Prod.snd)] at h
  exact h

/-- Covered aperture labels may depend on the prepared class. The
class remains in the conditioning label on the SAME mixture law. -/
theorem sigmaCandidate_source_aperture_entropy_family_on_positive
    {D : Type*} [Fintype D] [MeasurableSpace D] [MeasurableSingletonClass D]
    (oldD : ∀ j, Ω → D) :
    conditional (tableMeasure (sigmaMixture π pc))
        (fun z : Σ j, Ω × T j => (⟨z.1, z.2.2⟩ : Σ j, T j))
        (fun z => (z.1, oldD z.1 z.2.1)) =
      ∑ j, π j * conditional (tableMeasure (pc j)) Prod.snd (fun z => oldD j z.1) := by
  have h := conditional_sigmaMixture_common_right π (completedMixtureRows π pc base)
    hπ hπsum (completedMixtureRows_nonneg π pc base (fun j _ => hpc j))
    (completedMixtureRows_sum π pc base hpcsum) (fun _ => Prod.snd)
    (fun j z => oldD j z.1)
  rw [sigmaMixture_completed_rows π hπ pc base,
    weighted_completed_rows π hπ pc base
      (fun j law => conditional (tableMeasure law) Prod.snd (fun z => oldD j z.1))] at h
  exact h

end Entropy

/- Adapted from this LOT tree, o149 x0543 at d822825b/94df6ee2,
Cut/SigmaCoherentAverage.lean; that file credits o139 x0595 at4035ac9a.
New here: normalize only positive components and allow the covered old
aperture label to depend on the current class, on the same full law. -/

/-- Actual local coherent score bounds average to the single candidate
law used by global before-credit transport. The native localizer entropy
is retained exactly. Only positive-current components need a score bound. -/
theorem sigmaCandidate_coherent_average_on_positive
    {Ω J D C : Type*} [Fintype Ω] [Fintype J] [Fintype D] [Fintype C]
    {T : J → Type*} [∀ j, Fintype (T j)]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [MeasurableSpace J] [MeasurableSingletonClass J]
    [MeasurableSpace D] [MeasurableSingletonClass D]
    [MeasurableSpace C] [MeasurableSingletonClass C]
    [∀ j, MeasurableSpace (T j)] [∀ j, MeasurableSingletonClass (T j)]
    (p : Ω → ℝ) (tag : Ω → J) (π : J → ℝ) (q : J → Ω → ℝ)
    (pc : ∀ j, Ω × T j → ℝ) (base : ∀ j, Ω × T j)
    (hp : ∀ ω, 0 ≤ p ω) (hsum : ∑ ω, p ω = 1)
    (hπ : ∀ j, 0 ≤ π j) (hπsum : ∑ j, π j = 1)
    (hpc : ∀ j z, 0 ≤ pc j z) (hpcsum : ∀ j, 0 < π j → ∑ z, pc j z = 1)
    (hjoint : ∀ ω j, (if tag ω = j then p ω else 0) = π j * q j ω)
    (hrow : ∀ j ω, ∑ t, pc j (ω, t) = q j ω)
    (oldD : ∀ j, Ω → D) (clock : ∀ j, Ω × T j → C)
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
            (fun z : Σ j, Ω × T j => clock z.1 z.2)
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
  rw [sigmaCandidate_source_entropy_on_positive π pc base hπ hπsum hpc hpcsum p tag q hp hsum hjoint hrow,
    sigmaCandidate_source_aperture_entropy_family_on_positive π pc base hπ hπsum hpc hpcsum oldD,
    sigmaCandidate_clock_source_entropy_on_positive π pc base hπ hπsum hpc hpcsum clock]
  dsimp only [HT, HD, HC] at hmean
  linarith only [hmean]


/-- Native local clock alphabets may vary with the prepared class. The
single full-law clock retains its class, with no zero-component loss. -/
theorem sigmaCandidate_dependent_clock_entropy_on_positive
    {Ω J : Type*} [Fintype Ω] [Fintype J] {T C : J → Type*}
    [∀ j, Fintype (T j)] [∀ j, Fintype (C j)]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [MeasurableSpace J] [MeasurableSingletonClass J]
    [∀ j, MeasurableSpace (T j)] [∀ j, MeasurableSingletonClass (T j)]
    [∀ j, MeasurableSpace (C j)] [∀ j, MeasurableSingletonClass (C j)]
    (π : J → ℝ) (pc : ∀ j, Ω × T j → ℝ) (base : ∀ j, Ω × T j)
    (hπ : ∀ j, 0 ≤ π j) (hπsum : ∑ j, π j = 1)
    (hpc : ∀ j z, 0 ≤ pc j z) (hpcsum : ∀ j, 0 < π j → ∑ z, pc j z = 1)
    (clock : ∀ j, Ω × T j → C j) :
    conditional (tableMeasure (sigmaMixture π pc)) (sigmaObservable clock)
        (fun z => (⟨z.1, z.2.2⟩ : Σ j, T j)) =
      ∑ j, π j * conditional (tableMeasure (pc j)) (clock j) Prod.snd := by
  have h := sigmaCandidate_dependent_clock_entropy π (completedMixtureRows π pc base)
    hπ hπsum (completedMixtureRows_nonneg π pc base (fun j _ => hpc j))
    (completedMixtureRows_sum π pc base hpcsum) clock
  rw [sigmaMixture_completed_rows π hπ pc base,
    weighted_completed_rows π hπ pc base
      (fun j law => conditional (tableMeasure law) (clock j) Prod.snd)] at h
  exact h


end Submission.Lib.BR3PreparedPrecision
