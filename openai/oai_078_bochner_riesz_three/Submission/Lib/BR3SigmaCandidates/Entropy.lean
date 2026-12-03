/-
Adapted from: here:o139
Variable candidate alphabets on one finite probability law.
Own proofs from session x0595, commit 1b059864, file
Submission/Obl/br3_critical_rate_exclusion_of_moving_coherence/Cut/SigmaCandidateEntropy.lean.
The finite entropy identities import the accepted probability libraries.
-/

import Submission.Lib.BR3SigmaCandidates.Assembly

namespace Submission.Lib.BR3SigmaCandidates

open scoped BigOperators Classical
open Submission.Lib.BR3PacketFinite.Information

variable {Ω J : Type*} [Fintype Ω] [Fintype J] {T : J → Type*}
  [∀ j, Fintype (T j)] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [MeasurableSpace J] [MeasurableSingletonClass J]
  [∀ j, MeasurableSpace (T j)] [∀ j, MeasurableSingletonClass (T j)]
  (p : Ω → ℝ) (tag : Ω → J) (π : J → ℝ) (q : J → Ω → ℝ)
  (pc : ∀ j, Ω × T j → ℝ)
  (hp : ∀ ω, 0 ≤ p ω) (hsum : ∑ ω, p ω = 1)
  (hπ : ∀ j, 0 ≤ π j) (hπsum : ∑ j, π j = 1)
  (hpc : ∀ j z, 0 ≤ pc j z) (hpcsum : ∀ j, ∑ z, pc j z = 1)
  (hjoint : ∀ ω j, (if tag ω = j then p ω else 0) = π j * q j ω)
  (hrow : ∀ j ω, ∑ t, pc j (ω, t) = q j ω)

include hp hsum hπ hπsum hpc hpcsum hjoint hrow

/-- The entropy of the actual global `(J,T)` label is the old localizer
entropy plus the local source entropies. Different components may have
different physical source alphabet sizes. -/
theorem sigmaCandidate_source_entropy :
    entropy (tableMeasure (sigmaMixture π pc))
        (fun z : Σ j, Ω × T j => (⟨z.1, z.2.2⟩ : Σ j, T j)) =
      entropy (tableMeasure p) tag +
        ∑ j, π j * entropy (tableMeasure (pc j)) Prod.snd := by
  have hh := entropy_sigmaMixture π pc hπ hπsum hpc hpcsum (fun _ => Prod.snd)
  rw [entropy_sigmaCandidate_tag p tag π q pc hp hsum hπ hpc hjoint hrow] at hh
  exact hh

omit hp hsum hjoint hrow in
/-- The candidate entropy conditioned on the original aperture and
current localizer is exactly the weighted native conditional entropy. -/
theorem sigmaCandidate_source_aperture_entropy {D : Type*} [Fintype D]
    [MeasurableSpace D] [MeasurableSingletonClass D] (oldD : Ω → D) :
    conditional (tableMeasure (sigmaMixture π pc))
        (fun z : Σ j, Ω × T j => (⟨z.1, z.2.2⟩ : Σ j, T j))
        (fun z => (z.1, oldD z.2.1)) =
      ∑ j, π j * conditional (tableMeasure (pc j)) Prod.snd (fun z => oldD z.1) :=
  conditional_sigmaMixture_common_right π pc hπ hπsum hpc hpcsum
    (fun _ => Prod.snd) (fun _ z => oldD z.1)

omit hp hsum hjoint hrow in
/-- A common finite clock alphabet has exactly its weighted local
conditional entropy under the single actual candidate law. -/
theorem sigmaCandidate_clock_source_entropy {C : Type*} [Fintype C]
    [MeasurableSpace C] [MeasurableSingletonClass C]
    (clock : ∀ j, Ω × T j → C) :
    conditional (tableMeasure (sigmaMixture π pc))
        (fun z : Σ j, Ω × T j => clock z.1 z.2)
        (fun z => (⟨z.1, z.2.2⟩ : Σ j, T j)) =
      ∑ j, π j * conditional (tableMeasure (pc j)) (clock j) Prod.snd :=
  conditional_sigmaMixture_common_left π pc hπ hπsum hpc hpcsum clock (fun _ => Prod.snd)

omit hp hsum hjoint hrow in
/-- Variable clock alphabets may instead keep their localizer in the
clock label, exactly as in the native partition line factory. -/
theorem sigmaCandidate_dependent_clock_entropy {C : J → Type*}
    [∀ j, Fintype (C j)] [∀ j, MeasurableSpace (C j)]
    [∀ j, MeasurableSingletonClass (C j)] (clock : ∀ j, Ω × T j → C j) :
    conditional (tableMeasure (sigmaMixture π pc)) (sigmaObservable clock)
        (fun z => (⟨z.1, z.2.2⟩ : Σ j, T j)) =
      ∑ j, π j * conditional (tableMeasure (pc j)) (clock j) Prod.snd :=
  conditional_sigmaMixture π pc hπ hπsum hpc hpcsum clock (fun _ => Prod.snd)

end Submission.Lib.BR3SigmaCandidates
