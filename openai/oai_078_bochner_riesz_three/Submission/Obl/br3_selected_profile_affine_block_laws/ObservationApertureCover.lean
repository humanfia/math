/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/ObservationApertureCover.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, current commit b8e8179.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/ObservationApertureCover.lean. Written in this workspace by x0559 and the authors attributed below.
Original attributions retained below; relocated to o134 by x0483.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit cad7e04d0ac834b513c8aa681591e54946b0a571.
Source: Submission/Obl/br3_transport_of_cap_bounds/ObservationApertureCover.lean.
Relocated into o080; all previous provenance comments retained.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.ApertureDyadicCover
import Submission.Obl.br3_selected_profile_affine_block_laws.ObservationTransportTable

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open Finset MeasureTheory
open Submission.Lib.BR3Transport
open Submission.Lib.BR3RootSupremum
open Submission.Lib.BR3PacketFinite.Information (tableMeasure mutualInformation conditional)
open scoped Classical

variable {Ω G C : Type*} [Fintype Ω] [Fintype G] [Fintype C]
  [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [MeasurableSpace G] [MeasurableSingletonClass G]
  [MeasurableSpace C] [MeasurableSingletonClass C] {n : ℕ}

/-- A finite observation whose physical rectangles have a fixed dyadic
enlargement gives an actual exact-width aperture. Its particle law,
coordinates, time fibers and original information score are retained. -/
theorem exists_aperture_of_enlarged_observation {ρ γ t L : ℝ}
    (N : ℕ) (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (p : Ω → ℝ) (particle : Ω → Fin n) (obs : Ω → G)
    (V A : Fin n → ℂ) (b a : G → ℝ) (R z w : G → ℂ)
    (timeCode : G → C) (clock : C → ℝ) (hclock : Function.Injective clock)
    (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (hnorm : ∀ i, ‖V i‖ ≤ 2 ∧ ‖A i‖ ≤ 2)
    (hshape : ∀ g, 0 ≤ b g ∧ b g ≤ a g ∧ a g + t ≤ L)
    (hc : ∀ g, clock (timeCode g) ∈ Set.Icc (0 : ℝ) 1) (hR : ∀ g, ‖R g‖ = 1)
    (hsep : ∀ g k, clock (timeCode g) ≠ clock (timeCode k) → ρ ^ t ≤ |clock (timeCode g) - clock (timeCode k)|)
    (hcompat : ∀ ω, 0 < p ω →
      InRectangle (V (particle ω)) (z (obs ω)) (R (obs ω))
          ((2 : ℝ) ^ N * ρ ^ b (obs ω)) ((2 : ℝ) ^ N * ρ ^ a (obs ω)) ∧
      InRectangle (A (particle ω) + clock (timeCode (obs ω)) • V (particle ω)) (w (obs ω)) (R (obs ω))
        ((2 : ℝ) ^ N * ρ ^ (b (obs ω) + t)) ((2 : ℝ) ^ N * ρ ^ (a (obs ω) + t))) :
    ∃ F : ApertureData ρ t L, F.n = n ∧
      HEq F.μ (fun i => ∑ g, observationTransportTable p particle obs i g) ∧
      HEq F.V V ∧ HEq F.A₀ A ∧
      (∑ ω, p ω * apertureWeight γ (b (obs ω)) (a (obs ω))) -
        mutualInformation (tableMeasure p) particle obs / Real.log (1 / ρ) +
        2 * conditional (tableMeasure p) (fun ω => timeCode (obs ω)) particle / Real.log (1 / ρ) ≤
        F.score γ + (N : ℝ) * Real.log 16 / Real.log (1 / ρ) := by
  classical
  let E := (Fintype.equivFin G).symm
  let q := observationTransportTable p particle obs
  let μ := fun i => ∑ g, q i g
  have hq := observationTransportTable_nonneg p hp particle obs
  have hq1 := observationTransportTable_prob p hp1 particle obs
  obtain ⟨F, hn, hμ, hV, hA, _hshape, hscore⟩ := exists_aperture_of_dyadic_cover N hρ hρ1
    (fun i j => q i (E j)) μ V A (b ∘ E) (a ∘ E) (clock ∘ timeCode ∘ E) (R ∘ E) (z ∘ E) (w ∘ E)
    (fun i j => hq i (E j))
    (by simp_rw [E.sum_comp]; exact hq1)
    (fun i => (E.sum_comp (q i)).symm) hnorm
    (fun j => hshape (E j)) (fun j => hc (E j)) (fun j => hR (E j))
    (fun j k => hsep (E j) (E k)) (by
      intro i j hij
      obtain ⟨ω, hω, hi, hg⟩ := (observationTransportTable_pos_iff p hp particle obs i (E j)).mp hij
      simpa only [hi, hg, Function.comp_def] using hcompat ω hω)
  have heq := transportScore_comp_equiv E ρ (fun g => apertureWeight γ (b g) (a g)) q μ (clock ∘ timeCode)
  change transportScore ρ (fun j => apertureWeight γ ((b ∘ E) j) ((a ∘ E) j))
    (fun i j => q i (E j)) μ (clock ∘ timeCode ∘ E) =
      transportScore ρ (fun g => apertureWeight γ (b g) (a g)) q μ (clock ∘ timeCode) at heq
  rw [heq] at hscore
  have hinfo := observationTransportTable_score p hp hp1 particle obs timeCode clock hclock
    ρ (fun g => apertureWeight γ (b g) (a g))
  dsimp only at hinfo
  rw [hinfo] at hscore
  exact ⟨F, hn, hμ, hV, hA, hscore⟩

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
