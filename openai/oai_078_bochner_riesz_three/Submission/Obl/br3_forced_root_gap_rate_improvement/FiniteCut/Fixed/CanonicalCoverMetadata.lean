-- Adapted from this LOT tree, obligation o060, session x0568, commit d286eaef7fc8a792cb438b28444aef30f52fd5f2
-- Source: Submission/Obl/br3_finite_synthesis_moment_of_positive_transport/Direct/CanonicalCoverMetadata.lean
-- Earlier attributions retained; existing owned canonical-score/refinement and
-- reference-cap modules are imported in place of duplicated local lemmas.

/- Adapted from this LOT tree, o150 x0544 at4282d90,
FiniteCut/CanonicalComparison.lean. The parent-column and cover-tag
metadata are now returned explicitly. Earlier attributions follow.
The generic score and relabeling lemmas are IMPORTED from our existing
ComplexRoot and the accepted o110 ScoreOperations, respectively. -/
/-
Adapted from this LOT tree, obligation o133, session x0474, branch x0474,
commit 270e36b1bcdeda3392531c0a2273622a918162ae, file Submission/Obl/br3_critical_rate_exclusion_of_normal_strip_l2/CanonicalComparison.lean.
Earlier source attributions are preserved. Shared coordinate lemmas are
imported through aliases, and all packet systems are the accepted o110 type.
-/

/-
Adapted from this LOT tree, o084, session x0308, branch x0308 at 449941407bfa856d87b27f81b0263c1cc300be81.
Source: Submission/Obl/br3_gevrey_unit_population_moment/Packet/CanonicalComparison.lean
Earlier source attributions are retained. The common PacketSystem framework
is the existing owned one, and only namespace/module paths are changed.
-/

import Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut.CanonicalScore
import Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut.ScoreRefinement
import Submission.Obl.br3_packet_preliminary_rate.ScoreOperations

/-! A canonical earlier-root query is an actual endpoint query after a
finite geometric cover. The refinement preserves the observation marginal
and costs only half the cover-tag entropy. -/

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut.Fixed

open scoped BigOperators
open Submission.Obl.br3_packet_preliminary_rate
open Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut

/-- Transfer every canonical coefficient root query through a fixed finite
cover of physical endpoint apertures. The support cover is geometric; the
output law retains the input observation marginal exactly. -/
theorem canonical_root_endpoint_of_cover_metadata (S : PacketSystem)
    {C : ℝ} (hC : 0 < C) (co : Fin S.m → ℂ)
    (hco : ∀ i, co i = (C : ℂ) * (PacketSystem.pairing S) i (PacketSystem.input S))
    {k : ℕ} {Tag : Type*} [Fintype Tag] [Nonempty Tag]
    (q : Fin S.m → Fin k → ℝ) (γ b₀ : ℝ) (b a : Fin k → ℝ)
    (D : Fin k × Tag → Aperture)
    (hq : ∀ i j, 0 ≤ q i j) (hqsum : (∑ i, ∑ j, q i j) = 1)
    (hcoq : ∀ i j, 0 < q i j → co i ≠ 0)
    (hb : ∀ j tag, (D (j, tag)).b = b₀ + b j)
    (ha : ∀ j tag, (D (j, tag)).a = b₀ + a j)
    (hadm : ∀ j tag, (PacketSystem.Admissible S) (D (j, tag)))
    (hcover : ∀ i j, 0 < q i j → ∃ tag, (PacketSystem.Compat S) i (D (j, tag))) :
    ∃ (N : ℕ) (p : Fin S.m → Fin N → ℝ) (E : Fin N → Aperture)
      (parent : Fin N → Fin k) (coverTag : Fin N → Tag),
      (∀ i, (∑ l, p i l) = ∑ j, q i j) ∧ (PacketSystem.EndpointLaw S) p E ∧
      (∀ l, E l = D (parent l, coverTag l)) ∧
      (∀ i l, 0 < p i l → 0 < q i (parent l)) ∧
      rootScoreNat q co γ (PacketSystem.ℓ S) b a ≤ (PacketSystem.scoreNat S) γ p E - b₀ * (PacketSystem.ℓ S) +
        3 * Real.log C + (1 / 2 : ℝ) * Real.log (Fintype.card Tag) := by
  classical
  let tag : Fin S.m → Fin k → Tag := fun i j =>
    if h : 0 < q i j then Classical.choose (hcover i j h) else Classical.arbitrary Tag
  have htag (i : Fin S.m) (j : Fin k) (hij : 0 < q i j) :
      (PacketSystem.Compat S) i (D (j, tag i j)) := by
    simp only [tag, dif_pos hij]
    exact Classical.choose_spec (hcover i j hij)
  let e := Fintype.equivFin (Fin k × Tag)
  let refined := Submission.Lib.BR3Transport.refineTable q tag
  let p : Fin S.m → Fin (Fintype.card (Fin k × Tag)) → ℝ :=
    fun i l => refined i (e.symm l)
  let E : Fin (Fintype.card (Fin k × Tag)) → Aperture := fun l => D (e.symm l)
  let b' : Fin (Fintype.card (Fin k × Tag)) → ℝ := fun l => b (e.symm l).1
  let a' : Fin (Fintype.card (Fin k × Tag)) → ℝ := fun l => a (e.symm l).1
  have hp : ∀ i l, 0 ≤ p i l := fun i l =>
    Submission.Lib.BR3Transport.refineTable_nonneg q tag hq i (e.symm l)
  have hrow (i : Fin S.m) : (∑ l, p i l) = ∑ j, q i j := by
    change (∑ l, refined i (e.symm l)) = _
    rw [e.symm.sum_comp]
    exact Submission.Lib.BR3Transport.sum_refineTable_row q tag i
  have hpsum : (∑ i, ∑ l, p i l) = 1 := by simp_rw [hrow]; exact hqsum
  have hpos (i : Fin S.m) (l : Fin (Fintype.card (Fin k × Tag))) (hil : 0 < p i l) :
      0 < q i (e.symm l).1 ∧ tag i (e.symm l).1 = (e.symm l).2 := by
    dsimp [p, refined, Submission.Lib.BR3Transport.refineTable] at hil
    split_ifs at hil with ht
    · exact ⟨hil, ht⟩
    · exact absurd hil (lt_irrefl 0)
  have hsupport : ∀ i l, 0 < p i l → co i ≠ 0 ∧ (PacketSystem.Admissible S) (E l) ∧ (PacketSystem.Compat S) i (E l) := by
    intro i l hil
    obtain ⟨hij, ht⟩ := hpos i l hil
    refine ⟨hcoq i _ hij, hadm _ _, ?_⟩
    have hcompat := htag i (e.symm l).1 hij
    rw [ht] at hcompat
    exact hcompat
  have hlaw := PacketSystem.endpointLaw_of_canonical S hco hp hpsum hsupport
  have hcanonical := PacketSystem.canonical_endpoint_score S hC co hco p E γ b₀ b' a' hp hpsum
    (fun i l hil => (hsupport i l hil).1)
    (fun l => hb (e.symm l).1 (e.symm l).2)
    (fun l => ha (e.symm l).1 (e.symm l).2)
  have hreindex : rootScoreNat p co γ (PacketSystem.ℓ S) b' a' = tablePacketScore refined
      (fun i => ‖co i‖ ^ 2) (fun jt => apWeight γ (b jt.1) (a jt.1)) (PacketSystem.ℓ S) := by
    rw [rootScoreNat_as_tablePacketScore]
    exact tablePacketScore_reindex e refined (fun i => ‖co i‖ ^ 2)
      (fun jt => apWeight γ (b jt.1) (a jt.1)) (PacketSystem.ℓ S)
  have hscore := tablePacketScore_le_refineTable q tag (fun i => ‖co i‖ ^ 2)
    (fun j => apWeight γ (b j) (a j)) (PacketSystem.ℓ S) hq hqsum
  rw [← rootScoreNat_as_tablePacketScore q co γ (PacketSystem.ℓ S) b a, ← hreindex] at hscore
  refine ⟨_, p, E, (fun l => (e.symm l).1), (fun l => (e.symm l).2), hrow, hlaw,
    (fun _ => rfl), (fun i l hil => (hpos i l hil).1), ?_⟩
  linarith

end Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut.Fixed
