/-
Adapted from this LOT tree, obligation o149, session x0543, branch x0543,
commit 116caa8c40c3b3895dbac33eec601ae26ee85b2c, file Submission/Obl/br3_forced_root_gap_rate_improvement/PreparedWinner.lean.
The root-winner primitive reuses our own Cut.RootSubsets.
Earlier attribution, if present, is preserved below.
-/

/-
The coefficient-subclass winner follows the local LOT construction in obligation o150,
session x0544, branch x0544 at 95814f4, file
Submission/Obl/br3_critical_packet_forced_root_reduction/Cut/RootSubsets.lean.
Here the exact integral partition is obtained from our existing RootCut.subPairing
API, and the full-sample conditional-family assembly is written here.
-/

import Submission.Obl.br3_critical_packet_forced_root_reduction.PartitionScore
import Submission.Obl.br3_critical_packet_forced_root_reduction.Cut.RootSubsets

namespace Submission.Obl.br3_critical_packet_forced_root_reduction

open scoped BigOperators Classical
open Submission.Lib.BR3PacketFinite.Information
open Submission.Lib.BR3ApertureCoherence

/-- The literal coefficient subclass of the prechosen finite partition. -/
noncomputable abbrev winningSystem (S : PacketSystem) {q : ℕ}
    (tag : Fin S.n → Fin q) (j : Fin q) : PacketSystem :=
  Cut.PacketSystem.restrictRoots S (Finset.univ.filter (fun i => tag i = j))

theorem winningSystem_inClass {S : PacketSystem} {B : ClassBounds} (hS : S.InClass B)
    {q : ℕ} (tag : Fin S.n → Fin q) (j : Fin q) :
    (winningSystem S tag j).InClass B := hS

theorem exists_prepared_root_winner {S : PacketSystem} {B : ClassBounds}
    (hS : S.InClass B) {q : ℕ} (hq : 0 < q) (tag : Fin S.n → Fin q) :
    ∃ win : Fin S.m → Fin q, ∀ O, 0 < S.mass O →
      S.mass O ≤ 4 * (q : ℝ) ^ 2 * (winningSystem S tag (win O)).mass O ∧
      0 < (winningSystem S tag (win O)).mass O :=
  Cut.PacketSystem.exists_winning_root_class hS hq tag

/-- A positive normalized partition component is supported on its literal
tag and the positive old sample law. -/
theorem partition_positive_support {Ω J : Type*} [Fintype Ω]
    (p : Ω → ℝ) (tag : Ω → J) (π : J → ℝ) (q : J → Ω → ℝ)
    (hjoint : ∀ ω j, (if tag ω = j then p ω else 0) = π j * q j ω)
    {ω : Ω} {j : J} (hj : 0 < π j) (hω : 0 < q j ω) :
    tag ω = j ∧ 0 < p ω := by
  have hpos : 0 < (if tag ω = j then p ω else 0) := by
    rw [hjoint]
    exact mul_pos hj hω
  split_ifs at hpos with ht
  · exact ⟨ht, hpos⟩
  · exact (lt_irrefl 0 hpos).elim

section Family

variable {Ω G : Type*} [Fintype Ω] [Fintype G]
  [MeasurableSpace Ω] [MeasurableSpace G]
  [MeasurableSingletonClass Ω] [MeasurableSingletonClass G]

/-- Global current-law winners for an actual finite family of local
systems. The two numerical preparation tags, or any other fixed finite
partition, must be supplied BEFORE winners are selected. All conditional
laws live on the FULL original carrier, retaining every incoming label. -/
theorem exists_current_winner_laws
    (S : G → PacketSystem) (B : G → ClassBounds) (hS : ∀ g, (S g).InClass (B g))
    {q : ℕ} (hq : 0 < q) (prep : ∀ g, Fin (S g).n → Fin q)
    (k : G → ℕ) (D : ∀ g, Fin (k g) → Aperture)
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hprob : ∑ ω, p ω = 1)
    (geo : Ω → G) (site : ∀ g, Ω → Fin (S g).m) (label : ∀ g, Ω → Fin (k g))
    (hsupport : ∀ ω, 0 < p ω →
      (S (geo ω)).Admissible (D (geo ω) (label (geo ω) ω)) ∧
      (S (geo ω)).Compat (site (geo ω) ω) (D (geo ω) (label (geo ω) ω)) ∧
      0 < (S (geo ω)).mass (site (geo ω) ω)) :
    ∃ win : ∀ g, Fin (S g).m → Fin q,
    ∃ laws : (G × Fin q) → Ω → ℝ,
      (∀ j ω, 0 ≤ laws j ω) ∧ (∀ j, ∑ ω, laws j ω = 1) ∧
      (∀ ω j, (if (geo ω, win (geo ω) (site (geo ω) ω)) = j then p ω else 0) =
        fiberMass p (fun ω => (geo ω, win (geo ω) (site (geo ω) ω))) j * laws j ω) ∧
      (∀ ω, 0 < p ω →
        (S (geo ω)).mass (site (geo ω) ω) ≤ 4 * (q : ℝ) ^ 2 *
          (winningSystem (S (geo ω)) (prep (geo ω))
            (win (geo ω) (site (geo ω) ω))).mass (site (geo ω) ω)) ∧
      (∀ j, 0 < fiberMass p (fun ω => (geo ω, win (geo ω) (site (geo ω) ω))) j →
        ∃ law : ExtendedLaw (winningSystem (S j.1) (prep j.1) j.2) (D j.1) Ω,
          law.probability = laws j ∧ law.site = site j.1 ∧ law.label = label j.1) := by
  choose win hwin using fun g => exists_prepared_root_winner (hS g) hq (prep g)
  let J : Ω → G × Fin q := fun ω => (geo ω, win (geo ω) (site (geo ω) ω))
  obtain ⟨laws, hlaws, hlawsprob, hjoint⟩ := exists_normalized_partition_laws p J hp hprob
  refine ⟨win, laws, hlaws, hlawsprob, ?_, ?_, ?_⟩
  · intro ω j
    by_cases he : (geo ω, win (geo ω) (site (geo ω) ω)) = j
    · simpa only [J, if_pos he] using hjoint ω j
    · simpa only [J, if_neg he] using hjoint ω j
  · intro ω hω
    exact (hwin _ _ (hsupport ω hω).2.2).1
  · intro j hj
    have hsupp (ω : Ω) (hω : 0 < laws j ω) :
        (winningSystem (S j.1) (prep j.1) j.2).Admissible (D j.1 (label j.1 ω)) ∧
        (winningSystem (S j.1) (prep j.1) j.2).Compat (site j.1 ω) (D j.1 (label j.1 ω)) ∧
        0 < (winningSystem (S j.1) (prep j.1) j.2).mass (site j.1 ω) := by
      obtain ⟨hJ, hpω⟩ := partition_positive_support p J _ laws hjoint hj hω
      have hg : geo ω = j.1 := congrArg Prod.fst hJ
      have hw : win j.1 (site j.1 ω) = j.2 := by
        have hh : win (geo ω) (site (geo ω) ω) = j.2 := congrArg Prod.snd hJ
        rw [hg] at hh
        exact hh
      have hh := hsupport ω hpω
      rw [hg] at hh
      refine ⟨hh.1, hh.2.1, ?_⟩
      have hm := (hwin j.1 (site j.1 ω) hh.2.2).2
      rw [hw] at hm
      exact hm
    exact ⟨⟨laws j, site j.1, label j.1, hlaws j, hlawsprob j, hsupp⟩, rfl, rfl, rfl⟩

end Family

end Submission.Obl.br3_critical_packet_forced_root_reduction
