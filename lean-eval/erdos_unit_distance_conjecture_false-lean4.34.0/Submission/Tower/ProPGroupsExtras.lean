/-
The structural, cohomology-independent part of
`logical-intelligence/erdos-unit-distance`, commit
`b6493074dd103ca32ea4f5e9b0bc9cb3a0379f2e` (Apache-2.0),
`Defs/ProPGroupsExtras.lean`, ported to the pinned Mathlib version.

The continuous-`H¹` constructions from that source module are deliberately
kept out of this file; they will be ported with the five-term cohomology layer.
-/

import Submission.Tower.ProPGroups
import Submission.Tower.SecondCountableTopology
import Mathlib.GroupTheory.Frattini
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.GroupTheory.PGroup

set_option linter.style.haveILetI false

namespace Submission.Tower

noncomputable def closedFrattini
    (p : ℕ) (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    Subgroup G :=
  (Subgroup.closure
    ((Set.range (fun g : G => g ^ p)) ∪ (commutator G : Set G))).topologicalClosure

def IsFinitelyGeneratedProPGroup (p : ℕ) (G : Type)
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] : Prop :=
  (∃ S : Finset G, (Subgroup.closure (S : Set G)).topologicalClosure = ⊤) ∧
  (∀ (H : Subgroup G) [H.Normal], IsOpen (H : Set G) → IsPGroup p (G ⧸ H)) ∧
  CompactSpace G ∧ T2Space G ∧ TotallyDisconnectedSpace G

theorem IsFinitelyGeneratedProPGroup.compactSpace
    {p : ℕ} {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (hG : IsFinitelyGeneratedProPGroup p G) : CompactSpace G :=
  hG.2.2.1

theorem IsFinitelyGeneratedProPGroup.t2Space
    {p : ℕ} {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (hG : IsFinitelyGeneratedProPGroup p G) : T2Space G :=
  hG.2.2.2.1

theorem IsFinitelyGeneratedProPGroup.totallyDisconnectedSpace
    {p : ℕ} {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (hG : IsFinitelyGeneratedProPGroup p G) : TotallyDisconnectedSpace G :=
  hG.2.2.2.2

theorem IsFinitelyGeneratedProPGroup.isPGroup_quotient
    {p : ℕ} {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (hG : IsFinitelyGeneratedProPGroup p G)
    (H : Subgroup G) [H.Normal] (hH : IsOpen (H : Set G)) :
    IsPGroup p (G ⧸ H) :=
  hG.2.1 H hH

theorem IsFinitelyGeneratedProPGroup.secondCountableTopology
    {p : ℕ} {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (hG : IsFinitelyGeneratedProPGroup p G) :
    SecondCountableTopology G := by
  obtain ⟨⟨S, hS⟩, _hP, hCompact, hT2, hTotDisc⟩ := hG
  haveI : CompactSpace G := hCompact
  haveI : T2Space G := hT2
  haveI : TotallyDisconnectedSpace G := hTotDisc
  exact ProPGroupsInternal.secondCountableTopology_of_fg_profinite hS

theorem generatorRank_spec
    {p : ℕ} {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (hG : IsFinitelyGeneratedProPGroup p G) :
    ∃ S : Finset G, S.card = generatorRank G ∧
      (Subgroup.closure (S : Set G)).topologicalClosure = ⊤ := by
  obtain ⟨S₀, hS₀⟩ := hG.1
  have hne :
      ({k : ℕ | ∃ S : Finset G, S.card = k ∧
        (Subgroup.closure (S : Set G)).topologicalClosure = ⊤}).Nonempty :=
    ⟨S₀.card, S₀, rfl, hS₀⟩
  exact Nat.sInf_mem hne

structure ProPQuotient (p : ℕ) (G : Type)
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] where
  Q : Type
  [group : Group Q]
  [topSpace : TopologicalSpace Q]
  [topGroup : IsTopologicalGroup Q]
  [t2 : T2Space Q]
  [compact : CompactSpace Q]
  [totallyDisconnected : TotallyDisconnectedSpace Q]
  map : G →* Q
  surjective : Function.Surjective map
  continuous : Continuous map
  isProP : ∀ (H : Subgroup Q) [_hN : H.Normal], IsOpen (H : Set Q) →
    IsPGroup p (Q ⧸ H)

attribute [instance] ProPQuotient.group ProPQuotient.topSpace
  ProPQuotient.topGroup ProPQuotient.t2 ProPQuotient.compact
  ProPQuotient.totallyDisconnected

end Submission.Tower
