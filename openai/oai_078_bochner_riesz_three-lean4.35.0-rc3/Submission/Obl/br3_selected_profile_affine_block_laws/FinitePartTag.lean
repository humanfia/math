/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/FinitePartTag.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, current commit b8e8179.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/FinitePartTag.lean. Written in this workspace by x0559 and the authors attributed below.
Original attributions retained below; relocated to o134 by x0483.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit 50d9ef21321ffbd83252e32dedb364ddc289bf54.
Source: Submission/Obl/br3_transport_of_cap_bounds/FinitePartTag.lean.
Relocated into o080; all previous provenance comments retained.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.CompleteFiberLaws
import Submission.Lib.BR3Homogenization.ObservationHomogenization

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open Finset
open Submission.Lib.BR3Transport
open scoped Classical

variable {Ω J : Type*} [Fintype Ω] [Fintype J]

/-- A disjoint retained family is made into an ACTUAL finite partition.
The discarded samples have one additional label. -/
noncomputable def finitePartTag (event : J → Finset Ω) (kept : Finset J) (ω : Ω) : Option J :=
  if h : ∃ j ∈ kept, ω ∈ event j then some (Classical.choose h) else none

theorem finitePartTag_eq_some_iff (event : J → Finset Ω) (kept : Finset J)
    (hdisjoint : Pairwise (fun j k => Disjoint (event j) (event k))) (ω : Ω) (j : J) :
    finitePartTag event kept ω = some j ↔ j ∈ kept ∧ ω ∈ event j := by
  classical
  unfold finitePartTag
  split_ifs with h
  · obtain ⟨hk, hω⟩ := Classical.choose_spec h
    constructor
    · intro heq
      have hj := Option.some.inj heq
      simpa only [hj] using (show Classical.choose h ∈ kept ∧ ω ∈ event (Classical.choose h) from ⟨hk, hω⟩)
    · rintro ⟨hj, hωj⟩
      have heq : Classical.choose h = j := by
        by_contra hne
        exact (disjoint_left.mp (hdisjoint hne) hω hωj).elim
      exact congrArg some heq
  · constructor
    · intro hnone
      cases hnone
    · rintro ⟨hj, hω⟩
      exact (h ⟨j, hj, hω⟩).elim

theorem finitePartTag_fiber_mass [DecidableEq (Option J)] (event : J → Finset Ω) (kept : Finset J)
    (hdisjoint : Pairwise (fun j k => Disjoint (event j) (event k)))
    (p : Ω → ℝ) {j : J} (hj : j ∈ kept) :
    fiberMass p (finitePartTag event kept) (some j) = ∑ ω ∈ event j, p ω := by
  classical
  unfold fiberMass
  simp_rw [finitePartTag_eq_some_iff event kept hdisjoint, hj, true_and]
  rw [← sum_filter, filter_mem_eq_inter, univ_inter]

theorem finitePartTag_complete_law [DecidableEq (Option J)] {ι : Type*} [Fintype ι]
    {Parent Child : ι → Type*} [∀ j, Fintype (Parent j)] [∀ j, Fintype (Child j)]
    {ρ width : ℝ} {p : Ω → ℝ} {X : ∀ j, Ω → Parent j} {Y : ∀ j, Ω → Child j} {H : ι → ℝ}
    (parts : J → Submission.Lib.BR3Homogenization.ObservationHomogenization.Part ρ p X Y width H)
    (kept : Finset J) (hdisjoint : Pairwise (fun j k => Disjoint (parts j).event (parts k).event))
    {j : J} (hj : j ∈ kept) (hmass : 0 < (parts j).mass) :
    completeFiberLaw p (finitePartTag (fun k => (parts k).event) kept) (some j) = (parts j).law := by
  classical
  have hmassid := finitePartTag_fiber_mass (fun k => (parts k).event) kept hdisjoint p hj
  change fiberMass p (finitePartTag (fun k => (parts k).event) kept) (some j) = (parts j).mass at hmassid
  funext ω
  simp only [completeFiberLaw, hmassid, hmass, ite_true,
    Submission.Obl.br3_isotropic_uniform_rate_gap.Obs.condLaw,
    Submission.Lib.BR3Homogenization.ObservationHomogenization.Part.law,
    finitePartTag_eq_some_iff (fun k => (parts k).event) kept hdisjoint, hj, true_and]

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
