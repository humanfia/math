/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/HomogeneousPartitionReindex.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, current commit b8e8179.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/HomogeneousPartitionReindex.lean. Written in this workspace by x0559 and the authors attributed below.
Original attributions retained below; relocated to o134 by x0483.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit 50d9ef21321ffbd83252e32dedb364ddc289bf54.
Source: Submission/Obl/br3_transport_of_cap_bounds/HomogeneousPartitionReindex.lean.
Relocated into o080; all previous provenance comments retained.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.HomogeneousPartTag

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open Filter
open Submission.Lib.BR3Homogenization.CountablePartitions

variable {Ω : ℕ → Type*} {Parent Child : ℕ → ℕ → Type*}
  [∀ l, Fintype (Ω l)] [∀ l j, Fintype (Parent l j)] [∀ l j, Fintype (Child l j)]
  {cap ρ : ℕ → ℝ} {p : ∀ l, Ω l → ℝ}
  {X : ∀ l j, Ω l → Parent l j} {Y : ∀ l j, Ω l → Child l j}

/-- A strict precision subsequence keeps the SAME retained parts and
their original physical maps; only the external sequence is reindexed. -/
def reindexHomogeneousPartition (P : Partition cap ρ p X Y) (φ : ℕ → ℕ) (hφ : StrictMono φ) :
    Partition cap (ρ ∘ φ) (fun l => p (φ l)) (fun l j => X (φ l) j) (fun l j => Y (φ l) j) where
  stage := P.stage ∘ φ
  stage_tendsto := P.stage_tendsto.comp hφ.tendsto_atTop
  parts := fun l => P.parts (φ l)
  kept := fun l => P.kept (φ l)
  disjoint := fun l => P.disjoint (φ l)
  mass_lower := fun l => P.mass_lower (φ l)
  mass_retained := fun l => P.mass_retained (φ l)
  count_cost := fun l => P.count_cost (φ l)

/-- Bin centers on a selected precision sequence, before any later law
or further precision subsequence is chosen. -/
noncomputable def indexedPartCenter (P : Partition cap ρ p X Y) (φ : ℕ → ℕ)
    (z : (l : ℕ) → Tag cap (P.stage (φ l))) (l j : ℕ) : ℝ :=
  if hj : j < P.stage (φ l) then (P.parts (φ l) (z l)).center ⟨j, hj⟩ else 0

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
