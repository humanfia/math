/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/CapPartData.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, current commit b8e8179.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/CapPartData.lean. Written in this workspace by x0559 and the authors attributed below.
Original attributions retained below; relocated to o134 by x0483.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit 50d9ef21321ffbd83252e32dedb364ddc289bf54.
Source: Submission/Obl/br3_transport_of_cap_bounds/CapPartData.lean.
Relocated into o080; all previous provenance comments retained.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.FinitePartTag
import Submission.Obl.br3_near_extremizer_coarse_angle_selection.EdgeConditioning

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open Finset
open Submission.Lib.BR3RateModel
open Submission.Lib.BR3Homogenization.ObservationHomogenization
open Submission.Obl.br3_near_extremizer_coarse_angle_selection
open scoped Classical

noncomputable local instance (n m : ℕ) : DecidableEq (Fin n × Fin m) :=
  fun a b => Classical.propDecidable (a = b)

variable {J ι : Type*} [Fintype J] [Fintype ι]
  {Parent Child : ι → Type*} [∀ j, Fintype (Parent j)] [∀ j, Fintype (Child j)]
  {γ ρ a width : ℝ}

noncomputable def capPartIndex (F : FiniteCapData γ ρ a)
    (X : ∀ j, Fin F.n × Fin F.m → Parent j) (Y : ∀ j, Fin F.n × Fin F.m → Child j)
    (H : ι → ℝ) (parts : J → Part ρ (Function.uncurry F.p) X Y width H) (kept : Finset J)
    (i : Fin F.n) (j : Fin F.m) : Fin (Fintype.card (Option J)) :=
  Fintype.equivFin (Option J) (finitePartTag (fun z => (parts z).event) kept (i, j))

theorem capPartIndex_mass (F : FiniteCapData γ ρ a)
    (X : ∀ j, Fin F.n × Fin F.m → Parent j) (Y : ∀ j, Fin F.n × Fin F.m → Child j)
    (H : ι → ℝ) (parts : J → Part ρ (Function.uncurry F.p) X Y width H) (kept : Finset J)
    (hdisjoint : Pairwise (fun j k => Disjoint (parts j).event (parts k).event))
    {z : J} (hz : z ∈ kept) :
    edgeMass F.p (capPartIndex F X Y H parts kept) (Fintype.equivFin (Option J) (some z)) =
      (parts z).mass := by
  unfold edgeMass edgeRow capPartIndex
  simp_rw [Equiv.apply_eq_iff_eq, finitePartTag_eq_some_iff (fun z => (parts z).event) kept hdisjoint,
    hz, true_and]
  rw [← Fintype.sum_prod_type (fun ω : Fin F.n × Fin F.m => if ω ∈ (parts z).event then F.p ω.1 ω.2 else 0)]
  change (∑ ω : Fin F.n × Fin F.m, if ω ∈ (parts z).event then Function.uncurry F.p ω else 0) = _
  rw [← sum_filter, filter_mem_eq_inter, univ_inter]
  rfl

/-- The homogeneous part is an ACTUAL finite cap test with unchanged
indices, physical coordinates, frames and separated times. Its cap level
has exactly the accepted logarithmic conditioning shift. -/
noncomputable def capPartData (F : FiniteCapData γ ρ a)
    (X : ∀ j, Fin F.n × Fin F.m → Parent j) (Y : ∀ j, Fin F.n × Fin F.m → Child j)
    (H : ι → ℝ) (parts : J → Part ρ (Function.uncurry F.p) X Y width H) (kept : Finset J)
    (hdisjoint : Pairwise (fun j k => Disjoint (parts j).event (parts k).event))
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (z : J) (hz : z ∈ kept) (hmass : 0 < (parts z).mass) :
    FiniteCapData γ ρ a :=
  conditionData F (capPartIndex F X Y H parts kept) (Fintype.equivFin (Option J) (some z)) hρ hρ1
    (by rwa [capPartIndex_mass F X Y H parts kept hdisjoint hz])

theorem capPartData_law (F : FiniteCapData γ ρ a)
    (X : ∀ j, Fin F.n × Fin F.m → Parent j) (Y : ∀ j, Fin F.n × Fin F.m → Child j)
    (H : ι → ℝ) (parts : J → Part ρ (Function.uncurry F.p) X Y width H) (kept : Finset J)
    (hdisjoint : Pairwise (fun j k => Disjoint (parts j).event (parts k).event))
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (z : J) (hz : z ∈ kept) (hmass : 0 < (parts z).mass) :
    Function.uncurry (capPartData F X Y H parts kept hdisjoint hρ hρ1 z hz hmass).p = (parts z).law := by
  change (fun ω : Fin F.n × Fin F.m => edgeRestr F.p (capPartIndex F X Y H parts kept)
    (Fintype.equivFin (Option J) (some z)) ω.1 ω.2) = (parts z).law
  funext ω
  change edgeRestr F.p (capPartIndex F X Y H parts kept)
      (Fintype.equivFin (Option J) (some z)) ω.1 ω.2 = _
  unfold edgeRestr
  rw [capPartIndex_mass F X Y H parts kept hdisjoint hz]
  simp only [capPartIndex, Equiv.apply_eq_iff_eq,
    finitePartTag_eq_some_iff (fun z => (parts z).event) kept hdisjoint, hz, true_and,
    Part.law, Function.uncurry]

theorem capPartData_level (F : FiniteCapData γ ρ a)
    (X : ∀ j, Fin F.n × Fin F.m → Parent j) (Y : ∀ j, Fin F.n × Fin F.m → Child j)
    (H : ι → ℝ) (parts : J → Part ρ (Function.uncurry F.p) X Y width H) (kept : Finset J)
    (hdisjoint : Pairwise (fun j k => Disjoint (parts j).event (parts k).event))
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (z : J) (hz : z ∈ kept) (hmass : 0 < (parts z).mass) :
    (capPartData F X Y H parts kept hdisjoint hρ hρ1 z hz hmass).h =
      F.h + Real.log (1 / (parts z).mass) / Real.log (1 / ρ) := by
  change F.h + Real.log (1 / edgeMass F.p (capPartIndex F X Y H parts kept)
      (Fintype.equivFin (Option J) (some z))) / Real.log (1 / ρ) = _
  rw [capPartIndex_mass F X Y H parts kept hdisjoint hz]

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
