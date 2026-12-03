-- Source in the supplied problem: Submission/Erdos197/Analysis/Combinatorics/ArithmeticProgression/Anchors.lean
import Mathlib
import Submission.Obl.E197__uniform_density_for_slices_and_anchors.Annulus.Analysis.Combinatorics.ArithmeticProgression.Enumeration
import Submission.Obl.E197__uniform_density_for_slices_and_anchors.Annulus.Analysis.Combinatorics.ArithmeticProgression.IndexOrder
import Submission.Obl.E197__uniform_density_for_slices_and_anchors.Annulus.Analysis.Combinatorics.ArithmeticProgression.ProgressionRestrictions

namespace Submission.Obl.E197__uniform_density_for_slices_and_anchors.Annulus

open Submission.Obl.E197__uniform_density_for_slices_and_anchors.Annulus
namespace Erdos197

private theorem exists_adjacent_mem_compl_of_adjacent {colour : Set ℕ} (enumerate : ℕ ≃ colour)
    (havoid : ¬ HasMonotoneThreeTermAP (Subtype.val ∘ enumerate)) {anchor : ℕ}
    (hfirst : anchor ∈ colour) (hsecond : anchor + 1 ∈ colour) :
    ∃ value, value ∉ colour ∧ value + 1 ∉ colour := by
  classical
  let value : ℕ → ℕ := Subtype.val ∘ enumerate
  have hinjective : Function.Injective value := Subtype.val_injective.comp enumerate.injective
  have hposition {entry : ℕ} (hentry : entry ∈ colour) : ∃ index, value index = entry := by
    obtain ⟨index, hindex⟩ := enumerate.surjective ⟨entry, hentry⟩
    exact ⟨index, congrArg Subtype.val hindex⟩
  obtain ⟨first, hfirstValue⟩ := hposition hfirst
  obtain ⟨second, hsecondValue⟩ := hposition hsecond
  let cutoff := max first second
  let maximum := (Finset.range (cutoff + 1)).sup value
  have hbound {index : ℕ} (hindex : index ≤ cutoff) : value index ≤ maximum :=
    Finset.le_sup (Finset.mem_range_succ_iff.mpr hindex)
  have hlarge : ∃ index, maximum < value index := by
    by_cases hexists : ∃ index, maximum < value index
    · exact hexists
    · have hvalues : ∀ index, value index < maximum + 1 := fun index ↦
        Nat.lt_succ_of_le (Nat.le_of_not_lt (fun hlt ↦ hexists ⟨index, hlt⟩))
      exact ((not_injective_infinite_finite (fun index : ℕ ↦
        (⟨value index, hvalues index⟩ : Fin (maximum + 1))))
        (fun _ _ heq ↦ hinjective (congrArg Fin.val heq))).elim
  let middle := Nat.find hlarge
  have hmiddle : maximum < value middle := Nat.find_spec hlarge
  have hcutoff : cutoff < middle := Nat.lt_of_not_ge fun hle ↦
    (Nat.not_lt_of_ge (hbound hle)) hmiddle
  have hreflect (index : ℕ) (hindex : index ≤ cutoff) :
      value middle + (value middle - value index) ∉ colour := by
    intro hmem
    have hsmaller := Nat.lt_of_le_of_lt (hbound hindex) hmiddle
    obtain ⟨last, hlast⟩ := hposition hmem
    have hlastValue : value middle < value last := by omega
    have hne : middle ≠ last := fun heq ↦ (Nat.lt_irrefl _) (heq ▸ hlastValue)
    have hprogression : value index + value last = value middle + value middle := by omega
    have hbefore := lt_index_of_progression_of_not_hasMonotoneThreeTermAP havoid hinjective
      (Nat.lt_of_le_of_lt hindex hcutoff) hne hprogression
    exact Nat.find_min hlarge hbefore (Nat.lt_trans hmiddle hlastValue)
  have hfirstIndex : first ≤ cutoff := Nat.le_max_left _ _
  have hsecondIndex : second ≤ cutoff := Nat.le_max_right _ _
  have hfirstReflected := hreflect first hfirstIndex
  have hsecondReflected := hreflect second hsecondIndex
  have hconsecutive : value middle + (value middle - value first) =
      value middle + (value middle - value second) + 1 := by
    have hsecondBound := Nat.lt_of_le_of_lt (hbound hsecondIndex) hmiddle
    omega
  exact ⟨_, hsecondReflected, hconsecutive ▸ hfirstReflected⟩

private theorem hasMonotoneThreeTermAP_of_alternating {left right : Set ℕ}
    (hcomplement : IsCompl left right) (enumerate : ℕ ≃ left) (hzero : 0 ∈ left)
    (hleft : ¬ ∃ value, value ∈ left ∧ value + 1 ∈ left)
    (hright : ¬ ∃ value, value ∈ right ∧ value + 1 ∈ right) :
    HasMonotoneThreeTermAP (Subtype.val ∘ enumerate) := by
  have hrightCompl : right = leftᶜ := hcomplement.symm.eq_compl
  have hleftCompl : left = rightᶜ := hcomplement.eq_compl
  have hparity (half : ℕ) : 2 * half ∈ left ∧ 2 * half + 1 ∈ right := by
    induction half with
    | zero =>
      refine ⟨hzero, ?_⟩
      rw [hrightCompl]
      exact fun hmem ↦ hleft ⟨0, hzero, hmem⟩
    | succ half ih =>
      have hnext : 2 * half + 1 + 1 ∈ left := by
        rw [hleftCompl]
        exact fun hmem ↦ hright ⟨_, ih.2, hmem⟩
      have heven : 2 * (half + 1) ∈ left := by
        convert hnext using 1
      refine ⟨heven, ?_⟩
      rw [hrightCompl]
      exact fun hmem ↦ hleft ⟨_, heven, hmem⟩
  let value : ℕ → ℕ := Subtype.val ∘ enumerate
  let halved := fun index ↦ value index / 2
  have hrange : Set.range halved = Set.Ici 0 := by
    ext half
    refine ⟨fun _ ↦ Nat.zero_le _, fun _ ↦ ?_⟩
    obtain ⟨index, hindex⟩ := enumerate.surjective ⟨2 * half, (hparity half).1⟩
    have hvalue : value index = 2 * half := congrArg Subtype.val hindex
    exact ⟨index, by dsimp only [halved]; omega⟩
  have heven (index : ℕ) : value index = 2 * halved index := by
    have hmem : value index ∈ left := (enumerate index).property
    by_cases heq : value index = 2 * halved index
    · exact heq
    · have hodd : value index = 2 * halved index + 1 := by
        dsimp only [halved] at *
        omega
      have hnot : 2 * halved index + 1 ∉ left := by
        have hrightMem := (hparity (halved index)).2
        rwa [hrightCompl] at hrightMem
      exact (hnot (hodd ▸ hmem)).elim
  obtain ⟨first, middle, last, hfirst, hlast, hne, hmidpoint⟩ :=
    hasMonotoneThreeTermAP_of_range_eq_Ici hrange
  refine ⟨first, middle, last, hfirst, hlast, ?_, ?_⟩
  · change value first ≠ value last
    rw [heven first, heven last]
    omega
  · change value first + value last = value middle + value middle
    rw [heven first, heven middle, heven last]
    omega

theorem exists_adjacent_mem_of_isCompl_of_not_hasMonotoneThreeTermAP
    {left right : Set ℕ} (hcomplement : IsCompl left right)
    (enumerateLeft : ℕ ≃ left) (enumerateRight : ℕ ≃ right)
    (hleft : ¬ HasMonotoneThreeTermAP (Subtype.val ∘ enumerateLeft))
    (hright : ¬ HasMonotoneThreeTermAP (Subtype.val ∘ enumerateRight)) :
    (∃ value, value ∈ left ∧ value + 1 ∈ left) ∧
      (∃ value, value ∈ right ∧ value + 1 ∈ right) := by
  classical
  have hrightCompl : right = leftᶜ := hcomplement.symm.eq_compl
  have hleftCompl : left = rightᶜ := hcomplement.eq_compl
  by_cases hleftPair : ∃ value, value ∈ left ∧ value + 1 ∈ left
  · obtain ⟨anchor, hfirst, hsecond⟩ := hleftPair
    refine ⟨⟨anchor, hfirst, hsecond⟩, ?_⟩
    rw [hrightCompl]
    exact exists_adjacent_mem_compl_of_adjacent enumerateLeft hleft hfirst hsecond
  by_cases hrightPair : ∃ value, value ∈ right ∧ value + 1 ∈ right
  · obtain ⟨anchor, hfirst, hsecond⟩ := hrightPair
    refine ⟨?_, ⟨anchor, hfirst, hsecond⟩⟩
    rw [hleftCompl]
    exact exists_adjacent_mem_compl_of_adjacent enumerateRight hright hfirst hsecond
  by_cases hzero : 0 ∈ left
  · exact (hleft (hasMonotoneThreeTermAP_of_alternating hcomplement enumerateLeft hzero
      hleftPair hrightPair)).elim
  · have hzeroRight : 0 ∈ right := hrightCompl.symm ▸ hzero
    exact (hright (hasMonotoneThreeTermAP_of_alternating hcomplement.symm enumerateRight hzeroRight
      hrightPair hleftPair)).elim

theorem exists_adjacent_mem_affine_of_disjoint_of_not_hasMonotoneThreeTermAP
    {left right : ℕ → ℕ} (hleft : Function.Injective left) (hright : Function.Injective right)
    (hdisjoint : Disjoint (Set.range left) (Set.range right))
    (havoidLeft : ¬ HasMonotoneThreeTermAP left) (havoidRight : ¬ HasMonotoneThreeTermAP right)
    {offset step : ℕ} (hstep : 0 < step)
    (hcover : Set.range (fun entry : ℕ ↦ offset + step * entry) ⊆
      Set.range left ∪ Set.range right) :
    (∃ anchor, offset + step * anchor ∈ Set.range left ∧
      offset + step * (anchor + 1) ∈ Set.range left) ∧
    (∃ anchor, offset + step * anchor ∈ Set.range right ∧
      offset + step * (anchor + 1) ∈ Set.range right) := by
  let transform := fun entry : ℕ ↦ offset + step * entry
  have hinfiniteLeft : (transform ⁻¹' Set.range left).Infinite :=
    infinite_affine_preimage_range_of_not_hasMonotoneThreeTermAP hright havoidRight hstep hcover
  have hinfiniteRight : (transform ⁻¹' Set.range right).Infinite :=
    infinite_affine_preimage_range_of_not_hasMonotoneThreeTermAP hleft havoidLeft hstep
      (by rwa [Set.union_comm])
  obtain ⟨restrictLeft, hrestrictLeft, _⟩ :=
    exists_equiv_affine_preimage_range_of_infinite hleft hstep hinfiniteLeft havoidLeft
  obtain ⟨restrictRight, hrestrictRight, _⟩ :=
    exists_equiv_affine_preimage_range_of_infinite hright hstep hinfiniteRight havoidRight
  have hcomplement : IsCompl (transform ⁻¹' Set.range left) (transform ⁻¹' Set.range right) := by
    refine ⟨hdisjoint.preimage transform, ?_⟩
    rw [codisjoint_iff]
    exact Set.eq_univ_of_forall fun entry ↦ hcover (Set.mem_range_self (f := transform) entry)
  exact exists_adjacent_mem_of_isCompl_of_not_hasMonotoneThreeTermAP hcomplement restrictLeft
    restrictRight hrestrictLeft hrestrictRight

end Erdos197

end Submission.Obl.E197__uniform_density_for_slices_and_anchors.Annulus
