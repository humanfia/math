-- Source in the supplied problem: Submission/Erdos197/Analysis/Combinatorics/ArithmeticProgression/ProgressionRestrictions.lean
import Mathlib
import Submission.Obl.E197__uniform_density_for_slices_and_anchors.Annulus.Analysis.Combinatorics.ArithmeticProgression.Enumeration
import Submission.Obl.E197__uniform_density_for_slices_and_anchors.Annulus.Analysis.Combinatorics.ArithmeticProgression.IndexOrder
import Submission.Obl.E197__uniform_density_for_slices_and_anchors.Annulus.Analysis.Order.Enumeration

namespace Submission.Obl.E197__uniform_density_for_slices_and_anchors.Annulus

open Submission.Obl.E197__uniform_density_for_slices_and_anchors.Annulus
namespace Erdos197

theorem hasMonotoneThreeTermAP_of_affine_reindex {enumeration restricted : ℕ → ℕ}
    {index : ℕ → ℕ} (hindex : StrictMono index) {offset step : ℕ} (hstep : 0 < step)
    (hvalue : ∀ position, enumeration (index position) = offset + step * restricted position)
    (hAP : HasMonotoneThreeTermAP restricted) : HasMonotoneThreeTermAP enumeration := by
  obtain ⟨first, middle, last, hfirst, hlast, hne, hsum⟩ := hAP
  refine ⟨index first, index middle, index last, hindex hfirst, hindex hlast, ?_, ?_⟩
  · rw [hvalue first, hvalue last]
    exact fun heq ↦ hne (Nat.eq_of_mul_eq_mul_left hstep (Nat.add_left_cancel heq))
  · rw [hvalue first, hvalue middle, hvalue last]
    calc
      offset + step * restricted first + (offset + step * restricted last) =
          offset + offset + step * (restricted first + restricted last) := by
        simp only [Nat.mul_add]
        ac_rfl
      _ = offset + offset + step * (restricted middle + restricted middle) := by rw [hsum]
      _ = offset + step * restricted middle + (offset + step * restricted middle) := by
        simp only [Nat.mul_add]
        ac_rfl

private theorem affine_injective {offset step : ℕ} (hstep : 0 < step) :
    Function.Injective (fun entry : ℕ ↦ offset + step * entry) :=
  fun _ _ heq ↦ Nat.eq_of_mul_eq_mul_left hstep (Nat.add_left_cancel heq)

theorem hasMonotoneThreeTermAP_of_affine_image_Ici_subset_range {enumeration : ℕ → ℕ}
    (henumeration : Function.Injective enumeration) {offset step start : ℕ} (hstep : 0 < step)
    (hsubset : (fun entry : ℕ ↦ offset + step * entry) '' Set.Ici start ⊆
      Set.range enumeration) : HasMonotoneThreeTermAP enumeration := by
  have hinfinite : (Set.Ici start).Infinite := Set.Ici_infinite start
  obtain ⟨restricted, index, hindex, hvalue⟩ :=
    exists_equiv_strictMono_reindex_of_image_subset_range henumeration
      (affine_injective hstep) hinfinite hsubset
  have hrange : Set.range (Subtype.val ∘ restricted) = Set.Ici start := by
    ext entry
    constructor
    · rintro ⟨position, rfl⟩
      exact (restricted position).property
    · intro hmem
      obtain ⟨position, hposition⟩ := restricted.surjective ⟨entry, hmem⟩
      exact ⟨position, congrArg Subtype.val hposition⟩
  exact hasMonotoneThreeTermAP_of_affine_reindex hindex hstep hvalue
    (hasMonotoneThreeTermAP_of_range_eq_Ici hrange)

theorem infinite_affine_preimage_range_of_not_hasMonotoneThreeTermAP {left right : ℕ → ℕ}
    (hright : Function.Injective right) (havoid : ¬ HasMonotoneThreeTermAP right)
    {offset step : ℕ} (hstep : 0 < step)
    (hcover : Set.range (fun entry : ℕ ↦ offset + step * entry) ⊆
      Set.range left ∪ Set.range right) :
    ((fun entry : ℕ ↦ offset + step * entry) ⁻¹' Set.range left).Infinite := by
  intro hfinite
  obtain ⟨bound, hbound⟩ := hfinite.bddAbove
  refine havoid (hasMonotoneThreeTermAP_of_affine_image_Ici_subset_range hright hstep
    (offset := offset) (start := bound + 1) ?_)
  rintro value ⟨entry, hentry, rfl⟩
  rcases hcover (Set.mem_range_self entry) with hleft | hrightMem
  · have hle : entry ≤ bound := hbound hleft
    exact (Nat.not_le_of_gt hentry hle).elim
  · exact hrightMem

theorem exists_equiv_affine_preimage_range_of_infinite {enumeration : ℕ → ℕ}
    (henumeration : Function.Injective enumeration) {offset step : ℕ} (hstep : 0 < step)
    (hinfinite : ((fun entry : ℕ ↦ offset + step * entry) ⁻¹' Set.range enumeration).Infinite)
    (havoid : ¬ HasMonotoneThreeTermAP enumeration) :
    ∃ restricted : ℕ ≃ ((fun entry : ℕ ↦ offset + step * entry) ⁻¹' Set.range enumeration),
      (¬ HasMonotoneThreeTermAP (Subtype.val ∘ restricted)) ∧
      ∃ index : ℕ → ℕ, StrictMono index ∧ ∀ position,
        enumeration (index position) = offset + step * (restricted position : ℕ) := by
  obtain ⟨restricted, index, hindex, hvalue⟩ :=
    exists_equiv_strictMono_reindex_of_image_subset_range henumeration
      (affine_injective hstep) hinfinite (by
      rintro _ ⟨_, hmem, rfl⟩
      exact hmem)
  exact ⟨restricted, fun hAP ↦ havoid (hasMonotoneThreeTermAP_of_affine_reindex hindex hstep
    hvalue hAP), index, hindex, hvalue⟩

theorem IsEnumerationPartition.exists_affine_reindex {enumeration : Bool → ℕ → ℕ}
    (hpartition : IsEnumerationPartition enumeration)
    (havoid : ∀ colour, ¬ HasMonotoneThreeTermAP (enumeration colour))
    {offset modulus : ℕ} (hmodulus : 0 < modulus) :
    ∃ restricted index : Bool → ℕ → ℕ,
      IsEnumerationPartition restricted ∧
      (∀ colour, ¬ HasMonotoneThreeTermAP (restricted colour)) ∧
      (∀ colour, Set.range (restricted colour) =
        ((fun entry : ℕ ↦ offset + modulus * entry) ⁻¹' Set.range (enumeration colour)) ∩
          Set.Ioi 0) ∧
      ∀ colour, StrictMono (index colour) ∧ ∀ position,
        enumeration colour (index colour position) =
          offset + modulus * restricted colour position := by
  obtain ⟨hinjective, hdisjoint, hcover⟩ := hpartition
  let transform := fun entry : ℕ ↦ offset + modulus * entry
  let target := fun colour ↦ (transform ⁻¹' Set.range (enumeration colour)) ∩ Set.Ioi 0
  have hshiftCover : Set.range (fun entry : ℕ ↦ offset + modulus + modulus * entry) ⊆
      Set.range (enumeration false) ∪ Set.range (enumeration true) := by
    rintro _ ⟨entry, rfl⟩
    rw [hcover]
    change 0 < offset + modulus + modulus * entry
    omega
  have hinfinite (colour : Bool) : (target colour).Infinite := by
    have hcoverColour : Set.range (fun entry : ℕ ↦ offset + modulus + modulus * entry) ⊆
        Set.range (enumeration colour) ∪ Set.range (enumeration (!colour)) := by
      cases colour
      · exact hshiftCover
      · simpa only [Bool.not_true, Set.union_comm] using hshiftCover
    have hshift := infinite_affine_preimage_range_of_not_hasMonotoneThreeTermAP
      (hinjective (!colour)) (havoid (!colour)) hmodulus hcoverColour
    have hsucc : Function.Injective Nat.succ := fun _ _ heq ↦ Nat.succ.inj heq
    refine Set.infinite_of_injOn_mapsTo hsucc.injOn ?_ hshift
    intro entry hentry
    refine ⟨?_, Nat.succ_pos entry⟩
    change offset + modulus * entry.succ ∈ Set.range (enumeration colour)
    rw [Nat.mul_succ, Nat.add_comm (modulus * entry) modulus, ← Nat.add_assoc]
    exact hentry
  have hexists (colour : Bool) :
      ∃ restricted : ℕ ≃ target colour, ∃ index : ℕ → ℕ, StrictMono index ∧
        ∀ position, enumeration colour (index position) = transform (restricted position) := by
    refine exists_equiv_strictMono_reindex_of_image_subset_range (hinjective colour)
      (affine_injective hmodulus) (hinfinite colour) ?_
    rintro _ ⟨entry, hentry, rfl⟩
    exact hentry.1
  choose restricted index hspec using hexists
  let divided (colour : Bool) (position : ℕ) : ℕ := restricted colour position
  have hrange (colour : Bool) : Set.range (divided colour) = target colour := by
    ext entry
    constructor
    · rintro ⟨position, rfl⟩
      exact (restricted colour position).property
    · intro hentry
      obtain ⟨position, hposition⟩ := (restricted colour).surjective ⟨entry, hentry⟩
      exact ⟨position, congrArg Subtype.val hposition⟩
  refine ⟨divided, index, ⟨?_, ?_, ?_⟩, ?_, hrange, hspec⟩
  · intro colour first last heq
    exact (restricted colour).injective (Subtype.ext heq)
  · rw [hrange false, hrange true]
    apply Set.disjoint_left.mpr
    intro entry hfalse htrue
    exact Set.disjoint_left.mp hdisjoint hfalse.1 htrue.1
  · rw [hrange false, hrange true]
    ext entry
    change (entry ∈ target false ∨ entry ∈ target true) ↔ 0 < entry
    constructor
    · rintro (hfalse | htrue)
      · exact hfalse.2
      · exact htrue.2
    · intro hpos
      have hmem : transform entry ∈ Set.range (enumeration false) ∪
          Set.range (enumeration true) := by
        rw [hcover]
        exact Nat.lt_of_lt_of_le (Nat.mul_pos hmodulus hpos) (Nat.le_add_left _ _)
      rcases hmem with hfalse | htrue
      · exact Or.inl ⟨hfalse, hpos⟩
      · exact Or.inr ⟨htrue, hpos⟩
  · intro colour hAP
    exact havoid colour (hasMonotoneThreeTermAP_of_affine_reindex (hspec colour).1
      hmodulus (hspec colour).2 hAP)

end Erdos197

end Submission.Obl.E197__uniform_density_for_slices_and_anchors.Annulus
