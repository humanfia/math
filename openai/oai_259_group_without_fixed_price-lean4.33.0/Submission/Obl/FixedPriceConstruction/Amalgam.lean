import Mathlib.GroupTheory.PushoutI
import Mathlib.GroupTheory.Finiteness
import Mathlib.SetTheory.Cardinal.Free
import Submission.Obl.FixedPriceConstruction.NormalForm

set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.FixedPriceConstruction

open Monoid

variable {A : Type*} [Group A]

/-- The two factors of the centralizer extension. -/
def Factor (J : Subgroup A) : Bool → Type _
  | false => A
  | true => J × Multiplicative ℤ

scoped instance factorGroup (J : Subgroup A) : (i : Bool) → Group (Factor J i)
  | false => inferInstanceAs (Group A)
  | true => inferInstanceAs (Group (J × Multiplicative ℤ))

/-- The two inclusions of the amalgamating subgroup. -/
def factorMap (J : Subgroup A) : (i : Bool) → J →* Factor J i
  | false => J.subtype
  | true => MonoidHom.inl J (Multiplicative ℤ)

theorem factorMap_injective (J : Subgroup A) (i : Bool) :
    Function.Injective (factorMap J i) := by
  cases i
  · exact Subtype.val_injective
  · intro x y h
    exact congrArg Prod.fst h

/-- The amalgam `A *_J (J × ℤ)`. -/
abbrev Amalgam (J : Subgroup A) := PushoutI (factorMap J)

def iota (J : Subgroup A) : A →* Amalgam J := PushoutI.of (φ := factorMap J) false

def rightInclusion (J : Subgroup A) : J × Multiplicative ℤ →* Amalgam J :=
  PushoutI.of (φ := factorMap J) true

def stableLetter (J : Subgroup A) : Amalgam J :=
  rightInclusion J (1, Multiplicative.ofAdd 1)

def leftFactor (J : Subgroup A) : Subgroup (Amalgam J) := (iota J).range

def edgeGroup (J : Subgroup A) : Subgroup (Amalgam J) := J.map (iota J)

def rightFactor (J : Subgroup A) : Subgroup (Amalgam J) := (rightInclusion J).range

theorem iota_injective (J : Subgroup A) : Function.Injective (iota J) :=
  PushoutI.of_injective (factorMap_injective J) false

theorem rightInclusion_injective (J : Subgroup A) :
    Function.Injective (rightInclusion J) :=
  PushoutI.of_injective (factorMap_injective J) true

theorem iota_subtype (J : Subgroup A) (j : J) :
    iota J (j : A) = PushoutI.base (factorMap J) j :=
  PushoutI.of_apply_eq_base (factorMap J) false j

theorem rightInclusion_pair_one (J : Subgroup A) (j : J) :
    rightInclusion J (j, 1) = iota J (j : A) := by
  rw [iota_subtype]
  exact PushoutI.of_apply_eq_base (factorMap J) true j

theorem edgeGroup_eq_base_range (J : Subgroup A) :
    edgeGroup J = (PushoutI.base (factorMap J)).range := by
  change J.map (iota J) = _
  rw [← PushoutI.of_comp_eq_base false]
  simpa only [Subgroup.range_subtype, iota, factorMap] using
    (MonoidHom.range_comp (iota J) J.subtype).symm

theorem factor_intersection (J : Subgroup A) :
    leftFactor J ⊓ rightFactor J = edgeGroup J := by
  rw [edgeGroup_eq_base_range]
  exact PushoutI.inf_of_range_eq_base_range (factorMap_injective J) Bool.false_ne_true

theorem stableLetter_commute (J : Subgroup A) (j : J) :
    Commute (stableLetter J) (iota J (j : A)) := by
  rw [← rightInclusion_pair_one]
  exact (show Commute ((1, Multiplicative.ofAdd 1) : J × Multiplicative ℤ)
      (j, 1) from by simp [Commute, SemiconjBy, Prod.mul_def]).map (rightInclusion J)

theorem stableLetter_zpow (J : Subgroup A) (n : ℤ) :
    stableLetter J ^ n = rightInclusion J (1, Multiplicative.ofAdd n) := by
  rw [stableLetter, ← map_zpow]
  congr 1
  ext <;> simp

theorem rightFactor_eq_closure (J : Subgroup A) :
    rightFactor J = Subgroup.closure (Set.insert (stableLetter J) (edgeGroup J : Set _)) := by
  apply le_antisymm
  · rintro _ ⟨⟨j, z⟩, rfl⟩
    have hj : iota J (j : A) ∈
        Subgroup.closure (Set.insert (stableLetter J) (edgeGroup J : Set _)) :=
      Subgroup.subset_closure (Set.mem_insert_of_mem _ ⟨j, j.property, rfl⟩)
    have ht := Subgroup.zpow_mem
      (Subgroup.closure (Set.insert (stableLetter J) (edgeGroup J : Set _)))
      (Subgroup.subset_closure (Set.mem_insert _ _)) (Multiplicative.toAdd z)
    rw [stableLetter_zpow] at ht
    have hmul := Subgroup.mul_mem _ hj ht
    simpa only [← rightInclusion_pair_one, ← map_mul, Prod.mk_mul_mk, mul_one, one_mul,
      ofAdd_toAdd] using hmul
  · apply (Subgroup.closure_le _).mpr
    intro x hx
    rcases hx with rfl | hx
    · exact ⟨_, rfl⟩
    · obtain ⟨a, ha, rfl⟩ := hx
      exact ⟨(⟨a, ha⟩, 1), rightInclusion_pair_one J ⟨a, ha⟩⟩

theorem factors_generate (J : Subgroup A) :
    Subgroup.closure ((leftFactor J : Set (Amalgam J)) ∪
      (rightFactor J : Set (Amalgam J))) = ⊤ := by
  apply top_unique
  intro x hx
  clear hx
  induction x using PushoutI.induction_on with
  | of i g =>
    cases i
    · exact Subgroup.subset_closure (Or.inl ⟨g, rfl⟩)
    · exact Subgroup.subset_closure (Or.inr ⟨g, rfl⟩)
  | base j =>
    rw [← iota_subtype]
    exact Subgroup.subset_closure (Or.inl ⟨_, rfl⟩)
  | mul x y hx hy => exact Subgroup.mul_mem _ hx hy

theorem amalgam_fg (J : Subgroup A) [Group.FG A] : Group.FG (Amalgam J) := by
  classical
  obtain ⟨s, hs, hfin⟩ := Group.fg_iff.mp ‹Group.FG A›
  apply Group.fg_iff.mpr
  refine ⟨Set.insert (stableLetter J) ((iota J) '' s), ?_, (hfin.image _).insert _⟩
  let C := Subgroup.closure (Set.insert (stableLetter J) ((iota J) '' s))
  have hA : leftFactor J ≤ C := by
    change (iota J).range ≤ C
    rw [MonoidHom.range_eq_map, ← hs, MonoidHom.map_closure]
    exact Subgroup.closure_mono (Set.subset_insert _ _)
  have ht : stableLetter J ∈ C := Subgroup.subset_closure (Set.mem_insert _ _)
  have hB : rightFactor J ≤ C := by
    rw [rightFactor_eq_closure]
    apply (Subgroup.closure_le _).mpr
    rintro x (rfl | hx)
    · exact ht
    · apply hA
      obtain ⟨a, ha, rfl⟩ := hx
      exact ⟨a, rfl⟩
  apply top_unique
  rw [← factors_generate J]
  exact (Subgroup.closure_le _).mpr (Set.union_subset hA hB)

theorem countable_of_group_fg (K : Type*) [Group K] [Group.FG K] : Countable K := by
  obtain ⟨s, hs, f, hf⟩ := Group.fg_iff_exists_freeGroup_hom_surjective.mp ‹Group.FG K›
  letI : Countable s := hs.countable.to_subtype
  exact hf.countable

scoped instance amalgamCountable (J : Subgroup A) [Group.FG A] : Countable (Amalgam J) := by
  letI := amalgam_fg J
  exact countable_of_group_fg _

end Submission.Obl.FixedPriceConstruction
