module

public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Basic.Countable.Defs
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Nat.Pairing
public import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Basic.Countable.Defs
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Logic.Encodable.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Topology.Algebra.Group.ZPow
import Mathlib.Topology.Algebra.Order.Field

/-! Adapted from the supplied file `Submission/Erdos197/Topology/Algebra/CountableCharacterGroup.lean`. -/

public section

namespace Submission.Obl.E197__full_extension_of_dyadic_samples.Limit

open _root_.Filter
open Filter Set
open scoped Topology

namespace Erdos197

abbrev PhaseProduct := ℕ → AddCircle (1 : ℝ)

@[expose]
def phaseCharacter (character : ℕ →₀ ℤ) (phase : PhaseProduct) : AddCircle (1 : ℝ) :=
  character.sum (fun coordinate coefficient ↦ coefficient • phase coordinate)

theorem continuous_phaseCharacter (character : ℕ →₀ ℤ) :
    Continuous (phaseCharacter character) := by
  unfold phaseCharacter Finsupp.sum
  exact continuous_finsetSum _ fun coordinate _ ↦
    (continuous_zsmul (character coordinate)).comp (continuous_apply coordinate)

theorem phaseCharacter_add (first last : ℕ →₀ ℤ) (phase : PhaseProduct) :
    phaseCharacter (first + last) phase = phaseCharacter first phase + phaseCharacter last phase :=
  Finsupp.sum_add_index' (h := fun index (coefficient : ℤ) ↦ coefficient • phase index)
    (fun _ ↦ zero_zsmul _) (fun _ _ _ ↦ add_zsmul _ _ _)

theorem phaseCharacter_nsmul_left (order : ℕ) (character : ℕ →₀ ℤ) (point : PhaseProduct) :
    phaseCharacter (order • character) point = order • phaseCharacter character point :=
  map_nsmul (AddMonoidHom.mk' (fun coeff ↦ phaseCharacter coeff point)
    fun first last ↦ phaseCharacter_add first last point) order character

theorem phaseCharacter_neg (character : ℕ →₀ ℤ) (phase : PhaseProduct) :
    phaseCharacter (-character) phase = -phaseCharacter character phase := by
  have hadd := phaseCharacter_add (-character) character phase
  apply eq_neg_of_add_eq_zero_left
  rw [← hadd, neg_add_cancel]
  simp [phaseCharacter]

theorem phaseCharacter_single (coordinate : ℕ) (coefficient : ℤ) (phase : PhaseProduct) :
    phaseCharacter (Finsupp.single coordinate coefficient) phase = coefficient • phase coordinate :=
  Finsupp.sum_single_index (h := fun index (weight : ℤ) ↦ weight • phase index) (zero_zsmul _)

theorem phaseCharacter_zsmul (character : ℕ →₀ ℤ) (entry : ℤ) (frequency : PhaseProduct) :
    phaseCharacter character (entry • frequency) = entry • phaseCharacter character frequency := by
  simp only [phaseCharacter, Finsupp.sum, Finset.smul_sum, Pi.smul_apply]
  exact Finset.sum_congr rfl fun coordinate _ ↦ smul_comm (character coordinate) entry _

@[expose]
def projectPhase (coordinate : ℕ → ℕ) (phase : PhaseProduct) : PhaseProduct :=
  fun index ↦ phase (coordinate index)

theorem phaseCharacter_mapDomain (coordinate : ℕ → ℕ) (character : ℕ →₀ ℤ)
    (phase : PhaseProduct) :
    phaseCharacter (character.mapDomain coordinate) phase =
      phaseCharacter character (projectPhase coordinate phase) := by
  exact Finsupp.sum_mapDomain_index (h := fun index (coefficient : ℤ) ↦ coefficient • phase index)
    (fun index ↦ zero_zsmul (phase index))
    (fun index first second ↦ add_zsmul (phase index) first second)

@[expose]
def phaseRelations (group : Set PhaseProduct) : Set (ℕ →₀ ℤ) :=
  {character | ∀ phase ∈ group, phaseCharacter character phase = 0}

theorem not_mem_phaseRelations_iff {group : Set PhaseProduct} {character : ℕ →₀ ℤ} :
    character ∉ phaseRelations group ↔ ∃ phase ∈ group, phaseCharacter character phase ≠ 0 := by
  classical
  change (¬ ∀ phase ∈ group, phaseCharacter character phase = 0) ↔ _
  push Not
  rfl

theorem mapDomain_mem_phaseRelations_iff {source target : Set PhaseProduct} {coordinate : ℕ → ℕ}
    (himage : projectPhase coordinate '' source = target) (character : ℕ →₀ ℤ) :
    character.mapDomain coordinate ∈ phaseRelations source ↔ character ∈ phaseRelations target := by
  subst target
  constructor
  · rintro hrel _ ⟨phase, hphase, rfl⟩
    rw [← phaseCharacter_mapDomain]
    exact hrel phase hphase
  · intro hrel phase hphase
    rw [phaseCharacter_mapDomain]
    exact hrel _ (mem_image_of_mem _ hphase)

@[expose]
def HasPhaseRateDichotomy (scale : ℕ → ℝ) (frequency : ℕ → PhaseProduct) : Prop :=
  ∀ character : ℕ →₀ ℤ,
    let rate := fun index ↦ scale index * ‖phaseCharacter character (frequency index)‖
    Tendsto rate atTop (𝓝 0) ∨ Tendsto rate atTop atTop

@[expose]
def HasPhaseRates (scale : ℕ → ℝ) (frequency : ℕ → PhaseProduct)
    (relations : Set (ℕ →₀ ℤ)) : Prop :=
  ∀ character : ℕ →₀ ℤ,
    let rate := fun index ↦ scale index * ‖phaseCharacter character (frequency index)‖
    (character ∈ relations → Tendsto rate atTop (𝓝 0)) ∧
      (character ∉ relations → Tendsto rate atTop atTop)

theorem HasPhaseRates.comp_tendsto_atTop {scale : ℕ → ℝ} {frequency : ℕ → PhaseProduct}
    {relations : Set (ℕ →₀ ℤ)} (hrates : HasPhaseRates scale frequency relations)
    {subsequence : ℕ → ℕ} (hsubsequence : Tendsto subsequence atTop atTop) :
    HasPhaseRates (scale ∘ subsequence) (frequency ∘ subsequence) relations := by
  intro character
  exact ⟨fun hrel ↦ ((hrates character).1 hrel).comp hsubsequence,
    fun hrel ↦ ((hrates character).2 hrel).comp hsubsequence⟩

theorem HasPhaseRates.relations_eq {scale : ℕ → ℝ} {frequency : ℕ → PhaseProduct}
    {relations other : Set (ℕ →₀ ℤ)} (hrates : HasPhaseRates scale frequency relations)
    (hother : HasPhaseRates scale frequency other) : relations = other := by
  classical
  ext character
  constructor
  · intro hrel
    by_contra hnonrel
    exact not_tendsto_nhds_of_tendsto_atTop ((hother character).2 hnonrel) 0
      ((hrates character).1 hrel)
  · intro hrel
    by_contra hnonrel
    exact not_tendsto_nhds_of_tendsto_atTop ((hrates character).2 hnonrel) 0
      ((hother character).1 hrel)

theorem HasPhaseRates.projectPhase {scale : ℕ → ℝ} {frequency : ℕ → PhaseProduct}
    {relations : Set (ℕ →₀ ℤ)} (hrates : HasPhaseRates scale frequency relations)
    (coordinate : ℕ → ℕ) :
    HasPhaseRates scale (fun sample ↦ projectPhase coordinate (frequency sample))
      (Finsupp.mapDomain coordinate ⁻¹' relations) := by
  intro character
  simpa only [mem_preimage, phaseCharacter_mapDomain] using hrates (character.mapDomain coordinate)

end Erdos197

end Submission.Obl.E197__full_extension_of_dyadic_samples.Limit
