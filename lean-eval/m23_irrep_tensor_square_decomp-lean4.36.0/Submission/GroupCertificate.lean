import Submission.M23
import Submission.BlockData

namespace Submission.M23

open MulAction

/-! A small kernel-checked certificate for the permutation group used in `M23`.
The 253 blocks below are computed as the orbit of one heptad.  Indexing the
blocks by `Fin 253` keeps all finite checks small: none of the proofs enumerate
the ten million group elements. -/

abbrev pointOfNat (n : Nat) : Point := ⟨n % 23, Nat.mod_lt _ (by decide)⟩

abbrev blockOfList (l : List Nat) : Finset Point :=
  l.toFinset.image pointOfNat

def blockList : List (Finset Point) :=
  BlockData.blocks.map blockOfList

theorem blockList_length : blockList.length = 253 := by
  set_option maxRecDepth 100000 in
    decide

def blockAt (i : Fin 253) : Finset Point :=
  blockList.get (Fin.cast blockList_length.symm i)

def blockSet : Finset (Finset Point) :=
  Finset.univ.image blockAt

def mapBlock (p : Equiv.Perm Point) (B : Finset Point) : Finset Point :=
  B.image p

@[simp] theorem mapBlock_one (B : Finset Point) : mapBlock 1 B = B := by
  simp [mapBlock]

theorem mapBlock_mul (p q : Equiv.Perm Point) (B : Finset Point) :
    mapBlock (p * q) B = mapBlock p (mapBlock q B) := by
  ext x
  simp [mapBlock, Equiv.Perm.coe_mul]

@[simp] theorem mapBlock_inv_mapBlock (p : Equiv.Perm Point) (B : Finset Point) :
    mapBlock p⁻¹ (mapBlock p B) = B := by
  rw [← mapBlock_mul]
  simp

def PreservesBlocks (p : Equiv.Perm Point) : Prop :=
  (∀ B ∈ blockSet, mapBlock p B ∈ blockSet) ∧
    ∀ B ∈ blockSet, mapBlock p⁻¹ B ∈ blockSet

def blockAutomorphisms : Subgroup (Equiv.Perm Point) where
  carrier := {p | PreservesBlocks p}
  one_mem' := by
    constructor <;> intro B hB
    · simpa only [mapBlock_one]
    · simpa only [inv_one, mapBlock_one]
  mul_mem' := by
    rintro p q ⟨hp, hp'⟩ ⟨hq, hq'⟩
    constructor
    · intro B hB
      rw [mapBlock_mul]
      exact hp _ (hq B hB)
    · intro B hB
      rw [mul_inv_rev, mapBlock_mul]
      exact hq' _ (hp' B hB)
  inv_mem' := by
    rintro p ⟨hp, hp'⟩
    constructor
    · simpa using hp'
    · simpa only [inv_inv] using hp

theorem generatorA_maps_blocks (i : Fin 253) :
    mapBlock generatorA (blockAt i) ∈ blockSet := by
  set_option maxHeartbeats 10000000 in
    set_option maxRecDepth 100000 in
      revert i
      decide

theorem generatorA_inv_maps_blocks (i : Fin 253) :
    mapBlock generatorA⁻¹ (blockAt i) ∈ blockSet := by
  set_option maxHeartbeats 10000000 in
    set_option maxRecDepth 100000 in
      revert i
      decide

theorem generatorB_maps_blocks (i : Fin 253) :
    mapBlock generatorB (blockAt i) ∈ blockSet := by
  set_option maxHeartbeats 10000000 in
    set_option maxRecDepth 100000 in
      revert i
      decide

theorem generatorB_inv_maps_blocks (i : Fin 253) :
    mapBlock generatorB⁻¹ (blockAt i) ∈ blockSet := by
  set_option maxHeartbeats 10000000 in
    set_option maxRecDepth 100000 in
      revert i
      decide

theorem generatorA_mem_blockAutomorphisms : generatorA ∈ blockAutomorphisms := by
  constructor <;> intro B hB
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hB
    exact generatorA_maps_blocks i
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hB
    exact generatorA_inv_maps_blocks i

theorem generatorB_mem_blockAutomorphisms : generatorB ∈ blockAutomorphisms := by
  constructor <;> intro B hB
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hB
    exact generatorB_maps_blocks i
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hB
    exact generatorB_inv_maps_blocks i

theorem group_le_blockAutomorphisms : group ≤ blockAutomorphisms := by
  rw [group, Subgroup.closure_le]
  rintro p (rfl | rfl)
  · exact generatorA_mem_blockAutomorphisms
  · exact generatorB_mem_blockAutomorphisms

end Submission.M23
