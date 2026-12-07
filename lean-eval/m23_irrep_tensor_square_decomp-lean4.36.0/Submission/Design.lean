import Submission.BlockTable

namespace Submission.M23

abbrev Block := Fin 253

namespace Design

open BlockTable

abbrev tablePoint (a : Array Nat) (i : Block) : Block :=
  ⟨a[i.val]! % 253, Nat.mod_lt _ (by decide)⟩

def blockGeneratorA : Equiv.Perm Block where
  toFun := tablePoint mapA
  invFun := tablePoint mapAInv
  left_inv := by
    set_option maxHeartbeats 0 in
      set_option maxRecDepth 100000 in
        decide
  right_inv := by
    set_option maxHeartbeats 0 in
      set_option maxRecDepth 100000 in
        decide

def blockGeneratorB : Equiv.Perm Block where
  toFun := tablePoint mapB
  invFun := tablePoint mapBInv
  left_inv := by
    set_option maxHeartbeats 0 in
      set_option maxRecDepth 100000 in
        decide
  right_inv := by
    set_option maxHeartbeats 0 in
      set_option maxRecDepth 100000 in
        decide

abbrev maskAt (i : Block) : Nat := masks[i.val]!

theorem maskAt_injective : Function.Injective maskAt := by
  set_option maxHeartbeats 0 in
    set_option maxRecDepth 100000 in
      decide

abbrev Incident (i : Block) (x : Point) : Prop :=
  Nat.testBit (maskAt i) x.val = true

theorem blockGeneratorA_incidence (i : Block) (x : Point) :
    Incident (blockGeneratorA i) (generatorA x) ↔ Incident i x := by
  revert i x
  set_option maxHeartbeats 0 in
    set_option maxRecDepth 100000 in
      decide

theorem blockGeneratorB_incidence (i : Block) (x : Point) :
    Incident (blockGeneratorB i) (generatorB x) ↔ Incident i x := by
  revert i x
  set_option maxHeartbeats 0 in
    set_option maxRecDepth 100000 in
      decide

end Design

end Submission.M23
