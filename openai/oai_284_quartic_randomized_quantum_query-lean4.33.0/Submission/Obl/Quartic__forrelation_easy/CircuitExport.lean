import Submission.Lib.BooleanCircuit

set_option autoImplicit false

namespace Submission.Obl.Quartic__forrelation_easy

open Submission.Lib.BooleanCircuit
namespace Circuit

open Submission.Lib.BooleanCircuit.Circuit

variable {n s : ℕ}

/-- Every circuit instruction only references earlier wires. -/
theorem instruction_before (C : Circuit n s) (i : Fin s) :
    ((C.instruction i).2.1).val < n + i.val ∧
      ((C.instruction i).2.2).val < n + i.val := by
  induction C with
  | nil => exact Fin.elim0 i
  | @snoc s C op a b ih =>
      refine Fin.lastCases ?_ ?_ i
      · simpa only [instruction, Fin.lastCases_last, Fin.val_last,
          Fin.val_castSucc] using And.intro a.isLt b.isLt
      · intro j
        simpa only [instruction, Fin.lastCases_castSucc, Fin.val_castSucc] using ih j

/-- The true full wire evaluation satisfies every instruction. -/
theorem values_instruction (C : Circuit n s) (x : Fin n → Bool) (i : Fin s) :
    C.values x (Fin.natAdd n i) =
      (C.instruction i).1 (C.values x (C.instruction i).2.1)
        (C.values x (C.instruction i).2.2) := by
  simpa only [append_transcript, transcript] using
    (C.equations_iff x (C.transcript x)).mpr rfl i

/-- Export a circuit as a forward-only table of binary operations. -/
def table (C : Circuit n s) : GateTable n s where
  op := fun i => (C.instruction i).1
  left := fun i => (C.instruction i).2.1
  right := fun i => (C.instruction i).2.2
  left_lt := fun i => (instruction_before C i).1
  right_lt := fun i => (instruction_before C i).2

end Circuit
end Submission.Obl.Quartic__forrelation_easy
