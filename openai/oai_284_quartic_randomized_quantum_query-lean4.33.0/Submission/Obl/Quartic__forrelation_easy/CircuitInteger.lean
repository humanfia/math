import Submission.Obl.Quartic__forrelation_easy.CircuitInstruction

set_option autoImplicit false

namespace Submission.Obl.Quartic__forrelation_easy

/-- The fixed forward wiring of the bounded integer straight-line program. -/
structure IntegerTable (n s : ℕ) where
  tag : Fin s → Fin 4
  left : Fin s → Fin (n + s)
  right : Fin s → Fin (n + s)
  control : Fin s → Fin n
  left_lt : ∀ j, (left j).val < n + j.val
  right_lt : ∀ j, (right j).val < n + j.val

namespace IntegerTable

open Submission.Lib.BooleanCircuit
open Submission.Lib.BooleanCircuit.Network
open BooleanWords
open BooleanStorage

variable {n s w j : ℕ}

/-- The first `j` wires of a program's gate list use the same global indices. -/
def prefixWire (hj : j ≤ s) (i : Fin (n + j)) : Fin (n + s) :=
  i.castLE (Nat.add_le_add_left hj n)

/-- Encode all sign-valued input wires independently, with one binary gate per bit. -/
def signs (n w : ℕ) : Network n (n * w) :=
  BooleanVectors.tabulate (fun k =>
    let p := finProdFinEquiv.symm k
    binary (fun b _ => bits ((if b then (-1 : ℤ) else 1) : BitVec w) p.2) p.1 p.1)

@[simp] theorem size_signs (n w : ℕ) : (signs n w).size = n * w := by simp [signs]

@[simp] theorem eval_signs (x : Fin n → Bool) (i : Fin n) (b : Fin w) :
    (signs n w).eval x (finProdFinEquiv (i, b)) =
      bits ((if x i then (-1 : ℤ) else 1) : BitVec w) b := by
  simp only [signs, BooleanVectors.eval_tabulate, eval_binary, Equiv.symm_apply_apply]

/-- Compile a prefix of a straight-line integer program into stored modular words.
The size is linear in the number of wires times the word width. -/
theorem compile_prefix (G : IntegerTable n s) (hn : 0 < n)
    (v : (Fin n → Bool) → Fin (n + s) → ℤ)
    (hinput : ∀ x i, v x (Fin.castAdd s i) = if x i then -1 else 1)
    (hgate : ∀ x i, v x (Fin.natAdd n i) =
      BooleanInstruction.operation (G.tag i) (v x (G.left i)) (v x (G.right i)) (x (G.control i)))
    (w j : ℕ) (hj : j ≤ s) :
    ∃ C : Network n ((n + j) * w),
      C.size ≤ n * w + j * (15 * w + 3) ∧
      ∀ (x : Fin n → Bool) (i : Fin (n + j)) (b : Fin w),
        C.eval x (finProdFinEquiv (i, b)) = bits (v x (prefixWire hj i) : BitVec w) b := by
  induction j with
  | zero =>
      refine ⟨signs n w, ?_, ?_⟩
      · simp
      · intro x i b
        rw [eval_signs]
        have hidx : prefixWire hj i = Fin.castAdd s i := Fin.ext rfl
        rw [hidx, hinput]
        cases x i <;> rfl
  | succ j ih =>
      have hj0 : j ≤ s := (Nat.le_succ j).trans hj
      obtain ⟨C, hsize, hvalues⟩ := ih hj0
      let gate : Fin s := ⟨j, by omega⟩
      let left : Fin (n + j) := (G.left gate).castLT (by simpa [gate] using G.left_lt gate)
      let right : Fin (n + j) := (G.right gate).castLT (by simpa [gate] using G.right_lt gate)
      let a : Fin w → Fin (n + (n + j) * w) :=
        fun b => Fin.natAdd n (finProdFinEquiv (left, b))
      let b : Fin w → Fin (n + (n + j) * w) :=
        fun b => Fin.natAdd n (finProdFinEquiv (right, b))
      let control := Fin.castAdd ((n + j) * w) (G.control gate)
      let seed := Fin.castAdd ((n + j) * w) (⟨0, hn⟩ : Fin n)
      let D := BooleanInstruction.program (G.tag gate) a b control seed
      have hD : D.size ≤ 15 * w + 3 := BooleanInstruction.size_program _ _ _ _ _
      refine ⟨appendWord C D, ?_, ?_⟩
      · calc
          _ = C.size + D.size := size_appendWord _ _
          _ ≤ (n * w + j * (15 * w + 3)) + (15 * w + 3) := Nat.add_le_add hsize hD
          _ = _ := by rw [Nat.succ_mul j (15 * w + 3)]; omega
      · intro x i bit
        refine Fin.lastCases ?_ ?_ i
        · rw [eval_appendWord_last]
          let z := Fin.append x (C.eval x)
          have hleft : prefixWire hj0 left = G.left gate := Fin.ext rfl
          have hright : prefixWire hj0 right = G.right gate := Fin.ext rfl
          have ha : z ∘ a = bits (v x (G.left gate) : BitVec w) := by
            ext q
            simpa only [z, a, Function.comp_apply, Fin.append_right, hleft] using
              hvalues x left q
          have hb : z ∘ b = bits (v x (G.right gate) : BitVec w) := by
            ext q
            simpa only [z, b, Function.comp_apply, Fin.append_right, hright] using
              hvalues x right q
          have he := BooleanInstruction.eval_program (G.tag gate) a b control seed z
            (v x (G.left gate) : BitVec w) (v x (G.right gate) : BitVec w) ha hb
          have hc : z control = x (G.control gate) := Fin.append_left _ _ _
          have hlast : prefixWire hj (Fin.last (n + j)) = Fin.natAdd n gate := Fin.ext rfl
          rw [hc, BooleanInstruction.operation_intCast] at he
          change D.eval z bit = _
          rw [show D.eval z = _ from he]
          exact congrArg (fun q : ℤ => bits (q : BitVec w) bit)
            ((hgate x gate).symm.trans (congrArg (v x) hlast.symm))
        · intro old
          rw [eval_appendWord_old]
          have hidx : prefixWire hj old.castSucc = prefixWire hj0 old := Fin.ext rfl
          rw [hidx]
          exact hvalues x old bit

/-- The complete program has the same modular output on every wire. -/
theorem compile (G : IntegerTable n s) (hn : 0 < n)
    (v : (Fin n → Bool) → Fin (n + s) → ℤ)
    (hinput : ∀ x i, v x (Fin.castAdd s i) = if x i then -1 else 1)
    (hgate : ∀ x i, v x (Fin.natAdd n i) =
      BooleanInstruction.operation (G.tag i) (v x (G.left i)) (v x (G.right i)) (x (G.control i)))
    (w : ℕ) :
    ∃ C : Network n ((n + s) * w),
      C.size ≤ n * w + s * (15 * w + 3) ∧
      ∀ (x : Fin n → Bool) (i : Fin (n + s)) (b : Fin w),
        C.eval x (finProdFinEquiv (i, b)) = bits (v x i : BitVec w) b := by
  obtain ⟨C, hsize, hval⟩ := G.compile_prefix hn v hinput hgate w s (Nat.le_refl s)
  refine ⟨C, hsize, ?_⟩
  intro x i b
  have hidx : prefixWire (Nat.le_refl s) i = i := Fin.ext rfl
  simpa only [hidx] using hval x i b

end IntegerTable
end Submission.Obl.Quartic__forrelation_easy
