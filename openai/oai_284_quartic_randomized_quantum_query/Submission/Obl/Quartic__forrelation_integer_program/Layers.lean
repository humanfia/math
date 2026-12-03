import Mathlib

set_option autoImplicit false

namespace Submission.Obl.Quartic__forrelation_integer_program

/-- One simultaneous layer of additions, subtractions, controlled signs, or ones. -/
structure Layer (n : ℕ) (ι : Type) where
  op : ι → Fin 4
  left : ι → ι
  right : ι → ι
  control : ι → Fin n

def Layer.eval {n : ℕ} {ι : Type} (G : Layer n ι)
    (a : Fin n → Bool) (v : ι → ℤ) (i : ι) : ℤ :=
  if G.op i = 0 then v (G.left i) + v (G.right i)
  else if G.op i = 1 then v (G.left i) - v (G.right i)
  else if G.op i = 2 then (if a (G.control i) then -v (G.left i) else v (G.left i))
  else 1

theorem Layer.abs_eval_le {n : ℕ} {ι : Type} (G : Layer n ι)
    (a : Fin n → Bool) (v : ι → ℤ) (B : ℤ) (hB : 1 ≤ B)
    (hv : ∀ i, |v i| ≤ B) (i : ι) : |G.eval a v i| ≤ 2 * B := by
  unfold Layer.eval
  split_ifs with h0 h1 h2 ha
  · exact (abs_add_le _ _).trans (by linarith [hv (G.left i), hv (G.right i)])
  · exact (abs_sub _ _).trans (by linarith [hv (G.left i), hv (G.right i)])
  · simpa only [abs_neg] using (hv (G.left i)).trans (by omega : B ≤ 2 * B)
  · exact (hv (G.left i)).trans (by omega)
  · simpa using (by omega : (1 : ℤ) ≤ 2 * B)

/-- The semantics of a list of simultaneous layers, in execution order. -/
def run {n : ℕ} {ι : Type} (gs : List (Layer n ι))
    (a : Fin n → Bool) (v : ι → ℤ) : ι → ℤ :=
  gs.foldl (fun w G => G.eval a w) v

@[simp] theorem run_nil {n : ℕ} {ι : Type} (a : Fin n → Bool) (v : ι → ℤ) :
    run [] a v = v := rfl

@[simp] theorem run_cons {n : ℕ} {ι : Type} (G : Layer n ι)
    (gs : List (Layer n ι)) (a : Fin n → Bool) (v : ι → ℤ) :
    run (G :: gs) a v = run gs a (G.eval a v) := rfl

@[simp] theorem run_append {n : ℕ} {ι : Type} (gs hs : List (Layer n ι))
    (a : Fin n → Bool) (v : ι → ℤ) :
    run (gs ++ hs) a v = run hs a (run gs a v) := by
  simp only [run, List.foldl_append]

/-- Natural-number wire addresses make extension of a program independent of casts. -/
structure Instruction (n : ℕ) where
  op : Fin 4
  left : ℕ
  right : ℕ
  control : Fin n

def Instruction.eval {n : ℕ} (G : Instruction n)
    (a : Fin n → Bool) (v : ℕ → ℤ) : ℤ :=
  if G.op = 0 then v G.left + v G.right
  else if G.op = 1 then v G.left - v G.right
  else if G.op = 2 then (if a G.control then -v G.left else v G.left)
  else 1

/-- A program with one vector of named output wires and a uniform depth bound. -/
structure Program (n m d : ℕ) (ι : Type) where
  size : ℕ
  size_eq : size = d * m
  instruction : ℕ → Instruction n
  value : (Fin n → Bool) → ℕ → ℤ
  output : ι → ℕ
  left_lt : ∀ j, j < size → (instruction j).left < n + j
  right_lt : ∀ j, j < size → (instruction j).right < n + j
  input_eq : ∀ a (i : Fin n), value a i.val = if a i then -1 else 1
  gate_eq : ∀ a j, j < size → value a (n + j) = (instruction j).eval a (value a)
  output_lt : ∀ i, output i < n + size
  value_le : ∀ a i, i < n + size → |value a i| ≤ (2 : ℤ) ^ d

def Program.outputs {n m d : ℕ} {ι : Type} (P : Program n m d ι)
    (a : Fin n → Bool) (i : ι) : ℤ := P.value a (P.output i)

/-- Input wires alone provide the initial vector. -/
def Program.inputs {n m : ℕ} {ι : Type} (dummy : Fin n) (initial : ι → Fin n) :
    Program n m 0 ι where
  size := 0
  size_eq := by simp
  instruction := fun _ => ⟨3, 0, 0, dummy⟩
  value := fun a i => if h : i < n then (if a ⟨i, h⟩ then -1 else 1) else 0
  output := fun i => (initial i).val
  left_lt := by simp
  right_lt := by simp
  input_eq := by intro a i; simp
  gate_eq := by simp
  output_lt := by intro i; simp
  value_le := by
    intro a i hi
    simp only [Nat.add_zero] at hi
    simp only [dif_pos hi, pow_zero]
    split <;> norm_num

@[simp] theorem Program.inputs_outputs {n m : ℕ} {ι : Type}
    (dummy : Fin n) (initial : ι → Fin n) (a : Fin n → Bool) (i : ι) :
    (Program.inputs (m := m) dummy initial).outputs a i =
      if a (initial i) then -1 else 1 := by
  simp [Program.outputs, Program.inputs]

@[simp] theorem Program.inputs_outputs_fun {n m : ℕ} {ι : Type}
    (dummy : Fin n) (initial : ι → Fin n) (a : Fin n → Bool) :
    (Program.inputs (m := m) dummy initial).outputs a =
      fun i => if a (initial i) then -1 else 1 := by
  funext i
  exact Program.inputs_outputs dummy initial a i

private def residue (m : ℕ) (hm : 0 < m) (j : ℕ) : Fin m :=
  ⟨j % m, Nat.mod_lt _ hm⟩

@[simp] private theorem residue_eq (m : ℕ) (hm : 0 < m) (j : Fin m) :
    residue m hm j.val = j := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt j.isLt

/-- Append one simultaneous layer, reading only the preceding vector. -/
def Program.layer {n m d : ℕ} {ι : Type} (P : Program n m d ι)
    (hm : 0 < m) (e : Fin m ≃ ι) (G : Layer n ι) : Program n m (d + 1) ι := by
  let ins : ℕ → Instruction n := fun j =>
    if j < P.size then P.instruction j else
      let x := e (residue m hm (j - P.size))
      ⟨G.op x, P.output (G.left x), P.output (G.right x), G.control x⟩
  let val : (Fin n → Bool) → ℕ → ℤ := fun a i =>
    if i < n + P.size then P.value a i else
      G.eval a (P.outputs a) (e (residue m hm (i - (n + P.size))))
  refine
    { size := P.size + m
      size_eq := by rw [P.size_eq, Nat.add_mul]; simp
      instruction := ins
      value := val
      output := fun x => n + P.size + (e.symm x).val
      left_lt := ?_
      right_lt := ?_
      input_eq := ?_
      gate_eq := ?_
      output_lt := ?_
      value_le := ?_ }
  · intro j hj
    by_cases h : j < P.size
    · simpa [ins, h] using P.left_lt j h
    · simp only [ins, if_neg h]
      have := P.output_lt (G.left (e (residue m hm (j - P.size))))
      omega
  · intro j hj
    by_cases h : j < P.size
    · simpa [ins, h] using P.right_lt j h
    · simp only [ins, if_neg h]
      have := P.output_lt (G.right (e (residue m hm (j - P.size))))
      omega
  · intro a i
    have hi : i.val < n + P.size := by omega
    simpa [val, hi] using P.input_eq a i
  · intro a j hj
    by_cases h : j < P.size
    · have hn : n + j < n + P.size := by omega
      have hl : (P.instruction j).left < n + P.size := by
        have := P.left_lt j h; omega
      have hr : (P.instruction j).right < n + P.size := by
        have := P.right_lt j h; omega
      simpa [val, ins, h, hn, Instruction.eval, hl, hr] using P.gate_eq a j h
    · have hn : ¬ n + j < n + P.size := by omega
      have heq : n + j - (n + P.size) = j - P.size := by omega
      have hl := P.output_lt (G.left (e (residue m hm (j - P.size))))
      have hr := P.output_lt (G.right (e (residue m hm (j - P.size))))
      simp [val, ins, h, hn, heq, Layer.eval, Instruction.eval, Program.outputs, hl, hr]
  · intro x
    have := (e.symm x).isLt
    omega
  · intro a i hi
    by_cases h : i < n + P.size
    · simp only [val, if_pos h]
      exact (P.value_le a i h).trans (by
        apply pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2)
        omega)
    · simp only [val, if_neg h]
      calc
        _ ≤ 2 * (2 : ℤ) ^ d := G.abs_eval_le a (P.outputs a) _
          (one_le_pow₀ (by norm_num)) (fun x => P.value_le a _ (P.output_lt x)) _
        _ = (2 : ℤ) ^ (d + 1) := by ring

@[simp] theorem Program.layer_outputs {n m d : ℕ} {ι : Type}
    (P : Program n m d ι) (hm : 0 < m) (e : Fin m ≃ ι)
    (G : Layer n ι) (a : Fin n → Bool) :
    (P.layer hm e G).outputs a = G.eval a (P.outputs a) := by
  funext x
  simp [Program.outputs, Program.layer]

def Program.redepth {n m d d' : ℕ} {ι : Type} (P : Program n m d ι)
    (h : d = d') : Program n m d' ι := h ▸ P

@[simp] theorem Program.redepth_outputs {n m d d' : ℕ} {ι : Type}
    (P : Program n m d ι) (h : d = d') (a : Fin n → Bool) :
    (P.redepth h).outputs a = P.outputs a := by
  subst d'
  rfl

/-- Compile a list of vector layers into a forward integer program. -/
def Program.compile {n m d : ℕ} {ι : Type} (P : Program n m d ι)
    (hm : 0 < m) (e : Fin m ≃ ι) (gs : List (Layer n ι)) :
    Program n m (d + gs.length) ι := by
  induction gs generalizing d with
  | nil => exact P.redepth (by simp)
  | cons G gs ih =>
      exact (ih (P.layer hm e G)).redepth (by simp; omega)

@[simp] theorem Program.compile_outputs {n m d : ℕ} {ι : Type}
    (P : Program n m d ι) (hm : 0 < m) (e : Fin m ≃ ι)
    (gs : List (Layer n ι)) (a : Fin n → Bool) :
    (P.compile hm e gs).outputs a = run gs a (P.outputs a) := by
  induction gs generalizing d with
  | nil => rfl
  | cons G gs ih =>
      simpa [Program.compile, run_cons] using ih (P.layer hm e G)

end Submission.Obl.Quartic__forrelation_integer_program
