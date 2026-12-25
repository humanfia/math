import Submission.Obl.Quartic__forrelation_integer_program.Walsh
import Submission.Obl.Quartic__forrelation_integer_program.Chain

set_option autoImplicit false

namespace Submission.Obl.Quartic__forrelation_integer_program

/-- Multiplication by one addressed input sign. -/
def signLayer {n : ℕ} {ι : Type} (addr : ι → Fin n) : Layer n ι where
  op _ := 2
  left := id
  right := id
  control := addr

@[simp] theorem signLayer_eval {n : ℕ} {ι : Type} (addr : ι → Fin n)
    (a : Fin n → Bool) (v : ι → ℤ) (i : ι) :
    (signLayer addr).eval a v i = (if a (addr i) then (-1 : ℤ) else 1) * v i := by
  by_cases h : a (addr i) = true <;> simp [signLayer, Layer.eval, h]

/-- Work from the final sign vector backwards through the chain. -/
def chainLayers {n : ℕ} (d : ℕ) (dummy : Fin n) :
    (r : ℕ) → (Fin (r + 1) → Bits d → Fin n) → List (Layer n (Bits d))
  | 0, _ => []
  | r + 1, z => chainLayers d dummy r (fun h => z h.succ) ++
      walshLayers dummy d ++ [signLayer (z 0)]

@[simp] theorem chainLayers_length {n : ℕ} (d r : ℕ) (dummy : Fin n)
    (z : Fin (r + 1) → Bits d → Fin n) :
    (chainLayers d dummy r z).length = r * (d + 1) := by
  induction r with
  | zero => simp [chainLayers]
  | succ r ih => simp [chainLayers, ih]; ring

/-- Each full vector agrees with the corresponding diagonal/kernel chain. -/
theorem chainLayers_eval {n : ℕ} (d r : ℕ) (dummy : Fin n)
    (z : Fin (r + 1) → Bits d → Fin n) (a : Fin n → Bool) :
    run (chainLayers d dummy r z) a
        (fun x => if a (z (Fin.last r) x) then (-1 : ℤ) else 1) =
      WeightedChain.vector (kernel d) r (fun h x => if a (z h x) then -1 else 1) := by
  induction r with
  | zero => rfl
  | succ r ih =>
      funext i
      simp only [chainLayers, run_append, run_cons, run_nil, signLayer_eval]
      rw [show (fun x => if a (z (Fin.last (r + 1)) x) then (-1 : ℤ) else 1) =
          (fun x => if a ((fun h => z h.succ) (Fin.last r) x) then -1 else 1) by rfl]
      rw [ih]
      simp only [walshLayers_eval, WeightedChain.vector]

/-- One final transform at the zero row sums all remaining entries. -/
def numeratorLayers {n : ℕ} (d r : ℕ) (dummy : Fin n)
    (z : Fin (r + 1) → Bits d → Fin n) : List (Layer n (Bits d)) :=
  chainLayers d dummy r z ++ walshLayers dummy d

@[simp] theorem numeratorLayers_length {n : ℕ} (d r : ℕ) (dummy : Fin n)
    (z : Fin (r + 1) → Bits d → Fin n) :
    (numeratorLayers d r dummy z).length = (r + 1) * d + r := by
  simp only [numeratorLayers, List.length_append, chainLayers_length, walshLayers_length]
  ring

theorem numeratorLayers_eval {n : ℕ} (d r : ℕ) (dummy : Fin n)
    (z : Fin (r + 1) → Bits d → Fin n) (a : Fin n → Bool) :
    run (numeratorLayers d r dummy z) a
        (fun x => if a (z (Fin.last r) x) then (-1 : ℤ) else 1) (fun _ => false) =
      ∑ p : Fin (r + 1) → Bits d,
        (∏ h, if a (z h (p h)) then (-1 : ℤ) else 1) *
        (∏ h : Fin r, kernel d (p h.castSucc) (p h.succ)) := by
  rw [numeratorLayers, run_append, chainLayers_eval, walshLayers_eval]
  simp only [kernel_zero, one_mul]
  exact (WeightedChain.path_sum (kernel d) r
    (fun h x => if a (z h x) then (-1 : ℤ) else 1)).symm

/-- The frozen block-address convention, in binary coordinates. -/
noncomputable def address (k t : ℕ) (h : Fin (k + 2)) (x : Bits (2 * t)) :
    Fin ((k + 2) * (4 ^ t)) :=
  finProdFinEquiv (h, (forrelationBits t).symm x)

noncomputable def integerProgram (k t : ℕ) :
    Program ((k + 2) * (4 ^ t)) (4 ^ t) ((k + 2) * (2 * t) + (k + 1))
      (Bits (2 * t)) :=
  ((Program.inputs (address k t 0 (fun _ => false))
      (address k t (Fin.last (k + 1)))).compile
    (by positivity) (forrelationBits t)
    (numeratorLayers (2 * t) (k + 1) (address k t 0 (fun _ => false))
      (address k t))).redepth (by simp)

/-- Exact equality with the integer path sum in the obligation. -/
theorem integerProgram_output (k t : ℕ) (a : Fin ((k + 2) * (4 ^ t)) → Bool) :
    (integerProgram k t).outputs a (fun _ => false) =
      ∑ p : Fin (k + 2) → Fin (4 ^ t),
        (∏ h : Fin (k + 2), if a (finProdFinEquiv (h, p h)) then (-1 : ℤ) else 1) *
        (∏ h : Fin (k + 1), ∏ b : Fin (2 * t),
          if (p h.castSucc).val.testBit b.val && (p h.succ).val.testBit b.val
          then (-1 : ℤ) else 1) := by
  classical
  simp only [integerProgram, Program.redepth_outputs, Program.compile_outputs,
    Program.inputs_outputs_fun]
  rw [numeratorLayers_eval]
  rw [← (Equiv.piCongrRight (fun _ : Fin (k + 2) => forrelationBits t)).sum_comp]
  simp only [Equiv.piCongrRight_apply, Pi.map, address, Equiv.symm_apply_apply, kernel,
    forrelationBits_apply]

end Submission.Obl.Quartic__forrelation_integer_program
