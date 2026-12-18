import Submission.Lib.CliffordLaurent
import Submission.Obl.Clifford__trialGrowth.Join
import Submission.Obl.Clifford__trialGrowth.Cell

/-! # Evaluating real polynomials together with a certified enclosure -/
open Set
set_option autoImplicit false
namespace Submission.Obl.Clifford__trialGrowth.Compute
open Tensor Series Pack

structure Code (r : Grid) where
  cell : Cell

variable {r : Grid}

scoped instance : Add (Code r) := ⟨fun a b => ⟨a.cell.add b.cell⟩⟩
scoped instance : Sub (Code r) := ⟨fun a b => ⟨a.cell.sub b.cell⟩⟩
scoped instance : Mul (Code r) := ⟨fun a b => ⟨Cell.mul r a.cell b.cell⟩⟩
scoped instance : SMul ℤ (Code r) := ⟨fun i a => ⟨a.cell.times i⟩⟩

structure Point (r : Grid) where
  s : ℝ
  t : ℝ
  hs : s ∈ Icc (0:ℝ) 1
  ht : t ∈ Icc (0:ℝ) 1
  valid : r.Valid

def At (d : Point r) (a : Code r) (z : ℝ) :=
  Cell.Represents r (wave d.s) (wave d.t) a.cell z

structure Pair (d : Point r) where
  code : Code r
  real : ℝ
  sound : At d code real

variable {d : Point r}

noncomputable scoped instance : Add (Pair d) :=
  ⟨fun a b => ⟨a.code+b.code,a.real+b.real,by
    unfold At
    rw [Complex.ofReal_add]
    exact Cell.Represents.add a.sound b.sound⟩⟩

noncomputable scoped instance : Sub (Pair d) :=
  ⟨fun a b => ⟨a.code-b.code,a.real-b.real,by
    unfold At
    rw [Complex.ofReal_sub]
    exact Cell.Represents.sub a.sound b.sound⟩⟩

noncomputable scoped instance : Mul (Pair d) :=
  ⟨fun a b => ⟨a.code*b.code,a.real*b.real,by
    unfold At
    rw [Complex.ofReal_mul]
    exact Cell.Represents.mul d.valid (norm_wave d.s) (norm_wave d.t) a.sound b.sound⟩⟩

noncomputable scoped instance : SMul ℤ (Pair d) :=
  ⟨fun i a => ⟨i • a.code,i • a.real,by
    unfold At
    rw [zsmul_eq_mul,Complex.ofReal_mul,Complex.ofReal_intCast]
    exact Cell.Represents.times a.sound _⟩⟩

def Code.test (a : Code r) (n m : ℕ) := Cell.test r a.cell n m

theorem Pair.bound (a : Pair d) {n m : ℕ} (h : a.code.test n m) :
    |a.real| * m ≤ (n:ℝ) := by
  have hh := Cell.Represents.test (norm_wave d.s) (norm_wave d.t) a.sound h
  rwa [Complex.norm_real,Real.norm_eq_abs] at hh

def load (r : Grid) (L : Rows) (i j : ℕ) : Code r :=
  ⟨Cell.pure (code r i j L) r.size⟩

noncomputable def read (r : Grid) (L : Rows) (i j : ℕ) (s t : ℝ) :=
  func i j L s t / r.unit

noncomputable def give (d : Point r) {a : ℕ} {L : Rows} (hf : fits r a L)
    (i j : ℕ) (hc : inspect r a L i j) : Pair d := by
  refine ⟨load r L i j, read r L i j d.s d.t, ?_⟩
  have h := entry_holds i j hf (inspected hf hc)
  have hf' := fits_iff.mp hf
  apply Cell.of_pure h.data (h.code.trans (code_eq hf i j).symm)
  rw [eval_entry _ _ _ _ hf'.1 (fun l hl => (hf'.2 l hl).1) d.hs d.ht,read,
    Complex.ofReal_div,Complex.ofReal_natCast,Grid.factor]
  have hu : (r.unit:ℂ) ≠ 0 := by exact_mod_cast r.unit_pos.ne'
  field_simp

abbrev scaled {α : Type} [Add α] [Sub α] [Mul α] [SMul ℤ α] :=
  Submission.Lib.CliffordLaurent.Compute.scaled (α := α)

end Submission.Obl.Clifford__trialGrowth.Compute
