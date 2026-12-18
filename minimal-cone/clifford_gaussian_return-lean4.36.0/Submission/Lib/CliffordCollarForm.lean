import Submission.Lib.CliffordSamples.Taylor
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Data.Set.Finite.List

/-! # A pointwise estimate for commuting the degenerate operator through jets -/

open CliffordGaussianReturn Submission.Lib.CliffordProfile Submission.Lib.CliffordJacobi
open Submission.Lib.CliffordSamples Filter Set
open scoped Topology ContDiff

set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordCollarForm

abbrev I := Option (Fin 5)
abbrev Form := Matrix I I ℝ

def words (n : ℕ) : Finset Word := (List.finite_length_le I n).toFinset

theorem mem_words {n : ℕ} {w : Word} : w ∈ words n ↔ w.length ≤ n :=
  Set.Finite.mem_toFinset _

def quad (A : Form) (u : I → ℝ) := ∑ i, ∑ j, A i j * u i * u j

def gradSq (A : Form) (F : Profile) (p : Point) :=
  quad A (fun i => dir (basis i) F p)

def op (A : Form) (b : ℝ) (F : Profile) (p : Point) :=
  (∑ i, ∑ j, A i j * dir (basis i) (dir (basis j) F) p) + b * ds F p

def energy (n : ℕ) (V : Profile) (p : Point) :=
  1 + ∑ w ∈ words n, partials V w p ^ 2

def Estimate (n : ℕ) (C : ℝ) (V : Profile) (p : Point) : Prop :=
  ∃ (A : Form) (b : ℝ), A.PosSemidef ∧ (p.2 = 0 → ∀ i, A none i = 0) ∧
    (∑ i, A i i) ≤ C ∧ 1 ≤ b * C ∧
    (∑ w ∈ words n, op A b (partials V w) p ^ 2) ≤
      C * (energy n V p + ∑ w ∈ words n, gradSq A (partials V w) p)

end Submission.Lib.CliffordCollarForm
