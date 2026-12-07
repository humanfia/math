import Submission.E8FreudenthalScratch2
import Submission.FreudenthalTrace
import Submission.TensorCasimir

namespace Submission.E8Freudenthal

open LieAlgebra LieModule RootPairing
open Submission.E8Complex Submission.E8HighestWeight Submission.E8Killing
open Submission.E8FreudenthalScratch
open Submission.GeckAdjoint Submission.TensorCasimir
open scoped TensorProduct

noncomputable section

abbrev L := E8HighestWeight.E8Lie
abbrev H := E8HighestWeight.e8Basis.cartan

local notation "B" => killingForm ℂ L

theorem rootWeight_isNonZero (a : E8RootSystem.Index) :
    (rootWeight a).IsNonZero := by
  change ((rootIndexEquiv a : H.root) : Weight ℂ H L).IsNonZero
  exact LieSubalgebra.isNonZero_coe_root (rootIndexEquiv a)

structure ChosenRootTriple (a : E8RootSystem.Index) where
  h : L
  e : L
  f : L
  triple : IsSl2Triple h e f
  e_mem : e ∈ rootSpace H (rootWeight a)
  f_mem : f ∈ rootSpace H (-rootWeight a)

noncomputable def chosenRootTriple (a : E8RootSystem.Index) : ChosenRootTriple a := by
  classical
  exact Classical.choice <| by
    obtain ⟨h, e, f, ht, he, hf⟩ :=
      LieAlgebra.IsKilling.exists_isSl2Triple_of_weight_isNonZero
        (rootWeight_isNonZero a)
    exact ⟨⟨h, e, f, ht, he, hf⟩⟩

theorem chosenRootTriple_h (a : E8RootSystem.Index) :
    (chosenRootTriple a).h = rootCoroot a :=
  IsSl2Triple.h_eq_coroot (rootWeight_isNonZero a)
    (chosenRootTriple a).triple (chosenRootTriple a).e_mem
      (chosenRootTriple a).f_mem

theorem chosenRootTriple_killing (a : E8RootSystem.Index) :
    B (chosenRootTriple a).e (chosenRootTriple a).f = 60 := by
  let t := chosenRootTriple a
  have hinv := LieModule.traceForm_apply_lie_apply ℂ L L t.e t.f t.h
  change B (Bracket.bracket t.e t.f) t.h =
    B t.e (Bracket.bracket t.f t.h) at hinv
  have hh : B t.h t.h = 120 := by
    rw [chosenRootTriple_h]
    exact killing_coroot_self a
  have hfh : Bracket.bracket t.f t.h = 2 • t.f := by
    calc
      Bracket.bracket t.f t.h = -Bracket.bracket t.h t.f :=
        (lie_skew t.f t.h).symm
      _ = -(-(2 • t.f)) := by rw [t.triple.lie_h_f_nsmul]
      _ = 2 • t.f := by module
  rw [t.triple.lie_e_f, hfh, hh] at hinv
  have heq : (120 : ℂ) = 2 * B t.e t.f := by
    simpa [map_smul, smul_eq_mul] using hinv
  change B t.e t.f = 60
  linear_combination -heq / 2

end

end Submission.E8Freudenthal
