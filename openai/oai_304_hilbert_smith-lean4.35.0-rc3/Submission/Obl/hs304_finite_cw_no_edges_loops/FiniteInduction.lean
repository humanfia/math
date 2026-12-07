import Submission.Obl.hs304_finite_cw_no_edges_loops.CellDeletion
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Tactic.Order

namespace Submission.Obl.hs304_finite_cw_no_edges_loops

open Set

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]

/-- Simple connectivity of finite complexes reduces to adding one cell of dimension at least two. -/
theorem simplyConnected_of_topCell_step
    (step : ∀ (C : Set Y) [Topology.CWComplex C] [Topology.CWComplex.Finite C]
      (a : Σ n, Topology.CWComplex.cell C n)
      (htop : ∀ b : Σ n, Topology.CWComplex.cell C n, b.1 ≤ a.1),
      2 ≤ a.1 → SimplyConnectedSpace (deleteTopCell C a htop : Set Y) →
        SimplyConnectedSpace C)
    (C : Set Y) [Topology.CWComplex C] [Topology.CWComplex.Finite C]
    [Subsingleton (Topology.CWComplex.cell C 0)] [IsEmpty (Topology.CWComplex.cell C 1)]
    [Nonempty C] : SimplyConnectedSpace C := by
  classical
  suffices ∀ (N : ℕ) (D : Set Y) [Topology.CWComplex D] [Topology.CWComplex.Finite D]
      [Subsingleton (Topology.CWComplex.cell D 0)] [IsEmpty (Topology.CWComplex.cell D 1)]
      [Nonempty D], Nat.card (Σ n, Topology.CWComplex.cell D n) = N →
        SimplyConnectedSpace D from this _ C rfl
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro D instCW instFin instZero instOne instNonempty hcard
    haveI := Topology.CWComplex.finite_cells_of_finite (C := D)
    haveI : Nonempty (Σ n, Topology.CWComplex.cell D n) := by
      obtain ⟨x⟩ := instNonempty
      have hx := x.2
      simp only [← Topology.CWComplex.iUnion_openCell_eq_complex (C := D), mem_iUnion] at hx
      obtain ⟨n, j, _⟩ := hx
      exact ⟨⟨n, j⟩⟩
    obtain ⟨a, htop⟩ := Finite.exists_max (fun a : Σ n, Topology.CWComplex.cell D n => a.1)
    by_cases ha : a.1 = 0
    · haveI := subsingleton_of_cells_zero D (fun b => Nat.eq_zero_of_le_zero (ha ▸ htop b))
      infer_instance
    · have ha2 : 2 ≤ a.1 := by
        have hne1 : a.1 ≠ 1 := by
          intro h
          obtain ⟨n, i⟩ := a
          dsimp at h
          subst n
          exact isEmptyElim i
        omega
      haveI := deleteTopCell_nonempty D a htop ha
      haveI : Subsingleton (Topology.CWComplex.cell (deleteTopCell D a htop : Set Y) 0) :=
        inferInstanceAs (Subsingleton {j : Topology.CWComplex.cell D 0 |
          (⟨0, j⟩ : Σ n, Topology.CWComplex.cell D n) ≠ a})
      haveI : IsEmpty (Topology.CWComplex.cell (deleteTopCell D a htop : Set Y) 1) :=
        inferInstanceAs (IsEmpty {j : Topology.CWComplex.cell D 1 |
          (⟨1, j⟩ : Σ n, Topology.CWComplex.cell D n) ≠ a})
      apply step D a htop ha2
      exact ih (Nat.card (Σ n, Topology.CWComplex.cell (deleteTopCell D a htop : Set Y) n))
        (by simpa only [hcard] using deleteTopCell_card_lt D a htop)
        (deleteTopCell D a htop : Set Y) rfl

end Submission.Obl.hs304_finite_cw_no_edges_loops
