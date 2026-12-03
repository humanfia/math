import Submission.Lib.BR3TwoSided.Basic
import Submission.Lib.BR3ABCTools.BufferedFibers

/-!
# One shifted grid for original pencil witness balls

Adapted from: here:o161

The accepted BR3ABCTools common-grid theorem is applied to actual original
parameter balls. Centered lower populations then bound the whole original
pencil bin containing every retained incidence.
-/

namespace Submission.Lib.BR3TwoSided

open scoped BigOperators

/-- One global shift retains three quarters of any original incidence weight,
and every retained incidence witnesses an original pencil bin with an explicit
lower population. No lower bound for an arbitrary occupied bin is assumed. -/
theorem buffered_pencil_populations {I : Type*} [DecidableEq I]
    (J : Finset I) (ν : I → ℝ) (T : I → Finset Plane) (l : I → Plane)
    {ρ η s h : ℝ} (hh : 0 < h) (hρh : ρ ≤ h / 64) (hh1 : h / 64 ≤ 1)
    (hν : ∀ i ∈ J, 0 ≤ ν i) (hl : ∀ i ∈ J, l i ∈ T i)
    (hL : ∀ i ∈ J, Lower ρ η s (T i)) :
    ∃ (k : Fin 16) (A : Finset I), A ⊆ J ∧
      (3 / 4 : ℝ) * (∑ i ∈ J, ν i) ≤ ∑ i ∈ A, ν i ∧
      ∀ i ∈ A, ρ ^ η * (h / 64) ^ s * (T i).card ≤
        (((T i).filter (fun y =>
          ⌊y 0 / h - (k : ℕ) / (16 : ℝ)⌋ =
            ⌊l i 0 / h - (k : ℕ) / (16 : ℝ)⌋)).card : ℝ) := by
  classical
  let V (i : I) := (T i).filter (fun y => dist y (l i) ≤ h / 64)
  obtain ⟨k, A, hAJ, hmass, hbuffer⟩ :=
    Submission.Lib.BR3ABCTools.exists_buffered_whole_fibers J ν (fun i => l i 0)
      V (fun _ y => y 0) hh hν (by
        intro i hi y hy
        exact (Submission.Lib.BR3TwoSided.Packing.coordinate_dist_le y (l i) 0).trans
          (Finset.mem_filter.mp hy).2)
  refine ⟨k, A, hAJ, hmass, ?_⟩
  intro i hi
  obtain ⟨n, hn⟩ := hbuffer i hi
  have hli : l i ∈ V i := Finset.mem_filter.mpr ⟨hl i (hAJ hi), by simp; positivity⟩
  have htag := hn (l i) hli
  have hsub : V i ⊆ (T i).filter (fun y =>
      ⌊y 0 / h - (k : ℕ) / (16 : ℝ)⌋ =
        ⌊l i 0 / h - (k : ℕ) / (16 : ℝ)⌋) := by
    intro y hy
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).1, (hn y hy).trans htag.symm⟩
  exact (hL i (hAJ hi) (l i) (hl i (hAJ hi)) (h / 64) hρh hh1).trans
    (Nat.cast_le.mpr (Finset.card_le_card hsub))

end Submission.Lib.BR3TwoSided
