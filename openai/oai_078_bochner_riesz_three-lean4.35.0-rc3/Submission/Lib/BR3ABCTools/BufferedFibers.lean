/- Adapted from: here:o088
Whole-fiber wrapper of the accepted BR3PacketPreparation grid, by x0331. -/
import Submission.Lib.BR3PacketPreparation.BufferedGrid

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Submission.Lib.BR3ABCTools

/-- One common grid shift retains at least three quarters of any finite
nonnegative family weight, while keeping every retained fiber WHOLE in one
cell. The observed coordinate may depend on the family. -/
theorem exists_buffered_whole_fibers {I X : Type*} [DecidableEq I]
    (J : Finset I) (ν a : I → ℝ) (V : I → Finset X) (u : I → X → ℝ)
    {r : ℝ} (hr : 0 < r) (hν : ∀ j ∈ J, 0 ≤ ν j)
    (hclose : ∀ j ∈ J, ∀ x ∈ V j, |u j x - a j| ≤ r / 64) :
    ∃ (k : Fin 16) (A : Finset I), A ⊆ J ∧
      (3 / 4 : ℝ) * (∑ j ∈ J, ν j) ≤ ∑ j ∈ A, ν j ∧
      ∀ j ∈ A, ∃ n : ℤ, ∀ x ∈ V j,
        ⌊u j x / r - (k : ℕ) / (16 : ℝ)⌋ = n := by
  classical
  obtain ⟨k, A, hmass, hbuffer⟩ :=
    Submission.Lib.BR3PacketPreparation.exists_buffered_grid
      (fun j : J => ν j) (fun j => hν j j.property)
      (fun _ : Fin 4 => r) (fun _ => hr) (fun j _ => a j)
  let Q := A.image (fun j : J => (j : I))
  have hsub : Q ⊆ J := by
    intro j hj
    obtain ⟨j', hj', rfl⟩ := Finset.mem_image.mp hj
    exact j'.property
  have hsum : (∑ j ∈ Q, ν j) = ∑ j ∈ A, ν j := by
    apply Finset.sum_image
    intro j hj j' hj' heq
    exact Subtype.ext heq
  have hmass' : (3 / 4 : ℝ) * (∑ j ∈ J, ν j) ≤ ∑ j ∈ Q, ν j := by
    rw [hsum]
    simpa only [Finset.sum_coe_sort] using hmass
  refine ⟨k, Q, hsub, hmass', ?_⟩
  intro j hj
  obtain ⟨j', hj', rfl⟩ := Finset.mem_image.mp hj
  refine ⟨⌊a j' / r - (k : ℕ) / (16 : ℝ)⌋, ?_⟩
  intro x hx
  have hh := hbuffer j' hj' (fun _ : Fin 4 => u j' x)
    (fun _ => hclose j' j'.property x hx) 0
  exact hh.symm

/-- A fine-column source fiber is close to a single projection height in the
line-parameter plane. -/
theorem column_fiber_projection_close
    {x l : EuclideanSpace ℝ (Fin 2)} {δ q : ℝ}
    (hcolumn : |x 0 - q| ≤ δ) (hl : |l 0| ≤ 1)
    (hinc : |x 1 - l 0 * x 0 - l 1| ≤ δ) :
    |(l 1 + q * l 0) - x 1| ≤ 2 * δ := by
  have hlong : |(q - x 0) * l 0| ≤ δ := by
    rw [abs_mul]
    have hq : |q - x 0| ≤ δ := by simpa only [abs_sub_comm] using hcolumn
    have hh := mul_le_mul hq hl (abs_nonneg _) (le_trans (abs_nonneg _) hq)
    simpa only [mul_one] using hh
  calc
    _ = |-(x 1 - l 0 * x 0 - l 1) + (q - x 0) * l 0| := by congr 1; ring
    _ ≤ |-(x 1 - l 0 * x 0 - l 1)| + |(q - x 0) * l 0| := abs_add_le _ _
    _ ≤ 2 * δ := by rw [abs_neg]; linarith

/-- The common-shift preparation applies simultaneously across many original
columns. Its retained population is a family of intact original fibers. -/
theorem exists_buffered_column_fibers {I : Type*} [DecidableEq I]
    (J : Finset I) (ν q : I → ℝ) (x : I → EuclideanSpace ℝ (Fin 2))
    (T : I → Finset (EuclideanSpace ℝ (Fin 2)))
    {δ r : ℝ} (hr : 0 < r) (hscale : 128 * δ ≤ r)
    (hν : ∀ j ∈ J, 0 ≤ ν j)
    (hcolumn : ∀ j ∈ J, |x j 0 - q j| ≤ δ)
    (hl : ∀ j ∈ J, ∀ l ∈ T j, |l 0| ≤ 1)
    (hinc : ∀ j ∈ J, ∀ l ∈ T j, |x j 1 - l 0 * x j 0 - l 1| ≤ δ) :
    ∃ (k : Fin 16) (A : Finset I), A ⊆ J ∧
      (3 / 4 : ℝ) * (∑ j ∈ J, ν j) ≤ ∑ j ∈ A, ν j ∧
      ∀ j ∈ A, ∃ n : ℤ, ∀ l ∈ T j,
        ⌊(l 1 + q j * l 0) / r - (k : ℕ) / (16 : ℝ)⌋ = n := by
  apply exists_buffered_whole_fibers J ν (fun j => x j 1) T
    (fun j l => l 1 + q j * l 0) hr hν
  intro j hj l hlj
  have hh := column_fiber_projection_close (hcolumn j hj) (hl j hj l hlj) (hinc j hj l hlj)
  linarith

end Submission.Lib.BR3ABCTools
