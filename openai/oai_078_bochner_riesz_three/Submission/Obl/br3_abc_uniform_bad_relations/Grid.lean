import Submission.Obl.br3_rw_regularize.Grid
import Submission.Obl.br3_rw_regularize.Assembly

namespace Submission.Obl.br3_abc_uniform_bad_relations

open Finset
open Submission.Obl.br3_rw_regularize

/-- Scalar block-grid labels. -/
noncomputable def scalarGrid (N k : ℕ) (x : ℝ) : ℤ :=
  ⌊(2 : ℝ) ^ (N * k) * x⌋

private noncomputable def axis (x : ℝ) : Plane := WithLp.toLp 2 ![x, 0]

private theorem axis_grid_eq (N k : ℕ) (x y : ℝ)
    (h : scalarGrid N k x = scalarGrid N k y) :
    blockGrid N k (axis x) = blockGrid N k (axis y) := by
  funext i
  fin_cases i
  · exact h
  · rfl

/-- Scalar floor labels inherit the accepted dyadic nesting lemma. -/
theorem scalarGrid_nesting (N k l : ℕ) (hkl : k ≤ l) (x y : ℝ)
    (h : scalarGrid N l x = scalarGrid N l y) : scalarGrid N k x = scalarGrid N k y :=
  congrFun (blockGrid_nesting N k l hkl (axis x) (axis y) (axis_grid_eq N l x y h)) 0

/-- There are at most `2^N` children of a scalar block cell. -/
theorem scalarGrid_branching (N k : ℕ) (U : Finset ℝ) (x : ℝ) :
    ((U.filter (fun z => scalarGrid N k z = scalarGrid N k x)).image
      (scalarGrid N (k + 1))).card ≤ 2 ^ N := by
  classical
  let cells : Finset ℤ := Finset.Ico ((2 ^ N : ℤ) * scalarGrid N k x)
    ((2 ^ N : ℤ) * scalarGrid N k x + 2 ^ N)
  have hsub : (U.filter (fun z => scalarGrid N k z = scalarGrid N k x)).image
      (scalarGrid N (k + 1)) ⊆ cells := by
    intro c hc
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hc
    have hmem := blockGrid_child_mem N k (axis z) 0
    change scalarGrid N (k + 1) z ∈ Finset.Ico
      ((2 ^ N : ℤ) * scalarGrid N k z) ((2 ^ N : ℤ) * scalarGrid N k z + 2 ^ N) at hmem
    rw [(Finset.mem_filter.mp hz).2] at hmem
    exact hmem
  have hcard : cells.card = 2 ^ N := by
    simp only [cells, Int.card_Ico, add_sub_cancel_left]
    exact_mod_cast (Int.toNat_natCast (2 ^ N))
  exact (Finset.card_le_card hsub).trans hcard.le

/-- A terminal cell of mesh at most `δ/4` contains at most one separated point. -/
theorem scalarGrid_injective (N n : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (hscale : 1 / (2 : ℝ) ^ (N * n) ≤ δ / 4)
    (U : Finset ℝ)
    (hsep : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → δ ≤ |x - y|) :
    Set.InjOn (scalarGrid N n) (U : Set ℝ) := by
  intro x hx y hy hq
  by_contra hne
  have hclose := blockGrid_coordinate_close N n (axis x) (axis y)
    (axis_grid_eq N n x y hq) 0
  change |x - y| < 1 / (2 : ℝ) ^ (N * n) at hclose
  have := hsep x hx y hy hne
  linarith

/-- Exactly equal occupied-cell populations on every requested block level. -/
def BlockRegular (N n : ℕ) (X : Finset ℝ) : Prop :=
  ∀ k : ℕ, k ≤ n → ∀ x ∈ X, ∀ y ∈ X,
    (X.filter (fun z => scalarGrid N k z = scalarGrid N k x)).card =
      (X.filter (fun z => scalarGrid N k z = scalarGrid N k y)).card

/-- The accepted tree extraction theorem gives scalar block regularity. -/
theorem scalar_regular_extraction (N n : ℕ) {δ r : ℝ}
    (hδ : 0 < δ) (hr : 0 ≤ r)
    (hscale : 1 / (2 : ℝ) ^ (N * n) ≤ δ / 4)
    (hloss : r * (2 * (N + 1) : ℝ) ^ n ≤ 1)
    (U : Finset ℝ) (hU : U.Nonempty)
    (hsep : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → δ ≤ |x - y|) :
    ∃ X : Finset ℝ, X ⊆ U ∧ X.Nonempty ∧ BlockRegular N n X ∧
      r * U.card ≤ (X.card : ℝ) := by
  classical
  obtain ⟨X, b, hXU, hXne, hsize, hreg⟩ :=
    regularize_levels N n U (scalarGrid N) hU
      (fun k l hkl x _ y _ hq => scalarGrid_nesting N k l hkl x y hq)
      (fun k _ x _ => scalarGrid_branching N k U x)
      (scalarGrid_injective N n hδ hscale U hsep)
  refine ⟨X, hXU, hXne, ?_, ?_⟩
  · intro k hk x hx y hy
    exact (hreg k hk x hx).trans (hreg k hk y hy).symm
  · apply retention_real hr ?_ hsize
    simpa only [Nat.cast_pow, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] using hloss

end Submission.Obl.br3_abc_uniform_bad_relations
