/-
Adapted from this LOT tree, o164, integrated origin/x0774 commit 6b0cf09c5e847b2040d26728e5280abfa0753319.
Source: Submission/Obl/br3_rw_uncapped_point_window_transfer/MI/Window.lean.
This includes x0608's strict-interior proof and the peer helpers it imports.
Existing attribution comments are retained; only the local module and namespace
prefixes are changed for o207.
-/
import Mathlib
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI.Robust
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.WindowPrefixes
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.PointPrefixes

/-!
# The weighted configuration of one point window

For a window from level `a` to level `b > a` and a parent cell (the level-`a`
cell of a reference point `x₀`), the window points are the chart corners
`windowCorner N a b x₀ z` of the occupied level-`b` subcells, with uniform
weights. The line law at a window point is the MIXTURE, over the points `z` of
its subcell, of the uniform law on the pencil `T z` pushed by the rounded
pencil chart `wline`. The window mesh is `mesh N (b - a) / 4`.

These definitions use the actual point chart `pointChart`, `pointOrigin`,
`windowCorner` and `pencilChart` of this obligation's `PointWindow` helpers
(sessions x0647/x0648).
-/

namespace Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI

open Submission.Lib.BR3Incidence (Plane Nonconcentrated)
open Submission.Obl.br3_rw_regularize (blockGrid)
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh mesh_pos cell windowPoint
  windowPoint_eq_iff)
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.PointWindow
  (pointChart pencilChart pointOrigin windowCorner windowCorner_apply)
open scoped Classical

/-- Rounding down to the grid of mesh `σ`. -/
noncomputable def roundGrid (σ : ℝ) (v : Plane) : Plane :=
  WithLp.toLp 2 (fun i => (⌊v i / σ⌋ : ℝ) * σ)

/-- The chart mesh of the window from level `a` to level `b`. -/
noncomputable def wmesh (N a b : ℕ) : ℝ := mesh N (b - a) / 4

/-- The window line of `l`, seen from the level-`a` cell of `x`. -/
noncomputable def wline (N a b : ℕ) (x l : Plane) : Plane :=
  roundGrid (wmesh N a b) (pencilChart (mesh N a) (pointOrigin N a x) l)

/-- The window points of the parent cell of `x₀`. -/
noncomputable def wY (N a b : ℕ) (P : Finset Plane) (x₀ : Plane) : Finset Plane :=
  (cell P (blockGrid N a) x₀).image (windowCorner N a b x₀)

/-- The points of the parent cell of `x₀` lying in the subcell with window point `y`. -/
noncomputable def wfib (N a b : ℕ) (P : Finset Plane) (x₀ y : Plane) : Finset Plane :=
  (cell P (blockGrid N a) x₀).filter (fun z => windowCorner N a b x₀ z = y)

/-- The window lines charged at the window point `y`. -/
noncomputable def wSp (N a b : ℕ) (P : Finset Plane) (T : Plane → Finset Plane)
    (x₀ y : Plane) : Finset Plane :=
  (wfib N a b P x₀ y).biUnion (fun z => (T z).image (wline N a b x₀))

/-- The window line law at `y`: the mixture over its subcell of the pushed uniform
pencils. -/
noncomputable def wν (N a b : ℕ) (P : Finset Plane) (T : Plane → Finset Plane) (m : ℕ)
    (x₀ y L : Plane) : ℝ :=
  (∑ z ∈ wfib N a b P x₀ y, (((T z).filter (fun l => wline N a b x₀ l = L)).card : ℝ)) /
    ((wfib N a b P x₀ y).card * m)

theorem wν_nonneg (N a b : ℕ) (P : Finset Plane) (T : Plane → Finset Plane) (m : ℕ)
    (x₀ y L : Plane) : 0 ≤ wν N a b P T m x₀ y L := by
  unfold wν
  positivity

theorem wfib_nonempty {N a b : ℕ} {P : Finset Plane} {x₀ y : Plane}
    (hy : y ∈ wY N a b P x₀) : (wfib N a b P x₀ y).Nonempty := by
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
  exact ⟨z, Finset.mem_filter.mpr ⟨hz, rfl⟩⟩

/-- Every pushed pencil is a probability law on the charged window lines. -/
theorem sum_wν {N a b : ℕ} {P : Finset Plane} {T : Plane → Finset Plane} {m : ℕ}
    (hm : 0 < m) (hT : ∀ x ∈ P, (T x).card = m) {x₀ y : Plane}
    (hy : y ∈ wY N a b P x₀) :
    ∑ L ∈ wSp N a b P T x₀ y, wν N a b P T m x₀ y L = 1 := by
  have hne := wfib_nonempty hy
  have hden : (0 : ℝ) < (wfib N a b P x₀ y).card * m := by
    have : (0 : ℝ) < (wfib N a b P x₀ y).card := by exact_mod_cast hne.card_pos
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    positivity
  unfold wν
  rw [← Finset.sum_div, Finset.sum_comm, div_eq_one_iff_eq hden.ne']
  have hrow : ∀ z ∈ wfib N a b P x₀ y,
      ∑ L ∈ wSp N a b P T x₀ y, (((T z).filter (fun l => wline N a b x₀ l = L)).card : ℝ) =
        m := by
    intro z hz
    have hzP : z ∈ P := (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).1
    have hsub : (T z).image (wline N a b x₀) ⊆ wSp N a b P T x₀ y :=
      Finset.subset_biUnion_of_mem (fun z => (T z).image (wline N a b x₀)) hz
    have hcount : ∑ L ∈ wSp N a b P T x₀ y,
        ((T z).filter (fun l => wline N a b x₀ l = L)).card = (T z).card := by
      rw [← Finset.card_eq_sum_card_fiberwise]
      intro l hl
      exact hsub (Finset.mem_image_of_mem _ hl)
    rw [← hT z hzP]
    exact_mod_cast hcount
  rw [Finset.sum_congr rfl hrow, Finset.sum_const, nsmul_eq_mul]

/-- Distinct subcells of one parent have distinct window points. -/
theorem windowCorner_eq_iff (N a b : ℕ) (x₀ z z' : Plane) :
    windowCorner N a b x₀ z = windowCorner N a b x₀ z' ↔
      blockGrid N b z = blockGrid N b z' := by
  rw [← windowPoint_eq_iff N a b x₀ z z']
  constructor
  · intro h
    ext i
    have := congrArg (fun v : Plane => v i) h
    simp only [windowCorner_apply] at this
    linarith
  · intro h
    ext i
    simp only [windowCorner_apply, h]

end Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI
