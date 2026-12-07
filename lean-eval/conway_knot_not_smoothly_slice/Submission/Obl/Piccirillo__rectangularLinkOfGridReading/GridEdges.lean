import Submission.Lib.RectangularDiagrams
import Submission.Obl.Piccirillo__orientedPolygonsOfValidBraid.EdgeLists

namespace Submission.Obl.Piccirillo__rectangularLinkOfGridReading

open LeanEval.KnotTheory LeanEval.KnotTheory.BraidClosure
open Submission.Lib.RectangularDiagrams Submission.Lib.BraidCircuits
open Submission.Obl.Piccirillo__orientedPolygonsOfValidBraid (Follows orbit_follows)

noncomputable section

variable (G : Grid)

inductive Part where
  | row | down | column | up
  deriving DecidableEq

abbrev GridEdge := G.Slot × Part

def rowX (c : G.Slot) : ℝ := (G.xRow c).val

def colZ (c : G.Slot) : ℝ := -(c.val : ℝ)

def mix (a b u : ℝ) : ℝ := a + u * (b - a)

def gridPoint : GridEdge G → ℝ → R3
  | (c,.row), u => mkR3 (rowX G c) 0 (mix (colZ G c) (colZ G (G.next c)) u)
  | (c,.down), u => mkR3 (rowX G c) (-u) (colZ G (G.next c))
  | (c,.column), u => mkR3 (mix (rowX G c) (rowX G (G.next c)) u) (-1) (colZ G (G.next c))
  | (c,.up), u => mkR3 (rowX G (G.next c)) (u-1) (colZ G (G.next c))

theorem rowX_injective : Function.Injective (rowX G) := by
  intro c d h
  apply G.xRow.injective
  apply Fin.ext
  unfold rowX at h
  exact_mod_cast h

theorem colZ_injective : Function.Injective (colZ G) := by
  intro c d h
  apply Fin.ext
  exact_mod_cast neg_inj.mp h

theorem next_ne (c : G.Slot) : G.next c ≠ c := by
  intro h
  exact G.separate c (G.oRow.symm_apply_eq.mp h)

private theorem mix_inj {a b : ℝ} (hab : a ≠ b) : Function.Injective (mix a b) := by
  intro u v h
  exact mul_right_cancel₀ (sub_ne_zero.mpr hab.symm) (add_left_cancel h)

private theorem mix_ne_end {a b u : ℝ} (hab : a ≠ b) (hu : u < 1) : mix a b u ≠ b := by
  intro h
  apply hu.ne
  apply mix_inj hab
  simpa [mix] using h

private theorem mk_x (x y z : ℝ) : mkR3 x y z 0 = x := rfl
private theorem mk_y (x y z : ℝ) : mkR3 x y z 1 = y := rfl
private theorem mk_z (x y z : ℝ) : mkR3 x y z 2 = z := rfl

/-- On half-open edges a spatial point determines its label and parameter uniquely. -/
theorem gridPoint_injective {a b : GridEdge G} {u v : ℝ}
    (hu : u ∈ Set.Ico (0:ℝ) 1) (hv : v ∈ Set.Ico (0:ℝ) 1)
    (h : gridPoint G a u = gridPoint G b v) : a = b ∧ u = v := by
  obtain ⟨c,k⟩ := a
  obtain ⟨d,l⟩ := b
  have hx := congrArg (fun p : R3 => p 0) h
  have hy := congrArg (fun p : R3 => p 1) h
  have hz := congrArg (fun p : R3 => p 2) h
  have rx (j : G.Slot) := (rowX_injective G).ne (next_ne G j).symm
  have cz (j : G.Slot) := (colZ_injective G).ne (next_ne G j).symm
  cases k <;> cases l <;>
    simp only [gridPoint, mk_x, mk_y, mk_z] at hx hy hz <;>
    try exact False.elim (by linarith only [hy, hu.2, hv.2])
  · obtain rfl := rowX_injective G hx
    exact ⟨rfl, mix_inj (cz c) hz⟩
  · obtain rfl := rowX_injective G hx
    exact (mix_ne_end (cz c) hu.2 hz).elim
  · obtain rfl := rowX_injective G hx
    exact (mix_ne_end (cz c) hv.2 hz.symm).elim
  · obtain rfl := rowX_injective G hx
    exact ⟨rfl, neg_inj.mp hy⟩
  · obtain rfl := G.next.injective (colZ_injective G hz)
    exact (rx c hx).elim
  · obtain rfl := G.next.injective (colZ_injective G hz)
    exact ⟨rfl, mix_inj (rx c) hx⟩
  · obtain rfl := G.next.injective (colZ_injective G hz)
    exact (mix_ne_end (rx c) hu.2 hx).elim
  · obtain rfl := G.next.injective (colZ_injective G hz)
    exact (rx c hx.symm).elim
  · obtain rfl := G.next.injective (colZ_injective G hz)
    exact (mix_ne_end (rx c) hv.2 hx.symm).elim
  · obtain rfl := G.next.injective (colZ_injective G hz)
    exact ⟨rfl, sub_left_inj.mp hy⟩

theorem gridPoint_lineMap (e : GridEdge G) (u : ℝ) :
    AffineMap.lineMap (gridPoint G e 0) (gridPoint G e 1) u = gridPoint G e u := by
  obtain ⟨c,k⟩ := e
  ext i
  fin_cases i <;> cases k <;>
    simp [gridPoint, AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply,
      mk_x, mk_y, mk_z, mix, smul_eq_mul] <;> ring

def block (c : G.Slot) : List (GridEdge G) := [(c,.row), (c,.down), (c,.column), (c,.up)]

def gridEdges (c : G.Slot) : List (GridEdge G) := (orbitStrands G.next c).flatMap (block G)

theorem block_vertices (c : G.Slot) :
    (block G c).map (fun e => gridPoint G e 0) = G.corners c := by
  simp [block, gridPoint, Grid.corners, mix, rowX, colZ]

theorem gridEdges_vertices (c : G.Slot) :
    (gridEdges G c).map (fun e => gridPoint G e 0) = (orbitStrands G.next c).flatMap G.corners := by
  simp [gridEdges, List.map_flatMap, block_vertices]

theorem gridEdges_follow (c : G.Slot) :
    Follows (fun e => gridPoint G e 0) (fun e => gridPoint G e 1)
      (mkR3 (rowX G c) 0 (colZ G c)) (gridEdges G c) (mkR3 (rowX G c) 0 (colZ G c)) := by
  apply (orbit_follows G.next c).flatMap (fun j => mkR3 (rowX G j) 0 (colZ G j))
  intro j _
  simp [Follows, block, gridPoint, mix]

private theorem fst_eq_of_mem_block {c : G.Slot} {e : GridEdge G} (h : e ∈ block G c) :
    e.1 = c := by
  simp only [block, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> rfl

theorem gridEdges_nodup (c : G.Slot) : (gridEdges G c).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨fun j _ => by simp [block], (orbitStrands_nodup G.next c).imp ?_⟩
  intro a b hn e ha hb
  exact hn ((fst_eq_of_mem_block G ha).symm.trans (fst_eq_of_mem_block G hb))

theorem mem_gridEdges_orbit {c : G.Slot} {e : GridEdge G} (h : e ∈ gridEdges G c) :
    G.next.SameCycle c e.1 := by
  obtain ⟨j, hj, he⟩ := List.mem_flatMap.mp h
  rw [fst_eq_of_mem_block G he]
  exact mem_orbitStrands_iff.mp hj

end

end Submission.Obl.Piccirillo__rectangularLinkOfGridReading
