import ChallengeDeps
import Mathlib.Data.List.Rotate

-- Adapted from: here:root
-- x0001, finite edge criterion and Conway certificate at commit 175902b.

namespace Submission.Lib.PolygonSimplicity

open LeanEval.KnotTheory

/-- Integer coordinates for a point whose depth is measured in quarter units. -/
structure GridPoint where
  x : ℤ
  y : ℤ
  z4 : ℤ

noncomputable def GridPoint.realize (p : GridPoint) : R3 :=
  BraidClosure.mkR3 p.x p.y ((p.z4 : ℝ) / 4)

abbrev Edge := GridPoint × GridPoint

private inductive Projection
  | x | y | z4 | yz

private def projections : List Projection := [.x, .y, .z4, .yz]

private def Projection.grid : Projection → GridPoint → ℤ
  | .x, p => p.x
  | .y, p => p.y
  | .z4, p => p.z4
  | .yz, p => p.y + p.z4

private noncomputable def Projection.real : Projection → R3 → ℝ
  | .x, p => p 0
  | .y, p => p 1
  | .z4, p => 4 * p 2
  | .yz, p => p 1 + 4 * p 2

private noncomputable def Edge.atParam (e : Edge) (u : ℝ) : R3 :=
  (1-u) • e.1.realize + u • e.2.realize

private theorem mkR3_eq (x y z : ℝ) : BraidClosure.mkR3 x y z =
    WithLp.toLp 2 (fun i : Fin 3 => if i.val = 0 then x else if i.val = 1 then y else z) := rfl

private theorem Projection.real_atParam (d : Projection) (e : Edge) (u : ℝ) :
    d.real (e.atParam u) = (1-u) * d.grid e.1 + u * d.grid e.2 := by
  cases d <;>
    norm_num [Projection.real, Projection.grid, Edge.atParam, GridPoint.realize,
      mkR3_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring

def regularEdge (e : Edge) : Bool :=
  projections.any fun d => decide (d.grid e.1 ≠ d.grid e.2)

private theorem edge_injective {e : Edge} (he : regularEdge e = true) :
    Function.Injective e.atParam := by
  obtain ⟨d, _, hd⟩ := List.any_eq_true.mp he
  have hd' : (d.grid e.1 : ℝ) ≠ d.grid e.2 := by exact_mod_cast of_decide_eq_true hd
  intro u v huv
  have h := congrArg d.real huv
  simp only [Projection.real_atParam] at h
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (u-v) * ((d.grid e.1 : ℝ) - d.grid e.2) = 0 by
    linarith only [h])).resolve_right (sub_ne_zero.mpr hd')

/-- In this projection, the first segment starts strictly below the second.
The four endpoint comparisons suffice because both terminal endpoints are excluded. -/
private def leftOf (d : Projection) (e f : Edge) : Bool :=
  let a := d.grid e.1
  let b := d.grid e.2
  let c := d.grid f.1
  let g := d.grid f.2
  decide (a < c ∧ a ≤ g ∧ b ≤ c ∧ b ≤ g)

def separateEdges (e f : Edge) : Bool :=
  projections.any fun d => leftOf d e f || leftOf d f e

private theorem leftOf_strict {d : Projection} {e f : Edge} {u v : ℝ}
    (hu : u ∈ Set.Ico (0 : ℝ) 1) (hv : v ∈ Set.Ico (0 : ℝ) 1)
    (h : leftOf d e f = true) : d.real (e.atParam u) < d.real (f.atParam v) := by
  obtain ⟨hac, hag, hbc, hbg⟩ := of_decide_eq_true h
  let a : ℝ := d.grid e.1
  let b : ℝ := d.grid e.2
  let c : ℝ := d.grid f.1
  let g : ℝ := d.grid f.2
  have hac' : a < c := by dsimp [a, c]; exact_mod_cast hac
  have hag' : a ≤ g := by dsimp [a, g]; exact_mod_cast hag
  have hbc' : b ≤ c := by dsimp [b, c]; exact_mod_cast hbc
  have hbg' : b ≤ g := by dsimp [b, g]; exact_mod_cast hbg
  have hu' := sub_pos.mpr hu.2
  have hv' := sub_pos.mpr hv.2
  let x := (1-u)*a + u*b
  have hxc : x < c := by
    dsimp [x]
    nlinarith only [mul_pos hu' (sub_pos.mpr hac'), mul_nonneg hu.1 (sub_nonneg.mpr hbc')]
  have hxg : x ≤ g := by
    dsimp [x]
    nlinarith only [mul_nonneg hu'.le (sub_nonneg.mpr hag'), mul_nonneg hu.1 (sub_nonneg.mpr hbg')]
  rw [Projection.real_atParam, Projection.real_atParam]
  change x < (1-v)*c + v*g
  nlinarith only [mul_pos hv' (sub_pos.mpr hxc), mul_nonneg hv.1 (sub_nonneg.mpr hxg)]

private theorem disjoint_edges {e f : Edge} {u v : ℝ}
    (hu : u ∈ Set.Ico (0 : ℝ) 1) (hv : v ∈ Set.Ico (0 : ℝ) 1)
    (h : separateEdges e f = true) : e.atParam u ≠ f.atParam v := by
  obtain ⟨d, _, hor⟩ := List.any_eq_true.mp h
  simp only [Bool.or_eq_true] at hor
  rcases hor with hef | hfe
  · exact fun heq => (leftOf_strict hu hv hef).ne (congrArg d.real heq)
  · exact fun heq => (leftOf_strict hv hu hfe).ne (congrArg d.real heq.symm)

def closedEdges (vs : List GridPoint) : List Edge := vs.zip (vs.rotate 1)

private theorem closedEdges_length (vs : List GridPoint) : (closedEdges vs).length = vs.length := by
  simp [closedEdges]

private theorem curve_at_edge {vs : List GridPoint} {t : ℝ}
    (ht : t ∈ Set.Ico (0 : ℝ) (vs.length : ℝ)) :
    plCurve (vs.map GridPoint.realize) t =
      ((closedEdges vs)[⌊t⌋₊]'(by rw [closedEdges_length]; exact (Nat.floor_lt ht.1).mpr ht.2)
        ).atParam (t - ⌊t⌋₊) := by
  have hn' : (0 : ℝ) < vs.length := lt_of_le_of_lt ht.1 ht.2
  have hn : 0 < vs.length := by exact_mod_cast hn'
  have hdiv : ⌊t / (vs.length : ℝ)⌋ = 0 :=
    Int.floor_eq_zero_iff.mpr ⟨div_nonneg ht.1 hn'.le, (div_lt_one hn').mpr ht.2⟩
  have hi : ⌊t⌋₊ < vs.length := (Nat.floor_lt ht.1).mpr ht.2
  delta plCurve
  simp [hn.ne', hdiv, Int.floor_toNat, Nat.mod_eq_of_lt hi, closedEdges,
    List.getElem_rotate, List.getElem_zip, Edge.atParam]

/-- A finite integer certificate for injectivity of the real parametrization on one period. -/
theorem simple_of_edges (K : PLKnot) (vs : List GridPoint)
    (hvs : K.vertices = vs.map GridPoint.realize)
    (hreg : (closedEdges vs).all regularEdge = true)
    (hsep : (closedEdges vs).Pairwise (fun e f => separateEdges e f = true)) :
    K.IsSimple := by
  intro s t hs ht hst
  rw [hvs, List.length_map] at hs ht
  rw [hvs, curve_at_edge hs, curve_at_edge ht] at hst
  have index_lt {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) (vs.length : ℝ)) :
      ⌊r⌋₊ < (closedEdges vs).length := by
    rw [closedEdges_length]
    exact (Nat.floor_lt hr.1).mpr hr.2
  have frac_mem {r : ℝ} (hr : 0 ≤ r) : r - ⌊r⌋₊ ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (Nat.floor_le hr), by linarith only [Nat.lt_floor_add_one r]⟩
  rcases lt_trichotomy ⌊s⌋₊ ⌊t⌋₊ with hlt | heq | hgt
  · exact (disjoint_edges (frac_mem hs.1) (frac_mem ht.1)
      (List.pairwise_iff_getElem.mp hsep _ _ (index_lt hs) (index_lt ht) hlt) hst).elim
  · have hedges : (closedEdges vs)[⌊s⌋₊]'(index_lt hs) = (closedEdges vs)[⌊t⌋₊]'(index_lt ht) :=
      by simp only [heq]
    rw [hedges] at hst
    have hfrac := edge_injective (List.all_eq_true.mp hreg _
      (List.getElem_mem (index_lt ht))) hst
    rw [heq] at hfrac
    exact sub_left_inj.mp hfrac
  · exact (disjoint_edges (frac_mem ht.1) (frac_mem hs.1)
      (List.pairwise_iff_getElem.mp hsep _ _ (index_lt ht) (index_lt hs) hgt) hst.symm).elim

/-- The coordinates encountered in order when tracing the four braid strands.
The third entry is four times the height in the braid box. -/
private def conwayVertices : List GridPoint :=
  [ ⟨1, 0, 0⟩, ⟨2, 0, -4⟩, ⟨2, 1, -5⟩, ⟨1, 1, -7⟩, ⟨1, 0, -8⟩,
    ⟨1, 0, -12⟩, ⟨2, 0, -16⟩, ⟨2, 1, -17⟩, ⟨3, 1, -19⟩, ⟨3, 0, -20⟩,
    ⟨3, 0, -24⟩, ⟨3, 1, -25⟩, ⟨4, 1, -27⟩, ⟨4, 0, -28⟩, ⟨4, 0, -32⟩,
    ⟨4, 0, -36⟩, ⟨3, 0, -40⟩, ⟨3, 1, -41⟩, ⟨4, 1, -43⟩, ⟨4, 0, -44⟩,
    ⟨4, 100, -44⟩, ⟨4, 100, 0⟩, ⟨4, 0, 0⟩, ⟨4, 0, -4⟩, ⟨4, 0, -8⟩,
    ⟨4, 0, -12⟩, ⟨4, 0, -16⟩, ⟨4, 0, -20⟩, ⟨4, 0, -24⟩, ⟨3, 0, -28⟩,
    ⟨3, 1, -29⟩, ⟨2, 1, -31⟩, ⟨2, 0, -32⟩, ⟨3, 0, -36⟩, ⟨3, 1, -37⟩,
    ⟨4, 1, -39⟩, ⟨4, 0, -40⟩, ⟨3, 0, -44⟩, ⟨3, 100, -44⟩, ⟨3, 100, 0⟩,
    ⟨3, 0, 0⟩, ⟨3, 0, -4⟩, ⟨3, 0, -8⟩, ⟨2, 0, -12⟩, ⟨2, 1, -13⟩,
    ⟨1, 1, -15⟩, ⟨1, 0, -16⟩, ⟨1, 0, -20⟩, ⟨2, 0, -24⟩, ⟨2, 0, -28⟩,
    ⟨3, 0, -32⟩, ⟨3, 1, -33⟩, ⟨2, 1, -35⟩, ⟨2, 0, -36⟩, ⟨2, 0, -40⟩,
    ⟨2, 0, -44⟩, ⟨2, 100, -44⟩, ⟨2, 100, 0⟩, ⟨2, 0, 0⟩, ⟨2, 1, -1⟩,
    ⟨1, 1, -3⟩, ⟨1, 0, -4⟩, ⟨2, 0, -8⟩, ⟨2, 1, -9⟩, ⟨3, 1, -11⟩,
    ⟨3, 0, -12⟩, ⟨3, 0, -16⟩, ⟨2, 0, -20⟩, ⟨2, 1, -21⟩, ⟨1, 1, -23⟩,
    ⟨1, 0, -24⟩, ⟨1, 0, -28⟩, ⟨1, 0, -32⟩, ⟨1, 0, -36⟩, ⟨1, 0, -40⟩,
    ⟨1, 0, -44⟩, ⟨1, 100, -44⟩, ⟨1, 100, 0⟩ ]

/-- Evaluate each height using the expressions occurring in the braid traversal. -/
private noncomputable def traversalPoint (p : GridPoint) : R3 :=
  let k := p.z4.natAbs / 4
  let top := -(k : ℝ)
  let bot := -((k : ℝ) + 1)
  let z :=
    if p.z4.natAbs % 4 = 1 then top - (top - bot) / 4
    else if p.z4.natAbs % 4 = 3 then bot + (top - bot) / 4
    else if k = 0 then 0
    else if p.y = 100 then top
    else -(((k-1 : ℕ) : ℝ) + 1)
  BraidClosure.mkR3 p.x p.y z

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
private theorem conway_vertices_eq :
    conwayKnot.vertices = conwayVertices.map GridPoint.realize := by
  change conwayVertices.map traversalPoint = _
  norm_num [conwayVertices, traversalPoint, GridPoint.realize]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem conway_simple : conwayKnot.IsSimple := by
  apply simple_of_edges _ _ conway_vertices_eq
  · decide +kernel
  · decide +kernel

end Submission.Lib.PolygonSimplicity
