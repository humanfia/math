import Submission.Obl.Piccirillo__commonTraceAndLeeWitness.Polygon
import Submission.Lib.PolygonSimplicity

namespace Submission.Obl.Piccirillo__commonTraceAndLeeWitness

open LeanEval.KnotTheory

noncomputable section

private def form (u v w : ℝ) : R3 →L[ℝ] ℝ :=
  u • EuclideanSpace.proj 0 + v • EuclideanSpace.proj 1 + w • EuclideanSpace.proj 2

/-- Depth expressions used by the braid traversal. Interpreting the same expression
over the rationals gives an exact finite check for each linear equation. -/
private inductive Level
  | zero | bottom (k : ℕ) | high (k : ℕ) | low (k : ℕ) | closure (m : ℕ)
  deriving Inhabited

private def Level.eval {F : Type*} [Field F] : Level → F
  | .zero => 0
  | .bottom k => -((k : F) + 1)
  | .high k => -(k : F) - (-(k : F) - -((k : F) + 1)) / 4
  | .low k => -((k : F) + 1) + (-(k : F) - -((k : F) + 1)) / 4
  | .closure m => -(m : F)

private theorem eval_cast (l : Level) : ((l.eval : ℚ) : ℝ) = l.eval := by
  cases l <;> simp [Level.eval]

private structure Sample where
  x : ℕ
  y : ℕ
  level : Level
  deriving Inhabited

private def Sample.realize (p : Sample) : R3 :=
  BraidClosure.mkR3 p.x p.y p.level.eval

private def samplePass (w : List ℤ) (p : ℕ) : ℕ × List Sample := Id.run do
  let mut x := p
  let mut points := []
  for (g, k) in w.zipIdx do
    let i := g.natAbs
    let x' := if x = i then i + 1 else if x = i + 1 then i else x
    if (x = i ∧ g > 0) ∨ (x = i + 1 ∧ g < 0) then
      points := points ++ [⟨x, 1, .high k⟩, ⟨x', 1, .low k⟩]
    x := x'
    points := points ++ [⟨x, 0, .bottom k⟩]
  points := points ++ [⟨x, 100, .closure w.length⟩, ⟨x, 100, .zero⟩]
  if x ≠ 1 then points := points ++ [⟨x, 0, .zero⟩]
  return (x, points)

private def samples : List Sample := Id.run do
  let mut x := 1
  let mut points := [⟨1, 0, .zero⟩]
  for _ in [:4] do
    let pass := samplePass conwayBraidWord x
    x := pass.1
    points := points ++ pass.2
  return points

set_option maxRecDepth 10000 in
private theorem samples_realize : conwayKnot.vertices = samples.map Sample.realize := by rfl'

private def point (i : ℤ) : Sample := samples[(i % 78).toNat]?.getD default

private theorem vertex_eq (i : ℤ) : vertex conwayKnot i = (point i).realize := by
  have hlen' : samples.length = 78 := by decide +kernel
  have hlen : conwayKnot.vertices.length = 78 := by
    rw [samples_realize, List.length_map]
    exact hlen'
  have hlt : (i % 78).toNat < samples.length := by
    rw [hlen']
    omega
  unfold vertex
  simp only [hlen, Nat.cast_ofNat]
  rw [getElem_congr_coll samples_realize, List.getElem_map]
  simp [point, List.getElem?_eq_getElem hlt]

/-- Coefficients of the height coordinate for each corner in traversal order.
Corners sharing a normal use the same branch. -/
private def weights (i : ℕ) : ℚ × ℚ × ℚ :=
  match i with
  | 0 => (1, -1 / 100, 0)
  | 1 | 6 | 7 | 11 | 17 | 33 | 34 | 50 | 62 | 63 => (1, 1, 0)
  | 2 | 16 | 29 | 30 | 43 | 44 | 51 | 59 | 67 | 68 => (-1, 1, 0)
  | 3 | 31 | 36 | 45 | 52 | 60 | 69 => (-1, -1, 0)
  | 4 | 9 | 13 | 46 | 53 | 65 | 70 => (0, -3 / 4, -1)
  | 5 | 14 | 15 | 23 | 24 | 25 | 26 | 27 | 28 | 41 | 42 | 47 | 48 | 49 | 54 | 66 | 71 | 72 | 73 | 74 => (0, 0, -1)
  | 8 | 12 | 18 | 32 | 35 | 61 | 64 => (1, -1, 0)
  | 10 => (0, 3 / 4, -1)
  | 19 => (0, 1 / 100, -101 / 25)
  | 20 | 38 | 56 | 76 => (0, 1 / 100, 1 / 11)
  | 21 | 39 | 57 | 77 => (0, -1 / 100, 1 / 11)
  | 22 | 40 => (0, -1 / 100, -1)
  | 37 => (-1, 1 / 100, 0)
  | 55 | 75 => (0, 1 / 100, -1)
  | _ => (0, -1 / 100, -101 / 25)

private def value (w : ℚ × ℚ × ℚ) (p : Sample) : ℚ :=
  w.1 * p.x + w.2.1 * p.y + w.2.2 * p.level.eval

private theorem value_real (w : ℚ × ℚ × ℚ) (p : Sample) :
    form w.1 w.2.1 w.2.2 p.realize = (value w p : ℝ) := by
  change (w.1 : ℝ) * p.x + (w.2.1 : ℝ) * p.y + (w.2.2 : ℝ) * p.level.eval = _
  simp [value, eval_cast]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem heights_check : ∀ i : Fin 78,
    let w := weights i.val
    value w (point i.val) - value w (point (i.val - 1 : ℤ)) = 1 ∧
      value w (point (i.val + 1 : ℤ)) - value w (point i.val) = 1 := by
  decide +kernel

private theorem conway_heights :
    ∀ i : Fin conwayKnot.vertices.length, hasHeight conwayKnot i.val := by
  change ∀ i : Fin 78, _
  intro i
  let w := weights i.val
  refine ⟨form w.1 w.2.1 w.2.2, ?_⟩
  rw [map_sub, map_sub, vertex_eq, vertex_eq, vertex_eq, value_real, value_real, value_real]
  exact_mod_cast heights_check i

/-- The exact 78-vertex braid closure in the challenge has a smooth representative. -/
theorem conway_hasSmoothRepresentative :
    ∃ C : Knot, conwayKnot.HasSmoothRepresentative C :=
  representative_of_heights conwayKnot Lib.PolygonSimplicity.conway_simple conway_heights

end
end Submission.Obl.Piccirillo__commonTraceAndLeeWitness
