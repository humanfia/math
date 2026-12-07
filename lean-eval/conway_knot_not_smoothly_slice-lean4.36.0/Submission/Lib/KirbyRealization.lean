-- Adapted from: here:o005
import Submission.Lib.KirbyRealization.RationalEdges
import Submission.Lib.PolygonSimplicity

namespace Submission.Lib.KirbyRealization

open LeanEval.KnotTheory

noncomputable section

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

private def Sample.rational (p : Sample) : KirbyBands.Point := fun i =>
  if i.val = 0 then p.x else if i.val = 1 then p.y else p.level.eval

private theorem Sample.cast_rational (p : Sample) :
    KirbyBands.realPoint p.rational = p.realize := by
  ext i
  delta KirbyBands.realPoint Sample.realize BraidClosure.mkR3
  fin_cases i <;> simp [Sample.rational, eval_cast]

/-- A rational endpoint, in the exact traversal order required by KirbyBands.Reduces. -/
def conwayLoop : KirbyBands.Loop := samples.map Sample.rational

theorem conwayLoop_vertices : conwayLoop.map KirbyBands.realPoint = conwayKnot.vertices := by
  simp [conwayLoop, samples_realize, List.map_map, Function.comp_def, Sample.cast_rational]

theorem conwayLoop_simple : KirbyBands.Simple conwayLoop :=
  (simple_iff_rationalSimple conwayLoop_vertices.symm).mp PolygonSimplicity.conway_simple

end
end Submission.Lib.KirbyRealization
