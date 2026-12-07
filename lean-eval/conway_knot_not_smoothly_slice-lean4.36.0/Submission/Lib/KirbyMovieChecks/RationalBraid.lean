-- Adapted from: here:o018
import Submission.Lib.BraidLee
import Submission.Lib.KirbyBands

namespace Submission.Lib.KirbyMovieChecks

open LeanEval.KnotTheory Submission.Lib.KirbyBands

namespace RationalBraid

structure State where
  pos : ℕ
  vertices : Loop

private def vertex (x : ℕ) (y z : ℚ) : Point := ![(x : ℚ),y,z]

noncomputable def State.real (s : State) : BraidClosure.State :=
  ⟨s.pos, s.vertices.map realPoint⟩

private theorem vertex_cast (x : ℕ) (y z : ℚ) :
    realPoint (vertex x y z) = BraidClosure.mkR3 x y z := by
  delta realPoint BraidClosure.mkR3
  ext i
  fin_cases i <;> simp [vertex]

def crossing (s : State) (g : ℤ) (k : ℕ) : State :=
  let i := g.natAbs
  let q := if s.pos = i then i+1 else if s.pos = i+1 then i else s.pos
  let top : ℚ := -(k : ℚ)
  let bot : ℚ := -((k : ℚ)+1)
  let mid := if (s.pos = i ∧ 0 < g) ∨ (s.pos = i+1 ∧ g < 0) then
    [vertex s.pos 1 (top - (top-bot)/4), vertex q 1 (bot + (top-bot)/4)] else []
  ⟨q, s.vertices ++ mid ++ [vertex q 0 bot]⟩

theorem crossing_cast {s : State} {g : ℤ} {k : ℕ} (hg : g ≠ 0) :
    (crossing s g k).real =
    BraidClosure.applyCrossing s.real g (-(k : ℝ)) (-((k : ℝ)+1)) := by
  delta BraidClosure.applyCrossing
  by_cases h : s.pos = g.natAbs
  · rcases lt_or_gt_of_ne hg with hs | hs <;>
      simp [crossing, State.real, h, hs, hs.not_gt, vertex_cast]
  · by_cases h' : s.pos = g.natAbs + 1
    · rcases lt_or_gt_of_ne hg with hs | hs <;>
        simp [crossing, State.real, h', hs, hs.not_gt, vertex_cast]
    · simp [crossing, State.real, h, h', vertex_cast]

def word (s : State) : List ℤ → ℕ → State
  | [], _ => s
  | g :: gs, k => word (crossing s g k) gs (k+1)

theorem word_cast (w : List ℤ) (hw : ∀ g ∈ w, g ≠ 0) (s : State) (k : ℕ) :
    (word s w k).real = BraidClosure.applyWord s.real w k := by
  induction w generalizing s k with
  | nil => rfl
  | cons g gs ih =>
    change (word (crossing s g k) gs (k+1)).real =
      BraidClosure.applyWord (BraidClosure.applyCrossing s.real g (-(k : ℝ)) (-((k : ℝ)+1))) gs (k+1)
    rw [ih (fun g h => hw g (List.mem_cons_of_mem _ h)), crossing_cast (hw g List.mem_cons_self)]

def pass (w : List ℤ) (s : State) : State :=
  let t := word s w 0
  let arc := [vertex t.pos 100 (-(w.length : ℚ)), vertex t.pos 100 0] ++
    (if t.pos = 1 then [] else [vertex t.pos 0 0])
  ⟨t.pos, t.vertices ++ arc⟩

theorem pass_cast (w : List ℤ) (hw : ∀ g ∈ w, g ≠ 0) (s : State) :
    (pass w s).real = BraidClosure.onePass w s.real := by
  delta BraidClosure.onePass
  rw [← word_cast w hw s 0]
  by_cases h : (word s w 0).pos = 1 <;> simp [pass, h, State.real, vertex_cast]

def iterate (w : List ℤ) : ℕ → State → State
  | 0, s => s
  | n+1, s => let t := pass w s; if t.pos = 1 then t else iterate w n t

theorem iterate_cast (w : List ℤ) (hw : ∀ g ∈ w, g ≠ 0) (n : ℕ) (s : State) :
    (iterate w n s).real = BraidClosure.iterate w n s.real := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    change (if (pass w s).pos = 1 then pass w s else iterate w n (pass w s)).real =
      (if (BraidClosure.onePass w s.real).pos = 1 then BraidClosure.onePass w s.real
       else BraidClosure.iterate w n (BraidClosure.onePass w s.real))
    rw [← pass_cast w hw s]
    by_cases h : (pass w s).pos = 1
    · simp [State.real, h]
    · simpa only [show (pass w s).real.pos = (pass w s).pos from rfl, h, ite_false] using ih (pass w s)

/-- Rational vertices in the exact order of the frozen braid traversal. -/
def closure (n : ℕ) (w : List ℤ) : Loop :=
  if w.length = 0 then [vertex 0 0 0, vertex 1 0 0, vertex 0 1 0]
  else (iterate w n ⟨1, [vertex 1 0 0]⟩).vertices

theorem closure_vertices (n : ℕ) (w : List ℤ) (hw : ∀ g ∈ w, g ≠ 0) :
    (closure n w).map realPoint = braidClosure n w := by
  delta braidClosure
  by_cases h : w.length = 0
  · simp [closure, h, vertex_cast]
  · simpa [closure, h, State.real, vertex_cast] using
      congrArg BraidClosure.State.vertices (iterate_cast w hw n ⟨1, [vertex 1 0 0]⟩)

theorem braid_vertices (b : Submission.Lib.BraidLee.KnotBraid) :
    (closure b.strands b.word).map realPoint = b.toPL.vertices := by
  apply closure_vertices
  intro g h hg
  have hn := (b.valid g h).1
  simp [hg] at hn

end RationalBraid
end Submission.Lib.KirbyMovieChecks
