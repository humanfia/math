import Submission.Lib.KirbyMovieChecks.RationalBraid
import Submission.Obl.Piccirillo__shearedGridToBraidClosure.IntegerTracks

/-! The rational braid closure has integral coordinates after multiplication by four.
The list below emits the vertices for one generator at a time. -/
namespace Submission.Obl.Piccirillo__shearedGridToBraidClosure.QuarterClosure

open Submission.Lib KirbyBands KirbyMovieChecks IntegerTracks

private def point (v : Vec) := v.point 4

private def vertex (x : ℕ) (y z : ℤ) : Vec := ⟨4*(x:ℤ),y,z⟩

private theorem vertex_point (x : ℕ) (y z : ℤ) :
    point (vertex x y z) = ![(x:ℚ), (y:ℚ)/4, (z:ℚ)/4] := by
  ext i
  fin_cases i <;> norm_num [point, vertex, Vec.point]

private def crossing (p : ℕ) (g : ℤ) (k : ℕ) : ℕ × List Vec :=
  let i := g.natAbs
  let q := if p = i then i+1 else if p = i+1 then i else p
  let top : ℤ := -4*(k:ℤ)
  let bot : ℤ := -4*((k:ℤ)+1)
  let mid := if (p = i ∧ 0 < g) ∨ (p = i+1 ∧ g < 0) then
    [vertex p 4 (top-1), vertex q 4 (bot+1)] else []
  (q, mid ++ [vertex q 0 bot])

private theorem crossing_spec (p : ℕ) (vs : Loop) (g : ℤ) (k : ℕ) :
    RationalBraid.crossing ⟨p,vs⟩ g k =
      ⟨(crossing p g k).1, vs ++ (crossing p g k).2.map point⟩ := by
  let i := g.natAbs
  let q := if p = i then i+1 else if p = i+1 then i else p
  let t := -(k:ℚ)
  let b := -((k:ℚ)+1)
  let up := (p = i ∧ 0 < g) ∨ (p = i+1 ∧ g < 0)
  change (⟨q, (vs ++ (if up then [![((p:ℕ):ℚ),1,t-(t-b)/4], ![((q:ℕ):ℚ),1,b+(t-b)/4]] else [])) ++
      [![((q:ℕ):ℚ),0,b]]⟩ : RationalBraid.State) =
    ⟨q, vs ++ ((if up then [vertex p 4 (-4*(k:ℤ)-1), vertex q 4 (-4*((k:ℤ)+1)+1)] else []) ++
      [vertex q 0 (-4*((k:ℤ)+1))]).map point⟩
  by_cases h : up <;>
    (simp [h, vertex_point, t, b, List.append_assoc] <;> ring_nf <;> simp)

private def word : List ℤ → ℕ → ℕ → ℕ × List Vec
  | [], p, _ => (p, [])
  | g :: gs, p, k =>
    let head := crossing p g k
    let tail := word gs head.1 (k+1)
    (tail.1, head.2 ++ tail.2)

private theorem word_spec (w : List ℤ) (p k : ℕ) (vs : Loop) :
    RationalBraid.word ⟨p,vs⟩ w k = ⟨(word w p k).1, vs ++ (word w p k).2.map point⟩ := by
  induction w generalizing p k vs with
  | nil => simp [RationalBraid.word, word]
  | cons g gs ih =>
    unfold RationalBraid.word
    rw [crossing_spec, ih]
    simp [word, List.append_assoc]

private def returnArc (p n : ℕ) : List Vec :=
  [vertex p 400 (-4*(n:ℤ)), vertex p 400 0] ++ if p = 1 then [] else [vertex p 0 0]

private def pass (w : List ℤ) (p : ℕ) : ℕ × List Vec :=
  let result := word w p 0
  (result.1, result.2 ++ returnArc result.1 w.length)

private theorem pass_spec (w : List ℤ) (p : ℕ) (vs : Loop) :
    RationalBraid.pass w ⟨p,vs⟩ = ⟨(pass w p).1, vs ++ (pass w p).2.map point⟩ := by
  unfold RationalBraid.pass pass
  rw [word_spec]
  let q := (word w p 0).1
  let arc := (word w p 0).2.map point
  change (⟨q, (vs ++ arc) ++ ([![((q:ℕ):ℚ),100,-(w.length:ℚ)], ![((q:ℕ):ℚ),100,0]] ++
    (if q = 1 then [] else [![((q:ℕ):ℚ),0,0]]))⟩ : RationalBraid.State) =
    ⟨q, vs ++ ((word w p 0).2 ++ returnArc q w.length).map point⟩
  by_cases h : q = 1 <;> simp [returnArc, h, arc, vertex_point, List.append_assoc] <;> ring_nf <;> simp

private def walk (w : List ℤ) : ℕ → ℕ → List Vec
  | 0, _ => []
  | n+1, p =>
    let step := pass w p
    if step.1 = 1 then step.2 else step.2 ++ walk w n step.1

private theorem walk_spec (w : List ℤ) (n p : ℕ) (vs : Loop) :
    (RationalBraid.iterate w n ⟨p,vs⟩).vertices = vs ++ (walk w n p).map point := by
  induction n generalizing p vs with
  | zero => simp [RationalBraid.iterate, walk]
  | succ n ih =>
    unfold RationalBraid.iterate walk
    rw [pass_spec]
    by_cases h : (pass w p).1 = 1 <;> simp [h, ih, List.append_assoc]

def vertices (n : ℕ) (w : List ℤ) : List Vec := vertex 1 0 0 :: walk w n 1

theorem vertices_eq (n : ℕ) (w : List ℤ) (hw : w ≠ []) :
    (vertices n w).map (fun v => v.point 4) = RationalBraid.closure n w := by
  have hlen : w.length ≠ 0 := by simpa using hw
  rw [RationalBraid.closure, ite_eq_right hlen, walk_spec]
  change point (vertex 1 0 0) :: (walk w n 1).map point = ![1,0,0] :: (walk w n 1).map point
  rw [vertex_point]
  norm_num

end Submission.Obl.Piccirillo__shearedGridToBraidClosure.QuarterClosure
