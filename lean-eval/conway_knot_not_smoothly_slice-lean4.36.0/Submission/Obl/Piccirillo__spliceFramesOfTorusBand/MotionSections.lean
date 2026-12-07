import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.IntegerMovie
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.IntegerMotion
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.AffineKnotMovie

namespace Submission.Obl.Piccirillo__spliceFramesOfTorusBand
open Submission.Lib.KirbyBands
private theorem perm_edges_rot (p : Loop) (i : ℕ) : (edges (p.rotate i)).Perm (edges p) := by
  have h := List.zipWith_rotate_distrib Prod.mk p (p.rotate 1) i (by simp)
  simp only [List.rotate_rotate,Nat.add_comm 1 i] at h
  simpa [edges_zip,List.zip_eq_zipWith,List.rotate_rotate,←h] using (edges p).rotate_perm i
theorem reverse_perm_edges (p : Loop) : (edges p.reverse).Perm ((edges p).map Prod.swap) := by
  cases p with
  | nil => rfl
  | cons a p =>
    have h : edges (a::p.reverse) = ((edges (a::p)).map Prod.swap).reverse := by
      delta edges
      rw [List.zip_swap]
      simp [List.rotate_cons_succ,List.zip_eq_zipWith,
        List.reverse_zipWith (show (p++[a]).length = (a::p).length by simp)]
    rw [List.reverse_cons]
    have rot : (a::p.reverse).rotate 1 = p.reverse++[a] := by simp [List.rotate_cons_succ]
    rw [←rot]
    exact (perm_edges_rot _ _).trans (h ▸ List.reverse_perm _)

theorem section_of_ordinary {p q : Loop} (hp : Simple p) (m : Ordinary p q) : Section p q := by
  obtain ⟨rev,hq⟩ := LinearMotion.reverse_with_simple hp m
  exact ⟨fun _ => ⟨m,hq⟩, fun _ => ⟨rev,hp⟩⟩

theorem linear_section {p q : Loop} {rows : List ℕ}
    (checked : LinearMotion.checkLoops p q rows = true) : Section p q :=
  section_of_ordinary (LinearMotion.checked checked).2.1 (LinearMotion.steps_of_check checked)

theorem integer_section {p q : List Vertex} {rows : List ℕ}
    (checked : IntegerMotion.check p q rows = true) :
    Section (p.map Vertex.point) (q.map Vertex.point) := by
  obtain ⟨hm,hp,hq⟩ := IntegerMotion.checked checked
  exact section_of_ordinary hp (LinearMotion.steps_of_motion hp hq hm)

/-- Change coordinates and align the cyclic order with the synchronized drawing. -/
theorem prepare_motion {p q r : Loop} (initialSection : Section p q) (hp : Simple p)
    (rows : List AffineKnotMovie.Row) (valid : rows.all AffineKnotMovie.Row.valid = true)
    (reverse : Bool) (finish : AffineKnotMovie.run q rows = if reverse then r.reverse else r)
    (hr : Simple r) : Section p r := by
  obtain ⟨pq,hq⟩ := initialSection.1 hp
  obtain ⟨qr,_⟩ := AffineKnotMovie.run_steps rows valid hq
  apply section_of_ordinary hp
  cases reverse with
  | false =>
    rw [finish] at qr
    exact pq.trans qr
  | true =>
    rw [finish] at qr
    exact (pq.trans qr).trans (LinearMotion.reversed_edges hr (reverse_perm_edges r))

end Submission.Obl.Piccirillo__spliceFramesOfTorusBand
