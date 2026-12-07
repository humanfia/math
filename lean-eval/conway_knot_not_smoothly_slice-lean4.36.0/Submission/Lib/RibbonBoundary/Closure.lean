import Submission.Lib.BraidBands
import Submission.Lib.OrientedBraidClosure
import Submission.Lib.PolygonPresentations

/-! Trace a component by reading the crossing and closure slabs in its permutation orbit. -/

namespace Submission.Lib.RibbonBoundary

open LeanEval.KnotTheory LeanEval.KnotTheory.BraidClosure
open Submission.Lib.BraidLee Submission.Lib.BraidBands
open Submission.Lib.OrientedBraidClosure Submission.Lib.RibbonPresentation
open Function

theorem applyWord_cons (s : State) (g : ℤ) (w : List ℤ) (k : ℕ) :
    applyWord s (g :: w) k = applyWord (applyCrossing s g (-(k:ℝ)) (-((k:ℝ)+1))) w (k+1) := rfl

theorem circuit_next (w : List ℤ) (a k p : ℕ) :
    circuit w a (k+1) p = if (strandPass w p).1 = a then (strandPass w p).2
      else (strandPass w p).2 ++ circuit w a k (strandPass w p).1 := rfl

private theorem iterate_next (w : List ℤ) (k : ℕ) (s : State) :
    iterate w (k+1) s = if (onePass w s).pos = 1 then onePass w s
      else iterate w k (onePass w s) := rfl

private theorem crossing_prefix (s : State) (v : List R3) (g : ℤ) (a b : ℝ) :
    applyCrossing ⟨s.pos, v ++ s.vertices⟩ g a b =
      ⟨(applyCrossing s g a b).pos, v ++ (applyCrossing s g a b).vertices⟩ := by
  obtain ⟨p, t⟩ := s
  delta applyCrossing
  dsimp only
  split_ifs <;> simp only [List.append_assoc]

private theorem word_prefix (s : State) (v : List R3) (w : List ℤ) (k : ℕ) :
    applyWord ⟨s.pos, v ++ s.vertices⟩ w k =
      ⟨(applyWord s w k).pos, v ++ (applyWord s w k).vertices⟩ := by
  induction w generalizing s k with
  | nil => rfl
  | cons g w ih =>
    change applyWord (applyCrossing _ g _ _) w _ = _
    rw [crossing_prefix, ih]
    rfl

theorem word_endPos (s : State) (w : List ℤ) (k : ℕ) :
    (applyWord s w k).pos = endPos w s.pos := by
  induction w generalizing s k with
  | nil => rfl
  | cons g w ih =>
    rw [applyWord_cons, ih]
    apply congrArg (endPos w)
    dsimp [applyCrossing]
    split_ifs <;> rfl

theorem strandPass_endPos (w : List ℤ) (p : ℕ) :
    (strandPass w p).1 = endPos w p :=
  word_endPos _ _ _

private theorem whole_pass (w : List ℤ) (p : ℕ) (v : List R3) :
    onePass w ⟨p, v ++ [mkR3 p 0 0]⟩ =
      ⟨endPos w p, (v ++ (strandPass w p).2) ++
        (if endPos w p = 1 then [] else [mkR3 (endPos w p) 0 0])⟩ := by
  let s : State := ⟨p, [mkR3 p 0 0]⟩
  have hp := word_prefix s v w 0
  change applyWord ⟨p, v ++ [mkR3 p 0 0]⟩ w 0 = _ at hp
  delta onePass strandPass
  dsimp only
  rw [hp]
  dsimp only [s]
  rw [word_endPos]
  dsimp only
  split <;> simp [List.append_assoc]

private theorem circuit_step (w : List ℤ) (a k p : ℕ) :
    circuit w a (k+1) p = (strandPass w p).2 ++
      (if endPos w p = a then [] else circuit w a k (endPos w p)) := by
  rw [circuit_next]
  simp only [strandPass_endPos]
  split <;> simp

private theorem iterate_agrees (w : List ℤ) (p fuel : ℕ) (v : List R3)
    (hr : ∃ k, 0 < k ∧ k ≤ fuel ∧ (endPos w)^[k] p = 1) :
    (iterate w fuel ⟨p, v ++ [mkR3 p 0 0]⟩).vertices = v ++ circuit w 1 fuel p := by
  induction fuel generalizing p v with
  | zero => obtain ⟨k, hk, hk', _⟩ := hr; omega
  | succ fuel ih =>
    rw [iterate_next, whole_pass, circuit_step]
    dsimp only
    split_ifs with h
    · simp
    · obtain ⟨k, hk, hk', hk''⟩ := hr
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      have hj : 0 < j := by
        by_contra! he
        simp only [Nat.le_zero.mp he, iterate_one] at hk''
        contradiction
      rw [ih _ _ ⟨j, hj, by omega, hk''⟩, List.append_assoc]

/-- The strand permutation on the valid positions gives a return in at most n passes. -/
theorem period_pos_le {n : ℕ} (hn : 0 < n) (w : List ℤ) (hw : WordValid n w) (i : Fin n) :
    0 < minimalPeriod (endPos w) (i.val + 1) ∧ minimalPeriod (endPos w) (i.val + 1) ≤ n := by
  let e := (wordPerm hn w)⁻¹
  have he : minimalPeriod (endPos w) (i.val+1) = minimalPeriod e i := by
    apply minimalPeriod_eq_minimalPeriod_iff.mpr
    intro k
    change (endPos w)^[k] (i.val+1) = i.val+1 ↔ e^[k] i = i
    rw [endPos_iterate hn w hw k i, Nat.add_right_cancel_iff, ← Fin.ext_iff]
    rfl
  rw [he]
  exact ⟨minimalPeriod_pos_of_mem_periodicPts (e.injective.mem_periodicPts _),
    by simpa using (minimalPeriod_le_card (f := ⇑e) (x := i))⟩

private def orbitList (w : List ℤ) (p m : ℕ) : List ℕ :=
  (List.range m).map fun k => (endPos w)^[k] p

private theorem circuit_eq_orbit (w : List ℤ) (a p m fuel : ℕ)
    (hm : 0 < m) (hle : m ≤ fuel) (last : (endPos w)^[m] p = a)
    (first : ∀ j, 0 < j → j < m → (endPos w)^[j] p ≠ a) :
    circuit w a fuel p = (orbitList w p m).flatMap fun q => (strandPass w q).2 := by
  induction m generalizing p fuel with
  | zero => omega
  | succ m ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      rw [circuit_step]
      have head : orbitList w p (m+1) = p :: orbitList w (endPos w p) m := by
        simp [orbitList, List.range_succ_eq_map, Function.comp_def, iterate_succ_apply]
      rw [head, List.flatMap_cons]
      apply congrArg (_ ++ ·)
      by_cases h : m = 0
      · subst m
        simp_all [orbitList]
      · rw [ite_eq_right (show endPos w p ≠ a from first 1 Nat.zero_lt_one (by omega))]
        exact ih _ _ (by omega) (by omega) last (fun j hj hj' => first (j+1) (by omega) (by omega))

private theorem circuit_eq_cycle (w : List ℤ) (p fuel : ℕ)
    (hp : 0 < minimalPeriod (endPos w) p) (hf : minimalPeriod (endPos w) p ≤ fuel) :
    circuit w p fuel p =
      (orbitList w p (minimalPeriod (endPos w) p)).flatMap fun q => (strandPass w q).2 :=
  circuit_eq_orbit _ _ _ _ _ hp hf (iterate_minimalPeriod)
    (fun _ hj hj' => not_isPeriodicPt_of_pos_of_lt_minimalPeriod hj.ne' hj')

private theorem flatMap_rotated {α β : Type*} {l l' : List α} (h : l.IsRotated l')
    (f : α → List β) : (l.flatMap f).IsRotated (l'.flatMap f) := by
  obtain ⟨k, hk, rfl⟩ := List.isRotated_iff_mod.mp h
  rw [List.rotate_eq_drop_append_take hk, List.flatMap_append]
  conv_lhs => rw [← List.take_append_drop k l, List.flatMap_append]
  exact List.isRotated_append

theorem strands_pos (b : KnotBraid) : 0 < b.strands := by
  obtain ⟨g, hg⟩ := List.exists_mem_of_ne_nil b.word b.nonempty
  exact (b.valid g hg).1.trans (b.valid g hg).2

/-- Tracing from strand one with the challenge's accumulator reads precisely the
same oriented vertices as the component convention. -/
theorem knot_vertices (b : KnotBraid) :
    braidClosure b.strands b.word = circuit b.word 1 b.strands 1 := by
  have h := period_pos_le (strands_pos b) b.word b.valid ⟨0, strands_pos b⟩
  change 0 < minimalPeriod (endPos b.word) 1 ∧ minimalPeriod (endPos b.word) 1 ≤ b.strands at h
  have hlen : b.word.length ≠ 0 := by simpa using b.nonempty
  delta braidClosure
  rw [ite_eq_right hlen]
  exact iterate_agrees b.word 1 b.strands [] ⟨_,h.1,h.2,iterate_minimalPeriod⟩

/-- Starting at any original strand, including after adjoining unused strands, reads
the challenge polygon up to cyclic rotation of its vertex list. -/
theorem original_vertices_rotated (b : KnotBraid) (d : ℕ) (i : Fin b.strands) :
    (braidClosure b.strands b.word).IsRotated
      (vertices (withUnknots (.braid b) d) (Fin.castAdd d i)) := by
  have hn := strands_pos b
  have h₀ := period_pos_le hn b.word b.valid ⟨0, hn⟩
  change 0 < minimalPeriod (endPos b.word) 1 ∧ minimalPeriod (endPos b.word) 1 ≤ b.strands at h₀
  have hi := period_pos_le hn b.word b.valid i
  change _root_.List.IsRotated _ (if b.word = [] then _ else circuit b.word (i.val+1) (b.strands+d) (i.val+1))
  rw [ite_eq_right b.nonempty, knot_vertices, circuit_eq_cycle _ _ _ h₀.1 h₀.2,
    circuit_eq_cycle _ _ _ hi.1 (by omega)]
  apply flatMap_rotated
  apply Cycle.coe_eq_coe.mp
  change periodicOrbit (endPos b.word) 1 = periodicOrbit (endPos b.word) (i.val+1)
  obtain ⟨k, hk⟩ := b.oneComponent (i.val+1) (by omega) i.isLt
  rw [← hk, periodicOrbit_apply_iterate_eq (minimalPeriod_pos_iff_mem_periodicPts.mp h₀.1)]

/-- All original strands carry the oriented challenge polygon, with an explicit
translation of its period-one clock. -/
theorem original_component (b : KnotBraid) (d : ℕ) (i : Fin b.strands) :
    ∃ c : ℝ, ∀ t, component (withUnknots (.braid b) d) (Fin.castAdd d i) t =
      plCurve b.toPL.vertices ((t+c) * b.toPL.vertices.length) := by
  obtain ⟨k, hk⟩ := original_vertices_rotated b d i
  let P := b.toPL
  have hp : (0:ℝ) < P.vertices.length := by exact_mod_cast (by have := P.three_le; omega : 0 < P.vertices.length)
  change P.vertices.rotate k = _ at hk
  refine ⟨k / (P.vertices.length:ℝ), fun t => ?_⟩
  delta component
  simp only [← hk, List.length_rotate]
  change plCurve (Lib.PolygonPresentations.cyclic P k).vertices _ = _
  rw [Lib.PolygonPresentations.curve_cyclic]
  apply congrArg (plCurve P.vertices)
  change _ = (t + k / (P.vertices.length:ℝ)) * P.vertices.length
  field_simp

end Submission.Lib.RibbonBoundary
