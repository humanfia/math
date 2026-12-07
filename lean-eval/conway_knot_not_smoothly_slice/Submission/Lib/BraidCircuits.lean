-- Adapted from: here:o031
import Submission.Lib.RibbonBoundary
import Submission.Lib.OrientedPolygonMoves

namespace Submission.Lib.BraidCircuits

open LeanEval.KnotTheory LeanEval.KnotTheory.BraidClosure
open Submission.Lib.RibbonPresentation Submission.Lib.OrientedBraidClosure
open Submission.Lib.BraidLee Submission.Lib.BraidBands
open Equiv Equiv.Perm

def traversalPerm (d : Diagram) (hd : d.Valid) : Perm (Fin d.strands) :=
  (wordPerm hd.1 d.word)⁻¹

theorem strandPass_pos {d : Diagram} (hd : d.Valid) (i : Fin d.strands) :
    (strandPass d.word (i.val + 1)).1 = (traversalPerm d hd i).val + 1 := by
  rw [Submission.Lib.RibbonBoundary.strandPass_endPos]
  exact endPos_eq_perm hd.1 d.word hd.2 i

/-- Enumerate the strands of one component, listing a fixed strand once. -/
noncomputable def orbitStrands {n : ℕ} (p : Perm (Fin n)) (i : Fin n) : List (Fin n) :=
  if p i = i then [i] else p.toList i

theorem orbitStrands_nodup {n : ℕ} (p : Perm (Fin n)) (i : Fin n) : (orbitStrands p i).Nodup := by
  unfold orbitStrands
  split <;> simp [nodup_toList]

theorem mem_orbitStrands_iff {n : ℕ} {p : Perm (Fin n)} {i j : Fin n} :
    j ∈ orbitStrands p i ↔ p.SameCycle i j := by
  unfold orbitStrands
  split_ifs with h
  · simp only [List.mem_singleton]
    exact ⟨fun e => e ▸ SameCycle.refl p i, fun e => (e.eq_of_left h).symm⟩
  · simp [mem_toList_iff, mem_support.mpr h]

theorem orbitStrands_rotated {n : ℕ} {p : Perm (Fin n)} {i j : Fin n} (h : p.SameCycle i j) :
    (orbitStrands p i).IsRotated (orbitStrands p j) := by
  by_cases hi : p i = i
  · have e := h.eq_of_left hi
    subst j
    exact .refl _
  · have hj := mem_support.mp (h.mem_support_iff.mp (mem_support.mpr hi))
    simpa [orbitStrands, hi, hj] using h.toList_isRotated

noncomputable def passVertices (d : Diagram) (i : Fin d.strands) : List R3 :=
  (strandPass d.word (i.val + 1)).2

private theorem walk_until_return (d : Diagram) (hd : d.Valid) (i : Fin d.strands)
    (k fuel : ℕ) (j : Fin d.strands) (hpos : 0 < k) (hle : k ≤ fuel)
    (hclosed : ((traversalPerm d hd ^ k) j) = i)
    (hfirst : ∀ m, 0 < m → m < k → ((traversalPerm d hd ^ m) j) ≠ i) :
    circuit d.word (i.val + 1) fuel (j.val + 1) =
      (List.iterate (traversalPerm d hd) j k).flatMap (passVertices d) := by
  let p := traversalPerm d hd
  induction k generalizing j fuel with
  | zero => omega
  | succ k ih =>
    obtain ⟨f, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show fuel ≠ 0 by omega)
    change (if (strandPass d.word (j.val + 1)).1 = i.val + 1 then passVertices d j else
      passVertices d j ++ circuit d.word (i.val + 1) f (strandPass d.word (j.val + 1)).1) = _
    rw [strandPass_pos hd]
    cases k with
    | zero =>
      simp only [zero_add, pow_one] at hclosed
      simp [hclosed]
    | succ k =>
      have hn : p j ≠ i := by simpa [p] using hfirst 1 (by decide) (by omega)
      have hval : (p j).val + 1 ≠ i.val + 1 := fun e => hn (Fin.ext (Nat.add_right_cancel e))
      rw [ite_eq_right hval, List.iterate, List.flatMap_cons]
      congr 1
      apply ih f (p j) (by omega) (by omega)
      · simpa only [p, pow_succ, mul_apply] using hclosed
      · intro m hm hlt
        simpa only [p, pow_succ, mul_apply] using hfirst (m + 1) (by omega) (by omega)

theorem circuit_eq_passes {d : Diagram} (hd : d.Valid) (i : Fin d.strands) :
    circuit d.word (i.val + 1) d.strands (i.val + 1) =
      (orbitStrands (traversalPerm d hd) i).flatMap (passVertices d) := by
  let p := traversalPerm d hd
  change _ = (orbitStrands p i).flatMap _
  by_cases hi : p i = i
  · have e : orbitStrands p i = List.iterate p i 1 := by simp [orbitStrands, hi]
    rw [e]
    exact walk_until_return d hd i 1 _ i (by decide) hd.1 (by simpa [p] using hi)
      (fun m hm hlt => by omega)
  · have hh := mem_support.mpr hi
    have hlen := length_toList_pos_of_mem_support p i hh
    have hcycle := isCycle_cycleOf p hi
    have period : (p ^ (p.toList i).length) i = i := by
      rw [← cycleOf_pow_apply_self, length_toList, ← hcycle.orderOf, pow_orderOf_eq_one, one_apply]
    have ht : ∀ m, 0 < m → m < (p.toList i).length → (p ^ m) i ≠ i := by
      intro m hm hlt he
      have he' : (p.toList i)[m] = (p.toList i)[0] := by
        rw [getElem_toList, toList_getElem_zero p i hh, he]
      exact (Nat.ne_of_gt hm) ((nodup_toList p i).getElem_inj_iff.mp he')
    have hle : (p.toList i).length ≤ d.strands := by
      rw [length_toList]
      simpa using Finset.card_le_univ (p.cycleOf i).support
    simpa only [orbitStrands, ite_eq_right hi, length_toList, Equiv.Perm.toList, List.length_iterate] using
      walk_until_return d hd i _ _ i hlen hle period ht

theorem vertices_eq_passes {d : Diagram} (hd : d.Valid) (hw : d.word ≠ []) (i : Fin d.strands) :
    vertices d i = (orbitStrands (traversalPerm d hd) i).flatMap (passVertices d) := by
  delta vertices
  rw [ite_eq_right hw]
  exact circuit_eq_passes hd i

private theorem rotated_flatMap {α β : Type*} {l m : List α} (h : l.IsRotated m)
    (f : α → List β) : (l.flatMap f).IsRotated (m.flatMap f) := by
  obtain ⟨k, hk, rfl⟩ := List.isRotated_iff_mod.mp h
  rw [List.rotate_eq_drop_append_take hk, List.flatMap_append]
  conv_lhs => rw [← List.take_append_drop k l, List.flatMap_append]
  exact List.isRotated_append

theorem vertices_rotated_of_sameCycle {d : Diagram} (hd : d.Valid) {i j : Fin d.strands}
    (h : (traversalPerm d hd).SameCycle i j) : (vertices d i).IsRotated (vertices d j) := by
  by_cases he : d.word = []
  · have hp : traversalPerm d hd = 1 := by simp only [traversalPerm, he, wordPerm_nil, inv_one]
    rw [hp, sameCycle_one] at h
    subst j
    exact .refl _
  · rw [vertices_eq_passes hd he i, vertices_eq_passes hd he j]
    exact rotated_flatMap (orbitStrands_rotated h) _

private theorem crossing_prefix_length (s : State) (g : ℤ) (t b : ℝ) :
    s.vertices.length ≤ (applyCrossing s g t b).vertices.length := by
  delta applyCrossing
  dsimp only
  split_ifs <;> simp

private theorem word_prefix_length (s : State) (w : List ℤ) (k : ℕ) :
    s.vertices.length ≤ (applyWord s w k).vertices.length := by
  induction w generalizing s k with
  | nil => rfl
  | cons g w ih => exact (crossing_prefix_length s g _ _).trans (ih _ _)

theorem three_le_vertices (d : Diagram) (i : Fin d.strands) : 3 ≤ (vertices d i).length := by
  delta vertices
  split
  · exact (by decide : 3 ≤ 4)
  · let initial : State := ⟨i.val + 1, [mkR3 (i.val + 1 : ℕ) 0 0]⟩
    have hlen := word_prefix_length initial d.word 0
    have hp : 3 ≤ (strandPass d.word (i.val + 1)).2.length := by
      change 1 ≤ (applyWord initial d.word 0).vertices.length at hlen
      change 3 ≤ ((applyWord initial d.word 0).vertices ++ [_, _]).length
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (show d.strands ≠ 0 by have := i.isLt; omega)
    change 3 ≤ (circuit d.word (i.val + 1) d.strands (i.val + 1)).length
    refine le_trans ?_ (le_of_eq (congrArg (fun m =>
      (circuit d.word (i.val + 1) m (i.val + 1)).length) hk.symm))
    rw [Submission.Lib.RibbonBoundary.circuit_next]
    split
    · exact hp
    · exact hp.trans (by simp)

noncomputable def componentPolygon (d : Diagram) (i : Fin d.strands) : PLKnot :=
  ⟨vertices d i, three_le_vertices d i⟩

open Submission.Lib.PolygonPresentations Submission.Lib.OrientedPolygonMoves

theorem carries_of_sameCycle {d : Diagram} (hd : d.Valid) {i j : Fin d.strands}
    (h : (traversalPerm d hd).SameCycle i j) :
    Carries id (component d i) (loop (componentPolygon d j)) := by
  obtain ⟨k, hk⟩ := vertices_rotated_of_sameCycle hd h.symm
  let Q := componentPolygon d j
  have hn : (0 : ℝ) < Q.vertices.length := Nat.cast_pos.mpr (by have := Q.three_le; omega)
  apply Submission.Lib.RibbonBoundary.carries_translate ((k : ℝ) / Q.vertices.length)
  intro t
  change plCurve (vertices d i) (t * (vertices d i).length) =
    plCurve Q.vertices ((t + k / Q.vertices.length) * Q.vertices.length)
  change Q.vertices.rotate k = vertices d i at hk
  rw [← hk, List.length_rotate]
  change plCurve (cyclic Q k).vertices _ = _
  rw [curve_cyclic, add_mul, div_mul_cancel₀ _ hn.ne']

/-- Pick one oriented polygon per cycle of the strand permutation. -/
theorem exists_representing_family (d : Diagram) (hd : d.Valid)
    (hs : ∀ i, (componentPolygon d i).IsSimple)
    (hdj : ∀ i j, ¬ (traversalPerm d hd).SameCycle i j →
      Disjoint (componentPolygon d i).image (componentPolygon d j).image) :
    ∃ L, IsLink L ∧ Represents d L := by
  classical
  let p := traversalPerm d hd
  let polygon (q : Orbits p) := componentPolygon d q.out
  refine ⟨Set.range polygon, ⟨Set.finite_range _, ?_, ?_⟩, ?_, ?_⟩
  · rintro _ ⟨q, rfl⟩
    exact hs q.out
  · rintro _ ⟨q, rfl⟩ _ ⟨r, rfl⟩ hne
    apply hdj
    intro hc
    have he : q = r := by
      have := Quotient.sound (s := SameCycle.setoid p) hc
      simpa using this
    exact hne (congrArg polygon he)
  · rintro _ ⟨q, rfl⟩
    exact ⟨q.out, rfl⟩
  · intro i
    let q : Orbits p := orbit p i
    refine ⟨polygon q, ⟨q, rfl⟩, carries_of_sameCycle hd ?_⟩
    exact Quotient.exact (Quotient.out_eq q).symm

end Submission.Lib.BraidCircuits
