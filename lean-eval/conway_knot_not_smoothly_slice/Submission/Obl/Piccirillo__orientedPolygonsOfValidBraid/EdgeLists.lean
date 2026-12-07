import Submission.Obl.Piccirillo__orientedPolygonsOfValidBraid.EdgePaths

namespace Submission.Obl.Piccirillo__orientedPolygonsOfValidBraid

open LeanEval.KnotTheory Submission.Lib.BraidLee Submission.Lib.BraidCircuits
open Submission.Lib.RibbonPresentation Submission.Lib.OrientedBraidClosure
open Equiv Equiv.Perm

private theorem endPos_letter (g : ℤ) (p : ℕ) :
    endPos [g] p = Equiv.swap g.natAbs (g.natAbs+1) p := by
  delta endPos
  simp [Equiv.swap_apply_def]

theorem endPos_injective (w : List ℤ) : Function.Injective (endPos w) := by
  induction w with
  | nil => exact Function.injective_id
  | cons g w ih =>
    intro p q he
    change endPos w (endPos [g] p) = endPos w (endPos [g] q) at he
    have hs := ih he
    simp only [endPos_letter, Equiv.apply_eq_iff_eq] at hs
    exact hs

private theorem mem_boxEdges {w : List ℤ} {k p : ℕ} {e : ClosureEdge} (he : e ∈ boxEdges w k p) :
    ∃ j g q l, w[j]? = some g ∧ l ∈ pieces g q ∧ e = .slab (k+j) g q l := by
  induction w generalizing k p with
  | nil => simp [boxEdges] at he
  | cons g w ih =>
    rcases List.mem_append.mp he with h | h
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp h
      exact ⟨0, g, p, l, rfl, hl, rfl⟩
    · obtain ⟨j, f, q, l, hj, hl, rfl⟩ := ih h
      exact ⟨j+1, f, q, l, hj, hl, by rw [Nat.add_right_comm k 1, Nat.add_assoc]⟩

private theorem level_clear (g : ℤ) (k p q : ℕ) (w : List ℤ) :
    (slabEdges g k p).Disjoint (boxEdges w (k+1) q) := by
  intro e he hh
  obtain ⟨l, _, rfl⟩ := List.mem_map.mp he
  obtain ⟨j, f, r, t, _, _, eq⟩ := mem_boxEdges hh
  have := ClosureEdge.slab.inj eq |>.1
  omega

private theorem boxEdges_nodup (w : List ℤ) (k p : ℕ) : (boxEdges w k p).Nodup := by
  induction w generalizing k p with
  | nil => exact .nil
  | cons g w ih =>
    apply List.Nodup.append _ (ih _ _) (level_clear _ _ _ _ _)
    by_cases h : p = overSlot g <;> simp [slabEdges, pieces, h]

private theorem boxEdges_disjoint (w : List ℤ) (k : ℕ) {p q : ℕ} (hne : p ≠ q) :
    (boxEdges w k p).Disjoint (boxEdges w k q) := by
  induction w generalizing k p q with
  | nil => simp [boxEdges]
  | cons g w ih =>
    intro e he hf
    rcases List.mem_append.mp he with h₁ | h₁ <;> rcases List.mem_append.mp hf with h₂ | h₂
    · obtain ⟨l, _, rfl⟩ := List.mem_map.mp h₁
      obtain ⟨m, _, ee⟩ := List.mem_map.mp h₂
      exact hne (ClosureEdge.slab.inj ee).2.2.1.symm
    · exact level_clear _ _ _ _ _ h₁ h₂
    · exact level_clear _ _ _ _ _ h₂ h₁
    · exact ih _ (fun he => hne (endPos_injective [g] he)) h₁ h₂

private def returns (p : ℕ) : List ClosureEdge := [.bottom p, .back p, .top p]

private theorem returns_box_disjoint (w : List ℤ) (k p q : ℕ) :
    (boxEdges w k p).Disjoint (returns q) := by
  intro e he hm
  obtain ⟨_, _, _, _, _, _, rfl⟩ := mem_boxEdges he
  simp [returns] at hm

theorem passEdges_nodup (w : List ℤ) (p : ℕ) : (passEdges w p).Nodup :=
  (boxEdges_nodup w 0 p).append (by simp [returns] : (returns (endPos w p)).Nodup)
    (returns_box_disjoint _ _ _ _)

theorem passEdges_disjoint (w : List ℤ) {p q : ℕ} (hne : p ≠ q) :
    (passEdges w p).Disjoint (passEdges w q) := by
  intro e he hf
  rcases List.mem_append.mp he with h₁ | h₁ <;> rcases List.mem_append.mp hf with h₂ | h₂
  · exact boxEdges_disjoint w 0 hne h₁ h₂
  · exact returns_box_disjoint _ _ _ _ h₁ h₂
  · exact returns_box_disjoint _ _ _ _ h₂ h₁
  · have h' : endPos w p ≠ endPos w q := fun he => hne (endPos_injective w he)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h₁ h₂
    rcases h₁ with rfl | rfl | rfl <;> simp [h'] at h₂

theorem passEdges_valid (w : List ℤ) (p : ℕ) : ∀ e ∈ passEdges w p, e.Valid w := by
  intro e he
  rcases List.mem_append.mp he with h | h
  · obtain ⟨j, g, q, l, hj, hl, rfl⟩ := mem_boxEdges h
    simpa only [ClosureEdge.Valid, Nat.zero_add] using And.intro hj hl
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> trivial

private theorem iterate_follows {α : Type*} (f : α → α) (i : α) (m : ℕ) :
    Follows id f i (List.iterate f i m) (f^[m] i) := by
  induction m generalizing i with
  | zero => rfl
  | succ m ih => exact follows_cons.mpr ⟨rfl, ih _⟩

theorem orbit_follows {n : ℕ} (p : Perm (Fin n)) (i : Fin n) :
    Follows id p i (orbitStrands p i) i := by
  unfold orbitStrands
  split_ifs with hi
  · simp [Follows, hi]
  · have h := iterate_follows (⇑p) i (p.cycleOf i).support.card
    rw [iterate_eq_pow, ← cycleOf_pow_apply_self, ← (isCycle_cycleOf p hi).orderOf,
      pow_orderOf_eq_one, one_apply] at h
    rw [(isCycle_cycleOf p hi).orderOf] at h
    exact h

noncomputable def circuitEdges (d : Diagram) (hd : d.Valid) (i : Fin d.strands) : List ClosureEdge :=
  (orbitStrands (traversalPerm d hd) i).flatMap (fun j => passEdges d.word (j.val + 1))

theorem circuitEdges_follow (d : Diagram) (hd : d.Valid) (i : Fin d.strands) :
    SpatialPath d.word.length (front (i.val+1) 0) (circuitEdges d hd i) (front (i.val+1) 0) := by
  apply (orbit_follows (traversalPerm d hd) i).flatMap (fun j => front (j.val+1) 0)
  intro j hj
  exact (Submission.Lib.BraidBands.endPos_eq_perm hd.1 d.word hd.2 j) ▸ passEdges_follow d.word _

theorem circuitEdges_vertices (d : Diagram) (hd : d.Valid) (hw : d.word ≠ []) (i : Fin d.strands) :
    vertices d i = (circuitEdges d hd i).map (fun a => a.point d.word.length 0) := by
  rw [vertices_eq_passes hd hw]
  simp only [circuitEdges, List.map_flatMap]
  exact List.flatMap_congr fun j _ => passEdges_vertices _ _

theorem circuitEdges_nodup (d : Diagram) (hd : d.Valid) (i : Fin d.strands) :
    (circuitEdges d hd i).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨fun j _ => passEdges_nodup _ _, (orbitStrands_nodup _ _).imp ?_⟩
  intro j k hj
  apply passEdges_disjoint
  exact fun e => hj (Fin.ext (Nat.add_right_cancel e))

theorem circuitEdges_disjoint (d : Diagram) (hd : d.Valid) {i j : Fin d.strands}
    (hne : ¬ (traversalPerm d hd).SameCycle i j) : (circuitEdges d hd i).Disjoint (circuitEdges d hd j) := by
  intro e he hf
  obtain ⟨a, ha, he⟩ := List.mem_flatMap.mp he
  obtain ⟨b, hb, hf⟩ := List.mem_flatMap.mp hf
  apply passEdges_disjoint d.word _ he hf
  intro hab
  obtain rfl : a = b := Fin.ext (Nat.add_right_cancel hab)
  exact hne ((mem_orbitStrands_iff.mp ha).trans (mem_orbitStrands_iff.mp hb).symm)

theorem circuitEdges_valid (d : Diagram) (hd : d.Valid) (i : Fin d.strands) :
    ∀ e ∈ circuitEdges d hd i, e.Valid d.word := by
  intro e he
  obtain ⟨j, _, he⟩ := List.mem_flatMap.mp he
  exact passEdges_valid _ _ _ he

end Submission.Obl.Piccirillo__orientedPolygonsOfValidBraid
