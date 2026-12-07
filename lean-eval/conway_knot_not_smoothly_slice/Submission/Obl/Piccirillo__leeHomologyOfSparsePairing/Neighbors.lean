import Submission.Obl.Piccirillo__leeHomologyOfSparsePairing.Coordinates
import Submission.Lib.LeeSaddles.Saddle

namespace Submission.Obl.Piccirillo__leeHomologyOfSparsePairing

open Submission.Lib BraidLee LeeSaddles SparseLeePairing

variable {b : KnotBraid}

private theorem mapM_cons_list {ι α : Type*} (f : ι → List α) (i : ι) (is : List ι) :
    (i :: is).mapM f = (f i).flatMap (fun v => (is.mapM f).map (List.cons v)) := by
  simp [List.mapM_cons, List.pure_def, ← List.map_eq_flatMap]

private theorem mem_mapM_list {ι α : Type*} (f : ι → List α) (is : List ι) (vs : List α) :
    vs ∈ is.mapM f ↔ List.Forall₂ (fun i v => v ∈ f i) is vs := by
  induction is generalizing vs with
  | nil => cases vs <;> simp [List.pure_def]
  | cons i is ih =>
    rw [mapM_cons_list]
    cases vs <;> simp [List.mem_flatMap, ih]

private theorem nodup_mapM_list {ι α : Type*} (f : ι → List α) (hf : ∀ i, (f i).Nodup)
    (is : List ι) : (is.mapM f).Nodup := by
  induction is with
  | nil => exact List.nodup_singleton _
  | cons i is ih =>
    rw [mapM_cons_list, List.nodup_flatMap]
    refine ⟨fun v _ => ih.map (fun a b h => (List.cons.inj h).2), (hf i).imp ?_⟩
    intro u v huv l hu hv
    rcases List.mem_map.mp hu with ⟨s,_,rfl⟩
    rcases List.mem_map.mp hv with ⟨t,_,h⟩
    exact huv (List.cons.inj h).1.symm

private def corners (j : Crossing b) : List (Node b) :=
  [(j,leftStrand j), (j,rightStrand j), (nextCrossing j,leftStrand j),
    (nextCrossing j,rightStrand j)]

private theorem mem_corners (j : Crossing b) (p : Node b) : p ∈ corners j ↔ incident j p := by
  rcases p with ⟨k,i⟩
  simp only [corners, incident, atCrossing_iff, List.mem_cons, List.not_mem_nil,
    or_false, Prod.mk.injEq]
  change _ ↔ (k = j ∨ k.val = (nextCrossing j).val) ∧ _
  rw [Fin.val_inj]
  tauto

private def outside (j : Crossing b) (lo : Layout) : List ℕ :=
  (List.range (b.word.length * b.strands)).filter fun p =>
    !((corners j).map fun q => lo.component.getD (address q) 0).contains (lo.component.getD p 0)

private theorem mem_outside (j : Crossing b) (s : Resolution b) (p : Node b) :
    address p ∈ outside j (shape s) ↔
      ∀ q : Node b, incident j q → circleOf s p ≠ circleOf s q := by
  have hp : address p < b.word.length * b.strands := by
    rw [address_eq]; exact (finProdFinEquiv p).isLt
  simp only [outside, List.mem_filter, List.mem_range, hp, true_and, Bool.not_eq_true',
    Bool.eq_false_iff, ne_eq, List.contains_iff_mem, List.mem_map, not_exists, not_and, mem_corners,
    component_node, Fin.val_inj, Equiv.apply_eq_iff_eq]
  exact forall_congr' (fun q => imp_congr_right (fun _ => ne_comm))

private theorem address_of_mem_outside {j : Crossing b} {lo : Layout} {i : ℕ}
    (h : i ∈ outside j lo) : ∃ p : Node b, address p = i := by
  have hi := List.mem_range.mp (List.mem_filter.mp h).1
  exact ⟨finProdFinEquiv.symm ⟨i,hi⟩, by rw [address_eq, Equiv.apply_symm_apply]⟩

private def choices (j : Crossing b) (lo src dst : Layout) (ls : List Bool) (i : ℕ) : List Bool :=
  let forced := ((outside j lo).filter (fun p => dst.component.getD p 0 == i)).map
    (fun p => ls.getD (src.component.getD p 0) false)
  [false,true].filter fun v => forced.all (· == v)

private theorem mem_choices (j : Crossing b) (s : Resolution b) (a z : Enhancement b)
    (i : Fin (reps z.1).length) :
    z.2 ((circleIndex z.1).symm i) ∈
        choices j (shape s) (shape a.1) (shape z.1) (labels a) i ↔
      ∀ p : Node b, (∀ q, incident j q → circleOf s p ≠ circleOf s q) →
        circleIndex z.1 (circleOf z.1 p) = i → a.2 (circleOf a.1 p) = z.2 (circleOf z.1 p) := by
  have both (v : Bool) : v ∈ [false,true] := by cases v <;> simp
  simp only [choices, List.mem_filter, both, true_and, List.all_eq_true, List.mem_map,
    forall_exists_index, and_imp, beq_iff_eq]
  constructor
  · intro h p hp he
    have e := h _ (address p) ((mem_outside _ _ _).mpr hp) (by rw [component_node, he]) rfl
    simpa only [component_node, labels_at, ← he, Equiv.symm_apply_apply] using e
  · rintro h _ n hn he rfl
    obtain ⟨p,rfl⟩ := address_of_mem_outside hn
    have hi : circleIndex z.1 (circleOf z.1 p) = i := by
      apply Fin.ext; simpa only [component_node] using he
    simpa only [component_node, labels_at, ← hi, Equiv.symm_apply_apply] using
      h p ((mem_outside _ _ _).mp hn) hi

private theorem mem_candidates (j : Crossing b) (s : Resolution b) (a z : Enhancement b) :
    labels z ∈ (List.range (shape z.1).count).mapM
        (choices j (shape s) (shape a.1) (shape z.1) (labels a)) ↔
      ∀ p : Node b, (∀ q, incident j q → circleOf s p ≠ circleOf s q) →
        a.2 (circleOf a.1 p) = z.2 (circleOf z.1 p) := by
  rw [mem_mapM_list, List.forall₂_iff_get]
  simp only [List.length_range, length_labels, true_and]
  constructor
  · intro h p hp
    let i := circleIndex z.1 (circleOf z.1 p)
    have e := h i.val i.isLt i.isLt
    have hc := (mem_choices j s a z i).mp (by simpa [labels, List.get_eq_getElem] using e)
    exact hc p hp rfl
  · intro h i hi _
    change i < (reps z.1).length at hi
    simpa [labels, List.get_eq_getElem] using
      (mem_choices j s a z ⟨i,hi⟩).mpr (fun p hp _ => h p hp)

theorem neighbor_nodup (j : Crossing b) (d : Bool) (src dst : Layout) (ls : List Bool) :
    (neighborLabels b j d src dst ls).Nodup := by
  apply List.Nodup.filter
  apply nodup_mapM_list
  intro i
  apply List.Nodup.filter
  decide

/-- Enumerating the destination labels implements the lower-smoothing saddle test
in both directions. The source may be either endpoint. -/
theorem mem_neighbors (j : Crossing b) (d : Bool) (a z : Enhancement b) :
    labels z ∈ neighborLabels b j d (shape a.1) (shape z.1) (labels a) ↔
      if d then saddleLabels j z a else saddleLabels j a z := by
  cases d
  · change labels z ∈ List.filter _ ((List.range _).mapM
      (choices j (shape a.1) (shape a.1) (shape z.1) (labels a))) ↔ saddleLabels j a z
    rw [List.mem_filter, mem_candidates]
    simp [saddleLabels, shape_count, count_labels]
  · change labels z ∈ List.filter _ ((List.range _).mapM
      (choices j (shape z.1) (shape a.1) (shape z.1) (labels a))) ↔ saddleLabels j z a
    rw [List.mem_filter, mem_candidates]
    simp [saddleLabels, shape_count, count_labels]
    grind

end Submission.Obl.Piccirillo__leeHomologyOfSparsePairing
