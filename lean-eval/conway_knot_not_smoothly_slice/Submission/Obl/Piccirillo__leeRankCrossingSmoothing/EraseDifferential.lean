import Submission.Obl.Piccirillo__leeRankCrossingSmoothing.EraseEnhancements

namespace Submission.Obl.Piccirillo__leeRankCrossingSmoothing

open Submission.Lib.RibbonPresentation Submission.Lib.LeeMovieRank
open scoped Classical

variable {d : Diagram}

theorem keep_lt_keep (j : Crossing d) (k l : Crossing (eraseCrossing d j)) :
    keepRow j k < keepRow j l ↔ k < l := by
  change (if k.val < j.val then k.val else k.val + 1) <
    (if l.val < j.val then l.val else l.val + 1) ↔ k.val < l.val
  split_ifs <;> omega

private theorem collapse_incident (j : Crossing d) (h : 1 < d.word.length)
    (k : Crossing (eraseCrossing d j)) (p : Node d) (hp : incident (keepRow j k) p) :
    incident k (collapseNode j h p) := by
  obtain ⟨hl, hi⟩ := hp
  constructor
  · rcases hl with hk | hn
    · exact Or.inl ((congrArg (collapseRow j h) hk).trans (collapse_keep j h k))
    · right
      have he : p.1 = nextRow d (keepRow j k) := Fin.ext hn
      change (collapseRow j h p.1).val = (nextRow _ k).val
      rw [he, collapse_next, ite_eq_right (keep_ne j k), collapse_keep]
  · exact (keep_atCrossing j k _).mp hi

private theorem lift_incident (j : Crossing d) (h : 1 < d.word.length)
    (k : Crossing (eraseCrossing d j)) (p : Node (eraseCrossing d j)) (hp : incident k p) :
    ∃ q : Node d, incident (keepRow j k) q ∧ collapseNode j h q = p := by
  rcases p with ⟨row, i⟩
  obtain ⟨hl, hi⟩ := hp
  have hx := (keep_atCrossing j k i).mpr hi
  rcases hl with hk | hn
  · change row = k at hk
    subst row
    exact ⟨(keepRow j k, i), ⟨Or.inl rfl, hx⟩, by simp [collapseNode, collapse_keep]⟩
  · change row.val = (nextRow _ k).val at hn
    rw [Fin.ext hn]
    exact ⟨(nextRow d (keepRow j k), i), ⟨Or.inr rfl, hx⟩,
      by simp [collapseNode, collapse_next, keep_ne, collapse_keep]⟩

private theorem clear_iff_collapse {j : Crossing d} (h : 1 < d.word.length)
    {s : Resolution d} (hv : s j = oriented d j) (k : Crossing (eraseCrossing d j)) (p : Node d) :
    (∀ q, incident (keepRow j k) q → circleOf s p ≠ circleOf s q) ↔
    (∀ q, incident k q → circleOf (restrictResolution s) (collapseNode j h p) ≠
      circleOf (restrictResolution s) q) := by
  let e := smoothingCircles j h s hv
  constructor
  · intro hp u hu
    obtain ⟨q, hq, rfl⟩ := lift_incident j h k u hu
    exact fun he => hp q hq (e.injective he)
  · intro hp q hq he
    exact hp _ (collapse_incident j h k q hq) (congrArg e he)

theorem erase_saddle (j : Crossing d) (h : 1 < d.word.length)
    (k : Crossing (eraseCrossing d j)) (a z : Face j (oriented d j)) :
    saddleLabels (keepRow j k) a.val z.val ↔
      saddleLabels k (eraseEnhancement j h a) (eraseEnhancement j h z) := by
  have hc (v : Face j (oriented d j)) :
      Nat.card (Circle v.val.1) = Nat.card (Circle (eraseEnhancement j h v).1) :=
    Nat.card_congr (smoothingCircles j h v.val.1 v.property)
  unfold saddleLabels
  rw [← hc a, ← hc z, erase_xCount, erase_xCount]
  apply and_congr_left
  intro _
  constructor
  · intro H p hp
    let q := keepNode j p
    have hq : collapseNode j h q = p := collapse_keep_node j h p
    rw [← hq, eraseEnhancement_label, eraseEnhancement_label]
    exact H q ((clear_iff_collapse h a.property k q).mpr (hq ▸ hp))
  · intro H q hq
    have hlocal := H (collapseNode j h q) ((clear_iff_collapse h a.property k q).mp hq)
    simpa only [eraseEnhancement_label] using hlocal

theorem erase_cubeEdge (j : Crossing d) (h : 1 < d.word.length)
    (k : Crossing (eraseCrossing d j)) (a z : Face j (oriented d j)) :
    cubeEdge (keepRow j k) a.val.1 z.val.1 ↔
      cubeEdge k (eraseEnhancement j h a).1 (eraseEnhancement j h z).1 := by
  change (_ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _)
  constructor
  · rintro ⟨hs, ht, he⟩
    refine ⟨hs, ht, fun l hl => he (keepRow j l) (fun heq => hl ?_)⟩
    simpa only [collapse_keep] using congrArg (collapseRow j h) heq
  · rintro ⟨hs, ht, he⟩
    refine ⟨hs, ht, ?_⟩
    intro l hl
    by_cases hh : l = j
    · subst l
      exact a.property.trans z.property.symm
    · have hc : keepRow j (collapseRow j h l) = l := (keep_collapse j h l).trans (ite_eq_right hh)
      have hne : collapseRow j h l ≠ k := fun heq => hl (hc.symm.trans (congrArg (keepRow j) heq))
      have hh := he (collapseRow j h l) hne
      change a.val.1 (keepRow j (collapseRow j h l)) = z.val.1 (keepRow j (collapseRow j h l)) at hh
      simpa only [hc] using hh

/-- The sign from moving the fixed one-resolution through the subsequent
one-resolutions in the ordered cube. -/
noncomputable def eraseSign (j : Crossing d) (s : Resolution d) : ℚ :=
  if s j then (-1 : ℚ) ^ Nat.card {l : Crossing d // j < l ∧ s l = true} else 1

theorem eraseSign_sq (j : Crossing d) (s : Resolution d) : eraseSign j s ^ 2 = 1 := by
  unfold eraseSign
  split
  · rw [← pow_mul, Nat.mul_comm _ 2, pow_mul]
    norm_num
  · norm_num

private theorem prefix_keep (j : Crossing d) (h : 1 < d.word.length)
    (k : Crossing (eraseCrossing d j)) (s : Resolution d) :
    Nat.card {l : Crossing d // l < keepRow j k ∧ s l = true} =
      Nat.card {l : Crossing (eraseCrossing d j) // l < k ∧ restrictResolution s l = true} +
      if j < keepRow j k ∧ s j = true then 1 else 0 := by
  have hh := card_at_kept j h (fun l => l < keepRow j k ∧ s l = true)
  by_cases he : j < keepRow j k ∧ s j = true <;> simpa [keep_lt_keep, restrictResolution, he] using hh

private theorem suffix_edge (j k : Crossing d) {s t : Resolution d} (he : cubeEdge k s t) :
    Nat.card {l : Crossing d // j < l ∧ t l = true} =
      Nat.card {l : Crossing d // j < l ∧ s l = true} + if j < k then 1 else 0 := by
  classical
  let A := Finset.univ.filter (fun l => j < l ∧ s l = true)
  have hn : k ∉ A := by simp [A, he.1]
  have hset : Finset.univ.filter (fun l => j < l ∧ t l = true) = if j < k then insert k A else A := by
    ext l
    by_cases hk : l = k
    · subst l
      by_cases hlt : j < k <;> simp [A, he.1, he.2.1, hlt]
    · by_cases hlt : j < k <;> simp [A, he.2.2 l hk, hk, hlt]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype, hset]
  by_cases hlt : j < k <;> simp [hlt, hn, A] at *

private theorem sign_on_edge (j : Crossing d) (h : 1 < d.word.length)
    (k : Crossing (eraseCrossing d j)) {s t : Resolution d}
    (he : cubeEdge (keepRow j k) s t) :
    eraseSign j t * (-1 : ℚ) ^ Nat.card {l : Crossing d // l < keepRow j k ∧ s l = true} =
      (-1 : ℚ) ^ Nat.card {l : Crossing (eraseCrossing d j) // l < k ∧ restrictResolution s l = true} *
        eraseSign j s := by
  rw [prefix_keep j h k s]
  have hst := he.2.2 j (keep_ne j k).symm
  simp only [eraseSign, ← hst, suffix_edge j _ he]
  by_cases hx : j < keepRow j k <;> cases s j <;> simp [hx, pow_succ] <;> ring

/-- The reindexed differential differs from the face differential by conjugating
by the explicit diagonal matrix of signs, in every homological degree. -/
theorem erase_coefficient (j : Crossing d) (h : 1 < d.word.length)
    (a z : Face j (oriented d j)) :
    eraseSign j z.val.1 * coefficient a.val z.val =
      coefficient (eraseEnhancement j h a) (eraseEnhancement j h z) * eraseSign j a.val.1 := by
  classical
  let F (l : Crossing d) : ℚ := if cubeEdge l a.val.1 z.val.1 ∧ saddleLabels l a.val z.val then
    (-1 : ℚ) ^ Nat.card {u : Crossing d // u < l ∧ a.val.1 u = true} else 0
  change eraseSign j z.val.1 * (∑ l, F l) = _
  rw [← (rowPartition j h).sum_comp F, Fintype.sum_sum_type, Fintype.sum_unique]
  have hn : ¬ cubeEdge j a.val.1 z.val.1 :=
    fun he => (show false ≠ true by decide) (he.1.symm.trans (a.property.trans (z.property.symm.trans he.2.1)))
  simp only [rowPartition, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr,
    show F j = 0 by simp [F, hn], zero_add, Finset.mul_sum]
  unfold coefficient
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  by_cases he : cubeEdge (keepRow j k) a.val.1 z.val.1
  · by_cases hl : saddleLabels (keepRow j k) a.val z.val
    · have he' : cubeEdge k (restrictResolution a.val.1) (restrictResolution z.val.1) :=
        (erase_cubeEdge j h k a z).mp he
      simpa only [F, he, hl, (erase_saddle j h k a z).mp hl, eraseEnhancement_fst, he',
        true_and, ite_true] using sign_on_edge j h k he
    · simp [F, hl, (erase_saddle j h k a z).not.mp hl]
  · simp [F, he, (erase_cubeEdge j h k a z).not.mp he]

end Submission.Obl.Piccirillo__leeRankCrossingSmoothing
