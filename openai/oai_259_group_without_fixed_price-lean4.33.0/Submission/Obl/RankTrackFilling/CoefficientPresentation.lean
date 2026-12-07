import Submission.Obl.RankTrackFilling.Algebra

set_option maxRecDepth 4096

namespace Submission.Obl.RankTrackFilling

open Submission.Lib.FixedPriceRankInfrastructure

/-- All true relations on the chosen coefficient alphabet, retaining their spellings. -/
def coefficientRelations {n : ℕ} (c : Fin n → Fin 100 → Fin n)
    (A : Finset (Fin n)) : Set (FreeGroup (Fin n)) :=
  {w | ∃ Z : Word n, (∀ d ∈ Z, d.1 ∈ A) ∧
    value (PresentedGroup.of : Fin n → PresentedGroup (rowRelations c)) Z = 1 ∧
    FreeGroup.mk Z = w}

abbrev coefficientPresentation {n : ℕ} (c : Fin n → Fin 100 → Fin n)
    (A : Finset (Fin n)) := PresentedGroup (coefficientRelations c A)

abbrev coefficientOf {n : ℕ} (c : Fin n → Fin 100 → Fin n) (A : Finset (Fin n)) :
    Fin n → coefficientPresentation c A := PresentedGroup.of

lemma presented_value {ι : Type} (rels : Set (FreeGroup ι)) (W : List (ι × Bool)) :
    value (PresentedGroup.of : ι → PresentedGroup rels) W =
      PresentedGroup.mk rels (FreeGroup.mk W) := by
  rw [← value_free]
  exact (value_hom (PresentedGroup.mk rels) FreeGroup.of W).symm

lemma coefficient_presentation_lift {n : ℕ} (c : Fin n → Fin 100 → Fin n)
    (A : Finset (Fin n)) (Z : Word n) (hZ : ∀ d ∈ Z, d.1 ∈ A)
    (hz : value (PresentedGroup.of : Fin n → PresentedGroup (rowRelations c)) Z = 1) :
    value (coefficientOf c A) Z = 1 := by
  rw [presented_value]
  exact PresentedGroup.one_of_mem ⟨Z, hZ, hz, rfl⟩

lemma coefficient_presentation_pure_row {n : ℕ} (c : Fin n → Fin 100 → Fin n)
    (A : Finset (Fin n)) (t : Fin n) (ht : rowColumns c t ⊆ A) :
    value (coefficientOf c A) (rowWord c t) = 1 := by
  apply coefficient_presentation_lift
  · intro d hd
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hd
    exact ht (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
  · rw [presented_value, ← value_free, value_row]
    exact PresentedGroup.one_of_mem ⟨t, rfl⟩

lemma conjugateProduct_map {ι G K : Type} [Group G] [Group K] (f : G →* K)
    (R : ι → G) (T : List (G × (ι × Bool))) :
    f (conjugateProduct R T) =
      conjugateProduct (fun i => f (R i)) (T.map (fun e => (f e.1, e.2))) := by
  simp only [conjugateProduct, map_list_prod, List.map_map]
  apply congrArg List.prod
  apply List.map_congr_left
  rintro ⟨a, i, b⟩ he
  cases b <;> simp [conjugateFactor]

/-- Minimize over all factors, and discard the indices whose relator is already trivial. -/
theorem minimum_conjugateProduct {ι G : Type} [Group G] (R : ι → G)
    (keep : ι → Prop) (hR : ∀ i, ¬ keep i → R i = 1) (z : G)
    (hex : ∃ T : List (G × (ι × Bool)), conjugateProduct R T = z) :
    ∃ T : List (G × (ι × Bool)),
      (∀ e ∈ T, keep e.2.1) ∧ conjugateProduct R T = z ∧
      ∀ U : List (G × (ι × Bool)), conjugateProduct R U = z → T.length ≤ U.length := by
  classical
  let P := fun k => ∃ T : List (G × (ι × Bool)),
    T.length = k ∧ (∀ e ∈ T, keep e.2.1) ∧ conjugateProduct R T = z
  have hexP : ∃ k, P k := by
    obtain ⟨T, hT⟩ := hex
    let T' := T.filter (fun e => decide (keep e.2.1))
    refine ⟨T'.length, T', rfl, ?_, (conjugateProduct_filter R keep hR T).trans hT⟩
    intro e he
    exact of_decide_eq_true (List.mem_filter.mp he).2
  obtain ⟨T, hlen, hT, he⟩ := Nat.find_spec hexP
  refine ⟨T, hT, he, ?_⟩
  intro U hU
  let U' := U.filter (fun e => decide (keep e.2.1))
  have hU'keep : ∀ e ∈ U', keep e.2.1 := by
    intro e he
    exact of_decide_eq_true (List.mem_filter.mp he).2
  calc
    T.length = Nat.find hexP := hlen
    _ ≤ U'.length := Nat.find_min' hexP
      ⟨U', rfl, hU'keep, (conjugateProduct_filter R keep hR U).trans hU⟩
    _ ≤ U.length := List.length_filter_le _ _

/-- A least mixed row expression in the presentation by all true coefficient relations. -/
theorem coefficient_minimum_expression {n : ℕ} (c : Fin n → Fin 100 → Fin n)
    (A : Finset (Fin n)) (W : Word n)
    (hW : value (PresentedGroup.of : Fin n → PresentedGroup (rowRelations c)) W = 1) :
    ∃ T : List (coefficientPresentation c A × (Fin n × Bool)),
      (∀ e ∈ T, ¬ rowColumns c e.2.1 ⊆ A) ∧
      conjugateProduct (fun t => value (coefficientOf c A) (rowWord c t)) T =
        value (coefficientOf c A) W ∧
      ∀ U : List (coefficientPresentation c A × (Fin n × Bool)),
        conjugateProduct (fun t => value (coefficientOf c A) (rowWord c t)) U =
          value (coefficientOf c A) W → T.length ≤ U.length := by
  apply minimum_conjugateProduct _ (fun t => ¬ rowColumns c t ⊆ A)
    (fun t ht => coefficient_presentation_pure_row c A t (not_not.mp ht))
  have hmem : FreeGroup.mk W ∈ Subgroup.normalClosure {w | ∃ t, True ∧ rowRelator c t = w} := by
    have hs : {w | ∃ t, True ∧ rowRelator c t = w} = rowRelations c := by
      ext w
      simp only [Set.mem_ofPred_eq, rowRelations, Set.mem_range, true_and]
    rw [hs]
    exact PresentedGroup.mk_eq_one_iff.mp ((presented_value _ W).symm.trans hW)
  obtain ⟨T, hT, he⟩ := exists_conjugateProduct (rowRelator c) (fun _ => True) _ hmem
  refine ⟨T.map (fun e => (PresentedGroup.mk (coefficientRelations c A) e.1, e.2)), ?_⟩
  have hmap := congrArg (PresentedGroup.mk (coefficientRelations c A)) he
  rw [conjugateProduct_map] at hmap
  have hR (t) : value (coefficientOf c A) (rowWord c t) =
      PresentedGroup.mk (coefficientRelations c A) (rowRelator c t) := by
    rw [presented_value]
    congr 1
  rw [presented_value]
  simpa only [← hR] using hmap

end Submission.Obl.RankTrackFilling
