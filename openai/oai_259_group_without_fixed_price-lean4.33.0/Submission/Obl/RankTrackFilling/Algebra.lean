import Mathlib
import Submission.Lib.FixedPriceRankInfrastructure.RelativeRows
import Submission.Obl.RankMinimalGraph.Core

set_option maxRecDepth 4096

namespace Submission.Obl.RankTrackFilling

open Submission.Lib.FixedPriceRankInfrastructure

abbrev Word (n : ℕ) := List (Fin n × Bool)

abbrev value {ι G : Type} [Group G] (x : ι → G) (W : List (ι × Bool)) : G :=
  Submission.Obl.RankMinimalGraph.wordValue x W

abbrev inverseWord {ι : Type} (W : List (ι × Bool)) :=
  Submission.Obl.RankMinimalGraph.inverseWord W

abbrev rowWord {n : ℕ} (c : Fin n → Fin 100 → Fin n) (t : Fin n) : Word n :=
  List.ofFn (fun i : Fin 100 => (c t i, true))

abbrev signedRow {n : ℕ} (c : Fin n → Fin 100 → Fin n) (t : Fin n) (b : Bool) :
    Word n := if b then rowWord c t else inverseWord (rowWord c t)

lemma value_hom {ι G K : Type} [Group G] [Group K] (f : G →* K) (x : ι → G)
    (W : List (ι × Bool)) : f (value x W) = value (fun i => f (x i)) W := by
  simp only [value, Submission.Obl.RankMinimalGraph.wordValue, map_list_prod,
    List.map_map]
  congr 1
  apply congrArg (fun f => W.map f)
  funext d
  rcases d with ⟨a, b⟩
  cases b <;> simp

lemma value_free {ι : Type} (W : List (ι × Bool)) : value FreeGroup.of W = FreeGroup.mk W := by
  simpa only [value, Submission.Obl.RankMinimalGraph.wordValue, Bool.cond_eq_ite,
    FreeGroup.lift_of_apply] using (FreeGroup.lift_mk (f := FreeGroup.of) (L := W)).symm

lemma value_row {n : ℕ} {G : Type} [Group G] (x : Fin n → G)
    (c : Fin n → Fin 100 → Fin n) (t : Fin n) :
    value x (rowWord c t) = (List.ofFn (fun i : Fin 100 => x (c t i))).prod := by
  simp only [value, Submission.Obl.RankMinimalGraph.wordValue, rowWord, List.map_ofFn,
    Function.comp_def, if_true]

lemma value_signedRow {n : ℕ} {G : Type} [Group G] (x : Fin n → G)
    (c : Fin n → Fin 100 → Fin n) (t : Fin n) (b : Bool) :
    value x (signedRow c t b) =
      if b then value x (rowWord c t) else (value x (rowWord c t))⁻¹ := by
  cases b <;> simp only [signedRow, Bool.false_eq_true, if_false, if_true,
    Submission.Obl.RankMinimalGraph.wordValue_inverseWord]

lemma free_mem_coefficient_closure {n : ℕ} (A : Finset (Fin n)) (W : Word n)
    (hW : ∀ d ∈ W, d.1 ∈ A) :
    FreeGroup.mk W ∈ Subgroup.closure (FreeGroup.of '' (A : Set (Fin n))) := by
  rw [← value_free]
  apply Subgroup.list_prod_mem
  intro z hz
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hz
  have hdA : FreeGroup.of d.1 ∈
      Subgroup.closure (FreeGroup.of '' (A : Set (Fin n))) :=
    Subgroup.subset_closure ⟨d.1, hW d hd, rfl⟩
  cases d.2 <;> simp only [Bool.false_eq_true, if_false, if_true]
  · exact Subgroup.inv_mem _ hdA
  · exact hdA

lemma split_value {n : ℕ} (c : Fin n → Fin 100 → Fin n) (A : Finset (Fin n))
    (W : Word n) :
    value (splitGenerator (rowRelations c) (A : Set (Fin n))) W =
      splitWord (rowRelations c) (A : Set (Fin n)) (FreeGroup.mk W) := by
  rw [← value_free]
  simpa only [splitWord, FreeGroup.lift_apply_of] using
    (value_hom (splitWord (rowRelations c) (A : Set (Fin n))) FreeGroup.of W).symm

lemma split_coefficient_lift {n : ℕ} (c : Fin n → Fin 100 → Fin n)
    (A : Finset (Fin n)) (W : Word n) (hW : ∀ d ∈ W, d.1 ∈ A)
    (hval : value (PresentedGroup.of : Fin n → PresentedGroup (rowRelations c)) W = 1) :
    value (splitGenerator (rowRelations c) (A : Set (Fin n))) W = 1 := by
  rw [split_value]
  apply splitWord_eq_one_of_coefficient_word _ _ _
    (free_mem_coefficient_closure A W hW)
  rw [← value_free]
  simpa only [PresentedGroup.of] using (value_hom (PresentedGroup.mk (rowRelations c))
    FreeGroup.of W).trans hval

/-- A conjugate of a signed member of an indexed family. -/
def conjugateFactor {ι G : Type} [Group G] (R : ι → G) : G × (ι × Bool) → G :=
  fun e => e.1 * (if e.2.2 then R e.2.1 else (R e.2.1)⁻¹) * e.1⁻¹

def conjugateProduct {ι G : Type} [Group G] (R : ι → G)
    (T : List (G × (ι × Bool))) : G := (T.map (conjugateFactor R)).prod

lemma conjugateProduct_inverse {ι G : Type} [Group G] (R : ι → G)
    (T : List (G × (ι × Bool))) :
    conjugateProduct R (T.reverse.map (fun e => (e.1, e.2.1, !e.2.2))) =
      (conjugateProduct R T)⁻¹ := by
  induction T with
  | nil => simp [conjugateProduct]
  | cons e T ih =>
    rcases e with ⟨a, i, b⟩
    cases b <;> simp_all [conjugateProduct, conjugateFactor, mul_inv_rev, mul_assoc]

/-- Normal closure membership has a finite expression of signed conjugates. -/
theorem exists_conjugateProduct {ι G : Type} [Group G] (R : ι → G) (keep : ι → Prop)
    (z : G) (hz : z ∈ Subgroup.normalClosure {w | ∃ i, keep i ∧ R i = w}) :
    ∃ T : List (G × (ι × Bool)), (∀ e ∈ T, keep e.2.1) ∧ conjugateProduct R T = z := by
  induction hz using Subgroup.closure_induction with
  | mem z hz =>
    obtain ⟨w, ⟨i, hi, rfl⟩, hw⟩ := Group.mem_conjugatesOfSet_iff.mp hz
    obtain ⟨a, rfl⟩ := isConj_iff.mp hw
    refine ⟨[(a, i, true)], ?_, ?_⟩
    · simp [hi]
    · simp [conjugateProduct, conjugateFactor]
  | one => exact ⟨[], by simp, rfl⟩
  | mul z w hz hw ihz ihw =>
    obtain ⟨T, hT, rfl⟩ := ihz
    obtain ⟨U, hU, rfl⟩ := ihw
    exact ⟨T ++ U, by simpa only [List.mem_append, or_imp, forall_and] using ⟨hT, hU⟩,
      by simp [conjugateProduct]⟩
  | inv z hz ih =>
    obtain ⟨T, hT, rfl⟩ := ih
    refine ⟨T.reverse.map (fun e => (e.1, e.2.1, !e.2.2)), ?_,
      conjugateProduct_inverse R T⟩
    intro e he
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp he
    exact hT d (List.mem_reverse.mp hd)

lemma split_mem_normalClosure {n : ℕ} (c : Fin n → Fin 100 → Fin n)
    (A : Finset (Fin n)) (W : Word n)
    (hW : value (PresentedGroup.of : Fin n → PresentedGroup (rowRelations c)) W = 1) :
    value (splitGenerator (rowRelations c) (A : Set (Fin n))) W ∈
      Subgroup.normalClosure
        (splitWord (rowRelations c) (A : Set (Fin n)) '' mixedRowRelations c A) := by
  rw [← normalClosure_relative_rowRelations_eq_mixed]
  apply (QuotientGroup.eq_one_iff _).mp
  change relativeProjection (rowRelations c) (A : Set (Fin n)) _ = 1
  rw [value_hom]
  have he : (fun i => relativeProjection (rowRelations c) (A : Set (Fin n))
        (splitGenerator (rowRelations c) (A : Set (Fin n)) i)) =
      (fun i => toRelativeQuotient (rowRelations c) (A : Set (Fin n))
        (PresentedGroup.of i)) := by
    funext i
    exact (toRelativeQuotient_of _ _ i).symm
  rw [he, ← value_hom, hW, map_one]

lemma split_mixed_relations {n : ℕ} (c : Fin n → Fin 100 → Fin n)
    (A : Finset (Fin n)) :
    splitWord (rowRelations c) (A : Set (Fin n)) '' mixedRowRelations c A =
      {w | ∃ t, ¬ rowColumns c t ⊆ A ∧
        value (splitGenerator (rowRelations c) (A : Set (Fin n))) (rowWord c t) = w} := by
  have hrow (t : Fin n) :
      value (splitGenerator (rowRelations c) (A : Set (Fin n))) (rowWord c t) =
        splitWord (rowRelations c) (A : Set (Fin n)) (rowRelator c t) := by
    rw [split_value]
    congr 1
  ext w
  constructor
  · rintro ⟨z, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨t, ht, hrow t⟩
  · rintro ⟨t, ht, he⟩
    exact ⟨rowRelator c t, ⟨t, ht, rfl⟩, (hrow t).symm.trans he⟩

/-- A null word has a finite expression using only mixed rows. -/
theorem exists_mixed_expression {n : ℕ} (c : Fin n → Fin 100 → Fin n)
    (A : Finset (Fin n)) (W : Word n)
    (hW : value (PresentedGroup.of : Fin n → PresentedGroup (rowRelations c)) W = 1) :
    ∃ T : List (relativeFreeProduct (rowRelations c) (A : Set (Fin n)) × (Fin n × Bool)),
      (∀ e ∈ T, ¬ rowColumns c e.2.1 ⊆ A) ∧
      (T.map (fun e => e.1 *
        value (splitGenerator (rowRelations c) (A : Set (Fin n)))
          (signedRow c e.2.1 e.2.2) * e.1⁻¹)).prod =
        value (splitGenerator (rowRelations c) (A : Set (Fin n))) W := by
  have hz := split_mem_normalClosure c A W hW
  rw [split_mixed_relations] at hz
  obtain ⟨T, hT, he⟩ := exists_conjugateProduct _ _ _ hz
  refine ⟨T, hT, ?_⟩
  simp only [value_signedRow]
  exact he

lemma pure_row_split_value {n : ℕ} (c : Fin n → Fin 100 → Fin n)
    (A : Finset (Fin n)) (t : Fin n) (ht : rowColumns c t ⊆ A) :
    value (splitGenerator (rowRelations c) (A : Set (Fin n))) (rowWord c t) = 1 := by
  rw [split_value]
  apply splitWord_eq_one_of_coefficient_word _ _ _
  · rw [← value_free, value_row]
    exact rowRelator_mem_coefficient_closure c A ht
  · rw [← value_free, value_row]
    exact PresentedGroup.one_of_mem ⟨t, rfl⟩

/-- Removing factors whose indexed relator is the identity preserves the product. -/
lemma conjugateProduct_filter {ι G : Type} [Group G] (R : ι → G) (keep : ι → Prop)
    [DecidablePred keep] (hR : ∀ i, ¬ keep i → R i = 1)
    (T : List (G × (ι × Bool))) :
    conjugateProduct R (T.filter (fun e => decide (keep e.2.1))) =
      conjugateProduct R T := by
  induction T with
  | nil => rfl
  | cons e T ih =>
    by_cases he : keep e.2.1
    · simpa [conjugateProduct, he] using congrArg (conjugateFactor R e * ·) ih
    · have hf : conjugateFactor R e = 1 := by simp [conjugateFactor, hR _ he]
      simpa [conjugateProduct, he, hf] using ih

/-- A shortest expression exists, is mixed, and minimizes against all row expressions. -/
theorem exists_minimum_expression {n : ℕ} (c : Fin n → Fin 100 → Fin n)
    (A : Finset (Fin n)) (W : Word n)
    (hW : value (PresentedGroup.of : Fin n → PresentedGroup (rowRelations c)) W = 1) :
    ∃ T : List (relativeFreeProduct (rowRelations c) (A : Set (Fin n)) × (Fin n × Bool)),
      (∀ e ∈ T, ¬ rowColumns c e.2.1 ⊆ A) ∧
      (T.map (fun e => e.1 *
        value (splitGenerator (rowRelations c) (A : Set (Fin n)))
          (signedRow c e.2.1 e.2.2) * e.1⁻¹)).prod =
        value (splitGenerator (rowRelations c) (A : Set (Fin n))) W ∧
      ∀ U : List (relativeFreeProduct (rowRelations c) (A : Set (Fin n)) × (Fin n × Bool)),
        (U.map (fun e => e.1 *
          value (splitGenerator (rowRelations c) (A : Set (Fin n)))
            (signedRow c e.2.1 e.2.2) * e.1⁻¹)).prod =
          value (splitGenerator (rowRelations c) (A : Set (Fin n))) W → T.length ≤ U.length := by
  classical
  let y := splitGenerator (rowRelations c) (A : Set (Fin n))
  let R := fun t => value y (rowWord c t)
  let keep := fun t => ¬ rowColumns c t ⊆ A
  have hR (t) (ht : ¬ keep t) : R t = 1 :=
    pure_row_split_value c A t (not_not.mp ht)
  let P := fun k => ∃ T : List (relativeFreeProduct (rowRelations c) (A : Set (Fin n)) ×
        (Fin n × Bool)),
      T.length = k ∧ (∀ e ∈ T, keep e.2.1) ∧ conjugateProduct R T = value y W
  have hex : ∃ k, P k := by
    obtain ⟨T, hT, he⟩ := exists_mixed_expression c A W hW
    exact ⟨T.length, T, rfl, hT,
      by
        simp only [value_signedRow] at he
        exact he⟩
  obtain ⟨T, hlen, hT, he⟩ := Nat.find_spec hex
  refine ⟨T, hT, ?_, ?_⟩
  · simp only [value_signedRow]
    exact he
  · intro U hU
    have hU' : conjugateProduct R U = value y W := by
      simp only [value_signedRow] at hU
      exact hU
    let U' := U.filter (fun e => decide (keep e.2.1))
    have hU'keep : ∀ e ∈ U', keep e.2.1 := by
      intro e he
      exact of_decide_eq_true (List.mem_filter.mp he).2
    have hU'val : conjugateProduct R U' = value y W :=
      (conjugateProduct_filter R keep hR U).trans hU'
    calc
      T.length = Nat.find hex := hlen
      _ ≤ U'.length := Nat.find_min' hex ⟨U', rfl, hU'keep, hU'val⟩
      _ ≤ U.length := List.length_filter_le _ _

end Submission.Obl.RankTrackFilling
