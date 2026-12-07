import Mathlib
import Submission.Obl.br3_regular_time_mesh_transfer.Defs
import Submission.Lib.BR3Transport
import Submission.Obl.br3_variable_shape_cap_standardization.ColumnTagSplit
import Submission.Obl.br3_variable_shape_cap_standardization.VariableShape

open Finset

namespace Submission.Obl.br3_regular_time_mesh_transfer

/-- Isotropic transport score, with the row and column marginals computed from the table. -/
noncomputable def score {I J : Type*} [Fintype I] [Fintype J]
    (c : J → ℝ) (ℓ : ℝ) (p : I → J → ℝ) : ℝ :=
  -(∑ i, ∑ j, p i j * (Real.log (p i j / ((∑ k, p i k) * ∑ k, p k j)) +
    2 * Real.log ((∑ k, if c k = c j then p i k else 0) / (∑ k, p i k)))) / ℓ

lemma eventMass_nonneg {I J : Type*} [Fintype I] [Fintype J]
    {p : I → J → ℝ} (hp : ∀ i j, 0 ≤ p i j) (E : I → J → Prop) :
    0 ≤ eventMass p E := by
  classical
  exact sum_nonneg fun i _ => sum_nonneg fun j _ => by
    split_ifs <;> simp [hp i j]

lemma eventMass_add_compl {I J : Type*} [Fintype I] [Fintype J]
    (p : I → J → ℝ) (E : I → J → Prop) :
    eventMass p E + eventMass p (fun i j => ¬ E i j) = ∑ i, ∑ j, p i j := by
  classical
  simp only [eventMass, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases h : E i j <;> simp [h]

lemma eventRestr_nonneg {I J : Type*} [Fintype I] [Fintype J]
    {p : I → J → ℝ} (hp : ∀ i j, 0 ≤ p i j) (E : I → J → Prop) (i : I) (j : J) :
    0 ≤ eventRestr p E i j := by
  classical
  exact div_nonneg (by split_ifs <;> simp [hp i j]) (eventMass_nonneg hp E)

lemma eventRestr_prob {I J : Type*} [Fintype I] [Fintype J]
    (p : I → J → ℝ) (E : I → J → Prop) (hE : 0 < eventMass p E) :
    (∑ i, ∑ j, eventRestr p E i j) = 1 := by
  classical
  simp only [eventRestr, ← sum_div]
  exact div_self hE.ne'

lemma eventRestr_pos {I J : Type*} [Fintype I] [Fintype J]
    {p : I → J → ℝ} (hp : ∀ i j, 0 ≤ p i j) (E : I → J → Prop)
    (i : I) (j : J) (h : 0 < eventRestr p E i j) : E i j ∧ 0 < p i j := by
  classical
  by_cases hE : E i j
  · refine ⟨hE, ?_⟩
    have h' : 0 < p i j / eventMass p E := by simpa [eventRestr, hE] using h
    exact (div_pos_iff.mp h').elim (fun hh => hh.1) (fun hh => False.elim (not_lt_of_ge (hp i j) hh.1))
  · simp [eventRestr, hE] at h

lemma eventRestr_row_le {I J : Type*} [Fintype I] [Fintype J]
    {p : I → J → ℝ} (hp : ∀ i j, 0 ≤ p i j) (E : I → J → Prop) (i : I) :
    (∑ j, eventRestr p E i j) ≤ (∑ j, p i j) / eventMass p E := by
  classical
  simp only [eventRestr, ← sum_div]
  exact div_le_div_of_nonneg_right (sum_le_sum fun j _ => by split_ifs <;> simp [hp i j])
    (eventMass_nonneg hp E)

lemma score_eq_tscore {n m : ℕ} (c : Fin m → ℝ) (ℓ : ℝ) (p : Fin n → Fin m → ℝ) :
    score c ℓ p = Submission.Obl.br3_transport_score_row_conditioning.tscore (fun _ => 0) c ℓ p := by
  simp [score, Submission.Obl.br3_transport_score_row_conditioning.tscore, neg_div]

lemma score_col_equiv {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
    (e : J ≃ K) (c : K → ℝ) (ℓ : ℝ) (p : I → K → ℝ) :
    score (c ∘ e) ℓ (fun i j => p i (e j)) = score c ℓ p := by
  classical
  have hr (i : I) : (∑ j, p i (e j)) = ∑ k, p i k := e.sum_comp _
  have ht (i : I) (k : K) : (∑ j, if c (e j) = c k then p i (e j) else 0) =
      ∑ l, if c l = c k then p i l else 0 :=
    e.sum_comp (fun l => if c l = c k then p i l else 0)
  unfold score
  simp only [Function.comp_apply, hr, ht]
  apply congrArg (fun x : ℝ => -x / ℓ)
  refine sum_congr rfl fun i _ => ?_
  exact Fintype.sum_equiv e _ _ (fun j => rfl)

lemma score_const_tag {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
    [DecidableEq K] (c : J → ℝ) (ℓ : ℝ) (p : I → J → ℝ) (z : K) :
    score (fun jk : J × K => c jk.1) ℓ (fun i jk => if jk.2 = z then p i jk.1 else 0) =
      score c ℓ p := by
  classical
  have hrow (i : I) : (∑ jk : J × K, if jk.2 = z then p i jk.1 else 0) = ∑ j, p i j := by
    simp [Fintype.sum_prod_type]
  have hcol (j : J) (k : K) :
      (∑ i, if k = z then p i j else 0) = if k = z then ∑ i, p i j else 0 := by
    by_cases h : k = z <;> simp [h]
  have htime (i : I) (j : J) :
      (∑ jk : J × K, if c jk.1 = c j then (if jk.2 = z then p i jk.1 else 0) else 0) =
        ∑ k, if c k = c j then p i k else 0 := by
    simp only [Fintype.sum_prod_type]
    refine sum_congr rfl fun j' _ => ?_
    by_cases h : c j' = c j <;> simp [h]
  unfold score
  simp only [hrow, Fintype.sum_prod_type, hcol, htime]
  congr 2
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [sum_eq_single z]
  · simp
  · intro k _ hk
    simp [hk]
  · simp


open Submission.Lib.BR3Transport

lemma score_eq_information {I J : Type*} [Fintype I] [Fintype J]
    (c : J → ℝ) (ℓ : ℝ) (p : I → J → ℝ) (hp : ∀ i j, 0 ≤ p i j) :
    score c ℓ p = -tableInformation p / ℓ -
      2 * (∑ i, ∑ j, p i j * Real.log (fiberMass (p i) c (c j) / (∑ k, p i k))) / ℓ := by
  classical
  rw [tableInformation_eq_sum p hp]
  simp only [score, fiberMass, mul_add, sum_add_distrib, mul_left_comm (p _ _) 2,
    ← mul_sum]
  ring

lemma score_refine_le {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
    [DecidableEq K] (c : J → ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (p : I → J → ℝ) (d : I → J → K) (hp : ∀ i j, 0 ≤ p i j)
    (hprob : (∑ i, ∑ j, p i j) = 1) :
    score c ℓ p ≤ score (fun jk : J × K => c jk.1) ℓ (refineTable p d) +
      Real.log (Fintype.card K) / ℓ := by
  classical
  have hi := tableInformation_refineTable_le p d hp
  rw [hprob, one_mul] at hi
  have hid := div_le_div_of_nonneg_right hi hℓ.le
  rw [add_div] at hid
  rw [score_eq_information c ℓ p hp,
    score_eq_information _ ℓ _ (refineTable_nonneg p d hp)]
  simp_rw [sum_refineTable_row]
  rw [conditional_time_refineTable_eq]
  simp only [neg_div] at *
  linarith

lemma score_column_tag {n K : ℕ} {J : Type*} [Fintype J]
    (c : J → ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) (p : Fin n → J → ℝ)
    (ζ : J → Fin K) (hp : ∀ i j, 0 ≤ p i j)
    (hprob : (∑ i, ∑ j, p i j) = 1) :
    score c ℓ p ≤ ∑ z, eventMass p (fun _ j => ζ j = z) *
      score c ℓ (eventRestr p (fun _ j => ζ j = z)) + 3 * Real.log K / ℓ := by
  classical
  let e : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
  let p' : Fin n → Fin (Fintype.card J) → ℝ := fun i j => p i (e j)
  let ζ' : Fin (Fintype.card J) → Fin K := fun j => ζ (e j)
  have hprob' : (∑ i, ∑ j, p' i j) = 1 := by
    simpa only [p', e.sum_comp] using hprob
  have H := Submission.Obl.br3_variable_shape_cap_standardization.tscore_le_tag_mixture
    ζ' (fun _ => 0) (c ∘ e) hℓ (fun i j => hp i (e j)) hprob'
  rw [← score_eq_tscore, score_col_equiv e] at H
  have hm (z : Fin K) :
      Submission.Obl.br3_variable_shape_cap_standardization.tagMass p' ζ' z =
        eventMass p (fun _ j => ζ j = z) := by
    simp only [Submission.Obl.br3_variable_shape_cap_standardization.tagMass,
      Submission.Obl.br3_variable_shape_cap_standardization.tagRow, p', ζ', eventMass,
]
    refine sum_congr rfl fun i _ => ?_
    refine Fintype.sum_equiv e _ _ (fun j => ?_)
    by_cases hz : ζ (e j) = z <;> simp [hz]
  have hr (z : Fin K) :
      Submission.Obl.br3_variable_shape_cap_standardization.tagRestr p' ζ' z =
        fun i j => eventRestr p (fun _ j => ζ j = z) i (e j) := by
    funext i j
    simp only [Submission.Obl.br3_variable_shape_cap_standardization.tagRestr, hm,
      p', ζ', eventRestr]
    by_cases hz : ζ (e j) = z <;> simp [hz]
  simp only [p', ζ'] at hm hr H
  simpa only [← score_eq_tscore, hm, hr, score_col_equiv e] using H

/-- A deterministic event may depend on both labels. The error is independent of
both alphabet sizes and of the two event probabilities. -/
theorem score_event_split {n m : ℕ} (c : Fin m → ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (p : Fin n → Fin m → ℝ) (E : Fin n → Fin m → Prop)
    (hp : ∀ i j, 0 ≤ p i j) (hprob : (∑ i, ∑ j, p i j) = 1) :
    score c ℓ p ≤ eventMass p E * score c ℓ (eventRestr p E) +
      eventMass p (fun i j => ¬ E i j) * score c ℓ (eventRestr p (fun i j => ¬ E i j)) +
      4 * Real.log 2 / ℓ := by
  classical
  let d : Fin n → Fin m → Fin 2 := fun i j => if E i j then 0 else 1
  let q := refineTable p d
  have hq := refineTable_nonneg p d hp
  have hqprob : (∑ i, ∑ jk, q i jk) = 1 := by
    simpa only [q, sum_refineTable_row] using hprob
  have H1 := score_refine_le c hℓ p d hp hprob
  have H2 := score_column_tag (fun jk : Fin m × Fin 2 => c jk.1) hℓ q Prod.snd hq hqprob
  have hm (z : Fin 2) : eventMass q (fun _ jk => jk.2 = z) =
      eventMass p (fun i j => d i j = z) := by
    unfold eventMass
    simp only [q, refineTable, Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [sum_eq_single z]
    · simp
    · intro k _ hk
      simp [hk]
    · simp
  have hr (z : Fin 2) : eventRestr q (fun _ jk => jk.2 = z) =
      fun i jk => if jk.2 = z then eventRestr p (fun i j => d i j = z) i jk.1 else 0 := by
    funext i jk
    simp only [eventRestr, hm, q, refineTable]
    by_cases hz : jk.2 = z
    · simp only [hz, ite_true]
      by_cases hd : d i jk.1 = z <;> simp [hd]
    · simp only [hz, ite_false, zero_div]
  simp_rw [hm, hr, score_const_tag] at H2
  have hd0 : (fun i j => d i j = 0) = E := by
    funext i j
    simp [d]
  have hd1 : (fun i j => d i j = 1) = (fun i j => ¬ E i j) := by
    funext i j
    simp [d]
  simp only [Fin.sum_univ_two, hd0, hd1] at H2
  simp only [Fintype.card_fin, Nat.cast_ofNat] at H1 H2
  dsimp only [q] at H2
  calc
    _ ≤ score (fun jk => c jk.1) ℓ (refineTable p d) + Real.log 2 / ℓ := H1
    _ ≤ (eventMass p E * score c ℓ (eventRestr p E) +
        eventMass p (fun i j => ¬ E i j) * score c ℓ (eventRestr p (fun i j => ¬ E i j)) +
        3 * Real.log 2 / ℓ) + Real.log 2 / ℓ := add_le_add_left H2 _
    _ = _ := by ring

end Submission.Obl.br3_regular_time_mesh_transfer
