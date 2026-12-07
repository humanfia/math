import Submission.Obl.Piccirillo__sparsePairingOfExtremalChain.Orientation

namespace Submission.Obl.Piccirillo__sparsePairingOfExtremalChain

open Submission.Lib BraidLee SparseLeePairing LeeExtremal
open Submission.Obl.Piccirillo__leeHomologyOfSparsePairing
open Submission.Obl.Piccirillo__leeFusionRetraction (vertical verticalCircles)
open LeeSaddles (countTrue countTrue_reindex)
open scoped Classical SparseLeePairing

variable {b : KnotBraid}

private theorem evaluation_sum (v : Chain) :
    evaluation b v = (v.map (fun x => x.2 * readKey b false x.1)).sum := by
  let m := orientedMask b
  let step (acc : ℤ) (x : Key × ℤ) :=
    if x.1.1 = m then acc + x.2 * character b.strands (layout b m) false x.1.2 else acc
  have h (u : ℤ) : v.foldl step u = u + (v.map fun x => x.2 * readKey b false x.1).sum := by
    induction v generalizing u with
    | nil => simp
    | cons x v ih =>
      rw [List.foldl_cons, ih, List.map_cons, List.sum_cons]
      by_cases he : x.1.1 = m <;> simp [step, readKey, m] at he ⊢ <;> simp [he, add_assoc]
  simpa only [evaluation, step, m, zero_add] using h 0

theorem evaluation_encode (v : Entries b) :
    (evaluation b (encode v) : ℚ) = evaluate v (orientationRow b false) := by
  simp only [evaluation_sum, encode, List.map_map, Int.cast_list_sum, Function.comp_def,
    Int.cast_mul, read_key, evaluate]

private theorem sumAt_indicator (v : Entries b) (a : Enhancement b) :
    (sumAt (encode v) (key a) : ℚ) = evaluate v (fun z => if z = a then 1 else 0) := by
  simp only [sumAt, encode, List.map_map, Int.cast_list_sum, Function.comp_def,
    key_injective.eq_iff, evaluate, Int.cast_ite, Int.cast_zero, mul_ite, mul_one, mul_zero]

theorem orientation_coordinate (o : Bool) (a : Enhancement b) :
    ((coefficients (orientation b o)).getD (key a) 0 : ℚ) = orientationRow b o a := by
  rw [coefficients_lookup, ← encode_vertical, sumAt_indicator, evaluate_vertical]
  simp [mul_ite]

theorem pair_orientation (o : Bool) (v : Entries b) :
    (pair (coefficients (orientation b o)) (encode v) : ℚ) = evaluate v (orientationRow b o) := by
  simp only [pair_sum, encode, List.map_map, Int.cast_list_sum, Function.comp_def, Int.cast_mul,
    orientation_coordinate, evaluate]

private theorem pair_comm (f z : Chain) : pair (coefficients f) z = pair (coefficients z) f := by
  have expand (f z : Chain) : pair (coefficients f) z =
      ∑ i : Fin z.length, ∑ j : Fin f.length,
        if f[j].1 = z[i].1 then z[i].2 * f[j].2 else 0 := by
    rw [pair_sum, ← Fin.sum_univ_fun_getElem]
    apply Finset.sum_congr rfl
    intro i _
    rw [coefficients_lookup, sumAt, ← Fin.sum_univ_fun_getElem, Finset.mul_sum]
    simp [mul_ite]
  rw [expand, expand, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  simp [eq_comm, mul_comm]

theorem pair_orientation_right (o : Bool) (v : Entries b) :
    (pair (coefficients (encode v)) (orientation b o) : ℚ) = evaluate v (orientationRow b o) := by
  rw [pair_comm, pair_orientation]

private theorem character_parity {n : ℕ} (l : Fin n → Bool) :
    LeeMovieRank.character true l =
      (-1 : ℚ) ^ countTrue l * LeeMovieRank.character false l := by
  let factor (o : Bool) (k : Fin n) : ℚ :=
    if l k && (k.val + o.toNat) % 2 == 1 then -1 else 1
  have h (k : Fin n) : factor true k = (if l k then -1 else 1) * factor false k := by
    by_cases hk : k.val % 2 = 1
    · have hs : (k.val+1) % 2 ≠ 1 := by omega
      cases hl : l k <;> simp [factor, hk, hs, hl]
    · have hs : (k.val+1) % 2 = 1 := by omega
      cases hl : l k <;> simp [factor, hk, hs, hl]
  change (∏ k, factor true k) = _ * ∏ k, factor false k
  simp_rw [h]
  rw [Finset.prod_mul_distrib]
  congr 1
  simp [Finset.prod_ite, countTrue, Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem orientationRow_eq (a : Enhancement b) (o : Bool) :
    orientationRow b o a = if a.1 = vertical b then
      LeeMovieRank.character o (fun k => a.2 (circleOf a.1 (⟨0,word_pos b⟩,k))) else 0 := rfl

private theorem row_parity (a : Enhancement b) :
    orientationRow b true a = (-1 : ℚ) ^ xCount a * orientationRow b false a := by
  obtain ⟨s,l⟩ := a
  by_cases h : s = vertical b
  · subst s
    simp only [orientationRow_eq, ite_true]
    rw [character_parity]
    congr 2
    exact countTrue_reindex (verticalCircles b).symm l
  · simp [orientationRow_eq, h]

theorem opposite_nonzero {v : Entries b} {r : ℤ}
    (hr : ∀ x ∈ v, degree b (key x.1) % 4 = r)
    (hn : evaluate v (orientationRow b false) ≠ 0) : evaluate v (orientationRow b true) ≠ 0 := by
  classical
  have ex : ∃ u ∈ v, u.1.1 = vertical b := by
    by_contra! h
    apply hn
    apply List.sum_eq_zero
    intro n hm
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hm
    simp [orientationRow_eq, h x hx]
  obtain ⟨u,hu,hvu⟩ := ex
  let c : ℚ := (-1) ^ xCount u.1
  have row_eq (x : Enhancement b × ℤ) (hx : x ∈ v) :
      orientationRow b true x.1 = c * orientationRow b false x.1 := by
    by_cases hv : x.1.1 = vertical b
    · have hl : (shape x.1.1).count = (shape u.1.1).count :=
        congrArg (fun s : Resolution b => (shape s).count) (hv.trans hvu.symm)
      have he := (hr x hx).trans (hr u hu).symm
      simp only [degree, key, length_labels, count_labels, hl] at he
      have hp : xCount x.1 % 2 = xCount u.1 % 2 := by omega
      rw [row_parity]
      simp only [c, neg_one_pow_eq_ite, Nat.even_iff, hp]
    · simp [orientationRow_eq, hv]
  have eq : evaluate v (orientationRow b true) = c * evaluate v (orientationRow b false) := by
    unfold evaluate
    rw [← List.sum_map_mul_left]
    apply congrArg List.sum (List.map_congr_left ?_)
    intro x hx
    rw [row_eq x hx, mul_left_comm]
  rw [eq]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hn

theorem completion_det (v : Entries b) (d : Bool)
    (hp : evaluate v (orientationRow b false) ≠ 0)
    (hn : evaluate v (orientationRow b true) ≠ 0) : detTest (complete b d (encode v)) := by
  intro he
  have eq := congrArg (fun n : ℤ => (n : ℚ)) he
  cases d <;>
    simp only [complete, Bool.false_eq_true, ite_false, ite_true, markedX_encode, Int.cast_mul,
      pair_orientation, pair_orientation_right, evaluate_marked, one_mul, neg_one_mul] at eq
  all_goals
    apply mul_ne_zero hp hn
    linarith

end Submission.Obl.Piccirillo__sparsePairingOfExtremalChain
