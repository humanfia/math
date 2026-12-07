import Submission.Obl.Piccirillo__braidReadingOfGridMove.CornerData

namespace Submission.Obl.Piccirillo__braidReadingOfGridMove.Corner

open Submission.Lib.RectangularDiagrams

variable {G H : Grid} (D : Data G H)

theorem all_below (T : Finset ℕ) (z : ℕ) (hz : ∀ w ∈ T, w < z) : place T z = T.card+1 := by
  unfold place
  rw [Finset.filter_true_of_mem hz]

theorem Data.high_cases (d : Bool) :
    (D.high d = D.r ∧ D.high (!d) = D.r+1) ∨ (D.high d = D.r+1 ∧ D.high (!d) = D.r) := by
  have h := D.pair
  cases d <;> simp_all only [Bool.not_true, Bool.not_false] <;> tauto

theorem Data.old_below (c : G.Slot) (d : Bool) (h : (row G d c).val = D.r) :
    ∀ z ∈ levels G c, z < D.r := by
  intro z hz
  have ne : z ≠ D.r := by rintro rfl; exact levels_miss G c d (h ▸ hz)
  have := levels_bound hz
  have := D.top
  omega

/-- At an endpoint of the old top row, all the old stationary rows are lower.
The only possible extra stationary row is the other high level. -/
theorem Data.end_levels (c : G.Slot) (d : Bool) (h : (row G d c).val = D.r) :
    levels H (D.col c) = levels G c ∨
      levels H (D.col c) = insert (D.high (!d)) (levels G c) := by
  have hh : (row H d (D.col c)).val = D.high d := by rw [D.old,h,ite_eq_right (lt_irrefl _)]
  have miss := levels_miss H (D.col c) d
  rw [hh] at miss
  have high (z : ℕ) (hz : z ∈ levels H (D.col c)) (nz : ¬ z < D.r) : z = D.high (!d) := by
    have := levels_bound hz
    have := D.size
    have := D.top
    have hne : z ≠ D.high d := fun e => miss (e ▸ hz)
    rcases D.high_cases d with h | h <;> omega
  by_cases other : D.high (!d) ∈ levels H (D.col c)
  · right; ext z
    by_cases hz : z < D.r
    · have ne : z ≠ D.high (!d) := by have := D.high_bounds (!d); omega
      simpa only [Finset.mem_insert, ne, false_or] using D.low_levels c z hz
    · have old : z ∉ levels G c := fun e => hz (D.old_below c d h z e)
      simp only [Finset.mem_insert, old, or_false]
      exact ⟨fun e => high z e hz, fun e => e ▸ other⟩
  · left; ext z
    by_cases hz : z < D.r
    · exact D.low_levels c z hz
    · have no : z ∉ levels H (D.col c) := fun e => other (high z e hz ▸ e)
      have old : z ∉ levels G c := fun e => hz (D.old_below c d h z e)
      simp [no,old]

theorem Data.high_new (c : G.Slot) (d : Bool) (h : (row G d c).val = D.r) :
    D.high (!d) ∉ levels G c := fun e => by
  have := D.old_below c d h _ e
  have := D.high_bounds (!d)
  omega

include D in
theorem Data.index_cases : H.index = G.index ∨ H.index = G.index+1 := by
  let t : G.Slot := ⟨D.r,by have := D.top; omega⟩
  let c := G.xRow.symm t
  have ht : (row G true c).val = D.r := congrArg Fin.val (G.xRow.apply_symm_apply t)
  have he := levels_card H (D.col c)
  have hh := levels_card G c
  rcases D.end_levels c true ht with e | e
  · rw [e] at he; omega
  · rw [e,Finset.card_insert_of_notMem (D.high_new c true ht)] at he; omega

theorem Data.old_top_rank (c : G.Slot) (d : Bool) (h : (row G d c).val = D.r) :
    G.rank c (row G d c) = G.index := by
  rw [levels_rank,h,all_below _ _ (D.old_below c d h),levels_card]

theorem Data.rank_emb (c : G.Slot) (d : Bool) :
    H.rank (D.col c) (row H d (D.col c)) = G.rank c (row G d c) +
      (if (row G d c).val = D.r ∧ D.high d = D.r+1 ∧ H.index = G.index+1 then 1 else 0) := by
  rw [levels_rank,levels_rank,D.old]
  let z := (row G d c).val
  change place (levels H (D.col c)) (if z < D.r then z else D.high d) = place (levels G c) z + _
  have htop := D.top
  by_cases hz : z < D.r
  · have hn : (row G d c).val ≠ D.r := Nat.ne_of_lt hz
    simp only [ite_eq_left hz, hn, false_and, ↓reduceIte,Nat.add_zero]
    unfold place
    have e : (levels H (D.col c)).filter (· < z) = (levels G c).filter (· < z) := by
      ext x
      by_cases h : x < z
      · simp [h,D.low_levels c x (h.trans hz)]
      · simp [h]
    rw [e]
  · have le : z < G.size.val := (row G d c).isLt
    have eq : z = D.r := by omega
    have at_r : (row G d c).val = D.r := eq
    have p : ∀ w, D.r ≤ w → place (levels G c) w = G.index := by
      intro w hw
      rw [all_below _ _ (fun q h => (D.old_below c d at_r q h).trans_le hw),levels_card]
    simp only [eq,at_r,ite_eq_right (lt_irrefl D.r),true_and,p D.r le_rfl]
    have he := levels_card H (D.col c)
    have hh := levels_card G c
    rcases D.end_levels c d at_r with e | e
    · rw [e] at he ⊢
      rw [p _ (D.high_bounds d).1, ite_eq_right (by omega), Nat.add_zero]
    · have ne := D.high_new c d at_r
      rw [e, Finset.card_insert_of_notMem ne] at he
      rw [e,place_insert _ _ _ ne,p _ (D.high_bounds d).1]
      have hindex : H.index = G.index+1 := by omega
      rcases D.high_cases d with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> simp [h₁,h₂,hindex]

theorem Data.extra_empty : H.columnWord ⟨D.u,D.bound⟩ = [] := by
  let c : H.Slot := ⟨D.u,D.bound⟩
  have o : D.r ≤ (H.oRow c).val := D.extra false
  have x : D.r ≤ (H.xRow c).val := D.extra true
  have ne : (H.xRow c).val ≠ (H.oRow c).val := Fin.ext_iff.not.mp (H.separate c)
  have hx := H.xRow c |>.isLt
  have ho := H.oRow c |>.isLt
  have top := D.top
  have size := D.size
  have lo (a : ℕ) (ha : a ∈ levels H c) : a < D.r := by
    have hb := levels_bound ha
    have nx : a ≠ (H.xRow c).val := fun e => levels_miss H c true (e ▸ ha)
    have no : a ≠ (H.oRow c).val := fun e => levels_miss H c false (e ▸ ha)
    omega
  have rank (a : H.Slot) (h : D.r ≤ a.val) : H.rank c a = (levels H c).card+1 := by
    rw [levels_rank,all_below _ _ (fun q hq => (lo q hq).trans_le h)]
  change Grid.underpass (H.rank c (H.oRow c)) (H.rank c (H.xRow c)) = _
  simp [rank _ o, rank _ x, Grid.underpass]

end Submission.Obl.Piccirillo__braidReadingOfGridMove.Corner
