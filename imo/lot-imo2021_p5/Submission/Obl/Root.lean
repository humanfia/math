import ChallengeDeps
import Submission.Helpers

open Imo2021P5

namespace Submission.Obl.Root

/-- The arrangement after `t` moves, starting from `p` with the move counter at `0`. -/
def seq (p : Position) (t : ℕ) : Position := (move^[t] (p, 0)).1

lemma counter_eq (p : Position) (t : ℕ) :
    (move^[t] (p, 0)).2 = (⟨t % 2021, Nat.mod_lt t (by norm_num)⟩ : Fin 2021) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    cases h : move^[t] (p, 0) with
    | mk a b =>
      simp only [move, h] at ih ⊢
      rw [ih]
      ext
      simp [Fin.val_add, Nat.add_mod]

lemma move_iter (p : Position) (t : ℕ) :
    move^[t] (p, 0) = (seq p t, (⟨t % 2021, Nat.mod_lt t (by norm_num)⟩ : Fin 2021)) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [move]
    rw [Prod.mk.injEq]
    constructor
    · unfold seq
      rw [Function.iterate_succ_apply', ih]
      simp only [move]
    · ext
      simp [Fin.val_add, Nat.add_mod]

lemma seq_succ (p : Position) (t : ℕ) :
    seq p (t + 1) = (seq p t).trans
      (Equiv.swap (((seq p t).swapped (⟨t % 2021, Nat.mod_lt t (by norm_num)⟩ : Fin 2021)).1)
                  (((seq p t).swapped (⟨t % 2021, Nat.mod_lt t (by norm_num)⟩ : Fin 2021)).2)) := by
  have h := move_iter p (t + 1)
  rw [Function.iterate_succ_apply', move_iter p t] at h
  simp only [move] at h
  exact (Prod.ext_iff.mp h).1.symm

lemma seq_succ' (p : Position) (t : ℕ) (ht : t < 2021) :
    seq p (t + 1) = (seq p t).trans
      (Equiv.swap (((seq p t).swapped (⟨t, ht⟩ : Fin 2021)).1)
                  (((seq p t).swapped (⟨t, ht⟩ : Fin 2021)).2)) := by
  simpa [Nat.mod_eq_of_lt ht] using seq_succ p t

/-- Number of cyclic edges (hole `i` to hole `i+1`) crossing the value cut at `t`
from below to above. -/
def Y (q : Position) (t : ℕ) : ℕ :=
  (Finset.univ.filter (fun i : Fin 2021 => (q i).val < t ∧ t ≤ (q (i + 1)).val)).card

lemma Y_trans_swap {q : Position} {t : ℕ} {x y : Fin 2021}
    (hxy : (x.val < t ↔ y.val < t)) :
    Y (q.trans (Equiv.swap x y)) t = Y q t := by
  unfold Y
  have hfilter : Finset.univ.filter
        (fun i : Fin 2021 => ((q.trans (Equiv.swap x y)) i).val < t ∧
          t ≤ ((q.trans (Equiv.swap x y)) (i + 1)).val)
      = Finset.univ.filter (fun i : Fin 2021 => (q i).val < t ∧ t ≤ (q (i + 1)).val) := by
    apply Finset.filter_congr
    intro i _
    have key : ∀ z : Fin 2021, (Equiv.swap x y z).val < t ↔ z.val < t := by
      intro z
      rw [Equiv.swap_apply_def]
      split_ifs with h1 h2
      · rw [h1]; exact hxy.symm
      · rw [h2]; exact hxy
      · rfl
    have key2 : ∀ z : Fin 2021, t ≤ (Equiv.swap x y z).val ↔ t ≤ z.val := by
      intro z
      rw [← not_lt, ← not_lt]
      exact not_congr (key z)
    simp only [Equiv.trans_apply]
    exact ⟨fun ⟨h1, h2⟩ => ⟨(key (q i)).mp h1, (key2 (q (i + 1))).mp h2⟩,
           fun ⟨h1, h2⟩ => ⟨(key (q i)).mpr h1, (key2 (q (i + 1))).mpr h2⟩⟩
  rw [hfilter]

lemma Y_cut (q : Position) (t : ℕ) (ht : t < 2021) :
    Y q (t + 1) + (if (q (q.symm ⟨t, ht⟩ - 1)).val < t then 1 else 0)
      = Y q t + (if t < (q (q.symm ⟨t, ht⟩ + 1)).val then 1 else 0) := by
  classical
  set k : Fin 2021 := ⟨t, ht⟩ with hk
  set h : Fin 2021 := q.symm k with hh
  have hqh : q h = k := q.apply_symm_apply k
  have hkval : k.val = t := rfl
  have hsub : h - 1 + 1 = h := by fin_omega
  have hne1 : h - 1 ≠ h := by fin_omega
  have hne2 : h ≠ h - 1 := fun hc => hne1 hc.symm
  have hqi : ∀ i : Fin 2021, q i ≠ k → (q i).val ≠ t := by
    intro i hi hv
    apply hi
    exact Fin.ext (by rw [hv, hkval])
  have hpt : ∀ i : Fin 2021,
      (if (q i).val < t + 1 ∧ t + 1 ≤ (q (i + 1)).val then (1 : ℕ) else 0)
        + (if i = h - 1 then (if (q (h - 1)).val < t then 1 else 0) else 0)
      = (if (q i).val < t ∧ t ≤ (q (i + 1)).val then (1 : ℕ) else 0)
        + (if i = h then (if t < (q (h + 1)).val then 1 else 0) else 0) := by
    intro i
    by_cases hi1 : i = h - 1
    · subst hi1
      rw [hsub, hqh]
      simp [hkval, hne1]
    · by_cases hi2 : i = h
      · subst hi2
        simp [hkval, hqh, hne2]
      · have h1 : (q i).val ≠ t := by
          apply hqi i
          intro heq
          exact hi2 (q.injective (by rw [heq, hqh]))
        have h2 : (q (i + 1)).val ≠ t := by
          apply hqi (i + 1)
          intro heq
          have hh_eq : i + 1 = h := q.injective (by rw [heq, hqh])
          apply hi1
          fin_omega
        simp only [if_neg hi1, if_neg hi2, add_zero]
        split_ifs
        all_goals omega
  rw [Y, Y, Finset.card_filter, Finset.card_filter]
  have hsum := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin 2021)) = Finset.univ)
    (fun i _ => hpt i)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  rw [Finset.sum_ite_eq', Finset.sum_ite_eq'] at hsum
  simpa using hsum

/-- If neither `x` nor `y` straddles `k = ⟨t, ht⟩` around `k`, then they are both
below or both above the cut at `t`. -/
lemma side_cases {t : ℕ} {x y : Fin 2021}
    (hx : x.val ≠ t) (hy : y.val ≠ t)
    (h1 : ¬ (x.val < t ∧ t < y.val)) (h2 : ¬ (y.val < t ∧ t < x.val)) :
    (x.val < t ∧ y.val < t) ∨ (t < x.val ∧ t < y.val) := by
  rcases lt_trichotomy x.val t with h | h | h
  · rcases lt_trichotomy y.val t with h2' | h2' | h2'
    · exact Or.inl ⟨h, h2'⟩
    · exact absurd h2' hy
    · exfalso
      exact h1 ⟨h, h2'⟩
  · exact absurd h hx
  · rcases lt_trichotomy y.val t with h2' | h2' | h2'
    · exfalso
      exact h2 ⟨h2', h⟩
    · exact absurd h2' hy
    · exact Or.inr ⟨h, h2'⟩

end Submission.Obl.Root

namespace Submission

open Submission.Obl.Root

theorem imo2021_p5 (p : Position) :
    ∃ k, (((p.nth k).swapped k).1 < k ∧ k < ((p.nth k).swapped k).2) ∨
      (((p.nth k).swapped k).2 < k ∧ k < ((p.nth k).swapped k).1) := by
  classical
  by_contra hcon
  have hcon' : ∀ k : Fin 2021,
      ¬ (((p.nth k).swapped k).1 < k ∧ k < ((p.nth k).swapped k).2) ∧
      ¬ (((p.nth k).swapped k).2 < k ∧ k < ((p.nth k).swapped k).1) := by
    intro k
    exact ⟨fun ha => hcon ⟨k, Or.inl ha⟩, fun hb => hcon ⟨k, Or.inr hb⟩⟩
  have step : ∀ (t : ℕ) (ht : t < 2021),
      Y (seq p (t + 1)) (t + 1) + 1 = Y (seq p t) t ∨
      Y (seq p (t + 1)) (t + 1) = Y (seq p t) t + 1 := by
    intro t ht
    obtain ⟨h1, h2⟩ := hcon' (⟨t, ht⟩ : Fin 2021)
    rw [show p.nth (⟨t, ht⟩ : Fin 2021) = seq p t from rfl] at h1 h2
    set k : Fin 2021 := ⟨t, ht⟩ with hk
    set q : Position := seq p t with hq
    set x : Fin 2021 := (q.swapped k).1 with hx
    set y : Fin 2021 := (q.swapped k).2 with hy
    have hxk : x ≠ k := by
      rw [hx]
      simp only [Position.swapped]
      intro heq
      have h2 : q (q.symm k - 1) = q (q.symm k) := by
        rw [q.apply_symm_apply k]
        exact heq
      have hc : q.symm k - 1 = q.symm k := q.injective h2
      exact absurd hc (by fin_omega : q.symm k - 1 ≠ q.symm k)
    have hyk : y ≠ k := by
      rw [hy]
      simp only [Position.swapped]
      intro heq
      have h2 : q (q.symm k + 1) = q (q.symm k) := by
        rw [q.apply_symm_apply k]
        exact heq
      have hc : q.symm k + 1 = q.symm k := q.injective h2
      exact absurd hc (by fin_omega : q.symm k + 1 ≠ q.symm k)
    have hkval : k.val = t := rfl
    have hxv : x.val ≠ t := by
      intro hv
      apply hxk
      rw [hk]
      exact Fin.ext (by simpa using hv)
    have hyv : y.val ≠ t := by
      intro hv
      apply hyk
      rw [hk]
      exact Fin.ext (by simpa using hv)
    have h1v : ¬ (x.val < t ∧ t < y.val) := by
      rintro ⟨ha, hb⟩
      apply h1
      exact ⟨by rw [Fin.lt_def, hkval]; exact ha,
             by rw [Fin.lt_def, hkval]; exact hb⟩
    have h2v : ¬ (y.val < t ∧ t < x.val) := by
      rintro ⟨ha, hb⟩
      apply h2
      exact ⟨by rw [Fin.lt_def, hkval]; exact ha,
             by rw [Fin.lt_def, hkval]; exact hb⟩
    have hsides := side_cases hxv hyv h1v h2v
    have hstep : seq p (t + 1) = q.trans (Equiv.swap x y) := by
      rw [seq_succ' p t ht, ← hq, ← hk, ← hx, ← hy]
    have hsame : (x.val < t ↔ y.val < t) := by
      rcases hsides with ⟨hxl, hyl⟩ | ⟨hxg, hyg⟩
      · exact ⟨fun _ => hyl, fun _ => hxl⟩
      · exact ⟨fun hc => absurd hc (by omega), fun hc => absurd hc (by omega)⟩
    have hswap := Y_trans_swap (q := q) (t := t) (x := x) (y := y) hsame
    have hsymm : (q.trans (Equiv.swap x y)).symm (⟨t, ht⟩ : Fin 2021) = q.symm k := by
      rw [← hk]
      rw [show (q.trans (Equiv.swap x y)).symm = (Equiv.swap x y).trans q.symm from rfl]
      simp only [Equiv.trans_apply]
      rw [Equiv.swap_apply_of_ne_of_ne hxk.symm hyk.symm]
    have hq1 : (q.trans (Equiv.swap x y)) (q.symm k - 1) = y := by
      rw [Equiv.trans_apply]
      have hqx : q (q.symm k - 1) = x := by rw [hx]; rfl
      rw [hqx, Equiv.swap_apply_left]
    have hq2 : (q.trans (Equiv.swap x y)) (q.symm k + 1) = x := by
      rw [Equiv.trans_apply]
      have hqy : q (q.symm k + 1) = y := by rw [hy]; rfl
      rw [hqy, Equiv.swap_apply_right]
    have hcut := Y_cut (q.trans (Equiv.swap x y)) t ht
    rw [hsymm, hq1, hq2] at hcut
    rcases hsides with ⟨hxl, hyl⟩ | ⟨hxg, hyg⟩
    · left
      rw [if_pos hyl, if_neg (by omega : ¬ t < x.val), add_zero] at hcut
      rw [hstep]
      rw [hswap] at hcut
      exact hcut
    · right
      rw [if_neg (by omega : ¬ y.val < t), if_pos hxg, add_zero] at hcut
      rw [hstep]
      rw [hswap] at hcut
      exact hcut
  have hY0 : Y (seq p 0) 0 = 0 := by
    simp [Y]
  have hY2021 : Y (seq p 2021) 2021 = 0 := by
    simp [Y]
  have hpar : ∀ t, t ≤ 2021 → Y (seq p t) t % 2 = t % 2 := by
    intro t
    induction t with
    | zero => intro _; rw [hY0]
    | succ t ih =>
      intro ht
      have ht' : t < 2021 := by omega
      have hprev : Y (seq p t) t % 2 = t % 2 := ih (by omega)
      rcases step t ht' with hs | hs <;> omega
  have hfin := hpar 2021 (le_refl 2021)
  rw [hY2021] at hfin
  omega

end Submission
