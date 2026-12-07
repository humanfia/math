-- Adapted from LOT o011/x0019, BraidOrdering.lean at 7e56a20 (x0085).
import Mathlib

namespace Submission.Obl.Piccirillo__wordOfGeometricBraid

open Function

/-- Straight paths from a left-to-right row to these points can intersect
only for points at the same imaginary height. Their order there is fixed. -/
def Admissible {n : ℕ} (u : Fin n → ℂ) : Prop :=
  ∀ i j, i < j → (u i).im = (u j).im → (u i).re < (u j).re

theorem Admissible.injective {n : ℕ} {u : Fin n → ℂ} (hu : Admissible u) : Injective u := by
  intro i j he
  rcases lt_trichotomy i j with h|h|h
  · exact False.elim ((hu _ _ h (congrArg Complex.im he)).ne (congrArg Complex.re he))
  · exact h
  · exact False.elim ((hu _ _ h (congrArg Complex.im he.symm)).ne (congrArg Complex.re he.symm))

def adjacent {n : ℕ} (k : Fin n) : Equiv.Perm (Fin (n+1)) := Equiv.swap k.castSucc k.succ

theorem swap_increases {n : ℕ} (k : Fin n) {i j : Fin (n+1)} (h : i < j)
    (not_pair : ¬(i = k.castSucc ∧ j = k.succ)) : adjacent k i < adjacent k j := by
  simp only [adjacent,Equiv.swap_apply_def]
  split_ifs <;> simp_all only [Fin.ext_iff,Fin.lt_def,Fin.val_succ,Fin.val_castSucc] <;> try omega
  simp at not_pair

theorem Admissible.swap {n : ℕ} {u : Fin (n+1) → ℂ} (hu : Admissible u) (k : Fin n)
    (diff : (u k.castSucc).im ≠ (u k.succ).im) : Admissible (u ∘ adjacent k) := by
  intro i j lt eq
  by_cases hp : i = k.castSucc ∧ j = k.succ
  · obtain ⟨rfl,rfl⟩ := hp
    simp only [Function.comp_apply,adjacent,Equiv.swap_apply_left,Equiv.swap_apply_right] at eq
    exact (diff eq.symm).elim
  · exact hu _ _ (swap_increases k lt hp) eq

private def weight {n : ℕ} (p : Equiv.Perm (Fin n)) : ℕ := ∑ i, (n-i.val)*(p i).val

private theorem weight_decreases {n : ℕ} (p : Equiv.Perm (Fin (n+1))) (k : Fin n)
    (h : p k.succ < p k.castSucc) : weight ((adjacent k).trans p) < weight p := by
  let a := k.castSucc
  let b := k.succ
  have hab : a ≠ b := k.castSucc_lt_succ.ne
  let S := (Finset.univ.erase a).erase b
  have split (f : Fin (n+1) → ℕ) : ∑ i, f i = (∑ i ∈ S, f i) + f b + f a := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ a)]
    rw [← Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨hab.symm,Finset.mem_univ b⟩)]
  let f (i : Fin (n+1)) := (n+1-i.val)*(p i).val
  let f' (i : Fin (n+1)) := (n+1-i.val)*(p (adjacent k i)).val
  have fix : ∑ i ∈ S, f' i = ∑ i ∈ S, f i := by
    apply Finset.sum_congr rfl
    intro i hi
    obtain ⟨hib,hia,hi⟩ := (by simpa [S] using hi : i ≠ b ∧ i ≠ a ∧ i ∈ (Finset.univ : Finset (Fin (n+1))))
    have e : adjacent k i = i := Equiv.swap_apply_of_ne_of_ne hia hib
    change _ * (p (adjacent k i)).val = _
    rw [e]
  change (∑ i, f' i) < ∑ i, f i
  rw [split f',split f,fix]
  have hd : n+1-a.val = n+1-b.val+1 := by simp [a,b]; omega
  have hl : (p b).val < (p a).val := h
  dsimp only [f,f']
  rw [show adjacent k a = b from Equiv.swap_apply_left ..,show adjacent k b = a from Equiv.swap_apply_right ..,hd]
  simp only [Nat.add_mul,Nat.one_mul]
  omega

/-- Any two admissible listings are connected by switches of adjacent points
at different heights. A switch which removes an inversion reduces the weight. -/
theorem order_induction {n : ℕ} (v : Fin (n+1) → ℂ) (hv : Admissible v)
    (P : (Fin (n+1) → ℂ) → Prop) (base : P v)
    (step : ∀ (u : Fin (n+1) → ℂ), Admissible u → ∀ k : Fin n,
      (u k.castSucc).im ≠ (u k.succ).im → P (u ∘ adjacent k) → P u)
    (p : Equiv.Perm (Fin (n+1))) (hp : Admissible (v ∘ p)) : P (v ∘ p) := by
  by_cases hm : StrictMono p
  · rw [hm.eq_id]; exact base
  · obtain ⟨k,hk⟩ := not_forall.mp (mt Fin.strictMono_iff_lt_succ.mpr hm)
    have ne : p k.succ ≠ p k.castSucc := p.injective.ne k.castSucc_lt_succ.ne'
    have lt : p k.succ < p k.castSucc := lt_of_le_of_ne (le_of_not_gt hk) ne
    have diff : (v (p k.castSucc)).im ≠ (v (p k.succ)).im := by
      intro eq
      exact (hv _ _ lt eq.symm).asymm (hp _ _ k.castSucc_lt_succ eq)
    apply step _ hp k diff
    exact order_induction v hv P base step ((adjacent k).trans p) (hp.swap k diff)
termination_by weight p
decreasing_by exact weight_decreases p k lt

end Submission.Obl.Piccirillo__wordOfGeometricBraid
