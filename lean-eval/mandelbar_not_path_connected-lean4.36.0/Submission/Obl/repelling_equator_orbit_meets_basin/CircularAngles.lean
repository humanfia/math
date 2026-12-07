import Submission.Port.RealIrreducible
import Submission.Obl.repelling_equator_orbit_meets_basin.CircularAccess

/-! The order reversal of multiplication by minus two on a finite ray portrait. -/

open Set

namespace Submission.Obl.repelling_equator_orbit_meets_basin

attribute [local instance] LinearOrder.toCircularOrder

lemma reverse_turns_on_short_arc {a b c u v w : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) (hac : c - a < 1 / 2)
    (hu : u ∈ Ico (0 : ℝ) 1) (hv : v ∈ Ico (0 : ℝ) 1)
    (hw : w ∈ Ico (0 : ℝ) 1)
    (ha : ∃ k : ℤ, u + 2 * a = k) (hb : ∃ k : ℤ, v + 2 * b = k)
    (hc : ∃ k : ℤ, w + 2 * c = k) : btw w v u := by
  obtain ⟨ka, hka⟩ := ha
  obtain ⟨kb, hkb⟩ := hb
  obtain ⟨kc, hkc⟩ := hc
  have hkab : (-1 : ℝ) < ((kb - ka : ℤ) : ℝ) := by push_cast; linarith [hu.2, hv.1]
  have hkbc : (-1 : ℝ) < ((kc - kb : ℤ) : ℝ) := by push_cast; linarith [hv.2, hw.1]
  have hkac : ((kc - ka : ℤ) : ℝ) < 2 := by push_cast; linarith [hu.1, hw.2]
  have hiab : (-1 : ℤ) < kb - ka := by exact_mod_cast hkab
  have hibc : (-1 : ℤ) < kc - kb := by exact_mod_cast hkbc
  have hiac : kc - ka < (2 : ℤ) := by exact_mod_cast hkac
  have hcases : (kb = ka ∧ kc = ka) ∨ (kb = ka ∧ kc = ka + 1) ∨
      (kb = ka + 1 ∧ kc = ka + 1) := by omega
  rw [btw_iff]
  rcases hcases with ⟨hba, hca⟩ | ⟨hba, hca⟩ | ⟨hba, hca⟩
  · rw [hba] at hkb
    rw [hca] at hkc
    exact Or.inl ⟨by linarith, by linarith⟩
  · rw [hba] at hkb
    rw [hca, Int.cast_add, Int.cast_one] at hkc
    exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
  · rw [hba, Int.cast_add, Int.cast_one] at hkb
    rw [hca, Int.cast_add, Int.cast_one] at hkc
    exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)

lemma minus_two_perm_involutive {S : Set ℝ} (hfin : S.Finite)
    (hunit : S ⊆ Ico (0 : ℝ) 1) (σ : Equiv.Perm S)
    (hlift : ∀ a : S, ∃ k : ℤ, (σ a : ℝ) + 2 * (a : ℝ) = k)
    (hlong : ∀ a b c : S, a < b → b < c →
      1 / 2 < (b : ℝ) - a ∨ 1 / 2 < (c : ℝ) - b ∨ 1 / 2 < (a : ℝ) + 1 - c) :
    Function.Involutive σ := by
  classical
  let : Finite S := hfin.to_subtype
  have hordered (a b c : S) (hab : a < b) (hbc : b < c) : btw (σ c) (σ b) (σ a) := by
    have hreal : btw (σ c : ℝ) (σ b : ℝ) (σ a : ℝ) := by
      rcases hlong a b c hab hbc with h | h | h
      · have ha1 : ∃ k : ℤ, (σ a : ℝ) + 2 * ((a : ℝ) + 1) = k := by
          obtain ⟨k, hk⟩ := hlift a
          refine ⟨k + 2, ?_⟩
          push_cast
          linarith
        have ha0 := hunit a.property
        have hc1 := hunit c.property
        exact (reverse_turns_on_short_arc hbc.le (by linarith [ha0.1, hc1.2])
          (by linarith) (hunit (σ b).property) (hunit (σ c).property)
          (hunit (σ a).property) (hlift b) (hlift c) ha1).cyclic_left
      · have ha1 : ∃ k : ℤ, (σ a : ℝ) + 2 * ((a : ℝ) + 1) = k := by
          obtain ⟨k, hk⟩ := hlift a
          refine ⟨k + 2, ?_⟩
          push_cast
          linarith
        have hb1 : ∃ k : ℤ, (σ b : ℝ) + 2 * ((b : ℝ) + 1) = k := by
          obtain ⟨k, hk⟩ := hlift b
          refine ⟨k + 2, ?_⟩
          push_cast
          linarith
        have ha0 := hunit a.property
        have hc1 := hunit c.property
        exact (reverse_turns_on_short_arc (by linarith [ha0.1, hc1.2])
          (by have hab' : (a : ℝ) < b := hab; linarith) (by linarith)
          (hunit (σ c).property) (hunit (σ a).property) (hunit (σ b).property)
          (hlift c) ha1 hb1).cyclic_right
      · exact reverse_turns_on_short_arc hab.le hbc.le (by linarith)
          (hunit (σ a).property) (hunit (σ b).property) (hunit (σ c).property)
          (hlift a) (hlift b) (hlift c)
    exact hreal
  have hlinear (a b c : S) (hab : a ≤ b) (hbc : b ≤ c) : btw (σ c) (σ b) (σ a) := by
    rcases eq_or_lt_of_le hab with rfl | hab
    · exact btw_rfl_right
    rcases eq_or_lt_of_le hbc with rfl | hbc
    · exact btw_rfl_left
    exact hordered a b c hab hbc
  have hweak (a b c : S) (h : btw a b c) : btw (σ c) (σ b) (σ a) := by
    rcases h with ⟨hab, hbc⟩ | ⟨hbc, hca⟩ | ⟨hca, hab⟩
    · exact hlinear a b c hab hbc
    · exact (hlinear b c a hbc hca).cyclic_left
    · exact (hlinear c a b hca hab).cyclic_right
  apply reverse_btw_perm_involutive σ
  intro a b c
  refine ⟨?_, hweak c b a⟩
  intro h
  by_contra hn
  have habc := (btw_total a b c).resolve_right hn
  rcases h.antisymm (hweak a b c habc) with h | h | h
  · have := σ.injective h
    subst b
    exact hn btw_rfl_right
  · have := σ.injective h
    subst c
    exact hn btw_rfl_left
  · have := σ.injective h
    subst c
    exact hn btw_rfl_left_right

end Submission.Obl.repelling_equator_orbit_meets_basin
