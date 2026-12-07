import Submission.P2M.Context_07ffc25c47294b0983faa8946be0d7cc
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Linarith
                                                 
                                                       
                              

open Set

theorem _root_.P2M_Sol_2895a4a255864ae9aeec922cd19a895a.solution {X : Type*} [Nonempty X]
    (w : X → ℝ) (δ q : ℝ) (hδ : 0 < δ) (hq : q < 1)
    (hlower : ∀ x, δ ≤ w x)
    (hdesc : ∀ x, ∃ y, w y ≤ q * w x) : False := by
  classical
  let r := sInf (range w)
  have hne : (range w).Nonempty := range_nonempty w
  have hb : BddBelow (range w) := ⟨δ, by rintro z ⟨x, rfl⟩; exact hlower x⟩
  have hδr : δ ≤ r := le_csInf hne (by rintro z ⟨x, rfl⟩; exact hlower x)
  have hr : 0 < r := hδ.trans_le hδr
  by_cases hqpos : 0 < q
  · have hbound : ∀ x, r ≤ q * w x := by
      intro x
      obtain ⟨y, hy⟩ := hdesc x
      exact (csInf_le hb (mem_range_self y)).trans hy
    have hdiv : r / q ≤ r := by
      apply le_csInf hne
      rintro z ⟨x, rfl⟩
      apply (div_le_iff₀ hqpos).mpr
      simpa only [mul_comm] using hbound x
    have hmul : r ≤ r * q := (div_le_iff₀ hqpos).mp hdiv
    nlinarith
  · obtain ⟨x⟩ := ‹Nonempty X›
    obtain ⟨y, hy⟩ := hdesc x
    have hw : 0 ≤ w x := hδ.le.trans (hlower x)
    have hnonpos : q * w x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hqpos) hw
    have hyδ := hlower y
    linarith

