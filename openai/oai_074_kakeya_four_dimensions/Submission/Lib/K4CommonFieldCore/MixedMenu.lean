/- Adapted from: here:o250
Session x0877; original source Submission/Obl/k4_horizontal_wide_interval_return/MixedMenu.lean. -/
import Submission.Lib.K4CommonFieldCore.GridField

namespace Submission.Lib.K4CommonFieldCore

open MeasureTheory Set Finset
open scoped ENNReal Classical

/-- One of finitely many affine models occupies a long part of the
original line. Thus a finite local menu suffices to remove the mixed term. -/
theorem mixed_coefficient_bound_of_menu (β : Fin 4 → ℝ)
    {x₀ y₀ a₁ a₂ E η sep L : ℝ} (S : Set ℝ) (menu : Finset (ℝ × ℝ))
    (hη : 0 < η) (hη1 : η ≤ 1) (hE : 0 ≤ E) (hsep : 0 < sep)
    (ha₁ : sep ≤ |a₁|) (ha₂ : sep ≤ |a₂|)
    (hS : S ⊆ Icc (0 : ℝ) 1)
    (hmass : ENNReal.ofReal η ≤ volume S)
    (hL : 1 ≤ L) (hcard : (menu.card : ℝ) ≤ L)
    (hfit : ∀ t ∈ S, ∃ a ∈ menu,
      |bilinearValue β (x₀+t*a₁) (y₀+t*a₂) - (a.1+a.2*t)| ≤ E) :
    |β 3| ≤ 8 * ((24 / (η/L)) ^ 2 * E) / sep ^ 2 := by
  classical
  let A (a : ℝ × ℝ) := {t ∈ S |
    |bilinearValue β (x₀+t*a₁) (y₀+t*a₂) - (a.1+a.2*t)| ≤ E}
  have hcover : S ⊆ ⋃ a ∈ menu, A a := by
    intro t ht
    obtain ⟨a, ha, hgood⟩ := hfit t ht
    exact mem_iUnion.mpr ⟨a, mem_iUnion.mpr ⟨ha, ht, hgood⟩⟩
  have hsum : ENNReal.ofReal η ≤ ∑ a ∈ menu, volume (A a) :=
    hmass.trans ((measure_mono hcover).trans (measure_biUnion_finset_le menu A))
  have hne : menu.Nonempty := by
    by_contra hn
    have he := Finset.not_nonempty_iff_eq_empty.mp hn
    rw [he, Finset.sum_empty] at hsum
    exact (ENNReal.ofReal_pos.mpr hη).not_ge hsum
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hηL : 0 < η/L := div_pos hη hL0
  have hbudget : (∑ _a ∈ menu, ENNReal.ofReal (η/L)) ≤ ENNReal.ofReal η := by
    calc _ = ENNReal.ofReal ((menu.card : ℝ)*(η/L)) := by
          simp only [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul
            (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal (L*(η/L)) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcard hηL.le)
      _ = ENNReal.ofReal η := by congr 1; field_simp
  obtain ⟨a, ha, hAmass⟩ := ENNReal.exists_le_of_sum_le hne (hbudget.trans hsum)
  apply mixed_coefficient_bound β (A a) hηL (by
    rw [div_le_iff₀ hL0]
    linarith) hE hsep ha₁ ha₂ (fun t ht => hS ht.1) hAmass
  exact fun t ht => ht.2

end Submission.Lib.K4CommonFieldCore
