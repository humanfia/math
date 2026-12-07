import Submission.Port.RealIrreducible
import Submission.Obl.root_essential_loop_component_classification.Sectors

/-! Additivity and full turns for sectors with arbitrary real landing angles. -/

open Complex Set Filter Topology
open scoped ComplexConjugate

namespace Submission.Obl.repelling_equator_orbit_meets_basin

open root_essential_loop_component_classification
open root_essential_loop_component_classification.SectorsAux

lemma secInd_argCh {c p w : ℂ} {b : OpenPartialHomeomorph ℂ ℂ} {α β : ℝ}
    (hB : BoettcherHyp c b) (hα : RayLands b α p) (hβ : RayLands b β p)
    (hw : w ∉ rayCl b p α ∪ rayCl b p β) :
    argCh (fun t => secC b p α β (rad b w) t - w) 0 3 =
      -(secInd c b p α β w : ℂ) * (2 * Real.pi * I) := by
  have hr := rad_pos b w
  have hwP := not_mem_potGe_rad hB w
  have h := argCh_eq_windN (g := fun t : ℝ => secC b p α β (rad b w) t - w)
    (a := 0) (b := 3)
    ((continuous_secC hB hα hβ hr).sub continuous_const)
    (secC_ne hw hwP) (by rw [secC_zero_eq_three hr])
  simpa only [secInd, Int.cast_neg, neg_neg] using h

lemma secInd_add {c p w : ℂ} {b : OpenPartialHomeomorph ℂ ℂ} {α β γ : ℝ}
    (hB : BoettcherHyp c b) (hα : RayLands b α p) (hβ : RayLands b β p)
    (hγ : RayLands b γ p) (hwα : w ∉ rayCl b p α)
    (hwβ : w ∉ rayCl b p β) (hwγ : w ∉ rayCl b p γ) :
    secInd c b p α γ w = secInd c b p α β w + secInd c b p β γ w := by
  have hwαβ : w ∉ rayCl b p α ∪ rayCl b p β := by simp [hwα, hwβ]
  have hwβγ : w ∉ rayCl b p β ∪ rayCl b p γ := by simp [hwβ, hwγ]
  have hwαγ : w ∉ rayCl b p α ∪ rayCl b p γ := by simp [hwα, hwγ]
  have hr := rad_pos b w
  have hwP := not_mem_potGe_rad hB w
  have hαβ := argCh_secC hB hα hβ hr hwαβ hwP
  have hβγ := argCh_secC hB hβ hγ hr hwβγ hwP
  have hαγ := argCh_secC hB hα hγ hr hwαγ hwP
  rw [secInd_argCh hB hα hβ hwαβ] at hαβ
  rw [secInd_argCh hB hβ hγ hwβγ] at hβγ
  rw [secInd_argCh hB hα hγ hwαγ] at hαγ
  have hadd := argCh_add (fun φ => Bpt b (rad b w) φ - w) α β γ
  have hmul : ((secInd c b p α γ w : ℂ) -
      ((secInd c b p α β w : ℂ) + (secInd c b p β γ w : ℂ))) *
      (2 * Real.pi * I) = 0 := by linear_combination hαβ + hβγ - hαγ - hadd
  have h2pi : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  have heq := sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right h2pi)
  exact_mod_cast heq

lemma secInd_full {c p w : ℂ} {b : OpenPartialHomeomorph ℂ ℂ} {α : ℝ}
    (hB : BoettcherHyp c b) (hα : RayLands b α p) (hwα : w ∉ rayCl b p α) :
    secInd c b p α (α + 1) w = 1 := by
  have hβ : RayLands b (α + 1) p := by simpa using rayLands_add_int hα 1
  have hwβ : w ∉ rayCl b p (α + 1) := by
    simpa using (show w ∉ rayCl b p (α + (1 : ℤ)) by rwa [rayCl_add_int])
  have hw : w ∉ rayCl b p α ∪ rayCl b p (α + 1) := by simp [hwα, hwβ]
  have hr := rad_pos b w
  have hwP := not_mem_potGe_rad hB w
  have ha := argCh_secC hB hα hβ hr hw hwP
  rw [secInd_argCh hB hα hβ hw, argCh_equi_full hB hr hwP α] at ha
  have hperiod : rayPt b p (α + 1) = rayPt b p α := by
    simpa using rayPt_add_int (b := b) p α 1
  rw [hperiod] at ha
  have hmul : ((secInd c b p α (α + 1) w : ℂ) - 1) * (2 * Real.pi * I) = 0 := by
    linear_combination -ha
  have h2pi : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  have heq := sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right h2pi)
  exact_mod_cast heq

lemma secInd_three_sum {c p w : ℂ} {b : OpenPartialHomeomorph ℂ ℂ} {α β γ : ℝ}
    (hB : BoettcherHyp c b) (hα : RayLands b α p) (hβ : RayLands b β p)
    (hγ : RayLands b γ p) (hwα : w ∉ rayCl b p α)
    (hwβ : w ∉ rayCl b p β) (hwγ : w ∉ rayCl b p γ) :
    secInd c b p α β w + secInd c b p β γ w + secInd c b p γ (α + 1) w = 1 := by
  have hα1 : RayLands b (α + 1) p := by simpa using rayLands_add_int hα 1
  have hwα1 : w ∉ rayCl b p (α + 1) := by
    simpa using (show w ∉ rayCl b p (α + (1 : ℤ)) by rwa [rayCl_add_int])
  rw [← secInd_add hB hα hβ hγ hwα hwβ hwγ,
    ← secInd_add hB hα hγ hα1 hwα hwγ hwα1, secInd_full hB hα hwα]

end Submission.Obl.repelling_equator_orbit_meets_basin
