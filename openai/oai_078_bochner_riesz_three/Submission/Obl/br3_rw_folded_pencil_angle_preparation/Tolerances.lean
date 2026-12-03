/-
Adapted from this LOT tree, o162, branch x0587, commit b6738e8.
Source: Submission/Obl/br3_rw_small_slope_preprojection_extraction/Tolerances.lean.
Module paths and namespaces changed for the frozen o171 child.
-/
import Submission.Obl.br3_rw_folded_pencil_angle_preparation.Preparation

namespace Submission.Obl.br3_rw_folded_pencil_angle_preparation

theorem upperPopulation_mono_eta {δ η η' d : ℝ} {P : Finset Plane}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hη : η ≤ η')
    (H : UpperPopulation δ η d P) : UpperPopulation δ η' d P :=
  H.mono_constant hδ
    (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (neg_le_neg hη))

theorem lowerPopulation_mono_eta {δ η η' d : ℝ} {P : Finset Plane}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hη : η ≤ η')
    (H : LowerPopulation δ η d P) : LowerPopulation δ η' d P := by
  intro x hx R hδR hR1
  apply le_trans _ (H x hx R hδR hR1)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 hη)
      (Real.rpow_nonneg (hδ.le.trans hδR) _)) (Nat.cast_nonneg _)

theorem incidenceData_mono_eta {δ η η' s d : ℝ} {P : Finset Plane}
    {m : ℕ} {T : Plane → Finset Plane}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hη : η ≤ η')
    (H : IncidenceData δ η s d P m T) : IncidenceData δ η' s d P m T := by
  refine ⟨H.1, H.2.1, H.2.2.1,
    upperPopulation_mono_eta hδ hδ1 hη H.2.2.2.1, H.2.2.2.2.1, ?_⟩
  intro x hx
  obtain ⟨hcard, hbox, hsep, hnc, hinc⟩ := H.2.2.2.2.2 x hx
  exact ⟨hcard, hbox, hsep, upperPopulation_mono_eta hδ hδ1 hη hnc, hinc⟩

theorem lineCount_mono_excess {δ t ξ ξ' : ℝ} {m n : ℕ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hξ : ξ ≤ ξ')
    (H : (n : ℝ) < δ ^ (-(t + ξ)) * m) :
    (n : ℝ) ≤ δ ^ (-(t + ξ')) * m := by
  apply H.le.trans
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Real.rpow_le_rpow_of_exponent_ge hδ hδ1
  linarith

end Submission.Obl.br3_rw_folded_pencil_angle_preparation
