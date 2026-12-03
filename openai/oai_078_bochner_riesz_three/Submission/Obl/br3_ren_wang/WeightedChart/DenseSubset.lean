-- Integrated from this LOT tree, o005/x0093, commit 0c248271,
-- WeightedChart/DenseSubset.lean; existing attribution follows.
-- Adapted from this LOT tree, o209/x0826, commit 028dcf8400f2aa2126ef54c04435bef51b4b8bda.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/ChartRegular/DenseSubset.lean.
-- Original attribution and proof retained; owned namespaces/imports adapted.
import Submission.Lib.BR3ABCTools.MixtureNC

/-!
A large event retains many atoms after rows of low ORIGINAL relative
mass are removed. This is the accepted original-row selector, specialized
to counts; the reference rows are never recomputed from the event.
-/

set_option autoImplicit false

namespace Submission.Obl.br3_ren_wang.WeightedChart

open Finset

theorem exists_row_retained_subset {Ω Y : Type*} [DecidableEq Ω] [DecidableEq Y]
    (G F : Finset Ω) (hFG : F ⊆ G) (hG : G.Nonempty) (pt : Ω → Y)
    {α θ : ℝ} (hθ : 0 ≤ θ) (hθα : θ < α) (hmass : α * G.card ≤ (F.card : ℝ)) :
    ∃ H : Finset Ω, H ⊆ F ∧ H.Nonempty ∧ (α - θ) * G.card ≤ (H.card : ℝ) ∧
      ∀ y ∈ H.image pt,
        θ * ((G.filter (fun ω => pt ω = y)).card : ℝ) ≤
          (H.filter (fun ω => pt ω = y)).card := by
  classical
  obtain ⟨H, hHF, hret, hrow⟩ := Submission.Lib.BR3ABCTools.retain_cells_with_reference_mass
    G F hFG (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ)) pt hθ (fun _ _ => zero_le_one)
  simp only [sum_const, nsmul_eq_mul, mul_one] at hret hrow
  have hmassH : (α - θ) * G.card ≤ (H.card : ℝ) := by linarith only [hmass, hret]
  have hH : H.Nonempty := card_pos.mp (Nat.cast_pos.mp
    ((mul_pos (sub_pos.mpr hθα) (Nat.cast_pos.mpr hG.card_pos)).trans_le hmassH))
  refine ⟨H, hHF, hH, hmassH, ?_⟩
  intro y hy
  obtain ⟨ω, hω, rfl⟩ := mem_image.mp hy
  exact hrow (pt ω) ⟨ω, mem_filter.mpr ⟨hω, rfl⟩⟩

end Submission.Obl.br3_ren_wang.WeightedChart
