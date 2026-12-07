import Submission.Obl.br3_rw_original_marginal_robust_completion.Restoration

namespace Submission.Obl.br3_rw_original_marginal_robust_completion

open Finset
open scoped Classical

/-- The completion argument at a fixed scale, with its numerical reserves
displayed separately from the finite probability argument. -/
theorem complete_at_parameters {s d a b g h θ ε ζ η r : ℝ}
    (hr : 0 < r) (hr1 : r < 1) (hh : 0 ≤ h) (hθε : θ ≤ ε)
    (hbudget : (r * r) ^ ε + 2 * (r * r) ^ ζ + (r * r) ^ (h / 2) ≤ (r * r) ^ θ)
    (hWbudget : r ^ η ≤ ((r * r) ^ ζ) * ((r * r) ^ ζ))
    (hproj : 2 * r ^ (-a + h) < r ^ (-a + h / 4))
    (hcost : (r * r) ^ (-θ) ≤ r ^ (-η))
    (H : ProjectionBound s d a (h / 4) η r)
    (X : Finset Plane) (μ : Plane → ℝ) (B : Finset ℕ) (w ω : ℕ → ℝ)
    (F : ℕ → Finset Plane)
    (HF : Chart a b g (h / 2) θ r X μ B w ω F)
    (HN : NC s d θ r X μ B w ω) :
    ∃ G : ℕ → Finset Plane, (∀ k ∈ B, G k ⊆ F k) ∧
      Chart a b g h ε r X μ B w ω G ∧ Robust a h ζ r X μ B w ω G := by
  classical
  have hμ : ∀ x ∈ X, 0 ≤ μ x := fun x hx => (HF.1 x hx).1
  have hω : ∀ k ∈ B, 0 ≤ ω k := fun k hk => (HF.2.2.1 k hk).1
  have hF : ∀ k ∈ B, F k ⊆ X := fun k hk => (HF.2.2.1 k hk).2.2
  have hωsupport : ∀ k ∈ B, 0 ≤ ω k ∧ |w k| ≤ 1 := by
    intro k hk
    have hd := HF.2.2.1 k hk
    exact ⟨hd.1, by rw [abs_of_nonneg hd.2.1.1]; exact hd.2.1.2⟩
  have hμsupport : ∀ x ∈ X, 0 ≤ μ x ∧ |x 0| ≤ 1 ∧ |x 1| ≤ 1 := by
    intro x hx
    have hd := HF.1 x hx
    refine ⟨hd.1, ?_, ?_⟩
    · rw [abs_of_nonneg hd.2.1.1]; exact hd.2.1.2
    · rw [abs_of_nonneg hd.2.2.1]; exact hd.2.2.2
  have hpoint : ∀ z R, r ≤ R → R ≤ 1 →
      ∑ x ∈ X.filter (fun x => dist x z ≤ R), μ x ≤ r ^ (-η) * R ^ d := by
    intro z R hR hR1
    exact (HN.1 z R hR hR1).trans
      (mul_le_mul_of_nonneg_right hcost (Real.rpow_nonneg (hr.le.trans hR) _))
  have hslope : ∀ z R, r ≤ R → R ≤ 1 →
      ∑ k ∈ B.filter (fun k => |w k - z| ≤ R), ω k ≤ r ^ (-η) * R ^ s := by
    intro z R hR hR1
    exact (HN.2.2 z R hR hR1).trans
      (mul_le_mul_of_nonneg_right hcost (Real.rpow_nonneg (hr.le.trans hR) _))
  have hτ : 0 < (r * r) ^ ζ := Real.rpow_pos_of_pos (mul_pos hr hr) _
  have hL : r ^ (-a + h) < r ^ (-a + h / 4) := by
    have := Real.rpow_pos_of_pos hr (-a + h)
    linarith
  have hglobal := bad_weight_lt hr hτ hWbudget hL X μ B w ω hω
    (fun graph m => H X μ B ω w graph m hμsupport HF.2.1 hωsupport HF.2.2.2.1
      hpoint hslope)
  have hlocal := fun i (hi : i ∈ X.image (cell r)) hm =>
    (original_cell_bad_weight_lt H hr hτ hWbudget hproj hcost X μ B w ω hμ
      hωsupport HF.2.2.2.1 HN.2.1 hslope i hm).le
  obtain ⟨Y, hY, hmassY, HY⟩ := select_robust hr X μ B w ω F hμ HF.2.1 hω hF
    hglobal.le hlocal
  exact restore_chart hr hr1 hθε hh hbudget X μ B w ω F Y HF hY hmassY HY

end Submission.Obl.br3_rw_original_marginal_robust_completion
