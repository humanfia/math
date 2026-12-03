import Submission.Obl.br3_rw_original_marginal_robust_completion.Selection

namespace Submission.Obl.br3_rw_original_marginal_robust_completion

open Finset

/-- After robust selection, whole-strip retention restores the original
longitudinal bounds, charging precisely the available h/2 slack. -/
theorem restore_chart {a b g h θ ε ζ r : ℝ}
    (hr : 0 < r) (hr1 : r < 1) (hθε : θ ≤ ε)
    (hh : 0 ≤ h)
    (hbudget : (r * r) ^ ε + 2 * (r * r) ^ ζ + (r * r) ^ (h / 2) ≤ (r * r) ^ θ)
    (X : Finset Plane) (μ : Plane → ℝ) (B : Finset ℕ) (w ω : ℕ → ℝ)
    (F Y : ℕ → Finset Plane)
    (HF : Chart a b g (h / 2) θ r X μ B w ω F)
    (hY : ∀ k ∈ B, Y k ⊆ F k)
    (hYmass : (∑ k ∈ B, ω k * (∑ x ∈ F k, μ x)) - 2 * (r * r) ^ ζ ≤
      ∑ k ∈ B, ω k * (∑ x ∈ Y k, μ x))
    (HY : Robust a h ζ r X μ B w ω Y) :
    ∃ G : ℕ → Finset Plane, (∀ k ∈ B, G k ⊆ F k) ∧
      Chart a b g h ε r X μ B w ω G ∧ Robust a h ζ r X μ B w ω G := by
  classical
  obtain ⟨hsupp, hμprob, hdir, hωprob, hdensity, hfine, hlong, hang⟩ := HF
  let δ := r * r
  have hδ : 0 < δ := mul_pos hr hr
  have hδ1 : δ ≤ 1 := by dsimp only [δ]; nlinarith
  let t := δ ^ (h / 2)
  have ht : 0 < t := Real.rpow_pos_of_pos hδ _
  let G := fun k => richPart (F k) (Y k) μ (proj r (w k)) t
  have hGY : ∀ k ∈ B, G k ⊆ Y k := fun k hk => richPart_subset _ _ _ _ _
  have hGF : ∀ k ∈ B, G k ⊆ F k := fun k hk => (hGY k hk).trans (hY k hk)
  have hmassF : (∑ k ∈ B, ω k * (∑ x ∈ F k, μ x)) ≤ 1 := by
    calc
      _ ≤ ∑ k ∈ B, ω k * 1 := by
        apply sum_le_sum
        intro k hk
        apply mul_le_mul_of_nonneg_left _ (hdir k hk).1
        rw [← hμprob]
        exact sum_le_sum_of_subset_of_nonneg (hdir k hk).2.2
          (fun x hx _ => (hsupp x hx).1)
      _ = 1 := by simpa only [mul_one] using hωprob
  have hmassG : (∑ k ∈ B, ω k * (∑ x ∈ Y k, μ x)) - t ≤
      ∑ k ∈ B, ω k * (∑ x ∈ G k, μ x) := by
    have hsum : (∑ k ∈ B, ω k * (∑ x ∈ Y k, μ x)) -
        t * (∑ k ∈ B, ω k * (∑ x ∈ F k, μ x)) ≤
        ∑ k ∈ B, ω k * (∑ x ∈ G k, μ x) := by
      rw [mul_sum, ← sum_sub_distrib]
      apply sum_le_sum
      intro k hk
      have hm := richPart_mass (F k) (Y k) μ (proj r (w k)) ht.le (hY k hk)
        (fun x hx => (hsupp x ((hdir k hk).2.2 hx)).1)
      have hh := mul_le_mul_of_nonneg_left hm (hdir k hk).1
      dsimp only [G]
      nlinarith only [hh]
    have hh := mul_le_mul_of_nonneg_left hmassF ht.le
    linarith
  refine ⟨G, hGF, ?_, robust_mono HY hGY⟩
  refine ⟨hsupp, hμprob, ?_, hωprob, ?_, ?_, ?_, ?_⟩
  · intro k hk
    exact ⟨(hdir k hk).1, (hdir k hk).2.1, (hGF k hk).trans (hdir k hk).2.2⟩
  · dsimp only [δ, t] at hmassG
    linarith
  · intro k hk hw
    calc
      _ ≤ ((F k |>.image (proj (r * r) (w k))).card : ℝ) :=
        Nat.cast_le.mpr (card_le_card (image_subset_image (hGF k hk)))
      _ ≤ (r * r) ^ (-a - θ) := hfine k hk hw
      _ ≤ (r * r) ^ (-a - ε) :=
        Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)
  · intro k hk hw i z R hR hR1
    have hR0 : 0 < R := hr.trans_le hR
    have hb : (∑ x ∈ ((F k).filter (fun x => proj r (w k) x = i)).filter
        (fun x => |x 0 - z| ≤ R), μ x) ≤
        (δ ^ (-(h / 2)) * R ^ b) *
          (∑ x ∈ (F k).filter (fun x => proj r (w k) x = i), μ x) := by
      simpa only [filter_filter, δ] using hlong k hk hw i z R hR hR1
    have H := richPart_conditional_bound (F k) (Y k) μ (proj r (w k)) ht
      (mul_nonneg (Real.rpow_nonneg hδ.le _) (Real.rpow_nonneg hR0.le _))
      (hY k hk) (fun x hx => (hsupp x ((hdir k hk).2.2 hx)).1) i
      (fun x => |x 0 - z| ≤ R) hb
    have hcoef : (δ ^ (-(h / 2)) * R ^ b) / t = δ ^ (-h) * R ^ b := by
      dsimp only [t]
      calc
        _ = (δ ^ (-(h / 2)) / δ ^ (h / 2)) * R ^ b := by ring
        _ = _ := by
          rw [← Real.rpow_sub hδ]
          congr 2
          ring
    rw [hcoef] at H
    simpa only [G, filter_filter, δ] using H
  · intro i z R hR hRr
    have hR0 : 0 < R := (mul_pos hr hr).trans_le hR
    have hmono : δ ^ (-(h / 2)) ≤ δ ^ (-h) :=
      Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)
    have hm : 0 ≤ ∑ k ∈ B.filter (fun k => ⌊w k / r⌋ = i), ω k :=
      sum_nonneg fun k hk => (hdir k (mem_filter.mp hk).1).1
    exact (hang i z R hR hRr).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hmono (Real.rpow_nonneg (div_pos hR0 hr).le _)) hm)

end Submission.Obl.br3_rw_original_marginal_robust_completion
