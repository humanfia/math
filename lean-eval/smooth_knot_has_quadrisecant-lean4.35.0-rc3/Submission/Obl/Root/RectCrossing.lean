import Submission.Seed.Quadrisecant.Hex
import Submission.Seed.Quadrisecant.StripPath

open Submission.Seed.Quadrisecant

namespace Submission.Obl.Root

private def gridStep {n : ℕ} (u v : Fin (n + 1) × Fin (n + 1)) : Prop :=
  ((u.1 : ℕ) + 1 = (v.1 : ℕ) ∧ u.2 = v.2) ∨
  (u.1 = v.1 ∧ (u.2 : ℕ) + 1 = (v.2 : ℕ)) ∨
  ((u.1 : ℕ) + 1 = (v.1 : ℕ) ∧ (u.2 : ℕ) + 1 = (v.2 : ℕ))

private noncomputable def gridPoint (W H : ℝ) (n : ℕ)
    (v : Fin (n + 1) × Fin (n + 1)) : ℝ × ℝ :=
  ((v.1 : ℕ) * (W / n), (v.2 : ℕ) * (H / n))

private lemma gridPoint_mem {W H : ℝ} (hW : 0 < W) (hH : 0 < H) {n : ℕ}
    (hn : 0 < n) (v : Fin (n + 1) × Fin (n + 1)) :
    gridPoint W H n v ∈ Set.Icc (0, 0) (W, H) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hv1 : (v.1 : ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ v.1.isLt
  have hv2 : (v.2 : ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ v.2.isLt
  have hdivW : 0 ≤ W / n := le_of_lt (div_pos hW hn')
  have hdivH : 0 ≤ H / n := le_of_lt (div_pos hH hn')
  refine ⟨⟨by dsimp [gridPoint]; positivity, by dsimp [gridPoint]; positivity⟩, ⟨?_, ?_⟩⟩
  · change (v.1 : ℝ) * (W / n) ≤ W
    calc
      _ ≤ (n : ℝ) * (W / n) := mul_le_mul_of_nonneg_right hv1 hdivW
      _ = W := mul_div_cancel₀ _ (ne_of_gt hn')
  · change (v.2 : ℝ) * (H / n) ≤ H
    calc
      _ ≤ (n : ℝ) * (H / n) := mul_le_mul_of_nonneg_right hv2 hdivH
      _ = H := mul_div_cancel₀ _ (ne_of_gt hn')

private lemma gridPoint_dist_le {W H h : ℝ} {n : ℕ}
    (hh : 0 < h) (hW : 0 ≤ W / n) (hH : 0 ≤ H / n)
    (hWh : W / n ≤ h) (hHh : H / n ≤ h)
    {u v : Fin (n + 1) × Fin (n + 1)} (huv : gridStep u v ∨ gridStep v u) :
    dist (gridPoint W H n u) (gridPoint W H n v) ≤ h := by
  have hstep : ∀ u v : Fin (n + 1) × Fin (n + 1), gridStep u v →
      dist (gridPoint W H n u) (gridPoint W H n v) ≤ h := by
    intro u v he
    have hcoord : ∀ (i j : Fin (n + 1)) (a : ℝ), 0 ≤ a → a ≤ h →
        (i = j ∨ (i : ℕ) + 1 = (j : ℕ)) → |(i : ℝ) * a - (j : ℝ) * a| ≤ h := by
      intro i j a ha hah hij
      rcases hij with rfl | hij
      · simpa using hh.le
      · have hij' : (i : ℝ) + 1 = (j : ℝ) := by exact_mod_cast hij
        have hd : (i : ℝ) * a - (j : ℝ) * a = -a := by rw [← hij']; ring
        rw [hd, abs_neg, abs_of_nonneg ha]
        exact hah
    rw [Prod.dist_eq, max_le_iff]
    change |(u.1 : ℝ) * (W / n) - (v.1 : ℝ) * (W / n)| ≤ h ∧
      |(u.2 : ℝ) * (H / n) - (v.2 : ℝ) * (H / n)| ≤ h
    constructor
    · apply hcoord _ _ _ hW hWh
      rcases he with ⟨he, _⟩ | ⟨he, _⟩ | ⟨he, _⟩
      · exact Or.inr he
      · exact Or.inl he
      · exact Or.inr he
    · apply hcoord _ _ _ hH hHh
      rcases he with ⟨_, he⟩ | ⟨_, he⟩ | ⟨_, he⟩
      · exact Or.inl he
      · exact Or.inr he
      · exact Or.inr he
  rcases huv with huv | hvu
  · exact hstep _ _ huv
  · rw [dist_comm]; exact hstep _ _ hvu

/-- A uniformly separated labelling whose fibres cannot cross the rectangle leaves a path
from its bottom to its top. No regularity of the obstacle itself is required here. -/
theorem rectangle_crossing_of_label (W H L η h : ℝ) (hW : 0 < W) (hH : 0 < H)
    (hh : 0 < h) (hη : 5 * h < η) (hL : L + 4 * h < W)
    (n : ℕ) (hn : 0 < n) (hWh : W / n ≤ h) (hHh : H / n ≤ h)
    (K : Set (ℝ × ℝ)) (label : (ℝ × ℝ) → ℤ)
    (hlabel : ∀ p ∈ K, ∀ q ∈ K, dist p q < η → label p = label q)
    (hspan : ∀ p ∈ K, ∀ q ∈ K, label p = label q → q.1 - p.1 < L) :
    ∃ γ : unitInterval → ℝ × ℝ, Continuous γ ∧ (γ 0).2 = 0 ∧ (γ 1).2 = H ∧
      ∀ s, γ s ∈ Set.Icc (0, 0) (W, H) ∧ γ s ∉ K := by
  classical
  let V := Fin (n + 1) × Fin (n + 1)
  let g : V → ℝ × ℝ := gridPoint W H n
  let C : V → Prop := fun v => ∃ p ∈ K, dist (g v) p < 2 * h
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hg := gridPoint_mem hW hH hn
  have hd : ∀ u v : V, gridStep u v ∨ gridStep v u → dist (g u) (g v) ≤ h :=
    fun _ _ => gridPoint_dist_le hh (div_nonneg hW.le hn'.le)
      (div_nonneg hH.le hn'.le) hWh hHh
  obtain hc | hc := qsc_strip_finite_rectangular_crossing n n hn hn C
  · obtain ⟨q, v, hq, hleft, hright, hv, he⟩ := hc
    choose p hp hpdist using hv
    have hpeq : ∀ i : Fin q, label (p i.castSucc) = label (p i.succ) := by
      intro i
      apply hlabel _ (hp _) _ (hp _)
      have ht := dist_triangle4 (p i.castSucc) (g (v i.castSucc))
        (g (v i.succ)) (p i.succ)
      have h1 := hpdist i.castSucc
      have h2 := hpdist i.succ
      have h3 := hd _ _ (he i)
      rw [dist_comm (p i.castSucc) (g (v i.castSucc))] at ht
      linarith
    have hall : ∀ i : Fin (q + 1), label (p i) = label (p 0) := by
      intro i
      induction i using Fin.induction with
      | zero => rfl
      | succ i hi => exact (hpeq i).symm.trans hi
    have hlast := hspan _ (hp 0) _ (hp (Fin.last q)) (hall _).symm
    have hx0 : (g (v 0)).1 = 0 := by simp [g, gridPoint, hleft]
    have hxq : (g (v (Fin.last q))).1 = W := by
      simp only [g, gridPoint, hright, Fin.val_last]
      exact mul_div_cancel₀ W (ne_of_gt hn')
    have hd0 := hpdist 0
    have hdq := hpdist (Fin.last q)
    rw [Prod.dist_eq, max_lt_iff] at hd0 hdq
    have h0 : |(p 0).1| < 2 * h := by
      simpa [Real.dist_eq, hx0] using hd0.1
    have hq' : |W - (p (Fin.last q)).1| < 2 * h := by
      simpa [Real.dist_eq, hxq] using hdq.1
    rw [abs_lt] at h0 hq'
    linarith
  · obtain ⟨q, v, hq, hbottom, htop, hv, he⟩ := hc
    let U : Set (ℝ × ℝ) := Set.Icc (0, 0) (W, H) \ K
    have hseg : ∀ i : Fin q, segment ℝ (g (v i.castSucc)) (g (v i.succ)) ⊆ U := by
      intro i z hz
      have hzR := (convex_Icc (0, 0) (W, H)).segment_subset
        (hg (v i.castSucc)) (hg (v i.succ)) hz
      refine ⟨hzR, ?_⟩
      intro hzK
      apply hv i.castSucc
      refine ⟨z, hzK, ?_⟩
      have hdist := segment_subset_closedBall_left _ _ hz
      rw [Metric.mem_closedBall, dist_comm] at hdist
      exact lt_of_le_of_lt (hdist.trans (hd _ _ (he i))) (by linarith)
    obtain ⟨γ, hγ, h0, h1, _, hU⟩ := qsc_strip_polygonal_trimming H U q (fun i => g (v i))
      hH hq (fun i => ⟨(hg (v i)).1.2, (hg (v i)).2.2⟩)
      (by simp [g, gridPoint, hbottom])
      (by
        simp only [g, gridPoint, htop, Fin.val_last]
        exact mul_div_cancel₀ H (ne_of_gt hn')) hseg
    exact ⟨γ, hγ, h0, h1, hU⟩

end Submission.Obl.Root
