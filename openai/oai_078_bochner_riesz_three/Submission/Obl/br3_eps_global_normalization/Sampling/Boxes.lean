import Submission.Obl.br3_eps_global_normalization.Sampling.Finite

/-! Adapted from: here:o005, session x0114, branch x0114-sampling_lib,
commit 537c091, Submission/Lib/BR3Sampling/Boxes.lean -/

namespace Submission.Obl.br3_eps_global_normalization.Sampling

open Finset

/-- The trace of a coordinate rectangle on a finite population. -/
noncomputable def rectangleTrace {X : Type*} (T : Finset X) (a b : X → ℝ)
    (u v w t : X) : Finset X := by
  classical
  exact T.filter (fun l => a u ≤ a l ∧ a l ≤ a v ∧ b w ≤ b l ∧ b l ≤ b t)

noncomputable def rectangleWidth {X : Type*} (a b : X → ℝ) (u v w t : X) : ℝ :=
  max |a v - a u| |b t - b w|

/-- Four extreme objects capture any nonempty coordinate-ball trace. -/
theorem box_count_of_endpoints {X : Type*} [DecidableEq X]
    (G T W : Finset X) (a b : X → ℝ) {δ s H : ℝ}
    (hδ : 0 < δ) (hs : 0 ≤ s) (hH : 0 ≤ H) (hWG : W ⊆ G)
    (hend : ∀ u ∈ G, ∀ v ∈ G, ∀ w ∈ G, ∀ t ∈ G,
      ((W ∩ rectangleTrace T a b u v w t).card : ℝ) ≤
        H * (max δ (rectangleWidth a b u v w t)) ^ s)
    (z₀ z₁ r : ℝ) (hr : δ ≤ r) :
    (((W ∩ T).filter (fun l => |a l - z₀| ≤ r ∧ |b l - z₁| ≤ r)).card : ℝ) ≤
      H * (2 * r) ^ s := by
  classical
  let F := (W ∩ T).filter (fun l => |a l - z₀| ≤ r ∧ |b l - z₁| ≤ r)
  have hrpos : 0 < r := hδ.trans_le hr
  by_cases hF : F.Nonempty
  · obtain ⟨u, hu, hamin⟩ := F.exists_min_image a hF
    obtain ⟨v, hv, hamax⟩ := F.exists_max_image a hF
    obtain ⟨w, hw, hbmin⟩ := F.exists_min_image b hF
    obtain ⟨t, ht, hbmax⟩ := F.exists_max_image b hF
    have hFG : F ⊆ G := (Finset.filter_subset _ _).trans (Finset.inter_subset_left.trans hWG)
    have hsub : F ⊆ W ∩ rectangleTrace T a b u v w t := by
      intro l hl
      obtain ⟨hlWT, hld⟩ := Finset.mem_filter.mp hl
      obtain ⟨hlW, hlT⟩ := Finset.mem_inter.mp hlWT
      exact Finset.mem_inter.mpr ⟨hlW,
        Finset.mem_filter.mpr ⟨hlT, hamin l hl, hamax l hl, hbmin l hl, hbmax l hl⟩⟩
    have hwidth : max δ (rectangleWidth a b u v w t) ≤ 2 * r := by
      apply max_le (by linarith)
      apply max_le
      · have hu' := (Finset.mem_filter.mp hu).2.1
        have hv' := (Finset.mem_filter.mp hv).2.1
        calc
          _ ≤ |a v - z₀| + |z₀ - a u| := abs_sub_le _ _ _
          _ ≤ 2 * r := by rw [abs_sub_comm z₀]; linarith
      · have hw' := (Finset.mem_filter.mp hw).2.2
        have ht' := (Finset.mem_filter.mp ht).2.2
        calc
          _ ≤ |b t - z₁| + |z₁ - b w| := abs_sub_le _ _ _
          _ ≤ 2 * r := by rw [abs_sub_comm z₁]; linarith
    calc
      (F.card : ℝ) ≤ (W ∩ rectangleTrace T a b u v w t).card := by
        exact_mod_cast Finset.card_le_card hsub
      _ ≤ H * (max δ (rectangleWidth a b u v w t)) ^ s :=
        hend u (hFG hu) v (hFG hv) w (hFG hw) t (hFG ht)
      _ ≤ H * (2 * r) ^ s := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (hδ.le.trans (le_max_left _ _)) hwidth hs) hH
  · have hzero : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp hF
    change (F.card : ℝ) ≤ _
    rw [hzero, Finset.card_empty, Nat.cast_zero]
    positivity

/-- A single global sample controls all planar coordinate balls in every fiber.
There are only `#P * #G^4` rectangle endpoint constraints. -/
theorem exists_box_sample {X I : Type*} [DecidableEq X]
    (G : Finset X) (P : Finset I) (T : I → Finset X) (a b : X → ℝ)
    {δ s H p M : ℝ} (hδ : 0 < δ) (hs : 0 ≤ s) (hH : 0 ≤ H)
    (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hT : ∀ x ∈ P, T x ⊆ G) (hM : ∀ x ∈ P, M ≤ ((T x).card : ℝ))
    (hend : ∀ x ∈ P, ∀ u ∈ G, ∀ v ∈ G, ∀ w ∈ G, ∀ t ∈ G,
      4 * p * ((rectangleTrace (T x) a b u v w t).card : ℝ) ≤
        H * (max δ (rectangleWidth a b u v w t)) ^ s)
    (hbudget : (P.card : ℝ) * Real.exp (-(p * M) / 4) +
        (P.card : ℝ) * (G.card : ℝ) ^ 4 * Real.exp (-(H * δ ^ s) / 2) +
          Real.exp (-2 * p * G.card) < 1) :
    ∃ W ⊆ G, (W.card : ℝ) ≤ 4 * p * G.card ∧
      (∀ x ∈ P, p * M / 4 ≤ ((W ∩ T x).card : ℝ)) ∧
      ∀ x ∈ P, ∀ z₀ z₁ r : ℝ, δ ≤ r →
        (((W ∩ T x).filter (fun l => |a l - z₀| ≤ r ∧ |b l - z₁| ≤ r)).card : ℝ) ≤
          H * (2 * r) ^ s := by
  classical
  let J := P ×ˢ (G ×ˢ (G ×ˢ (G ×ˢ G)))
  let B (j : I × (X × (X × (X × X)))) : Finset X :=
    rectangleTrace (T j.1) a b j.2.1 j.2.2.1 j.2.2.2.1 j.2.2.2.2
  let K (j : I × (X × (X × (X × X)))) : ℝ :=
    H * (max δ (rectangleWidth a b j.2.1 j.2.2.1 j.2.2.2.1 j.2.2.2.2)) ^ s
  have hB : ∀ j ∈ J, B j ⊆ G := by
    intro j hj
    exact (Finset.filter_subset _ _).trans (hT j.1 (Finset.mem_product.mp hj).1)
  have hK : ∀ j ∈ J, 4 * p * (B j).card ≤ K j := by
    intro j hj
    obtain ⟨hx, htail⟩ := Finset.mem_product.mp hj
    obtain ⟨hu, htail⟩ := Finset.mem_product.mp htail
    obtain ⟨hv, htail⟩ := Finset.mem_product.mp htail
    obtain ⟨hw, ht⟩ := Finset.mem_product.mp htail
    exact hend j.1 hx j.2.1 hu j.2.2.1 hv j.2.2.2.1 hw j.2.2.2.2 ht
  have hlower : (∑ x ∈ P, Real.exp (-(p * (T x).card) / 4)) ≤
      (P.card : ℝ) * Real.exp (-(p * M) / 4) := by
    calc
      _ ≤ ∑ x ∈ P, Real.exp (-(p * M) / 4) := by
        apply Finset.sum_le_sum
        intro x hx
        apply Real.exp_le_exp.mpr
        have h := mul_le_mul_of_nonneg_left (hM x hx) hp
        linarith
      _ = _ := by simp
  have hupper : (∑ j ∈ J, Real.exp (-(K j) / 2)) ≤
      (P.card : ℝ) * (G.card : ℝ) ^ 4 * Real.exp (-(H * δ ^ s) / 2) := by
    calc
      _ ≤ ∑ j ∈ J, Real.exp (-(H * δ ^ s) / 2) := by
        apply Finset.sum_le_sum
        intro j hj
        apply Real.exp_le_exp.mpr
        have hpow := Real.rpow_le_rpow hδ.le
          (le_max_left δ (rectangleWidth a b j.2.1 j.2.2.1 j.2.2.2.1 j.2.2.2.2)) hs
        have h := mul_le_mul_of_nonneg_left hpow hH
        change -(H * _) / 2 ≤ _
        linarith
      _ = _ := by
        simp only [Finset.sum_const, nsmul_eq_mul, J, Finset.card_product, Nat.cast_mul]
        ring
  have hb : (∑ x ∈ P, Real.exp (-(p * (T x).card) / 4)) +
      (∑ j ∈ J, Real.exp (-(K j) / 2)) + Real.exp (-2 * p * G.card) < 1 := by linarith
  obtain ⟨W, hWG, hsize, hlow, hupp⟩ :=
    exists_global_sample_with_size G P J T B K hp hp1 hT hB hK hb
  refine ⟨W, hWG, hsize, ?_, ?_⟩
  · intro x hx
    exact (show p * M / 4 ≤ p * (T x).card / 4 by gcongr; exact hM x hx).trans (hlow x hx)
  · intro x hx z₀ z₁ r hr
    apply box_count_of_endpoints G (T x) W a b hδ hs hH hWG _ z₀ z₁ r hr
    intro u hu v hv w hw t ht
    exact hupp (x, u, v, w, t) (by simp only [J, Finset.mem_product]; exact ⟨hx, hu, hv, hw, ht⟩)

end Submission.Obl.br3_eps_global_normalization.Sampling
