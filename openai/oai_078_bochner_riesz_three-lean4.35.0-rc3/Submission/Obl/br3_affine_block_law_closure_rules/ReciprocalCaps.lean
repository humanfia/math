import Submission.Obl.br3_affine_block_law_closure_rules.LocalPairGeometry
import Submission.Obl.br3_affine_block_law_closure_rules.OriginalBinCaps

namespace Submission.Obl.br3_affine_block_law_closure_rules

open Finset

namespace LocalPairChart

variable {n : ℕ} {r : Fin 4 → Fin n} {A : Fin n → ℝ} {s σ ρ κ sep : ℝ}
    {D : GroupedBlockLaw r A s σ ρ κ} {q : Fin D.M → Fin D.M → ℝ} {b : ℕ}
    (L : LocalPairChart D q b sep)

/-- A short interval of the base slope meets only twenty original
direction codes at a coarser tested mesh, uniformly over the point parent. -/
theorem reciprocal_event_code_count (hq : ∀ a k, 0 ≤ q a k)
    (hsep : 0 < sep) (hsep1 : sep ≤ 1)
    (hsmall : 2 * (1 / (2 : ℝ) ^ b) ≤ sep)
    {δ R : ℝ} (herror : 4 * (1 / (2 : ℝ) ^ b) / sep ≤ δ)
    (hδR : δ ≤ R) (hR : 0 ≤ R) (c : ℕ) (hRmesh : R ≤ 1 / (2 : ℝ) ^ c)
    (a : Fin D.M) (ha : a ∈ D.parameterParent b L.anchor) (z : ℝ) :
    (((univ.filter (fun k => (k ∈ L.pins ∧ |L.slope k - z| ≤ R) ∧ 0 < q a k)).image
      (D.directionCode c a)).card : ℝ) ≤ 20 := by
  classical
  let S := univ.filter (fun k => (k ∈ L.pins ∧ |L.slope k - z| ≤ R) ∧ 0 < q a k)
  let u := fun k => L.u k - (1 / (2 : ℝ) ^ b) * L.x a
  let v := fun k => L.v k - (1 / (2 : ℝ) ^ b) * L.y a
  have hden (k : Fin D.M) : u k ≠ 0 := chord_denominator_ne_zero (by positivity) hsep
    hsmall (L.u_lower hsep1 k) (L.xy_bound a).1
  have hnear (k : Fin D.M) (hk : k ∈ S) : |v k / u k - z| ≤ 2 * R := by
    have hrad := radial_ratio_close (by positivity) hsep hsmall (L.u_lower hsep1 k)
      (L.slope_bound hsep hsep1 k) (L.xy_bound a).1 (L.xy_bound a).2
    have hbase := ((mem_filter.mp hk).2.1).2
    calc
      _ = |(v k / u k - L.slope k) + (L.slope k - z)| := by congr 1; ring
      _ ≤ |v k / u k - L.slope k| + |L.slope k - z| := abs_add_le _ _
      _ ≤ 2 * R := by dsimp [u, v, slope] at *; linarith
  have hc := frame_code_count_in_interval S L.vertical u v c (by linarith : 0 ≤ 2 * R)
    (fun k _ => hden k) hnear
  have heq : S.image (fun k => ProjectiveDirection.dyadicCode c
      (directionInFrame L.vertical (u k) (v k))) = S.image (D.directionCode c a) := by
    apply image_congr
    intro k hk
    obtain ⟨⟨hpin, _⟩, hqak⟩ := (mem_filter.mp hk).2
    exact (L.code_identity hq (L.law_pos ha hpin hqak) c).trans (D.directionCode_symm c k a)
  rw [heq] at hc
  have hpow : R * (2 : ℝ) ^ c ≤ 1 := (le_div_iff₀ (by positivity)).mp hRmesh
  exact hc.trans (by nlinarith)

/-- Average original reciprocal atoms before normalizing the selected
spatial parent; a later common-chart restriction costs only its factor four. -/
theorem law_slope_cap_at_depth (hq : ∀ a k, 0 ≤ q a k)
    (hsep : 0 < sep) (hsep1 : sep ≤ 1)
    (hsmall : 2 * (1 / (2 : ℝ) ^ b) ≤ sep)
    {δ R : ℝ} (herror : 4 * (1 / (2 : ℝ) ^ b) / sep ≤ δ)
    (hδR : δ ≤ R) (hR : 0 ≤ R) (c : ℕ) (hRmesh : R ≤ 1 / (2 : ℝ) ^ c)
    {C U : ℝ} (hC : 0 ≤ C) (hU : 0 ≤ U)
    (hdom : ∀ a k, q a k ≤ C * D.parameterPair a k)
    (hcap : ∀ a k, 0 < q a k → D.directionMass c a k ≤ U * D.ν a) (z : ℝ) :
    ∑ k ∈ univ.filter (fun k => |L.slope k - z| ≤ R), ∑ a, L.law a k ≤ 80 * C * U := by
  classical
  let event := fun k => k ∈ L.pins ∧ |L.slope k - z| ≤ R
  have hparent : ∑ a, ∑ k ∈ univ.filter event, L.parentGraph a k ≤ C * 20 * U := by
    rw [parentGraph, parentPair_event]
    have h := averaged_original_bin_cap D.parameterPair q D.parameterPair_nonneg hq
      D.ν D.label_nonneg (D.parameterParent b L.anchor) (D.directionCode c) event
      hC (by norm_num : (0 : ℝ) ≤ 20) hU (by norm_num : (0 : ℝ) < 1) hdom
      (fun a _ k _ hqak => hcap a k hqak)
      (fun a ha => L.reciprocal_event_code_count hq hsep hsep1 hsmall herror hδR hR c hRmesh a ha z)
      L.current_pos (by simpa only [one_mul, GroupedBlockLaw.parameterMass, pairMass]
        using L.reference_heavy)
    simpa only [div_one, pairMass] using h
  calc
    _ = ∑ a, ∑ k ∈ univ.filter (fun k => |L.slope k - z| ≤ R), L.law a k := by rw [sum_comm]
    _ ≤ 4 * (∑ a, ∑ k ∈ univ.filter event, L.parentGraph a k) := by
      simp only [sum_filter, mul_sum]
      apply sum_le_sum
      intro a _
      apply sum_le_sum
      intro k _
      by_cases hr : |L.slope k - z| ≤ R
      · by_cases hk : k ∈ L.pins
        · simpa only [event, hr, hk, and_self, ite_true] using L.law_le_parent hq a k
        · simp only [event, hr, hk, false_and, ite_false, mul_zero, L.law_zero_of_pin_not_mem hk,
            ite_true, le_refl]
      · simp only [hr, event, and_false, ite_false, mul_zero, le_refl]
    _ ≤ 4 * (C * 20 * U) := mul_le_mul_of_nonneg_left hparent (by norm_num)
    _ = 80 * C * U := by ring

end LocalPairChart

end Submission.Obl.br3_affine_block_law_closure_rules
