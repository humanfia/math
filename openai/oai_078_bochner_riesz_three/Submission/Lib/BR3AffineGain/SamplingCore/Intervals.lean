-- Packaged from this workspace: x0114-sampling_lib, commit 537c09190a12, Submission/Lib/BR3Sampling/Intervals.lean.
import Submission.Lib.BR3AffineGain.SamplingCore.Finite

/-! One global sample simultaneously regularizes all interval counts in a
finite family of one-dimensional populations. Only polynomially many endpoint
constraints are needed, since each nonempty interval trace has two extreme
original objects. -/

namespace Submission.Lib.BR3AffineGain.SamplingCore

open Finset

/-- Endpoint constraints imply all interval constraints for a chosen sample. -/
theorem interval_count_of_endpoints {X : Type*} [DecidableEq X]
    (G T W : Finset X) (a : X → ℝ) {δ s H : ℝ}
    (hδ : 0 < δ) (hs : 0 ≤ s) (hH : 0 ≤ H) (hWG : W ⊆ G)
    (hend : ∀ u ∈ G, ∀ v ∈ G,
      ((W ∩ T.filter (fun l => a u ≤ a l ∧ a l ≤ a v)).card : ℝ) ≤
        H * (max δ |a v - a u|) ^ s)
    (z r : ℝ) (hr : δ ≤ r) :
    (((W ∩ T).filter (fun l => |a l - z| ≤ r)).card : ℝ) ≤ H * (2 * r) ^ s := by
  classical
  let F := (W ∩ T).filter (fun l => |a l - z| ≤ r)
  have hrpos : 0 < r := hδ.trans_le hr
  by_cases hF : F.Nonempty
  · obtain ⟨u, hu, hmin⟩ := F.exists_min_image a hF
    obtain ⟨v, hv, hmax⟩ := F.exists_max_image a hF
    have huW : u ∈ W := (Finset.mem_inter.mp (Finset.mem_filter.mp hu).1).1
    have hvW : v ∈ W := (Finset.mem_inter.mp (Finset.mem_filter.mp hv).1).1
    have hsub : F ⊆ W ∩ T.filter (fun l => a u ≤ a l ∧ a l ≤ a v) := by
      intro l hl
      obtain ⟨hlWT, hld⟩ := Finset.mem_filter.mp hl
      obtain ⟨hlW, hlT⟩ := Finset.mem_inter.mp hlWT
      exact Finset.mem_inter.mpr ⟨hlW, Finset.mem_filter.mpr ⟨hlT, hmin l hl, hmax l hl⟩⟩
    have hwidth : max δ |a v - a u| ≤ 2 * r := by
      have hu' := Finset.mem_filter.mp hu |>.2
      have hv' := Finset.mem_filter.mp hv |>.2
      have habs : |a v - a u| ≤ 2 * r := by
        calc
          _ ≤ |a v - z| + |z - a u| := abs_sub_le _ _ _
          _ ≤ 2 * r := by rw [abs_sub_comm z]; linarith
      exact max_le (by linarith) habs
    calc
      (F.card : ℝ) ≤ (W ∩ T.filter (fun l => a u ≤ a l ∧ a l ≤ a v)).card := by
        exact_mod_cast Finset.card_le_card hsub
      _ ≤ H * (max δ |a v - a u|) ^ s := hend u (hWG huW) v (hWG hvW)
      _ ≤ H * (2 * r) ^ s := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (hδ.le.trans (le_max_left _ _)) hwidth hs) hH
  · have hzero : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp hF
    change (F.card : ℝ) ≤ _
    rw [hzero, Finset.card_empty, Nat.cast_zero]
    positivity

/-- Simultaneous interval sampling with a polynomial number of constraints.
The same global subset has small total size, large intersection with every
fiber, and absolute interval counts in every fiber. -/
theorem exists_interval_sample {X I : Type*} [DecidableEq X]
    (G : Finset X) (P : Finset I) (T : I → Finset X) (a : X → ℝ)
    {δ s H p M : ℝ} (hδ : 0 < δ) (hs : 0 ≤ s) (hH : 0 ≤ H)
    (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hT : ∀ x ∈ P, T x ⊆ G) (hM : ∀ x ∈ P, M ≤ ((T x).card : ℝ))
    (hend : ∀ x ∈ P, ∀ u ∈ G, ∀ v ∈ G,
      4 * p * ((T x |>.filter (fun l => a u ≤ a l ∧ a l ≤ a v)).card : ℝ) ≤
        H * (max δ |a v - a u|) ^ s)
    (hbudget : (P.card : ℝ) * Real.exp (-(p * M) / 4) +
        (P.card : ℝ) * (G.card : ℝ) ^ 2 * Real.exp (-(H * δ ^ s) / 2) +
          Real.exp (-2 * p * G.card) < 1) :
    ∃ W ⊆ G, (W.card : ℝ) ≤ 4 * p * G.card ∧
      (∀ x ∈ P, p * M / 4 ≤ ((W ∩ T x).card : ℝ)) ∧
      ∀ x ∈ P, ∀ z r : ℝ, δ ≤ r →
        (((W ∩ T x).filter (fun l => |a l - z| ≤ r)).card : ℝ) ≤ H * (2 * r) ^ s := by
  classical
  let J := P ×ˢ (G ×ˢ G)
  let B (j : I × (X × X)) : Finset X :=
    (T j.1).filter (fun l => a j.2.1 ≤ a l ∧ a l ≤ a j.2.2)
  let K (j : I × (X × X)) : ℝ := H * (max δ |a j.2.2 - a j.2.1|) ^ s
  have hB : ∀ j ∈ J, B j ⊆ G := by
    intro j hj
    exact (Finset.filter_subset _ _).trans (hT j.1 (Finset.mem_product.mp hj).1)
  have hK : ∀ j ∈ J, 4 * p * (B j).card ≤ K j := by
    intro j hj
    obtain ⟨hx, hpair⟩ := Finset.mem_product.mp hj
    obtain ⟨hu, hv⟩ := Finset.mem_product.mp hpair
    exact hend j.1 hx j.2.1 hu j.2.2 hv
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
      (P.card : ℝ) * (G.card : ℝ) ^ 2 * Real.exp (-(H * δ ^ s) / 2) := by
    calc
      _ ≤ ∑ j ∈ J, Real.exp (-(H * δ ^ s) / 2) := by
        apply Finset.sum_le_sum
        intro j hj
        apply Real.exp_le_exp.mpr
        have hpow := Real.rpow_le_rpow hδ.le (le_max_left δ |a j.2.2 - a j.2.1|) hs
        have h := mul_le_mul_of_nonneg_left hpow hH
        change -(H * (max δ |a j.2.2 - a j.2.1|) ^ s) / 2 ≤ _
        linarith
      _ = _ := by
        simp only [Finset.sum_const, nsmul_eq_mul, J, Finset.card_product, Nat.cast_mul]
        ring
  have hb : (∑ x ∈ P, Real.exp (-(p * (T x).card) / 4)) +
      (∑ j ∈ J, Real.exp (-(K j) / 2)) + Real.exp (-2 * p * G.card) < 1 := by
    linarith
  obtain ⟨W, hWG, hsize, hlow, hupp⟩ :=
    exists_global_sample_with_size G P J T B K hp hp1 hT hB hK hb
  refine ⟨W, hWG, hsize, ?_, ?_⟩
  · intro x hx
    exact (by gcongr; exact hM x hx : p * M / 4 ≤ p * (T x).card / 4) |>.trans (hlow x hx)
  · intro x hx z r hr
    apply interval_count_of_endpoints G (T x) W a hδ hs hH hWG _ z r hr
    intro u hu v hv
    exact hupp (x, u, v) (Finset.mem_product.mpr ⟨hx, Finset.mem_product.mpr ⟨hu, hv⟩⟩)

end Submission.Lib.BR3AffineGain.SamplingCore
