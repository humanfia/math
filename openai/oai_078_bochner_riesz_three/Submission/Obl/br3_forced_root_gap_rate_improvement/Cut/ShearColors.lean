-- Adapted from this LOT tree, obligation o150, session x0544, commit bae7eebb882e23c386e57fcf6615d29e5c91a9c4
-- Source: Submission/Obl/br3_critical_packet_forced_root_reduction/Cut/ShearColors.lean
-- Earlier attributions retained. Existing owned modules are imported unchanged.

/-
Adapted from this LOT tree, obligation o084, session x0308, branch x0308,
commit 162ca00bc3fea4eadfd3db04bc2998dc5f33a53a, file Submission/Obl/br3_gevrey_unit_population_moment/Packet/ShearColors.lean.
Earlier source attributions are preserved below; the packet model is imported
from accepted o110 through aliases, without copying its structures.
-/

import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.Interface
import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.BoundedFrequency
import Submission.Obl.br3_kt_critical_incidence.MetricColoring
import Submission.Obl.br3_mixed_packet_decay_and_tails.MixedPacking

/-! Separation colors after changing the reference time anchor. Packing and
the finite metric coloring theorem are imported from accepted obligations. -/

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Cut

open scoped BigOperators

/-- Any colored phase-space separation can be refined to a larger scale,
with a number of colors bounded solely by the ratio of the two scales. -/
theorem recolor_phase_space {n J : ℕ} (col : Fin n → Fin J) (V X : Fin n → E2)
    {q R : ℝ} (hq : 0 < q) (hR : 0 ≤ R)
    (hsep : ∀ i j, i ≠ j → col i = col j →
      q ≤ ‖V i - V j‖ ∨ q ≤ ‖X i - X j‖) :
    ∃ f : Fin n → Fin (⌈(J : ℝ) * (8 * (R / q) + 2) ^ 4⌉₊ + 1),
      ∀ i j, i ≠ j → f i = f j → R ≤ ‖V i - V j‖ ∨ R ≤ ‖X i - X j‖ := by
  classical
  letI : PseudoMetricSpace (Fin n) :=
    PseudoMetricSpace.induced (fun i => (V i, X i)) inferInstance
  have hd (i j : Fin n) : dist i j = max ‖V i - V j‖ ‖X i - X j‖ := by
    change dist (V i, X i) (V j, X j) = _
    simp only [dist_eq_norm, Prod.norm_def, Prod.fst_sub, Prod.snd_sub]
  have hlocal (i : Fin n) (_hi : i ∈ (Finset.univ : Finset (Fin n))) :
      ((Finset.univ : Finset (Fin n)).filter (fun j => dist j i ≤ R)).card ≤
        ⌈(J : ℝ) * (8 * (R / q) + 2) ^ 4⌉₊ + 1 := by
    have hc := colored_population_count_le
      (Finset.univ.filter (fun j => dist j i ≤ R)) J col
      (fun j => V j - V i) (fun j => X j - X i) hq hR
      (fun j _ k _ hjk hcol => by
        simpa only [sub_sub_sub_cancel_right] using hsep j k hjk hcol)
      (fun j hj => by
        have hh := (Finset.mem_filter.mp hj).2
        rw [hd] at hh
        exact max_le_iff.mp hh)
    have hc' : ((Finset.univ : Finset (Fin n)).filter (fun j => dist j i ≤ R)).card ≤
        ⌈(J : ℝ) * (8 * (R / q) + 2) ^ 4⌉₊ := by
      exact_mod_cast hc.trans (Nat.le_ceil _)
    exact hc'.trans (Nat.le_succ _)
  obtain ⟨f, hf⟩ :=
    Submission.Obl.br3_kt_critical_incidence.metric_coloring_of_local_card
      Finset.univ hR (Nat.succ_pos _) hlocal
  refine ⟨f, ?_⟩
  intro i j hij hcol
  have hh := hf i (Finset.mem_univ _) j (Finset.mem_univ _) hij hcol
  rw [hd] at hh
  exact (lt_max_iff.mp hh).imp le_of_lt le_of_lt

/-- A bounded unit shear restores the ORIGINAL separation scale with a
fixed number of colors. The number is independent of the family and scale. -/
theorem recolor_after_shear {n J : ℕ} (col : Fin n → Fin J) (V X : Fin n → E2)
    {s δ : ℝ} (hs : 0 < s) (hδ : |δ| ≤ 1)
    (hsep : ∀ i j, i ≠ j → col i = col j →
      s ≤ ‖V i - V j‖ ∨ s ≤ ‖X i - X j‖) :
    ∃ f : Fin n → Fin (J * 104976 + 1), ∀ i j, i ≠ j → f i = f j →
      s ≤ ‖V i - V j‖ ∨ s ≤ ‖(X i + δ • V i) - (X j + δ • V j)‖ := by
  have hh := recolor_phase_space col V (fun i => X i + δ • V i)
    (by linarith : 0 < s / 2) hs.le
    (fun i j hij hcol =>
      Submission.Obl.br3_mixed_packet_decay_and_tails.MixedPacking.separation_after_shear
        hδ (hsep i j hij hcol))
  have hratio : s / (s / 2) = 2 := by field_simp
  have hD : ⌈(J : ℝ) * (8 * (s / (s / 2)) + 2) ^ 4⌉₊ + 1 = J * 104976 + 1 := by
    rw [hratio, show (J : ℝ) * (8 * (2 : ℝ) + 2) ^ 4 = ((J * 104976 : ℕ) : ℝ) by
      push_cast; ring, Nat.ceil_natCast]
  rw [hD] at hh
  exact hh

/-- In physical units, moving the anchor by at most `sigma/rho` costs a
fixed number of separation colors and leaves BOTH natural scales intact. -/
theorem recolor_physical_anchor {n J : ℕ} (col : Fin n → Fin J) (V X : Fin n → E2)
    {ρ σ d : ℝ} (hρ : 0 < ρ) (hσ : 0 < σ) (hd : |d| * ρ ≤ σ)
    (hsep : ∀ i j, i ≠ j → col i = col j →
      ρ ≤ ‖V i - V j‖ ∨ σ ≤ ‖X i - X j‖) :
    ∃ f : Fin n → Fin (J * 104976 + 1), ∀ i j, i ≠ j → f i = f j →
      ρ ≤ ‖V i - V j‖ ∨ σ ≤ ‖(X i + d • V i) - (X j + d • V j)‖ := by
  have hn {a : ℝ} (ha : 0 < a) (v w : E2) :
      ‖a⁻¹ • v - a⁻¹ • w‖ = ‖v - w‖ / a := by
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos ha]
    ring
  have hδ : |d * ρ / σ| ≤ 1 := by
    rw [abs_div, abs_mul, abs_of_pos hρ, abs_of_pos hσ]
    exact (div_le_one hσ).mpr hd
  obtain ⟨f, hf⟩ := recolor_after_shear col (fun i => ρ⁻¹ • V i) (fun i => σ⁻¹ • X i)
    (by norm_num : (0 : ℝ) < 1) hδ (fun i j hij hcol => by
      rcases hsep i j hij hcol with hv | hx
      · left
        rw [hn hρ]
        exact (one_le_div hρ).mpr hv
      · right
        rw [hn hσ]
        exact (one_le_div hσ).mpr hx)
  have hscalar : (d * ρ / σ) * ρ⁻¹ = σ⁻¹ * d := by field_simp
  have heq (i : Fin n) :
      σ⁻¹ • X i + (d * ρ / σ) • (ρ⁻¹ • V i) = σ⁻¹ • (X i + d • V i) := by
    simp only [smul_add, smul_smul]
    rw [hscalar]
  refine ⟨f, ?_⟩
  intro i j hij hcol
  rcases hf i j hij hcol with hv | hx
  · left
    rw [hn hρ] at hv
    exact (one_le_div hρ).mp hv
  · right
    rw [heq i, heq j, hn hσ] at hx
    exact (one_le_div hσ).mp hx

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut
