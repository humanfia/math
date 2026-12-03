-- Adapted from this LOT tree, obligation o150, session x0544, commit bae7eebb882e23c386e57fcf6615d29e5c91a9c4
-- Source: Submission/Obl/br3_critical_packet_forced_root_reduction/Cut/LocalizerPacking.lean
-- Earlier attributions retained. Existing owned modules are imported unchanged.

/-
Adapted from this LOT tree, obligation o084, session x0308, branch x0308,
commit 162ca00bc3fea4eadfd3db04bc2998dc5f33a53a, file Submission/Obl/br3_gevrey_unit_population_moment/Packet/LocalizerPacking.lean.
Earlier source attributions are preserved below; the packet model is imported
from accepted o110 through aliases, without copying its structures.
-/

import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.Interface
import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.BoundedFrequency

/-! Uniform packing for the union of finite packet families at different
localizers. Both natural scales are kept, and time boxes are conditioned
explicitly, so no number of localizers enters the bound. -/

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Cut

open scoped BigOperators

/-- The accepted phase-space packing bound in two independent natural units. -/
theorem colored_anisotropic_count {n J : ℕ} (F : Finset (Fin n))
    (col : Fin n → Fin J) (V X : Fin n → E2) (v x : E2)
    {ρ σ R : ℝ} (hρ : 0 < ρ) (hσ : 0 < σ) (hR : 0 ≤ R)
    (hsep : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → col i = col j →
      ρ ≤ ‖V i - V j‖ ∨ σ ≤ ‖X i - X j‖)
    (hbound : ∀ i ∈ F, ‖V i - v‖ ≤ R * ρ ∧ ‖X i - x‖ ≤ R * σ) :
    (F.card : ℝ) ≤ (J : ℝ) * (8 * R + 2) ^ 4 := by
  have hn {a : ℝ} (ha : 0 < a) (w z c : E2) :
      ‖a⁻¹ • (w - c) - a⁻¹ • (z - c)‖ = ‖w - z‖ / a := by
    rw [← smul_sub, sub_sub_sub_cancel_right, norm_smul, Real.norm_eq_abs,
      abs_inv, abs_of_pos ha]
    ring
  have hb {a : ℝ} (ha : 0 < a) (w : E2) (hw : ‖w‖ ≤ R * a) : ‖a⁻¹ • w‖ ≤ R := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos ha]
    simpa only [div_eq_mul_inv, mul_comm] using (div_le_iff₀ ha).mpr hw
  have h := colored_population_count_le F J col
    (fun i => ρ⁻¹ • (V i - v)) (fun i => σ⁻¹ • (X i - x))
    (by norm_num : (0 : ℝ) < 1) hR
    (fun i hi j hj hij hcol => by
      rcases hsep i hi j hj hij hcol with hv | hx
      · left
        rw [hn hρ]
        exact (one_le_div hρ).mpr hv
      · right
        rw [hn hσ]
        exact (one_le_div hσ).mpr hx)
    (fun i hi => ⟨hb hρ _ (hbound i hi).1, hb hσ _ (hbound i hi).2⟩)
  simpa only [div_one] using h

/-- A union of locally colored packet families has a uniform local
population bound, provided the localizer centers are packed. All indices
in the queried population belong to one time box. -/
theorem localizer_union_count {n l Jloc Jatom : ℕ}
    (F : Finset (Fin n)) (loc : Fin n → Fin l) (time : Fin l → ℤ) (τ : ℤ)
    (lcol : Fin l → Fin Jloc) (acol : Fin n → Fin Jatom)
    (V X : Fin n → E2) (VC XC : Fin l → E2) (v x : E2)
    {ρ σ sv sx D : ℝ} (hρ : 0 < ρ) (hσ : 0 < σ) (hsv : 0 < sv) (hsx : 0 < sx)
    (hρsv : ρ ≤ sv) (hσsx : σ ≤ sx) (hD : 0 ≤ D)
    (htime : ∀ i ∈ F, time (loc i) = τ)
    (hlsep : ∀ j j', j ≠ j' → time j = time j' → lcol j = lcol j' →
      sv ≤ ‖VC j - VC j'‖ ∨ sx ≤ ‖XC j - XC j'‖)
    (hasep : ∀ i ∈ F, ∀ i' ∈ F, i ≠ i' → loc i = loc i' → acol i = acol i' →
      ρ ≤ ‖V i - V i'‖ ∨ σ ≤ ‖X i - X i'‖)
    (hcenters : ∀ i ∈ F, ‖V i - VC (loc i)‖ ≤ D * sv ∧ ‖X i - XC (loc i)‖ ≤ D * sx)
    (hnear : ∀ i ∈ F, ‖V i - v‖ ≤ ρ ∧ ‖X i - x‖ ≤ σ) :
    (F.card : ℝ) ≤ ((Jloc : ℝ) * (8 * (D + 1) + 2) ^ 4) * ((Jatom : ℝ) * 10000) := by
  classical
  have hltime (j : Fin l) (hj : j ∈ F.image loc) : time j = τ := by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    exact htime i hi
  have hlbound (j : Fin l) (hj : j ∈ F.image loc) :
      ‖VC j - v‖ ≤ (D + 1) * sv ∧ ‖XC j - x‖ ≤ (D + 1) * sx := by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    have hv := dist_triangle (VC (loc i)) (V i) v
    have hx := dist_triangle (XC (loc i)) (X i) x
    simp only [dist_eq_norm] at hv hx
    rw [norm_sub_rev (VC (loc i)) (V i)] at hv
    rw [norm_sub_rev (XC (loc i)) (X i)] at hx
    have hc := hcenters i hi
    have hn := hnear i hi
    constructor <;> nlinarith
  have hlcount := colored_anisotropic_count (F.image loc) lcol VC XC v x hsv hsx
    (by linarith : 0 ≤ D + 1)
    (fun j hj j' hj' hjj hcol => hlsep j j' hjj ((hltime j hj).trans (hltime j' hj').symm) hcol)
    hlbound
  have hacount (j : Fin l) : ((F.filter (fun i => loc i = j)).card : ℝ) ≤
      (Jatom : ℝ) * 10000 := by
    have hh := colored_anisotropic_count (F.filter (fun i => loc i = j)) acol V X v x hρ hσ
      (by norm_num : (0 : ℝ) ≤ 1)
      (fun i hi i' hi' hii hcol => hasep i (Finset.mem_filter.mp hi).1 i'
        (Finset.mem_filter.mp hi').1 hii
        ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hi').2.symm) hcol)
      (fun i hi => by simpa only [one_mul] using hnear i (Finset.mem_filter.mp hi).1)
    norm_num at hh
    exact hh
  have hcard : F.card = ∑ j ∈ F.image loc, (F.filter (fun i => loc i = j)).card :=
    Finset.card_eq_sum_card_fiberwise (fun i hi => Finset.mem_image_of_mem loc hi)
  calc
    (F.card : ℝ) = ∑ j ∈ F.image loc, ((F.filter (fun i => loc i = j)).card : ℝ) := by
      exact_mod_cast hcard
    _ ≤ ∑ _j ∈ F.image loc, (Jatom : ℝ) * 10000 :=
      Finset.sum_le_sum (fun j _ => hacount j)
    _ = ((F.image loc).card : ℝ) * ((Jatom : ℝ) * 10000) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hlcount (by positivity)

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut
