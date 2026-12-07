/- Adapted from: here:o163
Original code by x0596. -/

import Submission.Lib.BR3CloudSelection.CellRedistribution

/-! Interval bounds for the actual redistributed probability law, including
radii that are enlarged past the original unit cutoff. -/

namespace Submission.Lib.BR3CloudSelection

open Finset

/-- The probability bound supplies the interval estimate beyond radius one. -/
theorem probability_interval_bound_above_cutoff {X : Type*}
    (Y : Finset X) (μ v : X → ℝ) (hμ : ∀ x ∈ Y, 0 ≤ μ x)
    (hprob : (∑ x ∈ Y, μ x) ≤ 1) {t C b : ℝ}
    (hC : 1 ≤ C) (hb : 0 ≤ b)
    (hNC : ∀ z R : ℝ, t ≤ R → R ≤ 1 →
      ∑ x ∈ Y.filter (fun x => |v x-z| ≤ R), μ x ≤ C*R^b)
    (z R : ℝ) (htR : t ≤ R) :
    ∑ x ∈ Y.filter (fun x => |v x-z| ≤ R), μ x ≤ C*R^b := by
  classical
  by_cases hR : R ≤ 1
  · exact hNC z R htR hR
  · have hm : (∑ x ∈ Y.filter (fun x => |v x-z| ≤ R), μ x) ≤ 1 :=
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun x hx _ => hμ x hx)).trans hprob
    have hp : 1 ≤ R^b := Real.one_le_rpow (by linarith) hb
    exact hm.trans (by nlinarith [mul_nonneg (sub_nonneg.mpr hC) (sub_nonneg.mpr hp)])

/-- Any affine/quantized coordinate whose interval preimages lie in source
intervals of radius `L*R` transports the SAME redistributed law. Both the source
mesh cutoff and the probability bound beyond radius one are paid explicitly. -/
theorem uniformSplitPush_interval_nc {X D Z : Type*}
    [DecidableEq X] [DecidableEq D] [DecidableEq Z]
    (Y : Finset X) (F : X → Finset D) (μ v : X → ℝ)
    (rep : X → D → Z) (w : Z → ℝ)
    (hμ : ∀ x ∈ Y, 0 ≤ μ x) (hF : ∀ x ∈ Y, (F x).Nonempty)
    (hprob : (∑ x ∈ Y, μ x) = 1) {t C b L : ℝ}
    (hC : 1 ≤ C) (hb : 0 ≤ b) (hL : 0 ≤ L)
    (hNC : ∀ z R : ℝ, t ≤ R → R ≤ 1 →
      ∑ x ∈ Y.filter (fun x => |v x-z| ≤ R), μ x ≤ C*R^b)
    {z z₀ R : ℝ} (hR : 0 ≤ R) (htR : t ≤ L*R)
    (hpre : ∀ x ∈ Y, ∀ d ∈ F x, |w (rep x d)-z| ≤ R → |v x-z₀| ≤ L*R) :
    ∑ y ∈ (cloudSupport Y F rep).filter (fun y => |w y-z| ≤ R),
      uniformSplitPush Y F μ rep y ≤ (C*L^b)*R^b := by
  classical
  calc
    _ ≤ ∑ x ∈ Y.filter (fun x => |v x-z₀| ≤ L*R), μ x :=
      uniformSplitPush_event_le Y F μ rep hμ hF hprob _ _ hpre
    _ ≤ C*(L*R)^b :=
      probability_interval_bound_above_cutoff Y μ v hμ hprob.le hC hb hNC z₀ (L*R) htR
    _ = _ := by rw [Real.mul_rpow hL hR]; ring

/-- Restrict and push forward the actual original weights. The reciprocal
retained mass is explicit, and preimage control is needed only on kept labels. -/
theorem normalizedPush_interval_nc {X Z : Type*} [DecidableEq X] [DecidableEq Z]
    (Y S : Finset X) (hSY : S ⊆ Y) (μ v : X → ℝ) (f : X → Z) (w : Z → ℝ)
    (hμ : ∀ x ∈ Y, 0 ≤ μ x) (hprob : (∑ x ∈ Y, μ x) = 1)
    {t C b L γ : ℝ} (hC : 1 ≤ C) (hb : 0 ≤ b) (hL : 0 ≤ L)
    (hγ : 0 < γ) (hret : γ ≤ ∑ x ∈ S, μ x)
    (hNC : ∀ z R : ℝ, t ≤ R → R ≤ 1 →
      ∑ x ∈ Y.filter (fun x => |v x-z| ≤ R), μ x ≤ C*R^b)
    {z z₀ R : ℝ} (hR : 0 ≤ R) (htR : t ≤ L*R)
    (hpre : ∀ x ∈ S, |w (f x)-z| ≤ R → |v x-z₀| ≤ L*R) :
    ∑ y ∈ (S.image f).filter (fun y => |w y-z| ≤ R), normalizedPush S f μ y ≤
      ((C*L^b)/γ)*R^b := by
  classical
  have hm : 0 < ∑ x ∈ S, μ x := hγ.trans_le hret
  have hsub : S.filter (fun x => |w (f x)-z| ≤ R) ⊆
      Y.filter (fun x => |v x-z₀| ≤ L*R) := by
    intro x hx
    obtain ⟨hxS, hxV⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hSY hxS, hpre x hxS hxV⟩
  have hn := (sum_le_sum_of_subset_of_nonneg hsub
    (fun x hx _ => hμ x (mem_filter.mp hx).1)).trans
      (probability_interval_bound_above_cutoff Y μ v hμ hprob.le hC hb hNC z₀ (L*R) htR)
  rw [sum_normalizedPush_filter]
  calc
    _ ≤ (C*(L*R)^b)/(∑ x ∈ S, μ x) := div_le_div_of_nonneg_right hn hm.le
    _ ≤ (C*(L*R)^b)/γ := div_le_div_of_nonneg_left (by positivity) hγ hret
    _ = _ := by rw [Real.mul_rpow hL hR]; ring

end Submission.Lib.BR3CloudSelection
