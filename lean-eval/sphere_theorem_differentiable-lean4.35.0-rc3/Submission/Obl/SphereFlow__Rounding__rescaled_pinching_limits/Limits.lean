import Submission.Obl.SphereFlow__PIC2__strict_pic2_margin.Basic

namespace Submission.Obl.SphereFlow__Rounding__rescaled_pinching_limits

open Filter
open scoped Topology
open Submission.Obl.SphereFlow__PIC2__shifted_pinching_remainder

variable {n : ℕ}

lemma continuous_form (u v w z : Vec n) :
    Continuous (fun R : Tensor n => form R u v w z) := by
  simp only [form_apply]
  fun_prop

lemma pinched_zero (ε : ℝ) : Pinched ε (0 : Tensor n) := by
  intro u v w z hu hv huv hw hz hwz
  simp only [form_zero, mul_zero, le_refl]

lemma pinched_smul {ε a : ℝ} {R : Tensor n} (ha : 0 ≤ a)
    (hR : Pinched ε R) : Pinched ε (a • R) := by
  intro u v w z hu hv huv hw hz hwz
  simp only [form_smul]
  calc
    ε * (a * form R w z w z) = a * (ε * form R w z w z) := by ring
    _ ≤ a * form R u v u v := mul_le_mul_of_nonneg_left (hR u v w z hu hv huv hw hz hwz) ha

lemma pinched_limit {ε : ℝ} {R : ℕ → Tensor n} {S : Tensor n}
    (hR : ∀ m, Pinched ε (R m)) (hS : Tendsto R atTop (𝓝 S)) : Pinched ε S := by
  intro u v w z hu hv huv hw hz hwz
  exact le_of_tendsto_of_tendsto'
    (((continuous_form w z w z).tendsto S).comp hS |>.const_mul ε)
    (((continuous_form u v u v).tendsto S).comp hS)
    (fun m => hR m u v w z hu hv huv hw hz hwz)

/-- Bounded exceptions disappear under a scalar rescaling that tends to zero. -/
lemma pinched_rescaling_limit {F : Set (Tensor n)} {ε : ℝ}
    (hF : Bornology.IsBounded {R | R ∈ F ∧ ¬Pinched ε R})
    (R : ℕ → Tensor n) (a : ℕ → ℝ) (S : Tensor n)
    (hR : ∀ m, R m ∈ F) (ha : ∀ m, 0 ≤ a m)
    (ha0 : Tendsto a atTop (𝓝 0))
    (hS : Tendsto (fun m => a m • R m) atTop (𝓝 S)) : Pinched ε S := by
  classical
  let B : ℕ → Tensor n := fun m => if Pinched ε (R m) then 0 else R m
  obtain ⟨C, hC⟩ := hF.exists_norm_le
  have hB : IsBoundedUnder (· ≤ ·) atTop (norm ∘ B) := by
    refine Filter.isBoundedUnder_of ⟨max 0 C, ?_⟩
    intro m
    dsimp only [Function.comp_def, B]
    split_ifs with hm
    · simpa only [norm_zero] using le_max_left (0 : ℝ) C
    · exact (hC (R m) ⟨hR m, hm⟩).trans (le_max_right 0 C)
  have hB0 : Tendsto (fun m => a m • B m) atTop (𝓝 (0 : Tensor n)) :=
    ha0.zero_smul_isBoundedUnder_le hB
  have hgood : ∀ m, Pinched ε (a m • R m - a m • B m) := by
    intro m
    by_cases hm : Pinched ε (R m)
    · simpa only [B, ite_eq_left hm, smul_zero, sub_zero] using pinched_smul (ha m) hm
    · simpa only [B, ite_eq_right hm, sub_self] using pinched_zero (n := n) ε
  exact pinched_limit hgood (by simpa only [sub_zero] using hS.sub hB0)

end Submission.Obl.SphereFlow__Rounding__rescaled_pinching_limits
