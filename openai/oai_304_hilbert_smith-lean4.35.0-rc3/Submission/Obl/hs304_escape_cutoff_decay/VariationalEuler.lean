import Mathlib

namespace Submission.Obl.hs304_escape_cutoff_decay

open Set Filter Topology MeasureTheory
open scoped InnerProductSpace

private theorem linear_coefficient_nonpos {a b : ℝ}
    (h : ∀ t : ℝ, 0 < t → t ≤ 1 → t * a + t ^ 2 * b ≤ 0) : a ≤ 0 := by
  have ht : ∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0), a + t * b ≤ 0 := by
    have hpos : ∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0), 0 < t := self_mem_nhdsWithin
    have hone0 : ∀ᶠ t : ℝ in nhds (0 : ℝ), t ≤ 1 :=
      Filter.mem_of_superset (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))
        (fun t h => (show t < 1 from h).le)
    have hone : ∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0), t ≤ 1 :=
      hone0.filter_mono nhdsWithin_le_nhds
    filter_upwards [hpos, hone] with t ht ht1
    have hh := h t ht ht1
    have heq : t * (a + t * b) ≤ 0 := by nlinarith
    exact nonpos_of_mul_nonpos_right heq ht
  have hc : Continuous (fun t : ℝ => a + t * b) :=
    continuous_const.add (continuous_id.mul continuous_const)
  have hlim : Tendsto (fun t : ℝ => a + t * b)
      (nhdsWithin 0 (Ioi 0)) (nhds a) := by
    simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  exact le_of_tendsto hlim ht

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The quadratic energy used to select a regular convolution kernel. -/
noncomputable def kernelEnergy (T : E →L[ℝ] E) (lam : ℝ) (u : E) : ℝ :=
  ⟪u, T u⟫_ℝ - lam * ⟪u, u⟫_ℝ

theorem kernelEnergy_eq_norm_sq (T : E →L[ℝ] E) (lam : ℝ) (u : E) :
    kernelEnergy T lam u = ⟪u, T u⟫_ℝ - lam * ‖u‖ ^ 2 := by
  rw [kernelEnergy, real_inner_self_eq_norm_mul_norm, pow_two]

/-- First variation at a quadratic maximizer on a convex set. -/
theorem kernelEnergy_first_variation
    (T : E →L[ℝ] E)
    (hT : ∀ x y : E, ⟪x, T y⟫_ℝ = ⟪T x, y⟫_ℝ)
    (lam : ℝ) (A : Set E) (hA : Convex ℝ A) {u : E} (hu : u ∈ A)
    (hmax : ∀ w ∈ A, kernelEnergy T lam w ≤ kernelEnergy T lam u) :
    ∀ w ∈ A, ⟪w, T u - lam • u⟫_ℝ ≤ kernelEnergy T lam u := by
  intro w hw
  let d := w - u
  have hline (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) :
      kernelEnergy T lam (u + t • d) ≤ kernelEnergy T lam u := by
    apply hmax
    convert hA hu hw (sub_nonneg.mpr ht1) ht.le (by ring) using 1
    dsimp [d]
    module
  have hcoeff : 2 * ⟪d, T u - lam • u⟫_ℝ ≤ 0 := by
    apply linear_coefficient_nonpos (b := kernelEnergy T lam d)
    intro t ht ht1
    have hh := hline t ht ht1
    have hsym : ⟪u, T d⟫_ℝ = ⟪d, T u⟫_ℝ :=
      (hT u d).trans (real_inner_comm _ _)
    have hdu : ⟪u, d⟫_ℝ = ⟪d, u⟫_ℝ := real_inner_comm _ _
    simp only [kernelEnergy, map_add, map_smul, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right] at hh
    simp only [kernelEnergy, inner_sub_right, real_inner_smul_right]
    rw [hsym, hdu] at hh
    nlinarith [hh]
  have hd : ⟪w - u, T u - lam • u⟫_ℝ ≤ 0 := by
    change 2 * ⟪w - u, T u - lam • u⟫_ℝ ≤ 0 at hcoeff
    linarith
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_right] at hd ⊢
  dsimp [kernelEnergy]
  linarith

end Submission.Obl.hs304_escape_cutoff_decay
