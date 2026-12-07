import Mathlib

/-!
# Identifying curvature after taking a normalized limit

The curvature limit is an explicit hypothesis here. These scalar lemmas
convert asymptotic roundness inequalities into the Gram identity at the limit.
-/

open Set Filter
open scoped Topology

namespace Submission.Obl.SphereFlow__ThreeD__maximal_ricci_flow_round_limit

/-- Vanishing relative errors imply the exact limiting Gram identity. -/
theorem gram_identity_of_asymptotic_roundness
    {α : Type*} {l : Filter α} [NeBot l] {a b c d : α → ℝ} {A B C D : ℝ}
    (ha : Tendsto a l (𝓝 A)) (hb : Tendsto b l (𝓝 B))
    (hc : Tendsto c l (𝓝 C)) (hd : Tendsto d l (𝓝 D))
    (herr : ∀ ε : ℝ, 0 < ε →
      ∀ᶠ t in l, |d t - (a t * b t - c t ^ 2)| ≤ ε * (a t * b t)) :
    D = A * B - C ^ 2 := by
  have hbound : ∀ ε : ℝ, 0 < ε → |D - (A * B - C ^ 2)| ≤ ε * (A * B) := by
    intro ε hε
    exact le_of_tendsto_of_tendsto (hd.sub ((ha.mul hb).sub (hc.pow 2))).abs
      (tendsto_const_nhds.mul (ha.mul hb)) (herr ε hε)
  have hcont : ContinuousAt (fun ε : ℝ => ε * (A * B)) 0 := by fun_prop
  have hzero : |D - (A * B - C ^ 2)| ≤ 0 := by
    have h := ge_of_tendsto (hcont.tendsto.mono_left
      (show nhdsWithin (0 : ℝ) (Ioi 0) ≤ 𝓝 0 from nhdsWithin_le_nhds))
      (by
        filter_upwards [self_mem_nhdsWithin] with ε hε
        exact hbound ε hε)
    simpa using h
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hzero)

/-- Rewrite the unnormalized roundness inequality as the same inequality for
normalized metric pairings. -/
theorem normalize_roundness_inequality
    {s a b c d ε : ℝ} (hs : s ≠ 0)
    (h : |s * d - (a * b - c ^ 2)| ≤ ε * (a * b)) :
    |s⁻¹ * d - ((s⁻¹ * a) * (s⁻¹ * b) - (s⁻¹ * c) ^ 2)| ≤
      ε * ((s⁻¹ * a) * (s⁻¹ * b)) := by
  have heq : s⁻¹ * d - ((s⁻¹ * a) * (s⁻¹ * b) - (s⁻¹ * c) ^ 2) =
      (s⁻¹) ^ 2 * (s * d - (a * b - c ^ 2)) := by
    field_simp
  rw [heq, abs_mul, abs_of_nonneg (sq_nonneg (s⁻¹))]
  calc
    (s⁻¹) ^ 2 * |s * d - (a * b - c ^ 2)| ≤
        (s⁻¹) ^ 2 * (ε * (a * b)) := mul_le_mul_of_nonneg_left h (sq_nonneg (s⁻¹))
    _ = ε * ((s⁻¹ * a) * (s⁻¹ * b)) := by ring

/-- The precise extinction-time rescaling in the supplied flow gives the Gram
identity once its metric and curvature pairings have limits. -/
theorem gram_identity_of_extinction_roundness
    {T : ℝ} {a b c d : ℝ → ℝ} {A B C D : ℝ}
    (ha : Tendsto (fun t => (4 * (T - t))⁻¹ * a t) (nhdsWithin T (Iio T)) (𝓝 A))
    (hb : Tendsto (fun t => (4 * (T - t))⁻¹ * b t) (nhdsWithin T (Iio T)) (𝓝 B))
    (hc : Tendsto (fun t => (4 * (T - t))⁻¹ * c t) (nhdsWithin T (Iio T)) (𝓝 C))
    (hd : Tendsto (fun t => (4 * (T - t))⁻¹ * d t) (nhdsWithin T (Iio T)) (𝓝 D))
    (herr : ∀ ε : ℝ, 0 < ε → ∃ t₀ ∈ Ico 0 T, ∀ t ∈ Ico t₀ T,
      |4 * (T - t) * d t - (a t * b t - c t ^ 2)| ≤ ε * (a t * b t)) :
    D = A * B - C ^ 2 := by
  apply gram_identity_of_asymptotic_roundness ha hb hc hd
  intro ε hε
  obtain ⟨t₀, ht₀, h⟩ := herr ε hε
  filter_upwards [Ico_mem_nhdsLT ht₀.2] with t ht
  apply normalize_roundness_inequality _ (h t ht)
  exact mul_ne_zero (by norm_num) (sub_ne_zero.mpr (ne_of_gt ht.2))

end Submission.Obl.SphereFlow__ThreeD__maximal_ricci_flow_round_limit
