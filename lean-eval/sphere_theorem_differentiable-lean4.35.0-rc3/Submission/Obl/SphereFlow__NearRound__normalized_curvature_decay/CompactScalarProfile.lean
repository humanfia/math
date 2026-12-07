import Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay.ExtinctionAlgebra

namespace Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay

open Set Filter
open scoped Topology

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

/-- Two-sided scale bounds and vanishing spatial oscillation identify the scalar extinction
constant quantitatively using only the evolution inequalities at spatial extrema. -/
theorem scalar_power_profile_of_typeI
    (S : ℝ → X → ℝ) {a T c A B C D p γ : ℝ}
    (ha : a < T) (ha1 : T - a ≤ 1) (hc : 0 < c) (hA : 0 < A) (hB : 0 < B)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hp : p ≤ 2) (hγ : 0 ≤ γ) (hγp : γ ≤ 2 - p)
    (hcont : ContinuousOn (fun z : ℝ × X => S z.1 z.2) (Ico a T ×ˢ univ))
    (hpos : ∀ t ∈ Ico a T, ∀ x, 0 < S t x)
    (htype : ∀ t ∈ Ico a T, ∀ x, A ≤ (T - t) * S t x ∧ (T - t) * S t x ≤ B)
    (hmin : ∀ t ∈ Ioo a T, ∀ x, (∀ y, S t x ≤ S t y) →
      ∃ d, HasDerivAt (fun s => S s x) d t ∧ c * S t x ^ 2 ≤ d)
    (hmax : ∀ t ∈ Ioo a T, ∀ x, (∀ y, S t y ≤ S t x) →
      ∃ d, HasDerivAt (fun s => S s x) d t ∧ d ≤ c * S t x ^ 2 + C * S t x ^ p)
    (hosc : ∀ t ∈ Ico a T, ∀ x y, |(T - t) * (S t x - S t y)| ≤ D * (T - t) ^ γ) :
    ∃ P : ℝ, 0 ≤ P ∧ ∀ t ∈ Ico a T, ∀ x, |(T - t) * S t x - 1 / c| ≤ P * (T - t) ^ γ := by
  let K : ℝ := max (D / A) (C * A ^ (p - 2))
  have hKA : D / A ≤ K := le_max_left _ _
  have hKC : C * A ^ (p - 2) ≤ K := le_max_right _ _
  have hK : 0 ≤ K := (div_nonneg hD hA.le).trans hKA
  have hqc : ContinuousOn (fun z : ℝ × X => (S z.1 z.2)⁻¹) (Ico a T ×ˢ univ) :=
    hcont.inv₀ (fun z hz => (hpos z.1 hz.1 z.2).ne')
  have hlim : ∀ x, Tendsto (fun t => (S t x)⁻¹) (𝓝[<] T) (𝓝 0) := by
    intro x
    have hu : Tendsto (fun t : ℝ => (T - t) / A) (𝓝[<] T) (𝓝 0) := by
      have h : Tendsto (fun t : ℝ => T - t) (𝓝[<] T) (𝓝 (T - T)) :=
        tendsto_const_nhds.sub (tendsto_id.mono_left nhdsWithin_le_nhds)
      simpa only [sub_self, zero_div] using h.div_const A
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    · filter_upwards [Ico_mem_nhdsLT ha] with t ht
      exact inv_nonneg.mpr (hpos t ht x).le
    · filter_upwards [Ico_mem_nhdsLT ha] with t ht
      rw [inv_eq_one_div]
      apply (div_le_div_iff₀ (hpos t ht x) hA).mpr
      simpa only [one_mul] using (htype t ht x).1
  have hqmin : ∀ t ∈ Ioo a T, ∀ x, (∀ y, (S t x)⁻¹ ≤ (S t y)⁻¹) →
      ∃ d, HasDerivWithinAt (fun s => (S s x)⁻¹) d (Ico a T) t ∧
        -c - K * (T - t) ^ γ ≤ d := by
    intro t ht x hx
    have ht' : t ∈ Ico a T := Ioo_subset_Ico_self ht
    have hS := hpos t ht' x
    have hr : 0 < T - t := sub_pos.mpr ht.2
    have hr1 : T - t ≤ 1 := by linarith [ht.1]
    have hx' : ∀ y, S t y ≤ S t x := fun y =>
      (inv_le_inv₀ hS (hpos t ht' y)).mp (hx y)
    obtain ⟨d, hd, hb⟩ := hmax t ht x hx'
    have hrate := subquadratic_reaction_rate hr hA hS hC hp (htype t ht' x).1
    have hpw : (T - t) ^ (2 - p) ≤ (T - t) ^ γ :=
      Real.rpow_le_rpow_of_exponent_ge hr hr1 hγp
    have herr : C * S t x ^ p / S t x ^ (2 : ℕ) ≤ K * (T - t) ^ γ := by
      calc
        _ ≤ (C * A ^ (p - 2)) * (T - t) ^ (2 - p) := hrate
        _ ≤ K * (T - t) ^ (2 - p) := mul_le_mul_of_nonneg_right hKC (Real.rpow_nonneg hr.le _)
        _ ≤ K * (T - t) ^ γ := mul_le_mul_of_nonneg_left hpw hK
    have he := (div_le_iff₀ (sq_pos_of_pos hS)).mp herr
    refine ⟨-d / S t x ^ 2, (hd.inv hS.ne').hasDerivWithinAt, ?_⟩
    apply (le_div_iff₀ (sq_pos_of_pos hS)).mpr
    nlinarith only [hb, he]
  have hqmax : ∀ t ∈ Ioo a T, ∀ x, (∀ y, (S t y)⁻¹ ≤ (S t x)⁻¹) →
      ∃ d, HasDerivWithinAt (fun s => (S s x)⁻¹) d (Ico a T) t ∧ d ≤ -c := by
    intro t ht x hx
    have ht' : t ∈ Ico a T := Ioo_subset_Ico_self ht
    have hS := hpos t ht' x
    have hx' : ∀ y, S t x ≤ S t y := fun y =>
      (inv_le_inv₀ (hpos t ht' y) hS).mp (hx y)
    obtain ⟨d, hd, hb⟩ := hmin t ht x hx'
    refine ⟨-d / S t x ^ 2, (hd.inv hS.ne').hasDerivWithinAt, ?_⟩
    apply (div_le_iff₀ (sq_pos_of_pos hS)).mpr
    nlinarith only [hb]
  have hratio : ∀ t ∈ Ico a T, ∀ x y, (S t x)⁻¹ ≤ (1 + K * (T - t) ^ γ) * (S t y)⁻¹ := by
    intro t ht x y
    have hr : 0 < T - t := sub_pos.mpr ht.2
    have hpw := Real.rpow_nonneg hr.le γ
    have hs := ratio_of_scaled_oscillation hr hA hD hpw (htype t ht x).1 (hosc t ht y x)
    have hm := mul_le_mul_of_nonneg_right hKA hpw
    have hm' := mul_le_mul_of_nonneg_right (add_le_add_left hm 1) (hpos t ht x).le
    rw [inv_eq_one_div, ← div_eq_mul_inv]
    apply (div_le_div_iff₀ (hpos t ht x) (hpos t ht y)).mpr
    simpa only [one_mul] using hs.trans (by simpa only [add_comm] using hm')
  refine ⟨B * (K * (c + 1 + K)) / c, by positivity, ?_⟩
  intro t ht x
  have hq := reciprocal_power_profile_of_extrema (fun t x => (S t x)⁻¹) hc hK hγ
    hqc hqmin hqmax hlim hratio ht (by linarith [ht.1]) x
  exact curvature_profile_of_reciprocal (hpos t ht x) (sub_pos.mpr ht.2) hc
    (by positivity) (htype t ht x).2 hq

end Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay
