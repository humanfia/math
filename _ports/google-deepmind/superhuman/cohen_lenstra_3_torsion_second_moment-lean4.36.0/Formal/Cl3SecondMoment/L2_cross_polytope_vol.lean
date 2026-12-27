/-
Copyright 2026 Google LLC

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

import Mathlib

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3SecondMoment

private def l1Ball (d : ℕ) (r : ℝ) : Set (Fin d → ℝ) :=
  {x | ∑ i, |x i| ≤ r}

private def stdCrossVertices (d : ℕ) : Set (Fin d → ℝ) :=
  ⋃ i : Fin d, {Pi.single i (1 : ℝ), -Pi.single i (1 : ℝ)}

private lemma isClosed_l1Ball (d : ℕ) (r : ℝ) : IsClosed (l1Ball d r) := by
  have hcont : Continuous (fun x : Fin d → ℝ => ∑ i, |x i|) :=
    continuous_finsetSum _ fun i _ => continuous_abs.comp (continuous_apply i)
  exact isClosed_Iic.preimage hcont

private lemma convex_l1Ball (d : ℕ) (r : ℝ) : Convex ℝ (l1Ball d r) := by
  intro x hx y hy a b ha hb hab
  change ∑ i, |x i| ≤ r at hx
  change ∑ i, |y i| ≤ r at hy
  change ∑ i, |a * x i + b * y i| ≤ r
  calc
    ∑ i, |a * x i + b * y i| ≤ ∑ i, (a * |x i| + b * |y i|) := by
      refine Finset.sum_le_sum fun i _ => ?_
      calc
        |a * x i + b * y i| ≤ |a * x i| + |b * y i| := abs_add_le _ _
        _ = a * |x i| + b * |y i| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ = a * (∑ i, |x i|) + b * (∑ i, |y i|) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ a * r + b * r := by
      gcongr
    _ = r := by
      rw [← add_mul, hab, one_mul]

private lemma convexHull_stdCrossVertices {d : ℕ} (hd : 0 < d) :
    convexHull ℝ (stdCrossVertices d) = l1Ball d 1 := by
  apply Set.Subset.antisymm
  · refine convexHull_min ?_ (convex_l1Ball d 1)
    intro x hx
    simp only [stdCrossVertices, Set.mem_iUnion, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with ⟨i, rfl | rfl⟩
    · change ∑ j, |(Pi.single i (1 : ℝ) : Fin d → ℝ) j| ≤ 1
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        simp [Pi.single_eq_of_ne hji]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    · change ∑ j, |-(Pi.single i (1 : ℝ) : Fin d → ℝ) j| ≤ 1
      simp only [abs_neg]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        simp [Pi.single_eq_of_ne hji]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
  · intro x hx
    change ∑ i, |x i| ≤ 1 at hx
    let i₀ : Fin d := ⟨0, hd⟩
    let s : ℝ := ∑ i, |x i|
    have hs : s ≤ 1 := hx
    let w : Fin d × Bool → ℝ := fun p =>
      if p.2 then max (x p.1) 0 + (if p.1 = i₀ then (1 - s) / 2 else 0)
      else max (-x p.1) 0 + (if p.1 = i₀ then (1 - s) / 2 else 0)
    let z : Fin d × Bool → (Fin d → ℝ) := fun p =>
      if p.2 then Pi.single p.1 (1 : ℝ) else -Pi.single p.1 (1 : ℝ)
    have hw_nonneg : ∀ p ∈ (Finset.univ : Finset (Fin d × Bool)), 0 ≤ w p := by
      intro p _
      rcases p with ⟨i, b⟩
      cases b <;> dsimp [w]
      · have h1 : 0 ≤ max (-x i) 0 := le_max_right _ _
        split_ifs <;> linarith
      · have h1 : 0 ≤ max (x i) 0 := le_max_right _ _
        split_ifs <;> linarith
    have hw_sum : ∑ p ∈ (Finset.univ : Finset (Fin d × Bool)), w p = 1 := by
      rw [Fintype.sum_prod_type]
      have hpair : ∀ i : Fin d, ∑ b : Bool, w (i, b) = |x i| + (if i = i₀ then 1 - s else 0) := by
        intro i
        simp only [Fintype.sum_bool, w, ite_true, Bool.false_eq_true, ite_false]
        have habs : max (x i) 0 + max (-x i) 0 = |x i| := by
          rcases le_total 0 (x i) with h | h
          · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h]; ring
          · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonpos h]; ring
        split_ifs <;> linarith
      simp_rw [hpair]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i₀]
      simp [s]
    have hz_mem : ∀ p ∈ (Finset.univ : Finset (Fin d × Bool)),
        z p ∈ convexHull ℝ (stdCrossVertices d) := by
      intro p _
      apply subset_convexHull ℝ
      rcases p with ⟨i, b⟩
      cases b <;> simp [z, stdCrossVertices]
      · exact ⟨i, Or.inr rfl⟩
      · exact ⟨i, Or.inl rfl⟩
    have hsum_eq : ∑ p ∈ (Finset.univ : Finset (Fin d × Bool)), w p • z p = x := by
      ext j
      rw [Finset.sum_apply, Fintype.sum_prod_type]
      have hpair : ∀ i : Fin d,
          ∑ b : Bool, (w (i, b) • z (i, b)) j = x i * (Pi.single i (1 : ℝ) : Fin d → ℝ) j := by
        intro i
        have hdiff : max (x i) 0 - max (-x i) 0 = x i := by
          rcases le_total 0 (x i) with h | h
          · rw [max_eq_left h, max_eq_right (by linarith)]; ring
          · rw [max_eq_right h, max_eq_left (by linarith)]; ring
        calc
          ∑ b : Bool, (w (i, b) • z (i, b)) j
              = (max (x i) 0 - max (-x i) 0) * (Pi.single i (1 : ℝ) : Fin d → ℝ) j := by
                simp only [Fintype.sum_bool, Pi.smul_apply, smul_eq_mul, z, ite_true,
                  Bool.false_eq_true, ite_false, Pi.neg_apply, w]
                split_ifs <;> ring
          _ = x i * (Pi.single i (1 : ℝ) : Fin d → ℝ) j := by rw [hdiff]
      simp_rw [hpair]
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        simp [Pi.single_eq_of_ne (Ne.symm hij)]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    rw [← hsum_eq]
    exact (convex_convexHull ℝ (stdCrossVertices d)).sum_mem hw_nonneg hw_sum hz_mem

private lemma integral_sub_abs_pow (d : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    ∫ t in (-r)..r, (r - |t|) ^ d = 2 * (r ^ (d + 1) / (d + 1 : ℝ)) := by
  have hcont : Continuous (fun t : ℝ => (r - |t|) ^ d) :=
    (continuous_const.sub continuous_abs).pow d
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (-r) 0) (hcont.intervalIntegrable 0 r)]
  have h1 : ∫ t in (-r)..0, (r - |t|) ^ d = r ^ (d + 1) / (d + 1 : ℝ) := by
    have hcongr : ∫ t in (-r)..0, (r - |t|) ^ d = ∫ t in (-r)..0, (r + t) ^ d := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le (by linarith : -r ≤ 0)] at ht
      rw [abs_of_nonpos ht.2, sub_neg_eq_add]
    rw [hcongr, intervalIntegral.integral_comp_add_left (fun u => u ^ d) r]
    simp only [add_neg_cancel, add_zero, integral_pow, zero_pow (Nat.succ_ne_zero d), sub_zero]
  have h2 : ∫ t in (0 : ℝ)..r, (r - |t|) ^ d = r ^ (d + 1) / (d + 1 : ℝ) := by
    have hcongr : ∫ t in (0 : ℝ)..r, (r - |t|) ^ d = ∫ t in (0 : ℝ)..r, (r - t) ^ d := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le hr] at ht
      rw [abs_of_nonneg ht.1]
    rw [hcongr, intervalIntegral.integral_comp_sub_left (fun u => u ^ d) r]
    simp only [sub_self, sub_zero, integral_pow, zero_pow (Nat.succ_ne_zero d), sub_zero]
  rw [h1, h2]
  ring

private lemma volume_l1Ball : ∀ (d : ℕ) {r : ℝ}, 0 ≤ r →
    MeasureTheory.volume (l1Ball d r) =
      ENNReal.ofReal ((2 : ℝ) ^ d / (d.factorial : ℝ) * r ^ d)
  | 0, r, hr => by
    have hset : l1Ball 0 r = Set.pi Set.univ (fun _ => Set.univ) := by
      ext x
      simp [l1Ball, hr]
    rw [hset]
    rw [show (MeasureTheory.volume : MeasureTheory.Measure (Fin 0 → ℝ)) =
      MeasureTheory.Measure.pi (fun _ => MeasureTheory.volume) from rfl]
    rw [MeasureTheory.Measure.pi_pi]
    simp
  | d + 1, r, hr => by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0
    have hmp : MeasureTheory.MeasurePreserving e MeasureTheory.volume
        (MeasureTheory.volume.prod MeasureTheory.volume) :=
      MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0
    have hmeas : MeasurableSet (l1Ball (d + 1) r) := (isClosed_l1Ball (d + 1) r).measurableSet
    rw [← hmp.symm.measure_preimage hmeas.nullMeasurableSet]
    have hpre_meas : MeasurableSet (e.symm ⁻¹' l1Ball (d + 1) r) :=
      e.symm.measurable hmeas
    rw [MeasureTheory.Measure.prod_apply hpre_meas]
    have hslice : ∀ t : ℝ,
        Prod.mk t ⁻¹' (e.symm ⁻¹' l1Ball (d + 1) r) = l1Ball d (r - |t|) := by
      intro t
      ext y
      simp only [Set.mem_preimage, l1Ball, Set.mem_ofPred_eq]
      have hsum : ∑ i : Fin (d + 1), |(e.symm (t, y)) i| = |t| + ∑ j : Fin d, |y j| := by
        rw [Fin.sum_univ_succAbove _ 0]
        simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
      rw [hsum]
      constructor <;> intro h <;> linarith
    simp_rw [hslice]
    let f : ℝ → ℝ := fun t => (2 : ℝ) ^ d / (d.factorial : ℝ) * (r - |t|) ^ d
    have hind : ∀ t : ℝ,
        MeasureTheory.volume (l1Ball d (r - |t|)) =
          (Set.Icc (-r) r).indicator (fun t => ENNReal.ofReal (f t)) t := by
      intro t
      by_cases ht : t ∈ Set.Icc (-r) r
      · rw [Set.indicator_of_mem ht]
        have hrt : 0 ≤ r - |t| := by
          rw [Set.mem_Icc] at ht
          have habs : |t| ≤ r := abs_le.2 ht
          linarith
        exact volume_l1Ball d hrt
      · rw [Set.indicator_of_notMem ht]
        have hempty : l1Ball d (r - |t|) = ∅ := by
          ext y
          simp only [l1Ball, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
          have hsum_nonneg : 0 ≤ ∑ i : Fin d, |y i| :=
            Finset.sum_nonneg fun i _ => abs_nonneg _
          have hgt : r < |t| := by
            by_contra hle
            exact ht (abs_le.1 (not_lt.1 hle))
          linarith
        rw [hempty, MeasureTheory.measure_empty]
    simp_rw [hind]
    rw [MeasureTheory.lintegral_indicator measurableSet_Icc]
    have hf_cont : Continuous f :=
      continuous_const.mul ((continuous_const.sub continuous_abs).pow d)
    have hf_int : MeasureTheory.IntegrableOn f (Set.Icc (-r) r) MeasureTheory.volume :=
      hf_cont.integrableOn_Icc
    have hf_nonneg : 0 ≤ᵐ[MeasureTheory.volume.restrict (Set.Icc (-r) r)] f := by
      change ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Icc (-r) r)), (0 : ℝ) ≤ f t
      rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc]
      refine Filter.Eventually.of_forall fun t ht => ?_
      have hrt : 0 ≤ r - |t| := by linarith [abs_le.2 ht]
      dsimp [f]
      positivity
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hf_int hf_nonneg]
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -r ≤ r)]
    dsimp [f]
    rw [intervalIntegral.integral_const_mul, integral_sub_abs_pow d hr]
    congr 1
    rw [Nat.factorial_succ]
    push_cast
    have hfac : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero d)
    have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring

private lemma volume_linear_image_stdCross {d : ℕ} (hd : 0 < d) (M : Matrix (Fin d) (Fin d) ℝ) :
    MeasureTheory.volume (convexHull ℝ ((Matrix.toLin' M.transpose) '' stdCrossVertices d)) =
      ENNReal.ofReal ((2 : ℝ) ^ d / (d.factorial : ℝ) * |Matrix.det M|) := by
  rw [← LinearMap.image_convexHull, convexHull_stdCrossVertices hd]
  rw [MeasureTheory.Measure.addHaar_image_linearMap]
  rw [volume_l1Ball d (by positivity : (0 : ℝ) ≤ 1)]
  rw [LinearMap.det_toLin', Matrix.det_transpose]
  rw [← ENNReal.ofReal_mul (abs_nonneg _)]
  congr 1
  ring

private lemma toLin'_transpose_single {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) :
    Matrix.toLin' M.transpose (Pi.single i (1 : ℝ)) = M i := by
  ext j
  simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Pi.single_apply]

theorem cross_polytope_vol :
    (∀ v₁ v₂ : Fin 2 → ℝ,
      MeasureTheory.volume (convexHull ℝ ({v₁, -v₁, v₂, -v₂} : Set (Fin 2 → ℝ))) =
        ENNReal.ofReal (2 * |Matrix.det (Matrix.of ![v₁, v₂])|)) ∧
    (∀ v₁ v₂ v₃ : Fin 3 → ℝ,
      MeasureTheory.volume (convexHull ℝ ({v₁, -v₁, v₂, -v₂, v₃, -v₃} : Set (Fin 3 → ℝ))) =
        ENNReal.ofReal ((4 : ℝ) / 3 * |Matrix.det (Matrix.of ![v₁, v₂, v₃])|)) := by
  constructor
  · intro v₁ v₂
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![v₁, v₂]
    have h0 : M 0 = v₁ := rfl
    have h1 : M 1 = v₂ := rfl
    have himg : (Matrix.toLin' M.transpose) '' stdCrossVertices 2 = {v₁, -v₁, v₂, -v₂} := by
      ext x
      simp only [Set.mem_image, stdCrossVertices, Set.mem_iUnion, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨y, ⟨i, rfl | rfl⟩, rfl⟩
        · rw [toLin'_transpose_single]
          fin_cases i
          · exact Or.inl h0
          · exact Or.inr (Or.inr (Or.inl h1))
        · rw [map_neg, toLin'_transpose_single]
          fin_cases i
          · exact Or.inr (Or.inl (congrArg Neg.neg h0))
          · exact Or.inr (Or.inr (Or.inr (congrArg Neg.neg h1)))
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨Pi.single 0 1, ⟨0, Or.inl rfl⟩, by rw [toLin'_transpose_single, h0]⟩
        · exact ⟨-Pi.single 0 1, ⟨0, Or.inr rfl⟩, by rw [map_neg, toLin'_transpose_single, h0]⟩
        · exact ⟨Pi.single 1 1, ⟨1, Or.inl rfl⟩, by rw [toLin'_transpose_single, h1]⟩
        · exact ⟨-Pi.single 1 1, ⟨1, Or.inr rfl⟩, by rw [map_neg, toLin'_transpose_single, h1]⟩
    rw [← himg, volume_linear_image_stdCross (by omega : 0 < 2) M]
    dsimp only [M]
    congr 1
    norm_num [Nat.factorial]
  · intro v₁ v₂ v₃
    let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![v₁, v₂, v₃]
    have h0 : M 0 = v₁ := rfl
    have h1 : M 1 = v₂ := rfl
    have h2 : M 2 = v₃ := rfl
    have himg : (Matrix.toLin' M.transpose) '' stdCrossVertices 3 = {v₁, -v₁, v₂, -v₂, v₃, -v₃} := by
      ext x
      simp only [Set.mem_image, stdCrossVertices, Set.mem_iUnion, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨y, ⟨i, rfl | rfl⟩, rfl⟩
        · rw [toLin'_transpose_single]
          fin_cases i
          · exact Or.inl h0
          · exact Or.inr (Or.inr (Or.inl h1))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h2))))
        · rw [map_neg, toLin'_transpose_single]
          fin_cases i
          · exact Or.inr (Or.inl (congrArg Neg.neg h0))
          · exact Or.inr (Or.inr (Or.inr (Or.inl (congrArg Neg.neg h1))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (congrArg Neg.neg h2)))))
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
        · exact ⟨Pi.single 0 1, ⟨0, Or.inl rfl⟩, by rw [toLin'_transpose_single, h0]⟩
        · exact ⟨-Pi.single 0 1, ⟨0, Or.inr rfl⟩, by rw [map_neg, toLin'_transpose_single, h0]⟩
        · exact ⟨Pi.single 1 1, ⟨1, Or.inl rfl⟩, by rw [toLin'_transpose_single, h1]⟩
        · exact ⟨-Pi.single 1 1, ⟨1, Or.inr rfl⟩, by rw [map_neg, toLin'_transpose_single, h1]⟩
        · exact ⟨Pi.single 2 1, ⟨2, Or.inl rfl⟩, by rw [toLin'_transpose_single, h2]⟩
        · exact ⟨-Pi.single 2 1, ⟨2, Or.inr rfl⟩, by rw [map_neg, toLin'_transpose_single, h2]⟩
    rw [← himg, volume_linear_image_stdCross (by omega : 0 < 3) M]
    dsimp only [M]
    congr 1
    norm_num [Nat.factorial]

end Cl3SecondMoment
end
