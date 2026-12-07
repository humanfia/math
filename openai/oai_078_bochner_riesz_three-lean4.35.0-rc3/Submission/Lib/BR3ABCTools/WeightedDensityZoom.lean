/- Adapted from: here:o088
Weighted density selection with its retained scale, by x0331. -/
import Submission.Lib.BR3ABCTools.WeightedZoomScale

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Submission.Lib.BR3ABCTools

/-- Weighted maximal-density selection on the real line. Original tags and
their relative masses are retained, including repeated positions. The radius
is part of the conclusion and may equal the input mesh. -/
theorem exists_weighted_density_zoom {I : Type*}
    (B : Finset I) (ν v : I → ℝ) {δ β : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hβ : 0 ≤ β)
    (hν : ∀ j ∈ B, 0 ≤ ν j) (hprob : 0 < ∑ j ∈ B, ν j)
    (hv : ∀ j ∈ B, v j ∈ Set.Icc (0 : ℝ) 1) :
    ∃ (A : Finset I) (a R : ℝ), A ⊆ B ∧ A.Nonempty ∧ δ ≤ R ∧ R ≤ 1 ∧
      0 < (∑ j ∈ A, ν j) ∧ (∑ j ∈ B, ν j) * R ^ β ≤ ∑ j ∈ A, ν j ∧
      (∀ j ∈ A, (v j - a) / R ∈ Set.Icc (0 : ℝ) 1) ∧
      (∑ j ∈ A, ν j / (∑ k ∈ A, ν k)) = 1 ∧
      (∀ z r : ℝ, δ / R ≤ r → r ≤ 1 →
        (∑ j ∈ A.filter (fun j => |(v j - a) / R - z| ≤ r),
          ν j / (∑ k ∈ A, ν k)) ≤ (2 : ℝ) ^ β * r ^ β) := by
  classical
  let rad (S : Finset I) := max δ (Metric.diam ((S.image v : Finset ℝ) : Set ℝ))
  let mass (S : Finset I) := ∑ j ∈ S, ν j
  have hrad (S : Finset I) : 0 < rad S := hδ.trans_le (le_max_left _ _)
  have hrad1 (S : Finset I) (hSB : S ⊆ B) : rad S ≤ 1 := by
    apply max_le hδ1
    apply Metric.diam_le_of_forall_dist_le (by norm_num : (0 : ℝ) ≤ 1)
    intro x hx y hy
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [(hv j (hSB hj)).1, (hv j (hSB hj)).2,
      (hv k (hSB hk)).1, (hv k (hSB hk)).2]
  let density (S : Finset I) := mass S / (rad S) ^ β
  obtain ⟨A, hApow, hmax⟩ := Finset.exists_max_image B.powerset density
    ⟨∅, by simp⟩
  have hAB : A ⊆ B := Finset.mem_powerset.mp hApow
  have hmax' (S : Finset I) (hSB : S ⊆ B) : density S ≤ density A :=
    hmax S (Finset.mem_powerset.mpr hSB)
  have hbase : mass B ≤ density B := by
    apply (le_div_iff₀ (Real.rpow_pos_of_pos (hrad B) _)).mpr
    have hh := mul_le_mul_of_nonneg_left
      (Real.rpow_le_one (hrad B).le (hrad1 B (by rfl)) hβ) hprob.le
    simpa only [mul_one] using hh
  have hretain : mass B * (rad A) ^ β ≤ mass A := by
    have hh := hbase.trans (hmax' B (by rfl))
    exact (le_div_iff₀ (Real.rpow_pos_of_pos (hrad A) _)).mp hh
  have hmass : 0 < mass A :=
    (mul_pos hprob (Real.rpow_pos_of_pos (hrad A) _)).trans_le hretain
  have hA : A.Nonempty := by
    by_contra hn
    have he : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    simp [he, mass] at hmass
  let V := A.image v
  have hV : V.Nonempty := hA.image v
  let a := V.min' hV
  have ha : a ∈ V := Finset.min'_mem V hV
  let R := rad A
  have hR : 0 < R := hrad A
  have hunit (j : I) (hj : j ∈ A) : (v j - a) / R ∈ Set.Icc (0 : ℝ) 1 := by
    have hjV : v j ∈ V := Finset.mem_image_of_mem v hj
    have hlo : a ≤ v j := Finset.min'_le V _ hjV
    have hd : dist (v j) a ≤ R :=
      (Metric.dist_le_diam_of_mem V.finite_toSet.isBounded hjV ha).trans (le_max_right _ _)
    constructor
    · exact div_nonneg (sub_nonneg.mpr hlo) hR.le
    · apply (div_le_iff₀ hR).mpr
      have hh := (le_abs_self (v j - a)).trans (by simpa only [Real.dist_eq] using hd)
      simpa only [one_mul] using hh
  refine ⟨A, a, R, hAB, hA, le_max_left _ _, hrad1 A hAB, hmass, hretain, hunit, ?_, ?_⟩
  · rw [← Finset.sum_div]
    exact div_self hmass.ne'
  · intro z r hmesh hr1
    have hr : 0 < r := (div_pos hδ hR).trans_le hmesh
    let S := A.filter (fun j => |(v j - a) / R - z| ≤ r)
    have hSA : S ⊆ A := Finset.filter_subset _ _
    have hδr : δ ≤ R * r := by
      have hh := (div_le_iff₀ hR).mp hmesh
      nlinarith only [hh]
    have hdiam : Metric.diam ((S.image v : Finset ℝ) : Set ℝ) ≤ 2 * R * r := by
      apply Metric.diam_le_of_forall_dist_le (by positivity)
      intro x hx y hy
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy
      have hjr := (Finset.mem_filter.mp hj).2
      have hkr := (Finset.mem_filter.mp hk).2
      have hscaled : |(v j - a) / R - (v k - a) / R| ≤ 2 * r := by
        calc
          _ ≤ |(v j - a) / R - z| + |(v k - a) / R - z| := by
            simpa only [abs_sub_comm z ((v k - a) / R)] using
              abs_sub_le ((v j - a) / R) z ((v k - a) / R)
          _ ≤ 2 * r := by linarith
      rw [← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos hR] at hscaled
      rw [Real.dist_eq]
      have hh := (div_le_iff₀ hR).mp hscaled
      nlinarith only [hh]
    have hradS : rad S ≤ 2 * R * r := max_le (by nlinarith) hdiam
    have hm := (div_le_div_iff₀ (Real.rpow_pos_of_pos (hrad S) _)
      (Real.rpow_pos_of_pos hR _)).mp (hmax' S (hSA.trans hAB))
    have hpower : (rad S) ^ β ≤ (2 * R * r) ^ β :=
      Real.rpow_le_rpow (hrad S).le hradS hβ
    have hmnonneg : 0 ≤ mass A := hmass.le
    have hprod : mass S * R ^ β ≤ mass A * (2 * R * r) ^ β :=
      hm.trans (mul_le_mul_of_nonneg_left hpower hmnonneg)
    have hsplit : (2 * R * r) ^ β = R ^ β * ((2 : ℝ) ^ β * r ^ β) := by
      rw [Real.mul_rpow (by positivity : 0 ≤ 2 * R) hr.le,
        Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hR.le]
      ring
    rw [hsplit] at hprod
    rw [← Finset.sum_div]
    apply (div_le_iff₀ hmass).mpr
    apply (mul_le_mul_iff_of_pos_right (Real.rpow_pos_of_pos hR β)).mp
    change mass S * R ^ β ≤ _
    nlinarith only [hprod]

/-- The actual weighted density zoom, with both losses charged in its retained
resolution. The strict source/target exponent gap is an explicit input. -/
theorem exists_weighted_density_zoom_with_scale {I : Type*}
    (B : Finset I) (ν v : I → ℝ) {δ β β₀ η ε : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hβ : 0 ≤ β) (hgap : β < β₀)
    (hν : ∀ j ∈ B, 0 ≤ ν j) (hprob : δ ^ ε ≤ ∑ j ∈ B, ν j)
    (hv : ∀ j ∈ B, v j ∈ Set.Icc (0 : ℝ) 1)
    (hNC : ∀ z R : ℝ, δ ≤ R → R ≤ 1 →
      (∑ j ∈ B.filter (fun j => |v j - z| ≤ R), ν j) ≤ δ ^ (-η) * R ^ β₀) :
    ∃ (A : Finset I) (a R : ℝ), A ⊆ B ∧ A.Nonempty ∧ δ ≤ R ∧ R ≤ 1 ∧
      0 < (∑ j ∈ A, ν j) ∧ δ ^ ε * R ^ β ≤ ∑ j ∈ A, ν j ∧
      δ / R ≤ δ ^ (1 - (η + ε) / (β₀ - β)) ∧
      (∀ j ∈ A, (v j - a) / R ∈ Set.Icc (0 : ℝ) 1) ∧
      (∑ j ∈ A, ν j / (∑ k ∈ A, ν k)) = 1 ∧
      (∀ z r : ℝ, δ / R ≤ r → r ≤ 1 →
        (∑ j ∈ A.filter (fun j => |(v j - a) / R - z| ≤ r),
          ν j / (∑ k ∈ A, ν k)) ≤ (2 : ℝ) ^ β * r ^ β) := by
  obtain ⟨A, a, R, hAB, hA, hδR, hR1, hmass, hretain, hunit, hsum, hzoom⟩ :=
    exists_weighted_density_zoom B ν v hδ hδ1 hβ hν
      ((Real.rpow_pos_of_pos hδ ε).trans_le hprob) hv
  have hR : 0 < R := hδ.trans_le hδR
  have hretain' : δ ^ ε * R ^ β ≤ ∑ j ∈ A, ν j :=
    (mul_le_mul_of_nonneg_right hprob (Real.rpow_nonneg hR.le β)).trans hretain
  have hball (j : I) (hj : j ∈ A) : |v j - a| ≤ R := by
    have hlo : 0 ≤ v j - a := by
      simpa only [zero_mul] using (le_div_iff₀ hR).mp (hunit j hj).1
    rw [abs_of_nonneg hlo]
    have hh := (div_le_iff₀ hR).mp (hunit j hj).2
    simpa only [one_mul] using hh
  have hscale := mesh_bound_of_weighted_interval_retention B A ν v hδ hδR hR1
    hgap hν hAB hball hNC hretain'
  exact ⟨A, a, R, hAB, hA, hδR, hR1, hmass, hretain', hscale, hunit, hsum, hzoom⟩

end Submission.Lib.BR3ABCTools
