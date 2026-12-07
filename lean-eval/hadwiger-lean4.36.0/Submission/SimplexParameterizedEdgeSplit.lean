import Submission.KlainPolytopeTriangulation

open LeanEval.ConvexGeometry
open scoped Classical RealInnerProductSpace

namespace Submission

noncomputable def edgeParameterUnit (t : ℝ) (ht : 0 < t) : ℝˣ :=
  Units.mk0 t ht.ne'

noncomputable def edgeParameterComplementUnit (t : ℝ) (ht : t < 1) : ℝˣ :=
  Units.mk0 (1 - t) (sub_ne_zero.mpr ht.ne')

@[simp]
theorem coe_edgeParameterUnit (t : ℝ) (ht : 0 < t) :
    (edgeParameterUnit t ht : ℝ) = t :=
  rfl

@[simp]
theorem coe_edgeParameterComplementUnit (t : ℝ) (ht : t < 1) :
    (edgeParameterComplementUnit t ht : ℝ) = 1 - t :=
  rfl

noncomputable def parameterizedEdgeSplitLeftWeight {n : ℕ}
    (j k : Fin (n + 1)) (t : ℝ) (ht : 0 < t) : ℝˣ :=
  if k = j then edgeParameterUnit t ht else 1

noncomputable def parameterizedEdgeSplitRightWeight {n : ℕ}
    (i k : Fin (n + 1)) (t : ℝ) (ht : t < 1) : ℝˣ :=
  if k = i then edgeParameterComplementUnit t ht else 1

noncomputable def parameterizedEdgeSplitLeftSimplex {n : ℕ}
    (simplex : Affine.Simplex ℝ (E n) n)
    (i j : Fin (n + 1)) (t : ℝ) (ht : 0 < t) :
    Affine.Simplex ℝ (E n) n where
  points k :=
    AffineMap.lineMap (simplex.points i) (simplex.points k)
      (parameterizedEdgeSplitLeftWeight j k t ht : ℝ)
  independent :=
    simplex.independent.units_lineMap i
      (parameterizedEdgeSplitLeftWeight j · t ht)

noncomputable def parameterizedEdgeSplitRightSimplex {n : ℕ}
    (simplex : Affine.Simplex ℝ (E n) n)
    (i j : Fin (n + 1)) (t : ℝ) (ht : t < 1) :
    Affine.Simplex ℝ (E n) n where
  points k :=
    AffineMap.lineMap (simplex.points j) (simplex.points k)
      (parameterizedEdgeSplitRightWeight i k t ht : ℝ)
  independent :=
    simplex.independent.units_lineMap j
      (parameterizedEdgeSplitRightWeight i · t ht)

@[simp]
theorem parameterizedEdgeSplitLeftSimplex_points_split {n : ℕ}
    (simplex : Affine.Simplex ℝ (E n) n)
    (i j : Fin (n + 1)) (t : ℝ) (ht : 0 < t) :
    (parameterizedEdgeSplitLeftSimplex simplex i j t ht).points j =
      AffineMap.lineMap (simplex.points i) (simplex.points j) t := by
  simp [parameterizedEdgeSplitLeftSimplex,
    parameterizedEdgeSplitLeftWeight]

@[simp]
theorem parameterizedEdgeSplitLeftSimplex_points_of_ne {n : ℕ}
    (simplex : Affine.Simplex ℝ (E n) n)
    (i j k : Fin (n + 1)) (t : ℝ) (ht : 0 < t) (hkj : k ≠ j) :
    (parameterizedEdgeSplitLeftSimplex simplex i j t ht).points k =
      simplex.points k := by
  simp [parameterizedEdgeSplitLeftSimplex,
    parameterizedEdgeSplitLeftWeight, hkj]

@[simp]
theorem parameterizedEdgeSplitRightSimplex_points_split {n : ℕ}
    (simplex : Affine.Simplex ℝ (E n) n)
    (i j : Fin (n + 1)) (t : ℝ) (ht : t < 1) :
    (parameterizedEdgeSplitRightSimplex simplex i j t ht).points i =
      AffineMap.lineMap (simplex.points i) (simplex.points j) t := by
  simp only [parameterizedEdgeSplitRightSimplex,
    parameterizedEdgeSplitRightWeight, if_pos, coe_edgeParameterComplementUnit]
  rw [AffineMap.lineMap_apply_module', AffineMap.lineMap_apply_module']
  module

theorem parameterizedEdgeSplitRightSimplex_points_split_from_right {n : ℕ}
    (simplex : Affine.Simplex ℝ (E n) n)
    (i j : Fin (n + 1)) (t : ℝ) (ht : t < 1) :
    (parameterizedEdgeSplitRightSimplex simplex i j t ht).points i =
      AffineMap.lineMap (simplex.points j) (simplex.points i) (1 - t) := by
  simp [parameterizedEdgeSplitRightSimplex,
    parameterizedEdgeSplitRightWeight]

@[simp]
theorem parameterizedEdgeSplitRightSimplex_points_of_ne {n : ℕ}
    (simplex : Affine.Simplex ℝ (E n) n)
    (i j k : Fin (n + 1)) (t : ℝ) (ht : t < 1) (hki : k ≠ i) :
    (parameterizedEdgeSplitRightSimplex simplex i j t ht).points k =
      simplex.points k := by
  simp [parameterizedEdgeSplitRightSimplex,
    parameterizedEdgeSplitRightWeight, hki]

noncomputable def parameterizedEdgeSplitLeftWeights {n : ℕ}
    (i j : Fin (n + 1)) (t : ℝ)
    (weights : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  Function.update
    (Function.update weights i
      (weights i - (1 - t) / t * weights j))
    j (weights j / t)

noncomputable def parameterizedEdgeSplitRightWeights {n : ℕ}
    (i j : Fin (n + 1)) (t : ℝ)
    (weights : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  Function.update
    (Function.update weights i (weights i / (1 - t)))
    j (weights j - t / (1 - t) * weights i)

private theorem parameterized_sum_update_eq {n : ℕ}
    (weights : Fin (n + 1) → ℝ) (i : Fin (n + 1)) (value : ℝ) :
    ∑ k, Function.update weights i value k =
      (∑ k, weights k) - weights i + value := by
  rw [Finset.sum_update_of_mem (Finset.mem_univ i),
    Finset.sdiff_singleton_eq_erase]
  have hsum :=
    Finset.sum_erase_add Finset.univ weights (Finset.mem_univ i)
  linarith

theorem sum_parameterizedEdgeSplitLeftWeights {n : ℕ}
    (i j : Fin (n + 1)) (hij : i ≠ j) (t : ℝ) (ht : 0 < t)
    (weights : Fin (n + 1) → ℝ) :
    ∑ k, parameterizedEdgeSplitLeftWeights i j t weights k =
      ∑ k, weights k := by
  rw [parameterizedEdgeSplitLeftWeights,
    parameterized_sum_update_eq, parameterized_sum_update_eq]
  simp [Function.update, Ne.symm hij]
  field_simp [ht.ne']
  ring

theorem sum_parameterizedEdgeSplitRightWeights {n : ℕ}
    (i j : Fin (n + 1)) (hij : i ≠ j) (t : ℝ) (ht : t < 1)
    (weights : Fin (n + 1) → ℝ) :
    ∑ k, parameterizedEdgeSplitRightWeights i j t weights k =
      ∑ k, weights k := by
  rw [parameterizedEdgeSplitRightWeights,
    parameterized_sum_update_eq, parameterized_sum_update_eq]
  simp [Function.update, Ne.symm hij]
  have hcomplement : 1 - t ≠ 0 := sub_ne_zero.mpr ht.ne'
  field_simp [hcomplement]
  ring

private theorem parameterized_sum_eq_sum_erase_two_add {n : ℕ}
    {M : Type*} [AddCommMonoid M]
    (i j : Fin (n + 1)) (hij : i ≠ j) (function : Fin (n + 1) → M) :
    ∑ k, function k =
      ∑ k ∈ (Finset.univ.erase i).erase j, function k +
        function j + function i := by
  have hi :=
    Finset.sum_erase_add Finset.univ function (Finset.mem_univ i)
  have hjmem : j ∈ Finset.univ.erase i := by simp [Ne.symm hij]
  have hj :=
    Finset.sum_erase_add (Finset.univ.erase i) function hjmem
  calc
    ∑ k, function k =
        (∑ k ∈ Finset.univ.erase i, function k) + function i := hi.symm
    _ = ((∑ k ∈ (Finset.univ.erase i).erase j, function k) +
          function j) + function i := by rw [hj]
    _ = _ := rfl

private theorem parameterizedEdgeSplitLeftWeights_apply_left {n : ℕ}
    (i j : Fin (n + 1)) (hij : i ≠ j) (t : ℝ)
    (weights : Fin (n + 1) → ℝ) :
    parameterizedEdgeSplitLeftWeights i j t weights i =
      weights i - (1 - t) / t * weights j := by
  simp [parameterizedEdgeSplitLeftWeights, hij]

private theorem parameterizedEdgeSplitLeftWeights_apply_split {n : ℕ}
    (i j : Fin (n + 1)) (t : ℝ)
    (weights : Fin (n + 1) → ℝ) :
    parameterizedEdgeSplitLeftWeights i j t weights j = weights j / t := by
  simp [parameterizedEdgeSplitLeftWeights]

private theorem parameterizedEdgeSplitLeftWeights_apply_of_ne {n : ℕ}
    (i j k : Fin (n + 1)) (hki : k ≠ i) (hkj : k ≠ j) (t : ℝ)
    (weights : Fin (n + 1) → ℝ) :
    parameterizedEdgeSplitLeftWeights i j t weights k = weights k := by
  simp [parameterizedEdgeSplitLeftWeights, hki, hkj]

private theorem parameterizedEdgeSplitRightWeights_apply_split {n : ℕ}
    (i j : Fin (n + 1)) (hij : i ≠ j) (t : ℝ)
    (weights : Fin (n + 1) → ℝ) :
    parameterizedEdgeSplitRightWeights i j t weights i =
      weights i / (1 - t) := by
  simp [parameterizedEdgeSplitRightWeights, hij]

private theorem parameterizedEdgeSplitRightWeights_apply_right {n : ℕ}
    (i j : Fin (n + 1)) (t : ℝ)
    (weights : Fin (n + 1) → ℝ) :
    parameterizedEdgeSplitRightWeights i j t weights j =
      weights j - t / (1 - t) * weights i := by
  simp [parameterizedEdgeSplitRightWeights]

private theorem parameterizedEdgeSplitRightWeights_apply_of_ne {n : ℕ}
    (i j k : Fin (n + 1)) (hki : k ≠ i) (hkj : k ≠ j) (t : ℝ)
    (weights : Fin (n + 1) → ℝ) :
    parameterizedEdgeSplitRightWeights i j t weights k = weights k := by
  simp [parameterizedEdgeSplitRightWeights, hki, hkj]

private theorem parameterizedEdgeSplitLeft_affineCombination {n : ℕ}
    (simplex : Affine.Simplex ℝ (E n) n)
    (i j : Fin (n + 1)) (hij : i ≠ j)
    (t : ℝ) (ht : 0 < t) (weights : Fin (n + 1) → ℝ)
    (hweights : ∑ k, weights k = 1) :
    Finset.univ.affineCombination ℝ
        (parameterizedEdgeSplitLeftSimplex simplex i j t ht).points
        (parameterizedEdgeSplitLeftWeights i j t weights) =
      Finset.univ.affineCombination ℝ simplex.points weights := by
  have hsum :
      ∑ k, parameterizedEdgeSplitLeftWeights i j t weights k = 1 := by
    rw [sum_parameterizedEdgeSplitLeftWeights i j hij t ht weights,
      hweights]
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hsum,
    Finset.affineCombination_eq_linear_combination _ _ _ hweights,
    parameterized_sum_eq_sum_erase_two_add i j hij,
    parameterized_sum_eq_sum_erase_two_add i j hij]
  have hrest :
      (∑ k ∈ (Finset.univ.erase i).erase j,
        parameterizedEdgeSplitLeftWeights i j t weights k •
          (parameterizedEdgeSplitLeftSimplex simplex i j t ht).points k) =
      ∑ k ∈ (Finset.univ.erase i).erase j,
        weights k • simplex.points k := by
    apply Finset.sum_congr rfl
    intro k hk
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    have hki : k ≠ i :=
      (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    rw [parameterizedEdgeSplitLeftWeights_apply_of_ne
      i j k hki hkj t weights,
      parameterizedEdgeSplitLeftSimplex_points_of_ne
        simplex i j k t ht hkj]
  rw [hrest,
    parameterizedEdgeSplitLeftWeights_apply_split,
    parameterizedEdgeSplitLeftSimplex_points_split,
    parameterizedEdgeSplitLeftWeights_apply_left i j hij,
    parameterizedEdgeSplitLeftSimplex_points_of_ne
      simplex i j i t ht hij,
    AffineMap.lineMap_apply_module']
  simp only [div_eq_mul_inv, smul_add, smul_sub, smul_smul]
  simp only [mul_assoc, inv_mul_cancel₀ ht.ne', mul_one]
  match_scalars <;> field_simp [ht.ne']
  all_goals ring

private theorem parameterizedEdgeSplitRight_affineCombination {n : ℕ}
    (simplex : Affine.Simplex ℝ (E n) n)
    (i j : Fin (n + 1)) (hij : i ≠ j)
    (t : ℝ) (ht : t < 1) (weights : Fin (n + 1) → ℝ)
    (hweights : ∑ k, weights k = 1) :
    Finset.univ.affineCombination ℝ
        (parameterizedEdgeSplitRightSimplex simplex i j t ht).points
        (parameterizedEdgeSplitRightWeights i j t weights) =
      Finset.univ.affineCombination ℝ simplex.points weights := by
  have hsum :
      ∑ k, parameterizedEdgeSplitRightWeights i j t weights k = 1 := by
    rw [sum_parameterizedEdgeSplitRightWeights i j hij t ht weights,
      hweights]
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hsum,
    Finset.affineCombination_eq_linear_combination _ _ _ hweights,
    parameterized_sum_eq_sum_erase_two_add i j hij,
    parameterized_sum_eq_sum_erase_two_add i j hij]
  have hrest :
      (∑ k ∈ (Finset.univ.erase i).erase j,
        parameterizedEdgeSplitRightWeights i j t weights k •
          (parameterizedEdgeSplitRightSimplex simplex i j t ht).points k) =
      ∑ k ∈ (Finset.univ.erase i).erase j,
        weights k • simplex.points k := by
    apply Finset.sum_congr rfl
    intro k hk
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    have hki : k ≠ i :=
      (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    rw [parameterizedEdgeSplitRightWeights_apply_of_ne
      i j k hki hkj t weights,
      parameterizedEdgeSplitRightSimplex_points_of_ne
        simplex i j k t ht hki]
  rw [hrest,
    parameterizedEdgeSplitRightWeights_apply_right,
    parameterizedEdgeSplitRightSimplex_points_of_ne
      simplex i j j t ht (Ne.symm hij),
    parameterizedEdgeSplitRightWeights_apply_split i j hij,
    parameterizedEdgeSplitRightSimplex_points_split_from_right,
    AffineMap.lineMap_apply_module']
  have hcomplement : 1 - t ≠ 0 := sub_ne_zero.mpr ht.ne'
  simp only [div_eq_mul_inv, smul_add, smul_sub, smul_smul]
  simp only [mul_assoc, inv_mul_cancel₀ hcomplement, mul_one]
  match_scalars <;> field_simp [hcomplement]
  all_goals ring

private theorem parameterized_weights_mem_Icc_of_sum_one_of_nonnegative
    {n : ℕ} (weights : Fin (n + 1) → ℝ)
    (hsum : ∑ index, weights index = 1)
    (hnonnegative : ∀ index, 0 ≤ weights index) :
    ∀ index, weights index ∈ Set.Icc (0 : ℝ) 1 := by
  intro index
  refine ⟨hnonnegative index, ?_⟩
  calc
    weights index ≤ ∑ other, weights other :=
      Finset.single_le_sum
        (fun other _ => hnonnegative other) (Finset.mem_univ index)
    _ = 1 := hsum

private theorem parameterizedEdgeSplitLeftWeights_mem_Icc {n : ℕ}
    (i j : Fin (n + 1)) (hij : i ≠ j)
    (t : ℝ) (ht : 0 < t) (weights : Fin (n + 1) → ℝ)
    (hweights : ∑ index, weights index = 1)
    (hweightsIcc : ∀ index, weights index ∈ Set.Icc (0 : ℝ) 1)
    (hside : (1 - t) * weights j ≤ t * weights i) :
    ∀ index,
      parameterizedEdgeSplitLeftWeights i j t weights index ∈
        Set.Icc (0 : ℝ) 1 := by
  apply parameterized_weights_mem_Icc_of_sum_one_of_nonnegative
  · rw [sum_parameterizedEdgeSplitLeftWeights i j hij t ht weights,
      hweights]
  · intro index
    by_cases hindexi : index = i
    · subst index
      rw [parameterizedEdgeSplitLeftWeights_apply_left i j hij]
      have hquotient :
          (1 - t) / t * weights j ≤ weights i := by
        rw [div_mul_eq_mul_div]
        exact (div_le_iff₀ ht).2 (by simpa [mul_comm] using hside)
      linarith
    · by_cases hindexj : index = j
      · subst index
        rw [parameterizedEdgeSplitLeftWeights_apply_split]
        exact div_nonneg (hweightsIcc j).1 ht.le
      · rw [parameterizedEdgeSplitLeftWeights_apply_of_ne
          i j index hindexi hindexj]
        exact (hweightsIcc index).1

private theorem parameterizedEdgeSplitRightWeights_mem_Icc {n : ℕ}
    (i j : Fin (n + 1)) (hij : i ≠ j)
    (t : ℝ) (ht : t < 1) (weights : Fin (n + 1) → ℝ)
    (hweights : ∑ index, weights index = 1)
    (hweightsIcc : ∀ index, weights index ∈ Set.Icc (0 : ℝ) 1)
    (hside : t * weights i ≤ (1 - t) * weights j) :
    ∀ index,
      parameterizedEdgeSplitRightWeights i j t weights index ∈
        Set.Icc (0 : ℝ) 1 := by
  have hcomplement : 0 < 1 - t := sub_pos.mpr ht
  apply parameterized_weights_mem_Icc_of_sum_one_of_nonnegative
  · rw [sum_parameterizedEdgeSplitRightWeights i j hij t ht weights,
      hweights]
  · intro index
    by_cases hindexi : index = i
    · subst index
      rw [parameterizedEdgeSplitRightWeights_apply_split i j hij]
      exact div_nonneg (hweightsIcc i).1 hcomplement.le
    · by_cases hindexj : index = j
      · subst index
        rw [parameterizedEdgeSplitRightWeights_apply_right]
        have hquotient :
            t / (1 - t) * weights i ≤ weights j := by
          rw [div_mul_eq_mul_div]
          exact (div_le_iff₀ hcomplement).2
            (by simpa [mul_comm] using hside)
        linarith
      · rw [parameterizedEdgeSplitRightWeights_apply_of_ne
          i j index hindexi hindexj]
        exact (hweightsIcc index).1

private theorem parameterizedEdgeSplitPoint_mem_closedInterior {n : ℕ}
    (simplex : Affine.Simplex ℝ (E n) n)
    (i j : Fin (n + 1)) (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    AffineMap.lineMap (simplex.points i) (simplex.points j) t ∈
      simplex.closedInterior := by
  have hconvex : Convex ℝ simplex.closedInterior := by
    rw [← simplex.convexHull_eq_closedInterior]
    exact convex_convexHull ℝ _
  exact hconvex.lineMap_mem
    (simplex.point_mem_closedInterior i)
    (simplex.point_mem_closedInterior j)
    ⟨ht0.le, ht1.le⟩

theorem parameterizedEdgeSplit_closedInterior_union {n : ℕ}
    (simplex : Affine.Simplex ℝ (E n) n)
    (i j : Fin (n + 1)) (hij : i ≠ j)
    (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    simplex.closedInterior =
      (parameterizedEdgeSplitLeftSimplex simplex i j t ht0).closedInterior ∪
        (parameterizedEdgeSplitRightSimplex simplex i j t ht1).closedInterior := by
  apply Set.Subset.antisymm
  · rintro point ⟨weights, hweights, hweightsIcc, rfl⟩
    rcases le_total ((1 - t) * weights j) (t * weights i) with
      hleft | hright
    · left
      refine
        ⟨parameterizedEdgeSplitLeftWeights i j t weights, ?_, ?_, ?_⟩
      · rw [sum_parameterizedEdgeSplitLeftWeights
          i j hij t ht0 weights, hweights]
      · exact parameterizedEdgeSplitLeftWeights_mem_Icc
          i j hij t ht0 weights hweights hweightsIcc hleft
      · exact parameterizedEdgeSplitLeft_affineCombination
          simplex i j hij t ht0 weights hweights
    · right
      refine
        ⟨parameterizedEdgeSplitRightWeights i j t weights, ?_, ?_, ?_⟩
      · rw [sum_parameterizedEdgeSplitRightWeights
          i j hij t ht1 weights, hweights]
      · exact parameterizedEdgeSplitRightWeights_mem_Icc
          i j hij t ht1 weights hweights hweightsIcc hright
      · exact parameterizedEdgeSplitRight_affineCombination
          simplex i j hij t ht1 weights hweights
  · rintro point (hpoint | hpoint)
    · rw [← (parameterizedEdgeSplitLeftSimplex
        simplex i j t ht0).convexHull_eq_closedInterior] at hpoint
      rw [← simplex.convexHull_eq_closedInterior]
      apply (convexHull_min ?_ (convex_convexHull ℝ _)) hpoint
      rintro vertex ⟨index, rfl⟩
      by_cases hindex : index = j
      · subst index
        rw [parameterizedEdgeSplitLeftSimplex_points_split]
        simpa only [simplex.convexHull_eq_closedInterior] using
          parameterizedEdgeSplitPoint_mem_closedInterior
            simplex i j t ht0 ht1
      · rw [parameterizedEdgeSplitLeftSimplex_points_of_ne
          simplex i j index t ht0 hindex]
        simpa only [simplex.convexHull_eq_closedInterior] using
          simplex.point_mem_closedInterior index
    · rw [← (parameterizedEdgeSplitRightSimplex
        simplex i j t ht1).convexHull_eq_closedInterior] at hpoint
      rw [← simplex.convexHull_eq_closedInterior]
      apply (convexHull_min ?_ (convex_convexHull ℝ _)) hpoint
      rintro vertex ⟨index, rfl⟩
      by_cases hindex : index = i
      · subst index
        rw [parameterizedEdgeSplitRightSimplex_points_split]
        simpa only [simplex.convexHull_eq_closedInterior] using
          parameterizedEdgeSplitPoint_mem_closedInterior
            simplex i j t ht0 ht1
      · rw [parameterizedEdgeSplitRightSimplex_points_of_ne
          simplex i j index t ht1 hindex]
        simpa only [simplex.convexHull_eq_closedInterior] using
          simplex.point_mem_closedInterior index

noncomputable def parameterizedEdgeSplitLeftBody {n : ℕ}
    (simplex : Affine.Simplex ℝ (E n) n)
    (i j : Fin (n + 1)) (t : ℝ) (ht : 0 < t) :
    ConvexBody (E n) :=
  simplexBody (parameterizedEdgeSplitLeftSimplex simplex i j t ht)

noncomputable def parameterizedEdgeSplitRightBody {n : ℕ}
    (simplex : Affine.Simplex ℝ (E n) n)
    (i j : Fin (n + 1)) (t : ℝ) (ht : t < 1) :
    ConvexBody (E n) :=
  simplexBody (parameterizedEdgeSplitRightSimplex simplex i j t ht)

theorem parameterizedEdgeSplit_body_union {n : ℕ}
    (simplex : Affine.Simplex ℝ (E n) n)
    (i j : Fin (n + 1)) (hij : i ≠ j)
    (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    (simplexBody simplex : Set (E n)) =
      (parameterizedEdgeSplitLeftBody simplex i j t ht0 : Set (E n)) ∪
        (parameterizedEdgeSplitRightBody simplex i j t ht1 : Set (E n)) :=
  parameterizedEdgeSplit_closedInterior_union
    simplex i j hij t ht0 ht1

noncomputable def parameterizedEdgeSplitCoordinate {n : ℕ}
    (simplex : Affine.Simplex ℝ (E n) n)
    (i j : Fin (n + 1)) (t : ℝ) : E n →ᵃ[ℝ] ℝ :=
  t • (simplexAffineBasis simplex).coord i -
    (1 - t) • (simplexAffineBasis simplex).coord j

@[simp]
theorem parameterizedEdgeSplitCoordinate_apply {n : ℕ}
    (simplex : Affine.Simplex ℝ (E n) n)
    (i j : Fin (n + 1)) (t : ℝ) (point : E n) :
    parameterizedEdgeSplitCoordinate simplex i j t point =
      t * (simplexAffineBasis simplex).coord i point -
        (1 - t) * (simplexAffineBasis simplex).coord j point :=
  rfl

private theorem parameterizedEdgeSplitCoordinate_left_point_left {n : ℕ}
    (simplex : Affine.Simplex ℝ (E n) n)
    (i j : Fin (n + 1)) (hij : i ≠ j)
    (t : ℝ) (ht : 0 < t) :
    parameterizedEdgeSplitCoordinate simplex i j t
        ((parameterizedEdgeSplitLeftSimplex simplex i j t ht).points i) =
      t := by
  rw [parameterizedEdgeSplitLeftSimplex_points_of_ne
      simplex i j i t ht hij,
    parameterizedEdgeSplitCoordinate_apply]
  change t * (simplexAffineBasis simplex).coord i
      (simplexAffineBasis simplex i) -
    (1 - t) * (simplexAffineBasis simplex).coord j
      (simplexAffineBasis simplex i) = t
  rw [(simplexAffineBasis simplex).coord_apply_eq,
    (simplexAffineBasis simplex).coord_apply_ne (Ne.symm hij)]
  ring

private theorem parameterizedEdgeSplitCoordinate_left_point_split {n : ℕ}
    (simplex : Affine.Simplex ℝ (E n) n)
    (i j : Fin (n + 1)) (hij : i ≠ j)
    (t : ℝ) (ht : 0 < t) :
    parameterizedEdgeSplitCoordinate simplex i j t
        ((parameterizedEdgeSplitLeftSimplex simplex i j t ht).points j) =
      0 := by
  rw [parameterizedEdgeSplitLeftSimplex_points_split,
    parameterizedEdgeSplitCoordinate_apply,
    AffineMap.apply_lineMap,
    AffineMap.apply_lineMap]
  change t * AffineMap.lineMap
      ((simplexAffineBasis simplex).coord i (simplexAffineBasis simplex i))
      ((simplexAffineBasis simplex).coord i (simplexAffineBasis simplex j)) t -
    (1 - t) * AffineMap.lineMap
      ((simplexAffineBasis simplex).coord j (simplexAffineBasis simplex i))
      ((simplexAffineBasis simplex).coord j (simplexAffineBasis simplex j)) t = 0
  rw [(simplexAffineBasis simplex).coord_apply_eq,
    (simplexAffineBasis simplex).coord_apply_ne hij,
    (simplexAffineBasis simplex).coord_apply_ne (Ne.symm hij),
    (simplexAffineBasis simplex).coord_apply_eq]
  simp [AffineMap.lineMap_apply]
  ring

private theorem parameterizedEdgeSplitCoordinate_left_point_other {n : ℕ}
    (simplex : Affine.Simplex ℝ (E n) n)
    (i j k : Fin (n + 1)) (hki : k ≠ i) (hkj : k ≠ j)
    (t : ℝ) (ht : 0 < t) :
    parameterizedEdgeSplitCoordinate simplex i j t
        ((parameterizedEdgeSplitLeftSimplex simplex i j t ht).points k) =
      0 := by
  rw [parameterizedEdgeSplitLeftSimplex_points_of_ne
      simplex i j k t ht hkj,
    parameterizedEdgeSplitCoordinate_apply]
  change t * (simplexAffineBasis simplex).coord i
      (simplexAffineBasis simplex k) -
    (1 - t) * (simplexAffineBasis simplex).coord j
      (simplexAffineBasis simplex k) = 0
  rw [(simplexAffineBasis simplex).coord_apply_ne (Ne.symm hki),
    (simplexAffineBasis simplex).coord_apply_ne (Ne.symm hkj)]
  ring

private theorem parameterizedEdgeSplitCoordinate_right_point_split {n : ℕ}
    (simplex : Affine.Simplex ℝ (E n) n)
    (i j : Fin (n + 1)) (hij : i ≠ j)
    (t : ℝ) (ht : t < 1) :
    parameterizedEdgeSplitCoordinate simplex i j t
        ((parameterizedEdgeSplitRightSimplex simplex i j t ht).points i) =
      0 := by
  rw [parameterizedEdgeSplitRightSimplex_points_split,
    parameterizedEdgeSplitCoordinate_apply,
    AffineMap.apply_lineMap,
    AffineMap.apply_lineMap]
  change t * AffineMap.lineMap
      ((simplexAffineBasis simplex).coord i (simplexAffineBasis simplex i))
      ((simplexAffineBasis simplex).coord i (simplexAffineBasis simplex j)) t -
    (1 - t) * AffineMap.lineMap
      ((simplexAffineBasis simplex).coord j (simplexAffineBasis simplex i))
      ((simplexAffineBasis simplex).coord j (simplexAffineBasis simplex j)) t = 0
  rw [(simplexAffineBasis simplex).coord_apply_eq,
    (simplexAffineBasis simplex).coord_apply_ne hij,
    (simplexAffineBasis simplex).coord_apply_ne (Ne.symm hij),
    (simplexAffineBasis simplex).coord_apply_eq]
  simp [AffineMap.lineMap_apply]
  ring

private theorem parameterizedEdgeSplitCoordinate_right_point_right {n : ℕ}
    (simplex : Affine.Simplex ℝ (E n) n)
    (i j : Fin (n + 1)) (hij : i ≠ j)
    (t : ℝ) (ht : t < 1) :
    parameterizedEdgeSplitCoordinate simplex i j t
        ((parameterizedEdgeSplitRightSimplex simplex i j t ht).points j) =
      -(1 - t) := by
  rw [parameterizedEdgeSplitRightSimplex_points_of_ne
      simplex i j j t ht (Ne.symm hij),
    parameterizedEdgeSplitCoordinate_apply]
  change t * (simplexAffineBasis simplex).coord i
      (simplexAffineBasis simplex j) -
    (1 - t) * (simplexAffineBasis simplex).coord j
      (simplexAffineBasis simplex j) = -(1 - t)
  rw [(simplexAffineBasis simplex).coord_apply_ne hij,
    (simplexAffineBasis simplex).coord_apply_eq]
  ring

private theorem parameterizedEdgeSplitCoordinate_right_point_other {n : ℕ}
    (simplex : Affine.Simplex ℝ (E n) n)
    (i j k : Fin (n + 1)) (hki : k ≠ i) (hkj : k ≠ j)
    (t : ℝ) (ht : t < 1) :
    parameterizedEdgeSplitCoordinate simplex i j t
        ((parameterizedEdgeSplitRightSimplex simplex i j t ht).points k) =
      0 := by
  rw [parameterizedEdgeSplitRightSimplex_points_of_ne
      simplex i j k t ht hki,
    parameterizedEdgeSplitCoordinate_apply]
  change t * (simplexAffineBasis simplex).coord i
      (simplexAffineBasis simplex k) -
    (1 - t) * (simplexAffineBasis simplex).coord j
      (simplexAffineBasis simplex k) = 0
  rw [(simplexAffineBasis simplex).coord_apply_ne (Ne.symm hki),
    (simplexAffineBasis simplex).coord_apply_ne (Ne.symm hkj)]
  ring

private theorem parameterizedEdgeSplitLeft_coordinate_nonnegative {n : ℕ}
    (simplex : Affine.Simplex ℝ (E n) n)
    (i j : Fin (n + 1)) (hij : i ≠ j)
    (t : ℝ) (ht : 0 < t)
    {point : E n}
    (hpoint :
      point ∈ (parameterizedEdgeSplitLeftSimplex simplex i j t ht).closedInterior) :
    0 ≤ parameterizedEdgeSplitCoordinate simplex i j t point := by
  rcases hpoint with ⟨weights, hweights, hweightsIcc, rfl⟩
  rw [Finset.map_affineCombination Finset.univ _ _ hweights
      (parameterizedEdgeSplitCoordinate simplex i j t),
    Finset.affineCombination_eq_linear_combination _ _ _ hweights]
  simp only [smul_eq_mul, Function.comp_apply]
  rw [parameterized_sum_eq_sum_erase_two_add i j hij]
  have hrest :
      ∑ k ∈ (Finset.univ.erase i).erase j,
        weights k *
          parameterizedEdgeSplitCoordinate simplex i j t
            ((parameterizedEdgeSplitLeftSimplex simplex i j t ht).points k) =
        0 := by
    apply Finset.sum_eq_zero
    intro k hk
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    have hki : k ≠ i :=
      (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    rw [parameterizedEdgeSplitCoordinate_left_point_other
      simplex i j k hki hkj t ht, mul_zero]
  rw [hrest, zero_add,
    parameterizedEdgeSplitCoordinate_left_point_split
      simplex i j hij t ht,
    parameterizedEdgeSplitCoordinate_left_point_left
      simplex i j hij t ht,
    mul_zero, zero_add]
  exact mul_nonneg (hweightsIcc i).1 ht.le

private theorem parameterizedEdgeSplitRight_coordinate_nonpositive {n : ℕ}
    (simplex : Affine.Simplex ℝ (E n) n)
    (i j : Fin (n + 1)) (hij : i ≠ j)
    (t : ℝ) (ht : t < 1)
    {point : E n}
    (hpoint :
      point ∈ (parameterizedEdgeSplitRightSimplex simplex i j t ht).closedInterior) :
    parameterizedEdgeSplitCoordinate simplex i j t point ≤ 0 := by
  rcases hpoint with ⟨weights, hweights, hweightsIcc, rfl⟩
  rw [Finset.map_affineCombination Finset.univ _ _ hweights
      (parameterizedEdgeSplitCoordinate simplex i j t),
    Finset.affineCombination_eq_linear_combination _ _ _ hweights]
  simp only [smul_eq_mul, Function.comp_apply]
  rw [parameterized_sum_eq_sum_erase_two_add i j hij]
  have hrest :
      ∑ k ∈ (Finset.univ.erase i).erase j,
        weights k *
          parameterizedEdgeSplitCoordinate simplex i j t
            ((parameterizedEdgeSplitRightSimplex simplex i j t ht).points k) =
        0 := by
    apply Finset.sum_eq_zero
    intro k hk
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    have hki : k ≠ i :=
      (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    rw [parameterizedEdgeSplitCoordinate_right_point_other
      simplex i j k hki hkj t ht, mul_zero]
  rw [hrest, zero_add,
    parameterizedEdgeSplitCoordinate_right_point_right
      simplex i j hij t ht,
    parameterizedEdgeSplitCoordinate_right_point_split
      simplex i j hij t ht,
    mul_zero, add_zero]
  exact mul_nonpos_of_nonneg_of_nonpos
    (hweightsIcc j).1 (neg_nonpos.mpr (sub_nonneg.mpr ht.le))

noncomputable def parameterizedEdgeSplitHyperplane {n : ℕ}
    (simplex : Affine.Simplex ℝ (E n) n)
    (i j : Fin (n + 1)) (t : ℝ) : AffineSubspace ℝ (E n) :=
  AffineSubspace.comap (parameterizedEdgeSplitCoordinate simplex i j t)
    (AffineSubspace.mk' 0 (⊥ : Submodule ℝ ℝ))

@[simp]
theorem mem_parameterizedEdgeSplitHyperplane_iff {n : ℕ}
    (simplex : Affine.Simplex ℝ (E n) n)
    (i j : Fin (n + 1)) (t : ℝ) (point : E n) :
    point ∈ parameterizedEdgeSplitHyperplane simplex i j t ↔
      parameterizedEdgeSplitCoordinate simplex i j t point = 0 := by
  simp [parameterizedEdgeSplitHyperplane, AffineSubspace.mem_comap,
    AffineSubspace.mem_mk']

theorem parameterizedEdgeSplitHyperplane_ne_top {n : ℕ}
    (simplex : Affine.Simplex ℝ (E n) n)
    (i j : Fin (n + 1)) (hij : i ≠ j)
    (t : ℝ) (ht : 0 < t) :
    parameterizedEdgeSplitHyperplane simplex i j t ≠ ⊤ := by
  have hcoordinate :
      parameterizedEdgeSplitCoordinate simplex i j t (simplex.points i) = t := by
    rw [parameterizedEdgeSplitCoordinate_apply]
    change t * (simplexAffineBasis simplex).coord i
        (simplexAffineBasis simplex i) -
      (1 - t) * (simplexAffineBasis simplex).coord j
        (simplexAffineBasis simplex i) = t
    rw [(simplexAffineBasis simplex).coord_apply_eq,
      (simplexAffineBasis simplex).coord_apply_ne (Ne.symm hij)]
    ring
  have hnot :
      simplex.points i ∉ parameterizedEdgeSplitHyperplane simplex i j t := by
    rw [mem_parameterizedEdgeSplitHyperplane_iff, hcoordinate]
    exact ht.ne'
  intro htop
  apply hnot
  rw [htop]
  exact AffineSubspace.mem_top ℝ _ _

noncomputable def parameterizedEdgeSplitInterfaceBody {n : ℕ}
    (simplex : Affine.Simplex ℝ (E n) n)
    (i j : Fin (n + 1)) (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    ConvexBody (E n) where
  carrier :=
    (parameterizedEdgeSplitLeftSimplex simplex i j t ht0).closedInterior ∩
      (parameterizedEdgeSplitRightSimplex simplex i j t ht1).closedInterior
  convex' := by
    have hleft :
        Convex ℝ
          (parameterizedEdgeSplitLeftSimplex simplex i j t ht0).closedInterior := by
      rw [← (parameterizedEdgeSplitLeftSimplex
        simplex i j t ht0).convexHull_eq_closedInterior]
      exact convex_convexHull ℝ _
    have hright :
        Convex ℝ
          (parameterizedEdgeSplitRightSimplex simplex i j t ht1).closedInterior := by
      rw [← (parameterizedEdgeSplitRightSimplex
        simplex i j t ht1).convexHull_eq_closedInterior]
      exact convex_convexHull ℝ _
    exact hleft.inter hright
  isCompact' :=
    (parameterizedEdgeSplitLeftSimplex
      simplex i j t ht0).isCompact_closedInterior.inter
      (parameterizedEdgeSplitRightSimplex
        simplex i j t ht1).isCompact_closedInterior
  nonempty' := by
    refine ⟨AffineMap.lineMap (simplex.points i) (simplex.points j) t, ?_, ?_⟩
    · rw [← parameterizedEdgeSplitLeftSimplex_points_split
        simplex i j t ht0]
      exact (parameterizedEdgeSplitLeftSimplex
        simplex i j t ht0).point_mem_closedInterior j
    · rw [← parameterizedEdgeSplitRightSimplex_points_split
        simplex i j t ht1]
      exact (parameterizedEdgeSplitRightSimplex
        simplex i j t ht1).point_mem_closedInterior i

@[simp]
theorem coe_parameterizedEdgeSplitLeftBody {n : ℕ}
    (simplex : Affine.Simplex ℝ (E n) n)
    (i j : Fin (n + 1)) (t : ℝ) (ht : 0 < t) :
    (parameterizedEdgeSplitLeftBody simplex i j t ht : Set (E n)) =
      (parameterizedEdgeSplitLeftSimplex simplex i j t ht).closedInterior :=
  rfl

@[simp]
theorem coe_parameterizedEdgeSplitRightBody {n : ℕ}
    (simplex : Affine.Simplex ℝ (E n) n)
    (i j : Fin (n + 1)) (t : ℝ) (ht : t < 1) :
    (parameterizedEdgeSplitRightBody simplex i j t ht : Set (E n)) =
      (parameterizedEdgeSplitRightSimplex simplex i j t ht).closedInterior :=
  rfl

@[simp]
theorem coe_parameterizedEdgeSplitInterfaceBody {n : ℕ}
    (simplex : Affine.Simplex ℝ (E n) n)
    (i j : Fin (n + 1)) (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    (parameterizedEdgeSplitInterfaceBody simplex i j t ht0 ht1 : Set (E n)) =
      (parameterizedEdgeSplitLeftBody simplex i j t ht0 : Set (E n)) ∩
        (parameterizedEdgeSplitRightBody simplex i j t ht1 : Set (E n)) :=
  rfl

theorem parameterizedEdgeSplitInterface_affineSpan_ne_top {n : ℕ}
    (simplex : Affine.Simplex ℝ (E n) n)
    (i j : Fin (n + 1)) (hij : i ≠ j)
    (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    affineSpan ℝ
        (parameterizedEdgeSplitInterfaceBody simplex i j t ht0 ht1 : Set (E n)) ≠
      ⊤ := by
  have hsubset :
      (parameterizedEdgeSplitInterfaceBody
        simplex i j t ht0 ht1 : Set (E n)) ⊆
        parameterizedEdgeSplitHyperplane simplex i j t := by
    intro point hpoint
    apply (mem_parameterizedEdgeSplitHyperplane_iff
      simplex i j t point).2
    exact le_antisymm
      (parameterizedEdgeSplitRight_coordinate_nonpositive
        simplex i j hij t ht1 hpoint.2)
      (parameterizedEdgeSplitLeft_coordinate_nonnegative
        simplex i j hij t ht0 hpoint.1)
  have hle :
      affineSpan ℝ
          (parameterizedEdgeSplitInterfaceBody
            simplex i j t ht0 ht1 : Set (E n)) ≤
        parameterizedEdgeSplitHyperplane simplex i j t :=
    affineSpan_le.mpr hsubset
  intro htop
  apply parameterizedEdgeSplitHyperplane_ne_top simplex i j hij t ht0
  apply top_unique
  rw [← htop]
  exact hle

theorem parameterizedEdgeSplit_body_inter {n : ℕ}
    (simplex : Affine.Simplex ℝ (E n) n)
    (i j : Fin (n + 1)) (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    (parameterizedEdgeSplitInterfaceBody
        simplex i j t ht0 ht1 : Set (E n)) =
      (parameterizedEdgeSplitLeftBody simplex i j t ht0 : Set (E n)) ∩
        (parameterizedEdgeSplitRightBody simplex i j t ht1 : Set (E n)) :=
  rfl

noncomputable def parameterizedEdgeSplitTree {n : ℕ}
    (simplex : Affine.Simplex ℝ (E n) n)
    (i j : Fin (n + 1)) (hij : i ≠ j)
    (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    ConvexCutTree (simplexBody simplex) :=
  .split (simplexBody simplex)
    (parameterizedEdgeSplitInterfaceBody simplex i j t ht0 ht1)
    (parameterizedEdgeSplitLeftBody simplex i j t ht0)
    (parameterizedEdgeSplitRightBody simplex i j t ht1)
    (parameterizedEdgeSplit_body_union simplex i j hij t ht0 ht1)
    (parameterizedEdgeSplit_body_inter simplex i j t ht0 ht1)
    (parameterizedEdgeSplitInterface_affineSpan_ne_top
      simplex i j hij t ht0 ht1)
    (.leaf (parameterizedEdgeSplitLeftBody simplex i j t ht0))
    (.leaf (parameterizedEdgeSplitRightBody simplex i j t ht1))

theorem simpleValuation_parameterizedEdgeSplit {n : ℕ}
    (f : valuations n)
    (hsimple : IsSimpleValuation (f : ConvexBody (E n) → ℝ))
    (simplex : Affine.Simplex ℝ (E n) n)
    (i j : Fin (n + 1)) (hij : i ≠ j)
    (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    (f : ConvexBody (E n) → ℝ) (simplexBody simplex) =
      (f : ConvexBody (E n) → ℝ)
          (parameterizedEdgeSplitLeftBody simplex i j t ht0) +
        (f : ConvexBody (E n) → ℝ)
          (parameterizedEdgeSplitRightBody simplex i j t ht1) := by
  simpa [parameterizedEdgeSplitTree] using
    (parameterizedEdgeSplitTree
      simplex i j hij t ht0 ht1).simpleValuation_eq_sum f hsimple

end Submission
