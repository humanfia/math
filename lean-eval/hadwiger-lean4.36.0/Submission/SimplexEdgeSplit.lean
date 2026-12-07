import Submission.SimplexDissection

open LeanEval.ConvexGeometry
open scoped Classical RealInnerProductSpace

namespace Submission

noncomputable def halfUnit : ℝˣ := Units.mk0 (1 / 2 : ℝ) (by norm_num)

@[simp] theorem coe_halfUnit : (halfUnit : ℝ) = 1 / 2 := rfl

noncomputable def edgeSplitWeight {n : ℕ} (j k : Fin (n + 1)) : ℝˣ :=
  if k = j then halfUnit else 1

@[simp] theorem edgeSplitWeight_self {n : ℕ} (j : Fin (n + 1)) :
    (edgeSplitWeight j j : ℝ) = 1 / 2 := by simp [edgeSplitWeight]

@[simp] theorem edgeSplitWeight_of_ne {n : ℕ} {j k : Fin (n + 1)} (h : k ≠ j) :
    (edgeSplitWeight j k : ℝ) = 1 := by simp [edgeSplitWeight, h]

noncomputable def edgeSplitLeftSimplex {n : ℕ} (s : Affine.Simplex ℝ (E n) n)
    (i j : Fin (n + 1)) : Affine.Simplex ℝ (E n) n where
  points k := AffineMap.lineMap (s.points i) (s.points k) (edgeSplitWeight j k : ℝ)
  independent := s.independent.units_lineMap i (edgeSplitWeight j)

noncomputable def edgeSplitRightSimplex {n : ℕ} (s : Affine.Simplex ℝ (E n) n)
    (i j : Fin (n + 1)) : Affine.Simplex ℝ (E n) n where
  points k := AffineMap.lineMap (s.points j) (s.points k) (edgeSplitWeight i k : ℝ)
  independent := s.independent.units_lineMap j (edgeSplitWeight i)

@[simp] theorem edgeSplitLeftSimplex_points_split {n : ℕ}
    (s : Affine.Simplex ℝ (E n) n) (i j : Fin (n + 1)) :
    (edgeSplitLeftSimplex s i j).points j = midpoint ℝ (s.points i) (s.points j) := by
  simpa [edgeSplitLeftSimplex] using lineMap_inv_two (s.points i) (s.points j)

@[simp] theorem edgeSplitLeftSimplex_points_of_ne {n : ℕ}
    (s : Affine.Simplex ℝ (E n) n) (i j k : Fin (n + 1)) (hkj : k ≠ j) :
    (edgeSplitLeftSimplex s i j).points k = s.points k := by
  simp [edgeSplitLeftSimplex, hkj]

@[simp] theorem edgeSplitRightSimplex_points_split {n : ℕ}
    (s : Affine.Simplex ℝ (E n) n) (i j : Fin (n + 1)) :
    (edgeSplitRightSimplex s i j).points i = midpoint ℝ (s.points i) (s.points j) := by
  rw [show (edgeSplitRightSimplex s i j).points i =
    midpoint ℝ (s.points j) (s.points i) by
      simpa [edgeSplitRightSimplex] using lineMap_inv_two (s.points j) (s.points i)]
  exact midpoint_comm (R := ℝ) _ _

@[simp] theorem edgeSplitRightSimplex_points_of_ne {n : ℕ}
    (s : Affine.Simplex ℝ (E n) n) (i j k : Fin (n + 1)) (hki : k ≠ i) :
    (edgeSplitRightSimplex s i j).points k = s.points k := by
  simp [edgeSplitRightSimplex, hki]


noncomputable def edgeSplitLeftWeights {n : ℕ} (i j : Fin (n + 1))
    (w : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  Function.update (Function.update w i (w i - w j)) j (2 * w j)

noncomputable def edgeSplitRightWeights {n : ℕ} (i j : Fin (n + 1))
    (w : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  Function.update (Function.update w i (2 * w i)) j (w j - w i)

private theorem sum_update_eq {n : ℕ} (w : Fin (n + 1) → ℝ)
    (i : Fin (n + 1)) (a : ℝ) :
    ∑ k, Function.update w i a k = (∑ k, w k) - w i + a := by
  classical
  rw [Finset.sum_update_of_mem (Finset.mem_univ i)]
  rw [Finset.sdiff_singleton_eq_erase]
  have hsum := Finset.sum_erase_add Finset.univ w (Finset.mem_univ i)
  linarith

theorem sum_edgeSplitLeftWeights {n : ℕ} (i j : Fin (n + 1)) (hij : i ≠ j)
    (w : Fin (n + 1) → ℝ) :
    ∑ k, edgeSplitLeftWeights i j w k = ∑ k, w k := by
  classical
  rw [edgeSplitLeftWeights, sum_update_eq, sum_update_eq]
  have hji : j ≠ i := Ne.symm hij
  simp [Function.update, hji]
  ring

theorem sum_edgeSplitRightWeights {n : ℕ} (i j : Fin (n + 1)) (hij : i ≠ j)
    (w : Fin (n + 1) → ℝ) :
    ∑ k, edgeSplitRightWeights i j w k = ∑ k, w k := by
  classical
  rw [edgeSplitRightWeights, sum_update_eq, sum_update_eq]
  have hji : j ≠ i := Ne.symm hij
  simp [Function.update, hji]
  ring


@[simp] theorem edgeSplitLeftWeights_apply_left {n : ℕ} (i j : Fin (n + 1))
    (hij : i ≠ j) (w : Fin (n + 1) → ℝ) :
    edgeSplitLeftWeights i j w i = w i - w j := by
  simp [edgeSplitLeftWeights, hij]

@[simp] theorem edgeSplitLeftWeights_apply_split {n : ℕ} (i j : Fin (n + 1))
    (w : Fin (n + 1) → ℝ) :
    edgeSplitLeftWeights i j w j = 2 * w j := by
  simp [edgeSplitLeftWeights]

@[simp] theorem edgeSplitLeftWeights_apply_of_ne {n : ℕ} (i j k : Fin (n + 1))
    (hki : k ≠ i) (hkj : k ≠ j) (w : Fin (n + 1) → ℝ) :
    edgeSplitLeftWeights i j w k = w k := by
  simp [edgeSplitLeftWeights, hki, hkj]

@[simp] theorem edgeSplitRightWeights_apply_split {n : ℕ} (i j : Fin (n + 1))
    (hij : i ≠ j) (w : Fin (n + 1) → ℝ) :
    edgeSplitRightWeights i j w i = 2 * w i := by
  simp [edgeSplitRightWeights, hij]

@[simp] theorem edgeSplitRightWeights_apply_right {n : ℕ} (i j : Fin (n + 1))
    (w : Fin (n + 1) → ℝ) :
    edgeSplitRightWeights i j w j = w j - w i := by
  simp [edgeSplitRightWeights]

@[simp] theorem edgeSplitRightWeights_apply_of_ne {n : ℕ} (i j k : Fin (n + 1))
    (hki : k ≠ i) (hkj : k ≠ j) (w : Fin (n + 1) → ℝ) :
    edgeSplitRightWeights i j w k = w k := by
  simp [edgeSplitRightWeights, hki, hkj]

private theorem edgeSplitLeftWeights_mem_Icc {n : ℕ} (i j : Fin (n + 1))
    (hij : i ≠ j) (w : Fin (n + 1) → ℝ) (hw : ∑ k, w k = 1)
    (hwI : ∀ k, w k ∈ Set.Icc (0 : ℝ) 1) (hji : w j ≤ w i) :
    ∀ k, edgeSplitLeftWeights i j w k ∈ Set.Icc (0 : ℝ) 1 := by
  have hsum : ∑ k, edgeSplitLeftWeights i j w k = 1 := by
    rw [sum_edgeSplitLeftWeights i j hij w, hw]
  have hnonneg : ∀ k, 0 ≤ edgeSplitLeftWeights i j w k := by
    intro k
    by_cases hki : k = i
    · subst k
      rw [edgeSplitLeftWeights_apply_left i j hij]
      linarith
    · by_cases hkj : k = j
      · subst k
        rw [edgeSplitLeftWeights_apply_split]
        exact mul_nonneg (by norm_num) (hwI j).1
      · rw [edgeSplitLeftWeights_apply_of_ne i j k hki hkj]
        exact (hwI k).1
  intro k
  refine ⟨hnonneg k, ?_⟩
  calc
    edgeSplitLeftWeights i j w k ≤ ∑ l, edgeSplitLeftWeights i j w l :=
      Finset.single_le_sum (fun l _ ↦ hnonneg l) (Finset.mem_univ k)
    _ = 1 := hsum

private theorem edgeSplitRightWeights_mem_Icc {n : ℕ} (i j : Fin (n + 1))
    (hij : i ≠ j) (w : Fin (n + 1) → ℝ) (hw : ∑ k, w k = 1)
    (hwI : ∀ k, w k ∈ Set.Icc (0 : ℝ) 1) (hijw : w i ≤ w j) :
    ∀ k, edgeSplitRightWeights i j w k ∈ Set.Icc (0 : ℝ) 1 := by
  have hsum : ∑ k, edgeSplitRightWeights i j w k = 1 := by
    rw [sum_edgeSplitRightWeights i j hij w, hw]
  have hnonneg : ∀ k, 0 ≤ edgeSplitRightWeights i j w k := by
    intro k
    by_cases hki : k = i
    · subst k
      rw [edgeSplitRightWeights_apply_split i j hij]
      exact mul_nonneg (by norm_num) (hwI i).1
    · by_cases hkj : k = j
      · subst k
        rw [edgeSplitRightWeights_apply_right]
        linarith
      · rw [edgeSplitRightWeights_apply_of_ne i j k hki hkj]
        exact (hwI k).1
  intro k
  refine ⟨hnonneg k, ?_⟩
  calc
    edgeSplitRightWeights i j w k ≤ ∑ l, edgeSplitRightWeights i j w l :=
      Finset.single_le_sum (fun l _ ↦ hnonneg l) (Finset.mem_univ k)
    _ = 1 := hsum


private theorem sum_eq_sum_erase_two_add {n : ℕ} {M : Type*} [AddCommMonoid M]
    (i j : Fin (n + 1)) (hij : i ≠ j) (f : Fin (n + 1) → M) :
    ∑ k, f k = ∑ k ∈ (Finset.univ.erase i).erase j, f k + f j + f i := by
  have hi := Finset.sum_erase_add Finset.univ f (Finset.mem_univ i)
  have hjmem : j ∈ Finset.univ.erase i := by simp [Ne.symm hij]
  have hj := Finset.sum_erase_add (Finset.univ.erase i) f hjmem
  calc
    ∑ k, f k = (∑ k ∈ Finset.univ.erase i, f k) + f i := hi.symm
    _ = ((∑ k ∈ (Finset.univ.erase i).erase j, f k) + f j) + f i := by rw [hj]
    _ = ∑ k ∈ (Finset.univ.erase i).erase j, f k + f j + f i := rfl

private theorem edgeSplitLeft_affineCombination {n : ℕ}
    (s : Affine.Simplex ℝ (E n) n) (i j : Fin (n + 1)) (hij : i ≠ j)
    (w : Fin (n + 1) → ℝ) (hw : ∑ k, w k = 1) :
    Finset.univ.affineCombination ℝ (edgeSplitLeftSimplex s i j).points
        (edgeSplitLeftWeights i j w) =
      Finset.univ.affineCombination ℝ s.points w := by
  have hu : ∑ k, edgeSplitLeftWeights i j w k = 1 := by
    rw [sum_edgeSplitLeftWeights i j hij w, hw]
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hu,
    Finset.affineCombination_eq_linear_combination _ _ _ hw]
  rw [sum_eq_sum_erase_two_add i j hij,
    sum_eq_sum_erase_two_add i j hij]
  have hrest :
      (∑ k ∈ (Finset.univ.erase i).erase j,
        edgeSplitLeftWeights i j w k • (edgeSplitLeftSimplex s i j).points k) =
      ∑ k ∈ (Finset.univ.erase i).erase j, w k • s.points k := by
    apply Finset.sum_congr rfl
    intro k hk
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    rw [edgeSplitLeftWeights_apply_of_ne i j k hki hkj,
      edgeSplitLeftSimplex_points_of_ne s i j k hkj]
  rw [hrest, edgeSplitLeftWeights_apply_split,
    edgeSplitLeftSimplex_points_split,
    edgeSplitLeftWeights_apply_left i j hij,
    edgeSplitLeftSimplex_points_of_ne s i j i hij,
    midpoint_eq_smul_add]
  simp only [invOf_eq_inv]
  module


private theorem edgeSplitRight_affineCombination {n : ℕ}
    (s : Affine.Simplex ℝ (E n) n) (i j : Fin (n + 1)) (hij : i ≠ j)
    (w : Fin (n + 1) → ℝ) (hw : ∑ k, w k = 1) :
    Finset.univ.affineCombination ℝ (edgeSplitRightSimplex s i j).points
        (edgeSplitRightWeights i j w) =
      Finset.univ.affineCombination ℝ s.points w := by
  have hu : ∑ k, edgeSplitRightWeights i j w k = 1 := by
    rw [sum_edgeSplitRightWeights i j hij w, hw]
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hu,
    Finset.affineCombination_eq_linear_combination _ _ _ hw]
  rw [sum_eq_sum_erase_two_add i j hij,
    sum_eq_sum_erase_two_add i j hij]
  have hrest :
      (∑ k ∈ (Finset.univ.erase i).erase j,
        edgeSplitRightWeights i j w k • (edgeSplitRightSimplex s i j).points k) =
      ∑ k ∈ (Finset.univ.erase i).erase j, w k • s.points k := by
    apply Finset.sum_congr rfl
    intro k hk
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    rw [edgeSplitRightWeights_apply_of_ne i j k hki hkj,
      edgeSplitRightSimplex_points_of_ne s i j k hki]
  rw [hrest, edgeSplitRightWeights_apply_right,
    edgeSplitRightSimplex_points_of_ne s i j j (Ne.symm hij),
    edgeSplitRightWeights_apply_split i j hij,
    edgeSplitRightSimplex_points_split, midpoint_eq_smul_add]
  simp only [invOf_eq_inv]
  module


noncomputable def simplexAffineBasis {n : ℕ}
    (s : Affine.Simplex ℝ (E n) n) : AffineBasis (Fin (n + 1)) ℝ (E n) :=
  AffineBasis.mk s.points s.independent
    (s.independent.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp))

@[simp] theorem simplexAffineBasis_apply {n : ℕ}
    (s : Affine.Simplex ℝ (E n) n) (i : Fin (n + 1)) :
    simplexAffineBasis s i = s.points i := rfl

private theorem coord_left_edgeSplitLeft_point_left {n : ℕ}
    (s : Affine.Simplex ℝ (E n) n) (i j : Fin (n + 1)) (hij : i ≠ j) :
    (simplexAffineBasis s).coord i ((edgeSplitLeftSimplex s i j).points i) = 1 := by
  rw [edgeSplitLeftSimplex_points_of_ne s i j i hij]
  exact (simplexAffineBasis s).coord_apply_eq i

private theorem coord_left_edgeSplitLeft_point_split {n : ℕ}
    (s : Affine.Simplex ℝ (E n) n) (i j : Fin (n + 1)) (hij : i ≠ j) :
    (simplexAffineBasis s).coord i ((edgeSplitLeftSimplex s i j).points j) = 1 / 2 := by
  rw [edgeSplitLeftSimplex_points_split, ← lineMap_one_half,
    AffineMap.apply_lineMap]
  change AffineMap.lineMap
    ((simplexAffineBasis s).coord i (simplexAffineBasis s i))
    ((simplexAffineBasis s).coord i (simplexAffineBasis s j))
    (1 / 2 : ℝ) = 1 / 2
  rw [(simplexAffineBasis s).coord_apply_eq,
    (simplexAffineBasis s).coord_apply_ne hij]
  norm_num [AffineMap.lineMap_apply]

private theorem coord_left_edgeSplitLeft_point_other {n : ℕ}
    (s : Affine.Simplex ℝ (E n) n) (i j k : Fin (n + 1))
    (hki : k ≠ i) (hkj : k ≠ j) :
    (simplexAffineBasis s).coord i ((edgeSplitLeftSimplex s i j).points k) = 0 := by
  rw [edgeSplitLeftSimplex_points_of_ne s i j k hkj]
  exact (simplexAffineBasis s).coord_apply_ne (Ne.symm hki)

private theorem coord_right_edgeSplitLeft_point_left {n : ℕ}
    (s : Affine.Simplex ℝ (E n) n) (i j : Fin (n + 1)) (hij : i ≠ j) :
    (simplexAffineBasis s).coord j ((edgeSplitLeftSimplex s i j).points i) = 0 := by
  rw [edgeSplitLeftSimplex_points_of_ne s i j i hij]
  exact (simplexAffineBasis s).coord_apply_ne (Ne.symm hij)

private theorem coord_right_edgeSplitLeft_point_split {n : ℕ}
    (s : Affine.Simplex ℝ (E n) n) (i j : Fin (n + 1)) (hij : i ≠ j) :
    (simplexAffineBasis s).coord j ((edgeSplitLeftSimplex s i j).points j) = 1 / 2 := by
  rw [edgeSplitLeftSimplex_points_split, ← lineMap_one_half,
    AffineMap.apply_lineMap]
  change AffineMap.lineMap
    ((simplexAffineBasis s).coord j (simplexAffineBasis s i))
    ((simplexAffineBasis s).coord j (simplexAffineBasis s j))
    (1 / 2 : ℝ) = 1 / 2
  rw [(simplexAffineBasis s).coord_apply_ne (Ne.symm hij),
    (simplexAffineBasis s).coord_apply_eq]
  norm_num [AffineMap.lineMap_apply]

private theorem coord_right_edgeSplitLeft_point_other {n : ℕ}
    (s : Affine.Simplex ℝ (E n) n) (i j k : Fin (n + 1))
    (_hki : k ≠ i) (hkj : k ≠ j) :
    (simplexAffineBasis s).coord j ((edgeSplitLeftSimplex s i j).points k) = 0 := by
  rw [edgeSplitLeftSimplex_points_of_ne s i j k hkj]
  exact (simplexAffineBasis s).coord_apply_ne (Ne.symm hkj)

private theorem coord_left_edgeSplitLeft_affineCombination {n : ℕ}
    (s : Affine.Simplex ℝ (E n) n) (i j : Fin (n + 1)) (hij : i ≠ j)
    (u : Fin (n + 1) → ℝ) (hu : ∑ k, u k = 1) :
    (simplexAffineBasis s).coord i
        (Finset.univ.affineCombination ℝ (edgeSplitLeftSimplex s i j).points u) =
      u i + u j / 2 := by
  rw [Finset.map_affineCombination Finset.univ _ _ hu
    ((simplexAffineBasis s).coord i)]
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hu]
  simp only [smul_eq_mul, Function.comp_apply]
  rw [sum_eq_sum_erase_two_add i j hij]
  have hrest :
      (∑ k ∈ (Finset.univ.erase i).erase j,
        u k * (simplexAffineBasis s).coord i ((edgeSplitLeftSimplex s i j).points k)) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    rw [coord_left_edgeSplitLeft_point_other s i j k hki hkj, mul_zero]
  rw [hrest, zero_add, coord_left_edgeSplitLeft_point_split s i j hij,
    coord_left_edgeSplitLeft_point_left s i j hij]
  ring

private theorem coord_right_edgeSplitLeft_affineCombination {n : ℕ}
    (s : Affine.Simplex ℝ (E n) n) (i j : Fin (n + 1)) (hij : i ≠ j)
    (u : Fin (n + 1) → ℝ) (hu : ∑ k, u k = 1) :
    (simplexAffineBasis s).coord j
        (Finset.univ.affineCombination ℝ (edgeSplitLeftSimplex s i j).points u) =
      u j / 2 := by
  rw [Finset.map_affineCombination Finset.univ _ _ hu
    ((simplexAffineBasis s).coord j)]
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hu]
  simp only [smul_eq_mul, Function.comp_apply]
  rw [sum_eq_sum_erase_two_add i j hij]
  have hrest :
      (∑ k ∈ (Finset.univ.erase i).erase j,
        u k * (simplexAffineBasis s).coord j ((edgeSplitLeftSimplex s i j).points k)) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    rw [coord_right_edgeSplitLeft_point_other s i j k hki hkj, mul_zero]
  rw [hrest, zero_add, coord_right_edgeSplitLeft_point_split s i j hij,
    coord_right_edgeSplitLeft_point_left s i j hij, mul_zero, add_zero]
  ring

private theorem coord_left_edgeSplitRight_point_split {n : ℕ}
    (s : Affine.Simplex ℝ (E n) n) (i j : Fin (n + 1)) (hij : i ≠ j) :
    (simplexAffineBasis s).coord i ((edgeSplitRightSimplex s i j).points i) = 1 / 2 := by
  rw [edgeSplitRightSimplex_points_split, ← lineMap_one_half,
    AffineMap.apply_lineMap]
  change AffineMap.lineMap
    ((simplexAffineBasis s).coord i (simplexAffineBasis s i))
    ((simplexAffineBasis s).coord i (simplexAffineBasis s j))
    (1 / 2 : ℝ) = 1 / 2
  rw [(simplexAffineBasis s).coord_apply_eq,
    (simplexAffineBasis s).coord_apply_ne hij]
  norm_num [AffineMap.lineMap_apply]

private theorem coord_left_edgeSplitRight_point_right {n : ℕ}
    (s : Affine.Simplex ℝ (E n) n) (i j : Fin (n + 1)) (hij : i ≠ j) :
    (simplexAffineBasis s).coord i ((edgeSplitRightSimplex s i j).points j) = 0 := by
  rw [edgeSplitRightSimplex_points_of_ne s i j j (Ne.symm hij)]
  exact (simplexAffineBasis s).coord_apply_ne hij

private theorem coord_left_edgeSplitRight_point_other {n : ℕ}
    (s : Affine.Simplex ℝ (E n) n) (i j k : Fin (n + 1))
    (hki : k ≠ i) (_hkj : k ≠ j) :
    (simplexAffineBasis s).coord i ((edgeSplitRightSimplex s i j).points k) = 0 := by
  rw [edgeSplitRightSimplex_points_of_ne s i j k hki]
  exact (simplexAffineBasis s).coord_apply_ne (Ne.symm hki)

private theorem coord_right_edgeSplitRight_point_split {n : ℕ}
    (s : Affine.Simplex ℝ (E n) n) (i j : Fin (n + 1)) (hij : i ≠ j) :
    (simplexAffineBasis s).coord j ((edgeSplitRightSimplex s i j).points i) = 1 / 2 := by
  rw [edgeSplitRightSimplex_points_split, ← lineMap_one_half,
    AffineMap.apply_lineMap]
  change AffineMap.lineMap
    ((simplexAffineBasis s).coord j (simplexAffineBasis s i))
    ((simplexAffineBasis s).coord j (simplexAffineBasis s j))
    (1 / 2 : ℝ) = 1 / 2
  rw [(simplexAffineBasis s).coord_apply_ne (Ne.symm hij),
    (simplexAffineBasis s).coord_apply_eq]
  norm_num [AffineMap.lineMap_apply]

private theorem coord_right_edgeSplitRight_point_right {n : ℕ}
    (s : Affine.Simplex ℝ (E n) n) (i j : Fin (n + 1)) (hij : i ≠ j) :
    (simplexAffineBasis s).coord j ((edgeSplitRightSimplex s i j).points j) = 1 := by
  rw [edgeSplitRightSimplex_points_of_ne s i j j (Ne.symm hij)]
  exact (simplexAffineBasis s).coord_apply_eq j

private theorem coord_right_edgeSplitRight_point_other {n : ℕ}
    (s : Affine.Simplex ℝ (E n) n) (i j k : Fin (n + 1))
    (hki : k ≠ i) (hkj : k ≠ j) :
    (simplexAffineBasis s).coord j ((edgeSplitRightSimplex s i j).points k) = 0 := by
  rw [edgeSplitRightSimplex_points_of_ne s i j k hki]
  exact (simplexAffineBasis s).coord_apply_ne (Ne.symm hkj)

private theorem coord_left_edgeSplitRight_affineCombination {n : ℕ}
    (s : Affine.Simplex ℝ (E n) n) (i j : Fin (n + 1)) (hij : i ≠ j)
    (u : Fin (n + 1) → ℝ) (hu : ∑ k, u k = 1) :
    (simplexAffineBasis s).coord i
        (Finset.univ.affineCombination ℝ (edgeSplitRightSimplex s i j).points u) =
      u i / 2 := by
  rw [Finset.map_affineCombination Finset.univ _ _ hu
    ((simplexAffineBasis s).coord i)]
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hu]
  simp only [smul_eq_mul, Function.comp_apply]
  rw [sum_eq_sum_erase_two_add i j hij]
  have hrest :
      (∑ k ∈ (Finset.univ.erase i).erase j,
        u k * (simplexAffineBasis s).coord i ((edgeSplitRightSimplex s i j).points k)) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    rw [coord_left_edgeSplitRight_point_other s i j k hki hkj, mul_zero]
  rw [hrest, zero_add, coord_left_edgeSplitRight_point_right s i j hij,
    coord_left_edgeSplitRight_point_split s i j hij, mul_zero]
  ring

private theorem coord_right_edgeSplitRight_affineCombination {n : ℕ}
    (s : Affine.Simplex ℝ (E n) n) (i j : Fin (n + 1)) (hij : i ≠ j)
    (u : Fin (n + 1) → ℝ) (hu : ∑ k, u k = 1) :
    (simplexAffineBasis s).coord j
        (Finset.univ.affineCombination ℝ (edgeSplitRightSimplex s i j).points u) =
      u j + u i / 2 := by
  rw [Finset.map_affineCombination Finset.univ _ _ hu
    ((simplexAffineBasis s).coord j)]
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hu]
  simp only [smul_eq_mul, Function.comp_apply]
  rw [sum_eq_sum_erase_two_add i j hij]
  have hrest :
      (∑ k ∈ (Finset.univ.erase i).erase j,
        u k * (simplexAffineBasis s).coord j ((edgeSplitRightSimplex s i j).points k)) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    rw [coord_right_edgeSplitRight_point_other s i j k hki hkj, mul_zero]
  rw [hrest, zero_add, coord_right_edgeSplitRight_point_right s i j hij,
    coord_right_edgeSplitRight_point_split s i j hij]
  ring

private theorem edgeSplitRight_coord_le {n : ℕ}
    (s : Affine.Simplex ℝ (E n) n) (i j : Fin (n + 1)) (hij : i ≠ j)
    {x : E n} (hx : x ∈ (edgeSplitRightSimplex s i j).closedInterior) :
    (simplexAffineBasis s).coord i x ≤ (simplexAffineBasis s).coord j x := by
  rcases hx with ⟨u, hu, huI, rfl⟩
  rw [coord_left_edgeSplitRight_affineCombination s i j hij u hu,
    coord_right_edgeSplitRight_affineCombination s i j hij u hu]
  linarith [(huI j).1]

private theorem edgeSplitLeft_coord_le {n : ℕ}
    (s : Affine.Simplex ℝ (E n) n) (i j : Fin (n + 1)) (hij : i ≠ j)
    {x : E n} (hx : x ∈ (edgeSplitLeftSimplex s i j).closedInterior) :
    (simplexAffineBasis s).coord j x ≤ (simplexAffineBasis s).coord i x := by
  rcases hx with ⟨u, hu, huI, rfl⟩
  rw [coord_left_edgeSplitLeft_affineCombination s i j hij u hu,
    coord_right_edgeSplitLeft_affineCombination s i j hij u hu]
  linarith [(huI i).1]

private theorem midpoint_mem_simplex_closedInterior {n : ℕ}
    (s : Affine.Simplex ℝ (E n) n) (i j : Fin (n + 1)) :
    midpoint ℝ (s.points i) (s.points j) ∈ s.closedInterior := by
  have hconvex : Convex ℝ s.closedInterior := by
    rw [← s.convexHull_eq_closedInterior]
    exact convex_convexHull ℝ _
  have hmem := hconvex.lineMap_mem (s.point_mem_closedInterior i)
    (s.point_mem_closedInterior j)
    (show (1 / 2 : ℝ) ∈ Set.Icc 0 1 by norm_num)
  rw [lineMap_one_half] at hmem
  exact hmem

theorem edgeSplit_closedInterior_union {n : ℕ}
    (s : Affine.Simplex ℝ (E n) n) (i j : Fin (n + 1)) (hij : i ≠ j) :
    s.closedInterior = (edgeSplitLeftSimplex s i j).closedInterior ∪
      (edgeSplitRightSimplex s i j).closedInterior := by
  apply Set.Subset.antisymm
  · intro x hx
    rcases hx with ⟨w, hw, hwI, rfl⟩
    rcases le_total (w j) (w i) with hji | hijw
    · left
      refine ⟨edgeSplitLeftWeights i j w, ?_, ?_, ?_⟩
      · rw [sum_edgeSplitLeftWeights i j hij w, hw]
      · exact edgeSplitLeftWeights_mem_Icc i j hij w hw hwI hji
      · exact edgeSplitLeft_affineCombination s i j hij w hw
    · right
      refine ⟨edgeSplitRightWeights i j w, ?_, ?_, ?_⟩
      · rw [sum_edgeSplitRightWeights i j hij w, hw]
      · exact edgeSplitRightWeights_mem_Icc i j hij w hw hwI hijw
      · exact edgeSplitRight_affineCombination s i j hij w hw
  · rintro x (hx | hx)
    · rw [← (edgeSplitLeftSimplex s i j).convexHull_eq_closedInterior] at hx
      rw [← s.convexHull_eq_closedInterior]
      apply (convexHull_min ?_ (convex_convexHull ℝ _)) hx
      rintro y ⟨k, rfl⟩
      by_cases hkj : k = j
      · subst k
        rw [edgeSplitLeftSimplex_points_split]
        simpa using midpoint_mem_simplex_closedInterior s i j
      · rw [edgeSplitLeftSimplex_points_of_ne s i j k hkj]
        simpa using s.point_mem_closedInterior k
    · rw [← (edgeSplitRightSimplex s i j).convexHull_eq_closedInterior] at hx
      rw [← s.convexHull_eq_closedInterior]
      apply (convexHull_min ?_ (convex_convexHull ℝ _)) hx
      rintro y ⟨k, rfl⟩
      by_cases hki : k = i
      · subst k
        rw [edgeSplitRightSimplex_points_split]
        simpa using midpoint_mem_simplex_closedInterior s i j
      · rw [edgeSplitRightSimplex_points_of_ne s i j k hki]
        simpa using s.point_mem_closedInterior k


noncomputable def edgeSplitHyperplane {n : ℕ} (s : Affine.Simplex ℝ (E n) n)
    (i j : Fin (n + 1)) : AffineSubspace ℝ (E n) :=
  AffineSubspace.comap ((simplexAffineBasis s).coord i - (simplexAffineBasis s).coord j)
    (AffineSubspace.mk' 0 (⊥ : Submodule ℝ ℝ))

@[simp] theorem mem_edgeSplitHyperplane_iff {n : ℕ}
    (s : Affine.Simplex ℝ (E n) n) (i j : Fin (n + 1)) (x : E n) :
    x ∈ edgeSplitHyperplane s i j ↔
      (simplexAffineBasis s).coord i x = (simplexAffineBasis s).coord j x := by
  simp [edgeSplitHyperplane, AffineSubspace.mem_comap, AffineSubspace.mem_mk', sub_eq_zero]

theorem edgeSplitHyperplane_ne_top {n : ℕ}
    (s : Affine.Simplex ℝ (E n) n) (i j : Fin (n + 1)) (hij : i ≠ j) :
    edgeSplitHyperplane s i j ≠ ⊤ := by
  have hnot : s.points i ∉ edgeSplitHyperplane s i j := by
    rw [mem_edgeSplitHyperplane_iff]
    change (simplexAffineBasis s).coord i (simplexAffineBasis s i) ≠
      (simplexAffineBasis s).coord j (simplexAffineBasis s i)
    rw [(simplexAffineBasis s).coord_apply_eq,
      (simplexAffineBasis s).coord_apply_ne (Ne.symm hij)]
    norm_num
  intro htop
  apply hnot
  rw [htop]
  exact AffineSubspace.mem_top ℝ _ _

noncomputable def edgeSplitLeftBody {n : ℕ} (s : Affine.Simplex ℝ (E n) n)
    (i j : Fin (n + 1)) : ConvexBody (E n) :=
  simplexBody (edgeSplitLeftSimplex s i j)

noncomputable def edgeSplitRightBody {n : ℕ} (s : Affine.Simplex ℝ (E n) n)
    (i j : Fin (n + 1)) : ConvexBody (E n) :=
  simplexBody (edgeSplitRightSimplex s i j)

noncomputable def edgeSplitInterfaceBody {n : ℕ}
    (s : Affine.Simplex ℝ (E n) n) (i j : Fin (n + 1)) : ConvexBody (E n) where
  carrier := (edgeSplitLeftSimplex s i j).closedInterior ∩
    (edgeSplitRightSimplex s i j).closedInterior
  convex' := by
    have hleft : Convex ℝ (edgeSplitLeftSimplex s i j).closedInterior := by
      rw [← (edgeSplitLeftSimplex s i j).convexHull_eq_closedInterior]
      exact convex_convexHull ℝ _
    have hright : Convex ℝ (edgeSplitRightSimplex s i j).closedInterior := by
      rw [← (edgeSplitRightSimplex s i j).convexHull_eq_closedInterior]
      exact convex_convexHull ℝ _
    exact hleft.inter hright
  isCompact' := (edgeSplitLeftSimplex s i j).isCompact_closedInterior.inter
    (edgeSplitRightSimplex s i j).isCompact_closedInterior
  nonempty' := by
    refine ⟨midpoint ℝ (s.points i) (s.points j), ?_, ?_⟩
    · rw [← edgeSplitLeftSimplex_points_split s i j]
      exact (edgeSplitLeftSimplex s i j).point_mem_closedInterior j
    · rw [← edgeSplitRightSimplex_points_split s i j]
      exact (edgeSplitRightSimplex s i j).point_mem_closedInterior i

@[simp] theorem coe_edgeSplitLeftBody {n : ℕ}
    (s : Affine.Simplex ℝ (E n) n) (i j : Fin (n + 1)) :
    (edgeSplitLeftBody s i j : Set (E n)) =
      (edgeSplitLeftSimplex s i j).closedInterior := rfl

@[simp] theorem coe_edgeSplitRightBody {n : ℕ}
    (s : Affine.Simplex ℝ (E n) n) (i j : Fin (n + 1)) :
    (edgeSplitRightBody s i j : Set (E n)) =
      (edgeSplitRightSimplex s i j).closedInterior := rfl

@[simp] theorem coe_edgeSplitInterfaceBody {n : ℕ}
    (s : Affine.Simplex ℝ (E n) n) (i j : Fin (n + 1)) :
    (edgeSplitInterfaceBody s i j : Set (E n)) =
      (edgeSplitLeftBody s i j : Set (E n)) ∩
        (edgeSplitRightBody s i j : Set (E n)) := rfl

theorem edgeSplitInterface_affineSpan_ne_top {n : ℕ}
    (s : Affine.Simplex ℝ (E n) n) (i j : Fin (n + 1)) (hij : i ≠ j) :
    affineSpan ℝ (edgeSplitInterfaceBody s i j : Set (E n)) ≠ ⊤ := by
  have hsubset : (edgeSplitInterfaceBody s i j : Set (E n)) ⊆
      edgeSplitHyperplane s i j := by
    intro x hx
    apply (mem_edgeSplitHyperplane_iff s i j x).2
    exact le_antisymm (edgeSplitRight_coord_le s i j hij hx.2)
      (edgeSplitLeft_coord_le s i j hij hx.1)
  have hle : affineSpan ℝ (edgeSplitInterfaceBody s i j : Set (E n)) ≤
      edgeSplitHyperplane s i j := affineSpan_le.mpr hsubset
  intro htop
  apply edgeSplitHyperplane_ne_top s i j hij
  apply top_unique
  rw [← htop]
  exact hle

theorem edgeSplit_body_union {n : ℕ}
    (s : Affine.Simplex ℝ (E n) n) (i j : Fin (n + 1)) (hij : i ≠ j) :
    (simplexBody s : Set (E n)) =
      (edgeSplitLeftBody s i j : Set (E n)) ∪
        (edgeSplitRightBody s i j : Set (E n)) :=
  edgeSplit_closedInterior_union s i j hij

theorem edgeSplit_body_inter {n : ℕ}
    (s : Affine.Simplex ℝ (E n) n) (i j : Fin (n + 1)) :
    (edgeSplitInterfaceBody s i j : Set (E n)) =
      (edgeSplitLeftBody s i j : Set (E n)) ∩
        (edgeSplitRightBody s i j : Set (E n)) := rfl

theorem simpleValuation_edgeSplit {n : ℕ} (f : valuations n)
    (hsimple : IsSimpleValuation (f : ConvexBody (E n) → ℝ))
    (s : Affine.Simplex ℝ (E n) n) (i j : Fin (n + 1)) (hij : i ≠ j) :
    (f : ConvexBody (E n) → ℝ) (simplexBody s) =
      (f : ConvexBody (E n) → ℝ) (edgeSplitLeftBody s i j) +
        (f : ConvexBody (E n) → ℝ) (edgeSplitRightBody s i j) := by
  rcases f.2 with ⟨_, hfadditive, _, _⟩
  have hadd := hfadditive (simplexBody s) (edgeSplitInterfaceBody s i j)
    (edgeSplitLeftBody s i j) (edgeSplitRightBody s i j)
    (edgeSplit_body_union s i j hij) (edgeSplit_body_inter s i j)
  have hinterface :
      (f : ConvexBody (E n) → ℝ) (edgeSplitInterfaceBody s i j) = 0 :=
    hsimple _ (edgeSplitInterface_affineSpan_ne_top s i j hij)
  linarith

end Submission
