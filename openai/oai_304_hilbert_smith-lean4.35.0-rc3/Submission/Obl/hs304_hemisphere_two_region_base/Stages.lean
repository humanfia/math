-- Copied for o258 from this LOT tree, obligation o252 (hs304_reduced_stage_chain),
-- branch x1223 (sessions x1223/x1298 and, for the files it merged, x1218), file
-- Submission/Obl/hs304_reduced_stage_chain/Stages.lean; only the namespace is renamed.
-- The boundary-simplex hemispheres and their ordered stages follow this LOT tree's
-- o194 session x1018 (branch x1018, HemisphereCover.lean / HemisphereStages.lean, as
-- adapted on o242 branch x1196 at 0d212798); the missing-index center vectors are adapted
-- from that HemisphereCover.lean. Here they are restated for the lib `positiveRegion`.
import Submission.Lib.HS304PoleRowInputs

set_option autoImplicit false

/-!
# Hemisphere stages of the standard sphere

The `n + 2` linear functionals on `ℝ^(n+1)`: the coordinates `x_0, …, x_n` and
the negative sum `-∑ x_i` (index `n + 1`). For `k ≤ n + 1` the stage `W_k` is the
positive region of the index sets `{i : i < k} ∪ {j}` for `j ≥ k`: all of the first
`k` functionals positive and one of the others positive. Then `W_0` is the whole
sphere, `W_k = U_k ∪ V_k` with `U_k = {f_i > 0 for i ≤ k}` and `V_k` the stage
without index `k`, `U_k ∩ V_k = W_(k+1)`, and `U_k`, `V_k` are positive regions with
a common center (for `k ≤ n`). The last stage `W_n = U_n ∪ V_n` is a disjoint union.
-/

namespace Submission.Obl.hs304_hemisphere_two_region_base.Stages

open Submission.Lib.HS304SheafWitt Submission.Lib.HS304PoleRowInputs
open scoped BigOperators

noncomputable section

/-- The ambient Euclidean space of `S^n`. -/
abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1))

/-- The points of the standard sphere `S^n`. -/
abbrev Sph (n : ℕ) := (TestSpace.sphere n).top

/-- The coordinates and the negative sum. -/
def coordFun (n : ℕ) : Fin (n + 2) → Space n →L[ℝ] ℝ :=
  Fin.lastCases (-∑ i : Fin (n + 1), EuclideanSpace.proj i) (fun i => EuclideanSpace.proj i)

theorem coordFun_castSucc (n : ℕ) (i : Fin (n + 1)) (x : Space n) :
    coordFun n (Fin.castSucc i) x = x i := by
  simp [coordFun]

theorem coordFun_last (n : ℕ) (x : Space n) :
    coordFun n (Fin.last (n + 1)) x = -∑ i : Fin (n + 1), x i := by
  simp [coordFun]

/-- The first `k` indices. -/
def firstIdx (n k : ℕ) : Finset (Fin (n + 2)) := Finset.univ.filter (fun i => i.val < k)

/-- The remaining indices. -/
def restIdx (n k : ℕ) : Finset (Fin (n + 2)) := Finset.univ.filter (fun i => k ≤ i.val)

theorem mem_firstIdx {n k : ℕ} {i : Fin (n + 2)} : i ∈ firstIdx n k ↔ i.val < k := by
  simp [firstIdx]

theorem mem_restIdx {n k : ℕ} {i : Fin (n + 2)} : i ∈ restIdx n k ↔ k ≤ i.val := by
  simp [restIdx]

/-- The index family of the stage `W_k`. -/
def stageFamily (n k : ℕ) : Finset (Finset (Fin (n + 2))) :=
  (restIdx n k).image (fun j => insert j (firstIdx n k))

/-- The index family of `U_k`. -/
def leftFamily (n k : ℕ) : Finset (Finset (Fin (n + 2))) := {firstIdx n (k + 1)}

/-- The index family of `V_k`. -/
def rightFamily (n k : ℕ) : Finset (Finset (Fin (n + 2))) :=
  (restIdx n (k + 1)).image (fun j => insert j (firstIdx n k))

/-- The stage `W_k`. -/
def stage (n k : ℕ) : Set (Sph n) := positiveRegion n (coordFun n) (stageFamily n k)

/-- The first piece `U_k` of the stage `W_k`. -/
def leftPiece (n k : ℕ) : Set (Sph n) := positiveRegion n (coordFun n) (leftFamily n k)

/-- The second piece `V_k` of the stage `W_k`. -/
def rightPiece (n k : ℕ) : Set (Sph n) := positiveRegion n (coordFun n) (rightFamily n k)

theorem mem_positiveRegion {n k : ℕ} (l : Fin k → Space n →L[ℝ] ℝ)
    (F : Finset (Finset (Fin k))) (x : Sph n) :
    x ∈ positiveRegion n l F ↔ ∃ t ∈ F, ∀ i ∈ t, 0 < l i x.val := Iff.rfl

theorem mem_stage {n k : ℕ} (x : Sph n) :
    x ∈ stage n k ↔ (∀ i : Fin (n + 2), i.val < k → 0 < coordFun n i x.val) ∧
      ∃ j : Fin (n + 2), k ≤ j.val ∧ 0 < coordFun n j x.val := by
  rw [stage, mem_positiveRegion]
  constructor
  · rintro ⟨t, ht, hpos⟩
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ht
    exact ⟨fun i hi => hpos i (Finset.mem_insert_of_mem (mem_firstIdx.mpr hi)),
      j, mem_restIdx.mp hj, hpos j (Finset.mem_insert_self _ _)⟩
  · rintro ⟨hA, j, hj, hpos⟩
    refine ⟨insert j (firstIdx n k), Finset.mem_image.mpr ⟨j, mem_restIdx.mpr hj, rfl⟩, ?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact hpos
    · exact hA i (mem_firstIdx.mp hi)

theorem mem_leftPiece {n k : ℕ} (x : Sph n) :
    x ∈ leftPiece n k ↔ ∀ i : Fin (n + 2), i.val < k + 1 → 0 < coordFun n i x.val := by
  rw [leftPiece, mem_positiveRegion]
  constructor
  · rintro ⟨t, ht, hpos⟩ i hi
    rw [leftFamily, Finset.mem_singleton] at ht
    subst ht
    exact hpos i (mem_firstIdx.mpr hi)
  · intro h
    exact ⟨firstIdx n (k + 1), Finset.mem_singleton_self _, fun i hi => h i (mem_firstIdx.mp hi)⟩

theorem mem_rightPiece {n k : ℕ} (x : Sph n) :
    x ∈ rightPiece n k ↔ (∀ i : Fin (n + 2), i.val < k → 0 < coordFun n i x.val) ∧
      ∃ j : Fin (n + 2), k + 1 ≤ j.val ∧ 0 < coordFun n j x.val := by
  rw [rightPiece, mem_positiveRegion]
  constructor
  · rintro ⟨t, ht, hpos⟩
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ht
    exact ⟨fun i hi => hpos i (Finset.mem_insert_of_mem (mem_firstIdx.mpr hi)),
      j, mem_restIdx.mp hj, hpos j (Finset.mem_insert_self _ _)⟩
  · rintro ⟨hA, j, hj, hpos⟩
    refine ⟨insert j (firstIdx n k), Finset.mem_image.mpr ⟨j, mem_restIdx.mpr hj, rfl⟩, ?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact hpos
    · exact hA i (mem_firstIdx.mp hi)

/-- Some functional is positive at every point of the sphere. -/
theorem exists_coordFun_pos {n : ℕ} (x : Sph n) : ∃ j : Fin (n + 2), 0 < coordFun n j x.val := by
  by_cases h : ∃ i : Fin (n + 1), 0 < x.val i
  · obtain ⟨i, hi⟩ := h
    exact ⟨Fin.castSucc i, by rw [coordFun_castSucc]; exact hi⟩
  · have hnonpos : ∀ i, x.val i ≤ 0 := by simpa only [not_exists, not_lt] using h
    have hne : x.val ≠ 0 := by
      intro he
      have hn : ‖x.val‖ = 1 := mem_sphere_zero_iff_norm.mp x.property
      rw [he, norm_zero] at hn
      norm_num at hn
    obtain ⟨i, hi⟩ : ∃ i, x.val i ≠ 0 := by
      by_contra! hz
      apply hne
      ext i
      exact hz i
    have hs : ∑ i, x.val i < 0 := Finset.sum_neg'
      (fun i _ => hnonpos i) ⟨i, Finset.mem_univ i, lt_of_le_of_ne (hnonpos i) hi⟩
    refine ⟨Fin.last (n + 1), ?_⟩
    rw [coordFun_last]
    linarith

/-- Not all functionals are positive at a point of the sphere. -/
theorem not_all_coordFun_pos {n : ℕ} (x : Space n) : ¬ ∀ j : Fin (n + 2), 0 < coordFun n j x := by
  intro hall
  have hs : 0 < ∑ i, x i := Finset.sum_pos
    (fun i _ => by have := hall (Fin.castSucc i); rwa [coordFun_castSucc] at this)
    Finset.univ_nonempty
  have hn := hall (Fin.last (n + 1))
  rw [coordFun_last] at hn
  linarith

/-- The first stage is the whole sphere. -/
theorem stage_zero (n : ℕ) : stage n 0 = Set.univ := by
  ext x
  simp only [Set.mem_univ, iff_true]
  rw [mem_stage]
  obtain ⟨j, hj⟩ := exists_coordFun_pos x
  exact ⟨fun i hi => absurd hi (Nat.not_lt_zero _), j, Nat.zero_le _, hj⟩

/-- The stage after the last one is empty. -/
theorem stage_succ_eq_empty (n : ℕ) : stage n (n + 1) = ∅ := by
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  rw [mem_stage]
  rintro ⟨h, j, hj, hpos⟩
  apply not_all_coordFun_pos x.val
  intro i
  by_cases hi : i.val < n + 1
  · exact h i hi
  · have : i = j := Fin.ext (by have := i.isLt; have := j.isLt; omega)
    rw [this]
    exact hpos

/-- The stage is the union of its two pieces. -/
theorem stage_eq_union (n k : ℕ) : stage n k = leftPiece n k ∪ rightPiece n k := by
  ext x
  rw [Set.mem_union, mem_stage, mem_leftPiece, mem_rightPiece]
  constructor
  · rintro ⟨hA, j, hj, hpos⟩
    rcases Nat.eq_or_lt_of_le hj with he | hlt
    · left
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
      · exact hA i hi
      · have : i = j := Fin.ext (hi.trans he)
        rw [this]
        exact hpos
    · exact Or.inr ⟨hA, j, hlt, hpos⟩
  · rintro (hU | ⟨hA, j, hj, hpos⟩)
    · refine ⟨fun i hi => hU i (Nat.lt_succ_of_lt hi), ?_⟩
      by_cases hk : k < n + 2
      · exact ⟨⟨k, hk⟩, le_refl _, hU ⟨k, hk⟩ (Nat.lt_succ_self k)⟩
      · exact absurd (fun j : Fin (n + 2) => hU j (by omega)) (not_all_coordFun_pos x.val)
    · exact ⟨hA, j, Nat.le_of_succ_le hj, hpos⟩

/-- The overlap of the two pieces is the next stage. -/
theorem left_inter_right (n k : ℕ) : leftPiece n k ∩ rightPiece n k = stage n (k + 1) := by
  ext x
  rw [Set.mem_inter_iff, mem_leftPiece, mem_rightPiece, mem_stage]
  constructor
  · rintro ⟨hU, -, j, hj, hpos⟩
    exact ⟨hU, j, hj, hpos⟩
  · rintro ⟨hU, j, hj, hpos⟩
    exact ⟨hU, fun i hi => hU i (Nat.lt_succ_of_lt hi), j, hj, hpos⟩

theorem leftPiece_subset (n k : ℕ) : leftPiece n k ⊆ stage n k := by
  rw [stage_eq_union]; exact Set.subset_union_left

theorem rightPiece_subset (n k : ℕ) : rightPiece n k ⊆ stage n k := by
  rw [stage_eq_union]; exact Set.subset_union_right

theorem stage_succ_subset_left (n k : ℕ) : stage n (k + 1) ⊆ leftPiece n k := by
  rw [← left_inter_right]; exact Set.inter_subset_left

theorem stage_succ_subset_right (n k : ℕ) : stage n (k + 1) ⊆ rightPiece n k := by
  rw [← left_inter_right]; exact Set.inter_subset_right

/-- The two pieces of the last stage are disjoint. -/
theorem left_inter_right_last (n : ℕ) : leftPiece n n ∩ rightPiece n n = ∅ := by
  rw [left_inter_right, stage_succ_eq_empty]

section Open

theorem positiveRegion_isOpen {n k : ℕ} (l : Fin k → Space n →L[ℝ] ℝ)
    (F : Finset (Finset (Fin k))) : IsOpen (positiveRegion n l F) := by
  have : positiveRegion n l F = ⋃ t ∈ F, ⋂ i ∈ t, {x : Sph n | 0 < l i x.val} := by
    ext x
    simp [positiveRegion]
  rw [this]
  exact isOpen_biUnion fun t _ => isOpen_biInter_finset fun i _ =>
    isOpen_lt continuous_const ((l i).continuous.comp continuous_subtype_val)

/-- The stage as an open subset. -/
def stageOpen (n k : ℕ) : TopologicalSpace.Opens (Sph n) :=
  ⟨stage n k, positiveRegion_isOpen _ _⟩

def leftOpen (n k : ℕ) : TopologicalSpace.Opens (Sph n) :=
  ⟨leftPiece n k, positiveRegion_isOpen _ _⟩

def rightOpen (n k : ℕ) : TopologicalSpace.Opens (Sph n) :=
  ⟨rightPiece n k, positiveRegion_isOpen _ _⟩

theorem left_sup_right (n k : ℕ) : leftOpen n k ⊔ rightOpen n k = stageOpen n k := by
  apply TopologicalSpace.Opens.ext
  change leftPiece n k ∪ rightPiece n k = stage n k
  rw [stage_eq_union]

theorem left_inf_right (n k : ℕ) : leftOpen n k ⊓ rightOpen n k = stageOpen n (k + 1) := by
  apply TopologicalSpace.Opens.ext
  change leftPiece n k ∩ rightPiece n k = stage n (k + 1)
  exact left_inter_right n k

end Open

section Centers

/-- A nonzero vector positive for every functional except the `j`-th. -/
def missingVector (n : ℕ) : Fin (n + 2) → Space n :=
  Fin.lastCases (WithLp.toLp 2 (fun _ => 1))
    (fun j => WithLp.toLp 2 (fun i => 1 - if i = j then (n : ℝ) + 2 else 0))

theorem coordFun_missingVector (n : ℕ) (j i : Fin (n + 2)) (hi : i ≠ j) :
    0 < coordFun n i (missingVector n j) := by
  induction j using Fin.lastCases with
  | last =>
      induction i using Fin.lastCases with
      | last => exact (hi rfl).elim
      | cast i =>
          rw [coordFun_castSucc]
          simp [missingVector]
  | cast j =>
      induction i using Fin.lastCases with
      | last =>
          rw [coordFun_last]
          simp only [missingVector, Fin.lastCases_castSucc]
          change 0 < -(∑ i : Fin (n + 1), (1 - if i = j then (n : ℝ) + 2 else 0))
          rw [Finset.sum_sub_distrib]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            mul_one, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
          push_cast
          linarith
      | cast i =>
          have hij : i ≠ j := fun h => hi (congrArg Fin.castSucc h)
          rw [coordFun_castSucc]
          simp only [missingVector, Fin.lastCases_castSucc]
          change 0 < 1 - if i = j then (n : ℝ) + 2 else 0
          rw [if_neg hij, sub_zero]
          norm_num

theorem missingVector_ne_zero (n : ℕ) (j : Fin (n + 2)) : missingVector n j ≠ 0 := by
  obtain ⟨i, hi⟩ : ∃ i : Fin (n + 2), i ≠ j := by
    by_cases h : j = 0
    · exact ⟨Fin.last (n + 1), by rw [h]; exact Fin.ext_iff.not.mpr (by simp)⟩
    · exact ⟨0, fun e => h e.symm⟩
  intro he
  have h := coordFun_missingVector n j i hi
  rw [he, map_zero] at h
  exact lt_irrefl _ h

/-- The unit center positive for every functional except the `j`-th. -/
def center (n : ℕ) (j : Fin (n + 2)) : Sph n :=
  ⟨‖missingVector n j‖⁻¹ • missingVector n j, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (missingVector_ne_zero n j))⟩

theorem coordFun_center (n : ℕ) (j i : Fin (n + 2)) (hi : i ≠ j) :
    0 < coordFun n i (center n j).val := by
  change 0 < coordFun n i (‖missingVector n j‖⁻¹ • missingVector n j)
  rw [map_smul, smul_eq_mul]
  exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr (missingVector_ne_zero n j)))
    (coordFun_missingVector n j i hi)

/-- `U_k` is centered at the point missing the negative-sum functional. -/
theorem leftFamily_center (n k : ℕ) (hk : k ≤ n) :
    ∀ t ∈ leftFamily n k, ∀ i ∈ t, 0 < coordFun n i (center n (Fin.last (n + 1))).val := by
  intro t ht i hi
  rw [leftFamily, Finset.mem_singleton] at ht
  subst ht
  apply coordFun_center
  intro he
  have := mem_firstIdx.mp hi
  rw [he, Fin.val_last] at this
  omega

theorem leftFamily_nonempty (n k : ℕ) : ∀ t ∈ leftFamily n k, t.Nonempty := by
  intro t ht
  rw [leftFamily, Finset.mem_singleton] at ht
  subst ht
  exact ⟨0, mem_firstIdx.mpr (Nat.succ_pos k)⟩

/-- `V_k` is centered at the point missing the `k`-th functional. -/
theorem rightFamily_center (n k : ℕ) (hk : k < n + 2) :
    ∀ t ∈ rightFamily n k, ∀ i ∈ t, 0 < coordFun n i (center n ⟨k, hk⟩).val := by
  intro t ht i hi
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ht
  apply coordFun_center
  intro he
  rcases Finset.mem_insert.mp hi with rfl | hi
  · have := mem_restIdx.mp hj
    rw [he] at this
    exact Nat.not_succ_le_self k this
  · have := mem_firstIdx.mp hi
    rw [he] at this
    exact lt_irrefl k this

theorem rightFamily_nonempty (n k : ℕ) : ∀ t ∈ rightFamily n k, t.Nonempty := by
  intro t ht
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp ht
  exact ⟨j, Finset.mem_insert_self _ _⟩

/-- A point of the stage `W_k` for `k ≤ n`. -/
theorem stage_nonempty (n k : ℕ) (hk : k ≤ n) : (stage n k).Nonempty := by
  refine ⟨center n (Fin.last (n + 1)), (mem_stage _).mpr ⟨?_, ?_⟩⟩
  · intro i hi
    apply coordFun_center
    intro he
    rw [he, Fin.val_last] at hi
    omega
  · refine ⟨⟨k, by omega⟩, le_refl _, coordFun_center _ _ _ ?_⟩
    intro he
    have := congrArg Fin.val he
    simp only [Fin.val_last] at this
    omega

theorem leftPiece_nonempty (n k : ℕ) (hk : k ≤ n) : (leftPiece n k).Nonempty :=
  ⟨center n (Fin.last (n + 1)), ⟨firstIdx n (k + 1), Finset.mem_singleton_self _,
    leftFamily_center n k hk _ (Finset.mem_singleton_self _)⟩⟩

theorem rightPiece_nonempty (n k : ℕ) (hk : k ≤ n) : (rightPiece n k).Nonempty := by
  refine ⟨center n ⟨k, by omega⟩, (mem_rightPiece _).mpr ⟨?_, ⟨k + 1, by omega⟩, le_refl _, ?_⟩⟩
  · intro i hi
    apply coordFun_center
    intro he
    rw [he] at hi
    exact lt_irrefl k hi
  · apply coordFun_center
    intro he
    have := congrArg Fin.val he
    simp only at this
    omega

end Centers

end
end Submission.Obl.hs304_hemisphere_two_region_base.Stages
