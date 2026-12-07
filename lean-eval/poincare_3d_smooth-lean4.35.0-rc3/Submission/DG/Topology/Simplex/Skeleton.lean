-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Simplex/SupportFace.lean, DifferentialGeometry/Topology/Simplex/Skeleton.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Convex.StdSimplex
import Submission.DG.Topology.Simplex.Coordinates
import Submission.DG.Topology.Simplex.BoundaryRetraction

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Simplex/SupportFace.lean ======
section


noncomputable section

open Convexity.StdSimplex

namespace DifferentialGeometry.Simplex

variable {ι : Type*} [Fintype ι]

def supportFace (s : Finset ι) : Set (coordinateSet ℝ ι) :=
  {p | ∀ i, i ∉ s → p i = 0}

@[simp]
theorem mem_supportFace (s : Finset ι) (p : coordinateSet ℝ ι) :
    p ∈ supportFace s ↔ ∀ i, i ∉ s → p i = 0 := Iff.rfl

theorem isClosed_supportFace (s : Finset ι) : IsClosed (supportFace s) := by
  have h : supportFace s = ⋂ (i : ι) (_ : i ∉ s), {p : coordinateSet ℝ ι | p i = 0} := by
    ext p
    simp [supportFace]
  rw [h]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦
    isClosed_eq ((continuous_apply i).comp continuous_subtype_val) continuous_const

theorem supportFace_mono {s t : Finset ι} (h : s ⊆ t) : supportFace s ⊆ supportFace t :=
  fun _ hp i hi ↦ hp i (fun his ↦ hi (h his))

@[simp]
theorem supportFace_inter [DecidableEq ι] (s t : Finset ι) :
    supportFace (s ∩ t) = supportFace s ∩ supportFace t := by
  classical
  ext p
  constructor
  · intro hp
    exact ⟨fun i hi ↦ hp i (by simp [hi]), fun i hi ↦ hp i (by simp [hi])⟩
  · rintro ⟨hs, ht⟩ i hi
    by_cases his : i ∈ s
    · exact ht i (fun hit ↦ hi (Finset.mem_inter.mpr ⟨his, hit⟩))
    · exact hs i his

theorem map_subtype_val_apply_mem (s : Finset ι) (p : coordinateSet ℝ s) (i : s) :
    (coordinateMap Subtype.val p) i.val = p i := by
  classical
  change FunOnFinite.linearMap ℝ ℝ Subtype.val p i.val = p i
  rw [FunOnFinite.linearMap_apply_apply]
  simp only [Subtype.val_inj, Finset.filter_eq', Finset.mem_univ, ite_true, Finset.sum_singleton]

theorem map_subtype_val_apply_notMem (s : Finset ι) (p : coordinateSet ℝ s) (i : ι)
    (hi : i ∉ s) : (coordinateMap Subtype.val p) i = 0 := by
  classical
  change FunOnFinite.linearMap ℝ ℝ Subtype.val p i = 0
  rw [FunOnFinite.linearMap_apply_apply]
  apply Finset.sum_eq_zero
  intro j hj
  exact (hi ((Finset.mem_filter.mp hj).2 ▸ j.property)).elim

def supportFaceInsert (s : Finset ι) : C(coordinateSet ℝ s, supportFace s) :=
  ⟨fun p ↦ ⟨coordinateMap Subtype.val p, map_subtype_val_apply_notMem s p⟩,
    (continuous_coordinateMap Subtype.val).subtype_mk _⟩

def supportFaceRestrict (s : Finset ι) : C(supportFace s, coordinateSet ℝ s) :=
  ⟨fun p ↦ ⟨fun i ↦ p.val i.val, ⟨fun i ↦ p.val.property.1 _, by
      classical
      rw [Finset.sum_coe_sort]
      exact (Finset.sum_subset (Finset.subset_univ s) (fun i _ hi ↦ p.property i hi)).trans
        p.val.property.2⟩⟩,
    (continuous_pi fun i ↦ (continuous_apply i.val).comp
      (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _⟩

@[simp]
theorem supportFaceRestrict_supportFaceInsert (s : Finset ι) (p : coordinateSet ℝ s) :
    supportFaceRestrict s (supportFaceInsert s p) = p := by
  apply Subtype.ext
  funext i
  exact map_subtype_val_apply_mem s p i

@[simp]
theorem supportFaceInsert_supportFaceRestrict (s : Finset ι) (p : supportFace s) :
    supportFaceInsert s (supportFaceRestrict s p) = p := by
  classical
  apply Subtype.ext
  apply Subtype.ext
  funext i
  by_cases hi : i ∈ s
  · exact map_subtype_val_apply_mem s (supportFaceRestrict s p) ⟨i, hi⟩
  · exact (map_subtype_val_apply_notMem s _ i hi).trans (p.property i hi).symm

def supportFaceHomeomorph (s : Finset ι) : coordinateSet ℝ s ≃ₜ supportFace s where
  toFun := supportFaceInsert s
  invFun := supportFaceRestrict s
  left_inv := supportFaceRestrict_supportFaceInsert s
  right_inv := supportFaceInsert_supportFaceRestrict s
  continuous_toFun := (supportFaceInsert s).continuous
  continuous_invFun := (supportFaceRestrict s).continuous

@[simp]
theorem supportFaceHomeomorph_apply_val (s : Finset ι) (p : coordinateSet ℝ s) :
    (supportFaceHomeomorph s p).val = coordinateMap Subtype.val p := rfl

@[simp]
theorem supportFaceHomeomorph_symm_apply (s : Finset ι) (p : supportFace s) (i : s) :
    (supportFaceHomeomorph s).symm p i = p.val i.val := rfl

end DifferentialGeometry.Simplex
end
end
-- ====== end DifferentialGeometry/Topology/Simplex/SupportFace.lean ======

-- ====== begin DifferentialGeometry/Topology/Simplex/Skeleton.lean ======
section


noncomputable section

open Convexity.StdSimplex

namespace DifferentialGeometry.Simplex

variable (ι : Type*) [Fintype ι]

def skeleton (k : ℕ) : Set (coordinateSet ℝ ι) :=
  {p | ∃ s : Finset ι, s.card ≤ k + 1 ∧ p ∈ supportFace s}

variable {ι}

theorem skeleton_mono {k l : ℕ} (h : k ≤ l) : skeleton ι k ⊆ skeleton ι l := by
  rintro p ⟨s, hs, hp⟩
  exact ⟨s, hs.trans (Nat.add_le_add_right h 1), hp⟩

theorem supportFace_subset_skeleton {k : ℕ} {s : Finset ι} (h : s.card ≤ k + 1) :
    supportFace s ⊆ skeleton ι k := fun _ hp ↦ ⟨s, h, hp⟩

theorem isClosed_skeleton (k : ℕ) : IsClosed (skeleton ι k) := by
  classical
  have h : skeleton ι k = ⋃ s : {s : Finset ι // s.card ≤ k + 1}, supportFace s.val := by
    ext p
    simp only [skeleton, Set.mem_ofPred_eq, Set.mem_iUnion, Subtype.exists, exists_prop]
  rw [h]
  exact isClosed_iUnion_of_finite fun s ↦ isClosed_supportFace s.val

theorem mem_skeleton_of_zero_coordinate {k : ℕ} {s : Finset ι}
    (hs : s.card ≤ k + 2) {p : coordinateSet ℝ ι} (hp : p ∈ supportFace s)
    {i : ι} (hi : i ∈ s) (hpi : p i = 0) : p ∈ skeleton ι k := by
  classical
  refine ⟨s.erase i, ?_, ?_⟩
  · rw [Finset.card_erase_of_mem hi]
    omega
  · intro j hj
    by_cases hji : j = i
    · simpa [hji] using hpi
    · exact hp j (fun hjs ↦ hj (Finset.mem_erase.mpr ⟨hji, hjs⟩))

theorem supportFaceRestrict_mem_boundary_iff_mem_skeleton {k : ℕ} {s : Finset ι}
    (hs : s.card = k + 2) (p : supportFace s) :
    supportFaceRestrict s p ∈ boundary s ↔ p.val ∈ skeleton ι k := by
  classical
  constructor
  · rintro ⟨i, hi⟩
    exact mem_skeleton_of_zero_coordinate hs.le p.property i.property hi
  · rintro ⟨r, hr, hp⟩
    have hnot : ¬ s ⊆ r := by
      intro h
      have hc := Finset.card_le_card h
      omega
    obtain ⟨i, his, hir⟩ := Finset.not_subset.mp hnot
    exact ⟨⟨i, his⟩, hp i hir⟩

theorem supportFace_inter_subset_skeleton {k : ℕ} {s t : Finset ι}
    (hs : s.card = k + 2) (ht : t.card = k + 2) (hne : s ≠ t) :
    supportFace s ∩ supportFace t ⊆ skeleton ι k := by
  classical
  rintro p ⟨hps, hpt⟩
  have hnot : ¬ s ⊆ t := by
    intro h
    exact hne (Finset.eq_of_subset_of_card_le h (by omega))
  obtain ⟨i, his, hit⟩ := Finset.not_subset.mp hnot
  exact mem_skeleton_of_zero_coordinate hs.le hps his (hpt i hit)

theorem skeleton_succ_eq_union (k : ℕ) :
    skeleton ι (k + 1) = skeleton ι k ∪
      ⋃ s : {s : Finset ι // s.card = k + 2}, supportFace s.val := by
  ext p
  constructor
  · rintro ⟨s, hs, hp⟩
    by_cases h : s.card ≤ k + 1
    · exact Or.inl ⟨s, h, hp⟩
    · exact Or.inr (Set.mem_iUnion.mpr ⟨⟨s, by omega⟩, hp⟩)
  · rintro (hp | hp)
    · exact skeleton_mono (Nat.le_succ k) hp
    · obtain ⟨s, hp⟩ := Set.mem_iUnion.mp hp
      exact ⟨s.val, by omega, hp⟩

theorem skeleton_eq_univ {k : ℕ} (h : Fintype.card ι ≤ k + 1) :
    skeleton ι k = Set.univ := by
  classical
  apply Set.eq_univ_of_forall
  intro p
  refine ⟨Finset.univ, ?_, ?_⟩
  · simpa using h
  · intro i hi
    exact (hi (Finset.mem_univ i)).elim

end DifferentialGeometry.Simplex

namespace DifferentialGeometry.Simplex

variable {ι : Type*} [Fintype ι]

theorem mem_skeleton_iff_exists_supportFace_card_eq {k : ℕ}
    (hk : k + 1 ≤ Fintype.card ι) {p : coordinateSet ℝ ι} :
    p ∈ skeleton ι k ↔ ∃ s : Finset ι, s.card = k + 1 ∧ p ∈ supportFace s := by
  constructor
  · intro hp
    obtain ⟨s, hs, hp⟩ := hp
    obtain ⟨t, hst, ht⟩ := Finset.exists_superset_card_eq hs hk
    exact ⟨t, ht, supportFace_mono hst hp⟩
  · rintro ⟨s, hs, hp⟩
    exact supportFace_subset_skeleton hs.le hp

theorem skeleton_eq_iUnion_supportFace_card_eq {k : ℕ}
    (hk : k + 1 ≤ Fintype.card ι) :
    skeleton ι k = ⋃ s : {s : Finset ι // s.card = k + 1}, supportFace s.val := by
  ext p
  rw [mem_skeleton_iff_exists_supportFace_card_eq hk]
  simp only [Set.mem_iUnion, Subtype.exists, exists_prop]

end DifferentialGeometry.Simplex
end
end
-- ====== end DifferentialGeometry/Topology/Simplex/Skeleton.lean ======
