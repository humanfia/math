import Submission.Obl.hs304_as_polyhedral_refinement.Stars

namespace Submission.Obl.hs304_as_polyhedral_refinement

open Set Function Geometry

noncomputable section

/-- The standard basis realization of a finite abstract complex. -/
def standardComplex {m : ℕ} (A : PreAbstractSimplicialComplex (Fin m)) :
    SimplicialComplex ℝ (Fin m → ℝ) := by
  classical
  refine SimplicialComplex.ofAffineIndependent (A.map (fun i => Pi.single i (1 : ℝ)))
    ((Pi.linearIndependent_single_one (Fin m) ℝ).affineIndependent.range.mono ?_)
  rintro x hx
  obtain ⟨s, ⟨t, ht, rfl⟩, hx⟩ := Set.mem_iUnion₂.mp hx
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
  exact Set.mem_range_self i

theorem standardComplex_finite {m : ℕ} (A : PreAbstractSimplicialComplex (Fin m)) :
    (standardComplex A).faces.Finite := by
  classical
  exact (Set.toFinite A.faces).image _

theorem mem_basisHull {m : ℕ} (s : Finset (Fin m)) (x : Fin m → ℝ) :
    x ∈ convexHull ℝ ((s.image (fun i => Pi.single i (1 : ℝ))) : Set (Fin m → ℝ)) ↔
      (∀ i, 0 ≤ x i) ∧ (∑ i, x i) = 1 ∧ (∀ i, i ∉ s → x i = 0) := by
  classical
  have hinj : Injective (fun i : Fin m => Pi.single i (1 : ℝ)) :=
    (Pi.linearIndependent_single_one (Fin m) ℝ).injective
  constructor
  · intro hx
    obtain ⟨w, hw, hsum, hx⟩ := Finset.mem_convexHull'.mp hx
    have hsum' : ∑ i ∈ s, w (Pi.single i 1) = 1 := by
      simpa only [Finset.sum_image hinj.injOn] using hsum
    have hx' : ∑ i ∈ s, w (Pi.single i 1) • Pi.single i (1 : ℝ) = x := by
      simpa only [Finset.sum_image hinj.injOn] using hx
    have hcoord (i : Fin m) : x i = if i ∈ s then w (Pi.single i 1) else 0 := by
      rw [← hx']
      simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
    refine ⟨fun i => ?_, ?_, fun i hi => by simp [hcoord, hi]⟩
    · rw [hcoord]
      split_ifs with hi
      · exact hw _ (Finset.mem_image.mpr ⟨i, hi, rfl⟩)
      · exact le_rfl
    · simpa [hcoord] using hsum'
  · rintro ⟨hw, hsum, hz⟩
    rw [pi_eq_sum_univ' x]
    apply sum_mem_convex (convex_convexHull ℝ _) hw hsum
    intro i hi
    have his : i ∈ s := by
      by_contra his
      exact hi (hz i his)
    exact subset_convexHull ℝ _ (Finset.mem_image.mpr ⟨i, his, rfl⟩)

theorem mem_standardComplex_space {m : ℕ} (A : PreAbstractSimplicialComplex (Fin m))
    (x : Fin m → ℝ) :
    x ∈ (standardComplex A).space ↔
      (∀ i, 0 ≤ x i) ∧ (∑ i, x i) = 1 ∧
        ∃ s ∈ A.faces, ∀ i, i ∉ s → x i = 0 := by
  classical
  constructor
  · intro hx
    obtain ⟨t, ht, hx⟩ := SimplicialComplex.mem_space_iff.mp hx
    obtain ⟨s, hs, rfl⟩ := ht
    obtain ⟨hw, hsum, hz⟩ := (mem_basisHull s x).mp hx
    exact ⟨hw, hsum, s, hs, hz⟩
  · rintro ⟨hw, hsum, s, hs, hz⟩
    exact SimplicialComplex.mem_space_iff.mpr
      ⟨_, ⟨s, hs, rfl⟩, (mem_basisHull s x).mpr ⟨hw, hsum, hz⟩⟩

/-- The finite nerve only records nonempty intersections. -/
def abstractNerve {X : Type*} {m : ℕ} (U : Fin m → Set X) :
    PreAbstractSimplicialComplex (Fin m) where
  faces := {s | s.Nonempty ∧ ∃ x, ∀ i ∈ s, x ∈ U i}
  isRelLowerSet_faces := by
    rintro s ⟨hne, x, hx⟩
    exact ⟨hne, fun t hts ht => ⟨ht, x, fun i hi => hx i (hts hi)⟩⟩

def nerve {X : Type*} {m : ℕ} (U : Fin m → Set X) :
    SimplicialComplex ℝ (Fin m → ℝ) := standardComplex (abstractNerve U)

theorem nerve_mem {X : Type*} {m : ℕ} (U : Fin m → Set X) (w : Fin m → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (hx : ∃ x, ∀ i, w i ≠ 0 → x ∈ U i) : w ∈ (nerve U).space := by
  classical
  apply (mem_standardComplex_space (abstractNerve U) w).mpr
  let s := Finset.univ.filter (fun i => w i ≠ 0)
  have hne : s.Nonempty := by
    have he : ∃ i, w i ≠ 0 := by
      by_contra! h
      simp [h] at hsum
    obtain ⟨i, hi⟩ := he
    exact ⟨i, by simpa [s] using hi⟩
  obtain ⟨x, hx⟩ := hx
  refine ⟨hw, hsum, s, ⟨hne, x, ?_⟩, ?_⟩
  · intro i hi
    exact hx i (by simpa [s] using hi)
  · intro i hi
    simpa [s] using hi

theorem nerve_nonneg {X : Type*} {m : ℕ} {U : Fin m → Set X} (y : (nerve U).space)
    (i : Fin m) : 0 ≤ (y : Fin m → ℝ) i :=
  ((mem_standardComplex_space (abstractNerve U) y.val).mp y.property).1 i

theorem nerve_sum {X : Type*} {m : ℕ} {U : Fin m → Set X} (y : (nerve U).space) :
    (∑ i, (y : Fin m → ℝ) i) = 1 :=
  ((mem_standardComplex_space (abstractNerve U) y.val).mp y.property).2.1

theorem nerve_witness {X : Type*} {m : ℕ} {U : Fin m → Set X} (y : (nerve U).space) :
    ∃ x, ∀ i, (y : Fin m → ℝ) i ≠ 0 → x ∈ U i := by
  obtain ⟨_, _, s, ⟨hne, x, hx⟩, hz⟩ :=
    (mem_standardComplex_space (abstractNerve U) y.val).mp y.property
  refine ⟨x, fun i hi => hx i ?_⟩
  by_contra his
  exact hi (hz i his)

def sample {X : Type*} {m : ℕ} {U : Fin m → Set X} (y : (nerve U).space) : X :=
  (nerve_witness y).choose

theorem sample_mem {X : Type*} {m : ℕ} {U : Fin m → Set X} (y : (nerve U).space)
    (i : Fin m) (hi : (y : Fin m → ℝ) i ≠ 0) : sample y ∈ U i :=
  (nerve_witness y).choose_spec i hi

theorem nerve_exists_pos {X : Type*} {m : ℕ} {U : Fin m → Set X}
    (y : (nerve U).space) : ∃ i, 0 < (y : Fin m → ℝ) i := by
  by_contra! h
  have hz : ∀ i, (y : Fin m → ℝ) i = 0 :=
    fun i => (h i).antisymm (nerve_nonneg y i)
  have hs := nerve_sum y
  simp [hz] at hs

end

end Submission.Obl.hs304_as_polyhedral_refinement
