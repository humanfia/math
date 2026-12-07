import Submission.CubeModels
import Submission.PolytopeFaces

noncomputable section

namespace Submission.CubeFaces

open LeanEval.Geometry.SchlafliClassification
open Submission.CubeModels
open Submission.PolytopeFaces

open scoped Topology

/-- The coordinate box before transport to Euclidean space. -/
def functionBox (d : ℕ) : Set (Fin d → ℝ) :=
  Set.univ.pi fun _ => Set.Icc (-1 : ℝ) 1

/-- A functional on Euclidean space pulled back to coordinate functions. -/
noncomputable def objective {d : ℕ}
    (l : StrongDual ℝ
      (LeanEval.Geometry.SchlafliClassification.E d)) :
    (Fin d → ℝ) →ₗ[ℝ] ℝ :=
  l.toLinearMap.comp
    (EuclideanSpace.equiv (Fin d) ℝ).symm.toLinearMap

@[simp]
theorem objective_apply {d : ℕ}
    (l : StrongDual ℝ
      (LeanEval.Geometry.SchlafliClassification.E d))
    (x : Fin d → ℝ) :
    objective l x = l (functionToEuclidean d x) :=
  rfl

/-- The `i`th standard coordinate function. -/
def coordinateBasis {d : ℕ} (i : Fin d) : Fin d → ℝ :=
  fun j => if i = j then 1 else 0

/-- The coefficient of a pulled-back functional in one coordinate. -/
noncomputable def coefficient {d : ℕ}
    (l : StrongDual ℝ
      (LeanEval.Geometry.SchlafliClassification.E d))
    (i : Fin d) : ℝ :=
  objective l (fun j => if i = j then 1 else 0)

theorem objective_eq_sum {d : ℕ}
    (l : StrongDual ℝ
      (LeanEval.Geometry.SchlafliClassification.E d))
    (x : Fin d → ℝ) :
    objective l x = ∑ i, x i * coefficient l i := by
  simpa [coefficient, smul_eq_mul] using
    (objective l).pi_apply_eq_sum_univ x

/-- The maximizing endpoint selected by the sign of a coefficient. -/
noncomputable def preferredSign {d : ℕ}
    (l : StrongDual ℝ
      (LeanEval.Geometry.SchlafliClassification.E d))
    (i : Fin d) : ℝ :=
  if 0 ≤ coefficient l i then 1 else -1

theorem preferredSign_mem_signs {d : ℕ}
    (l : StrongDual ℝ
      (LeanEval.Geometry.SchlafliClassification.E d))
    (i : Fin d) :
    preferredSign l i ∈ ({-1, 1} : Set ℝ) := by
  by_cases h : 0 ≤ coefficient l i
  · simp [preferredSign, h]
  · simp [preferredSign, h]

theorem preferredSign_mem_Icc {d : ℕ}
    (l : StrongDual ℝ
      (LeanEval.Geometry.SchlafliClassification.E d))
    (i : Fin d) :
    preferredSign l i ∈ Set.Icc (-1 : ℝ) 1 := by
  have h := preferredSign_mem_signs l i
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  rcases h with h | h <;> rw [h] <;> norm_num

theorem objective_le_preferredSign {d : ℕ}
    (l : StrongDual ℝ
      (LeanEval.Geometry.SchlafliClassification.E d))
    {x : Fin d → ℝ} (hx : x ∈ functionBox d) :
    objective l x ≤ objective l (preferredSign l) := by
  rw [objective_eq_sum, objective_eq_sum]
  apply Finset.sum_le_sum
  intro i hi
  have hxi : x i ∈ Set.Icc (-1 : ℝ) 1 :=
    (Set.mem_univ_pi.mp hx) i
  by_cases hc : 0 ≤ coefficient l i
  · rw [preferredSign]
    simp only [if_pos hc, one_mul]
    exact mul_le_of_le_one_left hc hxi.2
  · have hc' : coefficient l i ≤ 0 :=
      le_of_lt (lt_of_not_ge hc)
    rw [preferredSign]
    simp only [if_neg hc, neg_mul]
    nlinarith [hxi.1]

theorem objective_update {d : ℕ}
    (l : StrongDual ℝ
      (LeanEval.Geometry.SchlafliClassification.E d))
    (x : Fin d → ℝ) (i : Fin d) (z : ℝ) :
    objective l (Function.update x i z) =
      objective l x + (z - x i) * coefficient l i := by
  classical
  change
    objective l (Function.update x i z) =
      objective l x +
        (z - x i) *
          objective l (fun j => if i = j then 1 else 0)
  have hupdate :
      Function.update x i z =
        x + (z - x i) •
          (fun j => if i = j then (1 : ℝ) else 0) := by
    ext j
    by_cases hji : j = i
    · subst j
      simp
    · have hij : i ≠ j := Ne.symm hji
      simp [Function.update, hji, hij]
  rw [hupdate, map_add, map_smul]
  simp only [smul_eq_mul]

theorem update_mem_functionBox {d : ℕ}
    {x : Fin d → ℝ} (hx : x ∈ functionBox d)
    (i : Fin d) {z : ℝ} (hz : z ∈ Set.Icc (-1 : ℝ) 1) :
    Function.update x i z ∈ functionBox d := by
  rw [functionBox, Set.mem_univ_pi] at hx ⊢
  intro j
  by_cases hji : j = i
  · subst j
    simpa using hz
  · simpa [Function.update, hji] using hx j

/-- A point of the box maximizes a functional exactly when every coordinate
with nonzero coefficient is the uniquely maximizing endpoint. -/
theorem box_maximizer_iff {d : ℕ}
    (l : StrongDual ℝ
      (LeanEval.Geometry.SchlafliClassification.E d))
    {x : Fin d → ℝ} (hx : x ∈ functionBox d) :
    (∀ y ∈ functionBox d, objective l y ≤ objective l x) ↔
      ∀ i, coefficient l i ≠ 0 → x i = preferredSign l i := by
  constructor
  · intro hmax i hcoeff
    have hupdate :=
      hmax (Function.update x i (preferredSign l i))
        (update_mem_functionBox hx i (preferredSign_mem_Icc l i))
    rw [objective_update] at hupdate
    have hxi : x i ∈ Set.Icc (-1 : ℝ) 1 :=
      (Set.mem_univ_pi.mp hx) i
    by_cases hc : 0 ≤ coefficient l i
    · have hcpos : 0 < coefficient l i :=
        lt_of_le_of_ne hc (Ne.symm hcoeff)
      rw [preferredSign, if_pos hc] at hupdate ⊢
      nlinarith [hxi.2]
    · have hcneg : coefficient l i < 0 :=
        lt_of_not_ge hc
      rw [preferredSign, if_neg hc] at hupdate ⊢
      nlinarith [hxi.1]
  · intro hfixed y hy
    rw [objective_eq_sum, objective_eq_sum]
    apply Finset.sum_le_sum
    intro i hi
    by_cases hzero : coefficient l i = 0
    · simp [hzero]
    rw [hfixed i hzero]
    have hyi : y i ∈ Set.Icc (-1 : ℝ) 1 :=
      (Set.mem_univ_pi.mp hy) i
    by_cases hc : 0 ≤ coefficient l i
    · rw [preferredSign, if_pos hc]
      simpa only [one_mul] using
        mul_le_of_le_one_left hc hyi.2
    · have hcneg : coefficient l i < 0 :=
        lt_of_not_ge hc
      rw [preferredSign, if_neg hc]
      nlinarith [hyi.1]

/-- Coordinates on which a functional vanishes, hence which remain free
on its maximizing face. -/
noncomputable def freeCoords {d : ℕ}
    (l : StrongDual ℝ
      (LeanEval.Geometry.SchlafliClassification.E d)) :
    Finset (Fin d) :=
  Finset.univ.filter fun i => coefficient l i = 0

@[simp]
theorem mem_freeCoords {d : ℕ}
    (l : StrongDual ℝ
      (LeanEval.Geometry.SchlafliClassification.E d))
    (i : Fin d) :
    i ∈ freeCoords l ↔ coefficient l i = 0 := by
  classical
  simp [freeCoords]

/-- A coordinate face: coordinates in `free` range over the interval,
while all other coordinates are fixed at `base`. -/
def coordinateFace {d : ℕ} (free : Finset (Fin d))
    (base : Fin d → ℝ) : Set (Fin d → ℝ) :=
  Set.univ.pi fun i =>
    if i ∈ free then Set.Icc (-1 : ℝ) 1 else {base i}

theorem mem_coordinateFace_iff {d : ℕ}
    {free : Finset (Fin d)} {base x : Fin d → ℝ}
    (hbase : ∀ i, base i ∈ Set.Icc (-1 : ℝ) 1) :
    x ∈ coordinateFace free base ↔
      x ∈ functionBox d ∧
        ∀ i, i ∉ free → x i = base i := by
  classical
  rw [coordinateFace, functionBox]
  simp only [Set.mem_univ_pi]
  constructor
  · intro hx
    constructor
    · intro i
      by_cases hi : i ∈ free
      · simpa [hi] using hx i
      · have hxi : x i ∈ ({base i} : Set ℝ) := by
          simpa [hi] using hx i
        simpa only [Set.mem_singleton_iff] using
          (hxi ▸ hbase i)
    · intro i hi
      simpa [hi] using hx i
  · rintro ⟨hbox, hfixed⟩ i
    by_cases hi : i ∈ free
    · simpa [hi] using hbox i
    · simp [hi, hfixed i hi]

/-- The maximizers of a functional on the box form the corresponding
coordinate face. -/
theorem boxMaximizers_eq_coordinateFace {d : ℕ}
    (l : StrongDual ℝ
      (LeanEval.Geometry.SchlafliClassification.E d)) :
    {x ∈ functionBox d |
        ∀ y ∈ functionBox d, objective l y ≤ objective l x} =
      coordinateFace (freeCoords l) (preferredSign l) := by
  ext x
  rw [Set.mem_setOf_eq,
    mem_coordinateFace_iff (preferredSign_mem_Icc l)]
  constructor
  · rintro ⟨hx, hmax⟩
    refine ⟨hx, ?_⟩
    intro i hi
    exact (box_maximizer_iff l hx).mp hmax i
      (mt (mem_freeCoords l i).mpr hi)
  · rintro ⟨hx, hfixed⟩
    refine ⟨hx, (box_maximizer_iff l hx).mpr ?_⟩
    intro i hcoeff
    exact hfixed i (mt (mem_freeCoords l i).mp hcoeff)

private theorem euclideanMaximizers_eq_image {d : ℕ}
    (l : StrongDual ℝ
      (LeanEval.Geometry.SchlafliClassification.E d)) :
    {z ∈ (cube d).toSet |
        ∀ w ∈ (cube d).toSet, l w ≤ l z} =
      functionToEuclidean d ''
        {x ∈ functionBox d |
          ∀ y ∈ functionBox d, objective l y ≤ objective l x} := by
  rw [cube_toSet]
  ext z
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hmax⟩
    refine ⟨x, ⟨hx, ?_⟩, rfl⟩
    intro y hy
    exact hmax (functionToEuclidean d y) ⟨y, hy, rfl⟩
  · rintro ⟨x, ⟨hx, hmax⟩, rfl⟩
    refine ⟨⟨x, hx, rfl⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact hmax y hy

/-- Data describing a cube face by its free coordinates and fixed signs. -/
structure FaceDescription {d : ℕ}
    (F : Set (LeanEval.Geometry.SchlafliClassification.E d)) where
  free : Finset (Fin d)
  base : Fin d → ℝ
  base_sign : ∀ i, base i ∈ ({-1, 1} : Set ℝ)
  face_eq :
    F = functionToEuclidean d '' coordinateFace free base

theorem exists_faceDescription {d : ℕ}
    {F : Set (LeanEval.Geometry.SchlafliClassification.E d)}
    (hF : (cube d).IsFace F) :
    Nonempty (FaceDescription F) := by
  rcases hF.1 hF.2 with ⟨l, hface⟩
  refine ⟨{
    free := freeCoords l
    base := preferredSign l
    base_sign := preferredSign_mem_signs l
    face_eq := ?_ }⟩
  calc
    F = {z ∈ (cube d).toSet |
        ∀ w ∈ (cube d).toSet, l w ≤ l z} :=
      hface
    _ = functionToEuclidean d ''
        {x ∈ functionBox d |
          ∀ y ∈ functionBox d, objective l y ≤ objective l x} :=
      euclideanMaximizers_eq_image l
    _ = functionToEuclidean d ''
        coordinateFace (freeCoords l) (preferredSign l) := by
      rw [boxMaximizers_eq_coordinateFace]

end Submission.CubeFaces
