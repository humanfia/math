module

public import Mathlib
import all LeanPool.HopfProblem.Hurewicz.HigherHurewicz2

-- Adapted from session x0095's o031 branch, BasedClasses.lean, preserved in
-- merged/o031/x0095. The horn retraction and its gluing are used directly;
-- the filling criterion below uses rational cocycle values instead of classes.
-- Private simplex and boundary APIs come from LeanPool.HopfProblem,
-- Hurewicz/HigherHurewicz1.lean, HigherHurewicz2.lean and SecondHurewicz.lean.

namespace Submission.Obl.hs304_polyhedral_primary_obstruction.Horn

open Mathoverflow1973 SecondHurewicz.SimplyConnected HigherHurewicz.SimplexGeometry
open scoped unitInterval

noncomputable section

variable {Y : Type} [TopologicalSpace Y] {y : Y}

def hornMin {m : ℕ} (x : FirstHurewicz.Simplex (m + 1)) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun j : Fin (m + 1) => x j.succ)

theorem hornMin_le {m : ℕ} (x : FirstHurewicz.Simplex (m + 1)) (j : Fin (m + 1)) :
    hornMin x ≤ x j.succ :=
  Finset.inf'_le _ (Finset.mem_univ j)

theorem hornMin_nonneg {m : ℕ} (x : FirstHurewicz.Simplex (m + 1)) : 0 ≤ hornMin x :=
  Finset.le_inf' _ _ fun j _ => SimplexSet.zero_le x j.succ

theorem exists_hornMin_eq {m : ℕ} (x : FirstHurewicz.Simplex (m + 1)) :
    ∃ j : Fin (m + 1), x j.succ = hornMin x := by
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun j : Fin (m + 1) => x j.succ)
  exact ⟨j, hj.symm⟩

theorem continuous_hornMin (m : ℕ) : Continuous (hornMin (m := m)) :=
  Continuous.finset_inf'_apply _ fun j _ => (continuous_apply j.succ).comp continuous_subtype_val

/-- Coordinates of the horn retraction. -/
def hornRetractFun {m : ℕ} (x : FirstHurewicz.Simplex (m + 1)) : Fin (m + 2) → ℝ :=
  Fin.cases (x 0 + (m + 1) * hornMin x) (fun j => x j.succ - hornMin x)

theorem hornRetractFun_mem {m : ℕ} (x : FirstHurewicz.Simplex (m + 1)) :
    hornRetractFun x ∈ FirstHurewicz.Simplex (m + 1) := by
  refine ⟨fun i => ?_, ?_⟩
  · cases i using Fin.cases with
    | zero =>
      simp only [hornRetractFun, Fin.cases_zero]
      have := SimplexSet.zero_le x 0
      have := hornMin_nonneg x
      positivity
    | succ j =>
      simp only [hornRetractFun, Fin.cases_succ]
      linarith [hornMin_le x j]
  · rw [Fin.sum_univ_succ]
    simp only [hornRetractFun, Fin.cases_zero, Fin.cases_succ]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have h := SimplexSet.sum_eq_one x
    rw [Fin.sum_univ_succ] at h
    push_cast
    linarith

/-- The retraction of `Δᵐ⁺¹` onto the union of its faces through the vertex `0`. -/
def hornRetract (m : ℕ) : C(FirstHurewicz.Simplex (m + 1), FirstHurewicz.Simplex (m + 1)) where
  toFun x := ⟨hornRetractFun x, hornRetractFun_mem x⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    cases i using Fin.cases with
    | zero =>
      simp only [hornRetractFun, Fin.cases_zero]
      exact ((continuous_apply 0).comp continuous_subtype_val).add
        (continuous_const.mul (continuous_hornMin m))
    | succ j =>
      simp only [hornRetractFun, Fin.cases_succ]
      exact ((continuous_apply j.succ).comp continuous_subtype_val).sub (continuous_hornMin m)

theorem hornRetract_apply_succ {m : ℕ} (x : FirstHurewicz.Simplex (m + 1)) (j : Fin (m + 1)) :
    hornRetract m x j.succ = x j.succ - hornMin x := rfl

theorem hornRetract_mem_boundary {m : ℕ} (x : FirstHurewicz.Simplex (m + 1)) :
    hornRetract m x ∈ simplexBoundary (m + 1) := by
  obtain ⟨j, hj⟩ := exists_hornMin_eq x
  exact ⟨j.succ, by rw [hornRetract_apply_succ, hj, sub_self]⟩

theorem hornRetract_of_mem {m : ℕ} {x : FirstHurewicz.Simplex (m + 1)} {j : Fin (m + 1)}
    (hj : x j.succ = 0) : hornRetract m x = x := by
  have hmin : hornMin x = 0 :=
    le_antisymm (hj ▸ hornMin_le x j) (hornMin_nonneg x)
  apply Subtype.ext
  funext i
  change hornRetractFun x i = x i
  cases i using Fin.cases with
  | zero => simp [hornRetractFun, hmin]
  | succ k => simp [hornRetractFun, hmin]

/-- The horn retraction, as a map to the boundary. -/
def hornRetractB (m : ℕ) : C(FirstHurewicz.Simplex (m + 1), SimplexBoundary (m + 1)) where
  toFun x := ⟨hornRetract m x, hornRetract_mem_boundary x⟩
  continuous_toFun := (hornRetract m).continuous.subtype_mk _

/-! ### Gluing based simplices on the boundary of a simplex -/

theorem mem_boundary_of_face_eq {m : ℕ} {i j : Fin (m + 2)} (hij : i ≠ j)
    {s t : FirstHurewicz.Simplex m}
    (hst : FirstHurewicz.simplexFace m i s = FirstHurewicz.simplexFace m j t) :
    s ∈ simplexBoundary m := by
  obtain ⟨j', hj'⟩ := Fin.exists_succAbove_eq (Ne.symm hij)
  refine ⟨j', ?_⟩
  have h := congrArg (fun p : FirstHurewicz.Simplex (m + 1) => p j) hst
  simp only [FirstHurewicz.simplexFace_apply_self] at h
  rw [← hj', FirstHurewicz.simplexFace_apply_succAbove] at h
  exact h

/-- A family of face homotopies which is constant `y` on the boundaries is compatible. -/
theorem faceCompatible_of_boundary {m : ℕ} (F : Fin (m + 2) → C(I × FirstHurewicz.Simplex m, Y))
    (hF : ∀ i (r : I), ∀ s ∈ simplexBoundary m, F i (r, s) = y) : FaceCompatible F := by
  intro i j s t hst r
  by_cases hij : i = j
  · subst hij
    rw [simplexFace_injective m i hst]
  · rw [hF i r s (mem_boundary_of_face_eq hij hst),
      hF j r t (mem_boundary_of_face_eq (Ne.symm hij) hst.symm)]

/-- Time-constant face family of based simplices. -/
def faceFamily {m : ℕ} (τ : Fin (m + 2) → BasedSimplex m y) :
    Fin (m + 2) → C(I × FirstHurewicz.Simplex m, Y) :=
  fun i => (τ i).val.comp ContinuousMap.snd

theorem faceFamily_compatible {m : ℕ} (τ : Fin (m + 2) → BasedSimplex m y) :
    FaceCompatible (faceFamily τ) :=
  faceCompatible_of_boundary _ fun i _ s hs => (τ i).property s hs

/-- The map on the boundary of `Δᵐ⁺¹` given by based simplices on its faces. -/
def boundaryMap {m : ℕ} (τ : Fin (m + 2) → BasedSimplex m y) : C(SimplexBoundary (m + 1), Y) :=
  (glueFaceHomotopies (faceFamily τ) (faceFamily_compatible τ)).comp
    ((ContinuousMap.const _ (0 : I)).prodMk (ContinuousMap.id _))

theorem boundaryMap_face {m : ℕ} (τ : Fin (m + 2) → BasedSimplex m y) (i : Fin (m + 2))
    (s : FirstHurewicz.Simplex m) :
    boundaryMap τ (simplexFaceBoundary m i s) = (τ i).val s := by
  change glueFaceHomotopies (faceFamily τ) (faceFamily_compatible τ)
    (0, simplexFaceBoundary m i s) = _
  rw [glueFaceHomotopies_face]
  rfl

/-- The constant based simplex. -/
def constBased (m : ℕ) (y : Y) : BasedSimplex m y :=
  ⟨ContinuousMap.const _ y, fun _ _ => rfl⟩

/-! ### Horn filling -/

/-- Fill the horn given by based simplices on the faces `1, …, m + 1`. -/
def hornFill {m : ℕ} (τ : Fin (m + 1) → BasedSimplex m y) : C(FirstHurewicz.Simplex (m + 1), Y) :=
  (boundaryMap (Fin.cases (constBased m y) τ)).comp (hornRetractB m)

theorem hornFill_face {m : ℕ} (τ : Fin (m + 1) → BasedSimplex m y) (i : Fin (m + 2))
    (s : FirstHurewicz.Simplex m) (hs : i = 0 → s ∈ simplexBoundary m) :
    hornFill τ (FirstHurewicz.simplexFace m i s) =
      (Fin.cases (motive := fun _ => BasedSimplex m y) (constBased m y) τ i).val s := by
  have hfix : hornRetract m (FirstHurewicz.simplexFace m i s) = FirstHurewicz.simplexFace m i s := by
    cases i using Fin.cases with
    | zero =>
      obtain ⟨j, hj⟩ := hs rfl
      apply hornRetract_of_mem (j := j)
      rw [show (j.succ : Fin (m + 2)) = (0 : Fin (m + 2)).succAbove j from
        (Fin.zero_succAbove j).symm, FirstHurewicz.simplexFace_apply_succAbove]
      exact hj
    | succ k => exact hornRetract_of_mem (FirstHurewicz.simplexFace_apply_self m k.succ s)
  have : hornRetractB m (FirstHurewicz.simplexFace m i s) = simplexFaceBoundary m i s :=
    Subtype.ext hfix
  change boundaryMap _ (hornRetractB m (FirstHurewicz.simplexFace m i s)) = _
  rw [this, boundaryMap_face]

theorem hornFill_face_succ {m : ℕ} (τ : Fin (m + 1) → BasedSimplex m y) (i : Fin (m + 1))
    (s : FirstHurewicz.Simplex m) : hornFill τ (FirstHurewicz.simplexFace m i.succ s) = (τ i).val s :=
  hornFill_face τ i.succ s (fun h => absurd h (Fin.succ_ne_zero i))

/-- The horn filler has its codimension-two skeleton at `y`. -/
def hornFillBased {m : ℕ} (τ : Fin (m + 1) → BasedSimplex m y) : BasedSimplexBoundary (m + 1) y :=
  BasedSimplexBoundary.ofFaces (hornFill τ) (by
    intro i s hs
    change hornFill τ (FirstHurewicz.simplexFace m i s) = y
    rw [hornFill_face τ i s (fun _ => hs)]
    exact (Fin.cases (motive := fun _ => BasedSimplex m y) (constBased m y) τ i).property s hs)

theorem hornFillBased_face_succ {m : ℕ} (τ : Fin (m + 1) → BasedSimplex m y) (i : Fin (m + 1)) :
    basedSimplexBoundaryFace (hornFillBased τ) i.succ = τ i := by
  apply Subtype.ext
  ext s
  exact hornFill_face_succ τ i s


theorem hornFill_comp_face_succ {m : ℕ} (τ : Fin (m + 1) → BasedSimplex m y)
    (i : Fin (m + 1)) :
    (hornFill τ).comp (FirstHurewicz.simplexFace m i.succ) = (τ i).val := by
  ext s
  exact hornFill_face_succ τ i s

/-- Based faces bound a simplex when their alternating cocycle values sum to zero
and the cocycle distinguishes their relative homotopy classes. -/
theorem exists_fill_of_cocycle_sum {m : ℕ}
    (cval : FirstHurewicz.SingularSimplex Y m → ℚ)
    (hc : ∀ G : FirstHurewicz.SingularSimplex Y (m + 1),
      (∑ i : Fin (m + 2), (-1 : ℚ) ^ i.val *
        cval (G.comp (FirstHurewicz.simplexFace m i))) = 0)
    (hclass : ∀ τ₀ τ₁ : BasedSimplex m y, cval τ₀.val = cval τ₁.val →
      Nonempty (τ₀.val.HomotopyRel τ₁.val (simplexBoundary m)))
    (τ : Fin (m + 2) → BasedSimplex m y)
    (hsum : (∑ i : Fin (m + 2), (-1 : ℚ) ^ i.val * cval (τ i).val) = 0) :
    ∃ G : C(FirstHurewicz.Simplex (m + 1), Y),
      ∀ i s, G (FirstHurewicz.simplexFace m i s) = (τ i).val s := by
  let G₀ := hornFillBased (fun i : Fin (m + 1) => τ i.succ)
  have hrel := hc G₀.val
  rw [Fin.sum_univ_succ] at hrel hsum
  simp only [G₀, hornFillBased, BasedSimplexBoundary.ofFaces, hornFill_comp_face_succ,
    Fin.val_zero, pow_zero, one_mul] at hrel
  simp only [Fin.val_zero, pow_zero, one_mul] at hsum
  have hvalue : cval (basedSimplexBoundaryFace G₀ 0).val = cval (τ 0).val := by
    exact add_right_cancel (hrel.trans hsum.symm)
  obtain ⟨R⟩ := hclass (basedSimplexBoundaryFace G₀ 0) (τ 0) hvalue
  let F : Fin (m + 2) → C(I × FirstHurewicz.Simplex m, Y) :=
    Fin.cases R.toHomotopy.toContinuousMap (fun i => (τ i.succ).val.comp ContinuousMap.snd)
  have hF : FaceCompatible F := by
    refine faceCompatible_of_boundary (y := y) F (fun i t s hs => ?_)
    cases i using Fin.cases with
    | zero =>
      change R (t, s) = y
      rw [R.eq_fst t hs]
      exact (basedSimplexBoundaryFace G₀ 0).property s hs
    | succ i => exact (τ i.succ).property s hs
  have hzero : ∀ b : SimplexBoundary (m + 1),
      glueFaceHomotopies F hF (0, b) = G₀.val b := by
    refine glueFaceHomotopies_zero F hF G₀.val (fun i s => ?_)
    cases i using Fin.cases with
    | zero =>
      change R (0, s) = _
      rw [R.apply_zero]
      rfl
    | succ i =>
      change (τ i.succ).val s = hornFill _ (FirstHurewicz.simplexFace m i.succ s)
      exact (hornFill_face_succ (fun j : Fin (m + 1) => τ j.succ) i s).symm
  let E := extendBoundaryHomotopy G₀.val (glueFaceHomotopies F hF) hzero
  refine ⟨E.comp ((ContinuousMap.const _ (1 : I)).prodMk (ContinuousMap.id _)), fun i s => ?_⟩
  change E (1, FirstHurewicz.simplexFace m i s) = _
  rw [extendBoundaryHomotopy_face]
  change glueFaceHomotopies F hF (1, simplexFaceBoundary m i s) = _
  rw [glueFaceHomotopies_face]
  cases i using Fin.cases with
  | zero =>
    change R (1, s) = _
    exact R.apply_one s
  | succ i => rfl

end

end Submission.Obl.hs304_polyhedral_primary_obstruction.Horn
