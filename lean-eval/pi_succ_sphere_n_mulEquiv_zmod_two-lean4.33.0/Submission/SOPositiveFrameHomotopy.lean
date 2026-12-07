import Mathlib
import Submission.CobordFlow
import Submission.SOPositiveDetApproximation
import Submission.SOStable

/-!
# Positive-frame homotopies and stable SO loop classes

A continuous family of matrices with positive determinant can be projected
rowwise to `SO(m)` by normalized Gram--Schmidt.  This file packages that
projection as a continuous map over an arbitrary parameter space and records
the consequence needed by the framed Morse-event calculation: a closed
homotopy through positive matrices preserves `loopClassZ2`.
-/

noncomputable section

open Matrix InnerProductSpace
open scoped RealInnerProductSpace unitInterval

namespace Submission

set_option autoImplicit false

/-- The Euclidean rows of a continuous matrix family vary continuously. -/
theorem continuous_matrixRows_family
    {P : Type*} [TopologicalSpace P] {m : ℕ}
    {M : P → Matrix (Fin m) (Fin m) ℝ} (hM : Continuous M)
    (i : Fin m) :
    Continuous fun p => matrixRows (M p) i := by
  have hrow : Continuous fun p => M p i :=
    (continuous_apply i).comp hM
  unfold matrixRows
  change Continuous (WithLp.toLp 2 ∘ fun p => M p i)
  exact (PiLp.continuous_toLp 2 (fun _ : Fin m => ℝ)).comp hrow

/-- Continuous normalized Gram--Schmidt projection of a positive-determinant
matrix family to the special orthogonal group. -/
def positiveMatrixSOMap
    {P : Type*} [TopologicalSpace P] {m : ℕ}
    (M : C(P, Matrix (Fin m) (Fin m) ℝ))
    (hdet : ∀ p, 0 < (M p).det) : C(P, SOGroup m) where
  toFun p := matrixGramSchmidtSO (M p) (hdet p)
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_matrix
    intro i j
    change Continuous fun p =>
      WithLp.ofLp (gramSchmidtNormed ℝ (matrixRows (M p)) i) j
    change Continuous ((EuclideanSpace.proj j) ∘ fun p =>
      gramSchmidtNormed ℝ (matrixRows (M p)) i)
    exact (EuclideanSpace.proj j).continuous.comp
      (continuous_gramSchmidtNormed_family'
        (continuous_matrixRows_family M.continuous)
        (fun p => linearIndependent_matrixRows_of_det_ne_zero
          (ne_of_gt (hdet p))) i)

@[simp] theorem positiveMatrixSOMap_coe
    {P : Type*} [TopologicalSpace P] {m : ℕ}
    (M : C(P, Matrix (Fin m) (Fin m) ℝ))
    (hdet : ∀ p, 0 < (M p).det) (p : P) :
    ((positiveMatrixSOMap M hdet p : SOGroup m) :
      Matrix (Fin m) (Fin m) ℝ) =
      rowsMatrix (gramSchmidtNormed ℝ (matrixRows (M p))) :=
  rfl

/-- Forget an `SO(m)`-valued continuous map to its underlying matrix family. -/
def SOGroupMatrixMap
    {P : Type*} [TopologicalSpace P] {m : ℕ}
    (Q : C(P, SOGroup m)) : C(P, Matrix (Fin m) (Fin m) ℝ) where
  toFun p := (Q p : Matrix (Fin m) (Fin m) ℝ)
  continuous_toFun := continuous_SOGroup_val.comp Q.continuous

@[simp] theorem SOGroupMatrixMap_apply
    {P : Type*} [TopologicalSpace P] {m : ℕ}
    (Q : C(P, SOGroup m)) (p : P) :
    SOGroupMatrixMap Q p = (Q p : Matrix (Fin m) (Fin m) ℝ) :=
  rfl

/-- Gram--Schmidt is an exact retraction on a continuous `SO(m)` family. -/
@[simp] theorem positiveMatrixSOMap_SOGroupMatrixMap
    {P : Type*} [TopologicalSpace P] {m : ℕ}
    (Q : C(P, SOGroup m)) :
    positiveMatrixSOMap (SOGroupMatrixMap Q)
      (fun p => SOGroup_det_pos (Q p)) = Q := by
  apply ContinuousMap.ext
  intro p
  exact matrixGramSchmidtSO_of_SOGroup (Q p)

/-- Equality of raw matrices gives equality after positive Gram--Schmidt,
independently of the positivity proofs. -/
theorem positiveMatrixSOMap_eq_of_eq
    {P : Type*} [TopologicalSpace P] {m : ℕ}
    (M : C(P, Matrix (Fin m) (Fin m) ℝ))
    (hdet : ∀ p, 0 < (M p).det) {p q : P} (hpq : M p = M q) :
    positiveMatrixSOMap M hdet p = positiveMatrixSOMap M hdet q := by
  exact matrixGramSchmidtSO_congr hpq (hdet p) (hdet q)

/-- A closed positive raw-matrix loop projects to a closed loop in `SO(m)`. -/
theorem positiveMatrixSOMap_closed
    {m : ℕ} (M : C(I, Matrix (Fin m) (Fin m) ℝ))
    (hdet : ∀ p, 0 < (M p).det) (hclosed : M 0 = M 1) :
    positiveMatrixSOMap M hdet 0 = positiveMatrixSOMap M hdet 1 :=
  positiveMatrixSOMap_eq_of_eq M hdet hclosed

/-- Project a homotopy through positive-determinant matrices to a homotopy in
the special orthogonal group. -/
def positiveMatrixSOHomotopy
    {P : Type*} [TopologicalSpace P] {m : ℕ}
    {M₀ M₁ : C(P, Matrix (Fin m) (Fin m) ℝ)}
    (H : ContinuousMap.Homotopy M₀ M₁)
    (hdet₀ : ∀ p, 0 < (M₀ p).det)
    (hdet₁ : ∀ p, 0 < (M₁ p).det)
    (hdetH : ∀ q, 0 < (H q).det) :
    ContinuousMap.Homotopy
      (positiveMatrixSOMap M₀ hdet₀)
      (positiveMatrixSOMap M₁ hdet₁) where
  toContinuousMap := positiveMatrixSOMap H.toContinuousMap hdetH
  map_zero_left p :=
    matrixGramSchmidtSO_congr (H.map_zero_left p)
      (hdetH (0, p)) (hdet₀ p)
  map_one_left p :=
    matrixGramSchmidtSO_congr (H.map_one_left p)
      (hdetH (1, p)) (hdet₁ p)

/-- Closed tracks in a positive matrix homotopy remain closed after the
Gram--Schmidt projection. -/
theorem positiveMatrixSOHomotopy_closed
    {P : Type*} [TopologicalSpace P] {m : ℕ}
    {M₀ M₁ : C(P, Matrix (Fin m) (Fin m) ℝ)}
    (H : ContinuousMap.Homotopy M₀ M₁)
    (hdet₀ : ∀ p, 0 < (M₀ p).det)
    (hdet₁ : ∀ p, 0 < (M₁ p).det)
    (hdetH : ∀ q, 0 < (H q).det)
    {p q : P} (hpq : ∀ s : I, H (s, p) = H (s, q)) (s : I) :
    positiveMatrixSOHomotopy H hdet₀ hdet₁ hdetH (s, p) =
      positiveMatrixSOHomotopy H hdet₀ hdet₁ hdetH (s, q) := by
  exact matrixGramSchmidtSO_congr (hpq s)
    (hdetH (s, p)) (hdetH (s, q))

/-- The stable frame-loop class is invariant under any closed homotopy through
positive-determinant raw frame matrices. -/
theorem loopClassZ2_positiveMatrixHomotopy_congr
    {m : ℕ}
    {M₀ M₁ : C(I, Matrix (Fin m) (Fin m) ℝ)}
    (H : ContinuousMap.Homotopy M₀ M₁)
    (hdet₀ : ∀ p, 0 < (M₀ p).det)
    (hdet₁ : ∀ p, 0 < (M₁ p).det)
    (hdetH : ∀ q, 0 < (H q).det)
    (hclosed₀ : M₀ 0 = M₀ 1)
    (hclosed₁ : M₁ 0 = M₁ 1)
    (hclosedH : ∀ s : I, H (s, 0) = H (s, 1)) :
    loopClassZ2 (positiveMatrixSOMap M₀ hdet₀)
        (positiveMatrixSOMap_closed M₀ hdet₀ hclosed₀) =
      loopClassZ2 (positiveMatrixSOMap M₁ hdet₁)
        (positiveMatrixSOMap_closed M₁ hdet₁ hclosed₁) := by
  exact loopClassZ2_congr
    (positiveMatrixSOMap_closed M₀ hdet₀ hclosed₀)
    (positiveMatrixSOMap_closed M₁ hdet₁ hclosed₁)
    (positiveMatrixSOHomotopy H hdet₀ hdet₁ hdetH)
    (positiveMatrixSOHomotopy_closed H hdet₀ hdet₁ hdetH hclosedH)

end Submission
