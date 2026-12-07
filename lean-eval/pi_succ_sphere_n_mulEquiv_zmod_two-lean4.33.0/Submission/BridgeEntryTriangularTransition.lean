import Mathlib
import Submission.FrameGaugeDictionary
import Submission.SOBlockStable

/-!
# The `SO` factor of a triangular jet comparison, and its `ℤ/2` class

`BridgeEntryTriangularDatum` reduced the bridge side to: on every canonical
round circle, the first jets of the two presentations are related by

`D Y(p) = S(p) ∘ A(p) ∘ D X(p)`

with `S(p) ∈ SO(m+2)` and `A(p)` upper triangular with positive diagonal — the
Gram--Schmidt factorization of the transition automorphism, both factors of
which are smooth unconditionally.  What remains is that the loop traced by the
`SO` factor is `ℤ/2`-null.

This file identifies that class.  The two inputs are

* **triangular loops are null** (`loopClassZ2_gsQLoop_eq_zero_of_upperTriangular`):
  the straight-line path `s ↦ 1 - s • (1 - A)` stays upper triangular with
  positive diagonal, hence of positive determinant, so `gsSO` carries it to a
  free homotopy from the constant loop to the Gram--Schmidt loop of `A`.  This
  is the loop-class analogue of
  `PolarDecompositionCLM.bijective_one_sub_smul_of_upperTriangular`, and it is
  the reason the triangular currency loses nothing: a triangular distortion is
  invisible to the frame class;
* **the frame dictionary** (`FrameGaugeDictionary.loopClassZ2_frameSOLoop_of_comparison`),
  which converts a comparison of intrinsic frame row matrices into a shift of
  the `ℤ/2` frame class.

Combining them:

`loopClassZ2 (frame loop of Y) = loopClassZ2 S + loopClassZ2 (frame loop of X)`

(`loopClassZ2_frameSOLoop_of_triangularJet`), i.e.

**the `SO` factor of the transition is null exactly when the two presentations
have the same frame class along the circle**
(`loopClassZ2_eq_zero_iff_frameSOLoop_eq`).

Main results:

* `det_pos_of_upperTriangular`, `triPath_*` — the triangular straight-line path;
* `loopClassZ2_gsQLoop_eq_zero_of_upperTriangular`;
* `normalBlock_mul`, `normalBlock_one_upper`, `normalBlock_one_diag_pos`,
  `gsQLoop_normalBlock_SO` — the tangent-normal block calculus;
* `loopClassZ2_frameSOLoop_of_triangularJet` — the identification of the `SO`
  factor class;
* `loopClassZ2_eq_zero_of_triangularJet` — nullity from equality of the two
  frame loop classes.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

noncomputable section

namespace Submission
namespace BridgeEntryTriangularTransition

open Matrix FrameGaugeDictionary
open scoped unitInterval Matrix

variable {k : ℕ}

/-! ## Determinant of an upper-triangular matrix with positive diagonal -/

/-- An upper-triangular matrix with positive diagonal has positive
determinant. -/
theorem det_pos_of_upperTriangular {M : Matrix (Fin k) (Fin k) ℝ}
    (hupper : ∀ i j : Fin k, j < i → M i j = 0)
    (hdiag : ∀ i : Fin k, 0 < M i i) : 0 < M.det := by
  rw [Matrix.det_of_upperTriangular hupper]
  exact Finset.prod_pos fun i _ => hdiag i

/-- The matrix of a composite gauge is the product of the matrices. -/
theorem clmMatrix_comp
    (Φ Ψ : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k)) :
    PolarDecompositionCLM.clmMatrix (Φ.comp Ψ)
      = PolarDecompositionCLM.clmMatrix Φ * PolarDecompositionCLM.clmMatrix Ψ := by
  have h := PolarDecompositionCLM.toEuclideanCLM_mul
    (PolarDecompositionCLM.clmMatrix Φ) (PolarDecompositionCLM.clmMatrix Ψ)
  rw [PolarDecompositionCLM.toEuclideanCLM_clmMatrix,
    PolarDecompositionCLM.toEuclideanCLM_clmMatrix] at h
  rw [← h, PolarDecompositionCLM.clmMatrix_toEuclideanCLM]

/-! ## The straight-line path to a triangular matrix -/

/-- The straight-line path from the identity matrix to `M`. -/
def triPath (M : Matrix (Fin k) (Fin k) ℝ) (s : ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  (1 : Matrix (Fin k) (Fin k) ℝ) -
    s • ((1 : Matrix (Fin k) (Fin k) ℝ) - M)

theorem triPath_apply (M : Matrix (Fin k) (Fin k) ℝ) (s : ℝ) (i j : Fin k) :
    triPath M s i j =
      (1 : Matrix (Fin k) (Fin k) ℝ) i j -
        s * ((1 : Matrix (Fin k) (Fin k) ℝ) i j - M i j) := rfl

@[simp] theorem triPath_zero (M : Matrix (Fin k) (Fin k) ℝ) :
    triPath M 0 = 1 := by
  rw [triPath, zero_smul, sub_zero]

@[simp] theorem triPath_one (M : Matrix (Fin k) (Fin k) ℝ) :
    triPath M 1 = M := by
  rw [triPath, one_smul, sub_sub_cancel]

theorem triPath_upper {M : Matrix (Fin k) (Fin k) ℝ}
    (hupper : ∀ i j : Fin k, j < i → M i j = 0) (s : ℝ) (i j : Fin k)
    (hij : j < i) : triPath M s i j = 0 := by
  rw [triPath_apply, Matrix.one_apply_ne (ne_of_gt hij), hupper i j hij]
  ring

theorem triPath_diag {M : Matrix (Fin k) (Fin k) ℝ} (s : ℝ) (i : Fin k) :
    triPath M s i i = 1 - s + s * M i i := by
  rw [triPath_apply, Matrix.one_apply_eq]
  ring

theorem triPath_diag_pos {M : Matrix (Fin k) (Fin k) ℝ}
    (hdiag : ∀ i : Fin k, 0 < M i i) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (i : Fin k) : 0 < triPath M s i i := by
  rw [triPath_diag]
  have hMi : 0 < M i i := hdiag i
  rcases eq_or_lt_of_le hs1 with heq | hlt
  · subst heq
    simpa using hMi
  · have h1 : 0 < 1 - s := by linarith
    have h2 : 0 ≤ s * M i i := mul_nonneg hs0 hMi.le
    linarith

theorem triPath_det_pos {M : Matrix (Fin k) (Fin k) ℝ}
    (hupper : ∀ i j : Fin k, j < i → M i j = 0)
    (hdiag : ∀ i : Fin k, 0 < M i i) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    0 < (triPath M s).det :=
  det_pos_of_upperTriangular (fun i j hij => triPath_upper hupper s i j hij)
    (fun i => triPath_diag_pos hdiag hs0 hs1 i)

/-! ## Triangular loops are `ℤ/2`-null -/

theorem gsSO_one : gsSO (1 : Matrix (Fin k) (Fin k) ℝ) = 1 := by
  have h : ((1 : SOGroup k) : Matrix (Fin k) (Fin k) ℝ)
      = (1 : Matrix (Fin k) (Fin k) ℝ) := rfl
  rw [← h, gsSO_coe_SOGroup]

/-- **A loop of upper-triangular matrices with positive diagonal has vanishing
`ℤ/2` Gram--Schmidt class.**

This is why the triangular currency is admissible: the unobstructed factor of
the transition automorphism, however large, contributes nothing to the frame
class.  It is the loop-class counterpart of
`PolarDecompositionCLM.bijective_one_sub_smul_of_upperTriangular`, and it uses
neither positive definiteness nor any norm bound. -/
theorem loopClassZ2_gsQLoop_eq_zero_of_upperTriangular
    (A : I → Matrix (Fin k) (Fin k) ℝ)
    (hAcont : ∀ i j, Continuous fun t => A t i j)
    (hupper : ∀ (t : I) (i j : Fin k), j < i → A t i j = 0)
    (hdiag : ∀ (t : I) (i : Fin k), 0 < A t i i)
    (hAdet : ∀ t, 0 < (A t).det)
    (hAloop : A 0 = A 1) :
    loopClassZ2 (gsQLoop A hAcont hAdet)
      (gsQLoop_closed A hAcont hAdet hAloop) = 0 := by
  have h0 : ((0 : I) : ℝ) = 0 := rfl
  have h1 : ((1 : I) : ℝ) = 1 := rfl
  have hPcont : ∀ i j : Fin k,
      Continuous fun z : I × I => triPath (A z.2) ((z.1 : ℝ)) i j := by
    intro i j
    have hs : Continuous fun z : I × I => ((z.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have ha : Continuous fun z : I × I => A z.2 i j :=
      (hAcont i j).comp continuous_snd
    have hrw : (fun z : I × I => triPath (A z.2) ((z.1 : ℝ)) i j)
        = fun z : I × I => (1 : Matrix (Fin k) (Fin k) ℝ) i j -
            (z.1 : ℝ) * ((1 : Matrix (Fin k) (Fin k) ℝ) i j - A z.2 i j) := by
      funext z
      exact triPath_apply (A z.2) ((z.1 : ℝ)) i j
    rw [hrw]
    exact continuous_const.sub (hs.mul (continuous_const.sub ha))
  have hPdet : ∀ z : I × I, 0 < (triPath (A z.2) ((z.1 : ℝ))).det := fun z =>
    triPath_det_pos (fun i j hij => hupper z.2 i j hij) (fun i => hdiag z.2 i)
      (unitInterval.nonneg z.1) (unitInterval.le_one z.1)
  have hHcont : Continuous fun z : I × I => gsSO (triPath (A z.2) ((z.1 : ℝ))) :=
    continuous_gsSO (fun z : I × I => triPath (A z.2) ((z.1 : ℝ))) hPcont hPdet
  have hkey : loopClassZ2 (ContinuousMap.const I (1 : SOGroup k)) rfl
      = loopClassZ2 (gsQLoop A hAcont hAdet)
          (gsQLoop_closed A hAcont hAdet hAloop) := by
    refine loopClassZ2_congr rfl (gsQLoop_closed A hAcont hAdet hAloop)
      { toFun := fun z : I × I => gsSO (triPath (A z.2) ((z.1 : ℝ)))
        continuous_toFun := hHcont
        map_zero_left := ?_
        map_one_left := ?_ } ?_
    · intro t
      show gsSO (triPath (A t) (((0 : I) : ℝ))) = (1 : SOGroup k)
      rw [h0, triPath_zero, gsSO_one]
    · intro t
      show gsSO (triPath (A t) (((1 : I) : ℝ))) = gsSO (A t)
      rw [h1, triPath_one]
    · intro s
      show gsSO (triPath (A 0) ((s : ℝ))) = gsSO (triPath (A 1) ((s : ℝ)))
      rw [hAloop]
  rw [← hkey, loopClassZ2_const]

/-! ## The tangent-normal block calculus -/

section Block

variable {n : ℕ}

/-- The tangent-normal block is multiplicative, with the tangent entry sitting
entirely in the left factor. -/
theorem normalBlock_mul (eps : ℝ) (S D : Matrix (Fin n) (Fin n) ℝ) :
    normalBlock eps (S * D) = normalBlock eps S * normalBlock (1 : ℝ) D := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
  · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
    · simp
    · simp
  · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
    · simp
    · simp [Matrix.mul_apply]

/-- The tangent-normal block of an upper-triangular matrix is upper
triangular. -/
theorem normalBlock_one_upper {D : Matrix (Fin n) (Fin n) ℝ}
    (hupper : ∀ i j : Fin n, j < i → D i j = 0) (i j : Fin (n + 1))
    (hij : j < i) : normalBlock (1 : ℝ) D i j = 0 := by
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
  · exact absurd hij (by simp)
  · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
    · exact normalBlock_succ_zero (1 : ℝ) D i'
    · rw [normalBlock_succ_succ]
      exact hupper i' j' (Fin.succ_lt_succ_iff.mp hij)

/-- The tangent-normal block of a positive-diagonal matrix has positive
diagonal. -/
theorem normalBlock_one_diag_pos {D : Matrix (Fin n) (Fin n) ℝ}
    (hdiag : ∀ i : Fin n, 0 < D i i) (i : Fin (n + 1)) :
    0 < normalBlock (1 : ℝ) D i i := by
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
  · rw [normalBlock_zero_zero]
    exact one_pos
  · rw [normalBlock_succ_succ]
    exact hdiag i'

/-- The tangent-normal block of a special-orthogonal matrix is the stable
block embedding. -/
theorem normalBlock_one_SOGroup (Q : SOGroup n) :
    normalBlock (1 : ℝ) ((Q : Matrix (Fin n) (Fin n) ℝ))
      = ((SmoothSOGauge.blockSO Q : SOGroup (n + 1)) :
          Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) := rfl

theorem gsSO_normalBlock_one_SOGroup (Q : SOGroup n) :
    gsSO (normalBlock (1 : ℝ) ((Q : Matrix (Fin n) (Fin n) ℝ)))
      = SmoothSOGauge.blockSO Q := by
  rw [normalBlock_one_SOGroup, gsSO_coe_SOGroup]

theorem det_normalBlock_one_SOGroup_pos (Q : SOGroup n) :
    0 < (normalBlock (1 : ℝ) ((Q : Matrix (Fin n) (Fin n) ℝ))).det := by
  rw [normalBlock_one_SOGroup]
  exact SOGroup_det_pos _

theorem continuous_normalBlock_one_of_entries {T : Type*} [TopologicalSpace T]
    {D : T → Matrix (Fin n) (Fin n) ℝ}
    (hD : ∀ i j, Continuous fun t => D t i j) (i j : Fin (n + 1)) :
    Continuous fun t => normalBlock (1 : ℝ) (D t) i j := by
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
  · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
    · exact continuous_const
    · exact continuous_const
  · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
    · exact continuous_const
    · exact hD i' j'

/-- The blocked-up matrix loop of a continuous `SO(n)` loop. -/
def normalBlockLoop (S : C(I, SOGroup n)) (t : I) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  normalBlock (1 : ℝ) ((S t : SOGroup n) : Matrix (Fin n) (Fin n) ℝ)

theorem continuous_normalBlockLoop (S : C(I, SOGroup n)) (i j : Fin (n + 1)) :
    Continuous fun t => normalBlockLoop S t i j :=
  continuous_normalBlock_one_of_entries
    (fun a b => (continuous_apply b).comp
      ((continuous_apply a).comp
        (continuous_subtype_val.comp S.continuous))) i j

theorem det_normalBlockLoop_pos (S : C(I, SOGroup n)) (t : I) :
    0 < (normalBlockLoop S t).det :=
  det_normalBlock_one_SOGroup_pos (S t)

theorem normalBlockLoop_loop {S : C(I, SOGroup n)} (hSloop : S 0 = S 1) :
    normalBlockLoop S 0 = normalBlockLoop S 1 := by
  show normalBlock (1 : ℝ) ((S 0 : SOGroup n) : Matrix (Fin n) (Fin n) ℝ)
    = normalBlock (1 : ℝ) ((S 1 : SOGroup n) : Matrix (Fin n) (Fin n) ℝ)
  rw [hSloop]

/-- **A loop of `SO(n)` matrices, blocked up, has the same `ℤ/2` class.** -/
theorem loopClassZ2_gsQLoop_normalBlockLoop (hn : 3 ≤ n) (S : C(I, SOGroup n))
    (hSloop : S 0 = S 1) :
    loopClassZ2
        (gsQLoop (normalBlockLoop S) (continuous_normalBlockLoop S)
          (det_normalBlockLoop_pos S))
        (gsQLoop_closed (normalBlockLoop S) (continuous_normalBlockLoop S)
          (det_normalBlockLoop_pos S) (normalBlockLoop_loop hSloop))
      = loopClassZ2 S hSloop := by
  have hsame : gsQLoop (normalBlockLoop S) (continuous_normalBlockLoop S)
      (det_normalBlockLoop_pos S) = blockLoop S := by
    refine ContinuousMap.ext fun t => ?_
    show gsSO (normalBlock (1 : ℝ) ((S t : SOGroup n) :
      Matrix (Fin n) (Fin n) ℝ)) = SmoothSOGauge.blockSO (S t)
    exact gsSO_normalBlock_one_SOGroup (S t)
  rw [loopClassZ2_congr_fun _ (blockLoop_closed hSloop) hsame]
  exact loopClassZ2_blockLoop hn S hSloop

end Block

/-! ## The `SO` factor class of a triangular jet comparison -/

section LevelSets

variable {n : ℕ}

/-- **The class of the `SO` factor of a triangular jet comparison.**

Along a loop in the common regular set of two framed presentations, suppose the
first jets are related by a transition whose matrix factors as `S · A` with `S`
special orthogonal and `A` upper triangular with positive diagonal — that is,
by the Gram--Schmidt factorization of the transition automorphism — and suppose
the tangent fields agree.  Then the `ℤ/2` frame class of `Y` along the loop is
the class of `X` shifted by the class of the `SO` factor alone: the triangular
factor is invisible. -/
theorem loopClassZ2_frameSOLoop_of_triangularComparison (hn : 3 ≤ n)
    (X Y : FramedLevelSet n) (γ : I → EuclideanSpace ℝ (Fin (n + 1)))
    (hγc : Continuous γ) (hX : ∀ t, γ t ∈ regularSet X.g)
    (hY : ∀ t, γ t ∈ regularSet Y.g) (hloop : γ 0 = γ 1)
    (S : C(I, SOGroup n)) (hSloop : S 0 = S 1)
    (A : I → Matrix (Fin n) (Fin n) ℝ)
    (hAcont : ∀ i j, Continuous fun t => A t i j)
    (hupper : ∀ (t : I) (i j : Fin n), j < i → A t i j = 0)
    (hdiag : ∀ (t : I) (i : Fin n), 0 < A t i i)
    (hAloop : A 0 = A 1)
    (hcomp : ∀ t, rowsMatrix (frameAt Y (γ t))
      = normalBlock (1 : ℝ)
          (((S t : SOGroup n) : Matrix (Fin n) (Fin n) ℝ) * A t) *
        rowsMatrix (frameAt X (γ t))) :
    loopClassZ2 (frameSOLoop Y γ hγc hY) (frameSOLoop_closed Y γ hγc hY hloop)
      = loopClassZ2 S hSloop
        + loopClassZ2 (frameSOLoop X γ hγc hX)
            (frameSOLoop_closed X γ hγc hX hloop) := by
  -- the two block loops and their regularity
  have hBScont := continuous_normalBlockLoop S
  have hBSdet := det_normalBlockLoop_pos S
  have hBSloop := normalBlockLoop_loop hSloop
  have hBAcont := continuous_normalBlock_one_of_entries (n := n) hAcont
  have hBAupper : ∀ (t : I) (i j : Fin (n + 1)), j < i →
      normalBlock (1 : ℝ) (A t) i j = 0 := fun t i j hij =>
    normalBlock_one_upper (fun a b hab => hupper t a b hab) i j hij
  have hBAdiag : ∀ (t : I) (i : Fin (n + 1)),
      0 < normalBlock (1 : ℝ) (A t) i i := fun t i =>
    normalBlock_one_diag_pos (fun a => hdiag t a) i
  have hBAdet : ∀ t : I, 0 < (normalBlock (1 : ℝ) (A t)).det := fun t =>
    det_pos_of_upperTriangular (fun i j hij => hBAupper t i j hij)
      (fun i => hBAdiag t i)
  have hBAloop : (fun t : I => normalBlock (1 : ℝ) (A t)) 0
      = (fun t : I => normalBlock (1 : ℝ) (A t)) 1 := by
    show normalBlock (1 : ℝ) (A 0) = normalBlock (1 : ℝ) (A 1)
    rw [hAloop]
  -- the product loop
  have hGcont : ∀ i j, Continuous fun t : I =>
      (normalBlockLoop S t * normalBlock (1 : ℝ) (A t)) i j := by
    intro i j
    have hrw : (fun t : I =>
        (normalBlockLoop S t * normalBlock (1 : ℝ) (A t)) i j)
        = fun t : I => ∑ l : Fin (n + 1),
            normalBlockLoop S t i l * normalBlock (1 : ℝ) (A t) l j := by
      funext t
      exact Matrix.mul_apply
    rw [hrw]
    exact continuous_finsetSum _ fun l _ => (hBScont i l).mul (hBAcont l j)
  have hGdet : ∀ t : I,
      0 < (normalBlockLoop S t * normalBlock (1 : ℝ) (A t)).det := by
    intro t
    rw [Matrix.det_mul]
    exact mul_pos (hBSdet t) (hBAdet t)
  have hGloop : (fun t : I => normalBlockLoop S t * normalBlock (1 : ℝ) (A t)) 0
      = (fun t : I => normalBlockLoop S t * normalBlock (1 : ℝ) (A t)) 1 := by
    show normalBlockLoop S 0 * normalBlock (1 : ℝ) (A 0)
      = normalBlockLoop S 1 * normalBlock (1 : ℝ) (A 1)
    rw [hBSloop, hAloop]
  have hGeq : ∀ t, rowsMatrix (frameAt Y (γ t))
      = (normalBlockLoop S t * normalBlock (1 : ℝ) (A t)) *
        rowsMatrix (frameAt X (γ t)) := by
    intro t
    rw [show normalBlockLoop S t * normalBlock (1 : ℝ) (A t)
        = normalBlock (1 : ℝ)
            (((S t : SOGroup n) : Matrix (Fin n) (Fin n) ℝ) * A t) from
      (normalBlock_mul (1 : ℝ) _ _).symm]
    exact hcomp t
  -- the dictionary
  rw [loopClassZ2_frameSOLoop_of_comparison X Y γ hγc hX hY hloop
    (fun t => normalBlockLoop S t * normalBlock (1 : ℝ) (A t))
    hGcont hGdet hGloop hGeq]
  congr 1
  -- split the product class
  rw [loopClassZ2_gsQLoop_mul (normalBlockLoop S)
    (fun t => normalBlock (1 : ℝ) (A t))
    hBScont hBAcont hBSdet hBAdet hGcont hGdet hBSloop hBAloop hGloop,
    loopClassZ2_gsQLoop_eq_zero_of_upperTriangular
      (fun t => normalBlock (1 : ℝ) (A t)) hBAcont hBAupper hBAdiag hBAdet
      hBAloop,
    add_zero]
  exact loopClassZ2_gsQLoop_normalBlockLoop hn S hSloop

/-- **The `SO` factor is null exactly when the two frame loop classes agree.**
This is the precise form of the remaining bridge-side obligation: everything
about the distortion has been eliminated. -/
theorem loopClassZ2_eq_zero_of_triangularComparison (hn : 3 ≤ n)
    (X Y : FramedLevelSet n) (γ : I → EuclideanSpace ℝ (Fin (n + 1)))
    (hγc : Continuous γ) (hX : ∀ t, γ t ∈ regularSet X.g)
    (hY : ∀ t, γ t ∈ regularSet Y.g) (hloop : γ 0 = γ 1)
    (S : C(I, SOGroup n)) (hSloop : S 0 = S 1)
    (A : I → Matrix (Fin n) (Fin n) ℝ)
    (hAcont : ∀ i j, Continuous fun t => A t i j)
    (hupper : ∀ (t : I) (i j : Fin n), j < i → A t i j = 0)
    (hdiag : ∀ (t : I) (i : Fin n), 0 < A t i i)
    (hAloop : A 0 = A 1)
    (hcomp : ∀ t, rowsMatrix (frameAt Y (γ t))
      = normalBlock (1 : ℝ)
          (((S t : SOGroup n) : Matrix (Fin n) (Fin n) ℝ) * A t) *
        rowsMatrix (frameAt X (γ t)))
    (hclass : loopClassZ2 (frameSOLoop Y γ hγc hY)
        (frameSOLoop_closed Y γ hγc hY hloop)
      = loopClassZ2 (frameSOLoop X γ hγc hX)
          (frameSOLoop_closed X γ hγc hX hloop)) :
    loopClassZ2 S hSloop = 0 := by
  have h := loopClassZ2_frameSOLoop_of_triangularComparison hn X Y γ hγc hX hY
    hloop S hSloop A hAcont hupper hdiag hAloop hcomp
  rw [hclass] at h
  have h' : loopClassZ2 S hSloop +
      loopClassZ2 (frameSOLoop X γ hγc hX)
        (frameSOLoop_closed X γ hγc hX hloop) -
      loopClassZ2 (frameSOLoop X γ hγc hX)
        (frameSOLoop_closed X γ hγc hX hloop) =
      loopClassZ2 (frameSOLoop X γ hγc hX)
        (frameSOLoop_closed X γ hγc hX hloop) -
      loopClassZ2 (frameSOLoop X γ hγc hX)
        (frameSOLoop_closed X γ hγc hX hloop) := by
    rw [← h]
  simpa using h'

/-! ## From a jet factorization to the frame comparison -/

/-- The frame comparison matrix produced by a triangular jet factorization and
an agreement of the tangent fields. -/
theorem rowsMatrix_frameAt_eq_of_triangularJet
    (X Y : FramedLevelSet n) (p : EuclideanSpace ℝ (Fin (n + 1)))
    (Q : SOGroup n)
    (Aop : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hjet : fderiv ℝ Y.g p =
      ((SOFrameGauge.toCLM Q).comp Aop).comp (fderiv ℝ X.g p))
    (htau : tauField Y.g p = tauField X.g p) :
    rowsMatrix (frameAt Y p)
      = normalBlock (1 : ℝ)
          (((Q : Matrix (Fin n) (Fin n) ℝ)) *
            PolarDecompositionCLM.clmMatrix Aop) *
        rowsMatrix (frameAt X p) := by
  have hmat : PolarDecompositionCLM.clmMatrix
      ((SOFrameGauge.toCLM Q).comp Aop)
      = ((Q : Matrix (Fin n) (Fin n) ℝ)) *
        PolarDecompositionCLM.clmMatrix Aop := by
    have hQ : PolarDecompositionCLM.clmMatrix (SOFrameGauge.toCLM Q)
        = ((Q : Matrix (Fin n) (Fin n) ℝ)) :=
      PolarDecompositionCLM.clmMatrix_toEuclideanCLM _
    rw [clmMatrix_comp, hQ]
  have h := rowsMatrix_frameAt_eq_normalBlock_mul X Y p
    ((SOFrameGauge.toCLM Q).comp Aop) hjet (1 : ℝ) (by rw [htau, one_smul])
  rw [h, hmat]

end LevelSets

end BridgeEntryTriangularTransition
end Submission
