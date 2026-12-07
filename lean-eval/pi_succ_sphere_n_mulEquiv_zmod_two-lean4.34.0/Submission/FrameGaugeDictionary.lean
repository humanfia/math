import Mathlib
import Submission.GramSchmidtTriangular
import Submission.Delta
import Submission.PolarDecompositionCLM

/-!
# The frame dictionary: a change of the transition matrix shifts the frame class

`Submission.frameLoop` (`LevelFrame.lean:319`) is the rowwise normalized
Gram--Schmidt matrix of the intrinsic frame `frameAt X = (τ, ∇g₀, …, ∇g_{n-1})`,
and `TamedField.orbitFrameClass` (`Delta.lean:384`) is its `ℤ/2` class.  When two
framed presentations `X`, `Y` share a fiber and their derivatives differ by an
invertible codomain gauge, the row matrices of their intrinsic frames differ by
left multiplication by a fixed invertible matrix.  Gram--Schmidt is **not**
equivariant under left multiplication, so the two frame matrices do *not* differ
by that matrix; but their `ℤ/2` classes do differ by its class, and that is what
this file proves.

The engine is:

* `loopClassZ2_gsQLoop_mul` — for continuous loops `G`, `A` of matrices of
  positive determinant,

  `loopClassZ2 (Q ∘ (G · A)) = loopClassZ2 (Q ∘ G) + loopClassZ2 (Q ∘ A)`,

  where `Q = Submission.matrixGramSchmidtSO` is the rowwise Gram--Schmidt
  retraction of the positive-determinant matrices onto `SO(k)`.  The proof is a
  homotopy: `A` is deformed to its own orthonormalization through the
  straight-line frame homotopy of `Submission.GramSchmidtTriangular`, which stays
  a positively oriented basis because in the Gram--Schmidt gauge its matrix is
  lower triangular with positive diagonal; at the end of the deformation the
  right-equivariance `matrixGramSchmidtSO_mul_SOGroup` applies exactly.

Applied to level sets:

* `gradVec_eq_sum_of_fderiv_comp` — the transition matrix acts on the gradient
  rows on the left;
* `frameComparisonMatrix`, `rowsMatrix_frameAt_eq_comparison_mul` — the
  comparison matrix of two frames at a point;
* `loopClassZ2_frameLoop_eq` — **the dictionary**: along a loop in the common
  fiber, the `ℤ/2` class of the Gram--Schmidt frame loop of `Y` is the class of
  the frame loop of `X` plus the class of the Gram--Schmidt orthogonalization of
  the comparison loop.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

noncomputable section

namespace Submission
namespace FrameGaugeDictionary

open Matrix InnerProductSpace GramSchmidtTriangular
open scoped RealInnerProductSpace Matrix Topology unitInterval

variable {k : ℕ}

/-! ## Gram--Schmidt is a right `O(k)`-equivariant retraction -/

theorem matrixGramSchmidtSO_congr {M N : Matrix (Fin k) (Fin k) ℝ}
    (hM : 0 < M.det) (hN : 0 < N.det) (h : M = N) :
    matrixGramSchmidtSO M hM = matrixGramSchmidtSO N hN := by
  subst h
  rfl

theorem matrixGramSchmidtSO_mul_SOGroup (M : Matrix (Fin k) (Fin k) ℝ)
    (hM : 0 < M.det) (Q : SOGroup k)
    (hMQ : 0 < (M * (Q : Matrix (Fin k) (Fin k) ℝ)).det) :
    matrixGramSchmidtSO (M * (Q : Matrix (Fin k) (Fin k) ℝ)) hMQ
      = matrixGramSchmidtSO M hM * Q := by
  have hQorth : (Q : Matrix (Fin k) (Fin k) ℝ) *
      (Q : Matrix (Fin k) (Fin k) ℝ)ᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff (Fin k) ℝ).mp
      (Matrix.mem_specialOrthogonalGroup_iff.mp Q.property).1
  apply Subtype.ext
  show rowsMatrix (gramSchmidtNormed ℝ
      (matrixRows (M * (Q : Matrix (Fin k) (Fin k) ℝ)))) = _
  rw [GramSchmidtTriangular.rowsMatrix_gramSchmidtNormed_matrixRows_mul hQorth M]
  rfl

/-! ## The straight-line deformation of a matrix onto its Gram--Schmidt frame -/

/-- The interpolation between a matrix and its rowwise Gram--Schmidt
orthonormalization. -/
def interpMatrix (M : Matrix (Fin k) (Fin k) ℝ) (s : ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  rowsMatrix (frameInterp (matrixRows M) s)

theorem interpMatrix_apply (M : Matrix (Fin k) (Fin k) ℝ) (s : ℝ) (i j : Fin k) :
    interpMatrix M s i j
      = (1 - s) * M i j + s * (gramSchmidtNormed ℝ (matrixRows M) i) j := rfl

@[simp] theorem interpMatrix_zero (M : Matrix (Fin k) (Fin k) ℝ) :
    interpMatrix M 0 = M := by
  rw [interpMatrix, frameInterp_zero, rowsMatrix_matrixRows]

@[simp] theorem interpMatrix_one (M : Matrix (Fin k) (Fin k) ℝ) :
    interpMatrix M 1 = rowsMatrix (gramSchmidtNormed ℝ (matrixRows M)) := by
  rw [interpMatrix, frameInterp_one]

theorem det_interpMatrix_pos {M : Matrix (Fin k) (Fin k) ℝ} (hdet : 0 < M.det)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : 0 < (interpMatrix M s).det := by
  have hInd : LinearIndependent ℝ (matrixRows M) :=
    linearIndependent_matrixRows_of_det_ne_zero (ne_of_gt hdet)
  have hd : 0 < (rowsMatrix (matrixRows M)).det := by rwa [rowsMatrix_matrixRows]
  exact det_rowsMatrix_frameInterp_pos hInd hd hs0 hs1

/-! ## Continuity of the Gram--Schmidt retraction -/

section Continuity

variable {T : Type*} [TopologicalSpace T]

theorem continuous_matrixRows_of_entries {M : T → Matrix (Fin k) (Fin k) ℝ}
    (hM : ∀ i j, Continuous fun t => M t i j) (i : Fin k) :
    Continuous fun t => matrixRows (M t) i := by
  have hrow : Continuous fun t => M t i := continuous_pi fun j => hM i j
  exact (PiLp.continuous_toLp 2 (fun _ : Fin k => ℝ)).comp hrow

theorem continuous_gramSchmidtNormed_matrixRows
    {M : T → Matrix (Fin k) (Fin k) ℝ}
    (hM : ∀ i j, Continuous fun t => M t i j) (hdet : ∀ t, 0 < (M t).det)
    (i j : Fin k) :
    Continuous fun t => (gramSchmidtNormed ℝ (matrixRows (M t)) i) j := by
  have hfam := continuous_gramSchmidtNormed_family
    (A := fun t => matrixRows (M t)) (continuous_matrixRows_of_entries hM)
    (fun t => linearIndependent_matrixRows_of_det_ne_zero (ne_of_gt (hdet t))) i
  exact (EuclideanSpace.proj j).continuous.comp hfam

theorem continuous_matrixGramSchmidtSO (M : T → Matrix (Fin k) (Fin k) ℝ)
    (hM : ∀ i j, Continuous fun t => M t i j) (hdet : ∀ t, 0 < (M t).det) :
    Continuous fun t => (matrixGramSchmidtSO (M t) (hdet t) : SOGroup k) := by
  apply Continuous.subtype_mk
  apply continuous_matrix
  intro i j
  exact continuous_gramSchmidtNormed_matrixRows hM hdet i j

end Continuity

/-! ## The total Gram--Schmidt retraction -/

/-- The rowwise Gram--Schmidt retraction as a *total* function of the matrix
(junk value `1` on matrices of nonpositive determinant).  Totality removes all
proof arguments, so congruence is `congrArg`. -/
def gsSO (M : Matrix (Fin k) (Fin k) ℝ) : SOGroup k :=
  if h : 0 < M.det then matrixGramSchmidtSO M h else 1

theorem gsSO_eq_of_det_pos {M : Matrix (Fin k) (Fin k) ℝ} (h : 0 < M.det) :
    gsSO M = matrixGramSchmidtSO M h :=
  dite_eq_left h

@[simp] theorem gsSO_coe_SOGroup (Q : SOGroup k) :
    gsSO ((Q : Matrix (Fin k) (Fin k) ℝ)) = Q := by
  rw [gsSO_eq_of_det_pos (SOGroup_det_pos Q), matrixGramSchmidtSO_of_SOGroup]

theorem gsSO_mul_SOGroup {M : Matrix (Fin k) (Fin k) ℝ} (hM : 0 < M.det)
    (Q : SOGroup k) :
    gsSO (M * (Q : Matrix (Fin k) (Fin k) ℝ)) = gsSO M * Q := by
  have hdetQ : 0 < (M * (Q : Matrix (Fin k) (Fin k) ℝ)).det := by
    rw [Matrix.det_mul,
      (Matrix.mem_specialOrthogonalGroup_iff.mp Q.property).2]
    simpa using hM
  rw [gsSO_eq_of_det_pos hdetQ, gsSO_eq_of_det_pos hM,
    matrixGramSchmidtSO_mul_SOGroup M hM Q hdetQ]

section Continuity2

variable {T : Type*} [TopologicalSpace T]

theorem continuous_gsSO (M : T → Matrix (Fin k) (Fin k) ℝ)
    (hM : ∀ i j, Continuous fun t => M t i j) (hdet : ∀ t, 0 < (M t).det) :
    Continuous fun t => gsSO (M t) := by
  have hrw : (fun t => gsSO (M t)) = fun t => matrixGramSchmidtSO (M t) (hdet t) := by
    funext t
    exact gsSO_eq_of_det_pos (hdet t)
  rw [hrw]
  exact continuous_matrixGramSchmidtSO M hM hdet

end Continuity2

/-! ## The Gram--Schmidt loop and its `ℤ/2` class -/

/-- The `SO(k)` loop obtained by Gram--Schmidt from a loop of matrices of
positive determinant. -/
def gsQLoop (M : I → Matrix (Fin k) (Fin k) ℝ)
    (hM : ∀ i j, Continuous fun t => M t i j) (hdet : ∀ t, 0 < (M t).det) :
    C(I, SOGroup k) :=
  ⟨fun t => gsSO (M t), continuous_gsSO M hM hdet⟩

@[simp] theorem gsQLoop_apply (M : I → Matrix (Fin k) (Fin k) ℝ)
    (hM : ∀ i j, Continuous fun t => M t i j) (hdet : ∀ t, 0 < (M t).det)
    (t : I) : gsQLoop M hM hdet t = gsSO (M t) := rfl

theorem gsQLoop_closed (M : I → Matrix (Fin k) (Fin k) ℝ)
    (hM : ∀ i j, Continuous fun t => M t i j) (hdet : ∀ t, 0 < (M t).det)
    (hloop : M 0 = M 1) : gsQLoop M hM hdet 0 = gsQLoop M hM hdet 1 := by
  show gsSO (M 0) = gsSO (M 1)
  rw [hloop]

/-- **Gram--Schmidt is additive on `ℤ/2` loop classes.**

Rowwise Gram--Schmidt is not multiplicative — it is not even equivariant under
left multiplication — but on `ℤ/2` classes of loops it is, because the
positive-determinant matrices deform onto `SO(k)` through the straight-line
frame homotopy. -/
theorem loopClassZ2_gsQLoop_mul
    (G A : I → Matrix (Fin k) (Fin k) ℝ)
    (hG : ∀ i j, Continuous fun t => G t i j)
    (hA : ∀ i j, Continuous fun t => A t i j)
    (hGdet : ∀ t, 0 < (G t).det) (hAdet : ∀ t, 0 < (A t).det)
    (hGA : ∀ i j, Continuous fun t => (G t * A t) i j)
    (hGAdet : ∀ t, 0 < (G t * A t).det)
    (hGloop : G 0 = G 1) (hAloop : A 0 = A 1)
    (hGAloop : (fun t => G t * A t) 0 = (fun t => G t * A t) 1) :
    loopClassZ2 (gsQLoop (fun t => G t * A t) hGA hGAdet)
        (gsQLoop_closed _ hGA hGAdet hGAloop)
      = loopClassZ2 (gsQLoop G hG hGdet) (gsQLoop_closed _ hG hGdet hGloop)
        + loopClassZ2 (gsQLoop A hA hAdet)
            (gsQLoop_closed _ hA hAdet hAloop) := by
  have hKcont : Continuous fun t : I => gsSO (G t * A t) * (gsSO (A t))⁻¹ :=
    (continuous_gsSO (fun t => G t * A t) hGA hGAdet).mul
      ((continuous_gsSO A hA hAdet).inv)
  set K : C(I, SOGroup k) :=
    ⟨fun t => gsSO (G t * A t) * (gsSO (A t))⁻¹, hKcont⟩ with hKdef
  have hKclosed : K 0 = K 1 := by
    show gsSO (G 0 * A 0) * (gsSO (A 0))⁻¹ = gsSO (G 1 * A 1) * (gsSO (A 1))⁻¹
    rw [hGloop, hAloop]
  have hsplit : gsQLoop (fun t => G t * A t) hGA hGAdet
      = K * gsQLoop A hA hAdet := by
    refine ContinuousMap.ext fun t => ?_
    show gsSO (G t * A t) = gsSO (G t * A t) * (gsSO (A t))⁻¹ * gsSO (A t)
    rw [inv_mul_cancel_right]
  have hprodclosed : (K * gsQLoop A hA hAdet) 0 = (K * gsQLoop A hA hAdet) 1 := by
    show K 0 * gsQLoop A hA hAdet 0 = K 1 * gsQLoop A hA hAdet 1
    rw [hKclosed, gsQLoop_closed A hA hAdet hAloop]
  rw [loopClassZ2_congr_fun (gsQLoop_closed _ hGA hGAdet hGAloop) hprodclosed
      hsplit,
    loopClassZ2_mul K (gsQLoop A hA hAdet) hKclosed
      (gsQLoop_closed A hA hAdet hAloop) hprodclosed]
  congr 1
  -- the deformation of `A` onto its own orthonormalization
  have hIcont : ∀ i j : Fin k, Continuous fun z : I × I =>
      interpMatrix (A z.2) (z.1 : ℝ) i j := by
    intro i j
    have h1 : Continuous fun z : I × I => ((z.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have h2 : Continuous fun z : I × I => A z.2 i j :=
      (hA i j).comp continuous_snd
    have h3 : Continuous fun z : I × I =>
        (gramSchmidtNormed ℝ (matrixRows (A z.2)) i) j :=
      (continuous_gramSchmidtNormed_matrixRows hA hAdet i j).comp continuous_snd
    have hrw : (fun z : I × I => interpMatrix (A z.2) (z.1 : ℝ) i j)
        = fun z : I × I => (1 - (z.1 : ℝ)) * A z.2 i j +
          (z.1 : ℝ) * (gramSchmidtNormed ℝ (matrixRows (A z.2)) i) j := by
      funext z
      exact interpMatrix_apply (A z.2) (z.1 : ℝ) i j
    rw [hrw]
    exact ((continuous_const.sub h1).mul h2).add (h1.mul h3)
  have hIdet : ∀ z : I × I, 0 < (interpMatrix (A z.2) (z.1 : ℝ)).det := fun z =>
    det_interpMatrix_pos (hAdet z.2) (unitInterval.nonneg z.1)
      (unitInterval.le_one z.1)
  have hGIcont : ∀ i j : Fin k, Continuous fun z : I × I =>
      (G z.2 * interpMatrix (A z.2) (z.1 : ℝ)) i j := by
    intro i j
    have hrw : (fun z : I × I => (G z.2 * interpMatrix (A z.2) (z.1 : ℝ)) i j)
        = fun z : I × I => ∑ l : Fin k, G z.2 i l *
            interpMatrix (A z.2) (z.1 : ℝ) l j := by
      funext z
      exact Matrix.mul_apply
    rw [hrw]
    exact continuous_finsetSum _ fun l _ =>
      ((hG i l).comp continuous_snd).mul (hIcont l j)
  have hGIdet : ∀ z : I × I, 0 < (G z.2 * interpMatrix (A z.2) (z.1 : ℝ)).det := by
    intro z
    rw [Matrix.det_mul]
    exact mul_pos (hGdet z.2) (hIdet z)
  have hHcont : Continuous fun z : I × I =>
      gsSO (G z.2 * interpMatrix (A z.2) (z.1 : ℝ)) *
        (gsSO (interpMatrix (A z.2) (z.1 : ℝ)))⁻¹ :=
    (continuous_gsSO (fun z : I × I => G z.2 * interpMatrix (A z.2) (z.1 : ℝ))
        hGIcont hGIdet).mul
      ((continuous_gsSO (fun z : I × I => interpMatrix (A z.2) (z.1 : ℝ))
        hIcont hIdet).inv)
  refine loopClassZ2_congr hKclosed (gsQLoop_closed _ hG hGdet hGloop)
    { toFun := fun z : I × I =>
        gsSO (G z.2 * interpMatrix (A z.2) (z.1 : ℝ)) *
          (gsSO (interpMatrix (A z.2) (z.1 : ℝ)))⁻¹
      continuous_toFun := hHcont
      map_zero_left := ?_
      map_one_left := ?_ } ?_
  · intro t
    show gsSO (G t * interpMatrix (A t) (((0 : I) : ℝ))) *
        (gsSO (interpMatrix (A t) (((0 : I) : ℝ))))⁻¹ = K t
    have h0 : interpMatrix (A t) (((0 : I) : ℝ)) = A t := interpMatrix_zero (A t)
    rw [h0, hKdef]
    rfl
  · intro t
    show gsSO (G t * interpMatrix (A t) (((1 : I) : ℝ))) *
        (gsSO (interpMatrix (A t) (((1 : I) : ℝ))))⁻¹ = gsSO (G t)
    have h1 : interpMatrix (A t) (((1 : I) : ℝ))
        = ((gsSO (A t) : SOGroup k) : Matrix (Fin k) (Fin k) ℝ) := by
      rw [gsSO_eq_of_det_pos (hAdet t)]
      exact interpMatrix_one (A t)
    rw [h1, gsSO_mul_SOGroup (hGdet t), gsSO_coe_SOGroup, mul_inv_cancel_right]
  · intro s
    show gsSO (G 0 * interpMatrix (A 0) ((s : ℝ))) *
        (gsSO (interpMatrix (A 0) ((s : ℝ))))⁻¹
      = gsSO (G 1 * interpMatrix (A 1) ((s : ℝ))) *
        (gsSO (interpMatrix (A 1) ((s : ℝ))))⁻¹
    rw [hGloop, hAloop]

/-! ## The intrinsic frame loop of a framed level set -/

section LevelSets

variable {n : ℕ}

theorem continuous_rowsMatrix_frameAt (X : FramedLevelSet n)
    {T : Type*} [TopologicalSpace T]
    {γ : T → EuclideanSpace ℝ (Fin (n + 1))} (hγc : Continuous γ)
    (hγ : ∀ t, γ t ∈ regularSet X.g) (i j : Fin (n + 1)) :
    Continuous fun t => rowsMatrix (frameAt X (γ t)) i j :=
  (EuclideanSpace.proj j).continuous.comp (continuous_frameAt_comp X hγc hγ i)

theorem det_rowsMatrix_frameAt_pos' (X : FramedLevelSet n)
    {T : Type*} [TopologicalSpace T]
    {γ : T → EuclideanSpace ℝ (Fin (n + 1))}
    (hγ : ∀ t, γ t ∈ regularSet X.g) (t : T) :
    0 < (rowsMatrix (frameAt X (γ t))).det :=
  det_rowsMatrix_frameAt_pos X (hγ t)

/-- The intrinsic Gram--Schmidt frame loop of a framed level set along a loop in
its regular set, as a loop in `SO(n+1)`. -/
def frameSOLoop (X : FramedLevelSet n) (γ : I → EuclideanSpace ℝ (Fin (n + 1)))
    (hγc : Continuous γ) (hγ : ∀ t, γ t ∈ regularSet X.g) :
    C(I, SOGroup (n + 1)) :=
  gsQLoop (fun t => rowsMatrix (frameAt X (γ t)))
    (continuous_rowsMatrix_frameAt X hγc hγ)
    (det_rowsMatrix_frameAt_pos' X hγ)

theorem frameSOLoop_coe (X : FramedLevelSet n)
    (γ : I → EuclideanSpace ℝ (Fin (n + 1)))
    (hγc : Continuous γ) (hγ : ∀ t, γ t ∈ regularSet X.g) (t : I) :
    ((frameSOLoop X γ hγc hγ t : SOGroup (n + 1)) :
        Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
      = rowsMatrix (gramSchmidtNormed ℝ (frameAt X (γ t))) := by
  show ((gsSO (rowsMatrix (frameAt X (γ t))) : SOGroup (n + 1)) :
      Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) = _
  rw [gsSO_eq_of_det_pos (det_rowsMatrix_frameAt_pos X (hγ t))]
  rfl

theorem frameSOLoop_closed (X : FramedLevelSet n)
    (γ : I → EuclideanSpace ℝ (Fin (n + 1)))
    (hγc : Continuous γ) (hγ : ∀ t, γ t ∈ regularSet X.g) (hloop : γ 0 = γ 1) :
    frameSOLoop X γ hγc hγ 0 = frameSOLoop X γ hγc hγ 1 :=
  gsQLoop_closed _ _ _ (by rw [hloop])

/-- Positivity of the determinant of a frame comparison matrix is automatic. -/
theorem det_pos_of_rowsMatrix_frameAt_eq {X Y : FramedLevelSet n}
    {p : EuclideanSpace ℝ (Fin (n + 1))} (hX : p ∈ regularSet X.g)
    (hY : p ∈ regularSet Y.g) {G : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (h : rowsMatrix (frameAt Y p) = G * rowsMatrix (frameAt X p)) :
    0 < G.det := by
  have hXd : 0 < (rowsMatrix (frameAt X p)).det := det_rowsMatrix_frameAt_pos X hX
  have hYd : 0 < (rowsMatrix (frameAt Y p)).det := det_rowsMatrix_frameAt_pos Y hY
  rw [h, Matrix.det_mul] at hYd
  nlinarith [hXd, hYd]

/-- **The frame dictionary.**  Along a loop in the common regular set, the `ℤ/2`
class of the intrinsic Gram--Schmidt frame loop of `Y` is the class of that of
`X` plus the class of the Gram--Schmidt orthogonalization of the comparison
loop. -/
theorem loopClassZ2_frameSOLoop_of_comparison
    (X Y : FramedLevelSet n) (γ : I → EuclideanSpace ℝ (Fin (n + 1)))
    (hγc : Continuous γ) (hX : ∀ t, γ t ∈ regularSet X.g)
    (hY : ∀ t, γ t ∈ regularSet Y.g) (hloop : γ 0 = γ 1)
    (G : I → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hGcont : ∀ i j, Continuous fun t => G t i j)
    (hGdet : ∀ t, 0 < (G t).det) (hGloop : G 0 = G 1)
    (hGeq : ∀ t, rowsMatrix (frameAt Y (γ t))
      = G t * rowsMatrix (frameAt X (γ t))) :
    loopClassZ2 (frameSOLoop Y γ hγc hY) (frameSOLoop_closed Y γ hγc hY hloop)
      = loopClassZ2 (gsQLoop G hGcont hGdet)
          (gsQLoop_closed G hGcont hGdet hGloop)
        + loopClassZ2 (frameSOLoop X γ hγc hX)
            (frameSOLoop_closed X γ hγc hX hloop) := by
  have hAcont := continuous_rowsMatrix_frameAt X hγc hX
  have hAdet := det_rowsMatrix_frameAt_pos' X hX
  have hGAcont : ∀ i j, Continuous fun t =>
      (G t * rowsMatrix (frameAt X (γ t))) i j := by
    intro i j
    have hrw : (fun t => (G t * rowsMatrix (frameAt X (γ t))) i j)
        = fun t => rowsMatrix (frameAt Y (γ t)) i j := by
      funext t
      rw [← hGeq t]
    rw [hrw]
    exact continuous_rowsMatrix_frameAt Y hγc hY i j
  have hGAdet : ∀ t, 0 < (G t * rowsMatrix (frameAt X (γ t))).det := by
    intro t
    rw [← hGeq t]
    exact det_rowsMatrix_frameAt_pos Y (hY t)
  have hGAloop : (fun t => G t * rowsMatrix (frameAt X (γ t))) 0
      = (fun t => G t * rowsMatrix (frameAt X (γ t))) 1 := by
    show G 0 * rowsMatrix (frameAt X (γ 0)) = G 1 * rowsMatrix (frameAt X (γ 1))
    rw [hGloop, hloop]
  have hsame : frameSOLoop Y γ hγc hY
      = gsQLoop (fun t => G t * rowsMatrix (frameAt X (γ t))) hGAcont hGAdet := by
    refine ContinuousMap.ext fun t => ?_
    show gsSO (rowsMatrix (frameAt Y (γ t)))
      = gsSO (G t * rowsMatrix (frameAt X (γ t)))
    rw [hGeq t]
  rw [loopClassZ2_congr_fun (frameSOLoop_closed Y γ hγc hY hloop)
      (gsQLoop_closed _ hGAcont hGAdet hGAloop) hsame]
  exact loopClassZ2_gsQLoop_mul G (fun t => rowsMatrix (frameAt X (γ t)))
    hGcont hAcont hGdet hAdet hGAcont hGAdet hGloop
    (by rw [hloop]) hGAloop

/-! ## The comparison matrix from a change of the defining map's derivative -/

/-- The gradient rows transform on the left by the matrix of the transition. -/
theorem gradVec_eq_sum_of_fderiv_comp (X Y : FramedLevelSet n)
    (p : EuclideanSpace ℝ (Fin (n + 1)))
    (C : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hC : fderiv ℝ Y.g p = C.comp (fderiv ℝ X.g p)) (i : Fin n) :
    gradVec Y.g i p
      = ∑ j : Fin n, PolarDecompositionCLM.clmMatrix C i j • gradVec X.g j p := by
  refine ext_inner_right ℝ fun w => ?_
  rw [inner_gradVec, sum_inner, hC]
  have hstep : (C.comp (fderiv ℝ X.g p)) w i
      = ∑ j : Fin n, PolarDecompositionCLM.clmMatrix C i j *
          (fderiv ℝ X.g p w) j :=
    PolarDecompositionCLM.clm_apply_coord C (fderiv ℝ X.g p w) i
  rw [hstep]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [real_inner_smul_left, inner_gradVec]

/-- The block matrix of a transition of the normal frame together with a sign on
the tangent row. -/
def normalBlock (eps : ℝ) (D : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of (Fin.cons (Fin.cons eps (0 : Fin n → ℝ))
    fun i => Fin.cons (0 : ℝ) (D i))

@[simp] theorem normalBlock_zero_zero (eps : ℝ) (D : Matrix (Fin n) (Fin n) ℝ) :
    normalBlock eps D 0 0 = eps := rfl

@[simp] theorem normalBlock_zero_succ (eps : ℝ) (D : Matrix (Fin n) (Fin n) ℝ)
    (j : Fin n) : normalBlock eps D 0 j.succ = 0 := rfl

@[simp] theorem normalBlock_succ_zero (eps : ℝ) (D : Matrix (Fin n) (Fin n) ℝ)
    (i : Fin n) : normalBlock eps D i.succ 0 = 0 := rfl

@[simp] theorem normalBlock_succ_succ (eps : ℝ) (D : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) : normalBlock eps D i.succ j.succ = D i j := rfl

/-- **The frame comparison matrix of a change of the defining map's
derivative.** -/
theorem rowsMatrix_frameAt_eq_normalBlock_mul (X Y : FramedLevelSet n)
    (p : EuclideanSpace ℝ (Fin (n + 1)))
    (C : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hC : fderiv ℝ Y.g p = C.comp (fderiv ℝ X.g p))
    (eps : ℝ) (htau : tauField Y.g p = eps • tauField X.g p) :
    rowsMatrix (frameAt Y p)
      = normalBlock eps (PolarDecompositionCLM.clmMatrix C) *
        rowsMatrix (frameAt X p) := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
  · have hlhs : rowsMatrix (frameAt Y p) 0 j = eps * (tauField X.g p) j := by
      show WithLp.ofLp (frameAt Y p 0) j = _
      rw [show frameAt Y p 0 = tauField Y.g p from rfl, htau]
      rfl
    rw [hlhs]
    have hzero : ∀ l : Fin n,
        normalBlock eps (PolarDecompositionCLM.clmMatrix C) 0 l.succ *
          rowsMatrix (frameAt X p) l.succ j = 0 := by
      intro l
      rw [normalBlock_zero_succ, zero_mul]
    rw [Finset.sum_congr rfl fun l _ => hzero l, Finset.sum_const_zero, add_zero,
      normalBlock_zero_zero]
    rfl
  · have hlhs : rowsMatrix (frameAt Y p) i'.succ j = (gradVec Y.g i' p) j := by
      show WithLp.ofLp (frameAt Y p i'.succ) j = _
      rw [show frameAt Y p i'.succ = gradVec Y.g i' p from rfl]
    rw [hlhs, gradVec_eq_sum_of_fderiv_comp X Y p C hC i']
    rw [normalBlock_succ_zero, zero_mul, zero_add]
    have hsum : (∑ l : Fin n, PolarDecompositionCLM.clmMatrix C i' l •
        gradVec X.g l p) j
        = ∑ l : Fin n, PolarDecompositionCLM.clmMatrix C i' l *
          (gradVec X.g l p) j := by
      simp
    rw [hsum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [normalBlock_succ_succ]
    rfl

/-! ## Bridging to `fundamentalFrameClass` -/

theorem frameSOLoop_congr (X : FramedLevelSet n)
    {γ δ : I → EuclideanSpace ℝ (Fin (n + 1))}
    (hγc : Continuous γ) (hγ : ∀ t, γ t ∈ regularSet X.g)
    (hδc : Continuous δ) (hδ : ∀ t, δ t ∈ regularSet X.g) (h : γ = δ) :
    frameSOLoop X γ hγc hγ = frameSOLoop X δ hδc hδ := by
  subst h
  rfl

theorem continuous_flowLoop {X : FramedLevelSet n} (V : TamedField X)
    (p : EuclideanSpace ℝ (Fin (n + 1))) (T : ℝ) :
    Continuous fun u : I => V.flow p ((u : ℝ) * T) :=
  (V.continuous_flow p).comp (continuous_subtype_val.mul continuous_const)

theorem flowLoop_mem_regularSet {X : FramedLevelSet n} (V : TamedField X)
    {p : EuclideanSpace ℝ (Fin (n + 1))} (hp : p ∈ X.fiber) (T : ℝ) (u : I) :
    V.flow p ((u : ℝ) * T) ∈ regularSet X.g :=
  X.fiber_subset_regularSet (V.flow_mem_fiber hp _)

/-- The intrinsic fundamental frame loop is the Gram--Schmidt frame loop along
the flow. -/
theorem fundamentalFrameLoop_eq_frameSOLoop {X : FramedLevelSet n}
    (V : TamedField X) {p : EuclideanSpace ℝ (Fin (n + 1))} (hp : p ∈ X.fiber) :
    V.fundamentalFrameLoop hp
      = frameSOLoop X (fun u : I => V.flow p ((u : ℝ) * V.fundamentalPeriod hp))
          (continuous_flowLoop V p _)
          (fun u => flowLoop_mem_regularSet V hp _ u) := by
  refine ContinuousMap.ext fun u => ?_
  apply Subtype.ext
  rw [frameSOLoop_coe]
  rfl

/-- **The frame dictionary for the intrinsic frame class.**  If two framed
presentations carry the same flow through `p` with the same fundamental period,
and their intrinsic frame row matrices along that orbit differ by a continuous
loop `G` of matrices of positive determinant, then their intrinsic frame classes
differ by the `ℤ/2` class of the Gram--Schmidt orthogonalization of `G`. -/
theorem fundamentalFrameClass_eq_of_comparison
    {X Y : FramedLevelSet n} (VX : TamedField X) (VY : TamedField Y)
    {p : EuclideanSpace ℝ (Fin (n + 1))} (hpX : p ∈ X.fiber) (hpY : p ∈ Y.fiber)
    (hflow : VY.flow p = VX.flow p)
    (hper : VY.fundamentalPeriod hpY = VX.fundamentalPeriod hpX)
    (G : I → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hGcont : ∀ i j, Continuous fun t => G t i j)
    (hGdet : ∀ t, 0 < (G t).det) (hGloop : G 0 = G 1)
    (hGeq : ∀ u : I,
      rowsMatrix (frameAt Y
          (VX.flow p ((u : ℝ) * VX.fundamentalPeriod hpX)))
        = G u * rowsMatrix (frameAt X
            (VX.flow p ((u : ℝ) * VX.fundamentalPeriod hpX)))) :
    VY.fundamentalFrameClass hpY
      = loopClassZ2 (gsQLoop G hGcont hGdet)
          (gsQLoop_closed G hGcont hGdet hGloop)
        + VX.fundamentalFrameClass hpX := by
  set T := VX.fundamentalPeriod hpX with hT
  set γ : I → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun u : I => VX.flow p ((u : ℝ) * T) with hγdef
  have hγc : Continuous γ := continuous_flowLoop VX p T
  have hγX : ∀ u, γ u ∈ regularSet X.g := fun u =>
    flowLoop_mem_regularSet VX hpX T u
  have hγY : ∀ u, γ u ∈ regularSet Y.g := by
    intro u
    apply Y.fiber_subset_regularSet
    have h := VY.flow_mem_fiber hpY ((u : ℝ) * T)
    rwa [hflow] at h
  have hloop : γ 0 = γ 1 := by
    show VX.flow p (((0 : I) : ℝ) * T) = VX.flow p (((1 : I) : ℝ) * T)
    have h0 : (((0 : I) : ℝ)) * T = 0 := by norm_num
    have h1 : (((1 : I) : ℝ)) * T = 0 + T := by
      rw [zero_add]
      norm_num
    rw [h0, h1]
    exact (VX.fundamentalPeriod_periodic hpX 0).symm
  have hYloop : VY.fundamentalFrameLoop hpY = frameSOLoop Y γ hγc hγY := by
    rw [fundamentalFrameLoop_eq_frameSOLoop VY hpY]
    exact frameSOLoop_congr Y _ _ _ _ (by
      funext u
      rw [hγdef, hflow, hper])
  have hXloop : VX.fundamentalFrameLoop hpX = frameSOLoop X γ hγc hγX :=
    fundamentalFrameLoop_eq_frameSOLoop VX hpX
  rw [TamedField.fundamentalFrameClass, TamedField.fundamentalFrameClass,
    loopClassZ2_congr_fun (VY.fundamentalFrameLoop_closed hpY)
      (frameSOLoop_closed Y γ hγc hγY hloop) hYloop,
    loopClassZ2_congr_fun (VX.fundamentalFrameLoop_closed hpX)
      (frameSOLoop_closed X γ hγc hγX hloop) hXloop]
  exact loopClassZ2_frameSOLoop_of_comparison X Y γ hγc hγX hγY hloop
    G hGcont hGdet hGloop hGeq

end LevelSets

end FrameGaugeDictionary
end Submission
