import Mathlib
import Submission.BridgeLedgerPTAssembly
import Submission.BridgeSign
import Submission.TubeStableWitness
import Submission.TubeExplicitBridge

/-!
# Explicit tube classes at the bridge-value interface

This file fixes the two classes used by the final surjectivity argument to the
actual Thom-collapse classes constructed in `TubeCollapse`.  It records, without
introducing another assumption-bearing data structure, exactly how their chosen
bridge ledgers, northern framed invariants, and values under `stableNorthDelta`
agree.  It also gives the signed bridge cobordisms comparing the chosen bridges
with any other forward bridge for the same explicit tube class.

The local tube calculation currently available in `TubeStableWitness` proves the
normal-frame parity contract.  The declarations below deliberately do not call
that contract a ledger computation: the remaining geometric step is to identify
its explicit normal frame with `TamedField.orbitFrameClass` for the single circle.
-/

noncomputable section

namespace Submission

variable {n : ℕ}

open InnerProductSpace
open scoped Matrix Topology unitInterval

/-! ## The twist is visible in the explicit collapse map -/

variable {m : ℕ}

/-- A small displacement in the last normal direction. -/
def tubeTwistWitnessNormal (m : ℕ) : EuclideanSpace ℝ (Fin (m + 2)) :=
  EuclideanSpace.single (Fin.last (m + 1)) (1 / 4 : ℝ)

/-- The point over angle `π` used to distinguish the untwisted and once-twisted
ambient Thom-collapse maps. -/
def tubeTwistWitnessPoint (m : ℕ) : EuclideanSpace ℝ (Fin (m + 3)) :=
  tubeMap (m := m) 0 Real.pi (tubeTwistWitnessNormal m)

@[simp] lemma tubeTwistWitnessNormal_apply_last (m : ℕ) :
    tubeTwistWitnessNormal m (Fin.last (m + 1)) = (1 / 4 : ℝ) := by
  simp [tubeTwistWitnessNormal]

@[simp] lemma tubeTwistWitnessNormal_apply_zero (m : ℕ) :
    tubeTwistWitnessNormal m 0 = 0 := by
  simp [tubeTwistWitnessNormal]

lemma tubeTwistWitness_tubeA :
    tubeA (m := m) 0 Real.pi (tubeTwistWitnessNormal m) = 1 := by
  simp [tubeA]

lemma tubeTwistWitness_cutoff :
    tubeCutoff (m := m) (tubeTwistWitnessPoint m) = 1 := by
  apply tubeCutoff_of_le
  rw [tubeTwistWitnessPoint,
    tubeDistSq_tubeMap 0 Real.pi (by rw [tubeTwistWitness_tubeA]; norm_num)]
  rw [tubeTwistWitnessNormal, PiLp.norm_single, Real.norm_eq_abs]
  norm_num

lemma tubeTwistWitness_wCoord_zero_last :
    wCoord (m := m) 0 (tubeTwistWitnessPoint m) (Fin.last (m + 1)) =
      (1 / 4 : ℝ) := by
  rw [tubeTwistWitnessPoint,
    wCoord_tubeMap 0 Real.pi (by rw [tubeTwistWitness_tubeA]; norm_num)]
  exact tubeTwistWitnessNormal_apply_last m

lemma tubeTwistWitness_wCoord_one_last :
    wCoord (m := m) 1 (tubeTwistWitnessPoint m) (Fin.last (m + 1)) =
      -(1 / 4 : ℝ) := by
  rw [tubeTwistWitnessPoint, wCoord_apply_last,
    cosK_tubeMap 0 1 Real.pi (by rw [tubeTwistWitness_tubeA]; norm_num),
    sinK_tubeMap 0 1 Real.pi (by rw [tubeTwistWitness_tubeA]; norm_num),
    rad_tubeMap 0 Real.pi (by rw [tubeTwistWitness_tubeA]; norm_num),
    tubeMap_apply_last, tubeTwistWitness_tubeA]
  simp [tubeB]

/-- The two explicit ambient Thom-collapse maps are genuinely different maps.
This is stronger than merely observing that their declared parity fields differ;
it is not, by itself, the still-required non-equality of their homotopy classes. -/
theorem tubeThomCollapse_zero_ne_one (m : ℕ) :
    tubeThomCollapse (m := m) 0 ≠ tubeThomCollapse 1 := by
  intro hmaps
  have hpoint := congrFun hmaps (tubeTwistWitnessPoint m)
  have hcoord := congrArg
    (fun u : UnitSphere (EuclideanSpace ℝ (Fin (m + 3))) =>
      (u : EuclideanSpace ℝ (Fin (m + 3))) (Fin.last (m + 1)).castSucc)
    hpoint
  have hzero : 0 <
      (tubeThomCollapse (m := m) 0 (tubeTwistWitnessPoint m) :
        EuclideanSpace ℝ (Fin (m + 3)))
        (Fin.last (m + 1)).castSucc := by
    change 0 < ‖tubeCollapseRaw 0 (tubeTwistWitnessPoint m)‖⁻¹ *
      tubeCollapseRaw 0 (tubeTwistWitnessPoint m) (Fin.last (m + 1)).castSucc
    rw [tubeCollapseRaw_coord, tubeCollapseHorizontal,
      tubeTwistWitness_cutoff, one_smul, tubeTwistWitness_wCoord_zero_last]
    exact mul_pos (inv_pos.mpr
      (norm_pos_iff.mpr (tubeCollapseRaw_ne_zero 0 _))) (by norm_num)
  have hone :
      (tubeThomCollapse (m := m) 1 (tubeTwistWitnessPoint m) :
        EuclideanSpace ℝ (Fin (m + 3)))
        (Fin.last (m + 1)).castSucc < 0 := by
    change ‖tubeCollapseRaw 1 (tubeTwistWitnessPoint m)‖⁻¹ *
      tubeCollapseRaw 1 (tubeTwistWitnessPoint m) (Fin.last (m + 1)).castSucc < 0
    rw [tubeCollapseRaw_coord, tubeCollapseHorizontal,
      tubeTwistWitness_cutoff, one_smul, tubeTwistWitness_wCoord_one_last]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr
      (norm_pos_iff.mpr (tubeCollapseRaw_ne_zero 1 _))) (by norm_num)
  rw [hcoord] at hzero
  exact (not_lt_of_ge hzero.le) hone

/-! ## The genuine derivative frame along the tube circle -/

/-- The tangent of the standard circle has unit length. -/
lemma norm_tangentAt (m : ℕ) (θ : ℝ) : ‖tangentAt (m := m) θ‖ = 1 := by
  have hs : ‖tangentAt (m := m) θ‖ ^ 2 = 1 := by
    rw [normSq_eq_sum_sq]
    have hsum : (∑ j, tangentAt (m := m) θ j ^ 2) =
        (-Real.sin θ) ^ 2 + (Real.cos θ) ^ 2 := by
      apply sum_split_pair01
      · rw [tangentAt_apply, ite_eq_left rfl]
      · rw [tangentAt_apply, ite_eq_right (Fin.zero_ne_one (n := m + 1)).symm,
          ite_eq_left rfl]
      · intro j hj0 hj1
        rw [tangentAt_apply, ite_eq_right hj0, ite_eq_right hj1, zero_pow (by norm_num)]
    rw [hsum]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  nlinarith [norm_nonneg (tangentAt (m := m) θ)]

/-- The oriented explicit full frame: negative circle tangent followed by the
twist-`k` normal frame.  This is the frame which the `Delta` Gram--Schmidt
construction must recover from the tube derivative. -/
def tubeFullFrame (m k : ℕ) (θ : ℝ) :
    Fin (m + 3) → EuclideanSpace ℝ (Fin (m + 3)) :=
  Fin.cons (-(tangentAt (m := m) θ)) (nuVec (m := m) k θ)

/-- The explicit full tube frame is orthonormal before Gram--Schmidt. -/
theorem orthonormal_tubeFullFrame (m k : ℕ) (θ : ℝ) :
    Orthonormal ℝ (tubeFullFrame m k θ) := by
  rw [orthonormal_iff_ite]
  intro i j
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
  · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
    · simp [tubeFullFrame, norm_tangentAt]
    · have horth := inner_nuVec_tangentAt (m := m) k θ j
      rw [tubeFullFrame, Fin.cons_zero, Fin.cons_succ, inner_neg_left,
        real_inner_comm, horth, neg_zero]
      simp [show (0 : Fin (m + 3)) ≠ j.succ by exact (Fin.succ_ne_zero j).symm]
  · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
    · have horth := inner_nuVec_tangentAt (m := m) k θ i
      rw [tubeFullFrame, Fin.cons_succ, Fin.cons_zero, inner_neg_right,
        horth, neg_zero]
      simp
    · rw [tubeFullFrame, Fin.cons_succ, Fin.cons_succ,
        inner_nuVec_nuVec]
      simp

/-- Gram--Schmidt leaves the already orthonormal explicit tube frame unchanged. -/
theorem gramSchmidtNormed_tubeFullFrame (m k : ℕ) (θ : ℝ) :
    gramSchmidtNormed ℝ (tubeFullFrame m k θ) = tubeFullFrame m k θ := by
  funext i
  rw [gramSchmidtNormed,
    gramSchmidt_of_orthogonal ℝ (orthonormal_tubeFullFrame m k θ).2,
    (orthonormal_tubeFullFrame m k θ).1 i]
  simp

/-- At angle zero the full frame is the standard basis with its first two
vectors exchanged and the new first vector negated. -/
lemma tubeFullFrame_zero_apply (m k : ℕ) (i j : Fin (m + 3)) :
    tubeFullFrame m k 0 i j =
      if i = 0 then (if j = 1 then -1 else 0)
      else if i = 1 then (if j = 0 then 1 else 0)
      else if j = i then 1 else 0 := by
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨a, rfl⟩
  · by_cases hj0 : j = 0
    · subst j
      simp [tubeFullFrame, tangentAt_apply]
    · by_cases hj1 : j = 1
      · subst j
        simp [tubeFullFrame, tangentAt_apply]
      · simp [tubeFullFrame, tangentAt_apply, hj0, hj1]
  · by_cases ha0 : a = 0
    · subst a
      by_cases hj0 : j = 0
      · subst j
        simp [tubeFullFrame, nuVec_zero, circleAt_apply]
      · simp [tubeFullFrame, nuVec_zero, circleAt_apply, eVert,
          coordVec_apply, hj0]
    · by_cases hal : a = Fin.last (m + 1)
      · subst a
        have hs : (Fin.last (m + 1)).succ =
            (Fin.last (m + 2) : Fin (m + 3)) := by
          apply Fin.ext
          simp
        have h1 : (Fin.last (m + 2) : Fin (m + 3)) ≠ 1 := by
          intro h
          have hv := congrArg Fin.val h
          simp at hv
        rw [hs]
        simp [tubeFullFrame, nuVec_last, eVert, coordVec_apply, h1]
      · rw [tubeFullFrame, Fin.cons_succ, nuVec_mid k 0 ha0 hal,
          coordVec_apply]
        have ha1 : (a.succ : Fin (m + 3)) ≠ 1 := by
          intro h
          apply ha0
          apply Fin.ext
          have hv := congrArg Fin.val h
          simpa using hv
        simp [ha1]

/-- The single row sign needed in the angle-zero frame. -/
def tubeInitDiagonal (m : ℕ) (i : Fin (m + 3)) : ℝ :=
  if i = 0 then -1 else 1

/-- Matrix factorization of the angle-zero tube frame as one row sign followed
by the transposition of the first two standard basis vectors. -/
lemma rowsMatrix_tubeFullFrame_zero (m k : ℕ) :
    rowsMatrix (tubeFullFrame m k 0) =
      Matrix.diagonal (tubeInitDiagonal m) *
        (Equiv.swap (0 : Fin (m + 3)) 1).permMatrix ℝ := by
  ext i j
  rw [rowsMatrix, Matrix.of_apply, tubeFullFrame_zero_apply,
    Matrix.diagonal_mul]
  simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_apply,
    Pi.single_apply]
  by_cases hi0 : i = 0
  · subst i
    simp [tubeInitDiagonal]
  · by_cases hi1 : i = 1
    · subst i
      simp [tubeInitDiagonal]
    · rw [Equiv.swap_apply_of_ne_of_ne hi0 hi1]
      simp [tubeInitDiagonal, hi0, hi1]

/-- The explicitly oriented full tube frame has positive orientation at angle
zero (in fact determinant one), independently of the twist. -/
lemma det_rowsMatrix_tubeFullFrame_zero (m k : ℕ) :
    (rowsMatrix (tubeFullFrame m k 0)).det = 1 := by
  rw [rowsMatrix_tubeFullFrame_zero, Matrix.det_mul,
    Matrix.det_diagonal, Matrix.det_permutation,
    Equiv.Perm.sign_swap (Fin.zero_ne_one (n := m + 1))]
  simp [tubeInitDiagonal]

/-- The determinant of the explicit full frame varies continuously with the
circle angle. -/
lemma continuous_det_rowsMatrix_tubeFullFrame (m k : ℕ) :
    Continuous fun θ : ℝ => (rowsMatrix (tubeFullFrame m k θ)).det := by
  apply Continuous.matrix_det
  apply continuous_matrix
  intro i j
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
  · change Continuous fun θ : ℝ => -(tangentAt (m := m) θ j)
    by_cases hj0 : j = 0
    · subst j
      simpa [tangentAt_apply] using Real.continuous_sin.neg.neg
    · by_cases hj1 : j = 1
      · subst j
        change Continuous fun θ : ℝ => -Real.cos θ
        exact Real.continuous_cos.neg
      · have heq : (fun θ : ℝ => -(tangentAt (m := m) θ j)) =
            fun _ : ℝ => (0 : ℝ) := by
          funext θ
          rw [tangentAt_apply, ite_eq_right hj0, ite_eq_right hj1, neg_zero]
        rw [heq]
        exact continuous_const
  · change Continuous fun θ : ℝ => nuVec (m := m) k θ i j
    exact (EuclideanSpace.proj j :
      EuclideanSpace ℝ (Fin (m + 3)) →L[ℝ] ℝ).continuous.comp
        (contDiff_nuVec (m := m) k i).continuous

/-- The orientation of the explicit full tube frame is positive at every angle. -/
lemma det_rowsMatrix_tubeFullFrame_pos (m k : ℕ) (θ : ℝ) :
    0 < (rowsMatrix (tubeFullFrame m k θ)).det := by
  let d : ℝ → ℝ := fun t => (rowsMatrix (tubeFullFrame m k t)).det
  have hdcont : Continuous d := continuous_det_rowsMatrix_tubeFullFrame m k
  have hdne : ∀ t, d t ≠ 0 := by
    intro t
    have hcross : crossDet (nuVec (m := m) k t) (-(tangentAt t)) ≠ 0 :=
      (crossDet_ne_zero_iff _ _).mpr
        (orthonormal_tubeFullFrame m k t).linearIndependent
    have heq : crossRows (nuVec (m := m) k t) (-(tangentAt t)) =
        rowsMatrix (tubeFullFrame m k t) := by
      ext i j
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩ <;>
        simp [crossRows, rowsMatrix, tubeFullFrame]
    change (rowsMatrix (tubeFullFrame m k t)).det ≠ 0
    rw [← heq]
    exact hcross
  have hd0 : d 0 = 1 := det_rowsMatrix_tubeFullFrame_zero m k
  by_contra hpos
  have hdθneg : d θ < 0 := lt_of_le_of_ne (le_of_not_gt hpos) (hdne θ)
  have hmem : (0 : ℝ) ∈ Set.Icc (d θ) (d 0) := by
    rw [hd0]
    exact ⟨hdθneg.le, by norm_num⟩
  obtain ⟨t, ht⟩ := intermediate_value_univ θ 0 hdcont hmem
  exact hdne t ht

/-- Evaluating the Fréchet derivative of the standard circle parametrization at
the scalar `1` gives its declared tangent vector.  Stating the fact this way
avoids choosing a second `PiLp` model for the same Euclidean space. -/
lemma fderiv_circleAt_one (m : ℕ) (θ : ℝ) :
    fderiv ℝ (circleAt (m := m)) θ 1 = tangentAt θ := by
  apply PiLp.ext
  intro j
  have hcircle : DifferentiableAt ℝ (circleAt (m := m)) θ :=
    contDiff_circleAt.differentiable (by simp) |>.differentiableAt
  have hproj : DifferentiableAt ℝ (EuclideanSpace.proj j)
      (circleAt (m := m) θ) :=
    (EuclideanSpace.proj j :
      EuclideanSpace ℝ (Fin (m + 3)) →L[ℝ] ℝ).differentiableAt
  have hcomp := fderiv_comp (x := θ) hproj hcircle
  rw [ContinuousLinearMap.fderiv] at hcomp
  have happ := congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) hcomp
  have hcoord :
      fderiv ℝ (fun t => circleAt (m := m) t j) θ 1 =
        fderiv ℝ (circleAt (m := m)) θ 1 j := by
    simpa [Function.comp_def] using happ
  rw [← hcoord, fderiv_apply_one_eq_deriv]
  by_cases hj0 : j = 0
  · subst j
    rw [(show (fun t => circleAt (m := m) t 0) = Real.cos by
      funext t
      exact circleAt_apply_zero t)]
    simpa [tangentAt_apply] using (Real.hasDerivAt_cos θ).deriv
  · by_cases hj1 : j = 1
    · subst j
      rw [(show (fun t => circleAt (m := m) t 1) = Real.sin by
        funext t
        exact circleAt_apply_one t)]
      simpa [tangentAt_apply] using (Real.hasDerivAt_sin θ).deriv
    · rw [(show (fun t => circleAt (m := m) t j) = fun _ : ℝ => 0 by
        funext t
        exact circleAt_apply_other t hj0 hj1)]
      simp [tangentAt_apply, hj0, hj1]

/-- The local tube-coordinate derivative kills the circle tangent. -/
lemma fderiv_tubeCollapseHorizontal_tangentAt (m k : ℕ) (θ : ℝ) :
    fderiv ℝ (tubeCollapseHorizontal (m := m) k) (circleAt θ)
      (tangentAt θ) = 0 := by
  let g := tubeCollapseHorizontal (m := m) k
  have hg : DifferentiableAt ℝ g (circleAt (m := m) θ) :=
    (contDiff_tubeCollapseHorizontal (m := m) k).differentiable
      (by simp) |>.differentiableAt
  have hc : DifferentiableAt ℝ (circleAt (m := m)) θ :=
    contDiff_circleAt.differentiable (by simp) |>.differentiableAt
  have hcomp := fderiv_comp (x := θ) hg hc
  have happ := congrArg
    (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin (m + 2)) => L 1) hcomp
  have hzero : fderiv ℝ (g ∘ circleAt (m := m)) θ 1 = 0 := by
    have heq : g ∘ circleAt (m := m) =
        fun _ : ℝ => (0 : EuclideanSpace ℝ (Fin (m + 2))) := by
      funext t
      exact tubeCollapseHorizontal_circleAt k t
    rw [heq]
    simp
  rw [hzero, ContinuousLinearMap.comp_apply, fderiv_circleAt_one] at happ
  exact happ.symm

/-- The explicit orthonormal full frame, packaged as an orthonormal basis. -/
noncomputable def tubeFullONBasis (m k : ℕ) (θ : ℝ) :
    OrthonormalBasis (Fin (m + 3)) ℝ
      (EuclideanSpace ℝ (Fin (m + 3))) :=
  OrthonormalBasis.mk (orthonormal_tubeFullFrame m k θ) <| by
    have hspan := (orthonormal_tubeFullFrame m k θ).linearIndependent
      |>.span_eq_top_of_card_eq_finrank (by simp [finrank_euclideanSpace_fin])
    exact hspan.ge

@[simp] lemma tubeFullONBasis_apply (m k : ℕ) (θ : ℝ)
    (j : Fin (m + 3)) :
    tubeFullONBasis m k θ j = tubeFullFrame m k θ j := by
  change ((tubeFullONBasis m k θ :
    OrthonormalBasis (Fin (m + 3)) ℝ
      (EuclideanSpace ℝ (Fin (m + 3)))) :
        Fin (m + 3) → EuclideanSpace ℝ (Fin (m + 3))) j = _
  simp [tubeFullONBasis]

/-- The gradients extracted from the genuine derivative of the local tube map
are exactly the prescribed twist-`k` normal vectors. -/
theorem gradVec_tubeCollapseHorizontal_circleAt (m k : ℕ) (θ : ℝ)
    (i : Fin (m + 2)) :
    gradVec (tubeCollapseHorizontal (m := m) k) i (circleAt θ) =
      nuVec k θ i := by
  apply ext_inner_right_basis (tubeFullONBasis m k θ).toBasis
  intro j
  change ⟪gradVec (tubeCollapseHorizontal (m := m) k) i (circleAt θ),
      tubeFullONBasis m k θ j⟫_ℝ =
    ⟪nuVec k θ i, tubeFullONBasis m k θ j⟫_ℝ
  rw [tubeFullONBasis_apply]
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
  · rw [tubeFullFrame, Fin.cons_zero, inner_gradVec,
      map_neg, fderiv_tubeCollapseHorizontal_tangentAt, neg_zero,
      inner_neg_right, inner_nuVec_tangentAt, neg_zero]
    rfl
  · rw [tubeFullFrame, Fin.cons_succ, inner_gradVec,
      fderiv_tubeCollapseHorizontal_nuVec, inner_nuVec_nuVec]
    simp [PiLp.single_apply]

/-! ## Determinant one and the oriented kernel field along the tube circle -/

/-- The rows matrix of an orthonormal family is orthogonal (`A * Aᵀ = 1`). -/
lemma rowsMatrix_mul_transpose_of_orthonormal {M : ℕ}
    {v : Fin M → EuclideanSpace ℝ (Fin M)} (hv : Orthonormal ℝ v) :
    rowsMatrix v * (rowsMatrix v)ᵀ = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hentries : ∀ c, rowsMatrix v i c * (rowsMatrix v)ᵀ c j
      = v i c * v j c := by
    intro c
    rw [Matrix.transpose_apply]
    rfl
  rw [Finset.sum_congr rfl fun c _ => hentries c]
  have hinner := orthonormal_iff_ite.mp hv i j
  rw [PiLp.inner_apply] at hinner
  simp only [RCLike.inner_apply, conj_trivial] at hinner
  rw [← hinner]
  exact Finset.sum_congr rfl fun c _ => mul_comm _ _

/-- The row matrix of the explicit tube frame lies in `SO(m+3)` at every angle. -/
theorem rowsMatrix_tubeFullFrame_mem (m k : ℕ) (θ : ℝ) :
    rowsMatrix (tubeFullFrame m k θ) ∈
      Matrix.specialOrthogonalGroup (Fin (m + 3)) ℝ := by
  have hmul := rowsMatrix_mul_transpose_of_orthonormal
    (orthonormal_tubeFullFrame m k θ)
  have horth : rowsMatrix (tubeFullFrame m k θ)
      ∈ Matrix.orthogonalGroup (Fin (m + 3)) ℝ :=
    (Matrix.mem_orthogonalGroup_iff (Fin (m + 3)) ℝ).mpr hmul
  have hdetsq : (rowsMatrix (tubeFullFrame m k θ)).det
      * (rowsMatrix (tubeFullFrame m k θ)).det = 1 := by
    have h1 := congrArg Matrix.det hmul
    rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h1
  have hdet1 : (rowsMatrix (tubeFullFrame m k θ)).det = 1 := by
    rcases mul_self_eq_one_iff.mp hdetsq with h | h
    · exact h
    · have hpos := det_rowsMatrix_tubeFullFrame_pos m k θ
      rw [h] at hpos
      linarith
  exact Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨horth, hdet1⟩

/-- The explicit tube frame has determinant exactly one at every angle. -/
theorem det_rowsMatrix_tubeFullFrame (m k : ℕ) (θ : ℝ) :
    (rowsMatrix (tubeFullFrame m k θ)).det = 1 :=
  (Matrix.mem_specialOrthogonalGroup_iff.mp
    (rowsMatrix_tubeFullFrame_mem m k θ)).2

/-- **The generalized cross product of the twist-`k` normal frame** is exactly
minus the circle tangent.  This is the sign fixed by the `crossDet` orientation
convention of `LevelSet`. -/
theorem crossVec_nuVec (m k : ℕ) (θ : ℝ) :
    crossVec (nuVec (m := m) k θ) = -(tangentAt θ) := by
  apply ext_inner_right_basis (tubeFullONBasis m k θ).toBasis
  intro j
  change ⟪crossVec (nuVec (m := m) k θ), tubeFullONBasis m k θ j⟫_ℝ =
    ⟪-(tangentAt θ), tubeFullONBasis m k θ j⟫_ℝ
  rw [tubeFullONBasis_apply]
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
  · rw [tubeFullFrame, Fin.cons_zero, inner_crossVec]
    have hdet : crossDet (nuVec (m := m) k θ) (-(tangentAt θ))
        = (rowsMatrix (tubeFullFrame m k θ)).det := by
      have heq : crossRows (nuVec (m := m) k θ) (-(tangentAt θ)) =
          rowsMatrix (tubeFullFrame m k θ) := by
        ext i j
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩ <;>
          simp [crossRows, rowsMatrix, tubeFullFrame]
      rw [crossDet, heq]
    rw [hdet, det_rowsMatrix_tubeFullFrame]
    rw [inner_neg_neg, real_inner_self_eq_norm_sq, norm_tangentAt]
    norm_num
  · rw [tubeFullFrame, Fin.cons_succ, inner_crossVec, crossDet_apply_self,
      inner_neg_left]
    rw [real_inner_comm, inner_nuVec_tangentAt, neg_zero]

/-- The unnormalized kernel field of the local tube chart along the circle. -/
theorem kerCross_tubeCollapseHorizontal_circleAt (m k : ℕ) (θ : ℝ) :
    kerCross (tubeCollapseHorizontal (m := m) k) (circleAt θ)
      = -(tangentAt θ) := by
  rw [kerCross, show (fun i => gradVec (tubeCollapseHorizontal (m := m) k) i
      (circleAt θ)) = nuVec (m := m) k θ from
    funext fun i => gradVec_tubeCollapseHorizontal_circleAt m k θ i]
  exact crossVec_nuVec m k θ

/-- **The oriented unit kernel field of the tube chart is minus the circle
tangent.**  The sign is forced by the `crossDet` orientation convention: the flow
of any tamed extension therefore traverses the circle clockwise. -/
theorem tauField_tubeCollapseHorizontal_circleAt (m k : ℕ) (θ : ℝ) :
    tauField (tubeCollapseHorizontal (m := m) k) (circleAt θ)
      = -(tangentAt θ) := by
  rw [tauField, kerCross_tubeCollapseHorizontal_circleAt, norm_neg,
    norm_tangentAt, inv_one, one_smul]

/-! ## Coordinates of the tube frame at an arbitrary angle -/

/-- Coordinates of the explicit tube frame at an arbitrary angle. -/
lemma tubeFullFrame_apply (m k : ℕ) (θ : ℝ) (i j : Fin (m + 3)) :
    tubeFullFrame m k θ i j =
      if i = 0 then
        (if j = 0 then Real.sin θ else if j = 1 then -Real.cos θ else 0)
      else if i = 1 then
        (if j = 0 then Real.cos (k * θ) * Real.cos θ
          else if j = 1 then Real.cos (k * θ) * Real.sin θ
          else if j = Fin.last (m + 2) then Real.sin (k * θ) else 0)
      else if i = Fin.last (m + 2) then
        (if j = 0 then -(Real.sin (k * θ) * Real.cos θ)
          else if j = 1 then -(Real.sin (k * θ) * Real.sin θ)
          else if j = Fin.last (m + 2) then Real.cos (k * θ) else 0)
      else if j = i then 1 else 0 := by
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨a, rfl⟩
  · rw [ite_eq_left rfl]
    by_cases hj0 : j = 0
    · subst hj0
      rw [ite_eq_left rfl]
      simp [tubeFullFrame, tangentAt_apply]
    · by_cases hj1 : j = 1
      · subst hj1
        rw [ite_eq_right hj0, ite_eq_left rfl]
        simp [tubeFullFrame, tangentAt_apply, hj0]
      · rw [ite_eq_right hj0, ite_eq_right hj1]
        simp [tubeFullFrame, tangentAt_apply, hj0, hj1]
  · have hs0 : (a.succ : Fin (m + 3)) ≠ 0 := Fin.succ_ne_zero a
    rw [ite_eq_right hs0]
    by_cases ha0 : a = 0
    · subst ha0
      have h1 : ((0 : Fin (m + 2)).succ : Fin (m + 3)) = 1 := by
        apply Fin.ext
        simp
      rw [tubeFullFrame, Fin.cons_succ, nuVec_zero, h1, ite_eq_left rfl, addSmul_coord]
      by_cases hj0 : j = 0
      · subst hj0
        rw [ite_eq_left rfl, circleAt_apply_zero,
          eVert_apply_ne (Ne.symm lastA_ne_zero)]
        ring
      · by_cases hj1 : j = 1
        · subst hj1
          rw [ite_eq_right hj0, ite_eq_left rfl, circleAt_apply_one,
            eVert_apply_ne (Ne.symm lastA_ne_one)]
          ring
        · by_cases hjl : j = Fin.last (m + 2)
          · subst hjl
            rw [ite_eq_right hj0, ite_eq_right hj1, ite_eq_left rfl,
              circleAt_apply_other θ lastA_ne_zero lastA_ne_one, eVert_apply_last]
            ring
          · rw [ite_eq_right hj0, ite_eq_right hj1, ite_eq_right hjl,
              circleAt_apply_other θ hj0 hj1, eVert_apply_ne hjl]
            ring
    · by_cases hal : a = Fin.last (m + 1)
      · subst hal
        have hs : ((Fin.last (m + 1)).succ : Fin (m + 3)) = Fin.last (m + 2) := by
          apply Fin.ext
          simp
        rw [tubeFullFrame, Fin.cons_succ, nuVec_last, hs, ite_eq_right lastA_ne_one,
          ite_eq_left rfl, addSmul_coord]
        by_cases hj0 : j = 0
        · subst hj0
          rw [ite_eq_left rfl, circleAt_apply_zero,
            eVert_apply_ne (Ne.symm lastA_ne_zero)]
          ring
        · by_cases hj1 : j = 1
          · subst hj1
            rw [ite_eq_right hj0, ite_eq_left rfl, circleAt_apply_one,
              eVert_apply_ne (Ne.symm lastA_ne_one)]
            ring
          · by_cases hjl : j = Fin.last (m + 2)
            · subst hjl
              rw [ite_eq_right hj0, ite_eq_right hj1, ite_eq_left rfl,
                circleAt_apply_other θ lastA_ne_zero lastA_ne_one,
                eVert_apply_last]
              ring
            · rw [ite_eq_right hj0, ite_eq_right hj1, ite_eq_right hjl,
                circleAt_apply_other θ hj0 hj1, eVert_apply_ne hjl]
              ring
      · obtain ⟨hm0, hm1, hml⟩ := midSucc_ne ha0 hal
        rw [tubeFullFrame, Fin.cons_succ, nuVec_mid k θ ha0 hal, coordVec_apply,
          ite_eq_right hm1, ite_eq_right hml]

/-! ## Block rotation matrices in ambient coordinates -/

/-- The `(e₀, e₁)`-block rotation in explicit ambient coordinates. -/
def rotAmbient (m : ℕ) (θ : ℝ) : Matrix (Fin (m + 3)) (Fin (m + 3)) ℝ :=
  Matrix.of fun i j =>
    if i = 0 then (if j = 0 then Real.cos θ else if j = 1 then -Real.sin θ else 0)
    else if i = 1 then
      (if j = 0 then Real.sin θ else if j = 1 then Real.cos θ else 0)
    else if j = i then 1 else 0

lemma rotAmbient_apply (m : ℕ) (θ : ℝ) (i j : Fin (m + 3)) :
    rotAmbient m θ i j =
      if i = 0 then (if j = 0 then Real.cos θ else if j = 1 then -Real.sin θ else 0)
      else if i = 1 then
        (if j = 0 then Real.sin θ else if j = 1 then Real.cos θ else 0)
      else if j = i then 1 else 0 := rfl

/-- The recursively defined `SO(2)`-block generator matrix of `SOStable` is the
explicit ambient rotation. -/
lemma rotBlock_eq_rotAmbient : ∀ (m : ℕ) (θ : ℝ), rotBlock (m + 3) θ = rotAmbient m θ
  | 0, θ => by
    rw [rotBlock_three]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rzMatrix, rotAmbient_apply, Fin.ext_iff]
  | (m + 1), θ => by
    have hsucc : rotBlock (m + 4) θ = incMatrix (rotBlock (m + 3) θ) :=
      rotBlock_succ (m + 3) (by omega) θ
    rw [hsucc, rotBlock_eq_rotAmbient m θ]
    have h0 : (Fin.last (m + 3) : Fin (m + 4)) ≠ 0 := by
      intro h
      have hv := congrArg Fin.val h
      rw [Fin.val_last, Fin.val_zero] at hv
      omega
    have h1 : (Fin.last (m + 3) : Fin (m + 4)) ≠ 1 := by
      intro h
      have hv := congrArg Fin.val h
      rw [Fin.val_last, Fin.val_one] at hv
      omega
    ext i j
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last =>
        rw [incMatrix_apply_last_last, rotAmbient_apply, ite_eq_right h0, ite_eq_right h1,
          ite_eq_left rfl]
      | cast j =>
        rw [incMatrix_apply_last_castSucc, rotAmbient_apply, ite_eq_right h0, ite_eq_right h1,
          ite_eq_right (Fin.castSucc_lt_last j).ne]
    | cast i =>
      induction j using Fin.lastCases with
      | last =>
        rw [incMatrix_apply_castSucc_last, rotAmbient_apply]
        by_cases hi0 : Fin.castSucc i = 0
        · rw [ite_eq_left hi0, ite_eq_right h0, ite_eq_right h1]
        · by_cases hi1 : Fin.castSucc i = 1
          · rw [ite_eq_right hi0, ite_eq_left hi1, ite_eq_right h0, ite_eq_right h1]
          · rw [ite_eq_right hi0, ite_eq_right hi1, ite_eq_right (Fin.castSucc_lt_last i).ne']
      | cast j =>
        rw [incMatrix_apply_castSucc_castSucc, rotAmbient_apply, rotAmbient_apply]
        have hc0 : ∀ x : Fin (m + 3), Fin.castSucc x = (0 : Fin (m + 4)) ↔ x = 0 := by
          intro x
          rw [← Fin.castSucc_zero]
          exact Fin.castSucc_inj
        have hc1 : ∀ x : Fin (m + 3), Fin.castSucc x = (1 : Fin (m + 4)) ↔ x = 1 := by
          intro x
          rw [← Fin.castSucc_one]
          exact Fin.castSucc_inj
        by_cases hi0 : i = 0
        · subst hi0
          rw [ite_eq_left ((hc0 0).mpr rfl), ite_eq_left rfl]
          by_cases hj0 : j = 0
          · subst hj0
            rw [ite_eq_left ((hc0 0).mpr rfl), ite_eq_left rfl]
          · by_cases hj1 : j = 1
            · subst hj1
              rw [ite_eq_right (fun h => hj0 ((hc0 1).mp h)), ite_eq_left ((hc1 1).mpr rfl),
                ite_eq_right hj0, ite_eq_left rfl]
            · rw [ite_eq_right (fun h => hj0 ((hc0 j).mp h)),
                ite_eq_right (fun h => hj1 ((hc1 j).mp h)), ite_eq_right hj0, ite_eq_right hj1]
        · by_cases hi1 : i = 1
          · subst hi1
            rw [ite_eq_right (fun h => hi0 ((hc0 1).mp h)), ite_eq_left ((hc1 1).mpr rfl),
              ite_eq_right hi0, ite_eq_left rfl]
            by_cases hj0 : j = 0
            · subst hj0
              rw [ite_eq_left ((hc0 0).mpr rfl), ite_eq_left rfl]
            · by_cases hj1 : j = 1
              · subst hj1
                rw [ite_eq_right (fun h => hj0 ((hc0 1).mp h)), ite_eq_left ((hc1 1).mpr rfl),
                  ite_eq_right hj0, ite_eq_left rfl]
              · rw [ite_eq_right (fun h => hj0 ((hc0 j).mp h)),
                  ite_eq_right (fun h => hj1 ((hc1 j).mp h)), ite_eq_right hj0, ite_eq_right hj1]
          · rw [ite_eq_right (fun h => hi0 ((hc0 i).mp h)),
              ite_eq_right (fun h => hi1 ((hc1 i).mp h)), ite_eq_right hi0, ite_eq_right hi1]
            by_cases hji : j = i
            · subst hji
              rw [ite_eq_left rfl, ite_eq_left rfl]
            · rw [ite_eq_right (fun h => hji (Fin.castSucc_inj.mp h)), ite_eq_right hji]

/-! ## The plane-exchange rotation and the twist block -/

/-- Sign vector of the quarter rotation exchanging `e₁` and `e_last`. -/
def swapSign (m : ℕ) (i : Fin (m + 3)) : ℝ := if i = 1 then -1 else 1

/-- The transposition of index `1` and the last index. -/
def swapRotPerm (m : ℕ) : Equiv.Perm (Fin (m + 3)) :=
  Equiv.swap (1 : Fin (m + 3)) (Fin.last (m + 2))

/-- The quarter rotation in the `(e₁, e_last)`-plane (`e₁ ↦ -e_last`-conventioned
signed transposition; determinant one). -/
def swapRotMat (m : ℕ) : Matrix (Fin (m + 3)) (Fin (m + 3)) ℝ :=
  Matrix.diagonal (swapSign m) * (swapRotPerm m).permMatrix ℝ

lemma swapRotMat_apply (m : ℕ) (i j : Fin (m + 3)) :
    swapRotMat m i j
      = swapSign m i * (if j = swapRotPerm m i then 1 else 0) := by
  rw [swapRotMat, Matrix.diagonal_mul]
  simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_apply, Pi.single_apply]

lemma swapRotMat_mul_transpose (m : ℕ) :
    swapRotMat m * (swapRotMat m)ᵀ = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (swapRotPerm m i)]
  · rw [Matrix.transpose_apply, swapRotMat_apply m i, swapRotMat_apply m j]
    by_cases hij : i = j
    · subst hij
      by_cases h1 : i = 1 <;> simp [swapSign, h1]
    · have hσ : swapRotPerm m i ≠ swapRotPerm m j :=
        fun h => hij ((swapRotPerm m).injective h)
      simp [hσ, hij]
  · intro c _ hc
    rw [swapRotMat_apply m i c, ite_eq_right hc, mul_zero, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma det_swapRotMat (m : ℕ) : (swapRotMat m).det = 1 := by
  rw [swapRotMat, Matrix.det_mul, Matrix.det_diagonal, swapRotPerm,
    Matrix.det_permutation, Equiv.Perm.sign_swap (Ne.symm (lastA_ne_one (m := m)))]
  simp [swapSign]

lemma swapRotMat_mem (m : ℕ) :
    swapRotMat m ∈ Matrix.specialOrthogonalGroup (Fin (m + 3)) ℝ :=
  Matrix.mem_specialOrthogonalGroup_iff.mpr
    ⟨(Matrix.mem_orthogonalGroup_iff (Fin (m + 3)) ℝ).mpr
      (swapRotMat_mul_transpose m), det_swapRotMat m⟩

lemma swapRotMat_transpose_mem (m : ℕ) :
    (swapRotMat m)ᵀ ∈ Matrix.specialOrthogonalGroup (Fin (m + 3)) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff]
  constructor
  · rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_transpose]
    exact mul_eq_one_comm.mp (swapRotMat_mul_transpose m)
  · rw [Matrix.det_transpose]
    exact det_swapRotMat m

/-- The exchange rotation as an element of `SO(m+3)`. -/
def swapRotSO (m : ℕ) : SOGroup (m + 3) := ⟨swapRotMat m, swapRotMat_mem m⟩

lemma swapRotSO_inv_coe (m : ℕ) :
    (((swapRotSO m)⁻¹ : SOGroup (m + 3)) :
        Matrix (Fin (m + 3)) (Fin (m + 3)) ℝ) = (swapRotMat m)ᵀ := by
  have hmul : swapRotSO m * ⟨(swapRotMat m)ᵀ, swapRotMat_transpose_mem m⟩ = 1 :=
    Subtype.ext (swapRotMat_mul_transpose m)
  have hinv := eq_inv_of_mul_eq_one_right hmul
  exact congrArg Subtype.val hinv.symm

lemma swapRotMat_mul_apply (m : ℕ) (A : Matrix (Fin (m + 3)) (Fin (m + 3)) ℝ)
    (i j : Fin (m + 3)) :
    (swapRotMat m * A) i j = swapSign m i * A (swapRotPerm m i) j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (swapRotPerm m i)]
  · rw [swapRotMat_apply, ite_eq_left rfl, mul_one]
  · intro c _ hc
    rw [swapRotMat_apply, ite_eq_right hc, mul_zero, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma mul_swapRotMat_transpose_apply (m : ℕ)
    (A : Matrix (Fin (m + 3)) (Fin (m + 3)) ℝ) (i j : Fin (m + 3)) :
    (A * (swapRotMat m)ᵀ) i j = swapSign m j * A i (swapRotPerm m j) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (swapRotPerm m j)]
  · rw [Matrix.transpose_apply, swapRotMat_apply, ite_eq_left rfl, mul_one, mul_comm]
  · intro c _ hc
    rw [Matrix.transpose_apply, swapRotMat_apply, ite_eq_right hc, mul_zero, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The rotation by `φ` in the `(e₀, e_last)`-plane, realized as the conjugate of
the standard `(e₀, e₁)`-block rotation by the exchange rotation. -/
def twistMat (m : ℕ) (φ : ℝ) : Matrix (Fin (m + 3)) (Fin (m + 3)) ℝ :=
  swapRotMat m * rotAmbient m φ * (swapRotMat m)ᵀ

lemma twistMat_apply (m : ℕ) (φ : ℝ) (i j : Fin (m + 3)) :
    twistMat m φ i j = swapSign m i * swapSign m j
      * rotAmbient m φ (swapRotPerm m i) (swapRotPerm m j) := by
  rw [twistMat, mul_swapRotMat_transpose_apply, swapRotMat_mul_apply]
  ring

/-- Explicit entries of the `(e₀, e_last)`-plane rotation. -/
lemma twistMat_entries (m : ℕ) (φ : ℝ) (i j : Fin (m + 3)) :
    twistMat m φ i j =
      if i = 0 then
        (if j = 0 then Real.cos φ
          else if j = Fin.last (m + 2) then -Real.sin φ else 0)
      else if i = Fin.last (m + 2) then
        (if j = 0 then Real.sin φ
          else if j = Fin.last (m + 2) then Real.cos φ else 0)
      else if j = i then 1 else 0 := by
  have hone0 : (1 : Fin (m + 3)) ≠ 0 := Ne.symm (Fin.zero_ne_one (n := m + 1))
  have hs0 : swapSign m 0 = 1 := ite_eq_right (Fin.zero_ne_one (n := m + 1))
  have hs1 : swapSign m 1 = -1 := ite_eq_left rfl
  have hsl : swapSign m (Fin.last (m + 2)) = 1 := ite_eq_right lastA_ne_one
  have hσ0 : swapRotPerm m 0 = 0 :=
    Equiv.swap_apply_of_ne_of_ne (Fin.zero_ne_one (n := m + 1))
      (Ne.symm lastA_ne_zero)
  have hσ1 : swapRotPerm m 1 = Fin.last (m + 2) := Equiv.swap_apply_left _ _
  have hσl : swapRotPerm m (Fin.last (m + 2)) = 1 := Equiv.swap_apply_right _ _
  rw [twistMat_apply]
  by_cases hi0 : i = 0
  · subst hi0
    rw [ite_eq_left rfl, hs0, hσ0]
    by_cases hj0 : j = 0
    · subst hj0
      rw [ite_eq_left rfl, hs0, hσ0, rotAmbient_apply, ite_eq_left rfl, ite_eq_left rfl]
      ring
    · by_cases hjl : j = Fin.last (m + 2)
      · subst hjl
        rw [ite_eq_right lastA_ne_zero, ite_eq_left rfl, hsl, hσl, rotAmbient_apply,
          ite_eq_left rfl, ite_eq_right hone0, ite_eq_left rfl]
        ring
      · by_cases hj1 : j = 1
        · subst hj1
          rw [ite_eq_right hone0, ite_eq_right (Ne.symm lastA_ne_one), hs1, hσ1,
            rotAmbient_apply, ite_eq_left rfl, ite_eq_right lastA_ne_zero,
            ite_eq_right lastA_ne_one]
          ring
        · have hσj : swapRotPerm m j = j :=
            Equiv.swap_apply_of_ne_of_ne hj1 hjl
          have hsj : swapSign m j = 1 := ite_eq_right hj1
          rw [ite_eq_right hj0, ite_eq_right hjl, hsj, hσj, rotAmbient_apply, ite_eq_left rfl,
            ite_eq_right hj0, ite_eq_right hj1]
          ring
  · by_cases hi1 : i = 1
    · subst hi1
      rw [ite_eq_right hone0, ite_eq_right (Ne.symm lastA_ne_one), hs1, hσ1]
      by_cases hj1 : j = 1
      · subst hj1
        rw [ite_eq_left rfl, hs1, hσ1, rotAmbient_apply, ite_eq_right lastA_ne_zero,
          ite_eq_right lastA_ne_one, ite_eq_left rfl]
        ring
      · have hcol : rotAmbient m φ (Fin.last (m + 2)) (swapRotPerm m j) = 0 := by
          rw [rotAmbient_apply, ite_eq_right lastA_ne_zero, ite_eq_right lastA_ne_one, ite_eq_right]
          intro h
          exact hj1 ((swapRotPerm m).injective (h.trans hσ1.symm))
        rw [ite_eq_right hj1, hcol]
        ring
    · by_cases hil : i = Fin.last (m + 2)
      · subst hil
        rw [ite_eq_right lastA_ne_zero, ite_eq_left rfl, hsl, hσl]
        by_cases hj0 : j = 0
        · subst hj0
          rw [ite_eq_left rfl, hs0, hσ0, rotAmbient_apply, ite_eq_right hone0, ite_eq_left rfl,
            ite_eq_left rfl]
          ring
        · by_cases hjl : j = Fin.last (m + 2)
          · subst hjl
            rw [ite_eq_right lastA_ne_zero, ite_eq_left rfl, hsl, hσl, rotAmbient_apply,
              ite_eq_right hone0, ite_eq_left rfl, ite_eq_right hone0, ite_eq_left rfl]
            ring
          · by_cases hj1 : j = 1
            · subst hj1
              rw [ite_eq_right hone0, ite_eq_right (Ne.symm lastA_ne_one), hs1, hσ1,
                rotAmbient_apply, ite_eq_right hone0, ite_eq_left rfl,
                ite_eq_right lastA_ne_zero, ite_eq_right lastA_ne_one]
              ring
            · have hσj : swapRotPerm m j = j :=
                Equiv.swap_apply_of_ne_of_ne hj1 hjl
              have hsj : swapSign m j = 1 := ite_eq_right hj1
              rw [ite_eq_right hj0, ite_eq_right hjl, hsj, hσj, rotAmbient_apply,
                ite_eq_right hone0, ite_eq_left rfl, ite_eq_right hj0, ite_eq_right hj1]
              ring
      · have hσi : swapRotPerm m i = i := Equiv.swap_apply_of_ne_of_ne hi1 hil
        have hsi : swapSign m i = 1 := ite_eq_right hi1
        rw [ite_eq_right hi0, ite_eq_right hil, hsi, hσi]
        by_cases hji : j = i
        · subst hji
          have hσj : swapRotPerm m j = j := Equiv.swap_apply_of_ne_of_ne hi1 hil
          have hsj : swapSign m j = 1 := ite_eq_right hi1
          rw [ite_eq_left rfl, hsj, hσj, rotAmbient_apply, ite_eq_right hi0, ite_eq_right hi1,
            ite_eq_left rfl]
          ring
        · by_cases hj1 : j = 1
          · subst hj1
            have hentry : rotAmbient m φ i (swapRotPerm m 1) = 0 := by
              rw [hσ1, rotAmbient_apply, ite_eq_right hi0, ite_eq_right hi1,
                ite_eq_right (fun h => hil h.symm)]
            rw [ite_eq_right hji, hentry]
            ring
          · by_cases hjl : j = Fin.last (m + 2)
            · subst hjl
              have hentry : rotAmbient m φ i
                  (swapRotPerm m (Fin.last (m + 2))) = 0 := by
                rw [hσl, rotAmbient_apply, ite_eq_right hi0, ite_eq_right hi1,
                  ite_eq_right (fun h => hi1 h.symm)]
              rw [ite_eq_right hji, hentry]
              ring
            · have hσj : swapRotPerm m j = j :=
                Equiv.swap_apply_of_ne_of_ne hj1 hjl
              have hsj : swapSign m j = 1 := ite_eq_right hj1
              rw [ite_eq_right hji, hsj, hσj, rotAmbient_apply, ite_eq_right hi0, ite_eq_right hi1,
                ite_eq_right hji]
              ring

/-! ## The two actual chosen bridges and their ledgers -/

/-- The chosen forward bridge for the untwisted Thom-collapse class. -/
def tubeDeltaZeroBridge (n : ℕ) (hn : 0 < n) (h2 : 2 ≤ n) :
    BridgeData n (tubeDeltaZeroClass n h2) :=
  chosenBridge hn (tubeDeltaZeroClass n h2)

/-- The chosen forward bridge for the once-twisted Thom-collapse class. -/
def tubeDeltaOneBridge (n : ℕ) (hn : 0 < n) (h2 : 2 ≤ n) :
    BridgeData n (tubeDeltaOneClass n h2) :=
  chosenBridge hn (tubeDeltaOneClass n h2)

/-- The actual northern ledger of the chosen untwisted tube bridge. -/
def tubeDeltaZeroLedger (n : ℕ) (hn : 0 < n) (h2 : 2 ≤ n) : MorseLedger :=
  let B := tubeDeltaZeroBridge n hn h2
  B.northFrameLedger B.canonicalTamedField

/-- The actual northern ledger of the chosen once-twisted tube bridge. -/
def tubeDeltaOneLedger (n : ℕ) (hn : 0 < n) (h2 : 2 ≤ n) : MorseLedger :=
  let B := tubeDeltaOneBridge n hn h2
  B.northFrameLedger B.canonicalTamedField

/-- The zero-tube ledger computes precisely the northern invariant of its chosen
bridge.  This is an equality of the real geometric definitions, not a new
classification contract. -/
theorem tubeDeltaZeroLedger_delta_eq_northDelta
    (n : ℕ) (hn : 0 < n) (h2 : 2 ≤ n) :
    (tubeDeltaZeroLedger n hn h2).delta =
      (tubeDeltaZeroBridge n hn h2).northDelta := by
  let B := tubeDeltaZeroBridge n hn h2
  let V := B.canonicalTamedField
  exact (B.northFrameLedger_delta V).trans (B.northDelta_eq V).symm

/-- The one-tube ledger computes precisely the northern invariant of its chosen
bridge. -/
theorem tubeDeltaOneLedger_delta_eq_northDelta
    (n : ℕ) (hn : 0 < n) (h2 : 2 ≤ n) :
    (tubeDeltaOneLedger n hn h2).delta =
      (tubeDeltaOneBridge n hn h2).northDelta := by
  let B := tubeDeltaOneBridge n hn h2
  let V := B.canonicalTamedField
  exact (B.northFrameLedger_delta V).trans (B.northDelta_eq V).symm

/-! ## Exact reduction of the two surjectivity values -/

/-- The final zero value is equivalent to the concrete ledger computation on the
chosen bridge of the untwisted Thom class. -/
theorem tubeDeltaZeroLedger_value_iff
    (n : ℕ) (hn : 0 < n) (h2 : 2 ≤ n) :
    (tubeDeltaZeroLedger n hn h2).delta = 0 ↔
      stableNorthDelta hn (tubeDeltaZeroClass n h2) =
        Multiplicative.ofAdd 0 := by
  rw [stableNorthDelta_apply]
  change (tubeDeltaZeroLedger n hn h2).delta = 0 ↔
    Multiplicative.ofAdd ((tubeDeltaZeroBridge n hn h2).northDelta) =
      Multiplicative.ofAdd 0
  rw [tubeDeltaZeroLedger_delta_eq_northDelta]
  exact Multiplicative.ofAdd.injective.eq_iff

/-- The final one value is equivalent to the concrete ledger computation on the
chosen bridge of the once-twisted Thom class. -/
theorem tubeDeltaOneLedger_value_iff
    (n : ℕ) (hn : 0 < n) (h2 : 2 ≤ n) :
    (tubeDeltaOneLedger n hn h2).delta = 1 ↔
      stableNorthDelta hn (tubeDeltaOneClass n h2) =
        Multiplicative.ofAdd 1 := by
  rw [stableNorthDelta_apply]
  change (tubeDeltaOneLedger n hn h2).delta = 1 ↔
    Multiplicative.ofAdd ((tubeDeltaOneBridge n hn h2).northDelta) =
      Multiplicative.ofAdd 1
  rw [tubeDeltaOneLedger_delta_eq_northDelta]
  exact Multiplicative.ofAdd.injective.eq_iff

/-! ## Choice independence at the explicit tube classes -/

/-- The bridge built from the exact affine tube approximation is connected to
the globally chosen bridge for the same Thom class.  This is the concrete
transport path along which the explicit frame computation will be carried. -/
theorem exists_signedCobordism_tubeExplicitBridge_to_chosen (m k : ℕ) :
    Nonempty (SignedFramedLevelCobordism
      (tubeExplicitBridge (m := m) k).fiberSign
      (chosenBridge (by omega : 0 < m + 2)
        (tubeThomStableClass (m := m) k)).fiberSign) :=
  exists_signedBridgeCobordism (by omega)
    (tubeExplicitBridge (m := m) k)
    (chosenBridge (by omega) (tubeThomStableClass (m := m) k))

/-- Every forward bridge representing the untwisted tube class is connected
to the actual chosen bridge by a signed framed cobordism. -/
theorem exists_signedCobordism_to_tubeDeltaZeroBridge
    (n : ℕ) (hn : 0 < n) (h2 : 2 ≤ n)
    (B : BridgeData n (tubeDeltaZeroClass n h2)) :
    Nonempty (SignedFramedLevelCobordism B.fiberSign
      (tubeDeltaZeroBridge n hn h2).fiberSign) :=
  exists_signedBridgeCobordism hn B (tubeDeltaZeroBridge n hn h2)

/-- Every forward bridge representing the once-twisted tube class is connected to
the actual chosen bridge by a signed framed cobordism. -/
theorem exists_signedCobordism_to_tubeDeltaOneBridge
    (n : ℕ) (hn : 0 < n) (h2 : 2 ≤ n)
    (B : BridgeData n (tubeDeltaOneClass n h2)) :
    Nonempty (SignedFramedLevelCobordism B.fiberSign
      (tubeDeltaOneBridge n hn h2).fiberSign) :=
  exists_signedBridgeCobordism hn B (tubeDeltaOneBridge n hn h2)

/-- Once the two concrete ledger calculations are supplied, the existing
surjectivity theorem applies with the actual tube Thom classes as witnesses. -/
theorem stableNorthDelta_surjective_of_tubeLedger_values
    (n : ℕ) (hn : 0 < n) (h2 : 2 ≤ n)
    (hzero : (tubeDeltaZeroLedger n hn h2).delta = 0)
    (hone : (tubeDeltaOneLedger n hn h2).delta = 1) :
    Function.Surjective (stableNorthDelta hn) := by
  apply stableNorthDelta_surjective_of_zero_one hn
    (tubeDeltaZeroClass n h2) (tubeDeltaOneClass n h2)
  · exact (tubeDeltaZeroLedger_value_iff n hn h2).mp hzero
  · exact (tubeDeltaOneLedger_value_iff n hn h2).mp hone

end Submission
