import Submission.ParallelVolume

open LeanEval.ConvexGeometry
open scoped NNReal

namespace Submission

theorem Polynomial.eq_of_eval_eq_nnreal {p q : Polynomial ℝ}
    (h : ∀ r : ℝ≥0, p.eval (r : ℝ) = q.eval (r : ℝ)) :
    p = q := by
  apply sub_eq_zero.mp
  apply Polynomial.eq_zero_of_infinite_isRoot
  refine (Set.infinite_range_of_injective NNReal.coe_injective).mono ?_
  rintro x ⟨r, rfl⟩
  simp [Polynomial.IsRoot, h]

theorem Polynomial.coeff_eq_of_eval_eq_nnreal {p q : Polynomial ℝ}
    (h : ∀ r : ℝ≥0, p.eval (r : ℝ) = q.eval (r : ℝ)) (i : ℕ) :
    p.coeff i = q.coeff i := by
  rw [Polynomial.eq_of_eval_eq_nnreal h]

theorem Polynomial.eq_of_natDegree_le_of_eval_fin {n : ℕ} {p q : Polynomial ℝ}
    (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ n)
    (h : ∀ i : Fin (n + 1), p.eval ((i : ℕ) : ℝ) = q.eval ((i : ℕ) : ℝ)) :
    p = q := by
  apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq p q
      (f := fun i : Fin (n + 1) ↦ ((i : ℕ) : ℝ))
  · intro i j hij
    apply Fin.ext
    change ((i : ℕ) : ℝ) = ((j : ℕ) : ℝ) at hij
    exact Nat.cast_injective hij
  · exact h
  · simp [hp, hq]

def steinerInterpolationNode {n : ℕ} (i : Fin (n + 1)) : ℝ :=
  (i : ℕ)

theorem steinerInterpolationNode_injective (n : ℕ) :
    Function.Injective (steinerInterpolationNode (n := n)) := by
  intro i j hij
  apply Fin.ext
  change ((i : ℕ) : ℝ) = ((j : ℕ) : ℝ) at hij
  exact Nat.cast_injective hij

noncomputable def steinerInterpolation (n : ℕ) (K : ConvexBody (E n)) : Polynomial ℝ :=
  Lagrange.interpolate (Finset.univ : Finset (Fin (n + 1)))
      (steinerInterpolationNode (n := n)) fun i ↦
    Helpers.convexBodyVolume
      (Helpers.parallelBody K ((i : ℕ) : ℝ≥0))

theorem steinerInterpolation_eval_node (n : ℕ) (K : ConvexBody (E n))
    (i : Fin (n + 1)) :
    (steinerInterpolation n K).eval (steinerInterpolationNode i) =
      Helpers.convexBodyVolume
        (Helpers.parallelBody K ((i : ℕ) : ℝ≥0)) := by
  unfold steinerInterpolation
  exact Lagrange.eval_interpolate_at_node _
    (steinerInterpolationNode_injective n).injOn (Finset.mem_univ i)

theorem steinerInterpolation_natDegree_le (n : ℕ) (K : ConvexBody (E n)) :
    (steinerInterpolation n K).natDegree ≤ n := by
  apply Polynomial.natDegree_le_of_degree_le
  simpa [steinerInterpolation] using
    Lagrange.degree_interpolate_le
      (s := (Finset.univ : Finset (Fin (n + 1))))
      (v := steinerInterpolationNode (n := n))
      (fun i : Fin (n + 1) ↦
        Helpers.convexBodyVolume
          (Helpers.parallelBody K ((i : ℕ) : ℝ≥0)))
      (steinerInterpolationNode_injective n).injOn

noncomputable def unitBallSteinerPolynomial (n : ℕ) : Polynomial ℝ :=
  Polynomial.C (Helpers.convexBodyVolume (Helpers.unitBall n)) *
    (Polynomial.X + 1) ^ n

theorem unitBallSteinerPolynomial_natDegree_le (n : ℕ) :
    (unitBallSteinerPolynomial n).natDegree ≤ n := by
  unfold unitBallSteinerPolynomial
  calc
    (Polynomial.C (Helpers.convexBodyVolume (Helpers.unitBall n)) *
        (Polynomial.X + 1) ^ n).natDegree ≤
        (Polynomial.C (Helpers.convexBodyVolume (Helpers.unitBall n))).natDegree +
          ((Polynomial.X + 1) ^ n).natDegree := Polynomial.natDegree_mul_le
    _ ≤ 0 + n * 1 := by
      apply Nat.add_le_add
      · simp
      · calc
          ((Polynomial.X + (1 : Polynomial ℝ)) ^ n).natDegree ≤
              n * (Polynomial.X + (1 : Polynomial ℝ)).natDegree :=
            Polynomial.natDegree_pow_le
          _ = n * 1 := by
            rw [show (1 : Polynomial ℝ) = Polynomial.C 1 by rfl,
              Polynomial.natDegree_X_add_C]
    _ = n := by simp

theorem unitBallSteinerPolynomial_eval (n : ℕ) (r : ℝ≥0) :
    (unitBallSteinerPolynomial n).eval (r : ℝ) =
      Helpers.convexBodyVolume
        (Helpers.parallelBody (Helpers.unitBall n) r) := by
  rw [Helpers.parallelBody_unitBall, Helpers.convexBodyVolume_smul]
  simp [unitBallSteinerPolynomial, add_comm, mul_comm]

theorem steinerInterpolation_unitBall (n : ℕ) :
    steinerInterpolation n (Helpers.unitBall n) = unitBallSteinerPolynomial n := by
  apply Polynomial.eq_of_natDegree_le_of_eval_fin
    (steinerInterpolation_natDegree_le n (Helpers.unitBall n))
    (unitBallSteinerPolynomial_natDegree_le n)
  intro i
  change (steinerInterpolation n (Helpers.unitBall n)).eval
      (steinerInterpolationNode i) =
    (unitBallSteinerPolynomial n).eval (steinerInterpolationNode i)
  rw [steinerInterpolation_eval_node]
  exact (unitBallSteinerPolynomial_eval n ((i : ℕ) : ℝ≥0)).symm

def HasSteinerFormula {n : ℕ} (K : ConvexBody (E n)) : Prop :=
  ∀ r : ℝ≥0, (steinerInterpolation n K).eval (r : ℝ) =
    Helpers.convexBodyVolume (Helpers.parallelBody K r)

theorem unitBall_hasSteinerFormula (n : ℕ) :
    HasSteinerFormula (Helpers.unitBall n) := by
  intro r
  rw [steinerInterpolation_unitBall, unitBallSteinerPolynomial_eval]

noncomputable def scaledUnitBallSteinerPolynomial (n : ℕ) (s : ℝ≥0) : Polynomial ℝ :=
  Polynomial.C (Helpers.convexBodyVolume (Helpers.unitBall n)) *
    (Polynomial.X + Polynomial.C (s : ℝ)) ^ n

theorem scaledUnitBallSteinerPolynomial_natDegree_le (n : ℕ) (s : ℝ≥0) :
    (scaledUnitBallSteinerPolynomial n s).natDegree ≤ n := by
  unfold scaledUnitBallSteinerPolynomial
  calc
    (Polynomial.C (Helpers.convexBodyVolume (Helpers.unitBall n)) *
        (Polynomial.X + Polynomial.C (s : ℝ)) ^ n).natDegree ≤
        (Polynomial.C (Helpers.convexBodyVolume (Helpers.unitBall n))).natDegree +
          ((Polynomial.X + Polynomial.C (s : ℝ)) ^ n).natDegree :=
      Polynomial.natDegree_mul_le
    _ ≤ 0 + n * 1 := by
      apply Nat.add_le_add
      · simp
      · calc
          ((Polynomial.X + Polynomial.C (s : ℝ)) ^ n).natDegree ≤
              n * (Polynomial.X + Polynomial.C (s : ℝ)).natDegree :=
            Polynomial.natDegree_pow_le
          _ = n * 1 := by rw [Polynomial.natDegree_X_add_C]
    _ = n := by simp

theorem scaledUnitBallSteinerPolynomial_eval (n : ℕ) (s r : ℝ≥0) :
    (scaledUnitBallSteinerPolynomial n s).eval (r : ℝ) =
      Helpers.convexBodyVolume
        (Helpers.parallelBody (s • Helpers.unitBall n) r) := by
  rw [Helpers.parallelBody_scaled_unitBall, Helpers.convexBodyVolume_smul]
  simp [scaledUnitBallSteinerPolynomial, add_comm, mul_comm]

theorem steinerInterpolation_scaled_unitBall (n : ℕ) (s : ℝ≥0) :
    steinerInterpolation n (s • Helpers.unitBall n) =
      scaledUnitBallSteinerPolynomial n s := by
  apply Polynomial.eq_of_natDegree_le_of_eval_fin
    (steinerInterpolation_natDegree_le n (s • Helpers.unitBall n))
    (scaledUnitBallSteinerPolynomial_natDegree_le n s)
  intro i
  change (steinerInterpolation n (s • Helpers.unitBall n)).eval
      (steinerInterpolationNode i) =
    (scaledUnitBallSteinerPolynomial n s).eval (steinerInterpolationNode i)
  rw [steinerInterpolation_eval_node]
  exact (scaledUnitBallSteinerPolynomial_eval n s ((i : ℕ) : ℝ≥0)).symm

noncomputable def intrinsicVolumeCandidate (n : ℕ) (i : Fin (n + 1))
    (K : ConvexBody (E n)) : ℝ :=
  (steinerInterpolation n K).coeff (n - (i : ℕ))

theorem intrinsicVolumeCandidate_top (n : ℕ) (K : ConvexBody (E n)) :
    intrinsicVolumeCandidate n (Fin.last n) K = Helpers.convexBodyVolume K := by
  unfold intrinsicVolumeCandidate
  rw [Fin.val_last, Nat.sub_self, Polynomial.coeff_zero_eq_eval_zero]
  let i : Fin (n + 1) := ⟨0, Nat.zero_lt_succ n⟩
  have h := steinerInterpolation_eval_node n K i
  simpa [i, steinerInterpolationNode] using h

theorem steinerInterpolation_coeff_eq_sum (n j : ℕ) (K : ConvexBody (E n)) :
    (steinerInterpolation n K).coeff j =
      ∑ i : Fin (n + 1),
        Helpers.convexBodyVolume (Helpers.parallelBody K ((i : ℕ) : ℝ≥0)) *
          (Lagrange.basis (Finset.univ : Finset (Fin (n + 1)))
            (steinerInterpolationNode (n := n)) i).coeff j := by
  unfold steinerInterpolation
  rw [Lagrange.interpolate_apply]
  change Polynomial.lcoeff ℝ j (∑ i : Fin (n + 1),
    Polynomial.C (Helpers.convexBodyVolume
      (Helpers.parallelBody K ((i : ℕ) : ℝ≥0))) *
        Lagrange.basis (Finset.univ : Finset (Fin (n + 1)))
          (steinerInterpolationNode (n := n)) i) = _
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul]

theorem continuous_intrinsicVolumeCandidate (n : ℕ) (i : Fin (n + 1)) :
    Continuous (intrinsicVolumeCandidate n i) := by
  have hcontinuous : Continuous (fun K : ConvexBody (E n) ↦
      ∑ j : Fin (n + 1),
        Helpers.convexBodyVolume (Helpers.parallelBody K ((j : ℕ) : ℝ≥0)) *
          (Lagrange.basis (Finset.univ : Finset (Fin (n + 1)))
            (steinerInterpolationNode (n := n)) j).coeff (n - (i : ℕ))) := by
    apply continuous_finsetSum
    intro j _
    exact (continuous_parallelBodyVolume ((j : ℕ) : ℝ≥0)).mul continuous_const
  apply hcontinuous.congr
  intro K
  rw [intrinsicVolumeCandidate, steinerInterpolation_coeff_eq_sum]

theorem intrinsicVolumeCandidate_unitBall (n : ℕ) (i : Fin (n + 1)) :
    intrinsicVolumeCandidate n i (Helpers.unitBall n) =
      Helpers.convexBodyVolume (Helpers.unitBall n) *
        (n.choose (n - (i : ℕ)) : ℝ) := by
  rw [intrinsicVolumeCandidate, steinerInterpolation_unitBall]
  unfold unitBallSteinerPolynomial
  rw [Polynomial.coeff_C_mul,
    show (1 : Polynomial ℝ) = Polynomial.C 1 by rfl,
    Polynomial.coeff_X_add_C_pow]
  simp

theorem intrinsicVolumeCandidate_unitBall_ne_zero (n : ℕ) (i : Fin (n + 1)) :
    intrinsicVolumeCandidate n i (Helpers.unitBall n) ≠ 0 := by
  rw [intrinsicVolumeCandidate_unitBall]
  exact mul_ne_zero (Helpers.convexBodyVolume_unitBall_pos n).ne'
    (Nat.cast_ne_zero.mpr (Nat.choose_ne_zero (Nat.sub_le n (i : ℕ))))

theorem intrinsicVolumeCandidate_scaled_unitBall (n : ℕ) (i : Fin (n + 1))
    (s : ℝ≥0) :
    intrinsicVolumeCandidate n i (s • Helpers.unitBall n) =
      (s : ℝ) ^ (i : ℕ) * intrinsicVolumeCandidate n i (Helpers.unitBall n) := by
  rw [intrinsicVolumeCandidate, steinerInterpolation_scaled_unitBall]
  unfold scaledUnitBallSteinerPolynomial
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_add_C_pow,
    Nat.sub_sub_self (Nat.le_of_lt_succ i.isLt), intrinsicVolumeCandidate_unitBall]
  ring

theorem steinerInterpolation_translation_invariant {n : ℕ}
    (A B : ConvexBody (E n)) (t : E n)
    (hB : (B : Set (E n)) = (fun x ↦ x + t) '' (A : Set (E n))) :
    steinerInterpolation n A = steinerInterpolation n B := by
  unfold steinerInterpolation
  apply congrArg (Lagrange.interpolate (Finset.univ : Finset (Fin (n + 1)))
    (steinerInterpolationNode (n := n)))
  funext i
  exact Helpers.parallelBodyVolume_translation_invariant A B t hB ((i : ℕ) : ℝ≥0)

theorem intrinsicVolumeCandidate_translation_invariant {n : ℕ}
    (i : Fin (n + 1)) (A B : ConvexBody (E n)) (t : E n)
    (hB : (B : Set (E n)) = (fun x ↦ x + t) '' (A : Set (E n))) :
    intrinsicVolumeCandidate n i A = intrinsicVolumeCandidate n i B := by
  unfold intrinsicVolumeCandidate
  rw [steinerInterpolation_translation_invariant A B t hB]

theorem steinerInterpolation_linearIsometry_invariant {n : ℕ}
    (A B : ConvexBody (E n)) (e : E n ≃ₗᵢ[ℝ] E n)
    (hB : (B : Set (E n)) = e '' (A : Set (E n))) :
    steinerInterpolation n B = steinerInterpolation n A := by
  unfold steinerInterpolation
  apply congrArg (Lagrange.interpolate (Finset.univ : Finset (Fin (n + 1)))
    (steinerInterpolationNode (n := n)))
  funext i
  exact Helpers.parallelBodyVolume_linearIsometry_invariant A B e hB ((i : ℕ) : ℝ≥0)

theorem intrinsicVolumeCandidate_linearIsometry_invariant {n : ℕ}
    (i : Fin (n + 1)) (A B : ConvexBody (E n)) (e : E n ≃ₗᵢ[ℝ] E n)
    (hB : (B : Set (E n)) = e '' (A : Set (E n))) :
    intrinsicVolumeCandidate n i B = intrinsicVolumeCandidate n i A := by
  unfold intrinsicVolumeCandidate
  rw [steinerInterpolation_linearIsometry_invariant A B e hB]

theorem steinerInterpolation_additive {n : ℕ} (A B C D : ConvexBody (E n))
    (hU : (A : Set (E n)) = (C : Set (E n)) ∪ (D : Set (E n)))
    (hI : (B : Set (E n)) = (C : Set (E n)) ∩ (D : Set (E n))) :
    steinerInterpolation n A + steinerInterpolation n B =
      steinerInterpolation n C + steinerInterpolation n D := by
  unfold steinerInterpolation
  rw [← map_add, ← map_add]
  apply congrArg (Lagrange.interpolate (Finset.univ : Finset (Fin (n + 1)))
    (steinerInterpolationNode (n := n)))
  funext i
  exact parallelBodyVolume_additive A B C D hU hI ((i : ℕ) : ℝ≥0)

theorem intrinsicVolumeCandidate_additive {n : ℕ} (i : Fin (n + 1))
    (A B C D : ConvexBody (E n))
    (hU : (A : Set (E n)) = (C : Set (E n)) ∪ (D : Set (E n)))
    (hI : (B : Set (E n)) = (C : Set (E n)) ∩ (D : Set (E n))) :
    intrinsicVolumeCandidate n i A + intrinsicVolumeCandidate n i B =
      intrinsicVolumeCandidate n i C + intrinsicVolumeCandidate n i D := by
  have h := congrArg (Polynomial.lcoeff ℝ (n - (i : ℕ)))
    (steinerInterpolation_additive A B C D hU hI)
  simpa only [map_add, Polynomial.lcoeff_apply, intrinsicVolumeCandidate] using h

theorem intrinsicVolumeCandidate_isValuation (n : ℕ) (i : Fin (n + 1)) :
    IsValuation (intrinsicVolumeCandidate n i) := by
  refine ⟨continuous_intrinsicVolumeCandidate n i, ?_, ?_, ?_⟩
  · exact intrinsicVolumeCandidate_additive i
  · exact intrinsicVolumeCandidate_linearIsometry_invariant i
  · exact intrinsicVolumeCandidate_translation_invariant i

noncomputable def intrinsicValuation (n : ℕ) (i : Fin (n + 1)) : valuations n :=
  ⟨intrinsicVolumeCandidate n i, intrinsicVolumeCandidate_isValuation n i⟩

@[simp]
theorem intrinsicValuation_apply {n : ℕ} (i : Fin (n + 1)) (K : ConvexBody (E n)) :
    (intrinsicValuation n i : ConvexBody (E n) → ℝ) K =
      intrinsicVolumeCandidate n i K :=
  rfl

end Submission
