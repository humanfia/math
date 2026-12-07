import Submission.IntegralReflection

namespace Submission.Catalogue

noncomputable section

open Matrix

/-- The canonical integral order-three rotation. -/
def integralRotationThreeMatrix : Matrix (Fin 2) (Fin 2) ℤ :=
  !![-1, -1; 1, 0]

/-- The inverse of the canonical integral order-three rotation. -/
def integralRotationThreeInverseMatrix : Matrix (Fin 2) (Fin 2) ℤ :=
  !![0, 1; -1, -1]

/-- The canonical integral order-four rotation. -/
def integralRotationFourMatrix : Matrix (Fin 2) (Fin 2) ℤ :=
  !![0, -1; 1, 0]

/-- The inverse of the canonical integral order-four rotation. -/
def integralRotationFourInverseMatrix : Matrix (Fin 2) (Fin 2) ℤ :=
  !![0, 1; -1, 0]

/-- The canonical integral order-six rotation. -/
def integralRotationSixMatrix : Matrix (Fin 2) (Fin 2) ℤ :=
  !![0, -1; 1, 1]

/-- The inverse of the canonical integral order-six rotation. -/
def integralRotationSixInverseMatrix : Matrix (Fin 2) (Fin 2) ℤ :=
  !![1, 1; -1, 0]

/-- The second order-three reflection-coset representative. -/
def oddHexagonalReflectionMatrix : Matrix (Fin 2) (Fin 2) ℤ :=
  nonsplitIntegralReflectionMatrix * integralRotationSixMatrix

/-- The four integral reflections normalizing the square rotation subgroup. -/
def squareReflectionCandidates : Finset (Matrix (Fin 2) (Fin 2) ℤ) :=
  {splitIntegralReflectionMatrix,
    splitIntegralReflectionMatrix * integralRotationFourMatrix,
    splitIntegralReflectionMatrix * integralRotationFourMatrix ^ 2,
    splitIntegralReflectionMatrix * integralRotationFourMatrix ^ 3}

/--
The six integral reflections normalizing the triangular and hexagonal
rotation subgroups.
-/
def hexagonalReflectionCandidates : Finset (Matrix (Fin 2) (Fin 2) ℤ) :=
  {nonsplitIntegralReflectionMatrix,
    nonsplitIntegralReflectionMatrix * integralRotationSixMatrix,
    nonsplitIntegralReflectionMatrix * integralRotationSixMatrix ^ 2,
    nonsplitIntegralReflectionMatrix * integralRotationSixMatrix ^ 3,
    nonsplitIntegralReflectionMatrix * integralRotationSixMatrix ^ 4,
    nonsplitIntegralReflectionMatrix * integralRotationSixMatrix ^ 5}

private theorem mem_squareReflectionCandidates_of_shape
    (F : Matrix (Fin 2) (Fin 2) ℤ)
    (hdet : F.det = -1)
    (hshape :
      F 1 0 = F 0 1 ∧ F 1 1 = -F 0 0) :
    F ∈ squareReflectionCandidates := by
  let a : ℤ := F 0 0
  let b : ℤ := F 0 1
  have hF : F = !![a, b; b, -a] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [a, b, hshape.1, hshape.2]
  have hnorm : a ^ 2 + b ^ 2 = 1 := by
    rw [Matrix.det_fin_two] at hdet
    dsimp [a, b] at hdet ⊢
    rw [hshape.1, hshape.2] at hdet
    nlinarith
  have haSq : a ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg b]
  have hbSq : b ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg a]
  have haLower : -2 < a := by nlinarith
  have haUpper : a < 2 := by nlinarith
  have hbLower : -2 < b := by nlinarith
  have hbUpper : b < 2 := by nlinarith
  have haLower' : -1 ≤ a := by omega
  have haUpper' : a ≤ 1 := by omega
  have hbLower' : -1 ≤ b := by omega
  have hbUpper' : b ≤ 1 := by omega
  rw [hF]
  interval_cases a
  all_goals interval_cases b
  all_goals norm_num at hnorm
  all_goals norm_num
  all_goals decide

private theorem mem_hexagonalReflectionCandidates_of_shape
    (F : Matrix (Fin 2) (Fin 2) ℤ)
    (hdet : F.det = -1)
    (hshape :
      F 0 1 = F 0 0 + F 1 0 ∧ F 1 1 = -F 0 0) :
    F ∈ hexagonalReflectionCandidates := by
  let a : ℤ := F 0 0
  let c : ℤ := F 1 0
  have hF : F = !![a, a + c; c, -a] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [a, c, hshape.1, hshape.2]
  have hnorm : a ^ 2 + a * c + c ^ 2 = 1 := by
    rw [Matrix.det_fin_two] at hdet
    dsimp [a, c] at hdet ⊢
    rw [hshape.1, hshape.2] at hdet
    nlinarith
  have haSq : a ^ 2 ≤ 2 := by
    nlinarith [sq_nonneg (a + c), sq_nonneg c]
  have hcSq : c ^ 2 ≤ 2 := by
    nlinarith [sq_nonneg (a + c), sq_nonneg a]
  have haLower : -2 < a := by nlinarith
  have haUpper : a < 2 := by nlinarith
  have hcLower : -2 < c := by nlinarith
  have hcUpper : c < 2 := by nlinarith
  have haLower' : -1 ≤ a := by omega
  have haUpper' : a ≤ 1 := by omega
  have hcLower' : -1 ≤ c := by omega
  have hcUpper' : c ≤ 1 := by omega
  rw [hF]
  interval_cases a
  all_goals interval_cases c
  all_goals norm_num at hnorm
  all_goals norm_num
  all_goals decide

/--
Every integral reflection inverting the canonical order-four rotation is one
of the four square-lattice reflection matrices.
-/
theorem integralOrderFour_reflection_mem_candidates
    (F : Matrix (Fin 2) (Fin 2) ℤ)
    (hdet : F.det = -1)
    (hrel :
      F * integralRotationFourMatrix =
        integralRotationFourInverseMatrix * F) :
    F ∈ squareReflectionCandidates := by
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 0) hrel
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 1) hrel
  have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 1 0) hrel
  have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 1 1) hrel
  simp [integralRotationFourMatrix, integralRotationFourInverseMatrix,
    Matrix.mul_apply, Fin.sum_univ_two] at h00 h01 h10 h11
  apply mem_squareReflectionCandidates_of_shape F hdet
  constructor <;> omega

/--
Every integral reflection inverting the canonical order-six rotation is one
of the six hexagonal-lattice reflection matrices.
-/
theorem integralOrderSix_reflection_mem_candidates
    (F : Matrix (Fin 2) (Fin 2) ℤ)
    (hdet : F.det = -1)
    (hrel :
      F * integralRotationSixMatrix =
        integralRotationSixInverseMatrix * F) :
    F ∈ hexagonalReflectionCandidates := by
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 0) hrel
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 1) hrel
  have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 1 0) hrel
  have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 1 1) hrel
  simp [integralRotationSixMatrix, integralRotationSixInverseMatrix,
    Matrix.mul_apply, Fin.sum_univ_two] at h00 h01 h10 h11
  apply mem_hexagonalReflectionCandidates_of_shape F hdet
  constructor <;> omega

/--
The same six hexagonal reflections are precisely the integral reflections
inverting the canonical order-three rotation.
-/
theorem integralOrderThree_reflection_mem_candidates
    (F : Matrix (Fin 2) (Fin 2) ℤ)
    (hdet : F.det = -1)
    (hrel :
      F * integralRotationThreeMatrix =
        integralRotationThreeInverseMatrix * F) :
    F ∈ hexagonalReflectionCandidates := by
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 0) hrel
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 1) hrel
  have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 1 0) hrel
  have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 1 1) hrel
  simp [integralRotationThreeMatrix, integralRotationThreeInverseMatrix,
    Matrix.mul_apply, Fin.sum_univ_two] at h00 h01 h10 h11
  apply mem_hexagonalReflectionCandidates_of_shape F hdet
  constructor <;> omega

/-- Every square-lattice reflection differs from the split reflection by a rotation. -/
theorem mem_squareReflectionCandidates_iff
    (F : Matrix (Fin 2) (Fin 2) ℤ) :
    F ∈ squareReflectionCandidates ↔
      ∃ k : Fin 4,
        F =
          splitIntegralReflectionMatrix *
            integralRotationFourMatrix ^ (k : ℕ) := by
  constructor
  · intro hF
    simp only [squareReflectionCandidates, Finset.mem_insert,
      Finset.mem_singleton] at hF
    rcases hF with hF | hF | hF | hF
    · exact ⟨0, by simpa using hF⟩
    · exact ⟨1, by simpa using hF⟩
    · exact ⟨2, by simpa using hF⟩
    · exact ⟨3, by simpa using hF⟩
  · rintro ⟨k, rfl⟩
    fin_cases k <;>
      simp [squareReflectionCandidates]

/-- Every hexagonal reflection differs from the nonsplit reflection by a rotation. -/
theorem mem_hexagonalReflectionCandidates_iff
    (F : Matrix (Fin 2) (Fin 2) ℤ) :
    F ∈ hexagonalReflectionCandidates ↔
      ∃ k : Fin 6,
        F =
          nonsplitIntegralReflectionMatrix *
            integralRotationSixMatrix ^ (k : ℕ) := by
  constructor
  · intro hF
    simp only [hexagonalReflectionCandidates, Finset.mem_insert,
      Finset.mem_singleton] at hF
    rcases hF with hF | hF | hF | hF | hF | hF
    · exact ⟨0, by simpa using hF⟩
    · exact ⟨1, by simpa using hF⟩
    · exact ⟨2, by simpa using hF⟩
    · exact ⟨3, by simpa using hF⟩
    · exact ⟨4, by simpa using hF⟩
    · exact ⟨5, by simpa using hF⟩
  · rintro ⟨k, rfl⟩
    fin_cases k <;>
      simp [hexagonalReflectionCandidates]

/--
Modulo powers of the order-three rotation, the six hexagonal reflections
split into two cosets.  These are the two integral `D₃` point-group shapes.
-/
theorem mem_hexagonalReflectionCandidates_orderThree_cosets
    (F : Matrix (Fin 2) (Fin 2) ℤ)
    (hF : F ∈ hexagonalReflectionCandidates) :
    (∃ k : Fin 3,
      F =
        nonsplitIntegralReflectionMatrix *
          integralRotationThreeMatrix ^ (k : ℕ)) ∨
    (∃ k : Fin 3,
      F =
        oddHexagonalReflectionMatrix *
          integralRotationThreeMatrix ^ (k : ℕ)) := by
  obtain ⟨k, rfl⟩ :=
    (mem_hexagonalReflectionCandidates_iff _).mp hF
  fin_cases k
  · left
    exact ⟨0, by decide⟩
  · right
    exact ⟨0, by decide⟩
  · left
    exact ⟨1, by decide⟩
  · right
    exact ⟨1, by decide⟩
  · left
    exact ⟨2, by decide⟩
  · right
    exact ⟨2, by decide⟩

end

end Submission.Catalogue
