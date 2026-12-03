import Mathlib

open Topology Filter Set Polynomial Function

abbrev putnam_1981_b4_solution : Prop := False
-- False

private def putnam_1981_b4_matrix (a b c d t : ℝ) : Matrix (Fin 5) (Fin 7) ℝ :=
  !![a, b, 0, 0, 0, 0, 0;
     c, d, 0, t, 0, 0, 0;
     0, 0, 0, 0, t, 0, 0;
     0, 0, 0, 0, 0, t, 0;
     0, 0, 0, 0, 0, 0, t]

private def putnam_1981_b4_lowLeft : Matrix (Fin 5) (Fin 2) ℝ :=
  !![1, 0;
     0, 1;
     0, 0;
     0, 0;
     0, 0]

private def putnam_1981_b4_lowRight (a b c d : ℝ) : Matrix (Fin 2) (Fin 7) ℝ :=
  !![a, b, 0, 0, 0, 0, 0;
     c, d, 0, 0, 0, 0, 0]

private def putnam_1981_b4_oneLeft : Matrix (Fin 5) (Fin 1) ℝ :=
  !![1;
     0;
     0;
     0;
     0]

private def putnam_1981_b4_oneRight : Matrix (Fin 1) (Fin 7) ℝ :=
  !![1, 0, 0, 0, 0, 0, 0]

private def putnam_1981_b4_highLeft : Matrix (Fin 5) (Fin 4) ℝ :=
  !![0, 0, 0, 0;
     1, 0, 0, 0;
     0, 1, 0, 0;
     0, 0, 1, 0;
     0, 0, 0, 1]

private def putnam_1981_b4_highRight : Matrix (Fin 4) (Fin 7) ℝ :=
  !![0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 1]

private def putnam_1981_b4_rows01 : Fin 2 → Fin 5 := Fin.castAdd 3

private def putnam_1981_b4_cols01 : Fin 2 → Fin 7 := Fin.castAdd 5

private def putnam_1981_b4_rowsHigh : Fin 4 → Fin 5 := Fin.natAdd 1

private def putnam_1981_b4_colsHigh : Fin 4 → Fin 7 := Fin.natAdd 3

private def putnam_1981_b4_colsRank5 : Fin 5 → Fin 7 :=
  ![0, 3, 4, 5, 6]

private lemma putnam_1981_b4_rank_submatrix_le
    {m n m₀ n₀ : Type} [Fintype m] [Fintype n] [Fintype m₀] [Fintype n₀]
    (A : Matrix m n ℝ) (r : m₀ → m) (c : n₀ → n) :
    (A.submatrix r c).rank ≤ A.rank := by
  classical
  rw [← Matrix.cRank_toNat_eq_rank, ← Matrix.cRank_toNat_eq_rank]
  exact Cardinal.toNat_le_toNat (Matrix.cRank_submatrix_le A r c)
    (lt_of_le_of_lt (Matrix.cRank_le_card_height A) (by simp))

private lemma putnam_1981_b4_matrix_linear
    (r s a₁ b₁ c₁ d₁ t₁ a₂ b₂ c₂ d₂ t₂ : ℝ) :
    r • putnam_1981_b4_matrix a₁ b₁ c₁ d₁ t₁ +
        s • putnam_1981_b4_matrix a₂ b₂ c₂ d₂ t₂ =
      putnam_1981_b4_matrix
        (r * a₁ + s * a₂) (r * b₁ + s * b₂) (r * c₁ + s * c₂)
        (r * d₁ + s * d₂) (r * t₁ + s * t₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [putnam_1981_b4_matrix]

private lemma putnam_1981_b4_rank_t_zero_le_two (a b c d : ℝ) :
    (putnam_1981_b4_matrix a b c d 0).rank ≤ 2 := by
  have hfac :
      putnam_1981_b4_matrix a b c d 0 =
        putnam_1981_b4_lowLeft * putnam_1981_b4_lowRight a b c d := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [putnam_1981_b4_matrix, putnam_1981_b4_lowLeft,
        putnam_1981_b4_lowRight, Matrix.mul_apply]
  rw [hfac]
  exact (Matrix.rank_mul_le_right _ _).trans (Matrix.rank_le_height _)

private lemma putnam_1981_b4_rank_ge_four_of_t_ne_zero
    (a b c d t : ℝ) (ht : t ≠ 0) :
    4 ≤ (putnam_1981_b4_matrix a b c d t).rank := by
  classical
  let A := putnam_1981_b4_matrix a b c d t
  have hsub :
      A.submatrix putnam_1981_b4_rowsHigh putnam_1981_b4_colsHigh =
        Matrix.diagonal (fun _ : Fin 4 => t) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, putnam_1981_b4_matrix, putnam_1981_b4_rowsHigh,
        putnam_1981_b4_colsHigh, Matrix.diagonal]
  have hsubrank :
      (A.submatrix putnam_1981_b4_rowsHigh putnam_1981_b4_colsHigh).rank = 4 := by
    rw [hsub, Matrix.rank_diagonal]
    simp [ht]
  have hle :=
    putnam_1981_b4_rank_submatrix_le A putnam_1981_b4_rowsHigh putnam_1981_b4_colsHigh
  have hA : 4 ≤ A.rank := by omega
  simpa [A] using hA

private lemma putnam_1981_b4_rank_ne_three (a b c d t : ℝ) :
    (putnam_1981_b4_matrix a b c d t).rank ≠ 3 := by
  intro h
  by_cases ht : t = 0
  · subst t
    have hle := putnam_1981_b4_rank_t_zero_le_two a b c d
    omega
  · have hge := putnam_1981_b4_rank_ge_four_of_t_ne_zero a b c d t ht
    omega

private lemma putnam_1981_b4_rank_zero :
    (putnam_1981_b4_matrix 0 0 0 0 0).rank = 0 := by
  have hzero : putnam_1981_b4_matrix 0 0 0 0 0 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [putnam_1981_b4_matrix]
  rw [hzero]
  simp

private lemma putnam_1981_b4_rank_one :
    (putnam_1981_b4_matrix 1 0 0 0 0).rank = 1 := by
  classical
  have hfac :
      putnam_1981_b4_matrix 1 0 0 0 0 =
        putnam_1981_b4_oneLeft * putnam_1981_b4_oneRight := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [putnam_1981_b4_matrix, putnam_1981_b4_oneLeft,
        putnam_1981_b4_oneRight, Matrix.mul_apply]
  have hupper : (putnam_1981_b4_matrix 1 0 0 0 0).rank ≤ 1 := by
    rw [hfac]
    exact (Matrix.rank_mul_le_right _ _).trans (Matrix.rank_le_height _)
  have hsub :
      (putnam_1981_b4_matrix 1 0 0 0 0).submatrix
          (fun _ : Fin 1 => (0 : Fin 5)) (fun _ : Fin 1 => (0 : Fin 7)) =
        (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j
    fin_cases i
    fin_cases j
    simp [putnam_1981_b4_matrix]
  have hle :=
    putnam_1981_b4_rank_submatrix_le (putnam_1981_b4_matrix 1 0 0 0 0)
      (fun _ : Fin 1 => (0 : Fin 5)) (fun _ : Fin 1 => (0 : Fin 7))
  have hlower : 1 ≤ (putnam_1981_b4_matrix 1 0 0 0 0).rank := by
    rw [hsub] at hle
    simpa using hle
  omega

private lemma putnam_1981_b4_rank_two :
    (putnam_1981_b4_matrix 1 0 0 1 0).rank = 2 := by
  classical
  have hupper := putnam_1981_b4_rank_t_zero_le_two 1 0 0 1
  have hsub :
      (putnam_1981_b4_matrix 1 0 0 1 0).submatrix
          putnam_1981_b4_rows01 putnam_1981_b4_cols01 =
        (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [putnam_1981_b4_matrix, putnam_1981_b4_rows01, putnam_1981_b4_cols01]
  have hle :=
    putnam_1981_b4_rank_submatrix_le (putnam_1981_b4_matrix 1 0 0 1 0)
      putnam_1981_b4_rows01 putnam_1981_b4_cols01
  have hlower : 2 ≤ (putnam_1981_b4_matrix 1 0 0 1 0).rank := by
    rw [hsub] at hle
    simpa using hle
  omega

private lemma putnam_1981_b4_rank_four :
    (putnam_1981_b4_matrix 0 0 0 0 1).rank = 4 := by
  have hfac :
      putnam_1981_b4_matrix 0 0 0 0 1 =
        putnam_1981_b4_highLeft * putnam_1981_b4_highRight := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [putnam_1981_b4_matrix, putnam_1981_b4_highLeft,
        putnam_1981_b4_highRight, Matrix.mul_apply, Fin.sum_univ_four]
  have hupper : (putnam_1981_b4_matrix 0 0 0 0 1).rank ≤ 4 := by
    rw [hfac]
    exact (Matrix.rank_mul_le_right _ _).trans (Matrix.rank_le_height _)
  have hlower := putnam_1981_b4_rank_ge_four_of_t_ne_zero 0 0 0 0 1 one_ne_zero
  omega

private lemma putnam_1981_b4_rank_five :
    (putnam_1981_b4_matrix 1 0 0 0 1).rank = 5 := by
  classical
  have hupper : (putnam_1981_b4_matrix 1 0 0 0 1).rank ≤ 5 :=
    Matrix.rank_le_height _
  have hsub :
      (putnam_1981_b4_matrix 1 0 0 0 1).submatrix
          id putnam_1981_b4_colsRank5 =
        (1 : Matrix (Fin 5) (Fin 5) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [putnam_1981_b4_matrix, putnam_1981_b4_colsRank5]
  have hle :=
    putnam_1981_b4_rank_submatrix_le (putnam_1981_b4_matrix 1 0 0 0 1)
      id putnam_1981_b4_colsRank5
  have hlower : 5 ≤ (putnam_1981_b4_matrix 1 0 0 0 1).rank := by
    rw [hsub] at hle
    simpa using hle
  omega

/--
Let $V$ be a set of $5$ by $7$ matrices, with real entries and with the property that $rA+sB \in V$ whenever $A,B \in V$ and $r$ and $s$ are scalars (i.e., real numbers). \emph{Prove or disprove} the following assertion: If $V$ contains matrices of ranks $0$, $1$, $2$, $4$, and $5$, then it also contains a matrix of rank $3$. [The rank of a nonzero matrix $M$ is the largest $k$ such that the entries of some $k$ rows and some $k$ columns form a $k$ by $k$ matrix with a nonzero determinant.]
-/
theorem putnam_1981_b4
    (VAB : Set (Matrix (Fin 5) (Fin 7) ℝ) → Prop)
    (Vrank : Set (Matrix (Fin 5) (Fin 7) ℝ) → ℕ → Prop)
    (hVAB : ∀ V, VAB V = (∀ A ∈ V, ∀ B ∈ V, ∀ r s : ℝ, r • A + s • B ∈ V))
    (hVrank : ∀ V k, Vrank V k = ∃ A ∈ V, A.rank = k) :
    putnam_1981_b4_solution ↔
    (∀ V,
      VAB V → Vrank V 0 → Vrank V 1 →
      Vrank V 2 → Vrank V 4 → Vrank V 5 →
    Vrank V 3) := by
  constructor
  · intro h
    exact False.elim h
  · intro hassert
    let V : Set (Matrix (Fin 5) (Fin 7) ℝ) :=
      {A | ∃ a b c d t : ℝ, A = putnam_1981_b4_matrix a b c d t}
    have hVAB' : VAB V := by
      rw [hVAB]
      intro A hA B hB r s
      rcases hA with ⟨a₁, b₁, c₁, d₁, t₁, rfl⟩
      rcases hB with ⟨a₂, b₂, c₂, d₂, t₂, rfl⟩
      refine ⟨r * a₁ + s * a₂, r * b₁ + s * b₂, r * c₁ + s * c₂,
        r * d₁ + s * d₂, r * t₁ + s * t₂, ?_⟩
      exact putnam_1981_b4_matrix_linear r s a₁ b₁ c₁ d₁ t₁ a₂ b₂ c₂ d₂ t₂
    have hVrank0 : Vrank V 0 := by
      rw [hVrank]
      exact ⟨putnam_1981_b4_matrix 0 0 0 0 0, ⟨0, 0, 0, 0, 0, rfl⟩,
        putnam_1981_b4_rank_zero⟩
    have hVrank1 : Vrank V 1 := by
      rw [hVrank]
      exact ⟨putnam_1981_b4_matrix 1 0 0 0 0, ⟨1, 0, 0, 0, 0, rfl⟩,
        putnam_1981_b4_rank_one⟩
    have hVrank2 : Vrank V 2 := by
      rw [hVrank]
      exact ⟨putnam_1981_b4_matrix 1 0 0 1 0, ⟨1, 0, 0, 1, 0, rfl⟩,
        putnam_1981_b4_rank_two⟩
    have hVrank4 : Vrank V 4 := by
      rw [hVrank]
      exact ⟨putnam_1981_b4_matrix 0 0 0 0 1, ⟨0, 0, 0, 0, 1, rfl⟩,
        putnam_1981_b4_rank_four⟩
    have hVrank5 : Vrank V 5 := by
      rw [hVrank]
      exact ⟨putnam_1981_b4_matrix 1 0 0 0 1, ⟨1, 0, 0, 0, 1, rfl⟩,
        putnam_1981_b4_rank_five⟩
    have hVrank3 := hassert V hVAB' hVrank0 hVrank1 hVrank2 hVrank4 hVrank5
    rw [hVrank] at hVrank3
    rcases hVrank3 with ⟨A, hAV, hA3⟩
    rcases hAV with ⟨a, b, c, d, t, rfl⟩
    exact putnam_1981_b4_rank_ne_three a b c d t hA3
