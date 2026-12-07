import Mathlib

open Topology Filter Matrix
open scoped ComplexConjugate

set_option exponentiation.threshold 4096

private abbrev putnam_2011_b4_gaussI : GaussianInt := ⟨0, 1⟩

private abbrev putnam_2011_b4_delta : GaussianInt := 1 + putnam_2011_b4_gaussI

private abbrev putnam_2011_b4_entry (b : Bool) : GaussianInt :=
  if b then 1 else -putnam_2011_b4_gaussI

private abbrev putnam_2011_b4_gameMatrix (games : Fin 2011 → Fin 2011 → Bool) :
    Matrix (Fin 2011) (Fin 2011) GaussianInt :=
  fun p g => putnam_2011_b4_entry (games g p)

private lemma putnam_2011_b4_delta_norm_pow :
    ((putnam_2011_b4_delta ^ 2010).norm.natAbs) = 2 ^ 2010 := by
  have hpow :
      (putnam_2011_b4_delta ^ 2010).norm = putnam_2011_b4_delta.norm ^ 2010 := by
    exact (Zsqrtd.normMonoidHom (d := -1)).map_pow putnam_2011_b4_delta 2010
  have hdelta : putnam_2011_b4_delta.norm = 2 := by
    norm_num [putnam_2011_b4_delta, putnam_2011_b4_gaussI, Zsqrtd.norm]
  rw [hpow, hdelta]
  apply Nat.cast_injective (R := ℤ)
  rw [Int.natAbs_of_nonneg (pow_nonneg (by norm_num : (0 : ℤ) ≤ 2) 2010)]
  exact (Nat.cast_pow (α := ℤ) 2 2010).symm

private lemma putnam_2011_b4_gaussian_det_dvd (games : Fin 2011 → Fin 2011 → Bool) :
    (2 ^ 2010) ∣ (putnam_2011_b4_gameMatrix games).det.norm.natAbs := by
  classical
  let B : Matrix (Fin 2011) (Fin 2011) GaussianInt := putnam_2011_b4_gameMatrix games
  let D : Matrix (Fin 2011) (Fin 2011) GaussianInt :=
    fun p g => if p = (0 : Fin 2011) then B p g else B p g - B 0 g
  let E : Matrix (Fin 2011) (Fin 2011) GaussianInt :=
    fun p g => if p = (0 : Fin 2011) then B p g else
      if games g p = games g (0 : Fin 2011) then 0 else if games g p then 1 else -1
  let v : Fin 2011 → GaussianInt :=
    fun p => if p = (0 : Fin 2011) then 1 else putnam_2011_b4_delta
  have hDdet : D.det = B.det := by
    refine Matrix.det_eq_of_forall_row_eq_smul_add_const (A := D) (B := B)
      (c := fun p : Fin 2011 => if p = (0 : Fin 2011) then 0 else -1)
      (k := (0 : Fin 2011)) ?_ ?_
    · simp
    · intro p g
      by_cases hp : p = (0 : Fin 2011)
      · simp [D, hp]
      · simp [D, hp]
        ring
  have hD_scaled : D = Matrix.of fun p g => v p * E p g := by
    apply Matrix.ext
    intro p g
    change D p g = v p * E p g
    by_cases hp : p = (0 : Fin 2011)
    · simp [D, E, v, hp]
    · simp [D, E, v, B, putnam_2011_b4_gameMatrix, putnam_2011_b4_entry, hp]
      cases games g p <;> cases games g (0 : Fin 2011) <;>
        norm_num [putnam_2011_b4_delta, putnam_2011_b4_gaussI, Zsqrtd.ext_iff]
  have hprod : (∏ p : Fin 2011, v p) = putnam_2011_b4_delta ^ 2010 := by
    rw [Fin.prod_univ_succ]
    simp only [v, ↓reduceIte, one_mul]
    simp only [Fin.succ_ne_zero, ↓reduceIte]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hdet : B.det = putnam_2011_b4_delta ^ 2010 * E.det := by
    rw [← hDdet]
    rw [hD_scaled, Matrix.det_mul_column, hprod]
  have hnorm : B.det.norm.natAbs = 2 ^ 2010 * E.det.norm.natAbs := by
    rw [hdet, Zsqrtd.norm_mul, Int.natAbs_mul]
    exact congrArg (fun y => y * E.det.norm.natAbs) putnam_2011_b4_delta_norm_pow
  refine ⟨E.det.norm.natAbs, ?_⟩
  simpa [B] using hnorm

private lemma putnam_2011_b4_complex_entry_sum
    (games : Fin 2011 → Fin 2011 → Bool) (p q : Fin 2011) :
    (∑ g : Fin 2011,
        ((if games g p then (1 : ℂ) else -Complex.I) *
          star (if games g q then (1 : ℂ) else -Complex.I))) =
      (({g | games g p = games g q}.ncard : ℂ) +
        Complex.I * ((({g | games g p ∧ !games g q}.ncard : ℂ) -
          ({g | !games g p ∧ games g q}.ncard : ℂ)))) := by
  classical
  have hsame :
      (({g | games g p = games g q}.ncard : ℂ)) =
        ∑ g : Fin 2011, if games g p = games g q then (1 : ℂ) else 0 := by
    rw [Set.ncard_eq_toFinset_card]
    rw [Set.Finite.toFinset_setOf]
    exact (Finset.natCast_card_filter (R := ℂ)
      (p := fun g : Fin 2011 => games g p = games g q) Finset.univ)
  have hpq :
      (({g | games g p ∧ !games g q}.ncard : ℂ)) =
        ∑ g : Fin 2011, if games g p ∧ !games g q then (1 : ℂ) else 0 := by
    rw [Set.ncard_eq_toFinset_card]
    rw [Set.Finite.toFinset_setOf]
    exact (Finset.natCast_card_filter (R := ℂ)
      (p := fun g : Fin 2011 => games g p ∧ !games g q) Finset.univ)
  have hqp :
      (({g | !games g p ∧ games g q}.ncard : ℂ)) =
        ∑ g : Fin 2011, if !games g p ∧ games g q then (1 : ℂ) else 0 := by
    rw [Set.ncard_eq_toFinset_card]
    rw [Set.Finite.toFinset_setOf]
    exact (Finset.natCast_card_filter (R := ℂ)
      (p := fun g : Fin 2011 => !games g p ∧ games g q) Finset.univ)
  calc
    (∑ g : Fin 2011,
        ((if games g p then (1 : ℂ) else -Complex.I) *
          star (if games g q then (1 : ℂ) else -Complex.I)))
        = ∑ g : Fin 2011,
          ((if games g p = games g q then (1 : ℂ) else 0) + Complex.I *
            ((if games g p ∧ !games g q then (1 : ℂ) else 0) -
              (if !games g p ∧ games g q then (1 : ℂ) else 0))) := by
          refine Finset.sum_congr rfl ?_
          intro g _
          cases games g p <;> cases games g q <;> norm_num [Complex.ext_iff]
    _ = (∑ g : Fin 2011, if games g p = games g q then (1 : ℂ) else 0) +
          Complex.I * ((∑ g : Fin 2011,
            if games g p ∧ !games g q then (1 : ℂ) else 0) -
            (∑ g : Fin 2011, if !games g p ∧ games g q then (1 : ℂ) else 0)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
    _ = (({g | games g p = games g q}.ncard : ℂ) +
        Complex.I * ((({g | games g p ∧ !games g q}.ncard : ℂ) -
          ({g | !games g p ∧ games g q}.ncard : ℂ)))) := by
          rw [← hsame, ← hpq, ← hqp]

/--
In a tournament, $2011$ players meet $2011$ times to play a multiplayer game. Every game is played by all $2011$ players together and ends with each of the players either winning or losing. The standings are kept in two $2011 \times 2011$ matrices, $T=(T_{hk})$ and $W=(W_{hk})$. Initially, $T=W=0$. After every game, for every $(h,k)$ (including for $h=k$), if players $h$ and $k$ tied (that is, both won or both lost), the entry $T_{hk}$ is increased by $1$, while if player $h$ won and player $k$ lost, the entry $W_{hk}$ is increased by $1$ and $W_{kh}$ is decreased by $1$. Prove that at the end of the tournament, $\det(T+iW)$ is a non-negative integer divisible by $2^{2010}$.
-/
theorem putnam_2011_b4
(games : Fin 2011 → Fin 2011 → Bool)
(T W : Matrix (Fin 2011) (Fin 2011) ℂ)
(hT : T = (fun p1 p2 => ({g | games g p1 = games g p2}.ncard : ℂ)))
(hW : W = (fun p1 p2 => ({g | games g p1 ∧ !games g p2}.ncard - {g | !games g p1 ∧ games g p2}.ncard : ℂ)))
: ∃ n : ℕ, (T + Complex.I • W).det = n ∧ (2 ^ 2010) ∣ n :=
by
  classical
  let B : Matrix (Fin 2011) (Fin 2011) GaussianInt := putnam_2011_b4_gameMatrix games
  let C : Matrix (Fin 2011) (Fin 2011) ℂ := GaussianInt.toComplex.mapMatrix B
  have hC_apply : ∀ p g, C p g = if games g p then (1 : ℂ) else -Complex.I := by
    intro p g
    by_cases h : games g p
    · simp [C, B, putnam_2011_b4_gameMatrix, putnam_2011_b4_entry, h]
    · simp [C, B, putnam_2011_b4_gameMatrix, putnam_2011_b4_entry, h,
        putnam_2011_b4_gaussI, GaussianInt.toComplex_def]
  have hmatrix : T + Complex.I • W = C * Cᴴ := by
    apply Matrix.ext
    intro p q
    calc
      (T + Complex.I • W) p q =
          (({g | games g p = games g q}.ncard : ℂ) +
            Complex.I * ((({g | games g p ∧ !games g q}.ncard : ℂ) -
              ({g | !games g p ∧ games g q}.ncard : ℂ)))) := by
            rw [Matrix.add_apply, Matrix.smul_apply]
            simp [hT, hW]
      _ = (∑ g : Fin 2011,
            ((if games g p then (1 : ℂ) else -Complex.I) *
              star (if games g q then (1 : ℂ) else -Complex.I))) := by
            exact (putnam_2011_b4_complex_entry_sum games p q).symm
      _ = (C * Cᴴ) p q := by
            rw [Matrix.mul_apply]
            refine Finset.sum_congr rfl ?_
            intro g _
            simp [Matrix.conjTranspose, hC_apply]
  have hdet_matrix : (T + Complex.I • W).det = C.det * star C.det := by
    rw [hmatrix, Matrix.det_mul, Matrix.det_conjTranspose]
  have hCdet : C.det = (B.det : ℂ) := by
    exact (GaussianInt.toComplex.map_det B).symm
  have hnorm_complex : C.det * star C.det = ((B.det.norm.natAbs : ℕ) : ℂ) := by
    rw [hCdet]
    calc
      (B.det : ℂ) * star (B.det : ℂ) = (Complex.normSq (B.det : ℂ) : ℂ) := by
        exact Complex.mul_conj (B.det : ℂ)
      _ = (B.det.norm : ℂ) := by
        exact (GaussianInt.intCast_complex_norm (B.det)).symm
      _ = ((B.det.norm.natAbs : ℕ) : ℂ) := by
        exact (GaussianInt.natCast_natAbs_norm (α := ℂ) (B.det)).symm
  refine ⟨B.det.norm.natAbs, ?_, ?_⟩
  · rw [hdet_matrix, hnorm_complex]
  · simpa [B] using putnam_2011_b4_gaussian_det_dvd games
