import Mathlib

open Polynomial

/--
Let $n$ be a positive integer. Suppose that $A$, $B$, and $M$ are $n \times n$ matrices with real entries such that $AM = MB$, and such that $A$ and $B$ have the same characteristic polynomial. Prove that $\det(A-MX)=\det(B-XM)$ for every $n \times n$ matrix $X$ with real entries.
-/
theorem putnam_2015_a6
(n : ℕ)
(A B M : Matrix (Fin n) (Fin n) ℝ)
(npos : n > 0)
(hmul : A * M = M * B)
(hpoly : Matrix.charpoly A = Matrix.charpoly B)
: ∀ X : Matrix (Fin n) (Fin n) ℝ, (A - M * X).det = (B - X * M).det :=
by
  intro X
  have _hnpos : n > 0 := npos
  let K := RatFunc ℝ
  let f : ℝ →+* K := RatFunc.C
  let AR : Matrix (Fin n) (Fin n) K := A.map f
  let BR : Matrix (Fin n) (Fin n) K := B.map f
  let MR : Matrix (Fin n) (Fin n) K := M.map f
  let XR : Matrix (Fin n) (Fin n) K := X.map f
  let TA : Matrix (Fin n) (Fin n) K := Matrix.scalar (Fin n) RatFunc.X - AR
  let TB : Matrix (Fin n) (Fin n) K := Matrix.scalar (Fin n) RatFunc.X - BR
  have hTA_eval : TA.det = algebraMap ℝ[X] K A.charpoly := by
    rw [← Matrix.eval_charpoly AR RatFunc.X]
    rw [Matrix.charpoly_map]
    rw [← RatFunc.aeval_X_left_eq_algebraMap A.charpoly]
    simp [f, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, RatFunc.algebraMap_eq_C]
  have hTB_eval : TB.det = algebraMap ℝ[X] K B.charpoly := by
    rw [← Matrix.eval_charpoly BR RatFunc.X]
    rw [Matrix.charpoly_map]
    rw [← RatFunc.aeval_X_left_eq_algebraMap B.charpoly]
    simp [f, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, RatFunc.algebraMap_eq_C]
  have hTA_unit : IsUnit TA.det := by
    rw [isUnit_iff_ne_zero, hTA_eval]
    intro h
    exact RatFunc.algebraMap_ne_zero (Matrix.charpoly_monic A).ne_zero h
  have hTB_unit : IsUnit TB.det := by
    rw [isUnit_iff_ne_zero, hTB_eval]
    intro h
    exact RatFunc.algebraMap_ne_zero (Matrix.charpoly_monic B).ne_zero h
  have hdetAB : TA.det = TB.det := by
    rw [hTA_eval, hTB_eval, hpoly]
  have hmulR : AR * MR = MR * BR := by
    simpa [AR, MR, BR] using congrArg (fun Y : Matrix (Fin n) (Fin n) ℝ => Y.map f) hmul
  have hpencil : TA * MR = MR * TB := by
    calc
      TA * MR = (Matrix.scalar (Fin n) RatFunc.X) * MR - AR * MR := by
        simp [TA, Matrix.sub_mul]
      _ = (Matrix.scalar (Fin n) RatFunc.X) * MR - MR * BR := by rw [hmulR]
      _ = MR * (Matrix.scalar (Fin n) RatFunc.X) - MR * BR := by
        rw [(Matrix.scalar_commute (n := Fin n) RatFunc.X (fun _ => Commute.all _ _) MR).eq]
      _ = MR * TB := by
        simp [TB, Matrix.mul_sub]
  have hinv : TA⁻¹ * MR = MR * TB⁻¹ := by
    calc
      TA⁻¹ * MR = TA⁻¹ * (MR * (TB * TB⁻¹)) := by
        rw [Matrix.mul_nonsing_inv TB hTB_unit, Matrix.mul_one]
      _ = TA⁻¹ * ((MR * TB) * TB⁻¹) := by rw [Matrix.mul_assoc]
      _ = TA⁻¹ * ((TA * MR) * TB⁻¹) := by rw [hpencil]
      _ = (TA⁻¹ * TA) * MR * TB⁻¹ := by simp [Matrix.mul_assoc]
      _ = MR * TB⁻¹ := by rw [Matrix.nonsing_inv_mul TA hTA_unit]; simp
  have hleft_eval :
      (TA + MR * XR).det = algebraMap ℝ[X] K (A - M * X).charpoly := by
    have hMX_map : (M * X).map f = MR * XR := by
      simp [MR, XR]
    have hsub_map : (A - M * X).map f = AR - MR * XR := by
      calc
        (A - M * X).map f = A.map f - (M * X).map f :=
          Matrix.map_sub f (map_sub f) A (M * X)
        _ = AR - MR * XR := by rw [hMX_map]
    have hmat :
        TA + MR * XR = Matrix.scalar (Fin n) RatFunc.X - (A - M * X).map f := by
      rw [hsub_map]
      simp [TA, sub_eq_add_neg, add_assoc, add_comm]
    calc
      (TA + MR * XR).det =
          (Matrix.scalar (Fin n) RatFunc.X - (A - M * X).map f).det := by rw [hmat]
      _ = ((A - M * X).map f).charpoly.eval RatFunc.X :=
          (Matrix.eval_charpoly ((A - M * X).map f) RatFunc.X).symm
      _ = algebraMap ℝ[X] K (A - M * X).charpoly := by
          rw [Matrix.charpoly_map]
          rw [← RatFunc.aeval_X_left_eq_algebraMap (A - M * X).charpoly]
          simp [f, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, RatFunc.algebraMap_eq_C]
  have hright_eval :
      (TB + XR * MR).det = algebraMap ℝ[X] K (B - X * M).charpoly := by
    have hXM_map : (X * M).map f = XR * MR := by
      simp [XR, MR]
    have hsub_map : (B - X * M).map f = BR - XR * MR := by
      calc
        (B - X * M).map f = B.map f - (X * M).map f :=
          Matrix.map_sub f (map_sub f) B (X * M)
        _ = BR - XR * MR := by rw [hXM_map]
    have hmat :
        TB + XR * MR = Matrix.scalar (Fin n) RatFunc.X - (B - X * M).map f := by
      rw [hsub_map]
      simp [TB, sub_eq_add_neg, add_assoc, add_comm]
    calc
      (TB + XR * MR).det =
          (Matrix.scalar (Fin n) RatFunc.X - (B - X * M).map f).det := by rw [hmat]
      _ = ((B - X * M).map f).charpoly.eval RatFunc.X :=
          (Matrix.eval_charpoly ((B - X * M).map f) RatFunc.X).symm
      _ = algebraMap ℝ[X] K (B - X * M).charpoly := by
          rw [Matrix.charpoly_map]
          rw [← RatFunc.aeval_X_left_eq_algebraMap (B - X * M).charpoly]
          simp [f, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, RatFunc.algebraMap_eq_C]
  have hdet_main : (TA + MR * XR).det = (TB + XR * MR).det := by
    rw [Matrix.det_add_mul MR XR hTA_unit]
    rw [Matrix.det_add_mul XR MR hTB_unit]
    rw [hdetAB]
    refine congrArg (fun z => TB.det * z) ?_
    calc
      (1 + XR * TA⁻¹ * MR).det = (1 + XR * (TA⁻¹ * MR)).det := by rw [Matrix.mul_assoc]
      _ = (1 + XR * (MR * TB⁻¹)).det := by rw [hinv]
      _ = (1 + (MR * TB⁻¹) * XR).det := Matrix.det_one_add_mul_comm XR (MR * TB⁻¹)
      _ = (1 + MR * TB⁻¹ * XR).det := by rw [Matrix.mul_assoc]
  have hchar : (A - M * X).charpoly = (B - X * M).charpoly := by
    have hK : algebraMap ℝ[X] K (A - M * X).charpoly = algebraMap ℝ[X] K (B - X * M).charpoly := by
      rw [← hleft_eval, ← hright_eval]
      exact hdet_main
    exact RatFunc.algebraMap_injective (K := ℝ) hK
  rw [Matrix.det_eq_sign_charpoly_coeff, Matrix.det_eq_sign_charpoly_coeff, hchar]
