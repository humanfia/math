import Submission.VMVT.Padic.Concentration

noncomputable section

open scoped BigOperators

namespace Submission.VMVT.Padic

def lowCoeffMatrix (k : ℕ) (φ : Fin k → Polynomial ℤ) : Matrix (Fin k) (Fin k) ℤ :=
  fun j i => (φ j).coeff (i.1 + 1)

lemma spaced_coeff_sub_monomial_dvd (p c k : ℕ) [Fact p.Prime]
    (φ : Fin k → Polynomial ℤ) (hφ : SpacedSystem p c k φ)
    (j : Fin k) (n : ℕ) :
    (p ^ c : ℤ) ∣ (φ j).coeff n - (Polynomial.X ^ (j.1 + 1) : Polynomial ℤ).coeff n := by
  have hcoeff := congrArg (fun f : Polynomial (ZMod (p ^ c)) => f.coeff n) (hφ j)
  simp only [Polynomial.coeff_map] at hcoeff
  change (((p ^ c : ℕ) : ℤ)) ∣ _
  rw [← ZMod.intCast_eq_intCast_iff_dvd_sub
    ((Polynomial.X ^ (j.1 + 1) : Polynomial ℤ).coeff n) ((φ j).coeff n) (p ^ c)]
  simpa [Polynomial.map_pow] using hcoeff.symm

lemma spaced_lowCoeff_cast (p c k : ℕ) [Fact p.Prime]
    (φ : Fin k → Polynomial ℤ) (hφ : SpacedSystem p c k φ)
    (j i : Fin k) :
    ((lowCoeffMatrix k φ j i : ℤ) : ZMod (p ^ c)) =
      if i = j then 1 else 0 := by
  have hcoeff := congrArg (fun f : Polynomial (ZMod (p ^ c)) => f.coeff (i.1 + 1)) (hφ j)
  simp only [Polynomial.coeff_map] at hcoeff
  change (((φ j).coeff (i.1 + 1) : ℤ) : ZMod (p ^ c)) = _
  simpa [Polynomial.coeff_X_pow, Fin.ext_iff] using hcoeff

lemma spaced_lowCoeff_sub_dvd (p c k : ℕ) [Fact p.Prime]
    (φ : Fin k → Polynomial ℤ) (hφ : SpacedSystem p c k φ)
    (j i : Fin k) :
    (p ^ c : ℤ) ∣ lowCoeffMatrix k φ j i - if i = j then 1 else 0 := by
  change (((p ^ c : ℕ) : ℤ)) ∣ _
  rw [← ZMod.intCast_eq_intCast_iff_dvd_sub
    (if i = j then 1 else 0) (lowCoeffMatrix k φ j i) (p ^ c)]
  simpa using (spaced_lowCoeff_cast p c k φ hφ j i).symm

def lowCoeffError (p c k : ℕ) (φ : Fin k → Polynomial ℤ) :
    Matrix (Fin k) (Fin k) ℤ :=
  fun j i => (lowCoeffMatrix k φ j i - if i = j then 1 else 0) / (p ^ c : ℤ)

lemma lowCoeffMatrix_eq_one_add (p c k : ℕ) [Fact p.Prime]
    (φ : Fin k → Polynomial ℤ) (hφ : SpacedSystem p c k φ) :
    lowCoeffMatrix k φ = 1 + (p ^ c : ℤ) • lowCoeffError p c k φ := by
  ext j i
  have hdiv := spaced_lowCoeff_sub_dvd p c k φ hφ j i
  simp only [lowCoeffError, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
    smul_eq_mul]
  have hmul : (p ^ c : ℤ) *
      ((lowCoeffMatrix k φ j i - if i = j then 1 else 0) / (p ^ c : ℤ)) =
        lowCoeffMatrix k φ j i - if i = j then 1 else 0 := by
    simpa [mul_comm] using Int.ediv_mul_cancel hdiv
  rw [hmul]
  by_cases hij : i = j
  · subst i
    simp
  · have hji : j ≠ i := fun h => hij h.symm
    simp [hij, hji]

def geometricInverse {R : Type*} [Ring R] (T : R) (N : ℕ) : R :=
  ∑ n ∈ Finset.range N, (-T) ^ n

lemma geometricInverse_mul_one_add {R : Type*} [Ring R] (T : R) (N : ℕ)
    (hpow : T ^ N = 0) :
    geometricInverse T N * (1 + T) = 1 := by
  have hnegpow : (-T) ^ N = 0 := by rw [neg_pow, hpow, mul_zero]
  simpa [geometricInverse, sub_eq_add_neg, hnegpow] using geom_sum_mul_neg (-T) N

lemma zmod_pow_eq_zero_of_le (p L e : ℕ) (hLe : L ≤ e) :
    (p : ZMod (p ^ L)) ^ e = 0 := by
  rw [← Nat.sub_add_cancel hLe, pow_add]
  have hzero : (p : ZMod (p ^ L)) ^ L = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_self]
  simp [hzero]

def lowCoeffErrorMod (p c L k : ℕ) (φ : Fin k → Polynomial ℤ) :
    Matrix (Fin k) (Fin k) (ZMod (p ^ L)) :=
  (lowCoeffError p c k φ).map (Int.castRingHom (ZMod (p ^ L)))

def lowCoeffNilpotent (p c L k : ℕ) (φ : Fin k → Polynomial ℤ) :
    Matrix (Fin k) (Fin k) (ZMod (p ^ L)) :=
  (p ^ c : ZMod (p ^ L)) • lowCoeffErrorMod p c L k φ

lemma lowCoeffNilpotent_pow_eq_zero (p c L k N : ℕ)
    (φ : Fin k → Polynomial ℤ) (hLN : L ≤ c * N) :
    (lowCoeffNilpotent p c L k φ) ^ N = 0 := by
  rw [lowCoeffNilpotent, smul_pow]
  have hscalar : (p ^ c : ZMod (p ^ L)) ^ N = 0 := by
    rw [← pow_mul]
    exact zmod_pow_eq_zero_of_le p L (c * N) hLN
  rw [hscalar, zero_smul]

def lowCoeffRowInverse (p c L k N : ℕ) (φ : Fin k → Polynomial ℤ) :
    Matrix (Fin k) (Fin k) (ZMod (p ^ L)) :=
  geometricInverse (lowCoeffNilpotent p c L k φ) N

lemma lowCoeffRowInverse_mul (p c L k N : ℕ) [Fact p.Prime]
    (φ : Fin k → Polynomial ℤ) (hφ : SpacedSystem p c k φ)
    (hLN : L ≤ c * N) :
    lowCoeffRowInverse p c L k N φ *
        (lowCoeffMatrix k φ).map (Int.castRingHom (ZMod (p ^ L))) = 1 := by
  have hmatrix := congrArg
    (fun M : Matrix (Fin k) (Fin k) ℤ =>
      M.map (Int.castRingHom (ZMod (p ^ L))))
    (lowCoeffMatrix_eq_one_add p c k φ hφ)
  have hcast :
      (lowCoeffMatrix k φ).map (Int.castRingHom (ZMod (p ^ L))) =
        1 + lowCoeffNilpotent p c L k φ := by
    rw [hmatrix]
    ext i j
    simp only [lowCoeffNilpotent, lowCoeffErrorMod, Matrix.map_apply,
      Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
      map_add, map_mul, map_pow]
    split_ifs <;> simp
  rw [hcast]
  exact geometricInverse_mul_one_add _ _
    (lowCoeffNilpotent_pow_eq_zero p c L k N φ hLN)

def liftZModMatrix (q : ℕ) [NeZero q] {m n : Type*}
    (M : Matrix m n (ZMod q)) : Matrix m n ℤ :=
  fun i j => M i j |>.val

lemma liftZModMatrix_cast (q : ℕ) [NeZero q] {m n : Type*}
    (M : Matrix m n (ZMod q)) :
    (liftZModMatrix q M).map (Int.castRingHom (ZMod q)) = M := by
  ext i j
  change (((M i j).val : ℤ) : ZMod q) = M i j
  exact_mod_cast ZMod.natCast_zmod_val (M i j)

def rowTransform {k : ℕ} (V : Matrix (Fin k) (Fin k) ℤ)
    (φ : Fin k → Polynomial ℤ) : Fin k → Polynomial ℤ :=
  fun j => ∑ i, (V j i) • φ i

lemma lowCoeffMatrix_rowTransform {k : ℕ} (V : Matrix (Fin k) (Fin k) ℤ)
    (φ : Fin k → Polynomial ℤ) :
    lowCoeffMatrix k (rowTransform V φ) = V * lowCoeffMatrix k φ := by
  ext j i
  simp [lowCoeffMatrix, rowTransform, Matrix.mul_apply]

def firstRowMatrix (p c L k N : ℕ) [Fact p.Prime]
    (φ : Fin k → Polynomial ℤ) : Matrix (Fin k) (Fin k) ℤ := by
  letI : NeZero (p ^ L) := ⟨pow_ne_zero L (Fact.out : p.Prime).ne_zero⟩
  exact liftZModMatrix (p ^ L) (lowCoeffRowInverse p c L k N φ)

def firstNormalizedSystem (p c L k N : ℕ) [Fact p.Prime]
    (φ : Fin k → Polynomial ℤ) : Fin k → Polynomial ℤ :=
  rowTransform (firstRowMatrix p c L k N φ) φ

lemma firstNormalized_lowCoeff_cast (p c L k N : ℕ) [Fact p.Prime]
    (φ : Fin k → Polynomial ℤ) (hφ : SpacedSystem p c k φ)
    (hLN : L ≤ c * N) :
    (lowCoeffMatrix k (firstNormalizedSystem p c L k N φ)).map
        (Int.castRingHom (ZMod (p ^ L))) = 1 := by
  letI : NeZero (p ^ L) := ⟨pow_ne_zero L (Fact.out : p.Prime).ne_zero⟩
  rw [firstNormalizedSystem, lowCoeffMatrix_rowTransform, Matrix.map_mul]
  rw [show (firstRowMatrix p c L k N φ).map
      (Int.castRingHom (ZMod (p ^ L))) = lowCoeffRowInverse p c L k N φ by
    exact liftZModMatrix_cast (p ^ L) (lowCoeffRowInverse p c L k N φ)]
  exact lowCoeffRowInverse_mul p c L k N φ hφ hLN

lemma polyEvalMod_rowTransform (q k : ℕ) (V : Matrix (Fin k) (Fin k) ℤ)
    (φ : Fin k → Polynomial ℤ) (j : Fin k) (n : ℤ) :
    polyEvalMod q (rowTransform V φ j) n =
      ∑ i, (V j i : ZMod q) * polyEvalMod q (φ i) n := by
  simp [polyEvalMod, rowTransform]
  have heval : Polynomial.eval n (∑ i, Polynomial.C (V j i) * φ i) =
      ∑ i, V j i * Polynomial.eval n (φ i) := by
    change (Polynomial.evalRingHom n) (∑ i, Polynomial.C (V j i) * φ i) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i hi
    simp
  change ((Polynomial.eval n (∑ i, Polynomial.C (V j i) * φ i) : ℤ) : ZMod q) = _
  rw [heval]
  push_cast
  rfl

lemma tupleCongruent_rowTransform (p B s k : ℕ) [Fact p.Prime]
    (V : Matrix (Fin k) (Fin k) ℤ) (φ : Fin k → Polynomial ℤ)
    (x y : Fin s → ℤ) (hxy : tupleCongruent p B s k φ x y) :
    tupleCongruent p B s k (rowTransform V φ) x y := by
  intro j
  simp_rw [polyEvalMod_rowTransform]
  calc
    (∑ a, ∑ i, (V j i : ZMod (p ^ B)) * polyEvalMod (p ^ B) (φ i) (x a)) =
        ∑ i, (V j i : ZMod (p ^ B)) *
          ∑ a, polyEvalMod (p ^ B) (φ i) (x a) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mul_sum]
    _ = ∑ i, (V j i : ZMod (p ^ B)) *
          ∑ a, polyEvalMod (p ^ B) (φ i) (y a) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [hxy i]
    _ = ∑ a, ∑ i, (V j i : ZMod (p ^ B)) *
          polyEvalMod (p ^ B) (φ i) (y a) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mul_sum]

lemma tupleCongruent_firstNormalized (p B c L s k N : ℕ) [Fact p.Prime]
    (φ : Fin k → Polynomial ℤ) (x y : Fin s → ℤ)
    (hxy : tupleCongruent p B s k φ x y) :
    tupleCongruent p B s k (firstNormalizedSystem p c L k N φ) x y :=
  tupleCongruent_rowTransform p B s k (firstRowMatrix p c L k N φ) φ x y hxy

lemma firstNormalized_lowCoeff_sub_dvd (p c L k N : ℕ) [Fact p.Prime]
    (φ : Fin k → Polynomial ℤ) (hφ : SpacedSystem p c k φ)
    (hLN : L ≤ c * N) (j i : Fin k) :
    (p ^ L : ℤ) ∣ lowCoeffMatrix k (firstNormalizedSystem p c L k N φ) j i -
      if i = j then 1 else 0 := by
  have hmatrix := firstNormalized_lowCoeff_cast p c L k N φ hφ hLN
  have hentry := congrArg (fun M : Matrix (Fin k) (Fin k) (ZMod (p ^ L)) => M j i)
    hmatrix
  simp only [Matrix.map_apply, Matrix.one_apply] at hentry
  change (((p ^ L : ℕ) : ℤ)) ∣ _
  rw [← ZMod.intCast_eq_intCast_iff_dvd_sub
    (if i = j then 1 else 0)
    (lowCoeffMatrix k (firstNormalizedSystem p c L k N φ) j i) (p ^ L)]
  simpa [eq_comm] using hentry.symm

lemma firstNormalized_highCoeff_dvd (p c L k N : ℕ) [Fact p.Prime]
    (φ : Fin k → Polynomial ℤ) (hφ : SpacedSystem p c k φ)
    (j : Fin k) (n : ℕ) (hkn : k < n) :
    (p ^ c : ℤ) ∣ (firstNormalizedSystem p c L k N φ j).coeff n := by
  simp only [firstNormalizedSystem, rowTransform]
  change (p ^ c : ℤ) ∣ (Polynomial.lcoeff ℤ n)
    (∑ i, (firstRowMatrix p c L k N φ j i) • φ i)
  rw [map_sum]
  simp only [map_zsmul, Polynomial.lcoeff_apply, smul_eq_mul]
  apply Finset.dvd_sum
  intro i hi
  apply dvd_mul_of_dvd_right
  have hdiv := spaced_coeff_sub_monomial_dvd p c k φ hφ i n
  have hne : n ≠ i.1 + 1 := by omega
  simpa [Polynomial.coeff_X_pow, hne] using hdiv

lemma firstNormalized_constantCoeff_dvd (p c L k N : ℕ) [Fact p.Prime]
    (φ : Fin k → Polynomial ℤ) (hφ : SpacedSystem p c k φ)
    (j : Fin k) :
    (p ^ c : ℤ) ∣ (firstNormalizedSystem p c L k N φ j).coeff 0 := by
  simp only [firstNormalizedSystem, rowTransform]
  change (p ^ c : ℤ) ∣ (Polynomial.lcoeff ℤ 0)
    (∑ i, (firstRowMatrix p c L k N φ j i) • φ i)
  rw [map_sum]
  simp only [map_zsmul, Polynomial.lcoeff_apply, smul_eq_mul]
  apply Finset.dvd_sum
  intro i hi
  apply dvd_mul_of_dvd_right
  have hdiv := spaced_coeff_sub_monomial_dvd p c k φ hφ i 0
  simpa [Polynomial.coeff_X_pow] using hdiv

lemma firstNormalized_spaced (p c L k N : ℕ) [Fact p.Prime]
    (φ : Fin k → Polynomial ℤ) (hφ : SpacedSystem p c k φ)
    (hcL : c ≤ L) (hLN : L ≤ c * N) :
    SpacedSystem p c k (firstNormalizedSystem p c L k N φ) := by
  intro j
  ext n
  simp only [Polynomial.coeff_map]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hdiv := firstNormalized_constantCoeff_dvd p c L k N φ hφ j
    have hzero :
        (((firstNormalizedSystem p c L k N φ j).coeff 0 : ℤ) :
          ZMod (p ^ c)) = 0 := by
      have hz : ((0 : ℤ) : ZMod (p ^ c)) =
          (((firstNormalizedSystem p c L k N φ j).coeff 0 : ℤ) : ZMod (p ^ c)) := by
        rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
        simpa using hdiv
      simpa using hz.symm
    simpa [Polynomial.coeff_X_pow] using hzero
  · by_cases hnk : n ≤ k
    · let i : Fin k := ⟨n - 1, by omega⟩
      have hin : i.1 + 1 = n := by simp only [i]; omega
      have hdivL := firstNormalized_lowCoeff_sub_dvd p c L k N φ hφ hLN j i
      have hpow : (p ^ c : ℤ) ∣ (p ^ L : ℤ) := by
        exact_mod_cast pow_dvd_pow p hcL
      have hdiv := dvd_trans hpow hdivL
      have hcastInt :
          ((lowCoeffMatrix k (firstNormalizedSystem p c L k N φ) j i : ℤ) :
            ZMod (p ^ c)) = (((if i = j then 1 else 0 : ℤ)) : ZMod (p ^ c)) := by
        rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
        simpa [neg_sub] using hdiv.neg_right
      have hcast :
          (((firstNormalizedSystem p c L k N φ j).coeff n : ℤ) :
              ZMod (p ^ c)) = if i = j then 1 else 0 := by
        simpa [lowCoeffMatrix, hin] using hcastInt
      by_cases hij : i = j
      · rw [if_pos hij] at hcast
        have heq : n = j.1 + 1 := by rw [← hin, hij]
        simpa [Polynomial.coeff_X_pow, heq] using hcast
      · have hne : n ≠ j.1 + 1 := by
          intro heq
          apply hij
          apply Fin.ext
          omega
        rw [if_neg hij] at hcast
        simpa [Polynomial.coeff_X_pow, hne] using hcast
    · have hkn : k < n := Nat.lt_of_not_ge hnk
      have hdiv := firstNormalized_highCoeff_dvd p c L k N φ hφ j n hkn
      have hzero :
          (((firstNormalizedSystem p c L k N φ j).coeff n : ℤ) :
            ZMod (p ^ c)) = 0 := by
        have hz : ((0 : ℤ) : ZMod (p ^ c)) =
            (((firstNormalizedSystem p c L k N φ j).coeff n : ℤ) : ZMod (p ^ c)) := by
          rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
          simpa using hdiv
        simpa using hz.symm
      have hne : n ≠ j.1 + 1 := by omega
      simpa [Polynomial.coeff_X_pow, hne] using hzero

def positiveTaylor (ξ : ℤ) (f : Polynomial ℤ) : Polynomial ℤ :=
  Polynomial.taylor ξ f - Polynomial.C (f.eval ξ)

lemma positiveTaylor_X_pow (ξ : ℤ) (d : ℕ) :
    positiveTaylor ξ (Polynomial.X ^ d) =
      (Polynomial.X + Polynomial.C ξ) ^ d - Polynomial.C (ξ ^ d) := by
  simp [positiveTaylor, Polynomial.taylor_apply]

lemma undo_positiveTaylor_monomial (ξ : ℤ) (d : ℕ) (hd : 0 < d) :
    (∑ n ∈ Finset.range d,
      (d.choose (n + 1) : ℤ) * (-ξ) ^ (d - (n + 1)) •
        positiveTaylor ξ (Polynomial.X ^ (n + 1))) = Polynomial.X ^ d := by
  simp_rw [positiveTaylor_X_pow]
  simp_rw [Polynomial.smul_eq_C_mul, mul_sub]
  let A : Polynomial ℤ := Polynomial.X + Polynomial.C ξ
  let C : Polynomial ℤ := Polynomial.C ξ
  let D : Polynomial ℤ := Polynomial.C (-ξ)
  have hA : A + D = Polynomial.X := by
    simp [A, D]
  have hC : C + D = 0 := by
    simp [C, D]
  have hsumA := add_pow A D d
  have hsumC := add_pow C D d
  have hDpow (e : ℕ) : Polynomial.C ((-ξ) ^ e) = D ^ e := by simp [D]
  have hCpow (e : ℕ) : Polynomial.C (ξ ^ e) = C ^ e := by simp [C]
  have hchoose (n : ℕ) :
      (((d.choose n : ℤ) : Polynomial ℤ)) = (d.choose n : Polynomial ℤ) := by
    norm_num
  rw [Finset.sum_range_succ'] at hsumA hsumC
  rw [hA] at hsumA
  rw [hC, zero_pow hd.ne'] at hsumC
  rw [Finset.sum_sub_distrib]
  have hsumA' :
      (∑ n ∈ Finset.range d,
        ((d.choose (n + 1) : ℤ) : Polynomial ℤ) *
          (Polynomial.C ((-ξ) ^ (d - (n + 1))) * A ^ (n + 1))) =
        Polynomial.X ^ d - D ^ d := by
    rw [eq_sub_iff_add_eq]
    calc
      _ = (∑ n ∈ Finset.range d,
          A ^ (n + 1) * D ^ (d - (n + 1)) *
            ((d.choose (n + 1) : ℤ) : Polynomial ℤ)) + D ^ d := by
        congr 1
        apply Finset.sum_congr rfl
        intro n hn
        rw [hDpow]
        norm_num
        ring
      _ = Polynomial.X ^ d := by
        simpa only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right,
          Nat.cast_one, mul_one, hchoose] using hsumA.symm
  have hsumC' :
      (∑ n ∈ Finset.range d,
        ((d.choose (n + 1) : ℤ) : Polynomial ℤ) *
          (Polynomial.C ((-ξ) ^ (d - (n + 1))) *
            Polynomial.C (ξ ^ (n + 1)))) = 0 - D ^ d := by
    rw [eq_sub_iff_add_eq]
    calc
      _ = (∑ n ∈ Finset.range d,
          C ^ (n + 1) * D ^ (d - (n + 1)) *
            ((d.choose (n + 1) : ℤ) : Polynomial ℤ)) + D ^ d := by
        congr 1
        apply Finset.sum_congr rfl
        intro n hn
        rw [hDpow, hCpow]
        norm_num
        ring
      _ = 0 := by
        simpa only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right,
          Nat.cast_one, mul_one, hchoose] using hsumC.symm
  rw [hsumA', hsumC']
  ring

lemma undo_positiveTaylor_monomial_fin (ξ : ℤ) (d : ℕ) (hd : 0 < d) :
    (∑ n : Fin d,
      (d.choose (n.1 + 1) : ℤ) * (-ξ) ^ (d - (n.1 + 1)) •
        positiveTaylor ξ (Polynomial.X ^ (n.1 + 1))) = Polynomial.X ^ d := by
  calc
    _ = ∑ n ∈ Finset.range d,
        (d.choose (n + 1) : ℤ) * (-ξ) ^ (d - (n + 1)) •
          positiveTaylor ξ (Polynomial.X ^ (n + 1)) :=
      Fin.sum_univ_eq_sum_range (fun n =>
        (d.choose (n + 1) : ℤ) * (-ξ) ^ (d - (n + 1)) •
          positiveTaylor ξ (Polynomial.X ^ (n + 1))) d
    _ = _ := undo_positiveTaylor_monomial ξ d hd

def undoTaylorSystem {k : ℕ} (ξ : ℤ) (φ : Fin k → Polynomial ℤ) :
    Fin k → Polynomial ℤ := fun j =>
  ∑ n : Fin (j.1 + 1),
    ((j.1 + 1).choose (n.1 + 1) : ℤ) * (-ξ) ^ (j.1 + 1 - (n.1 + 1)) •
      positiveTaylor ξ (φ (Fin.castLE (by omega) n))

lemma undoTaylorSystem_monomial (k : ℕ) (ξ : ℤ) :
    undoTaylorSystem ξ (padicMonomialSystem k) = padicMonomialSystem k := by
  funext j
  simpa [undoTaylorSystem, padicMonomialSystem] using
    undo_positiveTaylor_monomial_fin ξ (j.1 + 1) (by omega)

lemma map_positiveTaylor {S : Type*} [CommRing S] (g : ℤ →+* S)
    (ξ : ℤ) (f : Polynomial ℤ) :
    (positiveTaylor ξ f).map g =
      Polynomial.taylor (g ξ) (f.map g) -
        Polynomial.C (Polynomial.eval (g ξ) (f.map g)) := by
  rw [positiveTaylor, Polynomial.map_sub, Polynomial.map_taylor, Polynomial.map_C]
  congr 1
  simp [Polynomial.eval_map]

lemma map_positiveTaylor_eq_of_map_eq {S : Type*} [CommRing S]
    (g : ℤ →+* S) (ξ : ℤ) (f f' : Polynomial ℤ)
    (hff' : f.map g = f'.map g) :
    (positiveTaylor ξ f).map g = (positiveTaylor ξ f').map g := by
  rw [map_positiveTaylor, map_positiveTaylor, hff']

lemma undoTaylorSystem_spaced (p c k : ℕ) [Fact p.Prime]
    (ξ : ℤ) (φ : Fin k → Polynomial ℤ) (hφ : SpacedSystem p c k φ) :
    SpacedSystem p c k (undoTaylorSystem ξ φ) := by
  intro j
  let g := Int.castRingHom (ZMod (p ^ c))
  calc
    (undoTaylorSystem ξ φ j).map g =
        (undoTaylorSystem ξ (padicMonomialSystem k) j).map g := by
      unfold undoTaylorSystem
      change (Polynomial.mapRingHom g) (∑ n : Fin (j.1 + 1),
        ((j.1 + 1).choose (n.1 + 1) : ℤ) *
          (-ξ) ^ (j.1 + 1 - (n.1 + 1)) •
            positiveTaylor ξ (φ (Fin.castLE (by omega) n))) =
        (Polynomial.mapRingHom g) (∑ n : Fin (j.1 + 1),
          ((j.1 + 1).choose (n.1 + 1) : ℤ) *
            (-ξ) ^ (j.1 + 1 - (n.1 + 1)) •
              positiveTaylor ξ
                (padicMonomialSystem k (Fin.castLE (by omega) n)))
      rw [map_sum, map_sum]
      apply Finset.sum_congr rfl
      intro n hn
      rw [Polynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul]
      simp only [map_mul]
      congr 2
      apply map_positiveTaylor_eq_of_map_eq
      simpa [g, padicMonomialSystem, Polynomial.map_pow] using
        hφ (Fin.castLE (by omega) n)
    _ = (padicMonomialSystem k j).map g := by
      rw [undoTaylorSystem_monomial]
    _ = (Polynomial.X : Polynomial (ZMod (p ^ c))) ^ (j.1 + 1) := by
      simp [padicMonomialSystem, Polynomial.map_pow, g]

lemma positiveTaylor_coeff_zero (ξ : ℤ) (f : Polynomial ℤ) :
    (positiveTaylor ξ f).coeff 0 = 0 := by
  simp [positiveTaylor]

def translatedPreparedSystem (p c L k N : ℕ) [Fact p.Prime]
    (φ : Fin k → Polynomial ℤ) (ξ : ℤ) : Fin k → Polynomial ℤ :=
  undoTaylorSystem ξ (firstNormalizedSystem p c L k N φ)

lemma translatedPreparedSystem_spaced (p c L k N : ℕ) [Fact p.Prime]
    (φ : Fin k → Polynomial ℤ) (ξ : ℤ) (hφ : SpacedSystem p c k φ)
    (hcL : c ≤ L) (hLN : L ≤ c * N) :
    SpacedSystem p c k (translatedPreparedSystem p c L k N φ ξ) :=
  undoTaylorSystem_spaced p c k ξ _
    (firstNormalized_spaced p c L k N φ hφ hcL hLN)

def twiceNormalizedSystem (p c L k N : ℕ) [Fact p.Prime]
    (φ : Fin k → Polynomial ℤ) (ξ : ℤ) : Fin k → Polynomial ℤ :=
  firstNormalizedSystem p c L k N (translatedPreparedSystem p c L k N φ ξ)

lemma twiceNormalized_lowCoeff_sub_dvd (p c L k N : ℕ) [Fact p.Prime]
    (φ : Fin k → Polynomial ℤ) (ξ : ℤ) (hφ : SpacedSystem p c k φ)
    (hcL : c ≤ L) (hLN : L ≤ c * N) (j i : Fin k) :
    (p ^ L : ℤ) ∣ lowCoeffMatrix k (twiceNormalizedSystem p c L k N φ ξ) j i -
      if i = j then 1 else 0 :=
  firstNormalized_lowCoeff_sub_dvd p c L k N _
    (translatedPreparedSystem_spaced p c L k N φ ξ hφ hcL hLN) hLN j i

lemma twiceNormalized_highCoeff_dvd (p c L k N : ℕ) [Fact p.Prime]
    (φ : Fin k → Polynomial ℤ) (ξ : ℤ) (hφ : SpacedSystem p c k φ)
    (hcL : c ≤ L) (hLN : L ≤ c * N) (j : Fin k) (n : ℕ) (hkn : k < n) :
    (p ^ c : ℤ) ∣ (twiceNormalizedSystem p c L k N φ ξ j).coeff n :=
  firstNormalized_highCoeff_dvd p c L k N _
    (translatedPreparedSystem_spaced p c L k N φ ξ hφ hcL hLN) j n hkn

lemma twiceNormalized_constantCoeff_eq_zero (p c L k N : ℕ) [Fact p.Prime]
    (φ : Fin k → Polynomial ℤ) (ξ : ℤ) (j : Fin k) :
    (twiceNormalizedSystem p c L k N φ ξ j).coeff 0 = 0 := by
  simp [twiceNormalizedSystem, firstNormalizedSystem, rowTransform,
    translatedPreparedSystem, undoTaylorSystem, positiveTaylor_coeff_zero]

def coefficientDilate (p h d : ℕ) (f : Polynomial ℤ) : Polynomial ℤ :=
  f.sum fun n a => Polynomial.monomial n
    (((p ^ h : ℤ) ^ n * a) / (p ^ h : ℤ) ^ d)

lemma coefficientDilate_coeff (p h d : ℕ) (f : Polynomial ℤ) (n : ℕ) :
    (coefficientDilate p h d f).coeff n =
      ((p ^ h : ℤ) ^ n * f.coeff n) / (p ^ h : ℤ) ^ d := by
  classical
  rw [coefficientDilate, Polynomial.coeff_sum, Polynomial.sum_def]
  simp_rw [Polynomial.coeff_monomial, Finsupp.single_apply]
  rw [show (∑ x ∈ f.support,
      if x = n then (p ^ h : ℤ) ^ x * f.coeff x / (p ^ h : ℤ) ^ d else 0) =
      if n ∈ f.support then
        (p ^ h : ℤ) ^ n * f.coeff n / (p ^ h : ℤ) ^ d else 0 by
    convert Finset.sum_ite_eq f.support n
      (fun x => (p ^ h : ℤ) ^ x * f.coeff x / (p ^ h : ℤ) ^ d) using 1;
      simp [eq_comm]]
  by_cases hn : n ∈ f.support
  · simp [hn]
  · have hcoeff : f.coeff n = 0 := by
      simpa [Polynomial.mem_support_iff] using hn
    simp [hn, hcoeff]

lemma twiceNormalized_scale_dvd (p c L h k N : ℕ) [Fact p.Prime]
    (φ : Fin k → Polynomial ℤ) (ξ : ℤ) (hφ : SpacedSystem p c k φ)
    (hcL : c ≤ L) (hLN : L ≤ c * N) (hkL : k * h ≤ L)
    (j : Fin k) (n : ℕ) :
    ((p ^ h : ℤ) ^ (j.1 + 1)) ∣
      (p ^ h : ℤ) ^ n * (twiceNormalizedSystem p c L k N φ ξ j).coeff n := by
  let d := j.1 + 1
  have hdle : d ≤ k := by simp only [d]; omega
  have hp : 0 < p := (Fact.out : p.Prime).pos
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [twiceNormalized_constantCoeff_eq_zero]
    simp
  · by_cases hnk : n ≤ k
    · let i : Fin k := ⟨n - 1, by omega⟩
      have hin : i.1 + 1 = n := by simp only [i]; omega
      by_cases hij : i = j
      · have hnd : n = d := by rw [← hin, hij]
        rw [hnd]
        change ((p ^ h : ℤ) ^ d) ∣ (p ^ h : ℤ) ^ d *
          (twiceNormalizedSystem p c L k N φ ξ j).coeff d
        exact dvd_mul_right _ _
      · have hcoeff : (p ^ L : ℤ) ∣
            (twiceNormalizedSystem p c L k N φ ξ j).coeff n := by
          have hlow := twiceNormalized_lowCoeff_sub_dvd p c L k N φ ξ
            hφ hcL hLN j i
          rw [if_neg hij] at hlow
          simpa [lowCoeffMatrix, hin] using hlow
        have hsubL : d * h - n * h ≤ L :=
          (Nat.sub_le (d * h) (n * h)).trans
            ((Nat.mul_le_mul_right h hdle).trans hkL)
        have hpow : (p ^ (d * h - n * h) : ℤ) ∣ (p ^ L : ℤ) := by
          exact_mod_cast pow_dvd_pow p hsubL
        have hneeded : (p ^ (d * h - n * h) : ℤ) ∣
            (twiceNormalizedSystem p c L k N φ ξ j).coeff n :=
          dvd_trans hpow hcoeff
        have hdiv := int_pow_dvd_pow_mul_of_sub_dvd p (d * h) (n * h) hneeded
        simpa [d, pow_mul, Nat.mul_comm] using hdiv
    · have hkn : k < n := Nat.lt_of_not_ge hnk
      have hdln : d * h ≤ n * h := Nat.mul_le_mul_right h (hdle.trans hkn.le)
      have hpow : (p ^ (d * h) : ℤ) ∣ (p ^ (n * h) : ℤ) := by
        exact_mod_cast pow_dvd_pow p hdln
      have hdiv := dvd_mul_of_dvd_left hpow
        ((twiceNormalizedSystem p c L k N φ ξ j).coeff n)
      simpa [d, pow_mul, Nat.mul_comm] using hdiv

lemma int_pow_dvd_pow_mul_of_coeff_dvd (p target e C : ℕ) {a : ℤ}
    (hle : target ≤ e + C) (ha : (p ^ C : ℤ) ∣ a) :
    (p ^ target : ℤ) ∣ (p ^ e : ℤ) * a := by
  rcases ha with ⟨r, rfl⟩
  have hpow : (p ^ target : ℤ) ∣ (p ^ (e + C) : ℤ) := by
    exact_mod_cast pow_dvd_pow p hle
  simpa [pow_add, mul_assoc] using dvd_mul_of_dvd_left hpow r

lemma int_pow_dvd_ediv_pow (p D E : ℕ) (hp : 0 < p) {a : ℤ}
    (ha : (p ^ (D + E) : ℤ) ∣ a) :
    (p ^ E : ℤ) ∣ a / (p ^ D : ℤ) := by
  rcases ha with ⟨r, rfl⟩
  refine ⟨r, ?_⟩
  rw [pow_add, mul_assoc, Int.mul_ediv_cancel_left]
  exact_mod_cast pow_ne_zero D hp.ne'

def dilatedSystem (p c L h k N : ℕ) [Fact p.Prime]
    (φ : Fin k → Polynomial ℤ) (ξ : ℤ) : Fin k → Polynomial ℤ :=
  fun j => coefficientDilate p h (j.1 + 1)
    (twiceNormalizedSystem p c L k N φ ξ j)

lemma dilatedSystem_spaced (p c L h k N : ℕ) [Fact p.Prime]
    (φ : Fin k → Polynomial ℤ) (ξ : ℤ) (hφ : SpacedSystem p c k φ)
    (hLN : L ≤ c * N) (hscale : c + h + k * h ≤ L) :
    SpacedSystem p (c + h) k (dilatedSystem p c L h k N φ ξ) := by
  have hcL : c ≤ L := by omega
  have hkL : k * h ≤ L := by omega
  intro j
  ext n
  simp only [Polynomial.coeff_map, dilatedSystem, coefficientDilate_coeff]
  let d := j.1 + 1
  have hdle : d ≤ k := by simp only [d]; omega
  have hp : 0 < p := (Fact.out : p.Prime).pos
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [twiceNormalized_constantCoeff_eq_zero]
    simp [Polynomial.coeff_X_pow]
  · by_cases hnd : n = d
    · rw [hnd]
      have hpPowD : (p ^ h : ℤ) ^ d ≠ 0 := by
        have hpInt : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne'
        exact pow_ne_zero d (pow_ne_zero h hpInt)
      change (((((p ^ h : ℤ) ^ d *
          (twiceNormalizedSystem p c L k N φ ξ j).coeff d) /
        (p ^ h : ℤ) ^ d : ℤ)) : ZMod (p ^ (c + h))) =
          (Polynomial.X ^ d : Polynomial (ZMod (p ^ (c + h)))).coeff d
      rw [Int.mul_ediv_cancel_left _ hpPowD]
      let i : Fin k := ⟨d - 1, by omega⟩
      have hi : i = j := by apply Fin.ext; simp [i, d]
      have hid : i.1 + 1 = d := by simp [i, d]
      have hdivL := twiceNormalized_lowCoeff_sub_dvd p c L k N φ ξ
        hφ hcL hLN j i
      rw [if_pos hi] at hdivL
      have hpow : (p ^ (c + h) : ℤ) ∣ (p ^ L : ℤ) := by
        exact_mod_cast pow_dvd_pow p (by omega)
      have hdiv := dvd_trans hpow hdivL
      have hdivCoeff : (p ^ (c + h) : ℤ) ∣
          (twiceNormalizedSystem p c L k N φ ξ j).coeff d - 1 := by
        simpa [lowCoeffMatrix, hid] using hdiv
      have hcast :
          (((twiceNormalizedSystem p c L k N φ ξ j).coeff d : ℤ) :
            ZMod (p ^ (c + h))) = 1 := by
        have hneg := hdivCoeff.neg_right
        have hz : (((twiceNormalizedSystem p c L k N φ ξ j).coeff d : ℤ) :
            ZMod (p ^ (c + h))) = ((1 : ℤ) : ZMod (p ^ (c + h))) := by
          rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
          simpa [neg_sub] using hneg
        simpa using hz
      simpa [Polynomial.coeff_X_pow, d] using hcast
    · have hoffdiv : (p ^ (c + h) : ℤ) ∣
          ((p ^ h : ℤ) ^ n *
            (twiceNormalizedSystem p c L k N φ ξ j).coeff n) /
            (p ^ h : ℤ) ^ d := by
        rw [show (p ^ h : ℤ) ^ n = (p ^ (n * h) : ℤ) by
          simp only [pow_mul, Nat.mul_comm]]
        rw [show (p ^ h : ℤ) ^ d = (p ^ (d * h) : ℤ) by
          simp only [pow_mul, Nat.mul_comm]]
        apply int_pow_dvd_ediv_pow p (d * h) (c + h) hp
        by_cases hnk : n ≤ k
        · let i : Fin k := ⟨n - 1, by omega⟩
          have hin : i.1 + 1 = n := by simp only [i]; omega
          have hij : i ≠ j := by
            intro hij
            apply hnd
            rw [← hin, hij]
          have hcoeff : (p ^ L : ℤ) ∣
              (twiceNormalizedSystem p c L k N φ ξ j).coeff n := by
            have hlow := twiceNormalized_lowCoeff_sub_dvd p c L k N φ ξ
              hφ hcL hLN j i
            rw [if_neg hij] at hlow
            simpa [lowCoeffMatrix, hin] using hlow
          apply int_pow_dvd_pow_mul_of_coeff_dvd p (d * h + (c + h))
            (n * h) L
          · have hdMul : d * h ≤ k * h := Nat.mul_le_mul_right h hdle
            omega
          · exact hcoeff
        · have hkn : k < n := Nat.lt_of_not_ge hnk
          have hcoeff := twiceNormalized_highCoeff_dvd p c L k N φ ξ
            hφ hcL hLN j n hkn
          apply int_pow_dvd_pow_mul_of_coeff_dvd p (d * h + (c + h))
            (n * h) c
          · have hsucc : d + 1 ≤ n := by omega
            have hmul : (d + 1) * h ≤ n * h := Nat.mul_le_mul_right h hsucc
            calc
              d * h + (c + h) = c + (d + 1) * h := by
                simp only [Nat.add_mul, Nat.one_mul]
                omega
              _ ≤ c + n * h := Nat.add_le_add_left hmul c
              _ = n * h + c := Nat.add_comm _ _
          · exact hcoeff
      have hzero :
          (((((p ^ h : ℤ) ^ n *
              (twiceNormalizedSystem p c L k N φ ξ j).coeff n) /
            (p ^ h : ℤ) ^ d : ℤ)) : ZMod (p ^ (c + h))) = 0 := by
        have hz : ((0 : ℤ) : ZMod (p ^ (c + h))) =
            (((((p ^ h : ℤ) ^ n *
                (twiceNormalizedSystem p c L k N φ ξ j).coeff n) /
              (p ^ h : ℤ) ^ d : ℤ)) : ZMod (p ^ (c + h))) := by
          rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
          simpa using hoffdiv
        simpa using hz.symm
      have hne : n ≠ j.1 + 1 := by simpa [d] using hnd
      simpa [Polynomial.coeff_X_pow, hne, d] using hzero

def positiveTaylorSystem {k : ℕ} (ξ : ℤ) (φ : Fin k → Polynomial ℤ) :
    Fin k → Polynomial ℤ := fun j => positiveTaylor ξ (φ j)

lemma polyEvalMod_positiveTaylor (q : ℕ) (ξ y : ℤ) (f : Polynomial ℤ) :
    polyEvalMod q (positiveTaylor ξ f) y =
      polyEvalMod q f (y + ξ) - polyEvalMod q f ξ := by
  simp [polyEvalMod, positiveTaylor, Polynomial.taylor_apply,
    Polynomial.map_comp, Polynomial.eval_comp]

lemma tupleCongruent_positiveTaylor_affine (p B h s k : ℕ) [Fact p.Prime]
    (ξ : ℤ) (φ : Fin k → Polynomial ℤ) (y z : Fin s → ℤ)
    (hcongr : tupleCongruent p B s k φ
      (fun i => (p ^ h : ℤ) * y i + ξ)
      (fun i => (p ^ h : ℤ) * z i + ξ)) :
    tupleCongruent p B s k (positiveTaylorSystem ξ φ)
      (fun i => (p ^ h : ℤ) * y i)
      (fun i => (p ^ h : ℤ) * z i) := by
  intro j
  simp_rw [positiveTaylorSystem, polyEvalMod_positiveTaylor]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hcongr j]

lemma polyEvalMod_undoTaylorSystem (q k : ℕ) (ξ y : ℤ)
    (φ : Fin k → Polynomial ℤ) (j : Fin k) :
    polyEvalMod q (undoTaylorSystem ξ φ j) y =
      ∑ n : Fin (j.1 + 1),
        (((j.1 + 1).choose (n.1 + 1) : ℤ) *
          (-ξ) ^ (j.1 + 1 - (n.1 + 1)) : ZMod q) *
          polyEvalMod q (positiveTaylor ξ (φ (Fin.castLE (by omega) n))) y := by
  simp only [undoTaylorSystem]
  have hmap : Polynomial.map (Int.castRingHom (ZMod q))
      (∑ n : Fin (j.1 + 1),
        ((j.1 + 1).choose (n.1 + 1) : ℤ) *
          (-ξ) ^ (j.1 + 1 - (n.1 + 1)) •
            positiveTaylor ξ (φ (Fin.castLE (by omega) n))) =
      ∑ n : Fin (j.1 + 1),
        Polynomial.map (Int.castRingHom (ZMod q))
          (((j.1 + 1).choose (n.1 + 1) : ℤ) *
            (-ξ) ^ (j.1 + 1 - (n.1 + 1)) •
              positiveTaylor ξ (φ (Fin.castLE (by omega) n))) := by
    change (Polynomial.mapRingHom (Int.castRingHom (ZMod q))) (∑ n, _) = _
    rw [map_sum]
    rfl
  unfold polyEvalMod
  rw [hmap]
  change (Polynomial.evalRingHom (y : ZMod q)) (∑ n, _) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro n hn
  simp [Polynomial.smul_eq_C_mul, map_mul, mul_assoc]

lemma tupleCongruent_undoTaylorSystem (p B s k : ℕ) [Fact p.Prime]
    (ξ : ℤ) (φ : Fin k → Polynomial ℤ) (x y : Fin s → ℤ)
    (hcongr : tupleCongruent p B s k (positiveTaylorSystem ξ φ) x y) :
    tupleCongruent p B s k (undoTaylorSystem ξ φ) x y := by
  intro j
  simp_rw [polyEvalMod_undoTaylorSystem]
  calc
    (∑ a, ∑ n : Fin (j.1 + 1),
        ((((j.1 + 1).choose (n.1 + 1) : ℤ) *
          (-ξ) ^ (j.1 + 1 - (n.1 + 1)) : ZMod (p ^ B))) *
          polyEvalMod (p ^ B) (positiveTaylor ξ (φ (Fin.castLE (by omega) n)))
            (x a)) =
      ∑ n : Fin (j.1 + 1),
        ((((j.1 + 1).choose (n.1 + 1) : ℤ) *
          (-ξ) ^ (j.1 + 1 - (n.1 + 1)) : ZMod (p ^ B))) *
          ∑ a, polyEvalMod (p ^ B)
            (positiveTaylor ξ (φ (Fin.castLE (by omega) n))) (x a) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro n hn
      rw [Finset.mul_sum]
    _ = ∑ n : Fin (j.1 + 1),
        ((((j.1 + 1).choose (n.1 + 1) : ℤ) *
          (-ξ) ^ (j.1 + 1 - (n.1 + 1)) : ZMod (p ^ B))) *
          ∑ a, polyEvalMod (p ^ B)
            (positiveTaylor ξ (φ (Fin.castLE (by omega) n))) (y a) := by
      apply Finset.sum_congr rfl
      intro n hn
      have hncongr := hcongr (Fin.castLE (by omega) n)
      change (∑ a, polyEvalMod (p ^ B)
          (positiveTaylor ξ (φ (Fin.castLE (by omega) n))) (x a)) =
        ∑ a, polyEvalMod (p ^ B)
          (positiveTaylor ξ (φ (Fin.castLE (by omega) n))) (y a) at hncongr
      rw [hncongr]
    _ = ∑ a, ∑ n : Fin (j.1 + 1),
        ((((j.1 + 1).choose (n.1 + 1) : ℤ) *
          (-ξ) ^ (j.1 + 1 - (n.1 + 1)) : ZMod (p ^ B))) *
          polyEvalMod (p ^ B) (positiveTaylor ξ (φ (Fin.castLE (by omega) n)))
            (y a) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro n hn
      rw [Finset.mul_sum]

lemma tupleCongruent_twiceNormalized_affine (p B c L h s k N : ℕ)
    [Fact p.Prime] (φ : Fin k → Polynomial ℤ) (ξ : ℤ)
    (y z : Fin s → ℤ)
    (hcongr : tupleCongruent p B s k φ
      (fun i => (p ^ h : ℤ) * y i + ξ)
      (fun i => (p ^ h : ℤ) * z i + ξ)) :
    tupleCongruent p B s k (twiceNormalizedSystem p c L k N φ ξ)
      (fun i => (p ^ h : ℤ) * y i)
      (fun i => (p ^ h : ℤ) * z i) := by
  apply tupleCongruent_firstNormalized
  apply tupleCongruent_undoTaylorSystem
  apply tupleCongruent_positiveTaylor_affine
  exact tupleCongruent_firstNormalized p B c L s k N φ _ _ hcongr

lemma dilatedSystem_eval_mul (p c L h k N : ℕ) [Fact p.Prime]
    (φ : Fin k → Polynomial ℤ) (ξ : ℤ) (hφ : SpacedSystem p c k φ)
    (hcL : c ≤ L) (hLN : L ≤ c * N) (hkL : k * h ≤ L)
    (j : Fin k) (y : ℤ) :
    (p ^ h : ℤ) ^ (j.1 + 1) *
        Polynomial.eval y (dilatedSystem p c L h k N φ ξ j) =
      Polynomial.eval ((p ^ h : ℤ) * y)
        (twiceNormalizedSystem p c L k N φ ξ j) := by
  rw [dilatedSystem, coefficientDilate, Polynomial.eval_sum,
    Polynomial.eval_eq_sum, Polynomial.sum_def, Polynomial.sum_def,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  rw [Polynomial.eval_monomial]
  have hdiv := twiceNormalized_scale_dvd p c L h k N φ ξ hφ hcL hLN hkL j n
  have hcancel :
      (p ^ h : ℤ) ^ (j.1 + 1) *
          (((p ^ h : ℤ) ^ n *
            (twiceNormalizedSystem p c L k N φ ξ j).coeff n) /
              (p ^ h : ℤ) ^ (j.1 + 1)) =
        (p ^ h : ℤ) ^ n *
          (twiceNormalizedSystem p c L k N φ ξ j).coeff n := by
    rw [mul_comm, Int.ediv_mul_cancel hdiv]
  rw [← mul_assoc, hcancel, mul_pow]
  ring

lemma polyEvalMod_eq_intCast_eval (q : ℕ) (f : Polynomial ℤ) (y : ℤ) :
    polyEvalMod q f y = ((Polynomial.eval y f : ℤ) : ZMod q) := by
  simp [polyEvalMod, Polynomial.eval_map]

lemma tupleCongruent_iff_eval_sub_dvd (p B s k : ℕ) [Fact p.Prime]
    (φ : Fin k → Polynomial ℤ) (y z : Fin s → ℤ) :
    tupleCongruent p B s k φ y z ↔
      ∀ j, (p ^ B : ℤ) ∣
        (∑ i, Polynomial.eval (y i) (φ j)) -
          ∑ i, Polynomial.eval (z i) (φ j) := by
  simp only [tupleCongruent, polyEvalMod_eq_intCast_eval]
  constructor
  · intro h j
    change (((p ^ B : ℕ) : ℤ)) ∣ _
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub
      (∑ i, Polynomial.eval (z i) (φ j))
      (∑ i, Polynomial.eval (y i) (φ j))]
    push_cast
    exact (h j).symm
  · intro h j
    have hj := h j
    change (((p ^ B : ℕ) : ℤ)) ∣ _ at hj
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub
      (∑ i, Polynomial.eval (z i) (φ j))
      (∑ i, Polynomial.eval (y i) (φ j))] at hj
    push_cast at hj
    exact hj.symm

lemma tupleCongruent_dilatedSystem (p B c L h s k N : ℕ) [Fact p.Prime]
    (φ : Fin k → Polynomial ℤ) (ξ : ℤ) (hφ : SpacedSystem p c k φ)
    (hcL : c ≤ L) (hLN : L ≤ c * N) (hkL : k * h ≤ L)
    (y z : Fin s → ℤ)
    (hcongr : tupleCongruent p B s k φ
      (fun i => (p ^ h : ℤ) * y i + ξ)
      (fun i => (p ^ h : ℤ) * z i + ξ)) :
    tupleCongruent p (B - k * h) s k (dilatedSystem p c L h k N φ ξ) y z := by
  have hnormalized := tupleCongruent_twiceNormalized_affine
    p B c L h s k N φ ξ y z hcongr
  rw [tupleCongruent_iff_eval_sub_dvd] at hnormalized ⊢
  intro j
  let d := j.1 + 1
  have hdle : d ≤ k := by simp only [d]; omega
  have hdiv := hnormalized j
  have heval :
      (∑ i, Polynomial.eval ((p ^ h : ℤ) * y i)
          (twiceNormalizedSystem p c L k N φ ξ j)) -
          ∑ i, Polynomial.eval ((p ^ h : ℤ) * z i)
            (twiceNormalizedSystem p c L k N φ ξ j) =
        (p ^ (d * h) : ℤ) *
          ((∑ i, Polynomial.eval (y i) (dilatedSystem p c L h k N φ ξ j)) -
            ∑ i, Polynomial.eval (z i) (dilatedSystem p c L h k N φ ξ j)) := by
    simp_rw [← dilatedSystem_eval_mul p c L h k N φ ξ hφ hcL hLN hkL j]
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    simp only [d, pow_mul, Nat.mul_comm]
    ring
  rw [heval] at hdiv
  have hcancel := int_pow_sub_dvd_of_pow_mul_dvd p B (d * h)
    (Fact.out : p.Prime).pos hdiv
  have hexponent : B - k * h ≤ B - d * h :=
    Nat.sub_le_sub_left (Nat.mul_le_mul_right h hdle) B
  exact dvd_trans (by exact_mod_cast pow_dvd_pow p hexponent) hcancel

def dilation_invariant (p B c h s k : ℕ) [Fact p.Prime]
    (γ : Coeff) (φ : Fin k → Polynomial ℤ) (ξ : ℤ)
    (hc : 0 < c) (hφ : SpacedSystem p c k φ) :
    DilationSpec p B c h s k γ φ ξ := by
  let L := c + h + k * h
  have hcL : c ≤ L := by simp only [L]; omega
  have hkL : k * h ≤ L := by simp only [L]; omega
  have hLN : L ≤ c * L := Nat.le_mul_of_pos_left L hc
  exact dilationSpecOfSystem p B c h s k γ φ ξ
    (dilatedSystem p c L h k L φ ξ)
    (dilatedSystem_spaced p c L h k L φ ξ hφ hLN (by simp [L]))
    (fun y z hcongr => tupleCongruent_dilatedSystem
      p B c L h s k L φ ξ hφ hcL hLN hkL y z hcongr)


end Submission.VMVT.Padic
