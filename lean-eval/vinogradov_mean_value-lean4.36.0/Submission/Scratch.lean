import Submission.VMVT.Padic.Uniform

noncomputable section

open scoped BigOperators

private lemma weighted_product_second_moment_pow_le_test
    {ι : Type*} [Fintype ι] (w x y : ι → ℝ) (K : ℕ)
    (hK : 2 ≤ K) (hw : ∀ i, 0 ≤ w i)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) :
    (∑ i, w i * (x i * y i) ^ 2) ^ K ≤
      (∑ i, w i) ^ (K - 2) *
        (∑ i, w i * x i ^ 2 * y i ^ (2 * K - 2)) *
        (∑ i, w i * y i ^ 2 * x i ^ (2 * K - 2)) := by
  have hKpos : 0 < K := by omega
  have hp : (1 : ℝ) ≤ (K : ℝ) / 2 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    exact_mod_cast hK
  have hmid : (∑ i, w i * (((x i * y i) ^ 2) ^ ((K : ℝ) / 2))) =
      ∑ i, w i * (x i * y i) ^ K := by
    apply Finset.sum_congr rfl
    intro i hi
    congr 1
    change Real.rpow ((x i * y i) ^ 2) ((K : ℝ) / 2) = _
    calc
      _ = Real.rpow (Real.rpow (x i * y i) (2 : ℝ)) ((K : ℝ) / 2) :=
        congrArg (fun z => Real.rpow z ((K : ℝ) / 2))
          (Real.rpow_natCast (x i * y i) 2).symm
      _ = Real.rpow (x i * y i) ((2 : ℝ) * ((K : ℝ) / 2)) :=
        (Real.rpow_mul (mul_nonneg (hx i) (hy i)) 2 ((K : ℝ) / 2)).symm
      _ = Real.rpow (x i * y i) (K : ℝ) := by congr 1; ring
      _ = _ := Real.rpow_natCast _ K
  have ha : 1 - ((K : ℝ) / 2)⁻¹ = ((K - 2 : ℕ) : ℝ) / K := by
    rw [Nat.cast_sub hK]
    field_simp
    ring
  have hb : ((K : ℝ) / 2)⁻¹ = 2 / K := by
    field_simp
  have hholder := Real.inner_le_weight_mul_Lp_of_nonneg Finset.univ hp w
    (fun i => (x i * y i) ^ 2) hw (fun i => sq_nonneg _)
  rw [hmid, ha, hb] at hholder
  let W : ℝ := ∑ i, w i
  let H : ℝ := ∑ i, w i * (x i * y i) ^ K
  have hW : 0 ≤ W := Finset.sum_nonneg fun i _ => hw i
  have hH : 0 ≤ H := Finset.sum_nonneg fun i _ =>
    mul_nonneg (hw i) (pow_nonneg (mul_nonneg (hx i) (hy i)) _)
  have hholder' : (∑ i, w i * (x i * y i) ^ 2) ≤
      Real.rpow W (((K - 2 : ℕ) : ℝ) / K) * Real.rpow H (2 / (K : ℝ)) := by
    simpa [W, H] using hholder
  have hWa : (Real.rpow W (((K - 2 : ℕ) : ℝ) / K)) ^ K = W ^ (K - 2) := by
    calc
      _ = Real.rpow W ((((K - 2 : ℕ) : ℝ) / K) * (K : ℝ)) :=
        (Real.rpow_mul_natCast hW _ K).symm
      Real.rpow W ((((K - 2 : ℕ) : ℝ) / K) * (K : ℝ)) =
          Real.rpow W ((K - 2 : ℕ) : ℝ) := by congr 1; field_simp
      _ = _ := Real.rpow_natCast W (K - 2)
  have hHa : (Real.rpow H (2 / (K : ℝ))) ^ K = H ^ 2 := by
    calc
      _ = Real.rpow H ((2 / (K : ℝ)) * (K : ℝ)) :=
        (Real.rpow_mul_natCast hH _ K).symm
      Real.rpow H ((2 / (K : ℝ)) * (K : ℝ)) = Real.rpow H (2 : ℝ) := by
        congr 1
        field_simp
      _ = _ := Real.rpow_natCast H 2
  have hraised : (∑ i, w i * (x i * y i) ^ 2) ^ K ≤
      W ^ (K - 2) * H ^ 2 := by
    calc
      _ ≤ (Real.rpow W (((K - 2 : ℕ) : ℝ) / K) *
          Real.rpow H (2 / (K : ℝ))) ^ K :=
        pow_le_pow_left₀
          (Finset.sum_nonneg fun i _ =>
            mul_nonneg (hw i) (sq_nonneg _)) hholder' K
      _ = _ := by rw [mul_pow, hWa, hHa]
  let A : ι → ℝ := fun i => Real.sqrt (w i) * x i * y i ^ (K - 1)
  let D : ι → ℝ := fun i => Real.sqrt (w i) * y i * x i ^ (K - 1)
  have hAD : ∀ i, A i * D i = w i * (x i * y i) ^ K := by
    intro i
    have hxpow : x i ^ K = x i * x i ^ (K - 1) := by
      calc
        x i ^ K = x i ^ (1 + (K - 1)) := by congr 1; omega
        _ = _ := by rw [pow_add, pow_one]
    have hypow : y i ^ K = y i * y i ^ (K - 1) := by
      calc
        y i ^ K = y i ^ (1 + (K - 1)) := by congr 1; omega
        _ = _ := by rw [pow_add, pow_one]
    have hsqrt : Real.sqrt (w i) ^ 2 = w i := Real.sq_sqrt (hw i)
    dsimp [A, D]
    calc
      (Real.sqrt (w i) * x i * y i ^ (K - 1)) *
          (Real.sqrt (w i) * y i * x i ^ (K - 1)) =
        Real.sqrt (w i) ^ 2 * (x i ^ K * y i ^ K) := by
          rw [hxpow, hypow]
          ring
      _ = w i * (x i ^ K * y i ^ K) := by rw [hsqrt]
      _ = w i * (x i * y i) ^ K := by rw [mul_pow]
  have hA : ∀ i, A i ^ 2 = w i * x i ^ 2 * y i ^ (2 * K - 2) := by
    intro i
    dsimp [A]
    rw [mul_pow, mul_pow, Real.sq_sqrt (hw i)]
    rw [← pow_mul]
    rw [show (K - 1) * 2 = 2 * K - 2 by omega]
  have hD : ∀ i, D i ^ 2 = w i * y i ^ 2 * x i ^ (2 * K - 2) := by
    intro i
    dsimp [D]
    rw [mul_pow, mul_pow, Real.sq_sqrt (hw i)]
    rw [← pow_mul]
    rw [show (K - 1) * 2 = 2 * K - 2 by omega]
  have hcauchy := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ A D
  simp_rw [hAD, hA, hD] at hcauchy
  calc
    _ ≤ W ^ (K - 2) * H ^ 2 := hraised
    _ ≤ W ^ (K - 2) *
        ((∑ i, w i * x i ^ 2 * y i ^ (2 * K - 2)) *
          ∑ i, w i * y i ^ 2 * x i ^ (2 * K - 2)) := by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hW _)
      simpa [H] using hcauchy
    _ = _ := by rw [mul_assoc]

private lemma offDiagonal_sum_pow_le_test
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w x : ι → ℝ) (K : ℕ) (hK : 2 ≤ K)
    (hw : ∀ i, 0 ≤ w i) (hx : ∀ i, 0 ≤ x i)
    (hwsum : ∑ i, w i = 1) :
    (∑ i, ∑ j, if i = j then 0
      else Real.sqrt (w i) * Real.sqrt (w j) * x i * x j) ^ K ≤
      (Fintype.card ι : ℝ) ^ K *
        ∑ i, ∑ j, if i = j then 0
          else w i * w j * x i ^ 2 * x j ^ (2 * K - 2) := by
  let wp : ι × ι → ℝ := fun ij =>
    if ij.1 = ij.2 then 0 else w ij.1 * w ij.2
  let xp : ι × ι → ℝ := fun ij => x ij.1
  let yp : ι × ι → ℝ := fun ij => x ij.2
  let T : ℝ := ∑ ij : ι × ι,
    if ij.1 = ij.2 then 0
    else Real.sqrt (w ij.1) * Real.sqrt (w ij.2) * x ij.1 * x ij.2
  let M : ℝ := ∑ ij : ι × ι, wp ij * (xp ij * yp ij) ^ 2
  let S : ℝ := ∑ ij : ι × ι,
    wp ij * xp ij ^ 2 * yp ij ^ (2 * K - 2)
  let D : ℝ := ∑ ij : ι × ι,
    wp ij * yp ij ^ 2 * xp ij ^ (2 * K - 2)
  have hwp : ∀ ij, 0 ≤ wp ij := by
    intro ij
    dsimp [wp]
    split
    · exact le_rfl
    · exact mul_nonneg (hw ij.1) (hw ij.2)
  have hxp : ∀ ij, 0 ≤ xp ij := fun ij => hx ij.1
  have hyp : ∀ ij, 0 ≤ yp ij := fun ij => hx ij.2
  have hW : ∑ ij : ι × ι, wp ij ≤ 1 := by
    calc
      _ ≤ ∑ ij : ι × ι, w ij.1 * w ij.2 := by
        apply Finset.sum_le_sum
        intro ij hij
        dsimp [wp]
        split
        · exact mul_nonneg (hw ij.1) (hw ij.2)
        · exact le_rfl
      _ = (∑ i, w i) * ∑ j, w j := by
        rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
      _ = 1 := by rw [hwsum, one_mul]
  have hmiddle := weighted_product_second_moment_pow_le_test
    wp xp yp K hK hwp hxp hyp
  have hmiddle' : M ^ K ≤ S * D := by
    calc
      M ^ K ≤ (∑ ij : ι × ι, wp ij) ^ (K - 2) * S * D := by
        simpa [M, S, D] using hmiddle
      _ ≤ 1 ^ (K - 2) * S * D := by
        apply mul_le_mul_of_nonneg_right
        · apply mul_le_mul_of_nonneg_right
          · exact pow_le_pow_left₀
              (Finset.sum_nonneg fun ij _ => hwp ij) hW (K - 2)
          · exact Finset.sum_nonneg fun ij _ =>
              mul_nonneg (mul_nonneg (hwp ij) (sq_nonneg _))
                (pow_nonneg (hyp ij) _)
        · exact Finset.sum_nonneg fun ij _ =>
            mul_nonneg (mul_nonneg (hwp ij) (sq_nonneg _))
              (pow_nonneg (hxp ij) _)
      _ = S * D := by ring
  have hDS : D = S := by
    dsimp [D, S, wp, xp, yp]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    by_cases hij : i = j
    · simp [hij]
    · rw [if_neg hij, if_neg (Ne.symm hij)]
      ring
  have hMpow : M ^ K ≤ S ^ 2 := by
    rw [hDS] at hmiddle'
    simpa [pow_two] using hmiddle'
  let t : ι × ι → ℝ := fun ij =>
    if ij.1 = ij.2 then 0
    else Real.sqrt (w ij.1) * Real.sqrt (w ij.2) * x ij.1 * x ij.2
  have htSq : ∀ ij, t ij ^ 2 = wp ij * (xp ij * yp ij) ^ 2 := by
    intro ij
    dsimp [t, wp, xp, yp]
    by_cases hij : ij.1 = ij.2
    · simp [hij]
    · rw [if_neg hij, if_neg hij]
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (hw ij.1),
        Real.sq_sqrt (hw ij.2)]
      ring
  have hcauchy := sq_sum_le_card_mul_sum_sq
    (s := (Finset.univ : Finset (ι × ι))) (f := t)
  have hTM : T ^ 2 ≤ (Fintype.card ι : ℝ) ^ 2 * M := by
    rw [Finset.card_univ, Fintype.card_prod] at hcauchy
    push_cast at hcauchy
    simp_rw [htSq] at hcauchy
    simpa [T, M, t, pow_two] using hcauchy
  have hTMpow : T ^ (2 * K) ≤
      (Fintype.card ι : ℝ) ^ (2 * K) * M ^ K := by
    calc
      T ^ (2 * K) = (T ^ 2) ^ K := by rw [pow_mul]
      _ ≤ (((Fintype.card ι : ℝ) ^ 2) * M) ^ K :=
        pow_le_pow_left₀ (sq_nonneg T) hTM K
      _ = _ := by rw [mul_pow, ← pow_mul]
  have hSq : (T ^ K) ^ 2 ≤
      ((Fintype.card ι : ℝ) ^ K * S) ^ 2 := by
    calc
      (T ^ K) ^ 2 = T ^ (2 * K) := by rw [← pow_mul]; congr 1; omega
      _ ≤ (Fintype.card ι : ℝ) ^ (2 * K) * M ^ K := hTMpow
      _ ≤ (Fintype.card ι : ℝ) ^ (2 * K) * S ^ 2 :=
        mul_le_mul_of_nonneg_left hMpow (pow_nonneg (Nat.cast_nonneg _) _)
      _ = ((Fintype.card ι : ℝ) ^ K * S) ^ 2 := by
        rw [mul_pow, ← pow_mul]
        congr 2
        omega
  have hT : 0 ≤ T := by
    apply Finset.sum_nonneg
    intro ij hij
    split
    · exact le_rfl
    · exact mul_nonneg
        (mul_nonneg
          (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (hx ij.1))
        (hx ij.2)
  have hS : 0 ≤ S := Finset.sum_nonneg fun ij _ =>
    mul_nonneg (mul_nonneg (hwp ij) (sq_nonneg _))
      (pow_nonneg (hyp ij) _)
  have hroot : T ^ K ≤ (Fintype.card ι : ℝ) ^ K * S := by
    have hTK : 0 ≤ T ^ K := pow_nonneg hT _
    have hCS : 0 ≤ (Fintype.card ι : ℝ) ^ K * S :=
      mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) hS
    nlinarith [hSq]
  simpa [T, S, t, wp, xp, yp, Fintype.sum_prod_type] using hroot

private lemma sum_sq_eq_diag_add_offDiagonal_test
    {ι : Type*} [Fintype ι] [DecidableEq ι] (t : ι → ℝ) :
    (∑ i, t i) ^ 2 =
      (∑ i, t i ^ 2) +
        ∑ i, ∑ j, if i = j then 0 else t i * t j := by
  rw [pow_two, Finset.sum_mul_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  calc
    (∑ j, t i * t j) =
        ∑ j, ((if i = j then t i * t j else 0) +
          (if i = j then 0 else t i * t j)) := by
      apply Finset.sum_congr rfl
      intro j hj
      by_cases hij : i = j
      · simp [hij]
      · simp [hij]
    _ = (∑ j, if i = j then t i * t j else 0) +
        ∑ j, if i = j then 0 else t i * t j := by
      rw [Finset.sum_add_distrib]
    _ = t i ^ 2 + ∑ j, if i = j then 0 else t i * t j := by
      rw [Finset.sum_ite_eq]
      simp [pow_two]
    _ = _ := by ring

private lemma norm_sqrtWeighted_sum_conditioned_pow_le_test
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ℝ) (z : ι → ℂ) (K : ℕ) (hK : 2 ≤ K)
    (hw : ∀ i, 0 ≤ w i) (hwsum : ∑ i, w i = 1) :
    ‖∑ i, ((Real.sqrt (w i) : ℝ) : ℂ) * z i‖ ^ (2 * K) ≤
      (2 : ℝ) ^ (K - 1) *
        ((∑ i, w i * ‖z i‖ ^ (2 * K)) +
          (Fintype.card ι : ℝ) ^ K *
            ∑ i, ∑ j, if i = j then 0
              else w i * w j * ‖z i‖ ^ 2 * ‖z j‖ ^ (2 * K - 2)) := by
  let x : ι → ℝ := fun i => ‖z i‖
  let t : ι → ℝ := fun i => Real.sqrt (w i) * x i
  let T₁ : ℝ := ∑ i, w i * x i ^ 2
  let T₂ : ℝ := ∑ i, ∑ j, if i = j then 0
    else Real.sqrt (w i) * Real.sqrt (w j) * x i * x j
  have hx : ∀ i, 0 ≤ x i := fun i => norm_nonneg _
  have ht : ∀ i, 0 ≤ t i := fun i =>
    mul_nonneg (Real.sqrt_nonneg _) (hx i)
  have hnorm : ‖∑ i, ((Real.sqrt (w i) : ℝ) : ℂ) * z i‖ ≤ ∑ i, t i := by
    refine (norm_sum_le Finset.univ _).trans_eq ?_
    apply Finset.sum_congr rfl
    intro i hi
    simp [t, x, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hsq : ‖∑ i, ((Real.sqrt (w i) : ℝ) : ℂ) * z i‖ ^ 2 ≤ T₁ + T₂ := by
    calc
      _ ≤ (∑ i, t i) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ = (∑ i, t i ^ 2) +
          ∑ i, ∑ j, if i = j then 0 else t i * t j :=
        sum_sq_eq_diag_add_offDiagonal_test t
      _ = T₁ + T₂ := by
        congr 1
        · dsimp [T₁, t]
          apply Finset.sum_congr rfl
          intro i hi
          rw [mul_pow, Real.sq_sqrt (hw i)]
        · dsimp [T₂, t]
          apply Finset.sum_congr rfl
          intro i hi
          apply Finset.sum_congr rfl
          intro j hj
          split
          · rfl
          · ring
  have hT₁ : 0 ≤ T₁ := Finset.sum_nonneg fun i _ =>
    mul_nonneg (hw i) (sq_nonneg _)
  have hT₂ : 0 ≤ T₂ := Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => by
      split
      · exact le_rfl
      · exact mul_nonneg
          (mul_nonneg
            (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (hx i))
          (hx j)
  have hdiag := Real.pow_arith_mean_le_arith_mean_pow Finset.univ w
    (fun i => x i ^ 2) (fun i _ => hw i) (by simpa using hwsum)
    (fun i _ => sq_nonneg _) K
  have hdiag' : T₁ ^ K ≤ ∑ i, w i * x i ^ (2 * K) := by
    calc
      T₁ ^ K ≤ ∑ i, w i * (x i ^ 2) ^ K := by simpa [T₁] using hdiag
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [pow_mul]
  have hoff : T₂ ^ K ≤ (Fintype.card ι : ℝ) ^ K *
      ∑ i, ∑ j, if i = j then 0
        else w i * w j * x i ^ 2 * x j ^ (2 * K - 2) := by
    simpa [T₂] using offDiagonal_sum_pow_le_test w x K hK hw hx hwsum
  have hadd : (T₁ + T₂) ^ K ≤
      (2 : ℝ) ^ (K - 1) * (T₁ ^ K + T₂ ^ K) := by
    have hraw := pow_sum_le_card_mul_sum_pow
      (s := (Finset.univ : Finset (Fin 2)))
      (f := fun i => if i = 0 then T₁ else T₂)
      (fun i hi => by split <;> assumption) (K - 1)
    simpa [Fin.sum_univ_two, show K - 1 + 1 = K by omega] using hraw
  calc
    _ = (‖∑ i, ((Real.sqrt (w i) : ℝ) : ℂ) * z i‖ ^ 2) ^ K := by
      rw [pow_mul]
    _ ≤ (T₁ + T₂) ^ K := pow_le_pow_left₀ (sq_nonneg _) hsq K
    _ ≤ (2 : ℝ) ^ (K - 1) * (T₁ ^ K + T₂ ^ K) := hadd
    _ ≤ (2 : ℝ) ^ (K - 1) *
        ((∑ i, w i * x i ^ (2 * K)) +
          (Fintype.card ι : ℝ) ^ K *
            ∑ i, ∑ j, if i = j then 0
              else w i * w j * x i ^ 2 * x j ^ (2 * K - 2)) := by
      apply mul_le_mul_of_nonneg_left (add_le_add hdiag' hoff) (by positivity)
    _ = _ := by rfl

namespace Submission.VMVT.Padic

private lemma conditioning_absorption_factor_test
    (p H ν K : ℕ) [Fact p.Prime] (Λ ε : ℝ)
    (hε : 0 < ε) (hΛ : 0 < Λ) (hνH : ν ≤ H)
    (hν : 4 * ε * H / Λ ≤ ν)
    (hlarge : 2 * (2 : ℝ) ^ (K - 1) ≤
      (p : ℝ) ^ (2 * ε * H)) :
    2 * (2 : ℝ) ^ (K - 1) *
        ((p : ℝ) ^ (H - ν)) ^ (Λ + ε) ≤
      ((p : ℝ) ^ H) ^ (Λ - ε) := by
  let P : ℝ := p
  have hP : 0 < P := by
    dsimp [P]
    exact_mod_cast (Fact.out : p.Prime).pos
  have hPone : 1 ≤ P := by
    dsimp [P]
    exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have huniform : (((p : ℝ) ^ (H - ν)) : ℝ) ^ (Λ + ε) =
      Real.rpow P (((H - ν : ℕ) : ℝ) * (Λ + ε)) := by
    change Real.rpow (P ^ (H - ν)) (Λ + ε) = _
    calc
      _ = Real.rpow (Real.rpow P ((H - ν : ℕ) : ℝ)) (Λ + ε) :=
        congrArg (fun z => Real.rpow z (Λ + ε))
          (Real.rpow_natCast P (H - ν)).symm
      _ = _ := (Real.rpow_mul hP.le _ _).symm
  have hconcentration : (((p : ℝ) ^ H) : ℝ) ^ (Λ - ε) =
      Real.rpow P ((H : ℝ) * (Λ - ε)) := by
    change Real.rpow (P ^ H) (Λ - ε) = _
    calc
      _ = Real.rpow (Real.rpow P (H : ℝ)) (Λ - ε) :=
        congrArg (fun z => Real.rpow z (Λ - ε))
          (Real.rpow_natCast P H).symm
      _ = _ := (Real.rpow_mul hP.le _ _).symm
  have hνcast : ((H - ν : ℕ) : ℝ) = H - ν := by
    rw [Nat.cast_sub hνH]
  have hexponent : 2 * ε * H +
      ((H - ν : ℕ) : ℝ) * (Λ + ε) ≤ (H : ℝ) * (Λ - ε) := by
    rw [hνcast]
    have hνΛ : 4 * ε * H ≤ (ν : ℝ) * Λ := by
      apply (div_le_iff₀ hΛ).mp
      simpa [mul_assoc] using hν
    nlinarith
  calc
    2 * (2 : ℝ) ^ (K - 1) * (((p : ℝ) ^ (H - ν)) ^ (Λ + ε)) ≤
        Real.rpow P (2 * ε * H) *
          (((p : ℝ) ^ (H - ν)) ^ (Λ + ε)) :=
      mul_le_mul_of_nonneg_right hlarge
        (Real.rpow_nonneg (pow_nonneg (Nat.cast_nonneg p) _) _)
    _ = Real.rpow P (2 * ε * H +
        ((H - ν : ℕ) : ℝ) * (Λ + ε)) := by
      rw [huniform]
      exact (Real.rpow_add hP _ _).symm
    _ ≤ Real.rpow P ((H : ℝ) * (Λ - ε)) :=
      Real.rpow_le_rpow_of_exponent_le hPone hexponent
    _ = _ := hconcentration.symm

private lemma U_le_conditioning_decomposition_test
    (p B ν K k : ℕ) [Fact p.Prime] (hK : 2 ≤ K)
    (γ : Coeff) (φ : Fin k → Polynomial ℤ) (hM : 0 < massSq γ) :
    U p B K k γ φ ≤ (2 : ℝ) ^ (K - 1) *
      (Ures p B ν K k γ φ +
        (p : ℝ) ^ (K * ν) * mixedK p B ν ν 0 ν 1 K k γ φ) := by
  let w : ZMod (p ^ ν) → ℝ := fun ξ => residueWeight p ν γ ξ
  let z : (Fin k → ZMod (p ^ B)) → ZMod (p ^ ν) → ℂ := fun α ξ =>
    normalizedResidueSum p B ν k γ φ α ξ
  have hw : ∀ ξ, 0 ≤ w ξ := fun ξ => residueWeight_nonneg p ν γ ξ
  have hwsum : ∑ ξ, w ξ = 1 := by
    simpa [w] using sum_residueWeight p ν γ hM.ne'
  have hpoint : ∀ α : Fin k → ZMod (p ^ B),
      ‖normalizedResidueSum p B 0 k γ φ α 0‖ ^ (2 * K) ≤
        (2 : ℝ) ^ (K - 1) *
          ((∑ ξ, w ξ * ‖z α ξ‖ ^ (2 * K)) +
            (Fintype.card (ZMod (p ^ ν)) : ℝ) ^ K *
              ∑ ξ, ∑ η, if ξ = η then 0
                else w ξ * w η * ‖z α ξ‖ ^ 2 *
                  ‖z α η‖ ^ (2 * K - 2)) := by
    intro α
    rw [normalizedResidueSum_zero_eq_sum p B ν k γ φ α hM]
    exact norm_sqrtWeighted_sum_conditioned_pow_le_test w (z α) K hK hw hwsum
  let diagonal : (Fin k → ZMod (p ^ B)) → ℝ := fun α =>
    ∑ ξ, w ξ * ‖z α ξ‖ ^ (2 * K)
  let offDiagonal : (Fin k → ZMod (p ^ B)) → ℝ := fun α =>
    ∑ ξ, ∑ η, if ξ = η then 0
      else w ξ * w η * ‖z α ξ‖ ^ 2 * ‖z α η‖ ^ (2 * K - 2)
  have hdiagAvg : padicAverage p B k diagonal = Ures p B ν K k γ φ := by
    rw [show diagonal = fun α => ∑ ξ, w ξ * ‖z α ξ‖ ^ (2 * K) by rfl]
    rw [padicAverage_sum]
    simp_rw [padicAverage_smul]
    rw [Ures, if_neg hM.ne']
    dsimp [w, z, residueWeight]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ξ hξ
    ring
  have hoffAvg : padicAverage p B k offDiagonal =
      mixedK p B ν ν 0 ν 1 K k γ φ := by
    rw [show offDiagonal = fun α =>
      ∑ ξ, ∑ η, if ξ = η then 0
        else w ξ * w η * ‖z α ξ‖ ^ 2 * ‖z α η‖ ^ (2 * K - 2) by rfl]
    rw [padicAverage_sum]
    rw [mixedK, if_neg hM.ne', Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ξ hξ
    rw [padicAverage_sum]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro η hη
    have hξval : ((ξ.val : ℕ) : ZMod (p ^ ν)) = ξ :=
      ZMod.natCast_zmod_val ξ
    have hηval : ((η.val : ℕ) : ZMod (p ^ ν)) = η :=
      ZMod.natCast_zmod_val η
    rw [hξval, hηval]
    by_cases hξη : ξ = η
    · simp [hξη, padicAverage]
    · simp only [hξη, if_false]
      norm_num [triangular]
      rw [show (fun α => w ξ * w η * ‖z α ξ‖ ^ 2 *
          ‖z α η‖ ^ (2 * K - 2)) =
        (fun α => (w ξ * w η) *
          (‖z α ξ‖ ^ 2 * ‖z α η‖ ^ (2 * K - 2))) by
        funext α
        ring]
      rw [padicAverage_smul]
      dsimp [w, z, residueWeight]
      field_simp
  unfold U
  calc
    _ ≤ padicAverage p B k (fun α =>
        (2 : ℝ) ^ (K - 1) *
          (diagonal α + (Fintype.card (ZMod (p ^ ν)) : ℝ) ^ K *
            offDiagonal α)) := by
      apply padicAverage_mono
      intro α
      simpa [diagonal, offDiagonal] using hpoint α
    _ = (2 : ℝ) ^ (K - 1) *
        (padicAverage p B k diagonal +
          (Fintype.card (ZMod (p ^ ν)) : ℝ) ^ K *
            padicAverage p B k offDiagonal) := by
      rw [padicAverage_smul, padicAverage_add, padicAverage_smul]
    _ = _ := by
      rw [hdiagAvg, hoffAvg, ZMod.card]
      congr 3
      rw [Nat.cast_pow]
      rw [← pow_mul]
      congr 1
      ring

end Submission.VMVT.Padic
