import Submission.SmallSevenFull
import Submission.SmallSevenFinite
import Submission.SmallSquarefree
import Submission.SquarefreeLargeOrbit

namespace Submission.SmallSevenSkewPhase

open NumberField
open scoped ZMod

set_option maxHeartbeats 1000000

lemma sum_zmodChar_mul_eq_zero
    {ω : ℂ} (hω : IsPrimitiveRoot ω 7)
    (k : ZMod 7) (hk : k ≠ 0) :
    ∑ r : ZMod 7,
      AddChar.zmodChar 7 hω.pow_eq_one (-(r * k)) = 0 := by
  let χ : AddChar (ZMod 7) ℂ :=
    AddChar.zmodChar 7 hω.pow_eq_one
  let y : ℂ := χ (-k)
  have hkneg : -k ≠ 0 := neg_ne_zero.mpr hk
  have hcop : (-k).val.Coprime 7 := by
    apply Nat.Coprime.symm
    apply (show Nat.Prime 7 by norm_num).coprime_iff_not_dvd.mpr
    intro hdiv
    have hval : (-k).val = 0 :=
      Nat.eq_zero_of_dvd_of_lt hdiv (ZMod.val_lt (-k))
    exact hkneg ((ZMod.val_eq_zero (-k)).mp hval)
  have hy : IsPrimitiveRoot y 7 := by
    dsimp only [y, χ]
    rw [AddChar.zmodChar_apply]
    exact hω.pow_of_coprime (-k).val hcop
  have hchar (r : ZMod 7) :
      χ (-(r * k)) = y ^ r.val := by
    have h := congrArg (fun z : ℂ => z)
      (show χ (-((r.val : ZMod 7) * k)) = y ^ r.val by
        change χ (-((r.val : ZMod 7) * k)) = χ (-k) ^ r.val
        rw [← AddChar.map_nsmul_eq_pow]
        congr 1
        ring)
    simpa only [ZMod.natCast_zmod_val] using h
  calc
    ∑ r : ZMod 7,
        AddChar.zmodChar 7 hω.pow_eq_one (-(r * k)) =
        ∑ r : ZMod 7, y ^ r.val := by
          apply Finset.sum_congr rfl
          intro r _
          exact hchar r
    _ = ∑ j ∈ Finset.range 7, y ^ j :=
      (Cassels.sum_range_eq_sum_zmod (p := 7) fun j => y ^ j).symm
    _ = 0 := hy.geom_sum_eq_zero (by norm_num)

lemma star_periodValue_eq_neg_one_sub
    {ω : ℂ} (hω : IsPrimitiveRoot ω 7)
    (S : Finset (ZMod 7)) (hzero : (0 : ZMod 7) ∉ S)
    (hskew : PeriodEnergy.dilate (-1) S =
      Finset.univ \ insert 0 S)
    (k : ZMod 7) (hk : k ≠ 0) :
    star (PeriodEnergy.periodValue hω S k) =
      -1 - PeriodEnergy.periodValue hω S k := by
  let χ : AddChar (ZMod 7) ℂ :=
    AddChar.zmodChar 7 hω.pow_eq_one
  have hstar :
      star (PeriodEnergy.periodValue hω S k) =
        PeriodEnergy.periodValue hω
          (PeriodEnergy.dilate (-1) S) k := by
    rw [PeriodEnergy.periodValue]
    change (starRingEnd ℂ)
      (∑ r ∈ S, AddChar.zmodChar 7 hω.pow_eq_one (-(r * k))) = _
    rw [map_sum]
    simp_rw [PeriodEnergy.star_zmodChar hω]
    rw [PeriodEnergy.periodValue, PeriodEnergy.dilate,
      Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro r _
      congr 1
      ring
    · intro r _ s _ hrs
      simpa using congrArg Neg.neg hrs
  rw [hstar, hskew]
  have hsubset :
      insert (0 : ZMod 7) S ⊆ Finset.univ :=
    Finset.subset_univ _
  have hsplit :
      (∑ r ∈ Finset.univ \ insert (0 : ZMod 7) S,
          χ (-(r * k))) =
        (∑ r : ZMod 7, χ (-(r * k))) -
          ∑ r ∈ insert (0 : ZMod 7) S, χ (-(r * k)) := by
    have hs := Finset.sum_sdiff hsubset
      (f := fun r : ZMod 7 => χ (-(r * k)))
    linear_combination hs
  have hinsert :
      (∑ r ∈ insert (0 : ZMod 7) S, χ (-(r * k))) =
        1 + PeriodEnergy.periodValue hω S k := by
    rw [Finset.sum_insert hzero]
    simp [PeriodEnergy.periodValue, χ]
  change (∑ r ∈ Finset.univ \ insert (0 : ZMod 7) S,
    χ (-(r * k))) = _
  rw [hsplit, sum_zmodChar_mul_eq_zero hω k hk, hinsert]
  ring

lemma star_periodValue_eq_neg_frequency
    {ω : ℂ} (hω : IsPrimitiveRoot ω 7)
    (S : Finset (ZMod 7)) (k : ZMod 7) :
    star (PeriodEnergy.periodValue hω S k) =
      PeriodEnergy.periodValue hω S (-k) := by
  rw [PeriodEnergy.periodValue]
  change (starRingEnd ℂ)
    (∑ r ∈ S, AddChar.zmodChar 7 hω.pow_eq_one (-(r * k))) = _
  rw [map_sum, PeriodEnergy.periodValue]
  apply Finset.sum_congr rfl
  intro r _
  rw [PeriodEnergy.star_zmodChar hω]
  congr 1
  ring

lemma periodValue_neg_dilate_eq_neg_one_sub
    {ω : ℂ} (hω : IsPrimitiveRoot ω 7)
    (S : Finset (ZMod 7)) (hzero : (0 : ZMod 7) ∉ S)
    (hskew : PeriodEnergy.dilate (-1) S =
      Finset.univ \ insert 0 S)
    (k : ZMod 7) (hk : k ≠ 0) :
    PeriodEnergy.periodValue hω (PeriodEnergy.dilate (-1) S) k =
      -1 - PeriodEnergy.periodValue hω S k := by
  calc
    PeriodEnergy.periodValue hω (PeriodEnergy.dilate (-1) S) k =
        PeriodEnergy.periodValue hω S (-k) := by
          rw [PeriodEnergy.periodValue, PeriodEnergy.dilate,
            Finset.sum_image]
          · rw [PeriodEnergy.periodValue]
            apply Finset.sum_congr rfl
            intro r _
            congr 1
            ring
          · intro r _ s _ hrs
            simpa using congrArg Neg.neg hrs
    _ = star (PeriodEnergy.periodValue hω S k) :=
      (star_periodValue_eq_neg_frequency hω S k).symm
    _ = -1 - PeriodEnergy.periodValue hω S k :=
      star_periodValue_eq_neg_one_sub hω S hzero hskew k hk

lemma neg_dilate_centered_neg
    {ω : ℂ} (hω : IsPrimitiveRoot ω 7)
    (S : Finset (ZMod 7)) (hzero : (0 : ZMod 7) ∉ S)
    (hskew : PeriodEnergy.dilate (-1) S =
      Finset.univ \ insert 0 S)
    (k : ZMod 7) (hk : k ≠ 0) :
    PeriodEnergy.periodValue hω (PeriodEnergy.dilate (-1) S) (-k) +
        (1 : ℂ) / 2 =
      -(PeriodEnergy.periodValue hω
          (PeriodEnergy.dilate (-1) S) k + (1 : ℂ) / 2) := by
  have hstar :=
    star_periodValue_eq_neg_one_sub hω S hzero hskew k hk
  have hfreq :=
    star_periodValue_eq_neg_frequency hω S k
  rw [periodValue_neg_dilate_eq_neg_one_sub hω S hzero hskew (-k)
      (neg_ne_zero.mpr hk),
    periodValue_neg_dilate_eq_neg_one_sub hω S hzero hskew k hk,
    ← hfreq, hstar]
  ring

lemma centered_period_neg
    {ω : ℂ} (hω : IsPrimitiveRoot ω 7)
    (S : Finset (ZMod 7)) (hzero : (0 : ZMod 7) ∉ S)
    (hskew : PeriodEnergy.dilate (-1) S =
      Finset.univ \ insert 0 S)
    (k : ZMod 7) (hk : k ≠ 0) :
    PeriodEnergy.periodValue hω S (-k) + (1 : ℂ) / 2 =
      -(PeriodEnergy.periodValue hω S k + (1 : ℂ) / 2) := by
  rw [← star_periodValue_eq_neg_frequency hω S k,
    star_periodValue_eq_neg_one_sub hω S hzero hskew k hk]
  ring

lemma normSq_add_half_eq_sub_quarter
    {z : ℂ} (hz : star z = -1 - z) :
    Complex.normSq (z + (1 : ℂ) / 2) =
      Complex.normSq z - (1 : ℝ) / 4 := by
  have hre := congrArg Complex.re hz
  simp only [Complex.neg_re, Complex.one_re, Complex.sub_re] at hre
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.div_re, Complex.div_im, Complex.one_re, Complex.one_im]
  norm_num at hre ⊢
  nlinarith

theorem centered_period_sum
    {ω : ℂ} (hω : IsPrimitiveRoot ω 7)
    (S : Finset (ZMod 7)) (hcard : S.card = 3)
    (hzero : (0 : ZMod 7) ∉ S)
    (hskew : PeriodEnergy.dilate (-1) S =
      Finset.univ \ insert 0 S) :
    let T : Finset (ZMod 7) := Finset.univ.erase 0
    let y : ZMod 7 → ℝ := fun q =>
      Complex.normSq
        (PeriodEnergy.periodValue hω S q + (1 : ℂ) / 2)
    (∑ q ∈ T, y q) = (21 : ℝ) / 2 := by
  classical
  let T : Finset (ZMod 7) := Finset.univ.erase 0
  let x : ZMod 7 → ℝ := fun q =>
    Complex.normSq (PeriodEnergy.periodValue hω S q)
  let y : ZMod 7 → ℝ := fun q =>
    Complex.normSq
      (PeriodEnergy.periodValue hω S q + (1 : ℂ) / 2)
  have hTcard : T.card = 6 := by
    decide
  have hxzero : x 0 = 9 := by
    dsimp only [x]
    rw [PeriodEnergy.periodValue_zero, hcard]
    norm_num [Complex.normSq_apply]
  have hxsum : ∑ q ∈ T, x q = 12 := by
    have htotal := PeriodEnergy.sum_periodValue_normSq hω S
    have hsplit := Finset.sum_erase_add
      (s := (Finset.univ : Finset (ZMod 7))) (f := x)
      (Finset.mem_univ (0 : ZMod 7))
    change (∑ q ∈ T, x q) + x 0 = ∑ q : ZMod 7, x q at hsplit
    rw [hxzero] at hsplit
    have htotal' : ∑ q : ZMod 7, x q = 21 := by
      norm_num [hcard] at htotal
      simpa only [x] using htotal
    rw [htotal'] at hsplit
    linarith
  have hyx (q : ZMod 7) (hq : q ∈ T) :
      y q = x q - (1 : ℝ) / 4 := by
    apply normSq_add_half_eq_sub_quarter
    exact star_periodValue_eq_neg_one_sub hω S hzero hskew q
      (Finset.ne_of_mem_erase hq)
  calc
    ∑ q ∈ T, y q =
        ∑ q ∈ T, (x q - (1 : ℝ) / 4) := by
          apply Finset.sum_congr rfl
          exact hyx
    _ = (∑ q ∈ T, x q) -
        ∑ _q ∈ T, ((1 : ℝ) / 4) := by
          rw [Finset.sum_sub_distrib]
    _ = (21 : ℝ) / 2 := by
          rw [hxsum]
          simp [hTcard]
          norm_num [div_eq_mul_inv]

theorem centered_period_sq_sum
    {ω : ℂ} (hω : IsPrimitiveRoot ω 7)
    (S : Finset (ZMod 7)) (hcard : S.card = 3)
    (hzero : (0 : ZMod 7) ∉ S)
    (hskew : PeriodEnergy.dilate (-1) S =
      Finset.univ \ insert 0 S) :
    let T : Finset (ZMod 7) := Finset.univ.erase 0
    let y : ZMod 7 → ℝ := fun q =>
      Complex.normSq
        (PeriodEnergy.periodValue hω S q + (1 : ℂ) / 2)
    (∑ q ∈ T, y q ^ 2) =
      7 * PeriodEnergy.additiveEnergy S - (693 : ℝ) / 8 := by
  classical
  let T : Finset (ZMod 7) := Finset.univ.erase 0
  let x : ZMod 7 → ℝ := fun q =>
    Complex.normSq (PeriodEnergy.periodValue hω S q)
  let y : ZMod 7 → ℝ := fun q =>
    Complex.normSq
      (PeriodEnergy.periodValue hω S q + (1 : ℂ) / 2)
  have hTcard : T.card = 6 := by
    decide
  have hxzero : x 0 = 9 := by
    dsimp only [x]
    rw [PeriodEnergy.periodValue_zero, hcard]
    norm_num [Complex.normSq_apply]
  have hxsum : ∑ q ∈ T, x q = 12 := by
    have htotal := PeriodEnergy.sum_periodValue_normSq hω S
    have hsplit := Finset.sum_erase_add
      (s := (Finset.univ : Finset (ZMod 7))) (f := x)
      (Finset.mem_univ (0 : ZMod 7))
    change (∑ q ∈ T, x q) + x 0 = ∑ q : ZMod 7, x q at hsplit
    rw [hxzero] at hsplit
    have htotal' : ∑ q : ZMod 7, x q = 21 := by
      norm_num [hcard] at htotal
      simpa only [x] using htotal
    rw [htotal'] at hsplit
    linarith
  have hxsqsum :
      ∑ q ∈ T, x q ^ 2 =
        7 * PeriodEnergy.additiveEnergy S - 81 := by
    have htotal := PeriodEnergy.sum_periodValue_normSq_sq hω S
    have hsplit := Finset.sum_erase_add
      (s := (Finset.univ : Finset (ZMod 7))) (f := fun q => x q ^ 2)
      (Finset.mem_univ (0 : ZMod 7))
    change (∑ q ∈ T, x q ^ 2) + x 0 ^ 2 =
      ∑ q : ZMod 7, x q ^ 2 at hsplit
    rw [hxzero] at hsplit
    have htotal' :
        ∑ q : ZMod 7, x q ^ 2 =
          7 * PeriodEnergy.additiveEnergy S := by
      norm_num at htotal
      simpa only [x] using htotal
    rw [htotal'] at hsplit
    nlinarith
  have hyx (q : ZMod 7) (hq : q ∈ T) :
      y q = x q - (1 : ℝ) / 4 := by
    apply normSq_add_half_eq_sub_quarter
    exact star_periodValue_eq_neg_one_sub hω S hzero hskew q
      (Finset.ne_of_mem_erase hq)
  calc
    ∑ q ∈ T, y q ^ 2 =
        ∑ q ∈ T,
          (x q ^ 2 - (1 : ℝ) / 2 * x q + (1 : ℝ) / 16) := by
            apply Finset.sum_congr rfl
            intro q hq
            rw [hyx q hq]
            ring
    _ = (∑ q ∈ T, x q ^ 2) -
          (1 : ℝ) / 2 * (∑ q ∈ T, x q) +
            (1 : ℝ) / 16 * T.card := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
            Finset.sum_const, nsmul_eq_mul]
          rw [Finset.mul_sum]
          ring
    _ = 7 * PeriodEnergy.additiveEnergy S -
        (693 : ℝ) / 8 := by
          rw [hxsqsum, hxsum, hTcard]
          norm_num [div_eq_mul_inv]
          ring

lemma residue_period_quadratic
    {ω : ℂ} (hω : IsPrimitiveRoot ω 7)
    (k : ZMod 7) (hk : k ≠ 0) :
    let P := PeriodEnergy.periodValue hω {1, 2, 4} k
    P ^ 2 + P + 2 = 0 := by
  let χ : AddChar (ZMod 7) ℂ :=
    AddChar.zmodChar 7 hω.pow_eq_one
  let y : ℂ := χ (-k)
  have hkneg : -k ≠ 0 := neg_ne_zero.mpr hk
  have hcop : (-k).val.Coprime 7 := by
    apply Nat.Coprime.symm
    apply (show Nat.Prime 7 by norm_num).coprime_iff_not_dvd.mpr
    intro hdiv
    have hval : (-k).val = 0 :=
      Nat.eq_zero_of_dvd_of_lt hdiv (ZMod.val_lt (-k))
    exact hkneg ((ZMod.val_eq_zero (-k)).mp hval)
  have hy : IsPrimitiveRoot y 7 := by
    dsimp only [y, χ]
    rw [AddChar.zmodChar_apply]
    exact hω.pow_of_coprime (-k).val hcop
  have hsum :
      1 + y + y ^ 2 + y ^ 3 + y ^ 4 + y ^ 5 + y ^ 6 = 0 := by
    simpa [Finset.sum_range_succ] using
      hy.geom_sum_eq_zero (by norm_num : 1 < 7)
  have hP :
      PeriodEnergy.periodValue hω {1, 2, 4} k =
        y + y ^ 2 + y ^ 4 := by
    change (∑ r ∈ ({1, 2, 4} : Finset (ZMod 7)),
      χ (-(r * k))) = y + y ^ 2 + y ^ 4
    have hchar (j : ℕ) :
        χ (-(j * k)) = y ^ j := by
      change χ (-((j : ZMod 7) * k)) = χ (-k) ^ j
      rw [← AddChar.map_nsmul_eq_pow]
      congr 1
      ring
    rw [Finset.sum_insert
        (by decide : (1 : ZMod 7) ∉ ({2, 4} : Finset (ZMod 7))),
      Finset.sum_insert
        (by decide : (2 : ZMod 7) ∉ ({4} : Finset (ZMod 7))),
      Finset.sum_singleton]
    have h1 : χ (-((1 : ZMod 7) * k)) = y := by
      simpa using hchar 1
    have h2 : χ (-((2 : ZMod 7) * k)) = y ^ 2 := by
      simpa using hchar 2
    have h4 : χ (-((4 : ZMod 7) * k)) = y ^ 4 := by
      simpa using hchar 4
    rw [h1, h2, h4]
    ring
  dsimp only
  rw [hP]
  have hyseven : y ^ 7 = 1 := hy.pow_eq_one
  linear_combination 2 * hsum + y * hyseven

lemma period_quadratic_of_skew_three_energy_fifteen
    {ω : ℂ} (hω : IsPrimitiveRoot ω 7)
    (S : Finset (ZMod 7)) (hcard : S.card = 3)
    (hzero : (0 : ZMod 7) ∉ S)
    (hskew : PeriodEnergy.dilate (-1) S =
      Finset.univ \ insert 0 S)
    (henergy : PeriodEnergy.additiveEnergy S = 15)
    (k : ZMod 7) (hk : k ≠ 0) :
    let P := PeriodEnergy.periodValue hω S k
    P ^ 2 + P + 2 = 0 := by
  letI : NeZero 7 := ⟨by norm_num⟩
  letI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  obtain ⟨q, hq, hS⟩ :=
    SmallSevenFinite.skew_three_energy_fifteen_dilate_residues
      S hcard hzero hskew henergy
  have hqk : q * k ≠ 0 := mul_ne_zero hq hk
  have hperiod :
      PeriodEnergy.periodValue hω S k =
        PeriodEnergy.periodValue hω {1, 2, 4} (q * k) := by
    rw [hS]
    unfold PeriodEnergy.periodValue PeriodEnergy.dilate
    rw [Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro r _
      congr 1
      ring
    · intro r _ s _ hrs
      exact mul_left_cancel₀ hq hrs
  dsimp only
  rw [hperiod]
  exact residue_period_quadratic hω (q * k) hqk

theorem squarefreeWeight_sum_quadratic_of_skew_three_energy_fifteen
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (m : ℕ) [NeZero m] [Fact (Nat.Prime 7)]
    [IsCyclotomicExtension {7 * m} ℚ K]
    (hpm : Nat.Coprime 7 m)
    (S : Finset (ZMod 7)) (hcard : S.card = 3)
    (hzero : (0 : ZMod 7) ∉ S)
    (hskew : PeriodEnergy.dilate (-1) S =
      Finset.univ \ insert 0 S)
    (henergy : PeriodEnergy.additiveEnergy S = 15) :
    let P : K :=
      ∑ r ∈ S, Cassels.squarefreeWeight (K := K) 7 m r
    P ^ 2 + P + 2 = 0 := by
  let P : K :=
    ∑ r ∈ S, Cassels.squarefreeWeight (K := K) 7 m r
  let ι : K →+* ℂ :=
    Classical.choice (inferInstance : Nonempty (K →+* ℂ))
  let e : ZMod 7 := Cassels.excludedPhase 7 m
  let k : ZMod 7 := -e
  have hk : k ≠ 0 :=
    neg_ne_zero.mpr (Cassels.excludedPhase_ne_zero 7 m hpm)
  have hmap :
      ι P =
        PeriodEnergy.periodValue
          (Cassels.phaseRoot_isPrimitive 7 m ι) S k := by
    dsimp only [P]
    rw [map_sum, PeriodEnergy.periodValue]
    apply Finset.sum_congr rfl
    intro r _
    simp only [Cassels.squarefreeWeight,
      PeriodOrbit.embedding_algebraicPhaseChar]
    congr 1
    dsimp only [k, e]
    ring
  have hcomplex :=
    period_quadratic_of_skew_three_energy_fifteen
      (Cassels.phaseRoot_isPrimitive 7 m ι)
      S hcard hzero hskew henergy k hk
  apply ι.injective
  simp only [map_add, map_pow, map_ofNat, map_zero]
  rw [hmap]
  exact hcomplex

theorem constant_isOfFinOrder_of_skew_three_phase_bounds
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (m : ℕ) [NeZero m] [Fact (Nat.Prime 7)]
    [IsCyclotomicExtension {7 * m} ℚ K]
    {e d : K}
    (he_int : IsIntegral ℤ e) (he_ne : e ≠ 0)
    (hd_root : IsOfFinOrder d)
    (S : Finset (ZMod 7)) (hcard : S.card = 3)
    (hzero : (0 : ZMod 7) ∉ S)
    (hskew : PeriodEnergy.dilate (-1) S =
      Finset.univ \ insert 0 S)
    (hstar_d : ∀ φ : K →+* ℂ, star (φ d) = -(φ d))
    (hphase : ∀ (φ : K →+* ℂ) (q : ZMod 7), q ≠ 0 →
      let hω := Cassels.phaseRoot_isPrimitive 7 m φ
      let A := φ e + φ d * PeriodEnergy.periodValue hω S q
      A.im = 0 ∧ ‖A‖ < (76 : ℝ) / 33) :
    IsOfFinOrder e := by
  have hembedding (φ : K →+* ℂ) :
      Complex.normSq (φ e) < (3 : ℝ) / 2 := by
    let ω : ℂ := Cassels.phaseRoot 7 m φ
    have hω : IsPrimitiveRoot ω 7 :=
      Cassels.phaseRoot_isPrimitive 7 m φ
    let T : Finset (ZMod 7) := Finset.univ.erase 0
    let y : ZMod 7 → ℝ := fun q =>
      Complex.normSq
        (PeriodEnergy.periodValue hω S q + (1 : ℂ) / 2)
    have hTcard : T.card = 6 := by
      dsimp only [T]
      rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : ZMod 7)),
        Finset.card_univ]
      norm_num
    have hmom :
        (∑ q ∈ T, y q) = (21 : ℝ) / 2 := by
      simpa only [T, y] using
        centered_period_sum hω S hcard hzero hskew
    have hTnonempty : T.Nonempty := by
      refine ⟨1, ?_⟩
      simp only [T, Finset.mem_erase, Finset.mem_univ, and_true]
      norm_num
    have hexists : ∃ q ∈ T, (7 : ℝ) / 4 ≤ y q := by
      by_contra hno
      have hlt : ∀ q ∈ T, y q < (7 : ℝ) / 4 := by
        intro q hq
        exact lt_of_not_ge fun hge => hno ⟨q, hq, hge⟩
      have hsumlt :
          (∑ q ∈ T, y q) <
            ∑ _q ∈ T, ((7 : ℝ) / 4) :=
        Finset.sum_lt_sum_of_nonempty hTnonempty hlt
      rw [hmom] at hsumlt
      simp only [Finset.sum_const, nsmul_eq_mul, hTcard] at hsumlt
      norm_num at hsumlt
    obtain ⟨q, hqT, hyq⟩ := hexists
    have hq : q ≠ 0 := Finset.ne_of_mem_erase hqT
    let P : ℂ := PeriodEnergy.periodValue hω S q
    let u : ℂ := φ e - φ d / 2
    let t : ℂ := φ d * (P + (1 : ℂ) / 2)
    let A : ℂ := φ e + φ d * P
    let B : ℂ :=
      φ e + φ d * PeriodEnergy.periodValue hω S (-q)
    have hcenter_neg :
        PeriodEnergy.periodValue hω S (-q) + (1 : ℂ) / 2 =
          -(P + (1 : ℂ) / 2) := by
      simpa only [P] using centered_period_neg hω S hzero hskew q hq
    have hAu : A = u + t := by
      dsimp only [A, u, t]
      ring
    have hBu : B = u - t := by
      dsimp only [B, u, t]
      rw [show PeriodEnergy.periodValue hω S (-q) =
          -(P + (1 : ℂ) / 2) - (1 : ℂ) / 2 by
        linear_combination hcenter_neg]
      ring
    have hA := hphase φ q hq
    have hB := hphase φ (-q) (neg_ne_zero.mpr hq)
    change A.im = 0 ∧ ‖A‖ < (76 : ℝ) / 33 at hA
    change B.im = 0 ∧ ‖B‖ < (76 : ℝ) / 33 at hB
    have huim : u.im = 0 := by
      rw [hAu, Complex.add_im] at hA
      rw [hBu, Complex.sub_im] at hB
      linarith [hA.1, hB.1]
    have htim : t.im = 0 := by
      rw [hAu, Complex.add_im] at hA
      rw [hBu, Complex.sub_im] at hB
      linarith [hA.1, hB.1]
    have hnorm_d : ‖φ d‖ = 1 := by
      obtain ⟨k, hk, hpow⟩ :=
        isOfFinOrder_iff_pow_eq_one.mp hd_root
      apply Complex.norm_eq_one_of_pow_eq_one _ hk.ne'
      rw [← map_pow, hpow, map_one]
    have hnormSq_d : Complex.normSq (φ d) = 1 := by
      rw [Complex.normSq_eq_norm_sq, hnorm_d]
      norm_num
    have htnorm :
        Complex.normSq t = y q := by
      dsimp only [t, y]
      rw [Complex.normSq_mul, hnormSq_d, one_mul]
    have htsq : (7 : ℝ) / 4 ≤ t.re ^ 2 := by
      rw [← htnorm, Complex.normSq_apply, htim] at hyq
      norm_num at hyq
      simpa only [pow_two] using hyq
    have hAabs : |u.re + t.re| < (76 : ℝ) / 33 := by
      have heq : u + t = (((u.re + t.re : ℝ) : ℝ) : ℂ) := by
        apply Complex.ext
        · simp
        · simp [huim, htim]
      rw [hAu, heq, Complex.norm_real, Real.norm_eq_abs] at hA
      exact hA.2
    have hBabs : |u.re - t.re| < (76 : ℝ) / 33 := by
      have heq : u - t = (((u.re - t.re : ℝ) : ℝ) : ℂ) := by
        apply Complex.ext
        · simp
        · simp [huim, htim]
      rw [hBu, heq, Complex.norm_real, Real.norm_eq_abs] at hB
      exact hB.2
    have habssum :
        |u.re| + |t.re| < (76 : ℝ) / 33 := by
      by_cases hu : 0 ≤ u.re
      · by_cases ht : 0 ≤ t.re
        · rw [abs_of_nonneg hu, abs_of_nonneg ht]
          rw [abs_of_nonneg (add_nonneg hu ht)] at hAabs
          exact hAabs
        · push Not at ht
          rw [abs_of_nonneg hu, abs_of_neg ht]
          have hsub : 0 ≤ u.re - t.re := by linarith
          rw [abs_of_nonneg hsub] at hBabs
          linarith
      · push Not at hu
        by_cases ht : 0 ≤ t.re
        · rw [abs_of_neg hu, abs_of_nonneg ht]
          rw [abs_of_nonpos (sub_nonpos.mpr (le_trans
            (le_of_lt hu) ht))] at hBabs
          linarith
        · push Not at ht
          rw [abs_of_neg hu, abs_of_neg ht]
          rw [abs_of_neg (add_neg hu ht)] at hAabs
          linarith
    have ht_abs_lower : (13 : ℝ) / 10 < |t.re| := by
      nlinarith [sq_abs t.re, abs_nonneg t.re]
    have hu_abs : |u.re| < (331 : ℝ) / 330 := by
      nlinarith
    have hdre : (φ d).re = 0 := by
      have h := congrArg Complex.re (hstar_d φ)
      simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at h
      linarith
    have hdim_sq : (φ d).im ^ 2 = 1 := by
      rw [Complex.normSq_apply, hdre] at hnormSq_d
      norm_num at hnormSq_d
      nlinarith
    have heq : φ e = u + φ d / 2 := by
      dsimp only [u]
      ring
    rw [heq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.div_re,
      Complex.div_im, hdre, huim]
    norm_num
    nlinarith [sq_abs u.re, abs_nonneg u.re]
  have he_house_sq : house e ^ 2 < (3 : ℝ) / 2 := by
    obtain ⟨φ, -, hφ⟩ := Finset.exists_mem_eq_sup'
      (Finset.univ_nonempty :
        (Finset.univ : Finset (K →+* ℂ)).Nonempty)
      (fun σ : K →+* ℂ => ‖σ e‖₊)
    have hhouse : house e = ‖φ e‖ := by
      rw [NumberField.house_eq_sup', hφ]
      rfl
    rw [hhouse]
    simpa only [Complex.normSq_eq_norm_sq] using hembedding φ
  exact Cassels.isOfFinOrder_of_house_sq_lt_three_halves
    (7 * m) he_int he_ne he_house_sq

theorem no_skew_three_energy_nineteen_phase_bounds
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (m : ℕ) [NeZero m] [Fact (Nat.Prime 7)]
    [IsCyclotomicExtension {7 * m} ℚ K]
    {e d : K}
    (he_int : IsIntegral ℤ e) (he_ne : e ≠ 0)
    (hd_root : IsOfFinOrder d)
    (S : Finset (ZMod 7)) (hcard : S.card = 3)
    (hzero : (0 : ZMod 7) ∉ S)
    (hskew : PeriodEnergy.dilate (-1) S =
      Finset.univ \ insert 0 S)
    (henergy : PeriodEnergy.additiveEnergy S = 19)
    (hstar_e : ∀ φ : K →+* ℂ, star (φ e) = φ (e - d))
    (hstar_d : ∀ φ : K →+* ℂ, star (φ d) = -(φ d))
    (hphase : ∀ (φ : K →+* ℂ) (q : ZMod 7), q ≠ 0 →
      let hω := Cassels.phaseRoot_isPrimitive 7 m φ
      let A := φ e + φ d * PeriodEnergy.periodValue hω S q
      A.im = 0 ∧ ‖A‖ < (76 : ℝ) / 33) :
    False := by
  have he_root : IsOfFinOrder e :=
    constant_isOfFinOrder_of_skew_three_phase_bounds
      m he_int he_ne hd_root S hcard hzero hskew hstar_d hphase
  let φ : K →+* ℂ :=
    Classical.choice (inferInstance : Nonempty (K →+* ℂ))
  let hω : IsPrimitiveRoot (Cassels.phaseRoot 7 m φ) 7 :=
    Cassels.phaseRoot_isPrimitive 7 m φ
  let T : Finset (ZMod 7) := Finset.univ.erase 0
  let y : ZMod 7 → ℝ := fun q =>
    Complex.normSq
      (PeriodEnergy.periodValue hω S q + (1 : ℂ) / 2)
  have hTnonempty : T.Nonempty := by
    refine ⟨1, ?_⟩
    simp only [T, Finset.mem_erase, Finset.mem_univ, and_true]
    norm_num
  have hysum : (∑ q ∈ T, y q) = (21 : ℝ) / 2 := by
    simpa only [T, y] using
      centered_period_sum hω S hcard hzero hskew
  have hysq :
      (∑ q ∈ T, y q ^ 2) = (371 : ℝ) / 8 := by
    have h :=
      centered_period_sq_sum hω S hcard hzero hskew
    have h' :
        (∑ q ∈ T, y q ^ 2) =
          7 * PeriodEnergy.additiveEnergy S - (693 : ℝ) / 8 := by
      simpa only [T, y] using h
    rw [henergy] at h'
    norm_num at h' ⊢
    exact h'
  have hexists : ∃ q ∈ T, (4 : ℝ) ≤ y q := by
    by_contra hno
    have hlt (q : ZMod 7) (hq : q ∈ T) : y q < 4 := by
      exact lt_of_not_ge fun hge => hno ⟨q, hq, hge⟩
    have hsq_le :
        (∑ q ∈ T, y q ^ 2) ≤
          ∑ q ∈ T, 4 * y q := by
      apply Finset.sum_le_sum
      intro q hq
      have hy_nonneg : 0 ≤ y q := by
        exact Complex.normSq_nonneg _
      have hprod : 0 ≤ y q * (4 - y q) :=
        mul_nonneg hy_nonneg (sub_nonneg.mpr (le_of_lt (hlt q hq)))
      nlinarith
    rw [hysq, ← Finset.mul_sum, hysum] at hsq_le
    norm_num at hsq_le
  obtain ⟨q, hqT, hyq⟩ := hexists
  have hq : q ≠ 0 := Finset.ne_of_mem_erase hqT
  let P : ℂ := PeriodEnergy.periodValue hω S q
  let u : ℂ := φ e - φ d / 2
  let t : ℂ := φ d * (P + (1 : ℂ) / 2)
  let A : ℂ := φ e + φ d * P
  let B : ℂ :=
    φ e + φ d * PeriodEnergy.periodValue hω S (-q)
  have hcenter_neg :
      PeriodEnergy.periodValue hω S (-q) + (1 : ℂ) / 2 =
        -(P + (1 : ℂ) / 2) := by
    simpa only [P] using centered_period_neg hω S hzero hskew q hq
  have hAu : A = u + t := by
    dsimp only [A, u, t]
    ring
  have hBu : B = u - t := by
    dsimp only [B, u, t]
    rw [show PeriodEnergy.periodValue hω S (-q) =
        -(P + (1 : ℂ) / 2) - (1 : ℂ) / 2 by
      linear_combination hcenter_neg]
    ring
  have hA := hphase φ q hq
  have hB := hphase φ (-q) (neg_ne_zero.mpr hq)
  change A.im = 0 ∧ ‖A‖ < (76 : ℝ) / 33 at hA
  change B.im = 0 ∧ ‖B‖ < (76 : ℝ) / 33 at hB
  have huim : u.im = 0 := by
    rw [hAu, Complex.add_im] at hA
    rw [hBu, Complex.sub_im] at hB
    linarith [hA.1, hB.1]
  have htim : t.im = 0 := by
    rw [hAu, Complex.add_im] at hA
    rw [hBu, Complex.sub_im] at hB
    linarith [hA.1, hB.1]
  have hroot_normSq (x : K) (hx : IsOfFinOrder x) :
      Complex.normSq (φ x) = 1 := by
    obtain ⟨k, hk, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hx
    have hnorm : ‖φ x‖ = 1 := by
      apply Complex.norm_eq_one_of_pow_eq_one _ hk.ne'
      rw [← map_pow, hpow, map_one]
    rw [Complex.normSq_eq_norm_sq, hnorm]
    norm_num
  have hnormSq_d : Complex.normSq (φ d) = 1 :=
    hroot_normSq d hd_root
  have hnormSq_e : Complex.normSq (φ e) = 1 :=
    hroot_normSq e he_root
  have hdre : (φ d).re = 0 := by
    have h := congrArg Complex.re (hstar_d φ)
    simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at h
    linarith
  have hdim_sq : (φ d).im ^ 2 = 1 := by
    rw [Complex.normSq_apply, hdre] at hnormSq_d
    norm_num at hnormSq_d
    nlinarith
  have heim : (φ e).im = (φ d).im / 2 := by
    have h := congrArg Complex.im (hstar_e φ)
    simp only [Complex.star_def, Complex.conj_im, Complex.sub_im,
      map_sub] at h
    linarith
  have hure : u.re = (φ e).re := by
    dsimp only [u]
    rw [Complex.sub_re, Complex.div_re, hdre]
    norm_num [Complex.normSq_apply]
  have hu_sq : u.re ^ 2 = (3 : ℝ) / 4 := by
    rw [Complex.normSq_apply] at hnormSq_e
    rw [hure]
    rw [heim] at hnormSq_e
    nlinarith [hdim_sq]
  have hu_abs_lower : (4 : ℝ) / 5 < |u.re| := by
    nlinarith [sq_abs u.re, abs_nonneg u.re]
  have htnorm : Complex.normSq t = y q := by
    dsimp only [t, y]
    rw [Complex.normSq_mul, hnormSq_d, one_mul]
  have ht_sq : (4 : ℝ) ≤ t.re ^ 2 := by
    rw [← htnorm, Complex.normSq_apply, htim] at hyq
    norm_num at hyq
    simpa only [pow_two] using hyq
  have ht_abs_lower : (2 : ℝ) ≤ |t.re| := by
    nlinarith [sq_abs t.re, abs_nonneg t.re]
  have hAabs : |u.re + t.re| < (76 : ℝ) / 33 := by
    have heq : u + t = (((u.re + t.re : ℝ) : ℝ) : ℂ) := by
      apply Complex.ext
      · simp
      · simp [huim, htim]
    rw [hAu, heq, Complex.norm_real, Real.norm_eq_abs] at hA
    exact hA.2
  have hBabs : |u.re - t.re| < (76 : ℝ) / 33 := by
    have heq : u - t = (((u.re - t.re : ℝ) : ℝ) : ℂ) := by
      apply Complex.ext
      · simp
      · simp [huim, htim]
    rw [hBu, heq, Complex.norm_real, Real.norm_eq_abs] at hB
    exact hB.2
  have habssum :
      |u.re| + |t.re| < (76 : ℝ) / 33 := by
    by_cases hu : 0 ≤ u.re
    · by_cases ht : 0 ≤ t.re
      · rw [abs_of_nonneg hu, abs_of_nonneg ht]
        rw [abs_of_nonneg (add_nonneg hu ht)] at hAabs
        exact hAabs
      · push Not at ht
        rw [abs_of_nonneg hu, abs_of_neg ht]
        have hsub : 0 ≤ u.re - t.re := by linarith
        rw [abs_of_nonneg hsub] at hBabs
        linarith
    · push Not at hu
      by_cases ht : 0 ≤ t.re
      · rw [abs_of_neg hu, abs_of_nonneg ht]
        rw [abs_of_nonpos (sub_nonpos.mpr (le_trans
          (le_of_lt hu) ht))] at hBabs
        linarith
      · push Not at ht
        rw [abs_of_neg hu, abs_of_neg ht]
        rw [abs_of_neg (add_neg hu ht)] at hAabs
        linarith
  nlinarith

lemma quartic_five_one_of_skew_period
    {F : Type*} [Field F] {β e d P : F}
    (hβ : β = e + d * P)
    (hd : d ^ 2 = -1)
    (he : e * (e - d) = 1)
    (hP : P ^ 2 + P + 2 = 0) :
    β ^ 4 - 5 * β ^ 2 + 1 = 0 := by
  let a : F := e * d
  have he2 : e ^ 2 = 1 + a := by
    dsimp only [a]
    linear_combination he
  have ha2 : a ^ 2 = -a - 1 := by
    dsimp only [a]
    rw [mul_pow, hd, he2]
    ring
  have hP2 : P ^ 2 = -P - 2 := by
    linear_combination hP
  have hβ2 : β ^ 2 = 3 + a + P + 2 * a * P := by
    rw [hβ]
    calc
      (e + d * P) ^ 2 =
          e ^ 2 + 2 * (e * d) * P + d ^ 2 * P ^ 2 := by ring
      _ = 3 + a + P + 2 * a * P := by
        rw [he2, hd, hP2]
        dsimp only [a]
        ring
  calc
    β ^ 4 - 5 * β ^ 2 + 1 =
        -5 + a ^ 2 + P ^ 2 + 4 * a ^ 2 * P ^ 2 +
          a + P + 4 * a * P + 4 * a ^ 2 * P +
            4 * a * P ^ 2 := by rw [show β ^ 4 = (β ^ 2) ^ 2 by ring, hβ2]; ring
    _ = 0 := by rw [ha2, hP2]; ring

theorem no_five_distinct_images_of_quartic_five_one
    {K : Type*} [Field K] [Algebra ℚ K] {β : K}
    (hquartic : β ^ 4 - 5 * β ^ 2 + 1 = 0)
    (g a b c : K ≃ₐ[ℚ] K)
    (hg : g β ≠ β) (ha : a β ≠ β) (hag : a β ≠ g β)
    (hb : b β ≠ β) (hbg : b β ≠ g β) (hba : b β ≠ a β)
    (hc : c β ≠ β) (hcg : c β ≠ g β)
    (hca : c β ≠ a β) (hcb : c β ≠ b β) : False := by
  classical
  let Q : Polynomial K := Polynomial.X ^ 4 -
    Polynomial.C 5 * Polynomial.X ^ 2 + Polynomial.C 1
  let U : Finset K := {β, g β, a β, b β, c β}
  have hUcard : U.card = 5 := by
    dsimp [U]
    simp [Ne.symm hg, Ne.symm ha, Ne.symm hag, Ne.symm hb, Ne.symm hbg,
      Ne.symm hba, Ne.symm hc, Ne.symm hcg, Ne.symm hca, Ne.symm hcb]
  have hdegree : Q.natDegree = 4 := by
    dsimp only [Q]
    compute_degree <;> norm_num
  have hQne : Q ≠ 0 := by
    intro hzero
    rw [hzero] at hdegree
    norm_num at hdegree
  have hroot (u : K ≃ₐ[ℚ] K) : Q.IsRoot (u β) := by
    have hu := congrArg u hquartic
    rw [Polynomial.IsRoot]
    simpa only [Q, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C, Polynomial.eval_one, Polynomial.eval_ofNat,
      map_sub, map_add, map_mul, map_pow, map_ofNat, map_one, map_zero] using hu
  have hsubset : U.val ⊆ Q.roots := by
    intro x hx
    change x ∈ U at hx
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at hx
    apply (Polynomial.mem_roots hQne).2
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · simpa using hroot (1 : K ≃ₐ[ℚ] K)
    · exact hroot g
    · exact hroot a
    · exact hroot b
    · exact hroot c
  have hcard := Polynomial.card_le_degree_of_subset_roots hsubset
  rw [hUcard, hdegree] at hcard
  omega

theorem no_five_images_of_skew_three_energy_fifteen_of_formula
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (m : ℕ) [NeZero m] [Fact (Nat.Prime 7)]
    [IsCyclotomicExtension {7 * m} ℚ K]
    (hpm : Nat.Coprime 7 m) {β e d : K}
    (S : Finset (ZMod 7)) (hcard : S.card = 3)
    (hzero : (0 : ZMod 7) ∉ S)
    (hskew : PeriodEnergy.dilate (-1) S =
      Finset.univ \ insert 0 S)
    (henergy : PeriodEnergy.additiveEnergy S = 15)
    (he_int : IsIntegral ℤ e) (he_ne : e ≠ 0)
    (hd_root : IsOfFinOrder d)
    (hstar_e : ∀ φ : K →+* ℂ, star (φ e) = φ (e - d))
    (hstar_d : ∀ φ : K →+* ℂ, star (φ d) = -(φ d))
    (hformula :
      β = e + d *
        (∑ r ∈ S, Cassels.squarefreeWeight (K := K) 7 m r))
    (hphase : ∀ (φ : K →+* ℂ) (q : ZMod 7), q ≠ 0 →
      let hω := Cassels.phaseRoot_isPrimitive 7 m φ
      let A := φ e + φ d * PeriodEnergy.periodValue hω S q
      A.im = 0 ∧ ‖A‖ < (76 : ℝ) / 33)
    (g a b c : K ≃ₐ[ℚ] K)
    (hg : g β ≠ β) (ha : a β ≠ β) (hag : a β ≠ g β)
    (hb : b β ≠ β) (hbg : b β ≠ g β) (hba : b β ≠ a β)
    (hc : c β ≠ β) (hcg : c β ≠ g β)
    (hca : c β ≠ a β) (hcb : c β ≠ b β) : False := by
  let P : K :=
    ∑ r ∈ S, Cassels.squarefreeWeight (K := K) 7 m r
  have he_root : IsOfFinOrder e :=
    constant_isOfFinOrder_of_skew_three_phase_bounds
      m he_int he_ne hd_root S hcard hzero hskew hstar_d hphase
  let φ : K →+* ℂ :=
    Classical.choice (inferInstance : Nonempty (K →+* ℂ))
  have hroot_normSq (x : K) (hx : IsOfFinOrder x) :
      Complex.normSq (φ x) = 1 := by
    obtain ⟨k, hk, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hx
    have hnorm : ‖φ x‖ = 1 := by
      apply Complex.norm_eq_one_of_pow_eq_one _ hk.ne'
      rw [← map_pow, hpow, map_one]
    rw [Complex.normSq_eq_norm_sq, hnorm]
    norm_num
  have hd_sq : d ^ 2 = -1 := by
    have hc : star (φ d) * φ d = 1 := by
      have hc' :
          ((Complex.normSq (φ d) : ℝ) : ℂ) =
            star (φ d) * φ d :=
        Complex.normSq_eq_conj_mul_self
      rw [hroot_normSq d hd_root] at hc'
      norm_num at hc'
      exact hc'.symm
    rw [hstar_d φ] at hc
    apply φ.injective
    simp only [map_pow, map_neg, map_one]
    linear_combination -hc
  have he_mul : e * (e - d) = 1 := by
    have hc : star (φ e) * φ e = 1 := by
      have hc' :
          ((Complex.normSq (φ e) : ℝ) : ℂ) =
            star (φ e) * φ e :=
        Complex.normSq_eq_conj_mul_self
      rw [hroot_normSq e he_root] at hc'
      norm_num at hc'
      exact hc'.symm
    rw [hstar_e φ] at hc
    simp only [map_sub] at hc
    apply φ.injective
    simp only [map_mul, map_sub, map_one]
    linear_combination hc
  have hP : P ^ 2 + P + 2 = 0 := by
    simpa only [P] using
      squarefreeWeight_sum_quadratic_of_skew_three_energy_fifteen
        m hpm S hcard hzero hskew henergy
  have hquartic : β ^ 4 - 5 * β ^ 2 + 1 = 0 :=
    quartic_five_one_of_skew_period
      (by simpa only [P] using hformula) hd_sq he_mul hP
  exact no_five_distinct_images_of_quartic_five_one
    hquartic g a b c hg ha hag hb hbg hba hc hcg hca hcb

theorem skew_three_coefficient_phase_data
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (m : ℕ) [NeZero m] [Fact (Nat.Prime 7)]
    [IsCyclotomicExtension {7 * m} ℚ K]
    (hpm : Nat.Coprime 7 m) {β : K} (f : Polynomial ℤ)
    (hβ : ∑ t ∈ Finset.range 7,
        IsCyclotomicExtension.zeta (7 * m) ℚ K ^ t *
          (CyclotomicRepresentation.residuePart 7 t f).eval₂
            (algebraMap ℤ K)
            (IsCyclotomicExtension.zeta (7 * m) ℚ K ^ 7) = β)
    (hβ_real : β ∈ NumberField.maximalRealSubfield K)
    (hβ_upper : house β < (76 : ℝ) / 33)
    (r : ZMod 7) (S : Finset (ZMod 7)) (hcard : S.card = 3)
    (hzero : (0 : ZMod 7) ∉ S)
    (hskew : PeriodEnergy.dilate (-1) S =
      Finset.univ \ insert 0 S)
    (hcoeffS : ∀ s ∈ S,
      Cassels.squarefreeCoeff (K := K) 7 m f s =
        Cassels.squarefreeCoeff (K := K) 7 m f r) :
    let coeff : ZMod 7 → K :=
      Cassels.squarefreeCoeff (K := K) 7 m f
    let e : K := coeff 0 - coeff (-r)
    let d : K := coeff r - coeff (-r)
    (∀ φ : K →+* ℂ, star (φ d) = -(φ d)) ∧
      ∀ (φ : K →+* ℂ) (q : ZMod 7), q ≠ 0 →
        let hω := Cassels.phaseRoot_isPrimitive 7 m φ
        let A := φ e + φ d * PeriodEnergy.periodValue hω S q
        A.im = 0 ∧ ‖A‖ < (76 : ℝ) / 33 := by
  classical
  let N : Finset (ZMod 7) := PeriodEnergy.dilate (-1) S
  let coeff : ZMod 7 → K :=
    Cassels.squarefreeCoeff (K := K) 7 m f
  let diff : ZMod 7 → K := fun x => coeff x - coeff 0
  let e : K := coeff 0 - coeff (-r)
  let d : K := coeff r - coeff (-r)
  have hNcard : N.card = 3 := by
    rw [show N.card = S.card from
      PeriodOrbit.dilate_card_eq (-1 : ZMod 7) (by norm_num) S,
      hcard]
  have hSN : Disjoint S N := by
    dsimp only [N]
    rw [hskew, Finset.disjoint_left]
    intro x hxS hxN
    exact (Finset.mem_sdiff.mp hxN).2
      (Finset.mem_insert_of_mem hxS)
  have hzeroN : (0 : ZMod 7) ∉ N := by
    dsimp only [N]
    rw [hskew]
    simp
  have huniv :
      insert (0 : ZMod 7) (S ∪ N) = Finset.univ := by
    have hUsub :
        S ∪ N ⊆ (Finset.univ : Finset (ZMod 7)).erase 0 := by
      intro x hx
      apply Finset.mem_erase.mpr
      refine ⟨?_, Finset.mem_univ x⟩
      intro hx0
      subst x
      rcases Finset.mem_union.mp hx with hxS | hxN
      · exact hzero hxS
      · exact hzeroN hxN
    have hUcard : (S ∪ N).card = 6 := by
      rw [Finset.card_union_of_disjoint hSN, hcard, hNcard]
    have hEraseCard :
        ((Finset.univ : Finset (ZMod 7)).erase 0).card = 6 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : ZMod 7)),
        Finset.card_univ]
      norm_num
    have hUeq :
        S ∪ N = (Finset.univ : Finset (ZMod 7)).erase 0 :=
      Finset.eq_of_subset_of_card_le hUsub
        (by rw [hEraseCard, hUcard])
    rw [hUeq]
    exact Finset.insert_erase (Finset.mem_univ (0 : ZMod 7))
  have hzeroU : (0 : ZMod 7) ∉ S ∪ N := by
    simp only [Finset.mem_union, not_or]
    exact ⟨hzero, hzeroN⟩
  have hcoeffN (x : ZMod 7) (hx : x ∈ N) :
      coeff x = coeff (-r) := by
    obtain ⟨s, hs, hsx⟩ := Finset.mem_image.mp hx
    have hxs : x = -s := by
      simpa only [neg_one_mul] using hsx.symm
    rw [hxs]
    exact
      (Cassels.squarefreeCoeff_neg_eq_iff_of_real
        7 m hpm f hβ hβ_real s r).mpr
          (by simpa only [coeff] using hcoeffS s hs)
  have hstar_d (φ : K →+* ℂ) :
      star (φ d) = -(φ d) := by
    have h :=
      Cassels.star_embedding_squarefreeCoeff_sub_eq_neg_of_real
        7 m hpm f hβ hβ_real φ r (-r)
    change star (φ d) =
      φ (coeff (-r) - coeff (-(-r))) at h
    rw [neg_neg] at h
    rw [h]
    dsimp only [d]
    simp only [map_sub]
    ring
  refine ⟨hstar_d, ?_⟩
  intro φ q hq
  let hω := Cassels.phaseRoot_isPrimitive 7 m φ
  let χ : AddChar (ZMod 7) ℂ :=
    AddChar.zmodChar 7 hω.pow_eq_one
  obtain ⟨hk, hembed⟩ :=
    SquarefreeLargeOrbit.embedding_shifted_squarefreePhaseAut_eq_difference_fourier
      7 m hpm f hβ φ 0 q hq
  change φ (Cassels.squarefreePhaseAut 7 m hpm
      (q + Cassels.excludedPhase 7 m) hk β) =
    ∑ x : ZMod 7, χ (-(x * q)) * φ (diff x) at hembed
  have hchar_sum :
      (∑ x ∈ S, χ (-(x * q))) +
        ∑ x ∈ N, χ (-(x * q)) = -1 := by
    have htotal := sum_zmodChar_mul_eq_zero hω q hq
    change (∑ x : ZMod 7, χ (-(x * q))) = 0 at htotal
    rw [← huniv, Finset.sum_insert hzeroU,
      Finset.sum_union hSN] at htotal
    have hzerochar : χ (-(0 * q)) = 1 := by simp
    rw [hzerochar] at htotal
    linear_combination htotal
  have hfourier :
      (∑ x : ZMod 7, χ (-(x * q)) * φ (diff x)) =
        φ e + φ d * PeriodEnergy.periodValue hω S q := by
    rw [← huniv, Finset.sum_insert hzeroU,
      Finset.sum_union hSN]
    have hdiff_zero : diff 0 = 0 := by
      dsimp only [diff]
      ring
    rw [hdiff_zero, map_zero, mul_zero, zero_add]
    have hsumS :
        (∑ x ∈ S, χ (-(x * q)) * φ (diff x)) =
          (∑ x ∈ S, χ (-(x * q))) * φ (d - e) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x hx
      rw [show diff x = d - e by
        dsimp only [diff, d, e]
        rw [show coeff x = coeff r from
          by simpa only [coeff] using hcoeffS x hx]
        ring]
    have hsumN :
        (∑ x ∈ N, χ (-(x * q)) * φ (diff x)) =
          (∑ x ∈ N, χ (-(x * q))) * φ (-e) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x hx
      rw [show diff x = -e by
        dsimp only [diff, e]
        rw [hcoeffN x hx]
        ring]
    rw [hsumS, hsumN]
    change _ =
      φ e + φ d *
        (∑ x ∈ S, χ (-(x * q)))
    simp only [map_sub, map_neg]
    linear_combination -(φ e) * hchar_sum
  change
    (φ e + φ d * PeriodEnergy.periodValue hω S q).im = 0 ∧
      ‖φ e + φ d * PeriodEnergy.periodValue hω S q‖ <
        (76 : ℝ) / 33
  rw [← hfourier, ← hembed]
  constructor
  · exact Helpers.embedding_im_eq_zero_of_mem_maximalRealSubfield
      hβ_real
      (φ.comp (Cassels.squarefreePhaseAut 7 m hpm
        (q + Cassels.excludedPhase 7 m) hk).toRingHom)
  · exact
      (NumberField.norm_embedding_le_house
        (Cassels.squarefreePhaseAut 7 m hpm
          (q + Cassels.excludedPhase 7 m) hk β) φ).trans_lt
        (by simpa only [Helpers.house_algEquiv] using hβ_upper)

theorem no_five_images_of_skew_three
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (m : ℕ) [NeZero m] [Fact (Nat.Prime 7)]
    [IsCyclotomicExtension {7 * m} ℚ K]
    (hpm : Nat.Coprime 7 m) {β : K} (f : Polynomial ℤ)
    (hβ : ∑ t ∈ Finset.range 7,
        IsCyclotomicExtension.zeta (7 * m) ℚ K ^ t *
          (CyclotomicRepresentation.residuePart 7 t f).eval₂
            (algebraMap ℤ K)
            (IsCyclotomicExtension.zeta (7 * m) ℚ K ^ 7) = β)
    (hβ_real : β ∈ NumberField.maximalRealSubfield K)
    (hβ_upper : house β < (76 : ℝ) / 33)
    (hDcard :
      (SmallSquarefree.baseSupport (K := K) 7 m f).card = 6)
    (r : ZMod 7) (S : Finset (ZMod 7)) (hrS : r ∈ S)
    (hcard : S.card = 3) (hzero : (0 : ZMod 7) ∉ S)
    (hskew : PeriodEnergy.dilate (-1) S =
      Finset.univ \ insert 0 S)
    (hSsub : S ⊆ SmallSquarefree.baseSupport (K := K) 7 m f)
    (hcoeffS : ∀ s ∈ S,
      Cassels.squarefreeCoeff (K := K) 7 m f s =
        Cassels.squarefreeCoeff (K := K) 7 m f r)
    (hd_root : IsOfFinOrder
      (Cassels.squarefreeCoeff (K := K) 7 m f r -
        Cassels.squarefreeCoeff (K := K) 7 m f (-r)))
    (g a b c : K ≃ₐ[ℚ] K)
    (hg : g β ≠ β) (ha : a β ≠ β) (hag : a β ≠ g β)
    (hb : b β ≠ β) (hbg : b β ≠ g β) (hba : b β ≠ a β)
    (hc : c β ≠ β) (hcg : c β ≠ g β)
    (hca : c β ≠ a β) (hcb : c β ≠ b β) : False := by
  classical
  let D : Finset (ZMod 7) :=
    SmallSquarefree.baseSupport (K := K) 7 m f
  let N : Finset (ZMod 7) := PeriodEnergy.dilate (-1) S
  let coeff : ZMod 7 → K :=
    Cassels.squarefreeCoeff (K := K) 7 m f
  let diff : ZMod 7 → K := fun x => coeff x - coeff 0
  let weight : ZMod 7 → K :=
    Cassels.squarefreeWeight (K := K) 7 m
  let e : K := coeff 0 - coeff (-r)
  let d : K := coeff r - coeff (-r)
  have hDneg : PeriodEnergy.NegationStable D := by
    simpa only [D] using
      SmallSquarefree.baseSupport_negationStable
        7 m hpm f hβ hβ_real
  have hNcard : N.card = 3 := by
    rw [show N.card = S.card from
      PeriodOrbit.dilate_card_eq (-1 : ZMod 7) (by norm_num) S,
      hcard]
  have hSN : Disjoint S N := by
    dsimp only [N]
    rw [hskew, Finset.disjoint_left]
    intro x hxS hxN
    exact (Finset.mem_sdiff.mp hxN).2
      (Finset.mem_insert_of_mem hxS)
  have hNsub : N ⊆ D := by
    intro x hx
    obtain ⟨s, hs, hsx⟩ := Finset.mem_image.mp hx
    have hsD : s ∈ D := hSsub hs
    have hnegD : -s ∈ D := (hDneg s).mpr hsD
    have hxs : x = -s := by
      simpa only [neg_one_mul] using hsx.symm
    simpa only [hxs] using hnegD
  have hUsub : S ∪ N ⊆ D :=
    Finset.union_subset hSsub hNsub
  have hUcard : (S ∪ N).card = 6 := by
    rw [Finset.card_union_of_disjoint hSN, hcard, hNcard]
  have hUeq : S ∪ N = D :=
    Finset.eq_of_subset_of_card_le hUsub
      (by rw [hDcard, hUcard])
  have hDsub :
      D ⊆ (Finset.univ : Finset (ZMod 7)).erase 0 := by
    intro x hx
    exact Finset.mem_erase.mpr
      ⟨fun h => SmallSquarefree.zero_not_mem_baseSupport
        7 m f (by simpa only [D, h] using hx), Finset.mem_univ x⟩
  have hEraseCard :
      ((Finset.univ : Finset (ZMod 7)).erase 0).card = 6 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : ZMod 7)),
      Finset.card_univ]
    norm_num
  have hDall :
      D = (Finset.univ : Finset (ZMod 7)).erase 0 :=
    Finset.eq_of_subset_of_card_le hDsub
      (by rw [hEraseCard, hDcard])
  have huniv : insert 0 (S ∪ N) = (Finset.univ : Finset (ZMod 7)) := by
    rw [hUeq, hDall]
    exact Finset.insert_erase (Finset.mem_univ (0 : ZMod 7))
  have hzeroN : (0 : ZMod 7) ∉ N := by
    dsimp only [N]
    rw [hskew]
    simp
  have hzeroU : (0 : ZMod 7) ∉ S ∪ N := by
    simp only [Finset.mem_union, not_or]
    exact ⟨hzero, hzeroN⟩
  have hcoeffN (x : ZMod 7) (hx : x ∈ N) :
      coeff x = coeff (-r) := by
    obtain ⟨s, hs, hsx⟩ := Finset.mem_image.mp hx
    have hxs : x = -s := by
      simpa only [neg_one_mul] using hsx.symm
    rw [hxs]
    exact
      (Cassels.squarefreeCoeff_neg_eq_iff_of_real
        7 m hpm f hβ hβ_real s r).mpr
          (by simpa only [coeff] using hcoeffS s hs)
  have he_int : IsIntegral ℤ e := by
    exact
      (Cassels.squarefreeCoeff_isIntegral (K := K) 7 m f 0).sub
        (Cassels.squarefreeCoeff_isIntegral (K := K) 7 m f (-r))
  have hnrD : -r ∈ D :=
    (hDneg r).mpr (hSsub hrS)
  have hnr_ne : coeff (-r) ≠ coeff 0 := by
    simpa only [D, SmallSquarefree.baseSupport, Finset.mem_filter,
      Finset.mem_univ, true_and, coeff] using hnrD
  have he_ne : e ≠ 0 := by
    exact sub_ne_zero.mpr hnr_ne.symm
  have hstar_d (φ : K →+* ℂ) :
      star (φ d) = -(φ d) := by
    have h :=
      Cassels.star_embedding_squarefreeCoeff_sub_eq_neg_of_real
        7 m hpm f hβ hβ_real φ r (-r)
    change star (φ d) =
      φ (coeff (-r) - coeff (-(-r))) at h
    rw [neg_neg] at h
    rw [h]
    dsimp only [d]
    simp only [map_sub]
    ring
  have hstar_e (φ : K →+* ℂ) :
      star (φ e) = φ (e - d) := by
    have h :=
      Cassels.star_embedding_squarefreeCoeff_sub_eq_neg_of_real
        7 m hpm f hβ hβ_real φ 0 (-r)
    change star (φ e) =
      φ (coeff (-0) - coeff (-(-r))) at h
    rw [neg_zero, neg_neg] at h
    rw [h]
    congr 1
    dsimp only [e, d]
    ring
  have hsum_weights :
      (∑ x ∈ S, weight x) + ∑ x ∈ N, weight x = -1 := by
    have htotal :=
      Cassels.sum_squarefreeWeight_eq_zero (K := K) 7 m hpm
    change (∑ x : ZMod 7, weight x) = 0 at htotal
    rw [← huniv, Finset.sum_insert hzeroU,
      Finset.sum_union hSN] at htotal
    have hweight_zero : weight 0 = 1 := by
      simp [weight, Cassels.squarefreeWeight]
    rw [hweight_zero] at htotal
    linear_combination htotal
  have hformula :
      β = e + d * (∑ x ∈ S, weight x) := by
    have hf := SmallSquarefree.baseSupport_formula
      7 m hpm f hβ
    change β = ∑ x ∈ D, weight x * diff x at hf
    rw [← hUeq, Finset.sum_union hSN] at hf
    have hdiffS (x : ZMod 7) (hx : x ∈ S) :
        diff x = d - e := by
      dsimp only [diff, e, d]
      rw [show coeff x = coeff r from
        by simpa only [coeff] using hcoeffS x hx]
      ring
    have hdiffN (x : ZMod 7) (hx : x ∈ N) :
        diff x = -e := by
      dsimp only [diff, e]
      rw [hcoeffN x hx]
      ring
    rw [show (∑ x ∈ S, weight x * diff x) =
        (∑ x ∈ S, weight x) * (d - e) by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro x hx
          rw [hdiffS x hx],
      show (∑ x ∈ N, weight x * diff x) =
        (∑ x ∈ N, weight x) * (-e) by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro x hx
          rw [hdiffN x hx]] at hf
    rw [hf]
    linear_combination -e * hsum_weights
  have hphase (φ : K →+* ℂ) (q : ZMod 7) (hq : q ≠ 0) :
      let hω := Cassels.phaseRoot_isPrimitive 7 m φ
      let A := φ e +
        φ d * PeriodEnergy.periodValue hω S q
      A.im = 0 ∧ ‖A‖ < (76 : ℝ) / 33 := by
    let hω := Cassels.phaseRoot_isPrimitive 7 m φ
    let χ : AddChar (ZMod 7) ℂ :=
      AddChar.zmodChar 7 hω.pow_eq_one
    obtain ⟨hk, hembed⟩ :=
      SquarefreeLargeOrbit.embedding_shifted_squarefreePhaseAut_eq_difference_fourier
        7 m hpm f hβ φ 0 q hq
    change φ (Cassels.squarefreePhaseAut 7 m hpm
        (q + Cassels.excludedPhase 7 m) hk β) =
      ∑ x : ZMod 7, χ (-(x * q)) * φ (diff x) at hembed
    have hchar_sum :
        (∑ x ∈ S, χ (-(x * q))) +
          ∑ x ∈ N, χ (-(x * q)) = -1 := by
      have htotal := sum_zmodChar_mul_eq_zero hω q hq
      change (∑ x : ZMod 7, χ (-(x * q))) = 0 at htotal
      rw [← huniv, Finset.sum_insert hzeroU,
        Finset.sum_union hSN] at htotal
      have hzerochar : χ (-(0 * q)) = 1 := by simp
      rw [hzerochar] at htotal
      linear_combination htotal
    have hfourier :
        (∑ x : ZMod 7, χ (-(x * q)) * φ (diff x)) =
          φ e + φ d * PeriodEnergy.periodValue hω S q := by
      rw [← huniv, Finset.sum_insert hzeroU,
        Finset.sum_union hSN]
      have hdiff_zero : diff 0 = 0 := by
        dsimp only [diff]
        ring
      rw [hdiff_zero, map_zero, mul_zero, zero_add]
      have hsumS :
          (∑ x ∈ S, χ (-(x * q)) * φ (diff x)) =
            (∑ x ∈ S, χ (-(x * q))) * φ (d - e) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro x hx
        rw [show diff x = d - e by
          dsimp only [diff, d, e]
          rw [show coeff x = coeff r from
            by simpa only [coeff] using hcoeffS x hx]
          ring]
      have hsumN :
          (∑ x ∈ N, χ (-(x * q)) * φ (diff x)) =
            (∑ x ∈ N, χ (-(x * q))) * φ (-e) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro x hx
        rw [show diff x = -e by
          dsimp only [diff, e]
          rw [hcoeffN x hx]
          ring]
      rw [hsumS, hsumN]
      change _ =
        φ e + φ d *
          (∑ x ∈ S, χ (-(x * q)))
      simp only [map_sub, map_neg]
      linear_combination -(φ e) * hchar_sum
    change
      (φ e + φ d * PeriodEnergy.periodValue hω S q).im = 0 ∧
        ‖φ e + φ d * PeriodEnergy.periodValue hω S q‖ <
          (76 : ℝ) / 33
    rw [← hfourier, ← hembed]
    constructor
    · exact Helpers.embedding_im_eq_zero_of_mem_maximalRealSubfield
        hβ_real
        (φ.comp (Cassels.squarefreePhaseAut 7 m hpm
          (q + Cassels.excludedPhase 7 m) hk).toRingHom)
    · exact
        (NumberField.norm_embedding_le_house
          (Cassels.squarefreePhaseAut 7 m hpm
            (q + Cassels.excludedPhase 7 m) hk β) φ).trans_lt
          (by simpa only [Helpers.house_algEquiv] using hβ_upper)
  rcases SmallSevenFinite.skew_three_additiveEnergy_cases
      S hcard hzero hskew with henergy | henergy
  · exact no_five_images_of_skew_three_energy_fifteen_of_formula
      m hpm S hcard hzero hskew henergy he_int he_ne hd_root
        hstar_e hstar_d hformula hphase
        g a b c hg ha hag hb hbg hba hc hcg hca hcb
  · exact no_skew_three_energy_nineteen_phase_bounds
      m he_int he_ne hd_root S hcard hzero hskew henergy
        hstar_e hstar_d hphase

end Submission.SmallSevenSkewPhase
