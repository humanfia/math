import Submission.SmallSevenFull
import Submission.FiveImagePolynomial
import Submission.SmallSevenFinite
import Submission.SmallSevenMixed

namespace Submission.SmallSevenExceptional

open NumberField
open scoped ZMod

set_option maxHeartbeats 1000000

private lemma sum_cross_pairs_eq_constant
    {I : Type*} [DecidableEq I]
    (moment : I → I → ℝ) (A B : Finset I) (hAB : Disjoint A B)
    (v : ℝ)
    (hforward : ∀ a ∈ A, ∀ b ∈ B, moment a b = v)
    (hbackward : ∀ b ∈ B, ∀ a ∈ A, moment b a = v) :
    ∑ z ∈ A.product B ∪ B.product A, moment z.1 z.2 =
      2 * A.card * B.card * v := by
  have hprod : Disjoint (A.product B) (B.product A) := by
    rw [Finset.disjoint_left]
    intro z hzAB hzBA
    exact (Finset.disjoint_left.mp hAB
      (Finset.mem_product.mp hzAB).1
      (Finset.mem_product.mp hzBA).1).elim
  rw [Finset.sum_union hprod, Finset.product_eq_sprod,
    Finset.sum_product A B (fun z => moment z.1 z.2),
    Finset.product_eq_sprod,
    Finset.sum_product B A (fun z => moment z.1 z.2)]
  calc
    (∑ a ∈ A, ∑ b ∈ B, moment a b) +
        ∑ b ∈ B, ∑ a ∈ A, moment b a =
        (∑ _a ∈ A, ∑ _b ∈ B, v) +
          ∑ _b ∈ B, ∑ _a ∈ A, v := by
            congr 1
            · apply Finset.sum_congr rfl
              intro a ha
              apply Finset.sum_congr rfl
              intro b hb
              exact hforward a ha b hb
            · apply Finset.sum_congr rfl
              intro b hb
              apply Finset.sum_congr rfl
              intro a ha
              exact hbackward b hb a ha
    _ = 2 * A.card * B.card * v := by simp; ring

private lemma cross_pairs_pairwise_disjoint
    {I : Type*} [DecidableEq I] (A B C : Finset I)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    Disjoint (A.product B ∪ B.product A) (A.product C ∪ C.product A) ∧
      Disjoint (A.product B ∪ B.product A) (B.product C ∪ C.product B) ∧
      Disjoint (A.product C ∪ C.product A) (B.product C ∪ C.product B) := by
  have hleft (X Y U V : Finset I) (hXU : Disjoint X U) :
      Disjoint (X.product Y) (U.product V) := by
    rw [Finset.disjoint_left]
    intro z hzXY hzUV
    exact (Finset.disjoint_left.mp hXU
      (Finset.mem_product.mp hzXY).1
      (Finset.mem_product.mp hzUV).1).elim
  have hright (X Y U V : Finset I) (hYV : Disjoint Y V) :
      Disjoint (X.product Y) (U.product V) := by
    rw [Finset.disjoint_left]
    intro z hzXY hzUV
    exact (Finset.disjoint_left.mp hYV
      (Finset.mem_product.mp hzXY).2
      (Finset.mem_product.mp hzUV).2).elim
  constructor
  · rw [Finset.disjoint_union_left, Finset.disjoint_union_right,
      Finset.disjoint_union_right]
    exact ⟨⟨hright A B A C hBC, hleft A B C A hAC⟩,
      hleft B A A C hAB.symm, hleft B A C A hBC⟩
  constructor
  · rw [Finset.disjoint_union_left, Finset.disjoint_union_right,
      Finset.disjoint_union_right]
    exact ⟨⟨hleft A B B C hAB, hleft A B C B hAC⟩,
      hright B A B C hAC, hleft B A C B hBC⟩
  · rw [Finset.disjoint_union_left, Finset.disjoint_union_right,
      Finset.disjoint_union_right]
    exact ⟨⟨hleft A C B C hAB, hleft A C C B hAC⟩,
      hleft C A B C hBC.symm, hright C A C B hAB⟩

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

theorem centered_period_moments
    {ω : ℂ} (hω : IsPrimitiveRoot ω 7)
    (S : Finset (ZMod 7)) (hcard : S.card = 3)
    (hzero : (0 : ZMod 7) ∉ S)
    (hskew : PeriodEnergy.dilate (-1) S =
      Finset.univ \ insert 0 S) :
    let T : Finset (ZMod 7) := Finset.univ.erase 0
    let y : ZMod 7 → ℝ := fun q =>
      Complex.normSq
        (PeriodEnergy.periodValue hω S q + (1 : ℂ) / 2)
    (∑ q ∈ T, y q) = (21 : ℝ) / 2 ∧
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
  have hysum : ∑ q ∈ T, y q = (21 : ℝ) / 2 := by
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
  have hysqsum :
      ∑ q ∈ T, y q ^ 2 =
        7 * PeriodEnergy.additiveEnergy S - (693 : ℝ) / 8 := by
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
  exact ⟨hysum, hysqsum⟩

theorem no_five_distinct_images_of_quartic_five_one
    {K : Type*} [Field K] [Algebra ℚ K] {β : K}
    (hquartic : β ^ 4 - 5 * β ^ 2 + 1 = 0)
    (g a b c : K ≃ₐ[ℚ] K)
    (hg : g β ≠ β) (ha : a β ≠ β) (hag : a β ≠ g β)
    (hb : b β ≠ β) (hbg : b β ≠ g β) (hba : b β ≠ a β)
    (hc : c β ≠ β) (hcg : c β ≠ g β)
    (hca : c β ≠ a β) (hcb : c β ≠ b β) : False := by
  classical
  let P : Polynomial K := Polynomial.X ^ 4 -
    Polynomial.C 5 * Polynomial.X ^ 2 + Polynomial.C 1
  let T : Finset K := {β, g β, a β, b β, c β}
  have hTcard : T.card = 5 := by
    dsimp [T]
    simp [Ne.symm hg, Ne.symm ha, Ne.symm hag, Ne.symm hb, Ne.symm hbg,
      Ne.symm hba, Ne.symm hc, Ne.symm hcg, Ne.symm hca, Ne.symm hcb]
  have hdegree : P.natDegree = 4 := by
    dsimp only [P]
    compute_degree <;> norm_num
  have hPne : P ≠ 0 := by
    intro hzero
    rw [hzero] at hdegree
    norm_num at hdegree
  have hroot (u : K ≃ₐ[ℚ] K) : P.IsRoot (u β) := by
    have hu := congrArg u hquartic
    rw [Polynomial.IsRoot]
    simpa only [P, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C, Polynomial.eval_one, Polynomial.eval_ofNat,
      map_sub, map_add,
      map_mul, map_pow, map_ofNat, map_one, map_zero] using hu
  have hsubset : T.val ⊆ P.roots := by
    intro x hx
    change x ∈ T at hx
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
    apply (Polynomial.mem_roots hPne).2
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · simpa using hroot (1 : K ≃ₐ[ℚ] K)
    · exact hroot g
    · exact hroot a
    · exact hroot b
    · exact hroot c
  have hcard := Polynomial.card_le_degree_of_subset_roots hsubset
  rw [hTcard, hdegree] at hcard
  omega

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

theorem skew_three_difference_isOfFinOrder
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    [DecidableEq K]
    (m : ℕ) [NeZero m] [Fact (Nat.Prime 7)]
    [IsCyclotomicExtension {7 * m} ℚ K]
    (hpm : Nat.Coprime 7 m)
    {β : K} (f : Polynomial ℤ)
    (hβ : ∑ r ∈ Finset.range 7,
        IsCyclotomicExtension.zeta (7 * m) ℚ K ^ r *
          (CyclotomicRepresentation.residuePart 7 r f).eval₂
            (algebraMap ℤ K)
            (IsCyclotomicExtension.zeta (7 * m) ℚ K ^ 7) = β)
    (hβ_real : β ∈ NumberField.maximalRealSubfield K)
    (hβ_upper : house β < (76 : ℝ) / 33)
    (ι : K →+* ℂ)
    (hM : (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
      ∑ g : K ≃ₐ[ℚ] K, ‖ι (g β)‖ ^ 2 < (15 : ℝ) / 4)
    (r : ZMod 7) (S : Finset (ZMod 7))
    (_hrS : r ∈ S) (hcard : S.card = 3)
    (hzero : (0 : ZMod 7) ∉ S)
    (hskew : PeriodEnergy.dilate (-1) S =
      Finset.univ \ insert 0 S)
    (hcoeffS : ∀ s ∈ S,
      Cassels.squarefreeCoeff (K := K) 7 m f s =
        Cassels.squarefreeCoeff (K := K) 7 m f r)
    (hbase : Cassels.squarefreeCoeff (K := K) 7 m f r ≠
      Cassels.squarefreeCoeff (K := K) 7 m f 0)
    (hcross : Cassels.squarefreeCoeff (K := K) 7 m f (-r) ≠
      Cassels.squarefreeCoeff (K := K) 7 m f r) :
    IsOfFinOrder
      (Cassels.squarefreeCoeff (K := K) 7 m f (-r) -
        Cassels.squarefreeCoeff (K := K) 7 m f r) := by
  classical
  letI : IsGalois ℚ K :=
    IsCyclotomicExtension.isGalois {7 * m} ℚ K
  let G := K ≃ₐ[ℚ] K
  let coeff : ZMod 7 → K :=
    Cassels.squarefreeCoeff (K := K) 7 m f
  let moment : ZMod 7 → ZMod 7 → ℝ := fun x y =>
    (Fintype.card G : ℝ)⁻¹ *
      ∑ g : G, ‖ι (g (coeff x - coeff y))‖ ^ 2
  let N : Finset (ZMod 7) := PeriodEnergy.dilate (-1) S
  let Z : Finset (ZMod 7) := {0}
  have hNcard : N.card = 3 := by
    rw [show N.card = S.card from
      PeriodOrbit.dilate_card_eq (-1 : ZMod 7) (by norm_num) S, hcard]
  have hSN : Disjoint S N := by
    dsimp only [N]
    rw [hskew]
    rw [Finset.disjoint_left]
    intro x hxS hxN
    exact (Finset.mem_sdiff.mp hxN).2
      (Finset.mem_insert_of_mem hxS)
  have hZS : Disjoint Z S := by
    rw [Finset.disjoint_left]
    intro x hxZ hxS
    have hx0 : x = 0 := by simpa only [Z, Finset.mem_singleton] using hxZ
    exact hzero (hx0 ▸ hxS)
  have hzeroN : (0 : ZMod 7) ∉ N := by
    intro h
    obtain ⟨s, hs, hse⟩ := Finset.mem_image.mp h
    have hs0 : s = 0 := by simpa using hse
    exact hzero (hs0 ▸ hs)
  have hZN : Disjoint Z N := by
    rw [Finset.disjoint_left]
    intro x hxZ hxN
    have hx0 : x = 0 := by simpa only [Z, Finset.mem_singleton] using hxZ
    exact hzeroN (hx0 ▸ hxN)
  have hcoeffN (s : ZMod 7) (hs : s ∈ N) :
      coeff s = coeff (-r) := by
    obtain ⟨t, ht, hts⟩ := Finset.mem_image.mp hs
    have hst : s = -t := by simpa only [neg_one_mul] using hts.symm
    rw [hst]
    exact
      (Cassels.squarefreeCoeff_neg_eq_iff_of_real
        7 m hpm f hβ hβ_real t r).mpr
          (by simpa only [coeff] using hcoeffS t ht)
  have hsymm (x y : ZMod 7) : moment x y = moment y x := by
    dsimp only [moment]
    congr 1
    apply Finset.sum_congr rfl
    intro g _
    rw [show coeff x - coeff y = -(coeff y - coeff x) by ring,
      map_neg, map_neg, norm_neg]
  have hmu_neg (x : ZMod 7) : moment (-x) 0 = moment x 0 := by
    have h :=
      Cassels.squarefreeCoeff_sub_moment_neg_eq_of_real
        7 m hpm f hβ hβ_real ι x 0
    simpa only [moment, coeff, G, neg_zero] using h
  let a : ℝ := moment r 0
  let b : ℝ := moment (-r) r
  have ha : 1 ≤ a := by
    dsimp only [a, moment, coeff]
    exact OrbitMoments.one_le_absolute_second_moment
      ((Cassels.squarefreeCoeff_isIntegral (K := K) 7 m f r).sub
        (Cassels.squarefreeCoeff_isIntegral (K := K) 7 m f 0))
      (sub_ne_zero.mpr (by simpa only [coeff] using hbase)) ι
  have hb : 1 ≤ b := by
    dsimp only [b, moment, coeff]
    exact OrbitMoments.one_le_absolute_second_moment
      ((Cassels.squarefreeCoeff_isIntegral (K := K) 7 m f (-r)).sub
        (Cassels.squarefreeCoeff_isIntegral (K := K) 7 m f r))
      (sub_ne_zero.mpr (by simpa only [coeff] using hcross)) ι
  let P : Finset (ZMod 7 × ZMod 7) :=
    Z.product S ∪ S.product Z
  let Q : Finset (ZMod 7 × ZMod 7) :=
    Z.product N ∪ N.product Z
  let R : Finset (ZMod 7 × ZMod 7) :=
    S.product N ∪ N.product S
  obtain ⟨hPQ, hPR, hQR⟩ :=
    cross_pairs_pairwise_disjoint Z S N hZS hZN hSN
  have hPsum : ∑ z ∈ P, moment z.1 z.2 = 6 * a := by
    have hs := sum_cross_pairs_eq_constant
      moment Z S hZS a
      (by
        intro z hz s hs
        have hz0 : z = 0 := Finset.mem_singleton.mp hz
        subst z
        rw [hsymm]
        dsimp only [a, moment]
        rw [show coeff s = coeff r from
          by simpa only [coeff] using hcoeffS s hs])
      (by
        intro s hs z hz
        have hz0 : z = 0 := Finset.mem_singleton.mp hz
        subst z
        dsimp only [a, moment]
        rw [show coeff s = coeff r from
          by simpa only [coeff] using hcoeffS s hs])
    change ∑ z ∈ Z.product S ∪ S.product Z,
      moment z.1 z.2 = 6 * a
    rw [hcard] at hs
    norm_num [Z] at hs ⊢
    exact hs
  have hQsum : ∑ z ∈ Q, moment z.1 z.2 = 6 * a := by
    have hs := sum_cross_pairs_eq_constant
      moment Z N hZN a
      (by
        intro z hz s hs
        have hz0 : z = 0 := Finset.mem_singleton.mp hz
        subst z
        rw [hsymm]
        dsimp only [a, moment]
        rw [hcoeffN s hs]
        exact hmu_neg r)
      (by
        intro s hs z hz
        have hz0 : z = 0 := Finset.mem_singleton.mp hz
        subst z
        dsimp only [a, moment]
        rw [hcoeffN s hs]
        exact hmu_neg r)
    change ∑ z ∈ Z.product N ∪ N.product Z,
      moment z.1 z.2 = 6 * a
    rw [hNcard] at hs
    norm_num [Z] at hs ⊢
    exact hs
  have hRsum : ∑ z ∈ R, moment z.1 z.2 = 18 * b := by
    have hs := sum_cross_pairs_eq_constant
      moment S N hSN b
      (by
        intro s hs t ht
        dsimp only [b, moment]
        rw [show coeff s = coeff r from
          by simpa only [coeff] using hcoeffS s hs,
          hcoeffN t ht]
        exact hsymm r (-r))
      (by
        intro t ht s hs
        dsimp only [b, moment]
        rw [hcoeffN t ht,
          show coeff s = coeff r from
            by simpa only [coeff] using hcoeffS s hs])
    change ∑ z ∈ S.product N ∪ N.product S,
      moment z.1 z.2 = 18 * b
    rw [hcard, hNcard] at hs
    norm_num at hs ⊢
    exact hs
  have hnonneg (x y : ZMod 7) : 0 ≤ moment x y := by
    dsimp only [moment]
    positivity
  have hsubset_sum :
      (∑ z ∈ P, moment z.1 z.2) +
          (∑ z ∈ Q, moment z.1 z.2) +
            ∑ z ∈ R, moment z.1 z.2 ≤
        ∑ x : ZMod 7, ∑ y : ZMod 7, moment x y := by
    have hPQR : Disjoint (P ∪ Q) R :=
      Finset.disjoint_union_left.mpr ⟨hPR, hQR⟩
    rw [← Finset.sum_union hPQ, ← Finset.sum_union hPQR]
    calc
      ∑ z ∈ P ∪ Q ∪ R, moment z.1 z.2 ≤
          ∑ z ∈ (Finset.univ : Finset (ZMod 7 × ZMod 7)),
            moment z.1 z.2 := by
              apply Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.subset_univ _)
              intro z _ _
              exact hnonneg z.1 z.2
      _ = ∑ x : ZMod 7, ∑ y : ZMod 7, moment x y := by
        rw [Fintype.sum_prod_type]
  have htotal :
      12 * ((Fintype.card G : ℝ)⁻¹ *
          ∑ g : G, ‖ι (g β)‖ ^ 2) =
        ∑ x : ZMod 7, ∑ y : ZMod 7, moment x y := by
    have h :=
      Cassels.squarefree_absolute_moment_pairwise
        7 m hpm f hβ ι
    norm_num at h
    simpa only [moment, coeff, G, map_sub] using h
  have htotal_lt :
      (∑ x : ZMod 7, ∑ y : ZMod 7, moment x y) < 45 := by
    rw [← htotal]
    change (Fintype.card G : ℝ)⁻¹ *
      ∑ g : G, ‖ι (g β)‖ ^ 2 < (15 : ℝ) / 4 at hM
    nlinarith
  have hbudget : 12 * a + 18 * b < 45 := by
    rw [hPsum, hQsum, hRsum] at hsubset_sum
    nlinarith
  have hb_lt : b < 2 := by nlinarith
  let δ : K := coeff (-r) - coeff r
  by_cases hδroot : IsOfFinOrder δ
  · simpa only [δ, coeff] using hδroot
  have hb_ge : (3 : ℝ) / 2 ≤ b := by
    by_contra hb_not
    push Not at hb_not
    apply hδroot
    apply Cassels.isOfFinOrder_of_absolute_moment_lt_three_halves
      (7 * m)
      ((Cassels.squarefreeCoeff_isIntegral (K := K) 7 m f (-r)).sub
        (Cassels.squarefreeCoeff_isIntegral (K := K) 7 m f r))
      (sub_ne_zero.mpr (by simpa only [δ, coeff] using hcross)) ι
    simpa only [δ, b, moment, coeff, G] using hb_not
  have ha_lt : a < (3 : ℝ) / 2 := by nlinarith
  let e : K := coeff 0 - coeff (-r)
  let d : K := coeff r - coeff (-r)
  have hnegbase : coeff (-r) ≠ coeff 0 := by
    intro hneg
    apply hbase
    exact
      (Cassels.squarefreeCoeff_neg_eq_iff_of_real
        7 m hpm f hβ hβ_real r 0).mp
          (by simpa only [coeff, neg_zero] using hneg)
  have he_int : IsIntegral ℤ e :=
    (Cassels.squarefreeCoeff_isIntegral (K := K) 7 m f 0).sub
      (Cassels.squarefreeCoeff_isIntegral (K := K) 7 m f (-r))
  have he_ne : e ≠ 0 :=
    sub_ne_zero.mpr (by simpa only [coeff] using hnegbase.symm)
  have he_moment :
      (Fintype.card G : ℝ)⁻¹ *
          ∑ g : G, ‖ι (g e)‖ ^ 2 = a := by
    change moment 0 (-r) = a
    calc
      moment 0 (-r) = moment (-r) 0 := hsymm _ _
      _ = moment r 0 := hmu_neg r
      _ = a := rfl
  have he_root : IsOfFinOrder e := by
    apply Cassels.isOfFinOrder_of_absolute_moment_lt_three_halves
      (7 * m) he_int he_ne ι
    rw [he_moment]
    exact ha_lt
  have hd_int : IsIntegral ℤ d :=
    (Cassels.squarefreeCoeff_isIntegral (K := K) 7 m f r).sub
      (Cassels.squarefreeCoeff_isIntegral (K := K) 7 m f (-r))
  have hd_ne : d ≠ 0 :=
    sub_ne_zero.mpr (by simpa only [coeff] using hcross.symm)
  obtain ⟨hstar_d, hphase⟩ :=
    SmallSevenSkewPhase.skew_three_coefficient_phase_data
      m hpm f hβ hβ_real hβ_upper r S hcard hzero hskew hcoeffS
  have hd_root : IsOfFinOrder d :=
    SmallSevenMixed.isOfFinOrder_of_skew_three_phase_bounds_of_constant_root
      m hd_int hd_ne he_root S hcard hzero hskew
        (by simpa only [d, coeff] using hstar_d)
        (by simpa only [e, d, coeff] using hphase)
  exfalso
  apply hδroot
  have hneg := Cassels.finOrder_neg_one.mul hd_root
  simpa only [δ, d, neg_one_mul, neg_sub] using hneg

end Submission.SmallSevenExceptional
