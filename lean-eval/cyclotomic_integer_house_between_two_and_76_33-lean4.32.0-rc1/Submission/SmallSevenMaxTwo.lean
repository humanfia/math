import Submission.SmallSevenFibers
import Submission.SmallSevenPairPhase
import Submission.SmallSevenExceptional

namespace Submission.SmallSevenMaxTwo

open NumberField
open scoped ZMod

set_option maxHeartbeats 2000000

private lemma zmod_seven_neg_ne_self {x : ZMod 7} (hx : x ≠ 0) :
    -x ≠ x := by
  revert x
  decide

private lemma zmod_seven_skew_pair_points
    (a b : ZMod 7) (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : a ≠ b) (habneg : b ≠ -a) :
    ∃ r : ZMod 7, r ≠ 0 ∧
      (({a, b} : Finset (ZMod 7)) = {r, 3 * r} ∨
        ({a, b} : Finset (ZMod 7)) = {r, 4 * r}) := by
  revert a b
  decide

lemma skew_pair_normal_form
    (S : Finset (ZMod 7)) (hcard : S.card = 2)
    (hzero : (0 : ZMod 7) ∉ S)
    (hdisjoint : Disjoint S (PeriodEnergy.dilate (-1) S)) :
    ∃ r : ZMod 7, r ≠ 0 ∧
      (S = {r, 3 * r} ∨ S = {r, 4 * r}) := by
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
  have ha : a ≠ 0 := by
    intro ha
    apply hzero
    simp [ha]
  have hb : b ≠ 0 := by
    intro hb
    apply hzero
    simp [hb]
  have habneg : b ≠ -a := by
    intro h
    subst b
    have haS : a ∈ ({a, -a} : Finset (ZMod 7)) := by simp
    have haN :
        a ∈ PeriodEnergy.dilate (-1) ({a, -a} : Finset (ZMod 7)) := by
      simp [PeriodEnergy.dilate]
    exact (Finset.disjoint_left.mp hdisjoint haS haN).elim
  exact zmod_seven_skew_pair_points a b ha hb hab habneg

private lemma im_eq_zero_of_conjugate_centers_and_equal_distances
    {x y z : ℂ} (hxy : x ≠ y) (hstar : star x = y)
    (hzx : Complex.normSq (z - x) = 1)
    (hzy : Complex.normSq (z - y) = 1) :
    z.im = 0 := by
  have hre : y.re = x.re := by
    have h := congrArg Complex.re hstar
    simpa only [Complex.star_def, Complex.conj_re] using h.symm
  have him : y.im = -x.im := by
    have h := congrArg Complex.im hstar
    simpa only [Complex.star_def, Complex.conj_im] using h.symm
  have hxim : x.im ≠ 0 := by
    intro hxi
    apply hxy
    apply Complex.ext
    · linarith
    · linarith
  rw [Complex.normSq_apply] at hzx hzy
  simp only [Complex.sub_re, Complex.sub_im] at hzx hzy
  rw [hre, him] at hzy
  have hprod : z.im * x.im = 0 := by nlinarith
  exact (mul_eq_zero.mp hprod).resolve_right hxim

lemma normSq_sub_eq_three_of_unit_chain
    {x y z : ℂ} (hxz : x ≠ z)
    (hx : Complex.normSq x = 1)
    (hy : Complex.normSq y = 1)
    (hz : Complex.normSq z = 1)
    (hxy : Complex.normSq (x - y) = 1)
    (hyz : Complex.normSq (y - z) = 1) :
    Complex.normSq (x - z) = 3 := by
  let xy : ℝ := x.re * y.re + x.im * y.im
  let xz : ℝ := x.re * z.re + x.im * z.im
  let yz : ℝ := y.re * z.re + y.im * z.im
  have hx' : x.re ^ 2 + x.im ^ 2 = 1 := by
    simpa only [Complex.normSq_apply, pow_two] using hx
  have hy' : y.re ^ 2 + y.im ^ 2 = 1 := by
    simpa only [Complex.normSq_apply, pow_two] using hy
  have hz' : z.re ^ 2 + z.im ^ 2 = 1 := by
    simpa only [Complex.normSq_apply, pow_two] using hz
  have hxy' :
      (x.re - y.re) ^ 2 + (x.im - y.im) ^ 2 = 1 := by
    simpa only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      pow_two] using hxy
  have hyz' :
      (y.re - z.re) ^ 2 + (y.im - z.im) ^ 2 = 1 := by
    simpa only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      pow_two] using hyz
  have hxy_dot : xy = (1 : ℝ) / 2 := by
    dsimp only [xy]
    nlinarith
  have hyz_dot : yz = (1 : ℝ) / 2 := by
    dsimp only [yz]
    nlinarith
  have hgram :
      (x.re ^ 2 + x.im ^ 2) *
            (y.re ^ 2 + y.im ^ 2) *
              (z.re ^ 2 + z.im ^ 2) +
          2 * xy * xz * yz -
          (x.re ^ 2 + x.im ^ 2) * yz ^ 2 -
          (y.re ^ 2 + y.im ^ 2) * xz ^ 2 -
          (z.re ^ 2 + z.im ^ 2) * xy ^ 2 = 0 := by
    dsimp only [xy, xz, yz]
    ring
  rw [hx', hy', hz', hxy_dot, hyz_dot] at hgram
  have hfactor : (xz - 1) * (2 * xz + 1) = 0 := by
    nlinarith
  rcases mul_eq_zero.mp hfactor with hxzone | hxzneg
  · have hxzeq : xz = 1 := by linarith
    exfalso
    apply hxz
    apply sub_eq_zero.mp
    apply Complex.normSq_eq_zero.mp
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    dsimp only [xz] at hxzeq
    nlinarith
  · have hxzeq : xz = -(1 : ℝ) / 2 := by linarith
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    dsimp only [xz] at hxzeq
    nlinarith

lemma normSq_sub_eq_two_of_conjugate_unit_quadrilateral
    {x y z w : ℂ} (hxz : x ≠ z)
    (hxy_star : star x = y) (hzw_star : star z = w)
    (hxy : Complex.normSq (x - y) = 1)
    (hzw : Complex.normSq (z - w) = 1)
    (hyz : Complex.normSq (y - z) = 1) :
    Complex.normSq (x - z) = 2 := by
  let δ : ℂ := x - y
  let ε : ℂ := z - w
  let η : ℂ := y - z
  have hyx_star : star y = x := by
    rw [← hxy_star, star_star]
  have hwz_star : star w = z := by
    rw [← hzw_star, star_star]
  have hδstar : star δ = -δ := by
    dsimp only [δ]
    rw [star_sub, hxy_star, hyx_star]
    ring
  have hεstar : star ε = -ε := by
    dsimp only [ε]
    rw [star_sub, hzw_star, hwz_star]
    ring
  have hηstar : star η = δ + η + ε := by
    dsimp only [δ, ε, η]
    rw [star_sub, hyx_star, hzw_star]
    ring
  have hδre : δ.re = 0 := by
    have h := congrArg Complex.re hδstar
    simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at h
    linarith
  have hεre : ε.re = 0 := by
    have h := congrArg Complex.re hεstar
    simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at h
    linarith
  have him :
      δ.im + ε.im + 2 * η.im = 0 := by
    have h := congrArg Complex.im hηstar
    simp only [Complex.star_def, Complex.conj_im, Complex.add_im] at h
    linarith
  have hδnorm : δ.re ^ 2 + δ.im ^ 2 = 1 := by
    simpa only [δ, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      pow_two] using hxy
  have hεnorm : ε.re ^ 2 + ε.im ^ 2 = 1 := by
    simpa only [ε, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      pow_two] using hzw
  have hηnorm : η.re ^ 2 + η.im ^ 2 = 1 := by
    simpa only [η, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      pow_two] using hyz
  rw [hδre, zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_add] at hδnorm
  rw [hεre, zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_add] at hεnorm
  have hmul :
      2 * δ.im * η.im =
        -δ.im ^ 2 - δ.im * ε.im := by
    linear_combination δ.im * him
  have hnorm_formula :
      Complex.normSq (δ + η) = 1 - δ.im * ε.im := by
    rw [Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, hδre, zero_add]
    nlinarith [hηnorm, hδnorm, hmul]
  have hprod_sq : (δ.im * ε.im) ^ 2 = 1 := by
    rw [mul_pow, hδnorm, hεnorm, one_mul]
  have hsum_ne : δ + η ≠ 0 := by
    intro h
    apply hxz
    apply sub_eq_zero.mp
    calc
      x - z = δ + η := by
        dsimp only [δ, η]
        ring
      _ = 0 := h
  rcases sq_eq_one_iff.mp hprod_sq with hprod | hprod
  · exfalso
    apply hsum_ne
    apply Complex.normSq_eq_zero.mp
    rw [hnorm_formula, hprod]
    norm_num
  · calc
      Complex.normSq (x - z) =
          Complex.normSq (δ + η) := by
            congr 1
            dsimp only [δ, η]
            ring
      _ = 1 - δ.im * ε.im := hnorm_formula
      _ = 2 := by rw [hprod]; norm_num

private lemma sum_block_eq_constant
    {I : Type*} [DecidableEq I]
    (F : I → I → ℝ) (A B : Finset I) (v : ℝ)
    (hF : ∀ x ∈ A, ∀ y ∈ B, F x y = v) :
    ∑ x ∈ A, ∑ y ∈ B, F x y = A.card * B.card * v := by
  calc
    ∑ x ∈ A, ∑ y ∈ B, F x y =
        ∑ _x ∈ A, ∑ _y ∈ B, v := by
          apply Finset.sum_congr rfl
          intro x hx
          apply Finset.sum_congr rfl
          intro y hy
          exact hF x hx y hy
    _ = A.card * B.card * v := by simp; ring

private lemma sum_univ_eq_sum_four_blocks
    {I : Type*} [Fintype I] [DecidableEq I]
    (F : I → ℝ) (Z A N B : Finset I)
    (hZA : Disjoint Z A) (hZN : Disjoint Z N)
    (hZB : Disjoint Z B) (hAN : Disjoint A N)
    (hAB : Disjoint A B) (hNB : Disjoint N B)
    (huniv : Z ∪ A ∪ N ∪ B = Finset.univ) :
    ∑ x : I, F x =
      (∑ x ∈ Z, F x) + (∑ x ∈ A, F x) +
        (∑ x ∈ N, F x) + ∑ x ∈ B, F x := by
  have hZA_N : Disjoint (Z ∪ A) N :=
    Finset.disjoint_union_left.mpr ⟨hZN, hAN⟩
  have hZAN_B : Disjoint (Z ∪ A ∪ N) B :=
    Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_left.mpr ⟨hZB, hAB⟩, hNB⟩
  rw [← huniv, Finset.sum_union hZAN_B, Finset.sum_union hZA_N,
    Finset.sum_union hZA]

private lemma mixed_four_block_sum
    {I : Type*} [Fintype I] [DecidableEq I]
    (moment : I → I → ℝ) (Z A N B : Finset I)
    (hZA : Disjoint Z A) (hZN : Disjoint Z N)
    (hZB : Disjoint Z B) (hAN : Disjoint A N)
    (hAB : Disjoint A B) (hNB : Disjoint N B)
    (huniv : Z ∪ A ∪ N ∪ B = Finset.univ)
    (hZcard : Z.card = 1) (hAcard : A.card = 2)
    (hNcard : N.card = 2) (hBcard : B.card = 2)
    (a u t d : ℝ)
    (hZZ : ∀ x ∈ Z, ∀ y ∈ Z, moment x y = 0)
    (hAA : ∀ x ∈ A, ∀ y ∈ A, moment x y = 0)
    (hNN : ∀ x ∈ N, ∀ y ∈ N, moment x y = 0)
    (hBB : ∀ x ∈ B, ∀ y ∈ B, moment x y = 0)
    (hZA' : ∀ x ∈ Z, ∀ y ∈ A, moment x y = u)
    (hAZ' : ∀ x ∈ A, ∀ y ∈ Z, moment x y = u)
    (hZN' : ∀ x ∈ Z, ∀ y ∈ N, moment x y = u)
    (hNZ' : ∀ x ∈ N, ∀ y ∈ Z, moment x y = u)
    (hZB' : ∀ x ∈ Z, ∀ y ∈ B, moment x y = a)
    (hBZ' : ∀ x ∈ B, ∀ y ∈ Z, moment x y = a)
    (hAN' : ∀ x ∈ A, ∀ y ∈ N, moment x y = t)
    (hNA' : ∀ x ∈ N, ∀ y ∈ A, moment x y = t)
    (hAB' : ∀ x ∈ A, ∀ y ∈ B, moment x y = d)
    (hBA' : ∀ x ∈ B, ∀ y ∈ A, moment x y = d)
    (hNB' : ∀ x ∈ N, ∀ y ∈ B, moment x y = d)
    (hBN' : ∀ x ∈ B, ∀ y ∈ N, moment x y = d) :
    (∑ x : I, ∑ y : I, moment x y) =
      4 * a + 8 * u + 8 * t + 16 * d := by
  have hsplit (x : I) :
      (∑ y : I, moment x y) =
        (∑ y ∈ Z, moment x y) + (∑ y ∈ A, moment x y) +
          (∑ y ∈ N, moment x y) + ∑ y ∈ B, moment x y :=
    sum_univ_eq_sum_four_blocks (fun y => moment x y)
      Z A N B hZA hZN hZB hAN hAB hNB huniv
  simp_rw [hsplit]
  simp only [Finset.sum_add_distrib]
  rw [sum_univ_eq_sum_four_blocks
      (fun x => ∑ y ∈ Z, moment x y) Z A N B
      hZA hZN hZB hAN hAB hNB huniv,
    sum_univ_eq_sum_four_blocks
      (fun x => ∑ y ∈ A, moment x y) Z A N B
      hZA hZN hZB hAN hAB hNB huniv,
    sum_univ_eq_sum_four_blocks
      (fun x => ∑ y ∈ N, moment x y) Z A N B
      hZA hZN hZB hAN hAB hNB huniv,
    sum_univ_eq_sum_four_blocks
      (fun x => ∑ y ∈ B, moment x y) Z A N B
      hZA hZN hZB hAN hAB hNB huniv]
  rw [sum_block_eq_constant moment Z Z 0 hZZ,
    sum_block_eq_constant moment A A 0 hAA,
    sum_block_eq_constant moment N N 0 hNN,
    sum_block_eq_constant moment B B 0 hBB,
    sum_block_eq_constant moment Z A u hZA',
    sum_block_eq_constant moment A Z u hAZ',
    sum_block_eq_constant moment Z N u hZN',
    sum_block_eq_constant moment N Z u hNZ',
    sum_block_eq_constant moment Z B a hZB',
    sum_block_eq_constant moment B Z a hBZ',
    sum_block_eq_constant moment A N t hAN',
    sum_block_eq_constant moment N A t hNA',
    sum_block_eq_constant moment A B d hAB',
    sum_block_eq_constant moment B A d hBA',
    sum_block_eq_constant moment N B d hNB',
    sum_block_eq_constant moment B N d hBN']
  rw [hZcard, hAcard, hNcard, hBcard]
  norm_num
  ring

private lemma sum_univ_eq_sum_five_blocks
    {I : Type*} [Fintype I] [DecidableEq I]
    (F : I → ℝ) (P Q R S T : Finset I)
    (hPQ : Disjoint P Q) (hPR : Disjoint P R)
    (hPS : Disjoint P S) (hPT : Disjoint P T)
    (hQR : Disjoint Q R) (hQS : Disjoint Q S)
    (hQT : Disjoint Q T) (hRS : Disjoint R S)
    (hRT : Disjoint R T) (hST : Disjoint S T)
    (huniv : P ∪ Q ∪ R ∪ S ∪ T = Finset.univ) :
    ∑ x : I, F x =
      (∑ x ∈ P, F x) + (∑ x ∈ Q, F x) +
        (∑ x ∈ R, F x) + (∑ x ∈ S, F x) +
          ∑ x ∈ T, F x := by
  have hPQ_R : Disjoint (P ∪ Q) R :=
    Finset.disjoint_union_left.mpr ⟨hPR, hQR⟩
  have hPQR_S : Disjoint (P ∪ Q ∪ R) S :=
    Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_left.mpr ⟨hPS, hQS⟩, hRS⟩
  have hPQRS_T : Disjoint (P ∪ Q ∪ R ∪ S) T :=
    Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr ⟨hPT, hQT⟩, hRT⟩, hST⟩
  rw [← huniv, Finset.sum_union hPQRS_T, Finset.sum_union hPQR_S,
    Finset.sum_union hPQ_R, Finset.sum_union hPQ]

lemma five_block_pair_sum
    {I : Type*} [Fintype I] [DecidableEq I]
    (moment : I → I → ℝ) (P Q R S T : Finset I)
    (hPQ : Disjoint P Q) (hPR : Disjoint P R)
    (hPS : Disjoint P S) (hPT : Disjoint P T)
    (hQR : Disjoint Q R) (hQS : Disjoint Q S)
    (hQT : Disjoint Q T) (hRS : Disjoint R S)
    (hRT : Disjoint R T) (hST : Disjoint S T)
    (huniv : P ∪ Q ∪ R ∪ S ∪ T = Finset.univ)
    (p q r s t : ℕ)
    (hp : P.card = p) (hq : Q.card = q) (hr : R.card = r)
    (hs : S.card = s) (ht : T.card = t)
    (pq pr ps pt qr qs qt rs rt st : ℝ)
    (hPP : ∀ x ∈ P, ∀ y ∈ P, moment x y = 0)
    (hQQ : ∀ x ∈ Q, ∀ y ∈ Q, moment x y = 0)
    (hRR : ∀ x ∈ R, ∀ y ∈ R, moment x y = 0)
    (hSS : ∀ x ∈ S, ∀ y ∈ S, moment x y = 0)
    (hTT : ∀ x ∈ T, ∀ y ∈ T, moment x y = 0)
    (hPQ' : ∀ x ∈ P, ∀ y ∈ Q, moment x y = pq)
    (hQP' : ∀ x ∈ Q, ∀ y ∈ P, moment x y = pq)
    (hPR' : ∀ x ∈ P, ∀ y ∈ R, moment x y = pr)
    (hRP' : ∀ x ∈ R, ∀ y ∈ P, moment x y = pr)
    (hPS' : ∀ x ∈ P, ∀ y ∈ S, moment x y = ps)
    (hSP' : ∀ x ∈ S, ∀ y ∈ P, moment x y = ps)
    (hPT' : ∀ x ∈ P, ∀ y ∈ T, moment x y = pt)
    (hTP' : ∀ x ∈ T, ∀ y ∈ P, moment x y = pt)
    (hQR' : ∀ x ∈ Q, ∀ y ∈ R, moment x y = qr)
    (hRQ' : ∀ x ∈ R, ∀ y ∈ Q, moment x y = qr)
    (hQS' : ∀ x ∈ Q, ∀ y ∈ S, moment x y = qs)
    (hSQ' : ∀ x ∈ S, ∀ y ∈ Q, moment x y = qs)
    (hQT' : ∀ x ∈ Q, ∀ y ∈ T, moment x y = qt)
    (hTQ' : ∀ x ∈ T, ∀ y ∈ Q, moment x y = qt)
    (hRS' : ∀ x ∈ R, ∀ y ∈ S, moment x y = rs)
    (hSR' : ∀ x ∈ S, ∀ y ∈ R, moment x y = rs)
    (hRT' : ∀ x ∈ R, ∀ y ∈ T, moment x y = rt)
    (hTR' : ∀ x ∈ T, ∀ y ∈ R, moment x y = rt)
    (hST' : ∀ x ∈ S, ∀ y ∈ T, moment x y = st)
    (hTS' : ∀ x ∈ T, ∀ y ∈ S, moment x y = st) :
    (∑ x : I, ∑ y : I, moment x y) =
      2 * p * q * pq + 2 * p * r * pr +
        2 * p * s * ps + 2 * p * t * pt +
        2 * q * r * qr + 2 * q * s * qs +
        2 * q * t * qt + 2 * r * s * rs +
        2 * r * t * rt + 2 * s * t * st := by
  have hsplit (x : I) :
      (∑ y : I, moment x y) =
        (∑ y ∈ P, moment x y) + (∑ y ∈ Q, moment x y) +
          (∑ y ∈ R, moment x y) + (∑ y ∈ S, moment x y) +
            ∑ y ∈ T, moment x y :=
    sum_univ_eq_sum_five_blocks (fun y => moment x y)
      P Q R S T hPQ hPR hPS hPT hQR hQS hQT hRS hRT hST huniv
  simp_rw [hsplit]
  simp only [Finset.sum_add_distrib]
  rw [sum_univ_eq_sum_five_blocks
      (fun x => ∑ y ∈ P, moment x y)
      P Q R S T hPQ hPR hPS hPT hQR hQS hQT hRS hRT hST huniv,
    sum_univ_eq_sum_five_blocks
      (fun x => ∑ y ∈ Q, moment x y)
      P Q R S T hPQ hPR hPS hPT hQR hQS hQT hRS hRT hST huniv,
    sum_univ_eq_sum_five_blocks
      (fun x => ∑ y ∈ R, moment x y)
      P Q R S T hPQ hPR hPS hPT hQR hQS hQT hRS hRT hST huniv,
    sum_univ_eq_sum_five_blocks
      (fun x => ∑ y ∈ S, moment x y)
      P Q R S T hPQ hPR hPS hPT hQR hQS hQT hRS hRT hST huniv,
    sum_univ_eq_sum_five_blocks
      (fun x => ∑ y ∈ T, moment x y)
      P Q R S T hPQ hPR hPS hPT hQR hQS hQT hRS hRT hST huniv]
  rw [sum_block_eq_constant moment P P 0 hPP,
    sum_block_eq_constant moment Q Q 0 hQQ,
    sum_block_eq_constant moment R R 0 hRR,
    sum_block_eq_constant moment S S 0 hSS,
    sum_block_eq_constant moment T T 0 hTT,
    sum_block_eq_constant moment P Q pq hPQ',
    sum_block_eq_constant moment Q P pq hQP',
    sum_block_eq_constant moment P R pr hPR',
    sum_block_eq_constant moment R P pr hRP',
    sum_block_eq_constant moment P S ps hPS',
    sum_block_eq_constant moment S P ps hSP',
    sum_block_eq_constant moment P T pt hPT',
    sum_block_eq_constant moment T P pt hTP',
    sum_block_eq_constant moment Q R qr hQR',
    sum_block_eq_constant moment R Q qr hRQ',
    sum_block_eq_constant moment Q S qs hQS',
    sum_block_eq_constant moment S Q qs hSQ',
    sum_block_eq_constant moment Q T qt hQT',
    sum_block_eq_constant moment T Q qt hTQ',
    sum_block_eq_constant moment R S rs hRS',
    sum_block_eq_constant moment S R rs hSR',
    sum_block_eq_constant moment R T rt hRT',
    sum_block_eq_constant moment T R rt hTR',
    sum_block_eq_constant moment S T st hST',
    sum_block_eq_constant moment T S st hTS']
  rw [hp, hq, hr, hs, ht]
  ring

private lemma mixed_budget_cases
    (a u t d : ℝ)
    (ha : 1 ≤ a) (hu : 1 ≤ u) (ht : 1 ≤ t) (hd : 1 ≤ d)
    (haint : ∃ z : ℤ, a = z) (huint : ∃ z : ℤ, u = z)
    (htint : ∃ z : ℤ, t = z) (hdint : ∃ z : ℤ, d = z)
    (hbudget : 4 * a + 8 * u + 8 * t + 16 * d < 45) :
    d = 1 ∧
      ((a = 1 ∧ u = 1) ∨ (a = 1 ∧ t = 1) ∨
        (u = 1 ∧ t = 1)) := by
  obtain ⟨za, hza⟩ := haint
  obtain ⟨zu, hzu⟩ := huint
  obtain ⟨zt, hzt⟩ := htint
  obtain ⟨zd, hzd⟩ := hdint
  have hza_lower : (1 : ℤ) ≤ za := by exact_mod_cast (hza ▸ ha)
  have hzu_lower : (1 : ℤ) ≤ zu := by exact_mod_cast (hzu ▸ hu)
  have hzt_lower : (1 : ℤ) ≤ zt := by exact_mod_cast (hzt ▸ ht)
  have hzd_lower : (1 : ℤ) ≤ zd := by exact_mod_cast (hzd ▸ hd)
  have hbudgetZ :
      4 * za + 8 * zu + 8 * zt + 16 * zd < (45 : ℤ) := by
    exact_mod_cast (show
      4 * (za : ℝ) + 8 * (zu : ℝ) + 8 * (zt : ℝ) +
        16 * (zd : ℝ) < 45 by
          rw [← hza, ← hzu, ← hzt, ← hzd]
          exact hbudget)
  have hzd_one : zd = 1 := by omega
  have hpairs :
      (za = 1 ∧ zu = 1) ∨ (za = 1 ∧ zt = 1) ∨
        (zu = 1 ∧ zt = 1) := by
    omega
  constructor
  · rw [hzd, hzd_one]
    norm_num
  · rcases hpairs with hp | hp | hp
    · exact Or.inl ⟨by rw [hza, hp.1]; norm_num,
        by rw [hzu, hp.2]; norm_num⟩
    · exact Or.inr (Or.inl ⟨by rw [hza, hp.1]; norm_num,
        by rw [hzt, hp.2]; norm_num⟩)
    · exact Or.inr (Or.inr ⟨by rw [hzu, hp.1]; norm_num,
        by rw [hzt, hp.2]; norm_num⟩)

private lemma stable_three_budget_triangle
    (a b c d e f : ℝ)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hd : 1 ≤ d) (he : 1 ≤ e) (hf : 1 ≤ f)
    (haint : ∃ z : ℤ, a = z) (hbint : ∃ z : ℤ, b = z)
    (hcint : ∃ z : ℤ, c = z) (hdint : ∃ z : ℤ, d = z)
    (heint : ∃ z : ℤ, e = z) (hfint : ∃ z : ℤ, f = z)
    (hbudget :
      4 * a + 4 * b + 4 * c + 8 * d + 8 * e + 8 * f < 45) :
    (a = 1 ∧ b = 1 ∧ d = 1) ∨
      (a = 1 ∧ c = 1 ∧ e = 1) ∨
      (b = 1 ∧ c = 1 ∧ f = 1) ∨
      (d = 1 ∧ e = 1 ∧ f = 1) := by
  obtain ⟨za, hza⟩ := haint
  obtain ⟨zb, hzb⟩ := hbint
  obtain ⟨zc, hzc⟩ := hcint
  obtain ⟨zd, hzd⟩ := hdint
  obtain ⟨ze, hze⟩ := heint
  obtain ⟨zf, hzf⟩ := hfint
  have hza1 : (1 : ℤ) ≤ za := by exact_mod_cast (hza ▸ ha)
  have hzb1 : (1 : ℤ) ≤ zb := by exact_mod_cast (hzb ▸ hb)
  have hzc1 : (1 : ℤ) ≤ zc := by exact_mod_cast (hzc ▸ hc)
  have hzd1 : (1 : ℤ) ≤ zd := by exact_mod_cast (hzd ▸ hd)
  have hze1 : (1 : ℤ) ≤ ze := by exact_mod_cast (hze ▸ he)
  have hzf1 : (1 : ℤ) ≤ zf := by exact_mod_cast (hzf ▸ hf)
  have hbudgetZ :
      4 * za + 4 * zb + 4 * zc + 8 * zd + 8 * ze + 8 * zf <
        (45 : ℤ) := by
    exact_mod_cast (show
      4 * (za : ℝ) + 4 * (zb : ℝ) + 4 * (zc : ℝ) +
          8 * (zd : ℝ) + 8 * (ze : ℝ) + 8 * (zf : ℝ) < 45 by
        rw [← hza, ← hzb, ← hzc, ← hzd, ← hze, ← hzf]
        exact hbudget)
  have hcases :
      (za = 1 ∧ zb = 1 ∧ zd = 1) ∨
        (za = 1 ∧ zc = 1 ∧ ze = 1) ∨
        (zb = 1 ∧ zc = 1 ∧ zf = 1) ∨
        (zd = 1 ∧ ze = 1 ∧ zf = 1) := by
    omega
  rcases hcases with h | h | h | h
  · exact Or.inl ⟨by rw [hza, h.1]; norm_num,
      by rw [hzb, h.2.1]; norm_num,
      by rw [hzd, h.2.2]; norm_num⟩
  · exact Or.inr (Or.inl ⟨by rw [hza, h.1]; norm_num,
      by rw [hzc, h.2.1]; norm_num,
      by rw [hze, h.2.2]; norm_num⟩)
  · exact Or.inr (Or.inr (Or.inl
      ⟨by rw [hzb, h.1]; norm_num,
        by rw [hzc, h.2.1]; norm_num,
        by rw [hzf, h.2.2]; norm_num⟩))
  · exact Or.inr (Or.inr (Or.inr
      ⟨by rw [hzd, h.1]; norm_num,
        by rw [hze, h.2.1]; norm_num,
        by rw [hzf, h.2.2]; norm_num⟩))

private lemma stable_three_budget_adjacent
    (a b c d e f : ℝ)
    (_ha : 1 ≤ a) (_hb : 1 ≤ b) (_hc : 1 ≤ c)
    (_hd : 1 ≤ d) (_he : 1 ≤ e) (_hf : 1 ≤ f)
    (ha_gap : a = 1 ∨ (3 : ℝ) / 2 ≤ a)
    (hb_gap : b = 1 ∨ (3 : ℝ) / 2 ≤ b)
    (hc_gap : c = 1 ∨ (3 : ℝ) / 2 ≤ c)
    (hd_gap : d = 1 ∨ (3 : ℝ) / 2 ≤ d)
    (he_gap : e = 1 ∨ (3 : ℝ) / 2 ≤ e)
    (hf_gap : f = 1 ∨ (3 : ℝ) / 2 ≤ f)
    (hbudget :
      4 * a + 4 * b + 4 * c + 8 * d + 8 * e + 8 * f < 45) :
    (a = 1 ∧ b = 1) ∨ (a = 1 ∧ c = 1) ∨
      (b = 1 ∧ c = 1) ∨ (a = 1 ∧ d = 1) ∨
      (a = 1 ∧ e = 1) ∨ (b = 1 ∧ d = 1) ∨
      (b = 1 ∧ f = 1) ∨ (c = 1 ∧ e = 1) ∨
      (c = 1 ∧ f = 1) ∨ (d = 1 ∧ e = 1) ∨
      (d = 1 ∧ f = 1) ∨ (e = 1 ∧ f = 1) := by
  by_contra hcontra
  push Not at hcontra
  rcases ha_gap with haeq | haheavy <;>
    rcases hb_gap with hbeq | hbheavy <;>
    rcases hc_gap with hceq | hcheavy <;>
    rcases hd_gap with hdeq | hdheavy <;>
    rcases he_gap with heeq | heheavy <;>
    rcases hf_gap with hfeq | hfheavy
  all_goals simp_all <;> nlinarith

private lemma stable_two_singleton_budget_cases
    (a b c d e f v : ℝ)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hd : 1 ≤ d) (he : 1 ≤ e) (hf : 1 ≤ f) (hv : 1 ≤ v)
    (haint : ∃ z : ℤ, a = z) (hbint : ∃ z : ℤ, b = z)
    (hcint : ∃ z : ℤ, c = z) (hdint : ∃ z : ℤ, d = z)
    (heint : ∃ z : ℤ, e = z) (hfint : ∃ z : ℤ, f = z)
    (hvint : ∃ z : ℤ, v = z)
    (hbudget :
      4 * a + 4 * b + 4 * c + 8 * d + 8 * e + 8 * f +
        2 * v < 45) :
    d = 1 ∧ e = 1 ∧ f = 1 ∧
      ((a = 1 ∧ b = 1) ∨
        (a = 2 ∧ b = 1 ∧ c = 1 ∧ (v = 1 ∨ v = 2)) ∨
        (a = 1 ∧ b = 2 ∧ c = 1 ∧ (v = 1 ∨ v = 2))) := by
  obtain ⟨za, hza⟩ := haint
  obtain ⟨zb, hzb⟩ := hbint
  obtain ⟨zc, hzc⟩ := hcint
  obtain ⟨zd, hzd⟩ := hdint
  obtain ⟨ze, hze⟩ := heint
  obtain ⟨zf, hzf⟩ := hfint
  obtain ⟨zv, hzv⟩ := hvint
  have hza1 : (1 : ℤ) ≤ za := by exact_mod_cast (hza ▸ ha)
  have hzb1 : (1 : ℤ) ≤ zb := by exact_mod_cast (hzb ▸ hb)
  have hzc1 : (1 : ℤ) ≤ zc := by exact_mod_cast (hzc ▸ hc)
  have hzd1 : (1 : ℤ) ≤ zd := by exact_mod_cast (hzd ▸ hd)
  have hze1 : (1 : ℤ) ≤ ze := by exact_mod_cast (hze ▸ he)
  have hzf1 : (1 : ℤ) ≤ zf := by exact_mod_cast (hzf ▸ hf)
  have hzv1 : (1 : ℤ) ≤ zv := by exact_mod_cast (hzv ▸ hv)
  have hbudgetZ :
      4 * za + 4 * zb + 4 * zc + 8 * zd + 8 * ze + 8 * zf +
        2 * zv < (45 : ℤ) := by
    exact_mod_cast (show
      4 * (za : ℝ) + 4 * (zb : ℝ) + 4 * (zc : ℝ) +
          8 * (zd : ℝ) + 8 * (ze : ℝ) + 8 * (zf : ℝ) +
            2 * (zv : ℝ) < 45 by
        rw [← hza, ← hzb, ← hzc, ← hzd, ← hze, ← hzf, ← hzv]
        exact hbudget)
  have hzd_eq : zd = 1 := by omega
  have hze_eq : ze = 1 := by omega
  have hzf_eq : zf = 1 := by omega
  have hcases :
      (za = 1 ∧ zb = 1) ∨
        (za = 2 ∧ zb = 1 ∧ zc = 1 ∧ (zv = 1 ∨ zv = 2)) ∨
        (za = 1 ∧ zb = 2 ∧ zc = 1 ∧ (zv = 1 ∨ zv = 2)) := by
    omega
  refine ⟨by rw [hzd, hzd_eq]; norm_num,
    by rw [hze, hze_eq]; norm_num,
    by rw [hzf, hzf_eq]; norm_num, ?_⟩
  rcases hcases with h | h | h
  · exact Or.inl ⟨by rw [hza, h.1]; norm_num,
      by rw [hzb, h.2]; norm_num⟩
  · exact Or.inr (Or.inl
      ⟨by rw [hza, h.1]; norm_num,
        by rw [hzb, h.2.1]; norm_num,
        by rw [hzc, h.2.2.1]; norm_num,
        h.2.2.2.imp
          (fun hv => by rw [hzv, hv]; norm_num)
          (fun hv => by rw [hzv, hv]; norm_num)⟩)
  · exact Or.inr (Or.inr
      ⟨by rw [hza, h.1]; norm_num,
        by rw [hzb, h.2.1]; norm_num,
        by rw [hzc, h.2.2.1]; norm_num,
        h.2.2.2.imp
          (fun hv => by rw [hzv, hv]; norm_num)
          (fun hv => by rw [hzv, hv]; norm_num)⟩)

private lemma stable_two_singleton_gap_cases
    (a b c d e f v : ℝ)
    (ha_gap : a = 1 ∨ (3 : ℝ) / 2 ≤ a)
    (hb_gap : b = 1 ∨ (3 : ℝ) / 2 ≤ b)
    (hc_gap : c = 1 ∨ (3 : ℝ) / 2 ≤ c)
    (hd_gap : d = 1 ∨ (3 : ℝ) / 2 ≤ d)
    (he_gap : e = 1 ∨ (3 : ℝ) / 2 ≤ e)
    (hf_gap : f = 1 ∨ (3 : ℝ) / 2 ≤ f)
    (hv : 1 ≤ v)
    (hbudget :
      4 * a + 4 * b + 4 * c + 8 * d + 8 * e + 8 * f +
        2 * v < 45) :
    (d = 1 ∧ e = 1 ∧ f = 1) ∨
      (d = 1 ∧ e = 1 ∧ (3 : ℝ) / 2 ≤ f ∧
        ((a = 1 ∧ b = 1) ∨ (a = 1 ∧ c = 1) ∨
          (b = 1 ∧ c = 1))) ∨
      (d = 1 ∧ f = 1 ∧ (3 : ℝ) / 2 ≤ e ∧
        ((a = 1 ∧ b = 1) ∨ (a = 1 ∧ c = 1) ∨
          (b = 1 ∧ c = 1))) ∨
      (e = 1 ∧ f = 1 ∧ (3 : ℝ) / 2 ≤ d) := by
  by_contra hcontra
  push Not at hcontra
  rcases ha_gap with haeq | haheavy <;>
    rcases hb_gap with hbeq | hbheavy <;>
    rcases hc_gap with hceq | hcheavy <;>
    rcases hd_gap with hdeq | hdheavy <;>
    rcases he_gap with heeq | heheavy <;>
    rcases hf_gap with hfeq | hfheavy
  all_goals simp_all <;> nlinarith

private lemma skew_two_singleton_budget
    (a u t d e v : ℝ)
    (ha : 1 ≤ a) (hu : 1 ≤ u) (ht : 1 ≤ t)
    (hd : 1 ≤ d) (he : 1 ≤ e) (hv : 1 ≤ v)
    (haint : ∃ z : ℤ, a = z) (huint : ∃ z : ℤ, u = z)
    (htint : ∃ z : ℤ, t = z) (hdint : ∃ z : ℤ, d = z)
    (heint : ∃ z : ℤ, e = z) (hvint : ∃ z : ℤ, v = z)
    (hbudget :
      4 * a + 8 * u + 8 * t + 8 * d + 8 * e + 2 * v < 45) :
    u = 1 ∧ t = 1 ∧ d = 1 ∧ e = 1 := by
  obtain ⟨za, hza⟩ := haint
  obtain ⟨zu, hzu⟩ := huint
  obtain ⟨zt, hzt⟩ := htint
  obtain ⟨zd, hzd⟩ := hdint
  obtain ⟨ze, hze⟩ := heint
  obtain ⟨zv, hzv⟩ := hvint
  have hza1 : (1 : ℤ) ≤ za := by exact_mod_cast (hza ▸ ha)
  have hzu1 : (1 : ℤ) ≤ zu := by exact_mod_cast (hzu ▸ hu)
  have hzt1 : (1 : ℤ) ≤ zt := by exact_mod_cast (hzt ▸ ht)
  have hzd1 : (1 : ℤ) ≤ zd := by exact_mod_cast (hzd ▸ hd)
  have hze1 : (1 : ℤ) ≤ ze := by exact_mod_cast (hze ▸ he)
  have hzv1 : (1 : ℤ) ≤ zv := by exact_mod_cast (hzv ▸ hv)
  have hbudgetZ :
      4 * za + 8 * zu + 8 * zt + 8 * zd + 8 * ze + 2 * zv <
        (45 : ℤ) := by
    exact_mod_cast (show
      4 * (za : ℝ) + 8 * (zu : ℝ) + 8 * (zt : ℝ) +
          8 * (zd : ℝ) + 8 * (ze : ℝ) + 2 * (zv : ℝ) < 45 by
        rw [← hza, ← hzu, ← hzt, ← hzd, ← hze, ← hzv]
        exact hbudget)
  have hzu_eq : zu = 1 := by omega
  have hzt_eq : zt = 1 := by omega
  have hzd_eq : zd = 1 := by omega
  have hze_eq : ze = 1 := by omega
  exact ⟨by rw [hzu, hzu_eq]; norm_num,
    by rw [hzt, hzt_eq]; norm_num,
    by rw [hzd, hzd_eq]; norm_num,
    by rw [hze, hze_eq]; norm_num⟩

private lemma skew_two_singleton_gap_cases
    (a u t d e v : ℝ)
    (ha_gap : a = 1 ∨ (3 : ℝ) / 2 ≤ a)
    (hu_gap : u = 1 ∨ (3 : ℝ) / 2 ≤ u)
    (ht_gap : t = 1 ∨ (3 : ℝ) / 2 ≤ t)
    (hd_gap : d = 1 ∨ (3 : ℝ) / 2 ≤ d)
    (he_gap : e = 1 ∨ (3 : ℝ) / 2 ≤ e)
    (hv_gap : v = 1 ∨ (3 : ℝ) / 2 ≤ v)
    (hbudget :
      4 * a + 8 * u + 8 * t + 8 * d + 8 * e + 2 * v < 45) :
    (d = 1 ∧ e = 1) ∨
      (u = 1 ∧ t = 1 ∧ e = 1 ∧ (3 : ℝ) / 2 ≤ d ∧
        (a = 1 ∨ v = 1)) ∨
      (u = 1 ∧ t = 1 ∧ d = 1 ∧ (3 : ℝ) / 2 ≤ e ∧
        (a = 1 ∨ v = 1)) := by
  by_contra hcontra
  push Not at hcontra
  rcases ha_gap with haeq | haheavy <;>
    rcases hu_gap with hueq | huheavy <;>
    rcases ht_gap with hteq | htheavy <;>
    rcases hd_gap with hdeq | hdheavy <;>
    rcases he_gap with heeq | heheavy <;>
    rcases hv_gap with hveq | hvheavy
  all_goals simp_all <;> nlinarith

lemma trace_sq_three_of_unit_chord
    (z : ℂ) (hz : Complex.normSq z = 1)
    (hchord : Complex.normSq (z - star z) = 1) :
    (z + star z) ^ 2 = 3 := by
  have hprod : z * star z = 1 :=
    PhaseFour.mul_star_eq_one_of_normSq_eq_one hz
  have hchord_star : star (z - star z) = -(z - star z) := by
    rw [star_sub, star_star]
    ring
  have hchord_sq : (z - star z) ^ 2 = -1 := by
    have hnorm :
        star (z - star z) * (z - star z) = (1 : ℂ) := by
      calc
        star (z - star z) * (z - star z) =
            ((Complex.normSq (z - star z) : ℝ) : ℂ) :=
          Complex.normSq_eq_conj_mul_self.symm
        _ = 1 := by rw [hchord]; norm_num
    rw [hchord_star] at hnorm
    linear_combination -hnorm
  calc
    (z + star z) ^ 2 =
        (z - star z) ^ 2 + 4 * (z * star z) := by ring
    _ = (-1 : ℂ) + 4 * 1 := by rw [hchord_sq, hprod]
    _ = 3 := by norm_num

lemma real_offset_eq_trace_of_unit_points
    (x : ℝ) (z : ℂ) (hz : Complex.normSq z = 1)
    (hsub : Complex.normSq (z - (x : ℂ)) = 1)
    (hx : x ≠ 0) :
    (x : ℂ) = z + star z := by
  have hz' : z.re ^ 2 + z.im ^ 2 = 1 := by
    simpa only [Complex.normSq_apply, pow_two] using hz
  have hsub' :
      (z.re - x) ^ 2 + z.im ^ 2 = 1 := by
    simpa only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im, sub_zero, pow_two] using hsub
  have hxtrace : x = 2 * z.re := by
    have hfactor : x * (x - 2 * z.re) = 0 := by
      nlinarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfactor).resolve_left hx)
  apply Complex.ext
  · simp only [Complex.star_def, Complex.ofReal_re, Complex.add_re,
      Complex.conj_re]
    linarith
  · simp

private lemma pair_neg
    {ω : ℂ} (hω : IsPrimitiveRoot ω 7)
    (r : ZMod 7) (z : ℂ) (q : ZMod 7) :
    PhaseFour.pair hω (-r) z q =
      PhaseFour.pair hω r (star z) q := by
  rw [PhaseFour.pair, PhaseFour.pair]
  simp only [neg_neg, star_star]
  ring

private lemma four_mul_eq_neg_three_mul (r : ZMod 7) :
    (4 : ZMod 7) * r = -(r + r + r) := by
  revert r
  decide

private theorem mixed_phase_bound
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    [DecidableEq K]
    (m : ℕ) [NeZero m] [Fact (Nat.Prime 7)]
    [IsCyclotomicExtension {7 * m} ℚ K]
    (hpm : Nat.Coprime 7 m) {β : K} (f : Polynomial ℤ)
    (hβ : ∑ q ∈ Finset.range 7,
        IsCyclotomicExtension.zeta (7 * m) ℚ K ^ q *
          (CyclotomicRepresentation.residuePart 7 q f).eval₂
            (algebraMap ℤ K)
            (IsCyclotomicExtension.zeta (7 * m) ℚ K ^ 7) = β)
    (hβ_real : β ∈ NumberField.maximalRealSubfield K)
    (hβ_upper : house β < (76 : ℝ) / 33)
    (A N B : Finset (ZMod 7)) (r s b₀ : ZMod 7)
    (hrs : r ≠ s)
    (hAeq : A = {r, s}) (hNeq : N = {-r, -s})
    (huniv : insert (0 : ZMod 7) (A ∪ N ∪ B) = Finset.univ)
    (hcoeffA : ∀ x ∈ A,
      Cassels.squarefreeCoeff (K := K) 7 m f x =
        Cassels.squarefreeCoeff (K := K) 7 m f r)
    (hcoeffN : ∀ x ∈ N,
      Cassels.squarefreeCoeff (K := K) 7 m f x =
        Cassels.squarefreeCoeff (K := K) 7 m f (-r))
    (hcoeffB : ∀ x ∈ B,
      Cassels.squarefreeCoeff (K := K) 7 m f x =
        Cassels.squarefreeCoeff (K := K) 7 m f b₀)
    (hA0 : Cassels.squarefreeCoeff (K := K) 7 m f r ≠
      Cassels.squarefreeCoeff (K := K) 7 m f 0)
    (hN0 : Cassels.squarefreeCoeff (K := K) 7 m f (-r) ≠
      Cassels.squarefreeCoeff (K := K) 7 m f 0)
    (hB0 : Cassels.squarefreeCoeff (K := K) 7 m f b₀ ≠
      Cassels.squarefreeCoeff (K := K) 7 m f 0)
    (hAN : Cassels.squarefreeCoeff (K := K) 7 m f r ≠
      Cassels.squarefreeCoeff (K := K) 7 m f (-r))
    (hAB : Cassels.squarefreeCoeff (K := K) 7 m f r ≠
      Cassels.squarefreeCoeff (K := K) 7 m f b₀)
    (hNB : Cassels.squarefreeCoeff (K := K) 7 m f (-r) ≠
      Cassels.squarefreeCoeff (K := K) 7 m f b₀)
    (hBneg : PeriodEnergy.NegationStable B)
    (hbB : b₀ ∈ B)
    (φ : K →+* ℂ) (q : ZMod 7) (hq : q ≠ 0) :
    let z := φ
      (Cassels.squarefreeCoeff (K := K) 7 m f r -
        Cassels.squarefreeCoeff (K := K) 7 m f b₀)
    let a : ℝ :=
      -(φ
        (Cassels.squarefreeCoeff (K := K) 7 m f b₀ -
          Cassels.squarefreeCoeff (K := K) 7 m f 0)).re
    ‖PhaseFour.pair (Cassels.phaseRoot_isPrimitive 7 m φ) r z q +
        PhaseFour.pair (Cassels.phaseRoot_isPrimitive 7 m φ) s z q +
        (a : ℂ)‖ < (76 : ℝ) / 33 := by
  classical
  let coeff : ZMod 7 → K :=
    Cassels.squarefreeCoeff (K := K) 7 m f
  let diff : ZMod 7 → K := fun x => coeff x - coeff 0
  let x₀ : K := coeff b₀ - coeff 0
  let δ : K := coeff r - coeff b₀
  let hω := Cassels.phaseRoot_isPrimitive 7 m φ
  let χ : AddChar (ZMod 7) ℂ :=
    AddChar.zmodChar 7 hω.pow_eq_one
  let z : ℂ := φ δ
  let a : ℝ := -(φ x₀).re
  have hnbB : -b₀ ∈ B := (hBneg b₀).mpr hbB
  have hstarδ : star z = φ (coeff (-r) - coeff b₀) := by
    have h :=
      Cassels.star_embedding_squarefreeCoeff_sub_eq_neg_of_real
        7 m hpm f hβ hβ_real φ r b₀
    change star (φ δ) = φ (coeff (-r) - coeff (-b₀)) at h
    rw [show coeff (-b₀) = coeff b₀ by
      simpa only [coeff] using hcoeffB (-b₀) hnbB] at h
    exact h
  have hx₀real : star (φ x₀) = φ x₀ := by
    have h :=
      Cassels.star_embedding_squarefreeCoeff_sub_eq_neg_of_real
        7 m hpm f hβ hβ_real φ b₀ 0
    change star (φ x₀) = φ (coeff (-b₀) - coeff (-0)) at h
    simpa only [neg_zero, hcoeffB (-b₀) hnbB, coeff] using h
  have hx₀_ofReal : φ x₀ = (((φ x₀).re : ℝ) : ℂ) := by
    change (starRingEnd ℂ) (φ x₀) = φ x₀ at hx₀real
    exact (Complex.conj_eq_iff_re.mp hx₀real).symm
  have hzeroA : (0 : ZMod 7) ∉ A := by
    intro h0
    exact hA0 (hcoeffA 0 h0).symm
  have hzeroN : (0 : ZMod 7) ∉ N := by
    intro h0
    exact hN0 (hcoeffN 0 h0).symm
  have hzeroB : (0 : ZMod 7) ∉ B := by
    intro h0
    exact hB0 (hcoeffB 0 h0).symm
  have hANdisj : Disjoint A N := by
    rw [Finset.disjoint_left]
    intro t htA htN
    exact hAN ((hcoeffA t htA).symm.trans (hcoeffN t htN))
  have hABdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro t htA htB
    exact hAB ((hcoeffA t htA).symm.trans (hcoeffB t htB))
  have hNBdisj : Disjoint N B := by
    rw [Finset.disjoint_left]
    intro t htN htB
    exact hNB ((hcoeffN t htN).symm.trans (hcoeffB t htB))
  have hANBdisj : Disjoint (A ∪ N) B :=
    Finset.disjoint_union_left.mpr ⟨hABdisj, hNBdisj⟩
  have hzeroU : (0 : ZMod 7) ∉ A ∪ N ∪ B := by
    simp only [Finset.mem_union, not_or]
    exact ⟨⟨hzeroA, hzeroN⟩, hzeroB⟩
  have hchars :
      (∑ t ∈ A, χ (-(t * q))) +
          (∑ t ∈ N, χ (-(t * q))) +
            ∑ t ∈ B, χ (-(t * q)) = -1 := by
    have htotal :=
      SmallSevenExceptional.sum_zmodChar_mul_eq_zero hω q hq
    change (∑ t : ZMod 7, χ (-(t * q))) = 0 at htotal
    rw [← huniv, Finset.sum_insert hzeroU,
      Finset.sum_union hANBdisj, Finset.sum_union hANdisj] at htotal
    have hchar0 : χ (-(0 * q)) = 1 := by simp
    rw [hchar0] at htotal
    linear_combination htotal
  have hdiffA (t : ZMod 7) (ht : t ∈ A) :
      diff t = x₀ + δ := by
    dsimp only [diff, x₀, δ]
    rw [show coeff t = coeff r by
      simpa only [coeff] using hcoeffA t ht]
    ring
  have hdiffN (t : ZMod 7) (ht : t ∈ N) :
      φ (diff t) = φ x₀ + star z := by
    have htc : coeff t = coeff (-r) := by
      simpa only [coeff] using hcoeffN t ht
    dsimp only [diff]
    rw [htc, hstarδ]
    simp only [map_sub]
    dsimp only [x₀]
    simp only [map_sub]
    ring
  have hdiffB (t : ZMod 7) (ht : t ∈ B) :
      diff t = x₀ := by
    dsimp only [diff, x₀]
    rw [show coeff t = coeff b₀ by
      simpa only [coeff] using hcoeffB t ht]
  have hsumA :
      (∑ t ∈ A, χ (-(t * q)) * φ (diff t)) =
        (∑ t ∈ A, χ (-(t * q))) * φ x₀ +
          PhaseFour.phase hω r z q +
          PhaseFour.phase hω s z q := by
    calc
      (∑ t ∈ A, χ (-(t * q)) * φ (diff t)) =
          ∑ t ∈ A,
            (χ (-(t * q)) * φ x₀ +
              χ (-(t * q)) * z) := by
            apply Finset.sum_congr rfl
            intro t ht
            rw [hdiffA t ht, map_add]
            dsimp only [z, δ]
            ring
      _ = (∑ t ∈ A, χ (-(t * q))) * φ x₀ +
            ∑ t ∈ A, χ (-(t * q)) * z := by
          rw [Finset.sum_add_distrib, Finset.sum_mul]
      _ = _ := by
        rw [hAeq]
        simp [hrs, PhaseFour.phase, χ]
        ring
  have hsumN :
      (∑ t ∈ N, χ (-(t * q)) * φ (diff t)) =
        (∑ t ∈ N, χ (-(t * q))) * φ x₀ +
          PhaseFour.phase hω (-r) (star z) q +
          PhaseFour.phase hω (-s) (star z) q := by
    calc
      (∑ t ∈ N, χ (-(t * q)) * φ (diff t)) =
          ∑ t ∈ N,
            (χ (-(t * q)) * φ x₀ +
              χ (-(t * q)) * star z) := by
            apply Finset.sum_congr rfl
            intro t ht
            rw [hdiffN t ht]
            ring
      _ = (∑ t ∈ N, χ (-(t * q))) * φ x₀ +
            ∑ t ∈ N, χ (-(t * q)) * star z := by
          rw [Finset.sum_add_distrib, Finset.sum_mul]
      _ = _ := by
        rw [hNeq]
        have hneg : -r ≠ -s := fun h => hrs (neg_injective h)
        simp [hneg, PhaseFour.phase, χ]
        ring
  have hsumB :
      (∑ t ∈ B, χ (-(t * q)) * φ (diff t)) =
        (∑ t ∈ B, χ (-(t * q))) * φ x₀ := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro t ht
    rw [hdiffB t ht]
  obtain ⟨hk, hembed⟩ :=
    SquarefreeLargeOrbit.embedding_shifted_squarefreePhaseAut_eq_difference_fourier
      7 m hpm f hβ φ 0 q hq
  change φ (Cassels.squarefreePhaseAut 7 m hpm
      (q + Cassels.excludedPhase 7 m) hk β) =
    ∑ t : ZMod 7, χ (-(t * q)) * φ (diff t) at hembed
  have hfourier :
      (∑ t : ZMod 7, χ (-(t * q)) * φ (diff t)) =
        PhaseFour.pair hω r z q + PhaseFour.pair hω s z q -
          φ x₀ := by
    rw [← huniv, Finset.sum_insert hzeroU,
      Finset.sum_union hANBdisj, Finset.sum_union hANdisj,
      hsumA, hsumN, hsumB]
    have hdiff0 : diff 0 = 0 := by
      dsimp only [diff]
      ring
    rw [hdiff0, map_zero, mul_zero, zero_add]
    rw [PhaseFour.pair, PhaseFour.pair]
    linear_combination (φ x₀) * hchars
  have hbound :
      ‖PhaseFour.pair hω r z q + PhaseFour.pair hω s z q -
          φ x₀‖ < (76 : ℝ) / 33 := by
    rw [← hfourier, ← hembed]
    exact
      (NumberField.norm_embedding_le_house
        (Cassels.squarefreePhaseAut 7 m hpm
          (q + Cassels.excludedPhase 7 m) hk β) φ).trans_lt
        (by simpa only [Helpers.house_algEquiv] using hβ_upper)
  change ‖PhaseFour.pair hω r z q +
      PhaseFour.pair hω s z q + (a : ℂ)‖ < (76 : ℝ) / 33
  have haC : (a : ℂ) = -φ x₀ := by
    dsimp only [a]
    rw [hx₀_ofReal]
    norm_num
  rw [haC]
  simpa only [sub_eq_add_neg] using hbound

theorem mixed_four_block_moment_cases
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    [DecidableEq K]
    (m : ℕ) [NeZero m] [Fact (Nat.Prime 7)]
    [IsCyclotomicExtension {7 * m} ℚ K]
    (hpm : Nat.Coprime 7 m)
    {β : K} (f : Polynomial ℤ)
    (hβ : ∑ q ∈ Finset.range 7,
        IsCyclotomicExtension.zeta (7 * m) ℚ K ^ q *
          (CyclotomicRepresentation.residuePart 7 q f).eval₂
            (algebraMap ℤ K)
            (IsCyclotomicExtension.zeta (7 * m) ℚ K ^ 7) = β)
    (hβ_real : β ∈ NumberField.maximalRealSubfield K)
    (ι : K →+* ℂ)
    (hM : (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
      ∑ g : K ≃ₐ[ℚ] K, ‖ι (g β)‖ ^ 2 < (15 : ℝ) / 4)
    (A N B : Finset (ZMod 7)) (r b₀ : ZMod 7)
    (hbB : b₀ ∈ B)
    (hAcard : A.card = 2) (hNcard : N.card = 2)
    (hBcard : B.card = 2)
    (hBneg : PeriodEnergy.NegationStable B)
    (huniv : insert (0 : ZMod 7) (A ∪ N ∪ B) = Finset.univ)
    (hcoeffA : ∀ x ∈ A,
      Cassels.squarefreeCoeff (K := K) 7 m f x =
        Cassels.squarefreeCoeff (K := K) 7 m f r)
    (hcoeffN : ∀ x ∈ N,
      Cassels.squarefreeCoeff (K := K) 7 m f x =
        Cassels.squarefreeCoeff (K := K) 7 m f (-r))
    (hcoeffB : ∀ x ∈ B,
      Cassels.squarefreeCoeff (K := K) 7 m f x =
        Cassels.squarefreeCoeff (K := K) 7 m f b₀)
    (hA0 : Cassels.squarefreeCoeff (K := K) 7 m f r ≠
      Cassels.squarefreeCoeff (K := K) 7 m f 0)
    (hN0 : Cassels.squarefreeCoeff (K := K) 7 m f (-r) ≠
      Cassels.squarefreeCoeff (K := K) 7 m f 0)
    (hB0 : Cassels.squarefreeCoeff (K := K) 7 m f b₀ ≠
      Cassels.squarefreeCoeff (K := K) 7 m f 0)
    (hAN : Cassels.squarefreeCoeff (K := K) 7 m f r ≠
      Cassels.squarefreeCoeff (K := K) 7 m f (-r))
    (hAB : Cassels.squarefreeCoeff (K := K) 7 m f r ≠
      Cassels.squarefreeCoeff (K := K) 7 m f b₀)
    (hNB : Cassels.squarefreeCoeff (K := K) 7 m f (-r) ≠
      Cassels.squarefreeCoeff (K := K) 7 m f b₀) :
    let coeff : ZMod 7 → K :=
      Cassels.squarefreeCoeff (K := K) 7 m f
    let moment : ZMod 7 → ZMod 7 → ℝ := fun x y =>
      (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
        ∑ g : K ≃ₐ[ℚ] K, ‖ι (g (coeff x - coeff y))‖ ^ 2
    4 * moment b₀ 0 + 8 * moment r 0 +
      8 * moment r (-r) + 16 * moment r b₀ < 45 := by
  classical
  letI : IsGalois ℚ K :=
    IsCyclotomicExtension.isGalois {7 * m} ℚ K
  let G := K ≃ₐ[ℚ] K
  let coeff : ZMod 7 → K :=
    Cassels.squarefreeCoeff (K := K) 7 m f
  let moment : ZMod 7 → ZMod 7 → ℝ := fun x y =>
    (Fintype.card G : ℝ)⁻¹ *
      ∑ g : G, ‖ι (g (coeff x - coeff y))‖ ^ 2
  let Z : Finset (ZMod 7) := {0}
  let a : ℝ := moment b₀ 0
  let u : ℝ := moment r 0
  let t : ℝ := moment r (-r)
  let d : ℝ := moment r b₀
  have hsymm (x y : ZMod 7) : moment x y = moment y x := by
    dsimp only [moment]
    congr 1
    apply Finset.sum_congr rfl
    intro g _
    rw [show coeff x - coeff y = -(coeff y - coeff x) by ring,
      map_neg, map_neg, norm_neg]
  have hnegmoment (x y : ZMod 7) :
      moment (-x) (-y) = moment x y := by
    have h :=
      Cassels.squarefreeCoeff_sub_moment_neg_eq_of_real
        7 m hpm f hβ hβ_real ι x y
    simpa only [moment, coeff, G] using h
  have hZA : Disjoint Z A := by
    rw [Finset.disjoint_left]
    intro x hxZ hxA
    have hx0 : x = 0 := Finset.mem_singleton.mp hxZ
    subst x
    exact hA0 (hcoeffA 0 hxA).symm
  have hZN : Disjoint Z N := by
    rw [Finset.disjoint_left]
    intro x hxZ hxN
    have hx0 : x = 0 := Finset.mem_singleton.mp hxZ
    subst x
    exact hN0 (hcoeffN 0 hxN).symm
  have hZB : Disjoint Z B := by
    rw [Finset.disjoint_left]
    intro x hxZ hxB
    have hx0 : x = 0 := Finset.mem_singleton.mp hxZ
    subst x
    exact hB0 (hcoeffB 0 hxB).symm
  have hANdisj : Disjoint A N := by
    rw [Finset.disjoint_left]
    intro x hxA hxN
    exact hAN ((hcoeffA x hxA).symm.trans (hcoeffN x hxN))
  have hABdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    exact hAB ((hcoeffA x hxA).symm.trans (hcoeffB x hxB))
  have hNBdisj : Disjoint N B := by
    rw [Finset.disjoint_left]
    intro x hxN hxB
    exact hNB ((hcoeffN x hxN).symm.trans (hcoeffB x hxB))
  have huniv' : Z ∪ A ∪ N ∪ B = Finset.univ := by
    rw [← huniv]
    ext x
    simp [Z]
  have hzero (x y : ZMod 7) (hxy : coeff x = coeff y) :
      moment x y = 0 := by
    dsimp only [moment]
    rw [hxy, sub_self]
    simp
  have hZZ : ∀ x ∈ Z, ∀ y ∈ Z, moment x y = 0 := by
    intro x hx y hy
    rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]
    exact hzero 0 0 rfl
  have hAA : ∀ x ∈ A, ∀ y ∈ A, moment x y = 0 := by
    intro x hx y hy
    apply hzero
    simpa only [coeff] using
      (hcoeffA x hx).trans (hcoeffA y hy).symm
  have hNN : ∀ x ∈ N, ∀ y ∈ N, moment x y = 0 := by
    intro x hx y hy
    apply hzero
    simpa only [coeff] using
      (hcoeffN x hx).trans (hcoeffN y hy).symm
  have hBB : ∀ x ∈ B, ∀ y ∈ B, moment x y = 0 := by
    intro x hx y hy
    apply hzero
    simpa only [coeff] using
      (hcoeffB x hx).trans (hcoeffB y hy).symm
  have hZAconst : ∀ x ∈ Z, ∀ y ∈ A, moment x y = u := by
    intro x hx y hy
    rw [Finset.mem_singleton.mp hx, hsymm]
    have hyc : coeff y = coeff r := by
      simpa only [coeff] using hcoeffA y hy
    dsimp only [u, moment]
    rw [hyc]
  have hAZconst : ∀ x ∈ A, ∀ y ∈ Z, moment x y = u := by
    intro x hx y hy
    exact (hsymm x y).trans (hZAconst y hy x hx)
  have hZNconst : ∀ x ∈ Z, ∀ y ∈ N, moment x y = u := by
    intro x hx y hy
    rw [Finset.mem_singleton.mp hx, hsymm]
    have hyc : coeff y = coeff (-r) := by
      simpa only [coeff] using hcoeffN y hy
    dsimp only [u, moment]
    rw [hyc]
    simpa only [neg_zero] using hnegmoment r 0
  have hNZconst : ∀ x ∈ N, ∀ y ∈ Z, moment x y = u := by
    intro x hx y hy
    exact (hsymm x y).trans (hZNconst y hy x hx)
  have hZBconst : ∀ x ∈ Z, ∀ y ∈ B, moment x y = a := by
    intro x hx y hy
    rw [Finset.mem_singleton.mp hx, hsymm]
    have hyc : coeff y = coeff b₀ := by
      simpa only [coeff] using hcoeffB y hy
    dsimp only [a, moment]
    rw [hyc]
  have hBZconst : ∀ x ∈ B, ∀ y ∈ Z, moment x y = a := by
    intro x hx y hy
    exact (hsymm x y).trans (hZBconst y hy x hx)
  have hANconst : ∀ x ∈ A, ∀ y ∈ N, moment x y = t := by
    intro x hx y hy
    have hxc : coeff x = coeff r := by
      simpa only [coeff] using hcoeffA x hx
    have hyc : coeff y = coeff (-r) := by
      simpa only [coeff] using hcoeffN y hy
    dsimp only [t, moment]
    rw [hxc, hyc]
  have hNAconst : ∀ x ∈ N, ∀ y ∈ A, moment x y = t := by
    intro x hx y hy
    exact (hsymm x y).trans (hANconst y hy x hx)
  have hABconst : ∀ x ∈ A, ∀ y ∈ B, moment x y = d := by
    intro x hx y hy
    have hxc : coeff x = coeff r := by
      simpa only [coeff] using hcoeffA x hx
    have hyc : coeff y = coeff b₀ := by
      simpa only [coeff] using hcoeffB y hy
    dsimp only [d, moment]
    rw [hxc, hyc]
  have hBAconst : ∀ x ∈ B, ∀ y ∈ A, moment x y = d := by
    intro x hx y hy
    exact (hsymm x y).trans (hABconst y hy x hx)
  have hnbB : -b₀ ∈ B := (hBneg b₀).mpr hbB
  have hNBconst : ∀ x ∈ N, ∀ y ∈ B, moment x y = d := by
    intro x hx y hy
    have hxc : coeff x = coeff (-r) := by
      simpa only [coeff] using hcoeffN x hx
    have hyc : coeff y = coeff b₀ := by
      simpa only [coeff] using hcoeffB y hy
    have hnbc : coeff (-b₀) = coeff b₀ := by
      simpa only [coeff] using hcoeffB (-b₀) hnbB
    calc
      moment x y = moment (-r) (-b₀) := by
        dsimp only [moment]
        rw [hxc, hyc, hnbc]
      _ = moment r b₀ := hnegmoment r b₀
      _ = d := rfl
  have hBNconst : ∀ x ∈ B, ∀ y ∈ N, moment x y = d := by
    intro x hx y hy
    exact (hsymm x y).trans (hNBconst y hy x hx)
  have hsum :=
    mixed_four_block_sum moment Z A N B hZA hZN hZB
      hANdisj hABdisj hNBdisj huniv' (by simp [Z])
      hAcard hNcard hBcard a u t d hZZ hAA hNN hBB
      hZAconst hAZconst hZNconst hNZconst hZBconst hBZconst
      hANconst hNAconst hABconst hBAconst hNBconst hBNconst
  have htotal :
      12 * ((Fintype.card G : ℝ)⁻¹ *
          ∑ g : G, ‖ι (g β)‖ ^ 2) =
        ∑ x : ZMod 7, ∑ y : ZMod 7, moment x y := by
    have h :=
      Cassels.squarefree_absolute_moment_pairwise
        7 m hpm f hβ ι
    norm_num at h
    simpa only [moment, coeff, G, map_sub] using h
  have hbudget : 4 * a + 8 * u + 8 * t + 16 * d < 45 := by
    rw [← hsum, ← htotal]
    change (Fintype.card G : ℝ)⁻¹ *
      ∑ g : G, ‖ι (g β)‖ ^ 2 < (15 : ℝ) / 4 at hM
    nlinarith
  exact hbudget

theorem no_mixed_four_block_fibers
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    [DecidableEq K]
    (m : ℕ) [NeZero m] [Fact (Nat.Prime 7)]
    [IsCyclotomicExtension {7 * m} ℚ K]
    (hpm : Nat.Coprime 7 m)
    {β : K} (f : Polynomial ℤ)
    (hβ : ∑ q ∈ Finset.range 7,
        IsCyclotomicExtension.zeta (7 * m) ℚ K ^ q *
          (CyclotomicRepresentation.residuePart 7 q f).eval₂
            (algebraMap ℤ K)
            (IsCyclotomicExtension.zeta (7 * m) ℚ K ^ 7) = β)
    (hβ_real : β ∈ NumberField.maximalRealSubfield K)
    (hβ_upper : house β < (76 : ℝ) / 33)
    (ι : K →+* ℂ)
    (hM : (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
      ∑ g : K ≃ₐ[ℚ] K, ‖ι (g β)‖ ^ 2 < (15 : ℝ) / 4)
    (A N B : Finset (ZMod 7)) (r s b₀ : ZMod 7)
    (hr0 : r ≠ 0) (hrs : r ≠ s)
    (hsratio : s = 3 * r ∨ s = 4 * r)
    (hAeq : A = {r, s}) (hNeq : N = {-r, -s})
    (hbB : b₀ ∈ B)
    (hAcard : A.card = 2) (hNcard : N.card = 2)
    (hBcard : B.card = 2)
    (hBneg : PeriodEnergy.NegationStable B)
    (huniv : insert (0 : ZMod 7) (A ∪ N ∪ B) = Finset.univ)
    (hcoeffA : ∀ x ∈ A,
      Cassels.squarefreeCoeff (K := K) 7 m f x =
        Cassels.squarefreeCoeff (K := K) 7 m f r)
    (hcoeffN : ∀ x ∈ N,
      Cassels.squarefreeCoeff (K := K) 7 m f x =
        Cassels.squarefreeCoeff (K := K) 7 m f (-r))
    (hcoeffB : ∀ x ∈ B,
      Cassels.squarefreeCoeff (K := K) 7 m f x =
        Cassels.squarefreeCoeff (K := K) 7 m f b₀)
    (hA0 : Cassels.squarefreeCoeff (K := K) 7 m f r ≠
      Cassels.squarefreeCoeff (K := K) 7 m f 0)
    (hN0 : Cassels.squarefreeCoeff (K := K) 7 m f (-r) ≠
      Cassels.squarefreeCoeff (K := K) 7 m f 0)
    (hB0 : Cassels.squarefreeCoeff (K := K) 7 m f b₀ ≠
      Cassels.squarefreeCoeff (K := K) 7 m f 0)
    (hAN : Cassels.squarefreeCoeff (K := K) 7 m f r ≠
      Cassels.squarefreeCoeff (K := K) 7 m f (-r))
    (hAB : Cassels.squarefreeCoeff (K := K) 7 m f r ≠
      Cassels.squarefreeCoeff (K := K) 7 m f b₀)
    (hNB : Cassels.squarefreeCoeff (K := K) 7 m f (-r) ≠
      Cassels.squarefreeCoeff (K := K) 7 m f b₀) :
    False := by
  classical
  letI : IsGalois ℚ K :=
    IsCyclotomicExtension.isGalois {7 * m} ℚ K
  let G := K ≃ₐ[ℚ] K
  let coeff : ZMod 7 → K :=
    Cassels.squarefreeCoeff (K := K) 7 m f
  let moment : ZMod 7 → ZMod 7 → ℝ := fun x y =>
    (Fintype.card G : ℝ)⁻¹ *
      ∑ g : G, ‖ι (g (coeff x - coeff y))‖ ^ 2
  let x₀ : K := coeff b₀ - coeff 0
  let y₀ : K := coeff r - coeff 0
  let δ : K := coeff r - coeff b₀
  have hbudget :=
    mixed_four_block_moment_cases m hpm f hβ hβ_real ι hM
      A N B r b₀ hbB hAcard hNcard hBcard hBneg huniv
      hcoeffA hcoeffN hcoeffB hA0 hN0 hB0 hAN hAB hNB
  change
    4 * moment b₀ 0 + 8 * moment r 0 +
        8 * moment r (-r) + 16 * moment r b₀ < 45 at hbudget
  have hroot (u v : ZMod 7) (huv : coeff u ≠ coeff v)
      (hlt : moment u v < (3 : ℝ) / 2) :
      IsOfFinOrder (coeff u - coeff v) := by
    apply Cassels.isOfFinOrder_of_absolute_moment_lt_three_halves
      (7 * m)
      ((Cassels.squarefreeCoeff_isIntegral (K := K) 7 m f u).sub
        (Cassels.squarefreeCoeff_isIntegral (K := K) 7 m f v))
      (sub_ne_zero.mpr (by simpa only [coeff] using huv)) ι
    simpa only [moment, coeff, G] using hlt
  have hnormSq (φ : K →+* ℂ) (u : K) (hu : IsOfFinOrder u) :
      Complex.normSq (φ u) = 1 := by
    rw [Complex.normSq_eq_norm_sq,
      RootGeometry.embedding_norm_eq_one_of_isOfFinOrder φ hu]
    norm_num
  have hnbB : -b₀ ∈ B := (hBneg b₀).mpr hbB
  have hxstar (φ : K →+* ℂ) : star (φ x₀) = φ x₀ := by
    have h :=
      Cassels.star_embedding_squarefreeCoeff_sub_eq_neg_of_real
        7 m hpm f hβ hβ_real φ b₀ 0
    change star (φ x₀) = φ (coeff (-b₀) - coeff (-0)) at h
    rw [neg_zero] at h
    rw [show coeff (-b₀) = coeff b₀ by
      simpa only [coeff] using hcoeffB (-b₀) hnbB] at h
    exact h
  have hystar (φ : K →+* ℂ) :
      star (φ y₀) = φ (coeff (-r) - coeff 0) := by
    have h :=
      Cassels.star_embedding_squarefreeCoeff_sub_eq_neg_of_real
        7 m hpm f hβ hβ_real φ r 0
    simpa only [y₀, coeff, neg_zero] using h
  have hδstar (φ : K →+* ℂ) :
      star (φ δ) = φ (coeff (-r) - coeff b₀) := by
    have h :=
      Cassels.star_embedding_squarefreeCoeff_sub_eq_neg_of_real
        7 m hpm f hβ hβ_real φ r b₀
    change star (φ δ) = φ (coeff (-r) - coeff (-b₀)) at h
    rw [show coeff (-b₀) = coeff b₀ by
      simpa only [coeff] using hcoeffB (-b₀) hnbB] at h
    exact h
  have hphase (φ : K →+* ℂ) (q : ZMod 7) (hq : q ≠ 0) :
      let z := φ δ
      let a : ℝ := -(φ x₀).re
      ‖PhaseFour.pair (Cassels.phaseRoot_isPrimitive 7 m φ) r z q +
          PhaseFour.pair (Cassels.phaseRoot_isPrimitive 7 m φ) s z q +
          (a : ℂ)‖ < (76 : ℝ) / 33 := by
    simpa only [δ, x₀, coeff] using
      mixed_phase_bound m hpm f hβ hβ_real hβ_upper
        A N B r s b₀ hrs hAeq hNeq huniv
        hcoeffA hcoeffN hcoeffB hA0 hN0 hB0 hAN hAB hNB
        hBneg hbB φ q hq
  have hone_lower (u v : ZMod 7) (huv : coeff u ≠ coeff v) :
      1 ≤ moment u v :=
    OrbitMoments.one_le_absolute_second_moment
      ((Cassels.squarefreeCoeff_isIntegral (K := K) 7 m f u).sub
        (Cassels.squarefreeCoeff_isIntegral (K := K) 7 m f v))
      (sub_ne_zero.mpr (by simpa only [coeff] using huv)) ι
  have ha_lower : 1 ≤ moment b₀ 0 :=
    hone_lower b₀ 0 (by simpa only [coeff] using hB0)
  have hu_lower : 1 ≤ moment r 0 :=
    hone_lower r 0 (by simpa only [coeff] using hA0)
  have ht_lower : 1 ≤ moment r (-r) :=
    hone_lower r (-r) (by simpa only [coeff] using hAN)
  have hd_lower : 1 ≤ moment r b₀ :=
    hone_lower r b₀ (by simpa only [coeff] using hAB)
  have hδ_lt : moment r b₀ < (3 : ℝ) / 2 := by
    by_contra hd
    push Not at hd
    have ha_lt : moment b₀ 0 < (3 : ℝ) / 2 := by
      nlinarith
    have hu_lt : moment r 0 < (3 : ℝ) / 2 := by
      nlinarith
    have ht_lt : moment r (-r) < (3 : ℝ) / 2 := by
      nlinarith
    have hxroot : IsOfFinOrder x₀ := by
      simpa only [x₀] using
        hroot b₀ 0 (by simpa only [coeff] using hB0) ha_lt
    have hyroot : IsOfFinOrder y₀ := by
      simpa only [y₀] using
        hroot r 0 (by simpa only [coeff] using hA0) hu_lt
    have hchordroot :
        IsOfFinOrder (coeff r - coeff (-r)) :=
      hroot r (-r) (by simpa only [coeff] using hAN) ht_lt
    let yneg : K := coeff (-r) - coeff 0
    have hystar' (φ : K →+* ℂ) :
        φ yneg = star (φ y₀) := by
      simpa only [yneg] using (hystar φ).symm
    have hxreal :
        x₀ ∈ NumberField.maximalRealSubfield K := by
      rw [NumberField.mem_maximalRealSubfield_iff]
      exact hxstar
    have hyneg_int : IsIntegral ℤ yneg := by
      exact
        (Cassels.squarefreeCoeff_isIntegral (K := K) 7 m f (-r)).sub
          (Cassels.squarefreeCoeff_isIntegral (K := K) 7 m f 0)
    have hy_int : IsIntegral ℤ y₀ := by
      exact
        (Cassels.squarefreeCoeff_isIntegral (K := K) 7 m f r).sub
          (Cassels.squarefreeCoeff_isIntegral (K := K) 7 m f 0)
    have htrace_sq : (y₀ + yneg) ^ 2 = 3 := by
      apply ι.injective
      simp only [map_pow, map_add, map_ofNat]
      rw [hystar' ι]
      apply trace_sq_three_of_unit_chord
      · exact hnormSq ι y₀ hyroot
      · rw [show ι y₀ - star (ι y₀) =
            ι (coeff r - coeff (-r)) by
          rw [← hystar' ι]
          dsimp only [y₀, yneg]
          simp only [map_sub]
          ring]
        exact hnormSq ι _ hchordroot
    have hd_two :=
      SmallSevenMixed.absolute_moment_sub_eq_two_of_real_root_and_unit_chord
        (7 * m) hxroot hyroot hxreal hystar' (hy_int.add hyneg_int)
          htrace_sq ι
    have hδformula : y₀ - x₀ = δ := by
      dsimp only [y₀, x₀, δ]
      ring
    rw [hδformula] at hd_two
    have hd_eq_two : moment r b₀ = 2 := by
      simpa only [moment, coeff, G, δ] using hd_two
    rw [hd_eq_two] at hbudget
    nlinarith
  have hδroot : IsOfFinOrder δ := by
    simpa only [δ] using
      hroot r b₀ (by simpa only [coeff] using hAB) hδ_lt
  have hd_one : moment r b₀ = 1 := by
    have h :=
      SmallOddSquarefree.absolute_moment_eq_one_of_isOfFinOrder hδroot ι
    simpa only [moment, coeff, G, δ] using h
  have hcases :
      moment b₀ 0 < (3 : ℝ) / 2 ∨
        moment r 0 < (3 : ℝ) / 2 ∨
        moment r (-r) < (3 : ℝ) / 2 := by
    by_contra h
    push Not at h
    rw [hd_one] at hbudget
    nlinarith
  have hxroot_false (hxroot : IsOfFinOrder x₀) : False := by
    have hpoint (g : G) : ‖ι (g y₀)‖ ^ 2 < 1 := by
      let φ : K →+* ℂ := ι.comp g.toRingHom
      let z : ℂ := φ δ
      let a : ℝ := -(φ x₀).re
      let t : ℝ := (z + star z).re
      let w : ℝ := a * t
      have hz : Complex.normSq z = 1 := hnormSq φ δ hδroot
      have hxim : (φ x₀).im = 0 := by
        have h := congrArg Complex.im (hxstar φ)
        simp only [Complex.star_def, Complex.conj_im] at h
        linarith
      have ha_sq : a ^ 2 = 1 := by
        have hxnorm := hnormSq φ x₀ hxroot
        rw [Complex.normSq_apply] at hxnorm
        dsimp only [a]
        nlinarith
      have ht_sq_le : t ^ 2 ≤ 4 := by
        rw [Complex.normSq_apply] at hz
        dsimp only [t]
        simp only [Complex.add_re, Complex.star_def, Complex.conj_re]
        nlinarith [sq_nonneg z.im]
      have hw_sq : w ^ 2 = t ^ 2 := by
        dsimp only [w]
        rw [mul_pow, ha_sq, one_mul]
      have ha3 : a ^ 3 = a := by
        rw [show a ^ 3 = a * a ^ 2 by ring, ha_sq, mul_one]
      have ha4 : a ^ 4 = 1 := by
        rw [show a ^ 4 = (a ^ 2) ^ 2 by ring, ha_sq]
        norm_num
      have hw3 : w ^ 3 = a * t ^ 3 := by
        dsimp only [w]
        rw [mul_pow, ha3]
      have hw4 : w ^ 4 = t ^ 4 := by
        dsimp only [w]
        rw [mul_pow, ha4, one_mul]
      have hw_lower : 1 < w := by
        rcases hsratio with hs | hs
        · have hupper : ∀ q : ZMod 7, q ≠ 0 →
              ‖PhaseFour.pair
                  (Cassels.phaseRoot_isPrimitive 7 m φ) r z q +
                PhaseFour.pair
                  (Cassels.phaseRoot_isPrimitive 7 m φ)
                    (r + r + r) z q + (a : ℂ)‖ <
                (76 : ℝ) / 33 := by
            intro q hq
            have hp := hphase φ q hq
            dsimp only at hp
            rw [hs] at hp
            simpa only [show (3 : ZMod 7) * r = r + r + r by ring]
              using hp
          have hineq :=
            SmallSevenPairPhase.same_coefficient_shifted_fourth_inequality_general
              (Cassels.phaseRoot_isPrimitive 7 m φ) r z hz hr0 a hupper
          change
            196 + 28 * t ^ 2 - 16 * t ^ 4 +
                  4 * a * (13 * t ^ 3 - 63 * t) +
                  6 * a ^ 2 * (28 - 4 * t ^ 2) -
                  8 * a ^ 3 * t + 6 * a ^ 4 ≤
              ((76 : ℝ) / 33) ^ 2 *
                (28 - 4 * t ^ 2 - 4 * a * t + 6 * a ^ 2) at hineq
          simpa only [w] using
            SmallSevenPairPhase.one_lt_mul_of_same_shifted_inequality
              a t ha_sq ht_sq_le hineq
        · have hupper : ∀ q : ZMod 7, q ≠ 0 →
              ‖PhaseFour.pair
                  (Cassels.phaseRoot_isPrimitive 7 m φ) r z q +
                PhaseFour.pair
                  (Cassels.phaseRoot_isPrimitive 7 m φ)
                    (r + r + r) (star z) q + (a : ℂ)‖ <
                (76 : ℝ) / 33 := by
            intro q hq
            have hp := hphase φ q hq
            dsimp only at hp
            rw [hs] at hp
            have hfour :
                (4 : ZMod 7) * r = -(r + r + r) :=
              four_mul_eq_neg_three_mul r
            rw [hfour, pair_neg] at hp
            exact hp
          have hineq :=
            SmallSevenPairPhase.conjugate_coefficient_shifted_fourth_inequality_general
              (Cassels.phaseRoot_isPrimitive 7 m φ) r z hz hr0 a hupper
          change
            308 - 112 * t ^ 2 + 12 * t ^ 4 +
                  4 * a * (21 * t - 8 * t ^ 3) +
                  6 * a ^ 2 * (28 - 4 * t ^ 2) -
                  8 * a ^ 3 * t + 6 * a ^ 4 ≤
              ((76 : ℝ) / 33) ^ 2 *
                (28 - 4 * t ^ 2 - 4 * a * t + 6 * a ^ 2) at hineq
          simpa only [w] using
            SmallSevenPairPhase.one_lt_mul_of_conjugate_shifted_inequality
              a t ha_sq ht_sq_le hineq
      have hyformula : φ y₀ = φ x₀ + z := by
        dsimp only [φ, z, y₀, x₀, δ]
        simp only [map_sub]
        ring
      change ‖φ y₀‖ ^ 2 < 1
      rw [hyformula, ← Complex.normSq_eq_norm_sq]
      have hxreal : φ x₀ = (((φ x₀).re : ℝ) : ℂ) := by
        have hxstarφ := hxstar φ
        change (starRingEnd ℂ) (φ x₀) = φ x₀ at hxstarφ
        exact (Complex.conj_eq_iff_re.mp hxstarφ).symm
      rw [hxreal]
      have hnorm_expand :
          Complex.normSq (((φ x₀).re : ℝ) + z) = 2 - w := by
        rw [Complex.normSq_apply]
        dsimp only [a, t, w]
        simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_add, Complex.star_def,
          Complex.conj_re]
        rw [Complex.normSq_apply] at hz
        nlinarith
      rw [hnorm_expand]
      linarith
    have hsum :
        (∑ g : G, ‖ι (g y₀)‖ ^ 2) <
          ∑ _g : G, (1 : ℝ) := by
      apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
      intro g _
      exact hpoint g
    have hcardpos : 0 < (Fintype.card G : ℝ) := by positivity
    have hu_lt : moment r 0 < 1 := by
      dsimp only [moment]
      have hmul :=
        mul_lt_mul_of_pos_left hsum (inv_pos.mpr hcardpos)
      simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_one, inv_mul_cancel₀ hcardpos.ne'] using hmul
    linarith
  have hchordroot_false
      (hchordroot : IsOfFinOrder (coeff r - coeff (-r))) : False := by
    rcases hsratio with hs | hs
    · have hpoint (g : G) : ‖ι (g y₀)‖ ^ 2 < 1 := by
        let φ : K →+* ℂ := ι.comp g.toRingHom
        let z : ℂ := φ δ
        let a : ℝ := -(φ x₀).re
        let t : ℝ := (z + star z).re
        let w : ℝ := a * t
        have hz : Complex.normSq z = 1 := hnormSq φ δ hδroot
        have hchord : Complex.normSq (z - star z) = 1 := by
          rw [show z - star z = φ (coeff r - coeff (-r)) by
            dsimp only [z, δ]
            rw [hδstar φ]
            simp only [map_sub]
            ring]
          exact hnormSq φ _ hchordroot
        have htrace : (z + star z) ^ 2 = 3 :=
          trace_sq_three_of_unit_chord z hz hchord
        have ht_sq : t ^ 2 = 3 := by
          have h := congrArg Complex.re htrace
          norm_num at h
          dsimp only [t]
          simpa only [pow_two, Complex.mul_re, Complex.add_re,
            Complex.add_im, Complex.star_def, Complex.conj_re,
            Complex.conj_im, add_neg_cancel, mul_zero, sub_zero,
            Complex.ofReal_re] using h
        have ht_cube : t ^ 3 = 3 * t := by
          rw [show t ^ 3 = t * t ^ 2 by ring, ht_sq]
          ring
        have ht_fourth : t ^ 4 = 9 := by
          rw [show t ^ 4 = (t ^ 2) ^ 2 by ring, ht_sq]
          norm_num
        have hw2 : w ^ 2 = 3 * a ^ 2 := by
          dsimp only [w]
          rw [mul_pow, ht_sq]
          ring
        have hw3 : w ^ 3 = 3 * a ^ 3 * t := by
          dsimp only [w]
          rw [mul_pow, ht_cube]
          ring
        have hw4 : w ^ 4 = 9 * a ^ 4 := by
          dsimp only [w]
          rw [mul_pow, ht_fourth]
          ring
        have hupper : ∀ q : ZMod 7, q ≠ 0 →
            ‖PhaseFour.pair
                (Cassels.phaseRoot_isPrimitive 7 m φ) r z q +
              PhaseFour.pair
                (Cassels.phaseRoot_isPrimitive 7 m φ)
                  (r + r + r) z q + (a : ℂ)‖ <
              (76 : ℝ) / 33 := by
          intro q hq
          have hp := hphase φ q hq
          dsimp only at hp
          rw [hs] at hp
          simpa only [show (3 : ZMod 7) * r = r + r + r by ring]
            using hp
        have hineq :=
          SmallSevenPairPhase.same_coefficient_shifted_fourth_inequality_general
            (Cassels.phaseRoot_isPrimitive 7 m φ) r z hz hr0 a hupper
        change
          196 + 28 * t ^ 2 - 16 * t ^ 4 +
                4 * a * (13 * t ^ 3 - 63 * t) +
                6 * a ^ 2 * (28 - 4 * t ^ 2) -
                8 * a ^ 3 * t + 6 * a ^ 4 ≤
            ((76 : ℝ) / 33) ^ 2 *
              (28 - 4 * t ^ 2 - 4 * a * t + 6 * a ^ 2) at hineq
        obtain ⟨hw_pos, hw_lt⟩ := by
          simpa only [w] using
            SmallSevenPairPhase.mul_trace_mem_open_interval_of_same_shifted_inequality
              a t ht_sq hineq
        have hwprod : w * (w - 3) < 0 :=
          mul_neg_of_pos_of_neg hw_pos (by linarith)
        have hyformula : φ y₀ = φ x₀ + z := by
          dsimp only [φ, z, y₀, x₀, δ]
          simp only [map_sub]
          ring
        change ‖φ y₀‖ ^ 2 < 1
        rw [hyformula, ← Complex.normSq_eq_norm_sq]
        have hxreal : φ x₀ = (((φ x₀).re : ℝ) : ℂ) := by
          have hxstarφ := hxstar φ
          change (starRingEnd ℂ) (φ x₀) = φ x₀ at hxstarφ
          exact (Complex.conj_eq_iff_re.mp hxstarφ).symm
        rw [hxreal]
        have hnorm_expand :
            Complex.normSq (((φ x₀).re : ℝ) + z) =
              a ^ 2 + 1 - w := by
          rw [Complex.normSq_apply]
          dsimp only [a, t, w]
          simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re,
            Complex.ofReal_im, zero_add, Complex.star_def,
            Complex.conj_re]
          rw [Complex.normSq_apply] at hz
          nlinarith
        rw [hnorm_expand]
        nlinarith
      have hsum :
          (∑ g : G, ‖ι (g y₀)‖ ^ 2) <
            ∑ _g : G, (1 : ℝ) := by
        apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
        intro g _
        exact hpoint g
      have hcardpos : 0 < (Fintype.card G : ℝ) := by positivity
      have hu_lt : moment r 0 < 1 := by
        dsimp only [moment]
        have hmul :=
          mul_lt_mul_of_pos_left hsum (inv_pos.mpr hcardpos)
        simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          mul_one, inv_mul_cancel₀ hcardpos.ne'] using hmul
      linarith
    · have hpoint (g : G) : ‖ι (g x₀)‖ ^ 2 < 1 := by
        let φ : K →+* ℂ := ι.comp g.toRingHom
        let z : ℂ := φ δ
        let a : ℝ := -(φ x₀).re
        let t : ℝ := (z + star z).re
        let w : ℝ := a * t
        have hz : Complex.normSq z = 1 := hnormSq φ δ hδroot
        have hchord : Complex.normSq (z - star z) = 1 := by
          rw [show z - star z = φ (coeff r - coeff (-r)) by
            dsimp only [z, δ]
            rw [hδstar φ]
            simp only [map_sub]
            ring]
          exact hnormSq φ _ hchordroot
        have htrace : (z + star z) ^ 2 = 3 :=
          trace_sq_three_of_unit_chord z hz hchord
        have ht_sq : t ^ 2 = 3 := by
          have h := congrArg Complex.re htrace
          norm_num at h
          dsimp only [t]
          simpa only [pow_two, Complex.mul_re, Complex.add_re,
            Complex.add_im, Complex.star_def, Complex.conj_re,
            Complex.conj_im, add_neg_cancel, mul_zero, sub_zero,
            Complex.ofReal_re] using h
        have ht_cube : t ^ 3 = 3 * t := by
          rw [show t ^ 3 = t * t ^ 2 by ring, ht_sq]
          ring
        have ht_fourth : t ^ 4 = 9 := by
          rw [show t ^ 4 = (t ^ 2) ^ 2 by ring, ht_sq]
          norm_num
        have hw2 : w ^ 2 = 3 * a ^ 2 := by
          dsimp only [w]
          rw [mul_pow, ht_sq]
          ring
        have hw3 : w ^ 3 = 3 * a ^ 3 * t := by
          dsimp only [w]
          rw [mul_pow, ht_cube]
          ring
        have hw4 : w ^ 4 = 9 * a ^ 4 := by
          dsimp only [w]
          rw [mul_pow, ht_fourth]
          ring
        have hupper : ∀ q : ZMod 7, q ≠ 0 →
            ‖PhaseFour.pair
                (Cassels.phaseRoot_isPrimitive 7 m φ) r z q +
              PhaseFour.pair
                (Cassels.phaseRoot_isPrimitive 7 m φ)
                  (r + r + r) (star z) q + (a : ℂ)‖ <
              (76 : ℝ) / 33 := by
          intro q hq
          have hp := hphase φ q hq
          dsimp only at hp
          rw [hs] at hp
          have hfour :
              (4 : ZMod 7) * r = -(r + r + r) :=
            four_mul_eq_neg_three_mul r
          rw [hfour, pair_neg] at hp
          exact hp
        have hineq :=
          SmallSevenPairPhase.conjugate_coefficient_shifted_fourth_inequality_general
            (Cassels.phaseRoot_isPrimitive 7 m φ) r z hz hr0 a hupper
        change
          308 - 112 * t ^ 2 + 12 * t ^ 4 +
                4 * a * (21 * t - 8 * t ^ 3) +
                6 * a ^ 2 * (28 - 4 * t ^ 2) -
                8 * a ^ 3 * t + 6 * a ^ 4 ≤
            ((76 : ℝ) / 33) ^ 2 *
              (28 - 4 * t ^ 2 - 4 * a * t + 6 * a ^ 2) at hineq
        have hw_lt : w ^ 2 < 3 := by
          simpa only [w] using
            SmallSevenPairPhase.mul_trace_sq_lt_three_of_conjugate_shifted_inequality
              a t ht_sq hineq
        have hxim : (φ x₀).im = 0 := by
          have h := congrArg Complex.im (hxstar φ)
          simp only [Complex.star_def, Complex.conj_im] at h
          linarith
        change ‖φ x₀‖ ^ 2 < 1
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        dsimp only [a] at hw2
        nlinarith
      have hsum :
          (∑ g : G, ‖ι (g x₀)‖ ^ 2) <
            ∑ _g : G, (1 : ℝ) := by
        apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
        intro g _
        exact hpoint g
      have hcardpos : 0 < (Fintype.card G : ℝ) := by positivity
      have ha_lt : moment b₀ 0 < 1 := by
        dsimp only [moment]
        have hmul :=
          mul_lt_mul_of_pos_left hsum (inv_pos.mpr hcardpos)
        simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          mul_one, inv_mul_cancel₀ hcardpos.ne'] using hmul
      linarith
  rcases hcases with hxlt | hylt | htlt
  · apply hxroot_false
    simpa only [x₀] using
      hroot b₀ 0 (by simpa only [coeff] using hB0) hxlt
  · have hyroot : IsOfFinOrder y₀ := by
      simpa only [y₀] using
        hroot r 0 (by simpa only [coeff] using hA0) hylt
    have hpoint (g : G) :
        ‖ι (g x₀)‖ ^ 2 +
            ‖ι (g (coeff r - coeff (-r)))‖ ^ 2 = 4 := by
      let φ : K →+* ℂ := ι.comp g.toRingHom
      have hy : Complex.normSq (φ y₀) = 1 :=
        hnormSq φ y₀ hyroot
      have hδ : Complex.normSq (φ δ) = 1 :=
        hnormSq φ δ hδroot
      have hxne : (φ x₀).re ≠ 0 := by
        intro hre
        have him : (φ x₀).im = 0 := by
          have h := congrArg Complex.im (hxstar φ)
          simp only [Complex.star_def, Complex.conj_im] at h
          linarith
        apply (by simpa only [coeff] using hB0)
        apply sub_eq_zero.mp
        apply φ.injective
        apply Complex.ext
        · simpa only [map_zero, Complex.zero_re] using hre
        · simpa only [map_zero, Complex.zero_im] using him
      have hxtrace : φ x₀ = φ y₀ + star (φ y₀) := by
        have hsub :
            Complex.normSq
              (φ y₀ - (((φ x₀).re : ℝ) : ℂ)) = 1 := by
          have hxreal : φ x₀ = (((φ x₀).re : ℝ) : ℂ) := by
            have hxstarφ := hxstar φ
            change (starRingEnd ℂ) (φ x₀) = φ x₀ at hxstarφ
            exact (Complex.conj_eq_iff_re.mp hxstarφ).symm
          rw [← hxreal]
          rw [show φ y₀ - φ x₀ = φ δ by
            dsimp only [y₀, x₀, δ]
            simp only [map_sub]
            ring]
          exact hδ
        have h :=
          real_offset_eq_trace_of_unit_points
            (φ x₀).re (φ y₀) hy hsub hxne
        have hxreal : φ x₀ = (((φ x₀).re : ℝ) : ℂ) := by
          have hxstarφ := hxstar φ
          change (starRingEnd ℂ) (φ x₀) = φ x₀ at hxstarφ
          exact (Complex.conj_eq_iff_re.mp hxstarφ).symm
        exact hxreal.trans h
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      rw [show ι (g (coeff r - coeff (-r))) =
          φ y₀ - star (φ y₀) by
        change φ (coeff r - coeff (-r)) =
          φ y₀ - star (φ y₀)
        rw [hystar φ]
        dsimp only [y₀]
        simp only [map_sub]
        ring]
      change Complex.normSq (φ x₀) +
        Complex.normSq (φ y₀ - star (φ y₀)) = 4
      rw [hxtrace]
      simp only [Complex.normSq_apply] at hy ⊢
      simp only [Complex.add_re, Complex.add_im, Complex.sub_re,
        Complex.sub_im, Complex.star_def, Complex.conj_re,
        Complex.conj_im, add_neg_cancel]
      nlinarith
    have hsum_relation :
        moment b₀ 0 + moment r (-r) = 4 := by
      dsimp only [moment]
      change
        (Fintype.card G : ℝ)⁻¹ *
              ∑ g : G, ‖ι (g x₀)‖ ^ 2 +
            (Fintype.card G : ℝ)⁻¹ *
              ∑ g : G,
                ‖ι (g (coeff r - coeff (-r)))‖ ^ 2 = 4
      rw [← mul_add, ← Finset.sum_add_distrib]
      simp_rw [hpoint]
      simp
    have htlt' : moment r (-r) < (3 : ℝ) / 2 := by
      rw [hd_one] at hbudget
      nlinarith
    apply hchordroot_false
    exact hroot r (-r) (by simpa only [coeff] using hAN) htlt'
  · apply hchordroot_false
    exact hroot r (-r) (by simpa only [coeff] using hAN) htlt

theorem no_three_stable_pair_fibers
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    [DecidableEq K]
    (m : ℕ) [NeZero m] [Fact (Nat.Prime 7)]
    [IsCyclotomicExtension {7 * m} ℚ K]
    (hpm : Nat.Coprime 7 m)
    {β : K} (f : Polynomial ℤ)
    (hβ : ∑ q ∈ Finset.range 7,
        IsCyclotomicExtension.zeta (7 * m) ℚ K ^ q *
          (CyclotomicRepresentation.residuePart 7 q f).eval₂
            (algebraMap ℤ K)
            (IsCyclotomicExtension.zeta (7 * m) ℚ K ^ 7) = β)
    (hβ_real : β ∈ NumberField.maximalRealSubfield K)
    (ι : K →+* ℂ)
    (hM : (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
      ∑ g : K ≃ₐ[ℚ] K, ‖ι (g β)‖ ^ 2 < (15 : ℝ) / 4)
    (A B C : Finset (ZMod 7)) (a₀ b₀ c₀ : ZMod 7)
    (haA : a₀ ∈ A) (hbB : b₀ ∈ B) (hcC : c₀ ∈ C)
    (hAcard : A.card = 2) (hBcard : B.card = 2)
    (hCcard : C.card = 2)
    (hAneg : PeriodEnergy.NegationStable A)
    (hBneg : PeriodEnergy.NegationStable B)
    (hCneg : PeriodEnergy.NegationStable C)
    (huniv : insert (0 : ZMod 7) (A ∪ B ∪ C) = Finset.univ)
    (hcoeffA : ∀ x ∈ A,
      Cassels.squarefreeCoeff (K := K) 7 m f x =
        Cassels.squarefreeCoeff (K := K) 7 m f a₀)
    (hcoeffB : ∀ x ∈ B,
      Cassels.squarefreeCoeff (K := K) 7 m f x =
        Cassels.squarefreeCoeff (K := K) 7 m f b₀)
    (hcoeffC : ∀ x ∈ C,
      Cassels.squarefreeCoeff (K := K) 7 m f x =
        Cassels.squarefreeCoeff (K := K) 7 m f c₀)
    (hA0 : Cassels.squarefreeCoeff (K := K) 7 m f a₀ ≠
      Cassels.squarefreeCoeff (K := K) 7 m f 0)
    (hB0 : Cassels.squarefreeCoeff (K := K) 7 m f b₀ ≠
      Cassels.squarefreeCoeff (K := K) 7 m f 0)
    (hC0 : Cassels.squarefreeCoeff (K := K) 7 m f c₀ ≠
      Cassels.squarefreeCoeff (K := K) 7 m f 0)
    (hAB : Cassels.squarefreeCoeff (K := K) 7 m f a₀ ≠
      Cassels.squarefreeCoeff (K := K) 7 m f b₀)
    (hAC : Cassels.squarefreeCoeff (K := K) 7 m f a₀ ≠
      Cassels.squarefreeCoeff (K := K) 7 m f c₀)
    (hBC : Cassels.squarefreeCoeff (K := K) 7 m f b₀ ≠
      Cassels.squarefreeCoeff (K := K) 7 m f c₀) :
    False := by
  classical
  letI : IsGalois ℚ K :=
    IsCyclotomicExtension.isGalois {7 * m} ℚ K
  let G := K ≃ₐ[ℚ] K
  let coeff : ZMod 7 → K :=
    Cassels.squarefreeCoeff (K := K) 7 m f
  let moment : ZMod 7 → ZMod 7 → ℝ := fun x y =>
    (Fintype.card G : ℝ)⁻¹ *
      ∑ g : G, ‖ι (g (coeff x - coeff y))‖ ^ 2
  let Z : Finset (ZMod 7) := {0}
  let a : ℝ := moment a₀ 0
  let b : ℝ := moment b₀ 0
  let c : ℝ := moment c₀ 0
  let d : ℝ := moment a₀ b₀
  let e : ℝ := moment a₀ c₀
  let u : ℝ := moment b₀ c₀
  have hsymm (x y : ZMod 7) : moment x y = moment y x := by
    dsimp only [moment]
    congr 1
    apply Finset.sum_congr rfl
    intro g _
    rw [show coeff x - coeff y = -(coeff y - coeff x) by ring,
      map_neg, map_neg, norm_neg]
  have hnegmoment (x y : ZMod 7) :
      moment (-x) (-y) = moment x y := by
    have h :=
      Cassels.squarefreeCoeff_sub_moment_neg_eq_of_real
        7 m hpm f hβ hβ_real ι x y
    simpa only [moment, coeff, G] using h
  have hZA : Disjoint Z A := by
    rw [Finset.disjoint_left]
    intro x hxZ hxA
    rw [Finset.mem_singleton] at hxZ
    subst x
    exact hA0 (by simpa only [coeff] using (hcoeffA 0 hxA).symm)
  have hZB : Disjoint Z B := by
    rw [Finset.disjoint_left]
    intro x hxZ hxB
    rw [Finset.mem_singleton] at hxZ
    subst x
    exact hB0 (by simpa only [coeff] using (hcoeffB 0 hxB).symm)
  have hZC : Disjoint Z C := by
    rw [Finset.disjoint_left]
    intro x hxZ hxC
    rw [Finset.mem_singleton] at hxZ
    subst x
    exact hC0 (by simpa only [coeff] using (hcoeffC 0 hxC).symm)
  have hABdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    apply hAB
    exact (by simpa only [coeff] using
      (hcoeffA x hxA).symm.trans (hcoeffB x hxB))
  have hACdisj : Disjoint A C := by
    rw [Finset.disjoint_left]
    intro x hxA hxC
    apply hAC
    exact (by simpa only [coeff] using
      (hcoeffA x hxA).symm.trans (hcoeffC x hxC))
  have hBCdisj : Disjoint B C := by
    rw [Finset.disjoint_left]
    intro x hxB hxC
    apply hBC
    exact (by simpa only [coeff] using
      (hcoeffB x hxB).symm.trans (hcoeffC x hxC))
  have huniv' : Z ∪ A ∪ B ∪ C ∪ ∅ = Finset.univ := by
    rw [← huniv]
    ext x
    simp [Z]
  have hzero (x y : ZMod 7) (hxy : coeff x = coeff y) :
      moment x y = 0 := by
    dsimp only [moment]
    rw [hxy, sub_self]
    simp
  have hZZ : ∀ x ∈ Z, ∀ y ∈ Z, moment x y = 0 := by
    intro x hx y hy
    rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]
    exact hzero 0 0 rfl
  have hAA : ∀ x ∈ A, ∀ y ∈ A, moment x y = 0 := by
    intro x hx y hy
    apply hzero
    simpa only [coeff] using
      (hcoeffA x hx).trans (hcoeffA y hy).symm
  have hBB : ∀ x ∈ B, ∀ y ∈ B, moment x y = 0 := by
    intro x hx y hy
    apply hzero
    simpa only [coeff] using
      (hcoeffB x hx).trans (hcoeffB y hy).symm
  have hCC : ∀ x ∈ C, ∀ y ∈ C, moment x y = 0 := by
    intro x hx y hy
    apply hzero
    simpa only [coeff] using
      (hcoeffC x hx).trans (hcoeffC y hy).symm
  have hconst
      (P Q : Finset (ZMod 7)) (p q : ZMod 7)
      (hp : ∀ x ∈ P, coeff x = coeff p)
      (hq : ∀ x ∈ Q, coeff x = coeff q) :
      ∀ x ∈ P, ∀ y ∈ Q, moment x y = moment p q := by
    intro x hx y hy
    dsimp only [moment]
    rw [hp x hx, hq y hy]
  have hZcoeff : ∀ x ∈ Z, coeff x = coeff 0 := by
    intro x hx
    rw [Finset.mem_singleton.mp hx]
  have hAcoeff : ∀ x ∈ A, coeff x = coeff a₀ := by
    intro x hx
    simpa only [coeff] using hcoeffA x hx
  have hBcoeff : ∀ x ∈ B, coeff x = coeff b₀ := by
    intro x hx
    simpa only [coeff] using hcoeffB x hx
  have hCcoeff : ∀ x ∈ C, coeff x = coeff c₀ := by
    intro x hx
    simpa only [coeff] using hcoeffC x hx
  have hsum :=
    five_block_pair_sum moment Z A B C ∅
      hZA hZB hZC (by simp) hABdisj hACdisj (by simp)
      hBCdisj (by simp) (by simp) huniv'
      1 2 2 2 0 (by simp [Z]) hAcard hBcard hCcard (by simp)
      a b c 0 d e 0 u 0 0
      hZZ hAA hBB hCC (by simp)
      (by
        intro x hx y hy
        exact (hsymm x y).trans
          (hconst A Z a₀ 0 hAcoeff hZcoeff y hy x hx))
      (by
        intro x hx y hy
        exact hconst A Z a₀ 0 hAcoeff hZcoeff x hx y hy)
      (by
        intro x hx y hy
        exact (hsymm x y).trans
          (hconst B Z b₀ 0 hBcoeff hZcoeff y hy x hx))
      (by
        intro x hx y hy
        exact hconst B Z b₀ 0 hBcoeff hZcoeff x hx y hy)
      (by
        intro x hx y hy
        exact (hsymm x y).trans
          (hconst C Z c₀ 0 hCcoeff hZcoeff y hy x hx))
      (by
        intro x hx y hy
        exact hconst C Z c₀ 0 hCcoeff hZcoeff x hx y hy)
      (by simp) (by simp)
      (hconst A B a₀ b₀ hAcoeff hBcoeff)
      (by
        intro x hx y hy
        exact (hsymm x y).trans
          (hconst A B a₀ b₀ hAcoeff hBcoeff y hy x hx))
      (hconst A C a₀ c₀ hAcoeff hCcoeff)
      (by
        intro x hx y hy
        exact (hsymm x y).trans
          (hconst A C a₀ c₀ hAcoeff hCcoeff y hy x hx))
      (by simp) (by simp)
      (hconst B C b₀ c₀ hBcoeff hCcoeff)
      (by
        intro x hx y hy
        exact (hsymm x y).trans
          (hconst B C b₀ c₀ hBcoeff hCcoeff y hy x hx))
      (by simp) (by simp) (by simp) (by simp)
  have hsum' :
      (∑ x : ZMod 7, ∑ y : ZMod 7, moment x y) =
        4 * a + 4 * b + 4 * c + 8 * d + 8 * e + 8 * u := by
    norm_num at hsum
    nlinarith [hsum]
  have htotal :
      12 * ((Fintype.card G : ℝ)⁻¹ *
          ∑ g : G, ‖ι (g β)‖ ^ 2) =
        ∑ x : ZMod 7, ∑ y : ZMod 7, moment x y := by
    have h :=
      Cassels.squarefree_absolute_moment_pairwise
        7 m hpm f hβ ι
    norm_num at h
    simpa only [moment, coeff, G, map_sub] using h
  have hbudget :
      4 * a + 4 * b + 4 * c + 8 * d + 8 * e + 8 * u < 45 := by
    rw [← hsum', ← htotal]
    change (Fintype.card G : ℝ)⁻¹ *
      ∑ g : G, ‖ι (g β)‖ ^ 2 < (15 : ℝ) / 4 at hM
    nlinarith
  have hone (x y : ZMod 7) (hxy : coeff x ≠ coeff y) :
      1 ≤ moment x y :=
    OrbitMoments.one_le_absolute_second_moment
      ((Cassels.squarefreeCoeff_isIntegral (K := K) 7 m f x).sub
        (Cassels.squarefreeCoeff_isIntegral (K := K) 7 m f y))
      (sub_ne_zero.mpr hxy) ι
  have ha_lower : 1 ≤ a :=
    hone a₀ 0 (by simpa only [coeff] using hA0)
  have hb_lower : 1 ≤ b :=
    hone b₀ 0 (by simpa only [coeff] using hB0)
  have hc_lower : 1 ≤ c :=
    hone c₀ 0 (by simpa only [coeff] using hC0)
  have hd_lower : 1 ≤ d :=
    hone a₀ b₀ (by simpa only [coeff] using hAB)
  have he_lower : 1 ≤ e :=
    hone a₀ c₀ (by simpa only [coeff] using hAC)
  have hu_lower : 1 ≤ u :=
    hone b₀ c₀ (by simpa only [coeff] using hBC)
  have hroot_lt (x y : ZMod 7) (hxy : coeff x ≠ coeff y)
      (hxylt : moment x y < (3 : ℝ) / 2) :
      IsOfFinOrder (coeff x - coeff y) := by
    apply Cassels.isOfFinOrder_of_absolute_moment_lt_three_halves
      (7 * m)
      ((Cassels.squarefreeCoeff_isIntegral (K := K) 7 m f x).sub
        (Cassels.squarefreeCoeff_isIntegral (K := K) 7 m f y))
      (sub_ne_zero.mpr hxy) ι
    simpa only [moment, coeff, G] using hxylt
  have hroot (x y : ZMod 7) (hxy : coeff x ≠ coeff y)
      (hxyone : moment x y = 1) :
      IsOfFinOrder (coeff x - coeff y) :=
    hroot_lt x y hxy (by rw [hxyone]; norm_num)
  have hgap (x y : ZMod 7) (hxy : coeff x ≠ coeff y) :
      moment x y = 1 ∨ (3 : ℝ) / 2 ≤ moment x y := by
    by_cases hlt : moment x y < (3 : ℝ) / 2
    · left
      have h :=
        SmallOddSquarefree.absolute_moment_eq_one_of_isOfFinOrder
          (hroot_lt x y hxy hlt) ι
      simpa only [moment, coeff, G] using h
    · exact Or.inr (le_of_not_gt hlt)
  have hadj :=
    stable_three_budget_adjacent a b c d e u
      ha_lower hb_lower hc_lower hd_lower he_lower hu_lower
      (hgap a₀ 0 (by simpa only [coeff] using hA0))
      (hgap b₀ 0 (by simpa only [coeff] using hB0))
      (hgap c₀ 0 (by simpa only [coeff] using hC0))
      (hgap a₀ b₀ (by simpa only [coeff] using hAB))
      (hgap a₀ c₀ (by simpa only [coeff] using hAC))
      (hgap b₀ c₀ (by simpa only [coeff] using hBC))
      hbudget
  have hAstar : coeff (-a₀) = coeff a₀ := by
    simpa only [coeff] using hcoeffA (-a₀) ((hAneg a₀).mpr haA)
  have hBstar : coeff (-b₀) = coeff b₀ := by
    simpa only [coeff] using hcoeffB (-b₀) ((hBneg b₀).mpr hbB)
  have hCstar : coeff (-c₀) = coeff c₀ := by
    simpa only [coeff] using hcoeffC (-c₀) ((hCneg c₀).mpr hcC)
  have hreal (x y : ZMod 7)
      (hx : coeff (-x) = coeff x) (hy : coeff (-y) = coeff y) :
      coeff x - coeff y ∈ NumberField.maximalRealSubfield K := by
    rw [NumberField.mem_maximalRealSubfield_iff]
    intro φ
    have hstar :=
      Cassels.star_embedding_squarefreeCoeff_sub_eq_neg_of_real
        7 m hpm f hβ hβ_real φ x y
    simpa only [coeff, hx, hy] using hstar
  have h0star : coeff (-(0 : ZMod 7)) = coeff 0 := by simp
  have hfour (x₀ x₁ x₂ : ZMod 7)
      (h₁₂ : coeff x₁ ≠ coeff x₂)
      (h₁₀ : IsOfFinOrder (coeff x₁ - coeff x₀))
      (h₂₀ : IsOfFinOrder (coeff x₂ - coeff x₀))
      (h₁₀real :
        coeff x₁ - coeff x₀ ∈ NumberField.maximalRealSubfield K)
      (h₂₀real :
        coeff x₂ - coeff x₀ ∈ NumberField.maximalRealSubfield K) :
      moment x₁ x₂ = 4 := by
    rcases Cassels.eq_one_or_neg_one_of_isOfFinOrder_of_real
        h₁₀real h₁₀ ι with h₁eq | h₁eq
    · rcases Cassels.eq_one_or_neg_one_of_isOfFinOrder_of_real
          h₂₀real h₂₀ ι with h₂eq | h₂eq
      · exfalso
        apply h₁₂
        linear_combination h₁eq - h₂eq
      · have hdiff : coeff x₁ - coeff x₂ = ((2 : ℤ) : K) := by
          rw [show coeff x₁ - coeff x₂ =
            (coeff x₁ - coeff x₀) - (coeff x₂ - coeff x₀) by ring,
            h₁eq, h₂eq]
          norm_num
        dsimp only [moment]
        rw [hdiff]
        calc
          (Fintype.card G : ℝ)⁻¹ *
                ∑ g : G, ‖ι (g (((2 : ℤ) : K)))‖ ^ 2 =
              (((2 : ℤ) : ℝ) ^ 2) := by
                simpa only [G] using
                  (Cassels.absolute_moment_intCast (K := K) 2 ι)
          _ = 4 := by norm_num
    · rcases Cassels.eq_one_or_neg_one_of_isOfFinOrder_of_real
          h₂₀real h₂₀ ι with h₂eq | h₂eq
      · have hdiff : coeff x₁ - coeff x₂ = (((-2 : ℤ)) : K) := by
          rw [show coeff x₁ - coeff x₂ =
            (coeff x₁ - coeff x₀) - (coeff x₂ - coeff x₀) by ring,
            h₁eq, h₂eq]
          norm_num
        dsimp only [moment]
        rw [hdiff]
        calc
          (Fintype.card G : ℝ)⁻¹ *
                ∑ g : G, ‖ι (g (((-2 : ℤ) : K)))‖ ^ 2 =
              (((-2 : ℤ) : ℝ) ^ 2) := by
                simpa only [G] using
                  (Cassels.absolute_moment_intCast (K := K) (-2) ι)
          _ = 4 := by norm_num
      · exfalso
        apply h₁₂
        linear_combination h₁eq - h₂eq
  rcases hadj with h | h | h | h | h | h | h | h | h | h | h | h
  · have hd_four : d = 4 := by
      simpa only [d] using
        hfour 0 a₀ b₀ (by simpa only [coeff] using hAB)
          (hroot a₀ 0 (by simpa only [coeff] using hA0) h.1)
          (hroot b₀ 0 (by simpa only [coeff] using hB0) h.2)
          (hreal a₀ 0 hAstar h0star)
          (hreal b₀ 0 hBstar h0star)
    nlinarith
  · have he_four : e = 4 := by
      simpa only [e] using
        hfour 0 a₀ c₀ (by simpa only [coeff] using hAC)
          (hroot a₀ 0 (by simpa only [coeff] using hA0) h.1)
          (hroot c₀ 0 (by simpa only [coeff] using hC0) h.2)
          (hreal a₀ 0 hAstar h0star)
          (hreal c₀ 0 hCstar h0star)
    nlinarith
  · have hu_four : u = 4 := by
      simpa only [u] using
        hfour 0 b₀ c₀ (by simpa only [coeff] using hBC)
          (hroot b₀ 0 (by simpa only [coeff] using hB0) h.1)
          (hroot c₀ 0 (by simpa only [coeff] using hC0) h.2)
          (hreal b₀ 0 hBstar h0star)
          (hreal c₀ 0 hCstar h0star)
    nlinarith
  · have hb_four : b = 4 := by
      simpa only [b] using
        hfour a₀ b₀ 0 (by simpa only [coeff] using hB0)
          (hroot b₀ a₀ (by simpa only [coeff] using hAB.symm)
            ((hsymm b₀ a₀).trans h.2))
          (hroot 0 a₀ (by simpa only [coeff] using hA0.symm)
            ((hsymm 0 a₀).trans h.1))
          (hreal b₀ a₀ hBstar hAstar)
          (hreal 0 a₀ h0star hAstar)
    nlinarith
  · have hc_four : c = 4 := by
      simpa only [c] using
        hfour a₀ c₀ 0 (by simpa only [coeff] using hC0)
          (hroot c₀ a₀ (by simpa only [coeff] using hAC.symm)
            ((hsymm c₀ a₀).trans h.2))
          (hroot 0 a₀ (by simpa only [coeff] using hA0.symm)
            ((hsymm 0 a₀).trans h.1))
          (hreal c₀ a₀ hCstar hAstar)
          (hreal 0 a₀ h0star hAstar)
    nlinarith
  · have ha_four : a = 4 := by
      simpa only [a] using
        hfour b₀ a₀ 0 (by simpa only [coeff] using hA0)
          (hroot a₀ b₀ (by simpa only [coeff] using hAB) h.2)
          (hroot 0 b₀ (by simpa only [coeff] using hB0.symm)
            ((hsymm 0 b₀).trans h.1))
          (hreal a₀ b₀ hAstar hBstar)
          (hreal 0 b₀ h0star hBstar)
    nlinarith
  · have hc_four : c = 4 := by
      simpa only [c] using
        hfour b₀ c₀ 0 (by simpa only [coeff] using hC0)
          (hroot c₀ b₀ (by simpa only [coeff] using hBC.symm)
            ((hsymm c₀ b₀).trans h.2))
          (hroot 0 b₀ (by simpa only [coeff] using hB0.symm)
            ((hsymm 0 b₀).trans h.1))
          (hreal c₀ b₀ hCstar hBstar)
          (hreal 0 b₀ h0star hBstar)
    nlinarith
  · have ha_four : a = 4 := by
      simpa only [a] using
        hfour c₀ a₀ 0 (by simpa only [coeff] using hA0)
          (hroot a₀ c₀ (by simpa only [coeff] using hAC) h.2)
          (hroot 0 c₀ (by simpa only [coeff] using hC0.symm)
            ((hsymm 0 c₀).trans h.1))
          (hreal a₀ c₀ hAstar hCstar)
          (hreal 0 c₀ h0star hCstar)
    nlinarith
  · have hb_four : b = 4 := by
      simpa only [b] using
        hfour c₀ b₀ 0 (by simpa only [coeff] using hB0)
          (hroot b₀ c₀ (by simpa only [coeff] using hBC) h.2)
          (hroot 0 c₀ (by simpa only [coeff] using hC0.symm)
            ((hsymm 0 c₀).trans h.1))
          (hreal b₀ c₀ hBstar hCstar)
          (hreal 0 c₀ h0star hCstar)
    nlinarith
  · have hu_four : u = 4 := by
      simpa only [u] using
        hfour a₀ b₀ c₀ (by simpa only [coeff] using hBC)
          (hroot b₀ a₀ (by simpa only [coeff] using hAB.symm)
            ((hsymm b₀ a₀).trans h.1))
          (hroot c₀ a₀ (by simpa only [coeff] using hAC.symm)
            ((hsymm c₀ a₀).trans h.2))
          (hreal b₀ a₀ hBstar hAstar)
          (hreal c₀ a₀ hCstar hAstar)
    nlinarith
  · have he_four : e = 4 := by
      simpa only [e] using
        hfour b₀ a₀ c₀ (by simpa only [coeff] using hAC)
          (hroot a₀ b₀ (by simpa only [coeff] using hAB) h.1)
          (hroot c₀ b₀ (by simpa only [coeff] using hBC.symm)
            ((hsymm c₀ b₀).trans h.2))
          (hreal a₀ b₀ hAstar hBstar)
          (hreal c₀ b₀ hCstar hBstar)
    nlinarith
  · have hd_four : d = 4 := by
      simpa only [d] using
        hfour c₀ a₀ b₀ (by simpa only [coeff] using hAB)
          (hroot a₀ c₀ (by simpa only [coeff] using hAC) h.1)
          (hroot b₀ c₀ (by simpa only [coeff] using hBC) h.2)
          (hreal a₀ c₀ hAstar hCstar)
          (hreal b₀ c₀ hBstar hCstar)
    nlinarith

theorem no_two_stable_pairs_and_singletons
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    [DecidableEq K]
    (m : ℕ) [NeZero m] [Fact (Nat.Prime 7)]
    [IsCyclotomicExtension {7 * m} ℚ K]
    (hpm : Nat.Coprime 7 m)
    {β : K} (f : Polynomial ℤ)
    (hβ : ∑ q ∈ Finset.range 7,
        IsCyclotomicExtension.zeta (7 * m) ℚ K ^ q *
          (CyclotomicRepresentation.residuePart 7 q f).eval₂
            (algebraMap ℤ K)
            (IsCyclotomicExtension.zeta (7 * m) ℚ K ^ 7) = β)
    (hβ_real : β ∈ NumberField.maximalRealSubfield K)
    (ι : K →+* ℂ)
    (hM : (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
      ∑ g : K ≃ₐ[ℚ] K, ‖ι (g β)‖ ^ 2 < (15 : ℝ) / 4)
    (A B : Finset (ZMod 7)) (a₀ b₀ r : ZMod 7)
    (haA : a₀ ∈ A) (hbB : b₀ ∈ B)
    (hAcard : A.card = 2) (hBcard : B.card = 2)
    (hAneg : PeriodEnergy.NegationStable A)
    (hBneg : PeriodEnergy.NegationStable B)
    (huniv :
      insert (0 : ZMod 7) (A ∪ B ∪ {r, -r}) = Finset.univ)
    (hcoeffA : ∀ x ∈ A,
      Cassels.squarefreeCoeff (K := K) 7 m f x =
        Cassels.squarefreeCoeff (K := K) 7 m f a₀)
    (hcoeffB : ∀ x ∈ B,
      Cassels.squarefreeCoeff (K := K) 7 m f x =
        Cassels.squarefreeCoeff (K := K) 7 m f b₀)
    (hA0 : Cassels.squarefreeCoeff (K := K) 7 m f a₀ ≠
      Cassels.squarefreeCoeff (K := K) 7 m f 0)
    (hB0 : Cassels.squarefreeCoeff (K := K) 7 m f b₀ ≠
      Cassels.squarefreeCoeff (K := K) 7 m f 0)
    (hR0 : Cassels.squarefreeCoeff (K := K) 7 m f r ≠
      Cassels.squarefreeCoeff (K := K) 7 m f 0)
    (hNR0 : Cassels.squarefreeCoeff (K := K) 7 m f (-r) ≠
      Cassels.squarefreeCoeff (K := K) 7 m f 0)
    (hAB : Cassels.squarefreeCoeff (K := K) 7 m f a₀ ≠
      Cassels.squarefreeCoeff (K := K) 7 m f b₀)
    (hAR : Cassels.squarefreeCoeff (K := K) 7 m f a₀ ≠
      Cassels.squarefreeCoeff (K := K) 7 m f r)
    (hANR : Cassels.squarefreeCoeff (K := K) 7 m f a₀ ≠
      Cassels.squarefreeCoeff (K := K) 7 m f (-r))
    (hBR : Cassels.squarefreeCoeff (K := K) 7 m f b₀ ≠
      Cassels.squarefreeCoeff (K := K) 7 m f r)
    (hBNR : Cassels.squarefreeCoeff (K := K) 7 m f b₀ ≠
      Cassels.squarefreeCoeff (K := K) 7 m f (-r))
    (hRNR : Cassels.squarefreeCoeff (K := K) 7 m f r ≠
      Cassels.squarefreeCoeff (K := K) 7 m f (-r)) :
    False := by
  classical
  letI : IsGalois ℚ K :=
    IsCyclotomicExtension.isGalois {7 * m} ℚ K
  let G := K ≃ₐ[ℚ] K
  let coeff : ZMod 7 → K :=
    Cassels.squarefreeCoeff (K := K) 7 m f
  let moment : ZMod 7 → ZMod 7 → ℝ := fun x y =>
    (Fintype.card G : ℝ)⁻¹ *
      ∑ g : G, ‖ι (g (coeff x - coeff y))‖ ^ 2
  let Z : Finset (ZMod 7) := {0}
  let R : Finset (ZMod 7) := {r}
  let N : Finset (ZMod 7) := {-r}
  let a : ℝ := moment a₀ 0
  let b : ℝ := moment b₀ 0
  let c : ℝ := moment r 0
  let d : ℝ := moment a₀ b₀
  let e : ℝ := moment a₀ r
  let u : ℝ := moment b₀ r
  let v : ℝ := moment r (-r)
  have hsymm (x y : ZMod 7) : moment x y = moment y x := by
    dsimp only [moment]
    congr 1
    apply Finset.sum_congr rfl
    intro g _
    rw [show coeff x - coeff y = -(coeff y - coeff x) by ring,
      map_neg, map_neg, norm_neg]
  have hnegmoment (x y : ZMod 7) :
      moment (-x) (-y) = moment x y := by
    have h :=
      Cassels.squarefreeCoeff_sub_moment_neg_eq_of_real
        7 m hpm f hβ hβ_real ι x y
    simpa only [moment, coeff, G] using h
  have hAstar : coeff (-a₀) = coeff a₀ := by
    simpa only [coeff] using hcoeffA (-a₀) ((hAneg a₀).mpr haA)
  have hBstar : coeff (-b₀) = coeff b₀ := by
    simpa only [coeff] using hcoeffB (-b₀) ((hBneg b₀).mpr hbB)
  have hAe : moment a₀ (-r) = e := by
    calc
      moment a₀ (-r) = moment (-a₀) r := by
        simpa only [neg_neg] using hnegmoment (-a₀) r
      _ = moment a₀ r := by
        dsimp only [moment]
        rw [hAstar]
      _ = e := rfl
  have hBu : moment b₀ (-r) = u := by
    calc
      moment b₀ (-r) = moment (-b₀) r := by
        simpa only [neg_neg] using hnegmoment (-b₀) r
      _ = moment b₀ r := by
        dsimp only [moment]
        rw [hBstar]
      _ = u := rfl
  have hZA : Disjoint Z A := by
    rw [Finset.disjoint_left]
    intro x hxZ hxA
    rw [Finset.mem_singleton] at hxZ
    subst x
    exact hA0 (by simpa only [coeff] using (hcoeffA 0 hxA).symm)
  have hZB : Disjoint Z B := by
    rw [Finset.disjoint_left]
    intro x hxZ hxB
    rw [Finset.mem_singleton] at hxZ
    subst x
    exact hB0 (by simpa only [coeff] using (hcoeffB 0 hxB).symm)
  have hZR : Disjoint Z R := by
    rw [Finset.disjoint_left]
    intro x hxZ hxR
    rw [Finset.mem_singleton] at hxZ hxR
    subst x
    exact hR0 (congrArg coeff hxR.symm)
  have hZN : Disjoint Z N := by
    rw [Finset.disjoint_left]
    intro x hxZ hxN
    rw [Finset.mem_singleton] at hxZ hxN
    subst x
    exact hNR0 (congrArg coeff hxN.symm)
  have hABdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    apply hAB
    simpa only [coeff] using
      (hcoeffA x hxA).symm.trans (hcoeffB x hxB)
  have hARdisj : Disjoint A R := by
    rw [Finset.disjoint_left]
    intro x hxA hxR
    rw [Finset.mem_singleton] at hxR
    subst x
    exact hAR (by simpa only [coeff] using (hcoeffA r hxA).symm)
  have hANdisj : Disjoint A N := by
    rw [Finset.disjoint_left]
    intro x hxA hxN
    rw [Finset.mem_singleton] at hxN
    subst x
    exact hANR (by simpa only [coeff] using (hcoeffA (-r) hxA).symm)
  have hBRdisj : Disjoint B R := by
    rw [Finset.disjoint_left]
    intro x hxB hxR
    rw [Finset.mem_singleton] at hxR
    subst x
    exact hBR (by simpa only [coeff] using (hcoeffB r hxB).symm)
  have hBNdisj : Disjoint B N := by
    rw [Finset.disjoint_left]
    intro x hxB hxN
    rw [Finset.mem_singleton] at hxN
    subst x
    exact hBNR (by simpa only [coeff] using (hcoeffB (-r) hxB).symm)
  have hRNdisj : Disjoint R N := by
    rw [Finset.disjoint_left]
    intro x hxR hxN
    rw [Finset.mem_singleton] at hxR hxN
    subst x
    exact hRNR (congrArg coeff hxN)
  have huniv' : Z ∪ A ∪ B ∪ R ∪ N = Finset.univ := by
    rw [← huniv]
    ext x
    simp [Z, R, N]
  have hzero (x y : ZMod 7) (hxy : coeff x = coeff y) :
      moment x y = 0 := by
    dsimp only [moment]
    rw [hxy, sub_self]
    simp
  have hZZ : ∀ x ∈ Z, ∀ y ∈ Z, moment x y = 0 := by
    intro x hx y hy
    rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]
    exact hzero 0 0 rfl
  have hAA : ∀ x ∈ A, ∀ y ∈ A, moment x y = 0 := by
    intro x hx y hy
    apply hzero
    simpa only [coeff] using
      (hcoeffA x hx).trans (hcoeffA y hy).symm
  have hBB : ∀ x ∈ B, ∀ y ∈ B, moment x y = 0 := by
    intro x hx y hy
    apply hzero
    simpa only [coeff] using
      (hcoeffB x hx).trans (hcoeffB y hy).symm
  have hRR : ∀ x ∈ R, ∀ y ∈ R, moment x y = 0 := by
    intro x hx y hy
    rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]
    exact hzero r r rfl
  have hNN : ∀ x ∈ N, ∀ y ∈ N, moment x y = 0 := by
    intro x hx y hy
    rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]
    exact hzero (-r) (-r) rfl
  have hAcoeff : ∀ x ∈ A, coeff x = coeff a₀ := by
    intro x hx
    simpa only [coeff] using hcoeffA x hx
  have hBcoeff : ∀ x ∈ B, coeff x = coeff b₀ := by
    intro x hx
    simpa only [coeff] using hcoeffB x hx
  have hconst
      (P Q : Finset (ZMod 7)) (p q : ZMod 7)
      (hp : ∀ x ∈ P, coeff x = coeff p)
      (hq : ∀ x ∈ Q, coeff x = coeff q) :
      ∀ x ∈ P, ∀ y ∈ Q, moment x y = moment p q := by
    intro x hx y hy
    dsimp only [moment]
    rw [hp x hx, hq y hy]
  have hZcoeff : ∀ x ∈ Z, coeff x = coeff 0 := by
    intro x hx
    rw [Finset.mem_singleton.mp hx]
  have hRcoeff : ∀ x ∈ R, coeff x = coeff r := by
    intro x hx
    rw [Finset.mem_singleton.mp hx]
  have hNcoeff : ∀ x ∈ N, coeff x = coeff (-r) := by
    intro x hx
    rw [Finset.mem_singleton.mp hx]
  have hsum :=
    five_block_pair_sum moment Z A B R N
      hZA hZB hZR hZN hABdisj hARdisj hANdisj hBRdisj
      hBNdisj hRNdisj huniv'
      1 2 2 1 1 (by simp [Z]) hAcard hBcard
      (by simp [R]) (by simp [N])
      a b c c d e e u u v
      hZZ hAA hBB hRR hNN
      (by
        intro x hx y hy
        exact (hsymm x y).trans
          (hconst A Z a₀ 0 hAcoeff hZcoeff y hy x hx))
      (hconst A Z a₀ 0 hAcoeff hZcoeff)
      (by
        intro x hx y hy
        exact (hsymm x y).trans
          (hconst B Z b₀ 0 hBcoeff hZcoeff y hy x hx))
      (hconst B Z b₀ 0 hBcoeff hZcoeff)
      (by
        intro x hx y hy
        exact (hsymm x y).trans
          (hconst R Z r 0 hRcoeff hZcoeff y hy x hx))
      (hconst R Z r 0 hRcoeff hZcoeff)
      (by
        intro x hx y hy
        rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]
        have hn : moment (-r) 0 = moment r 0 := by
          simpa only [neg_zero] using hnegmoment r 0
        exact (hsymm 0 (-r)).trans
          (hn.trans rfl))
      (by
        intro x hx y hy
        rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]
        have hn : moment (-r) 0 = moment r 0 := by
          simpa only [neg_zero] using hnegmoment r 0
        exact hn.trans rfl)
      (hconst A B a₀ b₀ hAcoeff hBcoeff)
      (by
        intro x hx y hy
        exact (hsymm x y).trans
          (hconst A B a₀ b₀ hAcoeff hBcoeff y hy x hx))
      (hconst A R a₀ r hAcoeff hRcoeff)
      (by
        intro x hx y hy
        exact (hsymm x y).trans
          (hconst A R a₀ r hAcoeff hRcoeff y hy x hx))
      (by
        intro x hx y hy
        rw [Finset.mem_singleton.mp hy]
        calc
          moment x (-r) = moment a₀ (-r) := by
            dsimp only [moment]
            rw [hAcoeff x hx]
          _ = e := hAe)
      (by
        intro x hx y hy
        exact (hsymm x y).trans
          (by
            rw [Finset.mem_singleton.mp hx]
            calc
              moment y (-r) = moment a₀ (-r) := by
                dsimp only [moment]
                rw [hAcoeff y hy]
              _ = e := hAe))
      (hconst B R b₀ r hBcoeff hRcoeff)
      (by
        intro x hx y hy
        exact (hsymm x y).trans
          (hconst B R b₀ r hBcoeff hRcoeff y hy x hx))
      (by
        intro x hx y hy
        rw [Finset.mem_singleton.mp hy]
        calc
          moment x (-r) = moment b₀ (-r) := by
            dsimp only [moment]
            rw [hBcoeff x hx]
          _ = u := hBu)
      (by
        intro x hx y hy
        exact (hsymm x y).trans
          (by
            rw [Finset.mem_singleton.mp hx]
            calc
              moment y (-r) = moment b₀ (-r) := by
                dsimp only [moment]
                rw [hBcoeff y hy]
              _ = u := hBu))
      (hconst R N r (-r) hRcoeff hNcoeff)
      (by
        intro x hx y hy
        exact (hsymm x y).trans
          (hconst R N r (-r) hRcoeff hNcoeff y hy x hx))
  have hsum' :
      (∑ x : ZMod 7, ∑ y : ZMod 7, moment x y) =
        4 * a + 4 * b + 4 * c + 8 * d + 8 * e + 8 * u +
          2 * v := by
    norm_num at hsum
    nlinarith [hsum]
  have htotal :
      12 * ((Fintype.card G : ℝ)⁻¹ *
          ∑ g : G, ‖ι (g β)‖ ^ 2) =
        ∑ x : ZMod 7, ∑ y : ZMod 7, moment x y := by
    have h :=
      Cassels.squarefree_absolute_moment_pairwise
        7 m hpm f hβ ι
    norm_num at h
    simpa only [moment, coeff, G, map_sub] using h
  have hbudget :
      4 * a + 4 * b + 4 * c + 8 * d + 8 * e + 8 * u +
          2 * v < 45 := by
    rw [← hsum', ← htotal]
    change (Fintype.card G : ℝ)⁻¹ *
      ∑ g : G, ‖ι (g β)‖ ^ 2 < (15 : ℝ) / 4 at hM
    nlinarith
  have hone (x y : ZMod 7) (hxy : coeff x ≠ coeff y) :
      1 ≤ moment x y :=
    OrbitMoments.one_le_absolute_second_moment
      ((Cassels.squarefreeCoeff_isIntegral (K := K) 7 m f x).sub
        (Cassels.squarefreeCoeff_isIntegral (K := K) 7 m f y))
      (sub_ne_zero.mpr hxy) ι
  have ha_lower : 1 ≤ a :=
    hone a₀ 0 (by simpa only [coeff] using hA0)
  have hb_lower : 1 ≤ b :=
    hone b₀ 0 (by simpa only [coeff] using hB0)
  have hc_lower : 1 ≤ c :=
    hone r 0 (by simpa only [coeff] using hR0)
  have hd_lower : 1 ≤ d :=
    hone a₀ b₀ (by simpa only [coeff] using hAB)
  have he_lower : 1 ≤ e :=
    hone a₀ r (by simpa only [coeff] using hAR)
  have hu_lower : 1 ≤ u :=
    hone b₀ r (by simpa only [coeff] using hBR)
  have hv_lower : 1 ≤ v :=
    hone r (-r) (by simpa only [coeff] using hRNR)
  have hroot_lt (x y : ZMod 7) (hxy : coeff x ≠ coeff y)
      (hxylt : moment x y < (3 : ℝ) / 2) :
      IsOfFinOrder (coeff x - coeff y) := by
    apply Cassels.isOfFinOrder_of_absolute_moment_lt_three_halves
      (7 * m)
      ((Cassels.squarefreeCoeff_isIntegral (K := K) 7 m f x).sub
        (Cassels.squarefreeCoeff_isIntegral (K := K) 7 m f y))
      (sub_ne_zero.mpr hxy) ι
    simpa only [moment, coeff, G] using hxylt
  have hroot (x y : ZMod 7) (hxy : coeff x ≠ coeff y)
      (hxyone : moment x y = 1) :
      IsOfFinOrder (coeff x - coeff y) :=
    hroot_lt x y hxy (by rw [hxyone]; norm_num)
  have hgap (x y : ZMod 7) (hxy : coeff x ≠ coeff y) :
      moment x y = 1 ∨ (3 : ℝ) / 2 ≤ moment x y := by
    by_cases hlt : moment x y < (3 : ℝ) / 2
    · left
      have h :=
        SmallOddSquarefree.absolute_moment_eq_one_of_isOfFinOrder
          (hroot_lt x y hxy hlt) ι
      simpa only [moment, coeff, G] using h
    · exact Or.inr (le_of_not_gt hlt)
  have ha_gap := hgap a₀ 0 (by simpa only [coeff] using hA0)
  have hb_gap := hgap b₀ 0 (by simpa only [coeff] using hB0)
  have hc_gap := hgap r 0 (by simpa only [coeff] using hR0)
  have hd_gap := hgap a₀ b₀ (by simpa only [coeff] using hAB)
  have he_gap := hgap a₀ r (by simpa only [coeff] using hAR)
  have hu_gap := hgap b₀ r (by simpa only [coeff] using hBR)
  change a = 1 ∨ (3 : ℝ) / 2 ≤ a at ha_gap
  change b = 1 ∨ (3 : ℝ) / 2 ≤ b at hb_gap
  change c = 1 ∨ (3 : ℝ) / 2 ≤ c at hc_gap
  change d = 1 ∨ (3 : ℝ) / 2 ≤ d at hd_gap
  change e = 1 ∨ (3 : ℝ) / 2 ≤ e at he_gap
  change u = 1 ∨ (3 : ℝ) / 2 ≤ u at hu_gap
  have hcases :=
    stable_two_singleton_gap_cases a b c d e u v
      ha_gap hb_gap hc_gap hd_gap he_gap hu_gap hv_lower hbudget
  have hnormSq (φ : K →+* ℂ) (x : K) (hx : IsOfFinOrder x) :
      Complex.normSq (φ x) = 1 := by
    rw [Complex.normSq_eq_norm_sq,
      RootGeometry.embedding_norm_eq_one_of_isOfFinOrder φ hx]
    norm_num
  have h0star : coeff (-(0 : ZMod 7)) = coeff 0 := by simp
  have hreal (x y : ZMod 7)
      (hx : coeff (-x) = coeff x) (hy : coeff (-y) = coeff y) :
      coeff x - coeff y ∈ NumberField.maximalRealSubfield K := by
    rw [NumberField.mem_maximalRealSubfield_iff]
    intro φ
    have hstar :=
      Cassels.star_embedding_squarefreeCoeff_sub_eq_neg_of_real
        7 m hpm f hβ hβ_real φ x y
    simpa only [coeff, hx, hy] using hstar
  have hfour (x₀ x₁ x₂ : ZMod 7)
      (h₁₂ : coeff x₁ ≠ coeff x₂)
      (h₁₀ : IsOfFinOrder (coeff x₁ - coeff x₀))
      (h₂₀ : IsOfFinOrder (coeff x₂ - coeff x₀))
      (h₁₀real :
        coeff x₁ - coeff x₀ ∈ NumberField.maximalRealSubfield K)
      (h₂₀real :
        coeff x₂ - coeff x₀ ∈ NumberField.maximalRealSubfield K) :
      moment x₁ x₂ = 4 := by
    rcases Cassels.eq_one_or_neg_one_of_isOfFinOrder_of_real
        h₁₀real h₁₀ ι with h₁eq | h₁eq
    · rcases Cassels.eq_one_or_neg_one_of_isOfFinOrder_of_real
          h₂₀real h₂₀ ι with h₂eq | h₂eq
      · exfalso
        apply h₁₂
        linear_combination h₁eq - h₂eq
      · have hdiff : coeff x₁ - coeff x₂ = ((2 : ℤ) : K) := by
          rw [show coeff x₁ - coeff x₂ =
            (coeff x₁ - coeff x₀) - (coeff x₂ - coeff x₀) by ring,
            h₁eq, h₂eq]
          norm_num
        dsimp only [moment]
        rw [hdiff]
        calc
          (Fintype.card G : ℝ)⁻¹ *
                ∑ g : G, ‖ι (g (((2 : ℤ) : K)))‖ ^ 2 =
              (((2 : ℤ) : ℝ) ^ 2) := by
                simpa only [G] using
                  (Cassels.absolute_moment_intCast (K := K) 2 ι)
          _ = 4 := by norm_num
    · rcases Cassels.eq_one_or_neg_one_of_isOfFinOrder_of_real
          h₂₀real h₂₀ ι with h₂eq | h₂eq
      · have hdiff : coeff x₁ - coeff x₂ = (((-2 : ℤ)) : K) := by
          rw [show coeff x₁ - coeff x₂ =
            (coeff x₁ - coeff x₀) - (coeff x₂ - coeff x₀) by ring,
            h₁eq, h₂eq]
          norm_num
        dsimp only [moment]
        rw [hdiff]
        calc
          (Fintype.card G : ℝ)⁻¹ *
                ∑ g : G, ‖ι (g (((-2 : ℤ) : K)))‖ ^ 2 =
              (((-2 : ℤ) : ℝ) ^ 2) := by
                simpa only [G] using
                  (Cassels.absolute_moment_intCast (K := K) (-2) ι)
          _ = 4 := by norm_num
      · exfalso
        apply h₁₂
        linear_combination h₁eq - h₂eq
  have hb_four_of_a_d (haone : a = 1) (hdone : d = 1) :
      b = 4 := by
    simpa only [b] using
      hfour a₀ b₀ 0 (by simpa only [coeff] using hB0)
        (hroot b₀ a₀ (by simpa only [coeff] using hAB.symm)
          ((hsymm b₀ a₀).trans hdone))
        (hroot 0 a₀ (by simpa only [coeff] using hA0.symm)
          ((hsymm 0 a₀).trans haone))
        (hreal b₀ a₀ hBstar hAstar)
        (hreal 0 a₀ h0star hAstar)
  have ha_four_of_b_d (hbone : b = 1) (hdone : d = 1) :
      a = 4 := by
    simpa only [a] using
      hfour b₀ a₀ 0 (by simpa only [coeff] using hA0)
        (hroot a₀ b₀ (by simpa only [coeff] using hAB) hdone)
        (hroot 0 b₀ (by simpa only [coeff] using hB0.symm)
          ((hsymm 0 b₀).trans hbone))
        (hreal a₀ b₀ hAstar hBstar)
        (hreal 0 b₀ h0star hBstar)
  have hstable_triangle_false
      (haone : a = 1) (hbone : b = 1) (hdone : d = 1) :
      False :=
    SmallSevenFibers.no_three_pairwise_root_differences_of_real
      (hroot a₀ 0 (by simpa only [coeff] using hA0) haone)
      (hroot b₀ 0 (by simpa only [coeff] using hB0) hbone)
      (hroot a₀ b₀ (by simpa only [coeff] using hAB) hdone)
      (hreal a₀ 0 hAstar h0star)
      (hreal b₀ 0 hBstar h0star)
      (hreal a₀ b₀ hAstar hBstar)
  have hmoment_neg_three
      (q s t : ZMod 7) (hqstar : coeff (-q) = coeff q)
      (hsstar : coeff (-s) = coeff s)
      (hsroot : IsOfFinOrder (coeff s - coeff q))
      (htroot : IsOfFinOrder (coeff t - coeff q))
      (hstroot : IsOfFinOrder (coeff s - coeff t)) :
      moment t (-t) = 3 := by
    have hpoint (g : G) :
        ‖ι (g (coeff t - coeff (-t)))‖ ^ 2 = 3 := by
      let φ : K →+* ℂ := ι.comp g.toRingHom
      let x : ℂ := φ (coeff s - coeff q)
      let z : ℂ := φ (coeff t - coeff q)
      have hxstar : star x = x := by
        have h :=
          Cassels.star_embedding_squarefreeCoeff_sub_eq_neg_of_real
            7 m hpm f hβ hβ_real φ s q
        change star x = φ (coeff (-s) - coeff (-q)) at h
        simpa only [hsstar, hqstar] using h
      have hxnorm : Complex.normSq x = 1 :=
        hnormSq φ _ hsroot
      have hznorm : Complex.normSq z = 1 :=
        hnormSq φ _ htroot
      have hsubnorm : Complex.normSq (x - z) = 1 := by
        rw [show x - z = φ (coeff s - coeff t) by
          dsimp only [x, z]
          simp only [map_sub]
          ring]
        exact hnormSq φ _ hstroot
      have hgeom :=
        SquarefreeThirteenFive.normSq_sub_star_eq_three_of_unit_triangle
          x z hxstar hxnorm hznorm hsubnorm
      rw [← Complex.normSq_eq_norm_sq]
      calc
        Complex.normSq (ι (g (coeff t - coeff (-t)))) =
            Complex.normSq (z - star z) := by
              congr 1
              have hstar :=
                Cassels.star_embedding_squarefreeCoeff_sub_eq_neg_of_real
                  7 m hpm f hβ hβ_real φ t q
              change star z = φ (coeff (-t) - coeff (-q)) at hstar
              rw [hqstar] at hstar
              rw [hstar]
              dsimp only [z, φ]
              simp only [map_sub]
              ring
              rfl
        _ = 3 := hgeom
    dsimp only [moment]
    simp_rw [hpoint]
    simp
  have hchord_relation (heone : e = 1) (huone : u = 1) :
      v = 4 - d := by
    have heroot :=
      hroot a₀ r (by simpa only [coeff] using hAR) heone
    have huroot :=
      hroot b₀ r (by simpa only [coeff] using hBR) huone
    have hpoint (g : G) :
        ‖ι (g (coeff r - coeff (-r)))‖ ^ 2 =
          4 - ‖ι (g (coeff a₀ - coeff b₀))‖ ^ 2 := by
      let φ : K →+* ℂ := ι.comp g.toRingHom
      let x : ℂ := φ (coeff a₀ - coeff b₀)
      let z : ℂ := φ (coeff b₀ - coeff r)
      have hxstar : star x = x := by
        have h :=
          Cassels.star_embedding_squarefreeCoeff_sub_eq_neg_of_real
            7 m hpm f hβ hβ_real φ a₀ b₀
        change star x = φ (coeff (-a₀) - coeff (-b₀)) at h
        simpa only [hAstar, hBstar] using h
      have hxim : x.im = 0 := by
        have h := congrArg Complex.im hxstar
        simp only [Complex.star_def, Complex.conj_im] at h
        linarith
      have hxne : x ≠ 0 := by
        intro hx
        apply hAB
        apply sub_eq_zero.mp
        apply φ.injective
        simpa only [x, coeff, map_sub, map_zero] using hx
      have hxre_ne : x.re ≠ 0 := by
        intro hxre
        apply hxne
        apply Complex.ext
        · simpa only [Complex.zero_re] using hxre
        · simpa only [Complex.zero_im] using hxim
      have hznorm : Complex.normSq z = 1 :=
        hnormSq φ _ huroot
      have hxznorm : Complex.normSq (x + z) = 1 := by
        rw [show x + z = φ (coeff a₀ - coeff r) by
          dsimp only [x, z]
          simp only [map_sub]
          ring]
        exact hnormSq φ _ heroot
      have hlinear : x.re + 2 * z.re = 0 := by
        have hprod : x.re * (x.re + 2 * z.re) = 0 := by
          rw [Complex.normSq_apply] at hznorm hxznorm
          simp only [Complex.add_re, Complex.add_im] at hxznorm
          rw [hxim, zero_add] at hxznorm
          linear_combination hxznorm - hznorm
        exact (mul_eq_zero.mp hprod).resolve_left hxre_ne
      have hgeom :
          Complex.normSq (z - star z) =
            4 - Complex.normSq x := by
        rw [Complex.normSq_apply] at hznorm ⊢
        simp only [Complex.sub_re, Complex.sub_im, Complex.star_def,
          Complex.conj_re, Complex.conj_im]
        rw [Complex.normSq_apply]
        rw [hxim]
        have hxre : x.re = -2 * z.re := by linarith
        rw [hxre]
        nlinarith
      have hzstar :
          star z = φ (coeff b₀ - coeff (-r)) := by
        have h :=
          Cassels.star_embedding_squarefreeCoeff_sub_eq_neg_of_real
            7 m hpm f hβ hβ_real φ b₀ r
        change star z = φ (coeff (-b₀) - coeff (-r)) at h
        simpa only [hBstar] using h
      have hchord :
          φ (coeff r - coeff (-r)) = -(z - star z) := by
        rw [hzstar]
        dsimp only [z]
        simp only [map_sub]
        ring
      change ‖φ (coeff r - coeff (-r))‖ ^ 2 =
        4 - ‖φ (coeff a₀ - coeff b₀)‖ ^ 2
      rw [← Complex.normSq_eq_norm_sq, hchord,
        Complex.normSq_neg, hgeom, Complex.normSq_eq_norm_sq]
    dsimp only [v, d, moment]
    simp_rw [hpoint]
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard_ne : (Fintype.card G : ℝ) ≠ 0 := by positivity
    field_simp
  rcases hcases with hall | hde | hdu | heu
  · obtain ⟨hdone, heone, huone⟩ := hall
    have hvthree :=
      hmoment_neg_three a₀ b₀ r hAstar hBstar
        (hroot b₀ a₀ (by simpa only [coeff] using hAB.symm)
          ((hsymm b₀ a₀).trans hdone))
        (hroot r a₀ (by simpa only [coeff] using hAR.symm)
          ((hsymm r a₀).trans heone))
        (hroot b₀ r (by simpa only [coeff] using hBR) huone)
    change v = 3 at hvthree
    have hpairs :
        (a = 1 ∧ b = 1) ∨ (a = 1 ∧ c = 1) ∨
          (b = 1 ∧ c = 1) := by
      rcases ha_gap with haone | haheavy
      · rcases hb_gap with hbone | hbheavy
        · exact Or.inl ⟨haone, hbone⟩
        · rcases hc_gap with hcone | hcheavy
          · exact Or.inr (Or.inl ⟨haone, hcone⟩)
          · exfalso
            nlinarith
      · rcases hb_gap with hbone | hbheavy
        · rcases hc_gap with hcone | hcheavy
          · exact Or.inr (Or.inr ⟨hbone, hcone⟩)
          · exfalso
            nlinarith
        · rcases hc_gap with hcone | hcheavy <;>
            exfalso <;> nlinarith
    rcases hpairs with hab | hac | hbc
    · exact hstable_triangle_false hab.1 hab.2 hdone
    · have hb_four := hb_four_of_a_d hac.1 hdone
      nlinarith
    · have ha_four := ha_four_of_b_d hbc.1 hdone
      nlinarith
  · obtain ⟨hdone, heone, huheavy, hpairs⟩ := hde
    rcases hpairs with hab | hac | hbc
    · exact hstable_triangle_false hab.1 hab.2 hdone
    · have hvthree :=
        hmoment_neg_three 0 a₀ r h0star hAstar
          (hroot a₀ 0 (by simpa only [coeff] using hA0) hac.1)
          (hroot r 0 (by simpa only [coeff] using hR0) hac.2)
          (hroot a₀ r (by simpa only [coeff] using hAR) heone)
      change v = 3 at hvthree
      nlinarith
    · have ha_four := ha_four_of_b_d hbc.1 hdone
      nlinarith
  · obtain ⟨hdone, huone, heheavy, hpairs⟩ := hdu
    rcases hpairs with hab | hac | hbc
    · exact hstable_triangle_false hab.1 hab.2 hdone
    · have hb_four := hb_four_of_a_d hac.1 hdone
      nlinarith
    · have hvthree :=
        hmoment_neg_three 0 b₀ r h0star hBstar
          (hroot b₀ 0 (by simpa only [coeff] using hB0) hbc.1)
          (hroot r 0 (by simpa only [coeff] using hR0) hbc.2)
          (hroot b₀ r (by simpa only [coeff] using hBR) huone)
      change v = 3 at hvthree
      nlinarith
  · obtain ⟨heone, huone, hdheavy⟩ := heu
    have hvrel := hchord_relation heone huone
    nlinarith

theorem no_skew_pairs_and_singletons
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    [DecidableEq K]
    (m : ℕ) [NeZero m] [Fact (Nat.Prime 7)]
    [IsCyclotomicExtension {7 * m} ℚ K]
    (hpm : Nat.Coprime 7 m)
    {β : K} (f : Polynomial ℤ)
    (hβ : ∑ q ∈ Finset.range 7,
        IsCyclotomicExtension.zeta (7 * m) ℚ K ^ q *
          (CyclotomicRepresentation.residuePart 7 q f).eval₂
            (algebraMap ℤ K)
            (IsCyclotomicExtension.zeta (7 * m) ℚ K ^ 7) = β)
    (hβ_real : β ∈ NumberField.maximalRealSubfield K)
    (ι : K →+* ℂ)
    (hM : (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
      ∑ g : K ≃ₐ[ℚ] K, ‖ι (g β)‖ ^ 2 < (15 : ℝ) / 4)
    (A N : Finset (ZMod 7)) (a₀ r : ZMod 7)
    (_haA : a₀ ∈ A) (_hnaN : -a₀ ∈ N)
    (hAcard : A.card = 2) (hNcard : N.card = 2)
    (huniv :
      insert (0 : ZMod 7) (A ∪ N ∪ {r, -r}) = Finset.univ)
    (hcoeffA : ∀ x ∈ A,
      Cassels.squarefreeCoeff (K := K) 7 m f x =
        Cassels.squarefreeCoeff (K := K) 7 m f a₀)
    (hcoeffN : ∀ x ∈ N,
      Cassels.squarefreeCoeff (K := K) 7 m f x =
        Cassels.squarefreeCoeff (K := K) 7 m f (-a₀))
    (hA0 : Cassels.squarefreeCoeff (K := K) 7 m f a₀ ≠
      Cassels.squarefreeCoeff (K := K) 7 m f 0)
    (hN0 : Cassels.squarefreeCoeff (K := K) 7 m f (-a₀) ≠
      Cassels.squarefreeCoeff (K := K) 7 m f 0)
    (hR0 : Cassels.squarefreeCoeff (K := K) 7 m f r ≠
      Cassels.squarefreeCoeff (K := K) 7 m f 0)
    (hNR0 : Cassels.squarefreeCoeff (K := K) 7 m f (-r) ≠
      Cassels.squarefreeCoeff (K := K) 7 m f 0)
    (hAN : Cassels.squarefreeCoeff (K := K) 7 m f a₀ ≠
      Cassels.squarefreeCoeff (K := K) 7 m f (-a₀))
    (hAR : Cassels.squarefreeCoeff (K := K) 7 m f a₀ ≠
      Cassels.squarefreeCoeff (K := K) 7 m f r)
    (hANR : Cassels.squarefreeCoeff (K := K) 7 m f a₀ ≠
      Cassels.squarefreeCoeff (K := K) 7 m f (-r))
    (hNR : Cassels.squarefreeCoeff (K := K) 7 m f (-a₀) ≠
      Cassels.squarefreeCoeff (K := K) 7 m f r)
    (hNNR : Cassels.squarefreeCoeff (K := K) 7 m f (-a₀) ≠
      Cassels.squarefreeCoeff (K := K) 7 m f (-r))
    (hRNR : Cassels.squarefreeCoeff (K := K) 7 m f r ≠
      Cassels.squarefreeCoeff (K := K) 7 m f (-r)) :
    False := by
  classical
  letI : IsGalois ℚ K :=
    IsCyclotomicExtension.isGalois {7 * m} ℚ K
  let G := K ≃ₐ[ℚ] K
  let coeff : ZMod 7 → K :=
    Cassels.squarefreeCoeff (K := K) 7 m f
  let moment : ZMod 7 → ZMod 7 → ℝ := fun x y =>
    (Fintype.card G : ℝ)⁻¹ *
      ∑ g : G, ‖ι (g (coeff x - coeff y))‖ ^ 2
  let Z : Finset (ZMod 7) := {0}
  let R : Finset (ZMod 7) := {r}
  let T : Finset (ZMod 7) := {-r}
  let a : ℝ := moment r 0
  let u : ℝ := moment a₀ 0
  let t : ℝ := moment a₀ (-a₀)
  let d : ℝ := moment a₀ r
  let e : ℝ := moment a₀ (-r)
  let v : ℝ := moment r (-r)
  have hsymm (x y : ZMod 7) : moment x y = moment y x := by
    dsimp only [moment]
    congr 1
    apply Finset.sum_congr rfl
    intro g _
    rw [show coeff x - coeff y = -(coeff y - coeff x) by ring,
      map_neg, map_neg, norm_neg]
  have hnegmoment (x y : ZMod 7) :
      moment (-x) (-y) = moment x y := by
    have h :=
      Cassels.squarefreeCoeff_sub_moment_neg_eq_of_real
        7 m hpm f hβ hβ_real ι x y
    simpa only [moment, coeff, G] using h
  have hZA : Disjoint Z A := by
    rw [Finset.disjoint_left]
    intro x hxZ hxA
    rw [Finset.mem_singleton] at hxZ
    subst x
    exact hA0 (by simpa only [coeff] using (hcoeffA 0 hxA).symm)
  have hZN : Disjoint Z N := by
    rw [Finset.disjoint_left]
    intro x hxZ hxN
    rw [Finset.mem_singleton] at hxZ
    subst x
    exact hN0 (by simpa only [coeff] using (hcoeffN 0 hxN).symm)
  have hZR : Disjoint Z R := by
    rw [Finset.disjoint_left]
    intro x hxZ hxR
    rw [Finset.mem_singleton] at hxZ hxR
    subst x
    exact hR0 (congrArg coeff hxR.symm)
  have hZT : Disjoint Z T := by
    rw [Finset.disjoint_left]
    intro x hxZ hxT
    rw [Finset.mem_singleton] at hxZ hxT
    subst x
    exact hNR0 (congrArg coeff hxT.symm)
  have hANdisj : Disjoint A N := by
    rw [Finset.disjoint_left]
    intro x hxA hxN
    apply hAN
    simpa only [coeff] using
      (hcoeffA x hxA).symm.trans (hcoeffN x hxN)
  have hARdisj : Disjoint A R := by
    rw [Finset.disjoint_left]
    intro x hxA hxR
    rw [Finset.mem_singleton] at hxR
    subst x
    exact hAR (by simpa only [coeff] using (hcoeffA r hxA).symm)
  have hATdisj : Disjoint A T := by
    rw [Finset.disjoint_left]
    intro x hxA hxT
    rw [Finset.mem_singleton] at hxT
    subst x
    exact hANR (by simpa only [coeff] using (hcoeffA (-r) hxA).symm)
  have hNRdisj : Disjoint N R := by
    rw [Finset.disjoint_left]
    intro x hxN hxR
    rw [Finset.mem_singleton] at hxR
    subst x
    exact hNR (by simpa only [coeff] using (hcoeffN r hxN).symm)
  have hNTdisj : Disjoint N T := by
    rw [Finset.disjoint_left]
    intro x hxN hxT
    rw [Finset.mem_singleton] at hxT
    subst x
    exact hNNR (by simpa only [coeff] using (hcoeffN (-r) hxN).symm)
  have hRTdisj : Disjoint R T := by
    rw [Finset.disjoint_left]
    intro x hxR hxT
    rw [Finset.mem_singleton] at hxR hxT
    subst x
    exact hRNR (congrArg coeff hxT)
  have huniv' : Z ∪ A ∪ N ∪ R ∪ T = Finset.univ := by
    rw [← huniv]
    ext x
    simp [Z, R, T]
  have hzero (x y : ZMod 7) (hxy : coeff x = coeff y) :
      moment x y = 0 := by
    dsimp only [moment]
    rw [hxy, sub_self]
    simp
  have hZZ : ∀ x ∈ Z, ∀ y ∈ Z, moment x y = 0 := by
    intro x hx y hy
    rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]
    exact hzero 0 0 rfl
  have hAA : ∀ x ∈ A, ∀ y ∈ A, moment x y = 0 := by
    intro x hx y hy
    apply hzero
    simpa only [coeff] using
      (hcoeffA x hx).trans (hcoeffA y hy).symm
  have hNN : ∀ x ∈ N, ∀ y ∈ N, moment x y = 0 := by
    intro x hx y hy
    apply hzero
    simpa only [coeff] using
      (hcoeffN x hx).trans (hcoeffN y hy).symm
  have hRR : ∀ x ∈ R, ∀ y ∈ R, moment x y = 0 := by
    intro x hx y hy
    rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]
    exact hzero r r rfl
  have hTT : ∀ x ∈ T, ∀ y ∈ T, moment x y = 0 := by
    intro x hx y hy
    rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]
    exact hzero (-r) (-r) rfl
  have hAcoeff : ∀ x ∈ A, coeff x = coeff a₀ := by
    intro x hx
    simpa only [coeff] using hcoeffA x hx
  have hNcoeff : ∀ x ∈ N, coeff x = coeff (-a₀) := by
    intro x hx
    simpa only [coeff] using hcoeffN x hx
  have hZcoeff : ∀ x ∈ Z, coeff x = coeff 0 := by
    intro x hx
    rw [Finset.mem_singleton.mp hx]
  have hRcoeff : ∀ x ∈ R, coeff x = coeff r := by
    intro x hx
    rw [Finset.mem_singleton.mp hx]
  have hTcoeff : ∀ x ∈ T, coeff x = coeff (-r) := by
    intro x hx
    rw [Finset.mem_singleton.mp hx]
  have hconst
      (P Q : Finset (ZMod 7)) (p q : ZMod 7)
      (hp : ∀ x ∈ P, coeff x = coeff p)
      (hq : ∀ x ∈ Q, coeff x = coeff q) :
      ∀ x ∈ P, ∀ y ∈ Q, moment x y = moment p q := by
    intro x hx y hy
    dsimp only [moment]
    rw [hp x hx, hq y hy]
  have hNzero : moment (-a₀) 0 = u := by
    calc
      moment (-a₀) 0 = moment (-a₀) (-0) := by simp
      _ = moment a₀ 0 := hnegmoment a₀ 0
      _ = u := rfl
  have hTzero : moment (-r) 0 = a := by
    calc
      moment (-r) 0 = moment (-r) (-0) := by simp
      _ = moment r 0 := hnegmoment r 0
      _ = a := rfl
  have hNRmoment : moment (-a₀) r = e := by
    calc
      moment (-a₀) r = moment a₀ (-r) := by
        simpa only [neg_neg] using hnegmoment a₀ (-r)
      _ = e := rfl
  have hNTmoment : moment (-a₀) (-r) = d := by
    exact (hnegmoment a₀ r).trans rfl
  have hsum :=
    five_block_pair_sum moment Z A N R T
      hZA hZN hZR hZT hANdisj hARdisj hATdisj hNRdisj
      hNTdisj hRTdisj huniv'
      1 2 2 1 1 (by simp [Z]) hAcard hNcard
      (by simp [R]) (by simp [T])
      u u a a t d e e d v
      hZZ hAA hNN hRR hTT
      (by
        intro x hx y hy
        exact (hsymm x y).trans
          (hconst A Z a₀ 0 hAcoeff hZcoeff y hy x hx))
      (hconst A Z a₀ 0 hAcoeff hZcoeff)
      (by
        intro x hx y hy
        exact (hsymm x y).trans
          ((hconst N Z (-a₀) 0 hNcoeff hZcoeff y hy x hx).trans
            hNzero))
      (by
        intro x hx y hy
        exact (hconst N Z (-a₀) 0 hNcoeff hZcoeff x hx y hy).trans
          hNzero)
      (by
        intro x hx y hy
        exact (hsymm x y).trans
          (hconst R Z r 0 hRcoeff hZcoeff y hy x hx))
      (hconst R Z r 0 hRcoeff hZcoeff)
      (by
        intro x hx y hy
        exact (hsymm x y).trans
          ((hconst T Z (-r) 0 hTcoeff hZcoeff y hy x hx).trans
            hTzero))
      (by
        intro x hx y hy
        exact (hconst T Z (-r) 0 hTcoeff hZcoeff x hx y hy).trans
          hTzero)
      (hconst A N a₀ (-a₀) hAcoeff hNcoeff)
      (by
        intro x hx y hy
        exact (hsymm x y).trans
          (hconst A N a₀ (-a₀) hAcoeff hNcoeff y hy x hx))
      (hconst A R a₀ r hAcoeff hRcoeff)
      (by
        intro x hx y hy
        exact (hsymm x y).trans
          (hconst A R a₀ r hAcoeff hRcoeff y hy x hx))
      (hconst A T a₀ (-r) hAcoeff hTcoeff)
      (by
        intro x hx y hy
        exact (hsymm x y).trans
          (hconst A T a₀ (-r) hAcoeff hTcoeff y hy x hx))
      (by
        intro x hx y hy
        exact (hconst N R (-a₀) r hNcoeff hRcoeff x hx y hy).trans
          hNRmoment)
      (by
        intro x hx y hy
        exact (hsymm x y).trans
          ((hconst N R (-a₀) r hNcoeff hRcoeff y hy x hx).trans
            hNRmoment))
      (by
        intro x hx y hy
        exact (hconst N T (-a₀) (-r) hNcoeff hTcoeff x hx y hy).trans
          hNTmoment)
      (by
        intro x hx y hy
        exact (hsymm x y).trans
          ((hconst N T (-a₀) (-r) hNcoeff hTcoeff y hy x hx).trans
            hNTmoment))
      (hconst R T r (-r) hRcoeff hTcoeff)
      (by
        intro x hx y hy
        exact (hsymm x y).trans
          (hconst R T r (-r) hRcoeff hTcoeff y hy x hx))
  have hsum' :
      (∑ x : ZMod 7, ∑ y : ZMod 7, moment x y) =
        4 * a + 8 * u + 8 * t + 8 * d + 8 * e + 2 * v := by
    norm_num at hsum
    nlinarith [hsum]
  have htotal :
      12 * ((Fintype.card G : ℝ)⁻¹ *
          ∑ g : G, ‖ι (g β)‖ ^ 2) =
        ∑ x : ZMod 7, ∑ y : ZMod 7, moment x y := by
    have h :=
      Cassels.squarefree_absolute_moment_pairwise
        7 m hpm f hβ ι
    norm_num at h
    simpa only [moment, coeff, G, map_sub] using h
  have hbudget :
      4 * a + 8 * u + 8 * t + 8 * d + 8 * e + 2 * v < 45 := by
    rw [← hsum', ← htotal]
    change (Fintype.card G : ℝ)⁻¹ *
      ∑ g : G, ‖ι (g β)‖ ^ 2 < (15 : ℝ) / 4 at hM
    nlinarith
  have hone (x y : ZMod 7) (hxy : coeff x ≠ coeff y) :
      1 ≤ moment x y :=
    OrbitMoments.one_le_absolute_second_moment
      ((Cassels.squarefreeCoeff_isIntegral (K := K) 7 m f x).sub
        (Cassels.squarefreeCoeff_isIntegral (K := K) 7 m f y))
      (sub_ne_zero.mpr hxy) ι
  have ha_lower : 1 ≤ a :=
    hone r 0 (by simpa only [coeff] using hR0)
  have hu_lower : 1 ≤ u :=
    hone a₀ 0 (by simpa only [coeff] using hA0)
  have ht_lower : 1 ≤ t :=
    hone a₀ (-a₀) (by simpa only [coeff] using hAN)
  have hd_lower : 1 ≤ d :=
    hone a₀ r (by simpa only [coeff] using hAR)
  have he_lower : 1 ≤ e :=
    hone a₀ (-r) (by simpa only [coeff] using hANR)
  have hv_lower : 1 ≤ v :=
    hone r (-r) (by simpa only [coeff] using hRNR)
  have hroot_lt (x y : ZMod 7) (hxy : coeff x ≠ coeff y)
      (hxylt : moment x y < (3 : ℝ) / 2) :
      IsOfFinOrder (coeff x - coeff y) := by
    apply Cassels.isOfFinOrder_of_absolute_moment_lt_three_halves
      (7 * m)
      ((Cassels.squarefreeCoeff_isIntegral (K := K) 7 m f x).sub
        (Cassels.squarefreeCoeff_isIntegral (K := K) 7 m f y))
      (sub_ne_zero.mpr hxy) ι
    simpa only [moment, coeff, G] using hxylt
  have hroot (x y : ZMod 7) (hxy : coeff x ≠ coeff y)
      (hxyone : moment x y = 1) :
      IsOfFinOrder (coeff x - coeff y) :=
    hroot_lt x y hxy (by rw [hxyone]; norm_num)
  have hgap (x y : ZMod 7) (hxy : coeff x ≠ coeff y) :
      moment x y = 1 ∨ (3 : ℝ) / 2 ≤ moment x y := by
    by_cases hlt : moment x y < (3 : ℝ) / 2
    · left
      have h :=
        SmallOddSquarefree.absolute_moment_eq_one_of_isOfFinOrder
          (hroot_lt x y hxy hlt) ι
      simpa only [moment, coeff, G] using h
    · exact Or.inr (le_of_not_gt hlt)
  have ha_gap := hgap r 0 (by simpa only [coeff] using hR0)
  have hu_gap := hgap a₀ 0 (by simpa only [coeff] using hA0)
  have ht_gap := hgap a₀ (-a₀) (by simpa only [coeff] using hAN)
  have hd_gap := hgap a₀ r (by simpa only [coeff] using hAR)
  have he_gap := hgap a₀ (-r) (by simpa only [coeff] using hANR)
  have hv_gap := hgap r (-r) (by simpa only [coeff] using hRNR)
  change a = 1 ∨ (3 : ℝ) / 2 ≤ a at ha_gap
  change u = 1 ∨ (3 : ℝ) / 2 ≤ u at hu_gap
  change t = 1 ∨ (3 : ℝ) / 2 ≤ t at ht_gap
  change d = 1 ∨ (3 : ℝ) / 2 ≤ d at hd_gap
  change e = 1 ∨ (3 : ℝ) / 2 ≤ e at he_gap
  change v = 1 ∨ (3 : ℝ) / 2 ≤ v at hv_gap
  have hcases :=
    skew_two_singleton_gap_cases a u t d e v
      ha_gap hu_gap ht_gap hd_gap he_gap hv_gap hbudget
  have hnormSq (φ : K →+* ℂ) (x : K) (hx : IsOfFinOrder x) :
      Complex.normSq (φ x) = 1 := by
    rw [Complex.normSq_eq_norm_sq,
      RootGeometry.embedding_norm_eq_one_of_isOfFinOrder φ hx]
    norm_num
  have hmap_sub_ne (φ : K →+* ℂ) (q s : ZMod 7)
      (hqs : coeff q ≠ coeff s) :
      φ (coeff q - coeff s) ≠ 0 := by
    intro hzero
    apply hqs
    apply sub_eq_zero.mp
    apply φ.injective
    simpa only [map_zero] using hzero
  have hcross_false (hdone : d = 1) (heone : e = 1) :
      False := by
    let x : ℂ := ι (coeff a₀ - coeff 0)
    let y : ℂ := ι (coeff (-a₀) - coeff 0)
    let z : ℂ := ι (coeff r - coeff 0)
    have hstarx : star x = y := by
      have h :=
        Cassels.star_embedding_squarefreeCoeff_sub_eq_neg_of_real
          7 m hpm f hβ hβ_real ι a₀ 0
      simpa only [x, y, coeff, neg_zero] using h
    have hxy : x ≠ y := by
      intro h
      apply hmap_sub_ne ι a₀ (-a₀)
        (by simpa only [coeff] using hAN)
      calc
        ι (coeff a₀ - coeff (-a₀)) = x - y := by
          dsimp only [x, y]
          simp only [map_sub]
          ring
        _ = 0 := sub_eq_zero.mpr h
    have hzx : Complex.normSq (z - x) = 1 := by
      rw [show z - x = ι (coeff r - coeff a₀) by
        dsimp only [z, x]
        simp only [map_sub]
        ring]
      exact hnormSq ι _
        (hroot r a₀ (by simpa only [coeff] using hAR.symm)
          ((hsymm r a₀).trans hdone))
    have hzy : Complex.normSq (z - y) = 1 := by
      rw [show z - y = ι (coeff r - coeff (-a₀)) by
        dsimp only [z, y]
        simp only [map_sub]
        ring]
      exact hnormSq ι _
        (hroot r (-a₀) (by simpa only [coeff] using hNR.symm)
          ((hsymm r (-a₀)).trans (hNRmoment.trans heone)))
    have hzim : z.im = 0 :=
      im_eq_zero_of_conjugate_centers_and_equal_distances
        hxy hstarx hzx hzy
    have hstarz : star z = z := by
      apply Complex.ext
      · simp only [Complex.star_def, Complex.conj_re]
      · simp only [Complex.star_def, Complex.conj_im]
        linarith
    have hstar_formula :
        star z = ι (coeff (-r) - coeff 0) := by
      have h :=
        Cassels.star_embedding_squarefreeCoeff_sub_eq_neg_of_real
          7 m hpm f hβ hβ_real ι r 0
      simpa only [z, coeff, neg_zero] using h
    apply hRNR
    apply sub_eq_zero.mp
    apply ι.injective
    rw [map_sub]
    have heq :
        ι (coeff (-r) - coeff 0) =
          ι (coeff r - coeff 0) := by
      rw [← hstar_formula, hstarz]
    simp only [map_sub] at heq
    simp only [map_zero]
    linear_combination -heq
  have hmoment_three
      (q s w : ZMod 7) (hqw : coeff q ≠ coeff w)
      (hqroot : IsOfFinOrder (coeff q - coeff 0))
      (hsroot : IsOfFinOrder (coeff s - coeff 0))
      (hwroot : IsOfFinOrder (coeff w - coeff 0))
      (hqsroot : IsOfFinOrder (coeff q - coeff s))
      (hswroot : IsOfFinOrder (coeff s - coeff w)) :
      moment q w = 3 := by
    have hpoint (g : G) :
        ‖ι (g (coeff q - coeff w))‖ ^ 2 = 3 := by
      let φ : K →+* ℂ := ι.comp g.toRingHom
      let x : ℂ := φ (coeff q - coeff 0)
      let y : ℂ := φ (coeff s - coeff 0)
      let z : ℂ := φ (coeff w - coeff 0)
      have hxz : x ≠ z := by
        intro h
        apply hmap_sub_ne φ q w hqw
        calc
          φ (coeff q - coeff w) = x - z := by
            dsimp only [x, z]
            simp only [map_sub]
            ring
          _ = 0 := sub_eq_zero.mpr h
      have hx : Complex.normSq x = 1 := hnormSq φ _ hqroot
      have hy : Complex.normSq y = 1 := hnormSq φ _ hsroot
      have hz : Complex.normSq z = 1 := hnormSq φ _ hwroot
      have hxy : Complex.normSq (x - y) = 1 := by
        rw [show x - y = φ (coeff q - coeff s) by
          dsimp only [x, y]
          simp only [map_sub]
          ring]
        exact hnormSq φ _ hqsroot
      have hyz : Complex.normSq (y - z) = 1 := by
        rw [show y - z = φ (coeff s - coeff w) by
          dsimp only [y, z]
          simp only [map_sub]
          ring]
        exact hnormSq φ _ hswroot
      rw [← Complex.normSq_eq_norm_sq]
      change Complex.normSq (φ (coeff q - coeff w)) = 3
      rw [show φ (coeff q - coeff w) = x - z by
        dsimp only [x, z]
        simp only [map_sub]
        ring]
      exact normSq_sub_eq_three_of_unit_chain hxz hx hy hz hxy hyz
    dsimp only [moment]
    simp_rw [hpoint]
    simp
  have hmoment_two
      (q w : ZMod 7) (hqw : coeff q ≠ coeff w)
      (hqroot : IsOfFinOrder (coeff q - coeff (-q)))
      (hwroot : IsOfFinOrder (coeff w - coeff (-w)))
      (hcrossroot : IsOfFinOrder (coeff (-q) - coeff w)) :
      moment q w = 2 := by
    have hpoint (g : G) :
        ‖ι (g (coeff q - coeff w))‖ ^ 2 = 2 := by
      let φ : K →+* ℂ := ι.comp g.toRingHom
      let x : ℂ := φ (coeff q - coeff 0)
      let y : ℂ := φ (coeff (-q) - coeff 0)
      let z : ℂ := φ (coeff w - coeff 0)
      let zstar : ℂ := φ (coeff (-w) - coeff 0)
      have hxz : x ≠ z := by
        intro h
        apply hmap_sub_ne φ q w hqw
        calc
          φ (coeff q - coeff w) = x - z := by
            dsimp only [x, z]
            simp only [map_sub]
            ring
          _ = 0 := sub_eq_zero.mpr h
      have hxstar : star x = y := by
        have h :=
          Cassels.star_embedding_squarefreeCoeff_sub_eq_neg_of_real
            7 m hpm f hβ hβ_real φ q 0
        simpa only [x, y, coeff, neg_zero] using h
      have hzstar : star z = zstar := by
        have h :=
          Cassels.star_embedding_squarefreeCoeff_sub_eq_neg_of_real
            7 m hpm f hβ hβ_real φ w 0
        simpa only [z, zstar, coeff, neg_zero] using h
      have hxy : Complex.normSq (x - y) = 1 := by
        rw [show x - y = φ (coeff q - coeff (-q)) by
          dsimp only [x, y]
          simp only [map_sub]
          ring]
        exact hnormSq φ _ hqroot
      have hzz : Complex.normSq (z - zstar) = 1 := by
        rw [show z - zstar = φ (coeff w - coeff (-w)) by
          dsimp only [z, zstar]
          simp only [map_sub]
          ring]
        exact hnormSq φ _ hwroot
      have hyz : Complex.normSq (y - z) = 1 := by
        rw [show y - z = φ (coeff (-q) - coeff w) by
          dsimp only [y, z]
          simp only [map_sub]
          ring]
        exact hnormSq φ _ hcrossroot
      rw [← Complex.normSq_eq_norm_sq]
      change Complex.normSq (φ (coeff q - coeff w)) = 2
      rw [show φ (coeff q - coeff w) = x - z by
        dsimp only [x, z]
        simp only [map_sub]
        ring]
      exact normSq_sub_eq_two_of_conjugate_unit_quadrilateral
        hxz hxstar hzstar hxy hzz hyz
    dsimp only [moment]
    simp_rw [hpoint]
    simp
  rcases hcases with hde | hdcase | hecase
  · exact hcross_false hde.1 hde.2
  · obtain ⟨huone, htone, heone, hdheavy, haone | hvone⟩ := hdcase
    · have hdthree :=
        hmoment_three a₀ (-a₀) r
          (by simpa only [coeff] using hAR)
          (hroot a₀ 0 (by simpa only [coeff] using hA0) huone)
          (hroot (-a₀) 0 (by simpa only [coeff] using hN0)
            (hNzero.trans huone))
          (hroot r 0 (by simpa only [coeff] using hR0) haone)
          (hroot a₀ (-a₀) (by simpa only [coeff] using hAN) htone)
          (hroot (-a₀) r (by simpa only [coeff] using hNR)
            (hNRmoment.trans heone))
      change d = 3 at hdthree
      nlinarith
    · have hdtwo :=
        hmoment_two a₀ r
          (by simpa only [coeff] using hAR)
          (hroot a₀ (-a₀) (by simpa only [coeff] using hAN) htone)
          (hroot r (-r) (by simpa only [coeff] using hRNR) hvone)
          (hroot (-a₀) r (by simpa only [coeff] using hNR)
            (hNRmoment.trans heone))
      change d = 2 at hdtwo
      nlinarith
  · obtain ⟨huone, htone, hdone, heheavy, haone | hvone⟩ := hecase
    · have hethree :=
        hmoment_three a₀ (-a₀) (-r)
          (by simpa only [coeff] using hANR)
          (hroot a₀ 0 (by simpa only [coeff] using hA0) huone)
          (hroot (-a₀) 0 (by simpa only [coeff] using hN0)
            (hNzero.trans huone))
          (hroot (-r) 0 (by simpa only [coeff] using hNR0)
            (hTzero.trans haone))
          (hroot a₀ (-a₀) (by simpa only [coeff] using hAN) htone)
          (hroot (-a₀) (-r) (by simpa only [coeff] using hNNR)
            (hNTmoment.trans hdone))
      change e = 3 at hethree
      nlinarith
    · have hetwo :=
        hmoment_two a₀ (-r)
          (by simpa only [coeff] using hANR)
          (hroot a₀ (-a₀) (by simpa only [coeff] using hAN) htone)
          (by
            simpa only [neg_neg] using
              hroot (-r) r (by simpa only [coeff] using hRNR.symm)
                ((hsymm (-r) r).trans hvone))
          (hroot (-a₀) (-r) (by simpa only [coeff] using hNNR)
            (hNTmoment.trans hdone))
      change e = 2 at hetwo
      nlinarith

end Submission.SmallSevenMaxTwo
