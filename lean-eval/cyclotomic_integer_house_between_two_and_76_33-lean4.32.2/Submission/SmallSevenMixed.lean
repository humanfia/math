import Submission.ShortSums
import Submission.SmallSevenFull
import Submission.SmallSevenSkewPhase

namespace Submission.SmallSevenMixed

open NumberField
open scoped ZMod

set_option maxHeartbeats 1000000

lemma three_tenths_lt_cos_two_pi_div_five :
    (3 : ℝ) / 10 < Real.cos (2 * Real.pi / 5) := by
  rw [show 2 * Real.pi / 5 = 2 * (Real.pi / 5) by ring,
    Real.cos_two_mul, Real.cos_pi_div_five]
  have hsqrt_nonneg : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have hsqrt_sq : (Real.sqrt 5) ^ 2 = 5 := by norm_num
  nlinarith

lemma thirteen_fifths_lt_norm_sq_one_add_primitiveRoot_exp
    {d : ℕ} (hd : 5 ≤ d) :
    (13 : ℝ) / 5 <
      ‖(1 : ℂ) + Complex.exp (2 * Real.pi * Complex.I / d)‖ ^ 2 := by
  let θ : ℝ := 2 * Real.pi / d
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hθ_nonneg : 0 ≤ θ := by
    dsimp [θ]
    positivity
  have hθ_le : θ ≤ 2 * Real.pi / 5 := by
    dsimp [θ]
    rw [div_le_div_iff₀ hd_pos (by norm_num : (0 : ℝ) < 5)]
    have hd_real : (5 : ℝ) ≤ d := by exact_mod_cast hd
    nlinarith [Real.pi_pos]
  have href_le_pi : 2 * Real.pi / 5 ≤ Real.pi := by
    nlinarith [Real.pi_pos]
  have hcos : Real.cos (2 * Real.pi / 5) ≤ Real.cos θ :=
    Real.cos_le_cos_of_nonneg_of_le_pi hθ_nonneg href_le_pi hθ_le
  have hexp : Complex.exp (2 * Real.pi * Complex.I / d) =
      Complex.exp ((θ : ℂ) * Complex.I) := by
    dsimp [θ]
    congr 1
    push_cast
    field_simp [ne_of_gt hd_pos]
  rw [hexp, Complex.sq_norm, Complex.normSq_add]
  simp [Complex.exp_ofReal_mul_I, Complex.normSq_apply,
    Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  nlinarith [three_tenths_lt_cos_two_pi_div_five,
    Real.sin_sq_add_cos_sq θ]

theorem isOfFinOrder_of_sum_two_of_moment_lt_two_of_house_sq_lt_thirteen_fifths
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (n : ℕ) [NeZero n] [IsCyclotomicExtension {n} ℚ K]
    {x : K} (hx_ne : x ≠ 0)
    (hx : Cassels.IsSumOfTwoRootsOfUnity x)
    (ι : K →+* ℂ)
    (hmoment :
      (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
          ∑ g : K ≃ₐ[ℚ] K, ‖ι (g x)‖ ^ 2 < 2)
    (hhouse : house x ^ 2 < (13 : ℝ) / 5) :
    IsOfFinOrder x := by
  obtain ⟨u, v, hu, hv, hsum⟩ := hx
  have hu_ne : u ≠ 0 := RootGeometry.ne_zero_of_isOfFinOrder hu
  let w : K := u⁻¹ * v
  have hw : IsOfFinOrder w := by
    have hu_inv : IsOfFinOrder u⁻¹ := by
      rw [isOfFinOrder_iff_pow_eq_one] at hu ⊢
      obtain ⟨k, hk, huk⟩ := hu
      exact ⟨k, hk, by rw [inv_pow, huk, inv_one]⟩
    exact hu_inv.mul hv
  have hw_primitive : IsPrimitiveRoot w (orderOf w) :=
    IsPrimitiveRoot.orderOf w
  have hfactor : x = u * (1 + w) := by
    rw [hsum]
    dsimp [w]
    field_simp [hu_ne]
  have hhouse_factor : house x = house (1 + w) := by
    rw [hfactor, Cassels.house_mul_eq_of_isOfFinOrder hu]
  by_cases hd_small : orderOf w < 5
  · have hd_pos := hw.orderOf_pos
    interval_cases hd : orderOf w
    · have hw_one : w = 1 := orderOf_eq_one_iff.mp hd
      have htwo : 1 + w = ((2 : ℤ) : K) := by
        rw [hw_one]
        norm_num
      rw [hhouse_factor, htwo, NumberField.house_intCast] at hhouse
      norm_num at hhouse
    · have hw_neg : w = -1 :=
        (by
          apply IsPrimitiveRoot.eq_neg_one_of_two_right
          simpa [hd] using hw_primitive)
      apply (hx_ne ?_).elim
      rw [hfactor, hw_neg]
      ring
    · have hw_three : IsPrimitiveRoot w 3 := by
        simpa [hd] using hw_primitive
      have honew : 1 + w = -w ^ 2 := by
        have hgeom : 1 + w + w ^ 2 = 0 := by
          simpa [Finset.sum_range_succ] using
            hw_three.geom_sum_eq_zero (by norm_num : 1 < 3)
        linear_combination hgeom
      rw [hfactor, honew]
      have hw_two : IsOfFinOrder (w ^ 2) := hw.pow
      have hneg : IsOfFinOrder (-w ^ 2) := by
        simpa only [neg_mul, one_mul] using
          Cassels.finOrder_neg_one.mul hw_two
      exact hu.mul hneg
    · have hw_four : IsPrimitiveRoot w 4 := by
        simpa [hd] using hw_primitive
      have hw_sq : w ^ 2 = -1 := by
        exact (hw_four.pow (by norm_num) (by norm_num)).eq_neg_one_of_two_right
      have hpoint (g : K ≃ₐ[ℚ] K) :
          ‖ι (g x)‖ ^ 2 = 2 := by
        let φ : K →+* ℂ := ι.comp g.toRingHom
        have hu_norm : ‖φ u‖ = 1 :=
          RootGeometry.embedding_norm_eq_one_of_isOfFinOrder φ hu
        have hw_norm : ‖φ w‖ = 1 :=
          RootGeometry.embedding_norm_eq_one_of_isOfFinOrder φ hw
        have hw_normSq : Complex.normSq (φ w) = 1 := by
          rw [Complex.normSq_eq_norm_sq, hw_norm]
          norm_num
        have hw_re : (φ w).re = 0 := by
          have hsq := congrArg φ hw_sq
          have hsq' : (φ w) ^ 2 = -1 := by simpa using hsq
          have hstar :=
            TwoPowerReality.complex_star_eq_inv_of_isOfFinOrder φ hw
          have hw_inv : w⁻¹ = -w := by
            apply mul_left_cancel₀ (RootGeometry.ne_zero_of_isOfFinOrder hw)
            rw [mul_inv_cancel₀ (RootGeometry.ne_zero_of_isOfFinOrder hw),
              mul_neg, ← pow_two, hw_sq]
            norm_num
          rw [hw_inv, map_neg] at hstar
          have hre := congrArg Complex.re hstar
          simp only [Complex.star_def, Complex.conj_re,
            Complex.neg_re] at hre
          linarith
        change ‖φ x‖ ^ 2 = 2
        rw [hfactor, map_mul, norm_mul, hu_norm, one_mul,
          Complex.sq_norm, map_add, map_one, Complex.normSq_add]
        rw [hw_normSq]
        norm_num [hw_re]
      have hmoment_eq :
          (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
              ∑ g : K ≃ₐ[ℚ] K, ‖ι (g x)‖ ^ 2 = 2 := by
        simp_rw [hpoint]
        simp
      linarith
  · push Not at hd_small
    let z : ℂ :=
      Complex.exp (2 * Real.pi * Complex.I / orderOf w)
    have hz : IsPrimitiveRoot z (orderOf w) := by
      dsimp [z]
      exact Complex.isPrimitiveRoot_exp _ hw.orderOf_pos.ne'
    obtain ⟨φ, hφ⟩ :=
      SmallHouse.exists_rat_embedding_of_primitive_root
        (L := K) hw.orderOf_pos hw_primitive hz
    have hu_norm : ‖φ u‖ = 1 :=
      RootGeometry.embedding_norm_eq_one_of_isOfFinOrder φ hu
    have hx_map : φ x = φ u * (1 + z) := by
      rw [hfactor, map_mul, map_add, map_one, hφ]
    have hlower : (13 : ℝ) / 5 < ‖φ x‖ ^ 2 := by
      rw [hx_map, norm_mul, hu_norm, one_mul]
      exact thirteen_fifths_lt_norm_sq_one_add_primitiveRoot_exp hd_small
    have hle := NumberField.norm_embedding_le_house x φ
    have hle_sq : ‖φ x‖ ^ 2 ≤ house x ^ 2 := by
      nlinarith [norm_nonneg (φ x), NumberField.house_nonneg x]
    linarith

lemma minpoly_eq_sq_sub_three_of_sq_eq_three
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    {x : K} (hx_int : IsIntegral ℤ x) (hsq : x ^ 2 = 3) :
    minpoly ℚ x = Polynomial.X ^ 2 - 3 := by
  let p : Polynomial ℚ := Polynomial.X ^ 2 - 3
  have hp_monic : p.Monic := by
    dsimp only [p]
    monicity
    norm_num
  have hp_degree : p.natDegree = 2 := by
    dsimp only [p]
    compute_degree!
  have hx_int_rat : IsIntegral ℚ x := hx_int.tower_top
  have hroot : Polynomial.aeval x p = 0 := by
    simp only [p, map_sub, map_pow, Polynomial.aeval_X, map_ofNat]
    rw [hsq]
    norm_num
  have hdvd : minpoly ℚ x ∣ p := minpoly.dvd ℚ x hroot
  have hdegree_le : (minpoly ℚ x).natDegree ≤ 2 := by
    rw [← hp_degree]
    exact Polynomial.natDegree_le_of_dvd hdvd hp_monic.ne_zero
  have hdegree_ne_one : (minpoly ℚ x).natDegree ≠ 1 := by
    intro hdegree
    rw [minpoly.natDegree_eq_one_iff] at hdegree
    obtain ⟨q, hq⟩ := hdegree
    have hq_int : IsIntegral ℤ q := by
      apply (isIntegral_algebraMap_iff (A := ℚ) (B := K)
        (FaithfulSMul.algebraMap_injective ℚ K)).mp
      rwa [hq]
    obtain ⟨z, hz⟩ : ∃ z : ℤ, q = z :=
      (hq_int.exists_int_iff_exists_rat).mp ⟨q, rfl⟩
    have hq_sq : q ^ 2 = 3 := by
      apply (algebraMap ℚ K).injective
      simpa only [map_pow, map_ofNat, hq] using hsq
    rw [hz] at hq_sq
    have hz_lt : z ≤ 1 ∨ 2 ≤ z := by omega
    rcases hz_lt with hz_le | hz_ge
    · by_cases hz_low : z ≤ -2
      · have hzq : (z : ℚ) ≤ -2 := by exact_mod_cast hz_low
        nlinarith
      · have hz_lower : -1 ≤ z := by omega
        have hzq_lower : (-1 : ℚ) ≤ z := by exact_mod_cast hz_lower
        have hzq_upper : (z : ℚ) ≤ 1 := by exact_mod_cast hz_le
        nlinarith
    · have hzq : (2 : ℚ) ≤ z := by exact_mod_cast hz_ge
      nlinarith
  have hdegree_pos : 0 < (minpoly ℚ x).natDegree :=
    minpoly.natDegree_pos hx_int_rat
  have hdegree : (minpoly ℚ x).natDegree = 2 := by omega
  symm
  apply Polynomial.eq_of_monic_of_dvd_of_natDegree_le
    (minpoly.monic hx_int_rat) hp_monic hdvd
  rw [hdegree, hp_degree]

lemma normalizedTrace_eq_zero_of_sq_eq_three
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    {x : K} (hx_int : IsIntegral ℤ x) (hsq : x ^ 2 = 3) :
    Algebra.normalizedTrace ℚ K x = 0 := by
  have hmin := minpoly_eq_sq_sub_three_of_sq_eq_three hx_int hsq
  rw [Algebra.normalizedTrace_minpoly, hmin]
  have hdegree :
      (Polynomial.X ^ 2 - 3 : Polynomial ℚ).natDegree = 2 := by
    compute_degree!
  have hnext :
      (Polynomial.X ^ 2 - 3 : Polynomial ℚ).nextCoeff = 0 := by
    rw [Polynomial.nextCoeff, hdegree]
    norm_num
  rw [hdegree, hnext]
  norm_num

theorem absolute_moment_sub_eq_two_of_real_root_and_unit_chord
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (n : ℕ) [NeZero n] [IsCyclotomicExtension {n} ℚ K]
    {x y ystar : K}
    (hx_root : IsOfFinOrder x) (hy_root : IsOfFinOrder y)
    (hx_real : x ∈ NumberField.maximalRealSubfield K)
    (hstar : ∀ φ : K →+* ℂ, φ ystar = star (φ y))
    (htrace_int : IsIntegral ℤ (y + ystar))
    (htrace_sq : (y + ystar) ^ 2 = 3)
    (ι : K →+* ℂ) :
    (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
        ∑ g : K ≃ₐ[ℚ] K, ‖ι (g (y - x))‖ ^ 2 = 2 := by
  letI : IsGalois ℚ K :=
    IsCyclotomicExtension.isGalois {n} ℚ K
  let G := K ≃ₐ[ℚ] K
  let T : K := y + ystar
  have hTtrace : Algebra.normalizedTrace ℚ K T = 0 := by
    apply normalizedTrace_eq_zero_of_sq_eq_three
    · simpa only [T] using htrace_int
    · simpa only [T] using htrace_sq
  have hsum_complex : ∑ g : G, ι (g T) = 0 := by
    have havg := Cassels.normalized_trace_eq_orbit_average T ι
    rw [hTtrace] at havg
    norm_num at havg
    exact havg
  have hsum_re : ∑ g : G, (ι (g T)).re = 0 := by
    calc
      ∑ g : G, (ι (g T)).re =
          ∑ g : G, Complex.reCLM (ι (g T)) := by
            apply Finset.sum_congr rfl
            intro g _
            rfl
      _ = Complex.reCLM (∑ g : G, ι (g T)) := by rw [map_sum]
      _ = 0 := by rw [hsum_complex]; simp
  rcases Cassels.eq_one_or_neg_one_of_isOfFinOrder_of_real
      hx_real hx_root ι with hx | hx
  · have hpoint (g : G) :
        ‖ι (g (y - x))‖ ^ 2 = 2 - (ι (g T)).re := by
      let φ : K →+* ℂ := ι.comp g.toRingHom
      have hynorm : Complex.normSq (φ y) = 1 := by
        rw [Complex.normSq_eq_norm_sq,
          RootGeometry.embedding_norm_eq_one_of_isOfFinOrder φ hy_root]
        norm_num
      have hTmap : φ T = φ y + star (φ y) := by
        simp only [T, map_add]
        rw [hstar φ]
      change ‖φ (y - x)‖ ^ 2 = 2 - (φ T).re
      rw [hx, map_sub, map_one, Complex.sq_norm, Complex.normSq_apply]
      rw [hTmap]
      simp only [Complex.add_re, Complex.star_def, Complex.conj_re,
        Complex.one_re, Complex.one_im, Complex.sub_re, Complex.sub_im]
      rw [Complex.normSq_apply] at hynorm
      nlinarith
    simp_rw [hpoint]
    rw [Finset.sum_sub_distrib, hsum_re]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, sub_zero]
    have hcard_ne : (Fintype.card G : ℝ) ≠ 0 := by positivity
    field_simp
  · have hpoint (g : G) :
        ‖ι (g (y - x))‖ ^ 2 = 2 + (ι (g T)).re := by
      let φ : K →+* ℂ := ι.comp g.toRingHom
      have hynorm : Complex.normSq (φ y) = 1 := by
        rw [Complex.normSq_eq_norm_sq,
          RootGeometry.embedding_norm_eq_one_of_isOfFinOrder φ hy_root]
        norm_num
      have hTmap : φ T = φ y + star (φ y) := by
        simp only [T, map_add]
        rw [hstar φ]
      change ‖φ (y - x)‖ ^ 2 = 2 + (φ T).re
      rw [hx, map_sub, map_neg, map_one, Complex.sq_norm,
        Complex.normSq_apply]
      rw [hTmap]
      simp only [Complex.add_re, Complex.star_def, Complex.conj_re,
        Complex.neg_re, Complex.neg_im, Complex.sub_re, Complex.sub_im,
        Complex.one_re, Complex.one_im]
      rw [Complex.normSq_apply] at hynorm
      nlinarith
    simp_rw [hpoint]
    rw [Finset.sum_add_distrib, hsum_re]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, add_zero]
    have hcard_ne : (Fintype.card G : ℝ) ≠ 0 := by positivity
    field_simp

theorem isOfFinOrder_of_skew_three_phase_bounds_of_constant_root
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (m : ℕ) [NeZero m] [Fact (Nat.Prime 7)]
    [IsCyclotomicExtension {7 * m} ℚ K]
    {e d : K} (hd_int : IsIntegral ℤ d) (hd_ne : d ≠ 0)
    (he_root : IsOfFinOrder e)
    (S : Finset (ZMod 7)) (hcard : S.card = 3)
    (hzero : (0 : ZMod 7) ∉ S)
    (hskew : PeriodEnergy.dilate (-1) S =
      Finset.univ \ insert 0 S)
    (hstar_d : ∀ φ : K →+* ℂ, star (φ d) = -(φ d))
    (hphase : ∀ (φ : K →+* ℂ) (q : ZMod 7), q ≠ 0 →
      let hω := Cassels.phaseRoot_isPrimitive 7 m φ
      let A := φ e + φ d * PeriodEnergy.periodValue hω S q
      A.im = 0 ∧ ‖A‖ < (76 : ℝ) / 33) :
    IsOfFinOrder d := by
  have hembedding (φ : K →+* ℂ) :
      Complex.normSq (φ d) < (3 : ℝ) / 2 := by
    let hω : IsPrimitiveRoot (Cassels.phaseRoot 7 m φ) 7 :=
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
    have hmom : (∑ q ∈ T, y q) = (21 : ℝ) / 2 := by
      simpa only [T, y] using
        SmallSevenSkewPhase.centered_period_sum
          hω S hcard hzero hskew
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
      simpa only [P] using
        SmallSevenSkewPhase.centered_period_neg
          hω S hzero hskew q hq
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
    have hnormSq_e : Complex.normSq (φ e) = 1 := by
      rw [Complex.normSq_eq_norm_sq,
        RootGeometry.embedding_norm_eq_one_of_isOfFinOrder φ he_root]
      norm_num
    let D : ℝ := Complex.normSq (φ d)
    have hD_nonneg : 0 ≤ D := Complex.normSq_nonneg _
    have htnorm : Complex.normSq t = D * y q := by
      dsimp only [t, y, D]
      rw [Complex.normSq_mul]
    have ht_real_sq : Complex.normSq t = t.re ^ 2 := by
      rw [Complex.normSq_apply, htim]
      ring
    have htsq : (7 : ℝ) / 4 * D ≤ t.re ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hyq hD_nonneg
      rw [← htnorm, ht_real_sq] at hmul
      simpa only [mul_comm] using hmul
    have hdre : (φ d).re = 0 := by
      have h := congrArg Complex.re (hstar_d φ)
      simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at h
      linarith
    have hdim_sq : (φ d).im ^ 2 = D := by
      dsimp only [D]
      rw [Complex.normSq_apply, hdre]
      ring
    have heq : φ e = u + φ d / 2 := by
      dsimp only [u]
      ring
    have hu_relation : u.re ^ 2 + D / 4 = 1 := by
      rw [heq, Complex.normSq_apply] at hnormSq_e
      simp only [Complex.add_re, Complex.add_im, Complex.div_re,
        Complex.div_im, hdre, huim] at hnormSq_e
      norm_num at hnormSq_e
      nlinarith [hdim_sq]
    have hAabs : |u.re + t.re| < (76 : ℝ) / 33 := by
      have heqA : u + t = (((u.re + t.re : ℝ) : ℝ) : ℂ) := by
        apply Complex.ext
        · simp
        · simp [huim, htim]
      rw [hAu, heqA, Complex.norm_real, Real.norm_eq_abs] at hA
      exact hA.2
    have hBabs : |u.re - t.re| < (76 : ℝ) / 33 := by
      have heqB : u - t = (((u.re - t.re : ℝ) : ℝ) : ℂ) := by
        apply Complex.ext
        · simp
        · simp [huim, htim]
      rw [hBu, heqB, Complex.norm_real, Real.norm_eq_abs] at hB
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
          rw [abs_of_nonpos (sub_nonpos.mpr
            (le_trans (le_of_lt hu) ht))] at hBabs
          linarith
        · push Not at ht
          rw [abs_of_neg hu, abs_of_neg ht]
          rw [abs_of_neg (add_neg hu ht)] at hAabs
          linarith
    have ht_abs_lt : |t.re| < (76 : ℝ) / 33 := by
      nlinarith [abs_nonneg u.re]
    have ht_sq_lt :
        t.re ^ 2 < ((76 : ℝ) / 33) ^ 2 := by
      nlinarith [sq_abs t.re, abs_nonneg t.re]
    have hD_rough : D < (61 : ℝ) / 20 := by
      nlinarith [htsq]
    have hD_two : D < 2 := by
      by_contra hDnot
      push Not at hDnot
      have hu_abs_lower : (12 : ℝ) / 25 < |u.re| := by
        nlinarith [sq_abs u.re, abs_nonneg u.re]
      have ht_abs_lower : (187 : ℝ) / 100 < |t.re| := by
        nlinarith [sq_abs t.re, abs_nonneg t.re, htsq]
      nlinarith
    change D < (3 : ℝ) / 2
    by_contra hDnot
    push Not at hDnot
    have hu_abs_lower : (7 : ℝ) / 10 < |u.re| := by
      nlinarith [sq_abs u.re, abs_nonneg u.re]
    have ht_abs_lower : (81 : ℝ) / 50 < |t.re| := by
      nlinarith [sq_abs t.re, abs_nonneg t.re, htsq]
    nlinarith
  have hd_house_sq : house d ^ 2 < (3 : ℝ) / 2 := by
    obtain ⟨φ, -, hφ⟩ := Finset.exists_mem_eq_sup'
      (Finset.univ_nonempty :
        (Finset.univ : Finset (K →+* ℂ)).Nonempty)
      (fun σ : K →+* ℂ => ‖σ d‖₊)
    have hhouse : house d = ‖φ d‖ := by
      rw [NumberField.house_eq_sup', hφ]
      rfl
    rw [hhouse]
    simpa only [Complex.normSq_eq_norm_sq] using hembedding φ
  exact Cassels.isOfFinOrder_of_house_sq_lt_three_halves
    (7 * m) hd_int hd_ne hd_house_sq

theorem isOfFinOrder_of_pair_phase_bounds_of_moment_lt_two
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (m : ℕ) [NeZero m] [Fact (Nat.Prime 7)]
    [IsCyclotomicExtension {7 * m} ℚ K]
    (hpm : Nat.Coprime 7 m)
    {β e d dneg : K}
    (hβ_upper : house β < (76 : ℝ) / 33)
    (he_lower :
      e ∈ Cassels.lowerCyclotomicField (K := K) 7 m)
    (hd_lower :
      d ∈ Cassels.lowerCyclotomicField (K := K) 7 m)
    (hdneg_lower :
      dneg ∈ Cassels.lowerCyclotomicField (K := K) 7 m)
    (r : ZMod 7) (hr0 : r ≠ 0)
    (hformula :
      let weight : ZMod 7 → K :=
        Cassels.squarefreeWeight (K := K) 7 m
      β = e + weight r * d + weight (-r) * dneg)
    (hstar : ∀ φ : K →+* ℂ, φ dneg = star (φ d))
    (hd_int : IsIntegral ℤ d) (hd_ne : d ≠ 0)
    (ι : K →+* ℂ)
    (hd_moment :
      (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
          ∑ g : K ≃ₐ[ℚ] K, ‖ι (g d)‖ ^ 2 < 2) :
    IsOfFinOrder d := by
  let weight : ZMod 7 → K :=
    Cassels.squarefreeWeight (K := K) 7 m
  change β = e + weight r * d + weight (-r) * dneg at hformula
  have hembedding (φ : K →+* ℂ) :
      Complex.normSq (φ d) < (13 : ℝ) / 5 := by
    let hω : IsPrimitiveRoot (Cassels.phaseRoot 7 m φ) 7 :=
      Cassels.phaseRoot_isPrimitive 7 m φ
    let χ : ZMod 7 → ℂ :=
      AddChar.zmodChar 7 hω.pow_eq_one
    let z : ℂ := φ d
    let R : ZMod 7 := -(r * Cassels.excludedPhase 7 m)
    have hR : R ≠ 0 := by
      dsimp only [R]
      exact neg_ne_zero.mpr
        (mul_ne_zero hr0 (Cassels.excludedPhase_ne_zero 7 m hpm))
    let P : ZMod 7 → ℂ := fun q =>
      χ (-(R * q)) * z + star (χ (-(R * q)) * z)
    have hweight (q : ZMod 7) :
        φ (weight (q * r)) = χ (-(R * q)) := by
      simp only [weight, Cassels.squarefreeWeight,
        Cassels.algebraicPhaseChar, AddChar.zmodChar_apply, map_pow,
        χ, Cassels.phaseRoot, Cassels.algebraicPhaseRoot]
      congr 1
      dsimp only [R]
      ring
    have hweight_neg_map (s : ZMod 7) :
        φ (weight (-s)) = star (φ (weight s)) := by
      have hweight_neg : weight (-s) = (weight s)⁻¹ := by
        simp only [weight, Cassels.squarefreeWeight,
          Cassels.algebraicPhaseChar]
        rw [show -s * Cassels.excludedPhase 7 m =
          -(s * Cassels.excludedPhase 7 m) by ring,
          AddChar.map_neg_eq_inv]
      rw [hweight_neg, map_inv₀]
      simpa only [map_inv₀, weight] using
        (TwoPowerReality.complex_star_eq_inv_of_isOfFinOrder φ
          (Cassels.squarefreeWeight_isOfFinOrder
            (K := K) 7 m s)).symm
    have hPreal (q : ZMod 7) : star (P q) = P q := by
      simp only [P, star_add, star_star]
      ring
    have hPnorm (q : ZMod 7) : ‖P q‖ = |(P q).re| := by
      have hreal : P q = (((P q).re : ℝ) : ℂ) := by
        exact (Complex.conj_eq_iff_re.mp (hPreal q)).symm
      rw [hreal, Complex.norm_real, Real.norm_eq_abs]
      simp
    have hmap (q : ZMod 7) (hq : q ≠ 0) :
        ∃ g : K ≃ₐ[ℚ] K, φ (g β) = φ e + P q := by
      obtain ⟨g, hfix, hdilate⟩ :=
        SquarefreeLinear.exists_fixing_aut_weight_dilate
          (K := K) 7 m hpm q hq
      refine ⟨g, ?_⟩
      calc
        φ (g β) =
            φ (g (e + weight r * d + weight (-r) * dneg)) := by
              rw [hformula]
        _ = φ e + P q := by
          simp only [map_add, map_mul]
          rw [hfix e he_lower, hfix d hd_lower,
            hfix dneg hdneg_lower, hdilate r, hdilate (-r),
            hstar φ]
          rw [hweight q]
          have hneg :
              φ (weight (q * (-r))) =
                star (χ (-(R * q))) := by
            rw [show q * (-r) = -(q * r) by ring,
              hweight_neg_map, hweight q]
          rw [hneg]
          dsimp only [P, z]
          rw [star_mul]
          ring
    obtain ⟨q, hq0, hqnorm⟩ :=
      PhaseGeometry.exists_fourier_pair_norm_ge_seventeen_tenths_avoiding
        (p := 7) (by norm_num) hω R hR z 0
    have hqnorm' : (17 : ℝ) / 10 * ‖z‖ ≤ ‖P q‖ := by
      simpa only [P, χ] using hqnorm
    have hq0' : q ≠ 0 := by simpa using hq0
    by_cases hqsign : 0 ≤ (P q).re
    · have hqpos : (17 : ℝ) / 10 * ‖z‖ ≤ (P q).re := by
        rw [hPnorm q, abs_of_nonneg hqsign] at hqnorm'
        exact hqnorm'
      obtain ⟨s, hs0, hsneg⟩ :=
        SmallSevenFull.exists_fourier_pair_re_ge_twenty_nine_twenty_fifths_avoiding
          hω R hR (-z) 0
      have hs0' : s ≠ 0 := by simpa using hs0
      have hsneg' :
          (P s).re ≤ -(29 : ℝ) / 25 * ‖z‖ := by
        have hs := hsneg
        simp only [P, χ, norm_neg] at hs ⊢
        have hneg :
            (χ (-(R * s)) * -z +
                star (χ (-(R * s)) * -z)).re =
              -(P s).re := by
          have hcomplex :
              χ (-(R * s)) * -z +
                  star (χ (-(R * s)) * -z) =
                -(χ (-(R * s)) * z +
                  star (χ (-(R * s)) * z)) := by
            rw [mul_neg, star_neg]
            ring
          exact congrArg Complex.re hcomplex
        rw [hneg] at hs
        linarith
      obtain ⟨gq, hgq⟩ := hmap q hq0'
      obtain ⟨gs, hgs⟩ := hmap s hs0'
      have hgq_upper : (φ (gq β)).re < (76 : ℝ) / 33 := by
        have hre_le : (φ (gq β)).re ≤ ‖φ (gq β)‖ :=
          le_trans (le_abs_self _) (Complex.abs_re_le_norm _)
        exact hre_le.trans_lt
          (Helpers.embedding_norm_lt_of_house_lt hβ_upper
            (φ.comp gq.toRingHom))
      have hgs_lower : -(76 : ℝ) / 33 < (φ (gs β)).re := by
        have hnorm : ‖φ (gs β)‖ < (76 : ℝ) / 33 := by
          simpa using
          Helpers.embedding_norm_lt_of_house_lt hβ_upper
            (φ.comp gs.toRingHom)
        have hneg_re : -(φ (gs β)).re ≤ ‖φ (gs β)‖ :=
          le_trans (neg_le_abs _) (Complex.abs_re_le_norm _)
        linarith
      have hnorm_upper :
          (143 : ℝ) / 50 * ‖z‖ < (152 : ℝ) / 33 := by
        rw [hgq, Complex.add_re] at hgq_upper
        rw [hgs, Complex.add_re] at hgs_lower
        nlinarith
      have hrat :
          ((152 : ℝ) / 33 * (50 : ℝ) / 143) ^ 2 <
            (13 : ℝ) / 5 := by norm_num
      have hz_nonneg : 0 ≤ ‖z‖ := norm_nonneg z
      have hz_lt :
          ‖z‖ < (152 : ℝ) / 33 * (50 : ℝ) / 143 := by
        nlinarith
      change Complex.normSq z < (13 : ℝ) / 5
      rw [Complex.normSq_eq_norm_sq]
      nlinarith
    · push Not at hqsign
      have hqneg : (P q).re ≤ -(17 : ℝ) / 10 * ‖z‖ := by
        rw [hPnorm q, abs_of_neg hqsign] at hqnorm'
        linarith
      obtain ⟨s, hs0, hspos⟩ :=
        SmallSevenFull.exists_fourier_pair_re_ge_twenty_nine_twenty_fifths_avoiding
          hω R hR z 0
      have hs0' : s ≠ 0 := by simpa using hs0
      have hspos' :
          (29 : ℝ) / 25 * ‖z‖ ≤ (P s).re := by
        simpa only [P, χ] using hspos
      obtain ⟨gq, hgq⟩ := hmap q hq0'
      obtain ⟨gs, hgs⟩ := hmap s hs0'
      have hgs_upper : (φ (gs β)).re < (76 : ℝ) / 33 := by
        have hre_le : (φ (gs β)).re ≤ ‖φ (gs β)‖ :=
          le_trans (le_abs_self _) (Complex.abs_re_le_norm _)
        exact hre_le.trans_lt
          (Helpers.embedding_norm_lt_of_house_lt hβ_upper
            (φ.comp gs.toRingHom))
      have hgq_lower : -(76 : ℝ) / 33 < (φ (gq β)).re := by
        have hnorm : ‖φ (gq β)‖ < (76 : ℝ) / 33 := by
          simpa using
          Helpers.embedding_norm_lt_of_house_lt hβ_upper
            (φ.comp gq.toRingHom)
        have hneg_re : -(φ (gq β)).re ≤ ‖φ (gq β)‖ :=
          le_trans (neg_le_abs _) (Complex.abs_re_le_norm _)
        linarith
      have hnorm_upper :
          (143 : ℝ) / 50 * ‖z‖ < (152 : ℝ) / 33 := by
        rw [hgs, Complex.add_re] at hgs_upper
        rw [hgq, Complex.add_re] at hgq_lower
        nlinarith
      have hrat :
          ((152 : ℝ) / 33 * (50 : ℝ) / 143) ^ 2 <
            (13 : ℝ) / 5 := by norm_num
      have hz_nonneg : 0 ≤ ‖z‖ := norm_nonneg z
      have hz_lt :
          ‖z‖ < (152 : ℝ) / 33 * (50 : ℝ) / 143 := by
        nlinarith
      change Complex.normSq z < (13 : ℝ) / 5
      rw [Complex.normSq_eq_norm_sq]
      nlinarith
  have hd_house :
      house d ^ 2 < (13 : ℝ) / 5 := by
    obtain ⟨φ, -, hφ⟩ := Finset.exists_mem_eq_sup'
      (Finset.univ_nonempty :
        (Finset.univ : Finset (K →+* ℂ)).Nonempty)
      (fun σ : K →+* ℂ => ‖σ d‖₊)
    have hhouse : house d = ‖φ d‖ := by
      rw [NumberField.house_eq_sup', hφ]
      rfl
    rw [hhouse]
    simpa only [Complex.normSq_eq_norm_sq] using hembedding φ
  rcases
      Cassels.isOfFinOrder_or_isSumOfTwoRootsOfUnity_of_absolute_moment_lt_two
        (7 * m) hd_int hd_ne ι hd_moment with hd_root | hd_two
  · exact hd_root
  · exact
      isOfFinOrder_of_sum_two_of_moment_lt_two_of_house_sq_lt_thirteen_fifths
        (7 * m) hd_ne hd_two ι hd_moment hd_house

end Submission.SmallSevenMixed
