import Submission.SmallSeven
import Submission.SmallSevenCardFourPhase
import Submission.SmallSevenMaxTwo

namespace Submission.SmallSevenCardFour

open NumberField
open scoped ZMod

set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

theorem seven_card_four_differences_isOfFinOrder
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
    (hcard : (SmallSquarefree.baseSupport (K := K) 7 m f).card = 4) :
    ∀ x ∈ SmallSquarefree.baseSupport (K := K) 7 m f,
      IsOfFinOrder
        (Cassels.squarefreeCoeff (K := K) 7 m f x -
          Cassels.squarefreeCoeff (K := K) 7 m f 0) := by
  classical
  letI : IsGalois ℚ K :=
    IsCyclotomicExtension.isGalois {7 * m} ℚ K
  let G := K ≃ₐ[ℚ] K
  let coeff : ZMod 7 → K :=
    Cassels.squarefreeCoeff (K := K) 7 m f
  let diff : ZMod 7 → K := fun x => coeff x - coeff 0
  let moment : ZMod 7 → ZMod 7 → ℝ := fun x y =>
    (Fintype.card G : ℝ)⁻¹ *
      ∑ g : G, ‖ι (g (coeff x - coeff y))‖ ^ 2
  let mu : ZMod 7 → ℝ := fun x => moment x 0
  let D : Finset (ZMod 7) :=
    SmallSquarefree.baseSupport (K := K) 7 m f
  have hDneg : PeriodEnergy.NegationStable D := by
    simpa only [D] using
      SmallSquarefree.baseSupport_negationStable 7 m hpm f hβ hβ_real
  have hDcard : D.card = 4 := by
    simpa only [D] using hcard
  obtain ⟨r, hr0, hD⟩ :=
    SmallSeven.negationStable_card_four_seven_normal_form D hDneg hDcard
  let s : ZMod 7 := r + r + r
  have hs : s = r + r + r := rfl
  have hmul (k : ZMod 7) (hk : k ≠ 0) : k * r ≠ 0 :=
    mul_ne_zero hk hr0
  have htwo : (2 : ZMod 7) ≠ 0 :=
    PhaseFour.zmod_natCast_ne_zero_of_pos_of_lt
      (p := 7) (k := 2) (by norm_num) (by norm_num)
  have hthree : (3 : ZMod 7) ≠ 0 :=
    PhaseFour.zmod_natCast_ne_zero_of_pos_of_lt
      (p := 7) (k := 3) (by norm_num) (by norm_num)
  have hfour : (4 : ZMod 7) ≠ 0 :=
    PhaseFour.zmod_natCast_ne_zero_of_pos_of_lt
      (p := 7) (k := 4) (by norm_num) (by norm_num)
  have h2r : r + r ≠ 0 := by
    intro h
    exact hmul 2 htwo (by linear_combination h)
  have hs0 : s ≠ 0 := by
    intro h
    exact hmul 3 hthree
      (by rw [hs] at h; linear_combination h)
  have hrneg : r ≠ -r := by
    intro h
    apply h2r
    linear_combination h
  have hsneg : s ≠ -s := by
    intro h
    exact mul_ne_zero htwo hs0
      (by linear_combination h)
  have hrs : r ≠ s := by
    intro h
    apply h2r
    rw [hs] at h
    linear_combination -h
  have hrns : r ≠ -s := by
    intro h
    exact hmul 4 hfour
      (by rw [hs] at h; linear_combination h)
  have hnrs : -r ≠ s := by
    intro h
    exact hrns (by simpa using congrArg Neg.neg h)
  have hnrns : -r ≠ -s := by
    intro h
    exact hrs (by simpa using congrArg Neg.neg h)
  have hsupport (x : ZMod 7) (hx : x ∈ D) :
      coeff x ≠ coeff 0 := by
    simpa only [D, SmallSquarefree.baseSupport, Finset.mem_filter,
      Finset.mem_univ, true_and, coeff] using hx
  have hrD : r ∈ D := by simp [hD]
  have hnrD : -r ∈ D := by simp [hD]
  have hsD : s ∈ D := by simp [hD, hs]
  have hnsD : -s ∈ D := by simp [hD, hs]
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
  have hnonneg (x y : ZMod 7) : 0 ≤ moment x y := by
    dsimp only [moment]
    positivity
  have hzero (x y : ZMod 7) (hxy : coeff x = coeff y) :
      moment x y = 0 := by
    dsimp only [moment]
    rw [hxy, sub_self]
    simp
  have heach (x y : ZMod 7) (hxy : coeff x ≠ coeff y) :
      1 ≤ moment x y :=
    OrbitMoments.one_le_absolute_second_moment
      ((Cassels.squarefreeCoeff_isIntegral (K := K) 7 m f x).sub
        (Cassels.squarefreeCoeff_isIntegral (K := K) 7 m f y))
      (sub_ne_zero.mpr hxy) ι
  have hroot_lt (x y : ZMod 7) (hxy : coeff x ≠ coeff y)
      (hlt : moment x y < (3 : ℝ) / 2) :
      IsOfFinOrder (coeff x - coeff y) := by
    apply Cassels.isOfFinOrder_of_absolute_moment_lt_three_halves
      (7 * m)
      ((Cassels.squarefreeCoeff_isIntegral (K := K) 7 m f x).sub
        (Cassels.squarefreeCoeff_isIntegral (K := K) 7 m f y))
      (sub_ne_zero.mpr hxy) ι
    simpa only [moment, coeff, G] using hlt
  have hroot_one (x y : ZMod 7) (hxy : coeff x ≠ coeff y)
      (hone : moment x y = 1) :
      IsOfFinOrder (coeff x - coeff y) :=
    hroot_lt x y hxy (by rw [hone]; norm_num)
  have hgap (x y : ZMod 7) (hxy : coeff x ≠ coeff y) :
      moment x y = 1 ∨ (3 : ℝ) / 2 ≤ moment x y := by
    by_cases hlt : moment x y < (3 : ℝ) / 2
    · left
      have h :=
        SmallOddSquarefree.absolute_moment_eq_one_of_isOfFinOrder
          (hroot_lt x y hxy hlt) ι
      simpa only [moment, coeff, G] using h
    · exact Or.inr (le_of_not_gt hlt)
  let a : ℝ := moment r 0
  let b : ℝ := moment s 0
  let c : ℝ := moment r (-r)
  let d : ℝ := moment s (-s)
  let e : ℝ := moment r s
  let v : ℝ := moment r (-s)
  have ha_lower : 1 ≤ a :=
    heach r 0 (hsupport r hrD)
  have hb_lower : 1 ≤ b :=
    heach s 0 (hsupport s hsD)
  have hnr0 : moment (-r) 0 = a := by
    simpa only [neg_zero] using hnegmoment r 0
  have hns0 : moment (-s) 0 = b := by
    simpa only [neg_zero] using hnegmoment s 0
  have hnrs_moment : moment (-r) s = v := by
    calc
      moment (-r) s = moment r (-s) := by
        simpa only [neg_neg] using hnegmoment r (-s)
      _ = v := rfl
  have hnrns_moment : moment (-r) (-s) = e := by
    exact (hnegmoment r s).trans rfl
  let C : Finset (ZMod 7) := Finset.univ \ D
  have hCcard : C.card = 3 := by
    dsimp only [C]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ D),
      Finset.card_univ, ZMod.card, hDcard]
  have hbase (x : ZMod 7) (hx : x ∈ C) : coeff x = coeff 0 := by
    have hxD : x ∉ D := (Finset.mem_sdiff.mp hx).2
    simpa only [D, SmallSquarefree.baseSupport, Finset.mem_filter,
      Finset.mem_univ, true_and, not_ne_iff, coeff] using hxD
  have hCr : Disjoint C {r} := by
    rw [Finset.disjoint_singleton_right]
    intro hx
    exact (Finset.mem_sdiff.mp hx).2 hrD
  have hCnr : Disjoint C {-r} := by
    rw [Finset.disjoint_singleton_right]
    intro hx
    exact (Finset.mem_sdiff.mp hx).2 hnrD
  have hCs : Disjoint C {s} := by
    rw [Finset.disjoint_singleton_right]
    intro hx
    exact (Finset.mem_sdiff.mp hx).2 hsD
  have hCns : Disjoint C {-s} := by
    rw [Finset.disjoint_singleton_right]
    intro hx
    exact (Finset.mem_sdiff.mp hx).2 hnsD
  have hrnr : Disjoint ({r} : Finset (ZMod 7)) {-r} := by
    simp [hrneg]
  have hrs' : Disjoint ({r} : Finset (ZMod 7)) {s} := by
    simp [hrs]
  have hrns' : Disjoint ({r} : Finset (ZMod 7)) {-s} := by
    simp [hrns]
  have hnrs' : Disjoint ({-r} : Finset (ZMod 7)) {s} := by
    simp [hnrs]
  have hnrns' : Disjoint ({-r} : Finset (ZMod 7)) {-s} := by
    simp [hnrns]
  have hsns : Disjoint ({s} : Finset (ZMod 7)) {-s} := by
    simp [hsneg]
  have huniv :
      C ∪ {r} ∪ {-r} ∪ {s} ∪ {-s} =
        (Finset.univ : Finset (ZMod 7)) := by
    ext x
    simp only [C, Finset.mem_union, Finset.mem_sdiff,
      Finset.mem_univ, true_and, Finset.mem_singleton]
    rw [hD]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hdiag (x : ZMod 7) : moment x x = 0 :=
    hzero x x rfl
  have hCC : ∀ x ∈ C, ∀ y ∈ C, moment x y = 0 := by
    intro x hx y hy
    exact hzero x y ((hbase x hx).trans (hbase y hy).symm)
  have hCleft (x : ZMod 7) (hx : x ∈ C) (y : ZMod 7) :
      moment x y = moment y 0 := by
    rw [hsymm]
    dsimp only [moment]
    rw [hbase x hx]
  have hCright (x : ZMod 7) (hx : x ∈ C) (y : ZMod 7) :
      moment y x = moment y 0 := by
    dsimp only [moment]
    rw [hbase x hx]
  have hsum :=
    SmallSevenMaxTwo.five_block_pair_sum
      moment C {r} {-r} {s} {-s}
      hCr hCnr hCs hCns hrnr hrs' hrns' hnrs' hnrns' hsns huniv
      3 1 1 1 1 hCcard (by simp) (by simp) (by simp) (by simp)
      a a b b c e v v e d
      hCC
      (by
        intro x hx y hy
        rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]
        exact hdiag r)
      (by
        intro x hx y hy
        rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]
        exact hdiag (-r))
      (by
        intro x hx y hy
        rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]
        exact hdiag s)
      (by
        intro x hx y hy
        rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]
        exact hdiag (-s))
      (by
        intro x hx y hy
        rw [Finset.mem_singleton.mp hy]
        exact (hCleft x hx r).trans rfl)
      (by
        intro x hx y hy
        rw [Finset.mem_singleton.mp hx]
        exact (hCright y hy r).trans rfl)
      (by
        intro x hx y hy
        rw [Finset.mem_singleton.mp hy]
        exact (hCleft x hx (-r)).trans hnr0)
      (by
        intro x hx y hy
        rw [Finset.mem_singleton.mp hx]
        exact (hCright y hy (-r)).trans hnr0)
      (by
        intro x hx y hy
        rw [Finset.mem_singleton.mp hy]
        exact (hCleft x hx s).trans rfl)
      (by
        intro x hx y hy
        rw [Finset.mem_singleton.mp hx]
        exact (hCright y hy s).trans rfl)
      (by
        intro x hx y hy
        rw [Finset.mem_singleton.mp hy]
        exact (hCleft x hx (-s)).trans hns0)
      (by
        intro x hx y hy
        rw [Finset.mem_singleton.mp hx]
        exact (hCright y hy (-s)).trans hns0)
      (by
        intro x hx y hy
        rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy])
      (by
        intro x hx y hy
        rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy,
          hsymm])
      (by
        intro x hx y hy
        rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy])
      (by
        intro x hx y hy
        rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy,
          hsymm])
      (by
        intro x hx y hy
        rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy])
      (by
        intro x hx y hy
        rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy,
          hsymm])
      (by
        intro x hx y hy
        rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy,
          hnrs_moment])
      (by
        intro x hx y hy
        rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy,
          hsymm, hnrs_moment])
      (by
        intro x hx y hy
        rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy,
          hnrns_moment])
      (by
        intro x hx y hy
        rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy,
          hsymm, hnrns_moment])
      (by
        intro x hx y hy
        rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy])
      (by
        intro x hx y hy
        rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy,
          hsymm])
  have hsum' :
      (∑ x : ZMod 7, ∑ y : ZMod 7, moment x y) =
        12 * a + 12 * b + 2 * c + 2 * d + 4 * e + 4 * v := by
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
      12 * a + 12 * b + 2 * c + 2 * d + 4 * e + 4 * v < 45 := by
    rw [← hsum', ← htotal]
    change (Fintype.card G : ℝ)⁻¹ *
      ∑ g : G, ‖ι (g β)‖ ^ 2 < (15 : ℝ) / 4 at hM
    nlinarith
  have houtside (x : ZMod 7) (hx : x ∉ D) : diff x = 0 := by
    have heq : coeff x = coeff 0 := by
      by_contra hne
      exact hx (by
        simpa only [D, SmallSquarefree.baseSupport, Finset.mem_filter,
          Finset.mem_univ, true_and, coeff] using hne)
    exact sub_eq_zero.mpr heq
  have hstar (φ : K →+* ℂ) (x : ZMod 7) :
      star (φ (diff x)) = φ (diff (-x)) := by
    have h :=
      Cassels.star_embedding_squarefreeCoeff_sub_eq_neg_of_real
        7 m hpm f hβ hβ_real φ x 0
    change star (φ (diff x)) = φ (coeff (-x) - coeff (-0)) at h
    simpa only [neg_zero] using h
  have hphase_upper (φ : K →+* ℂ) (q : ZMod 7) (hq : q ≠ 0) :
      ‖PhaseFour.pair (Cassels.phaseRoot_isPrimitive 7 m φ)
          r (φ (diff r)) q +
        PhaseFour.pair (Cassels.phaseRoot_isPrimitive 7 m φ)
          s (φ (diff s)) q‖ < (76 : ℝ) / 33 := by
    let χ : AddChar (ZMod 7) ℂ := AddChar.zmodChar 7
      (Cassels.phaseRoot_isPrimitive 7 m φ).pow_eq_one
    obtain ⟨hk, hembed⟩ :=
      SquarefreeLargeOrbit.embedding_shifted_squarefreePhaseAut_eq_difference_fourier
        7 m hpm f hβ φ 0 q hq
    change φ (Cassels.squarefreePhaseAut 7 m hpm
        (q + Cassels.excludedPhase 7 m) hk β) =
      ∑ x : ZMod 7, χ (-(x * q)) * φ (diff x) at hembed
    have hsum :
        (∑ x : ZMod 7, χ (-(x * q)) * φ (diff x)) =
          χ (-(r * q)) * φ (diff r) +
            χ (-((-r) * q)) * φ (diff (-r)) +
          (χ (-(s * q)) * φ (diff s) +
            χ (-((-s) * q)) * φ (diff (-s))) := by
      calc
        (∑ x : ZMod 7, χ (-(x * q)) * φ (diff x)) =
            ∑ x ∈ D, χ (-(x * q)) * φ (diff x) := by
              symm
              apply Finset.sum_subset (Finset.subset_univ D)
              intro x _ hx
              rw [houtside x hx, map_zero, mul_zero]
        _ = _ := by
          rw [hD]
          change (∑ x ∈ {r, -r, s, -s},
            χ (-(x * q)) * φ (diff x)) = _
          simp [hrneg, hsneg, hrs, hrns, hnrs, hnrns]
          ring
    have hpair :
        (∑ x : ZMod 7, χ (-(x * q)) * φ (diff x)) =
          PhaseFour.pair (Cassels.phaseRoot_isPrimitive 7 m φ)
              r (φ (diff r)) q +
            PhaseFour.pair (Cassels.phaseRoot_isPrimitive 7 m φ)
              s (φ (diff s)) q := by
      rw [hsum]
      simp only [PhaseFour.pair, PhaseFour.phase, χ]
      rw [hstar φ r, hstar φ s]
    rw [← hpair, ← hembed]
    exact (NumberField.norm_embedding_le_house
      (Cassels.squarefreePhaseAut 7 m hpm
        (q + Cassels.excludedPhase 7 m) hk β) φ).trans_lt
          (by simpa only [Helpers.house_algEquiv] using hβ_upper)
  have hnormSq (φ : K →+* ℂ) (x : K) (hx : IsOfFinOrder x) :
      Complex.normSq (φ x) = 1 := by
    rw [Complex.normSq_eq_norm_sq,
      RootGeometry.embedding_norm_eq_one_of_isOfFinOrder φ hx]
    norm_num
  have hroot_of_lt_two
      (x y : ZMod 7) (hxy : coeff x ≠ coeff y)
      (hlt : moment x y < 2)
      (hpoint : ∀ φ : K →+* ℂ,
        Complex.normSq (φ (coeff x - coeff y)) < (13 : ℝ) / 5) :
      IsOfFinOrder (coeff x - coeff y) := by
    have hint : IsIntegral ℤ (coeff x - coeff y) :=
      (Cassels.squarefreeCoeff_isIntegral (K := K) 7 m f x).sub
        (Cassels.squarefreeCoeff_isIntegral (K := K) 7 m f y)
    have hne : coeff x - coeff y ≠ 0 := sub_ne_zero.mpr hxy
    have hmoment :
        (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
            ∑ g : K ≃ₐ[ℚ] K,
              ‖ι (g (coeff x - coeff y))‖ ^ 2 < 2 := by
      simpa only [moment, coeff, G] using hlt
    have hhouse :
        house (coeff x - coeff y) ^ 2 < (13 : ℝ) / 5 := by
      obtain ⟨φ, -, hφ⟩ := Finset.exists_mem_eq_sup'
        (Finset.univ_nonempty :
          (Finset.univ : Finset (K →+* ℂ)).Nonempty)
        (fun σ : K →+* ℂ => ‖σ (coeff x - coeff y)‖₊)
      have hhouse_eq :
          house (coeff x - coeff y) =
            ‖φ (coeff x - coeff y)‖ := by
        rw [NumberField.house_eq_sup', hφ]
        rfl
      rw [hhouse_eq]
      simpa only [Complex.normSq_eq_norm_sq] using hpoint φ
    rcases
        Cassels.isOfFinOrder_or_isSumOfTwoRootsOfUnity_of_absolute_moment_lt_two
          (7 * m) hint hne ι hmoment with hroot | htwo
    · exact hroot
    · exact
        SmallSevenMixed.isOfFinOrder_of_sum_two_of_moment_lt_two_of_house_sq_lt_thirteen_fifths
          (7 * m) hne htwo ι hmoment hhouse
  have hpair_moments : a = 1 ∧ b = 1 := by
    by_cases hcross : coeff r = coeff s ∨ coeff r = coeff (-s)
    · have hab : a = b := by
        rcases hcross with hrs_coeff | hrns_coeff
        · dsimp only [a, b, mu, moment]
          rw [hrs_coeff]
        · calc
            a = moment (-s) 0 := by
              dsimp only [a, moment]
              rw [hrns_coeff]
            _ = b := hns0
      have hconj :
          (coeff (-r) = coeff (-s) ∧ coeff r = coeff s) ∨
            (coeff (-r) = coeff s ∧ coeff r = coeff (-s)) := by
        rcases hcross with hrs_coeff | hrns_coeff
        · left
          refine ⟨?_, hrs_coeff⟩
          exact (Cassels.squarefreeCoeff_neg_eq_iff_of_real
            7 m hpm f hβ hβ_real r s).mpr hrs_coeff
        · right
          refine ⟨?_, hrns_coeff⟩
          have h :=
            (Cassels.squarefreeCoeff_neg_eq_iff_of_real
              7 m hpm f hβ hβ_real r (-s)).mpr hrns_coeff
          simpa only [neg_neg] using h
      have hdc : d = c := by
        rcases hconj with ⟨hnrns_coeff, hrs_coeff⟩ |
            ⟨hnrs_coeff, hrns_coeff⟩
        · dsimp only [d, c, moment]
          rw [← hrs_coeff, ← hnrns_coeff]
        · dsimp only [d, c, moment]
          rw [← hnrs_coeff, ← hrns_coeff]
          exact hsymm (-r) r
      have hcross_values :
          (e = 0 ∧ v = c) ∨ (v = 0 ∧ e = c) := by
        rcases hconj with ⟨hnrns_coeff, hrs_coeff⟩ |
            ⟨hnrs_coeff, hrns_coeff⟩
        · left
          constructor
          · exact hzero r s hrs_coeff
          · dsimp only [v, c, moment]
            rw [hnrns_coeff]
        · right
          constructor
          · exact hzero r (-s) hrns_coeff
          · dsimp only [e, c, moment]
            rw [hnrs_coeff]
      have hbudget_cross : 24 * a + 8 * c < 45 := by
        rcases hcross_values with ⟨hezero, hvc⟩ | ⟨hvzero, hec⟩
        · rw [hab, hdc, hezero, hvc] at hbudget
          nlinarith
        · rw [hab, hdc, hvzero, hec] at hbudget
          nlinarith
      by_cases hstable : coeff r = coeff (-r)
      · have hc0 : c = 0 := hzero r (-r) hstable
        have ha_lt : a < 2 := by nlinarith
        have hpoint (φ : K →+* ℂ) :
            Complex.normSq (φ (coeff r - coeff 0)) <
              (13 : ℝ) / 5 := by
          let z : ℂ := φ (diff r)
          have hzstar : star z = z := by
            have h := hstar φ r
            dsimp only [z] at h ⊢
            rw [show diff (-r) = diff r by
              dsimp only [diff]
              rw [hstable]] at h
            exact h
          have hwz : φ (diff s) = z := by
            rcases hconj with ⟨_, hrs_coeff⟩ | ⟨hnrs_coeff, _⟩
            · dsimp only [z, diff]
              rw [hrs_coeff]
            · dsimp only [z]
              rw [show diff s = diff (-r) by
                dsimp only [diff]
                rw [← hnrs_coeff]]
              rw [← hstar φ r, hzstar]
          have hp :
              ∀ q : ZMod 7, q ≠ 0 →
                ‖PhaseFour.pair
                    (Cassels.phaseRoot_isPrimitive 7 m φ)
                    r z q +
                  PhaseFour.pair
                    (Cassels.phaseRoot_isPrimitive 7 m φ)
                    (r + r + r) z q‖ <
                    (76 : ℝ) / 33 := by
            intro q hq
            have h := hphase_upper φ q hq
            rw [hwz] at h
            simpa only [z, hs] using h
          simpa only [z, diff] using
            SmallSevenCardFourPhase.normSq_lt_of_equal_real
              (Cassels.phaseRoot_isPrimitive 7 m φ) r z hr0 hzstar hp
        have hroot :=
          hroot_of_lt_two r 0 (hsupport r hrD) (by
            simpa only [a] using ha_lt) hpoint
        have haone :=
          SmallOddSquarefree.absolute_moment_eq_one_of_isOfFinOrder
            hroot ι
        have haeq : a = 1 := by
          simpa only [a, moment, coeff, G] using haone
        exact ⟨haeq, hab.symm.trans haeq⟩
      · have hc_lower : 1 ≤ c :=
          heach r (-r) hstable
        have hc_gap := hgap r (-r) hstable
        change c = 1 ∨ (3 : ℝ) / 2 ≤ c at hc_gap
        have ha_gap := hgap r 0 (hsupport r hrD)
        change a = 1 ∨ (3 : ℝ) / 2 ≤ a at ha_gap
        rcases ha_gap with haone | haheavy
        · exact ⟨haone, hab.symm.trans haone⟩
        · have hc_lt : c < (9 : ℝ) / 8 := by nlinarith
          have hcroot :
              IsOfFinOrder (coeff r - coeff (-r)) :=
            hroot_lt r (-r) hstable
              (hc_lt.trans (by norm_num))
          have ha_lt : a < 2 := by nlinarith
          have hpoint (φ : K →+* ℂ) :
              Complex.normSq (φ (coeff r - coeff 0)) <
                (13 : ℝ) / 5 := by
            let z : ℂ := φ (diff r)
            let w : ℂ := φ (diff s)
            have hzstar : star z = φ (diff (-r)) := hstar φ r
            have hchord : Complex.normSq (z - star z) = 1 := by
              rw [hzstar]
              rw [show z - φ (diff (-r)) =
                  φ (coeff r - coeff (-r)) by
                dsimp only [z, diff]
                simp only [map_sub]
                ring]
              exact hnormSq φ _ hcroot
            have hwrel : w = z ∨ w = star z := by
              rcases hconj with ⟨_, hrs_coeff⟩ | ⟨hnrs_coeff, _⟩
              · left
                dsimp only [w, z, diff]
                rw [hrs_coeff]
              · right
                dsimp only [w]
                rw [hzstar]
                congr 1
                dsimp only [diff]
                rw [← hnrs_coeff]
            have hp :
                ∀ q : ZMod 7, q ≠ 0 →
                  ‖PhaseFour.pair
                      (Cassels.phaseRoot_isPrimitive 7 m φ)
                      r z q +
                    PhaseFour.pair
                      (Cassels.phaseRoot_isPrimitive 7 m φ)
                      (r + r + r) w q‖ <
                      (76 : ℝ) / 33 := by
              intro q hq
              simpa only [z, w, hs] using hphase_upper φ q hq
            simpa only [z, diff] using
              SmallSevenCardFourPhase.normSq_lt_of_equal_or_star_and_unit_chord
                (Cassels.phaseRoot_isPrimitive 7 m φ)
                r z w hr0 hwrel hchord hp
          have hroot :=
            hroot_of_lt_two r 0 (hsupport r hrD) (by
              simpa only [a] using ha_lt) hpoint
          have haone :=
            SmallOddSquarefree.absolute_moment_eq_one_of_isOfFinOrder
              hroot ι
          have haeq : a = 1 := by
            simpa only [a, moment, coeff, G] using haone
          exact ⟨haeq, hab.symm.trans haeq⟩
    · push Not at hcross
      have hnr_s : coeff (-r) ≠ coeff s := by
        intro h
        apply hcross.2
        have h' :=
          (Cassels.squarefreeCoeff_neg_eq_iff_of_real
            7 m hpm f hβ hβ_real r (-s)).mp
              (by simpa only [neg_neg] using h)
        exact h'
      have hnr_ns : coeff (-r) ≠ coeff (-s) := by
        intro h
        apply hcross.1
        exact
          (Cassels.squarefreeCoeff_neg_eq_iff_of_real
            7 m hpm f hβ hβ_real r s).mp h
      have hreal_star (x : ZMod 7) (hxstable : coeff x = coeff (-x)) :
          star (ι (diff x)) = ι (diff x) := by
        have h := hstar ι x
        rw [show diff (-x) = diff x by
          dsimp only [diff]
          rw [← hxstable]] at h
        exact h
      have hmoment_four_of_two_real_roots
          (x y : ZMod 7)
          (hxstable : coeff x = coeff (-x))
          (hystable : coeff y = coeff (-y))
          (hxy : coeff x ≠ coeff y)
          (hxroot : IsOfFinOrder (coeff x - coeff 0))
          (hyroot : IsOfFinOrder (coeff y - coeff 0)) :
          moment x y = 4 := by
        have hxsign :=
          ShortSums.eq_one_or_neg_one_of_isOfFinOrder_of_star_embedding_eq_self
            ι hxroot (by simpa only [diff] using hreal_star x hxstable)
        have hysign :=
          ShortSums.eq_one_or_neg_one_of_isOfFinOrder_of_star_embedding_eq_self
            ι hyroot (by simpa only [diff] using hreal_star y hystable)
        rcases hxsign with hxsign | hxsign <;>
          rcases hysign with hysign | hysign
        · exfalso
          apply hxy
          apply sub_eq_zero.mp
          linear_combination hxsign - hysign
        · have hdiff : coeff x - coeff y = (2 : ℤ) := by
            rw [show coeff x - coeff y =
              (coeff x - coeff 0) - (coeff y - coeff 0) by ring,
              hxsign, hysign]
            norm_num
          have htwo :=
            Cassels.absolute_moment_intCast (K := K) (2 : ℤ) ι
          dsimp only [moment]
          rw [hdiff]
          norm_num at htwo ⊢
          simpa only [G] using htwo
        · have hdiff : coeff x - coeff y = (-2 : ℤ) := by
            rw [show coeff x - coeff y =
              (coeff x - coeff 0) - (coeff y - coeff 0) by ring,
              hxsign, hysign]
            norm_num
          have htwo :=
            Cassels.absolute_moment_intCast (K := K) (-2 : ℤ) ι
          dsimp only [moment]
          rw [hdiff]
          norm_num at htwo ⊢
          simpa only [G] using htwo
        · exfalso
          apply hxy
          apply sub_eq_zero.mp
          linear_combination hxsign - hysign
      have hmu_four_of_real_chain
          (x y : ZMod 7) (hyD : y ∈ D)
          (hxstable : coeff x = coeff (-x))
          (hystable : coeff y = coeff (-y))
          (hxroot : IsOfFinOrder (coeff x - coeff 0))
          (hxyroot : IsOfFinOrder (coeff x - coeff y)) :
          moment y 0 = 4 := by
        have hxsign :=
          ShortSums.eq_one_or_neg_one_of_isOfFinOrder_of_star_embedding_eq_self
            ι hxroot (by simpa only [diff] using hreal_star x hxstable)
        have hstar_xy :
            star (ι (coeff x - coeff y)) =
              ι (coeff x - coeff y) := by
          have h :=
            Cassels.star_embedding_squarefreeCoeff_sub_eq_neg_of_real
              7 m hpm f hβ hβ_real ι x y
          change star (ι (coeff x - coeff y)) =
            ι (coeff (-x) - coeff (-y)) at h
          calc
            star (ι (coeff x - coeff y)) =
                ι (coeff (-x) - coeff (-y)) := h
            _ = ι (coeff x - coeff y) := by
              rw [← hxstable, ← hystable]
        have hxysign :=
          ShortSums.eq_one_or_neg_one_of_isOfFinOrder_of_star_embedding_eq_self
            ι hxyroot hstar_xy
        rcases hxsign with hxsign | hxsign <;>
          rcases hxysign with hxysign | hxysign
        · exfalso
          apply hsupport y hyD
          apply sub_eq_zero.mp
          linear_combination hxsign - hxysign
        · have hy : coeff y - coeff 0 = (2 : ℤ) := by
            rw [show coeff y - coeff 0 =
              (coeff x - coeff 0) - (coeff x - coeff y) by ring,
              hxsign, hxysign]
            norm_num
          have htwo :=
            Cassels.absolute_moment_intCast (K := K) (2 : ℤ) ι
          dsimp only [moment]
          rw [hy]
          norm_num at htwo ⊢
          simpa only [G] using htwo
        · have hy : coeff y - coeff 0 = (-2 : ℤ) := by
            rw [show coeff y - coeff 0 =
              (coeff x - coeff 0) - (coeff x - coeff y) by ring,
              hxsign, hxysign]
            norm_num
          have htwo :=
            Cassels.absolute_moment_intCast (K := K) (-2 : ℤ) ι
          dsimp only [moment]
          rw [hy]
          norm_num at htwo ⊢
          simpa only [G] using htwo
        · exfalso
          apply hsupport y hyD
          apply sub_eq_zero.mp
          linear_combination hxsign - hxysign
      by_cases hrstable : coeff r = coeff (-r)
      · have hc0 : c = 0 := hzero r (-r) hrstable
        have hev : e = v := by
          calc
            e = moment (-r) (-s) := hnrns_moment.symm
            _ = moment r (-s) := by
              dsimp only [moment]
              rw [hrstable]
            _ = v := rfl
        by_cases hsstable : coeff s = coeff (-s)
        · have hd0 : d = 0 := hzero s (-s) hsstable
          have he_lower : 1 ≤ e := heach r s hcross.1
          have ha_gap := hgap r 0 (hsupport r hrD)
          have hb_gap := hgap s 0 (hsupport s hsD)
          have he_gap := hgap r s hcross.1
          change a = 1 ∨ (3 : ℝ) / 2 ≤ a at ha_gap
          change b = 1 ∨ (3 : ℝ) / 2 ≤ b at hb_gap
          change e = 1 ∨ (3 : ℝ) / 2 ≤ e at he_gap
          have hfalse : False := by
            rcases ha_gap with haone | haheavy
            · have haroot :=
                hroot_one r 0 (hsupport r hrD)
                  (by simpa only [a] using haone)
              rcases he_gap with heone | heheavy
              · have heroot :=
                  hroot_one r s hcross.1
                    (by simpa only [e] using heone)
                have hb4 :=
                  hmu_four_of_real_chain r s hsD hrstable hsstable
                    haroot heroot
                change b = 4 at hb4
                rw [hc0, hd0, haone, heone, hb4] at hbudget
                nlinarith [hnonneg r (-s)]
              · have hb_lt : b < 2 := by
                  rw [hc0, hd0, hev, haone] at hbudget
                  nlinarith
                have hpoint (φ : K →+* ℂ) :
                    Complex.normSq (φ (coeff s - coeff 0)) <
                      (13 : ℝ) / 5 := by
                  let z : ℂ := φ (diff r)
                  let w : ℂ := φ (diff s)
                  have hzstar : star z = z := by
                    have h := hstar φ r
                    dsimp only [z] at h ⊢
                    rw [show diff (-r) = diff r by
                      dsimp only [diff]
                      rw [hrstable]] at h
                    exact h
                  have hzunit : Complex.normSq z = 1 :=
                    hnormSq φ _ haroot
                  have hp :
                      ∀ q : ZMod 7, q ≠ 0 →
                        ‖PhaseFour.pair
                            (Cassels.phaseRoot_isPrimitive 7 m φ)
                            r z q +
                          PhaseFour.pair
                            (Cassels.phaseRoot_isPrimitive 7 m φ)
                            (r + r + r) w q‖ <
                            (76 : ℝ) / 33 := by
                    intro q hq
                    simpa only [z, w, hs] using hphase_upper φ q hq
                  simpa only [w, diff] using
                    SmallSevenCardFourPhase.normSq_right_lt_of_left_unit
                      (Cassels.phaseRoot_isPrimitive 7 m φ)
                      r z w hr0 hzstar hzunit hp
                have hbroot :=
                  hroot_of_lt_two s 0 (hsupport s hsD)
                    (by simpa only [b] using hb_lt) hpoint
                have he4 :=
                  hmoment_four_of_two_real_roots
                    r s hrstable hsstable hcross.1 haroot hbroot
                change e = 4 at he4
                have hv4 : v = 4 := hev.symm.trans he4
                rw [hc0, hd0, haone, he4, hv4] at hbudget
                nlinarith [hb_lower]
            · rcases hb_gap with hbone | hbheavy
              · have hbroot :=
                  hroot_one s 0 (hsupport s hsD)
                    (by simpa only [b] using hbone)
                rcases he_gap with heone | heheavy
                · have heroot :=
                    hroot_one s r hcross.1.symm
                      (by
                        rw [hsymm]
                        simpa only [e] using heone)
                  have ha4 :=
                    hmu_four_of_real_chain s r hrD hsstable hrstable
                      hbroot heroot
                  change a = 4 at ha4
                  rw [hc0, hd0, hbone, heone, ha4] at hbudget
                  nlinarith [hnonneg r (-s)]
                · have ha_lt : a < 2 := by
                    rw [hc0, hd0, hev, hbone] at hbudget
                    nlinarith
                  have hpoint (φ : K →+* ℂ) :
                      Complex.normSq (φ (coeff r - coeff 0)) <
                        (13 : ℝ) / 5 := by
                    let z : ℂ := φ (diff r)
                    let w : ℂ := φ (diff s)
                    have hwstar : star w = w := by
                      have h := hstar φ s
                      dsimp only [w] at h ⊢
                      rw [show diff (-s) = diff s by
                        dsimp only [diff]
                        rw [hsstable]] at h
                      exact h
                    have hwunit : Complex.normSq w = 1 :=
                      hnormSq φ _ hbroot
                    have hp :
                        ∀ q : ZMod 7, q ≠ 0 →
                          ‖PhaseFour.pair
                              (Cassels.phaseRoot_isPrimitive 7 m φ)
                              r z q +
                            PhaseFour.pair
                              (Cassels.phaseRoot_isPrimitive 7 m φ)
                              (r + r + r) w q‖ <
                              (76 : ℝ) / 33 := by
                      intro q hq
                      simpa only [z, w, hs] using hphase_upper φ q hq
                    simpa only [z, diff] using
                      SmallSevenCardFourPhase.normSq_left_lt_of_right_unit
                        (Cassels.phaseRoot_isPrimitive 7 m φ)
                        r z w hr0 hwstar hwunit hp
                  have haroot :=
                    hroot_of_lt_two r 0 (hsupport r hrD)
                      (by simpa only [a] using ha_lt) hpoint
                  have he4 :=
                    hmoment_four_of_two_real_roots
                      r s hrstable hsstable hcross.1 haroot hbroot
                  change e = 4 at he4
                  have hv4 : v = 4 := hev.symm.trans he4
                  rw [hc0, hd0, hbone, he4, hv4] at hbudget
                  nlinarith [ha_lower]
              · have heone : e = 1 := by
                  rcases he_gap with heone | heheavy
                  · exact heone
                  · rw [hc0, hd0, hev] at hbudget
                    nlinarith
                have heroot :=
                  hroot_one r s hcross.1
                    (by simpa only [e] using heone)
                have hvone : v = 1 := hev.symm.trans heone
                have ha_lt : a < 2 := by
                  rw [hc0, hd0, heone, hvone] at hbudget
                  nlinarith
                have hpoint (φ : K →+* ℂ) :
                    Complex.normSq (φ (coeff r - coeff 0)) <
                      (13 : ℝ) / 5 := by
                  let z : ℂ := φ (diff r)
                  let w : ℂ := φ (diff s)
                  have hzstar : star z = z := by
                    have h := hstar φ r
                    dsimp only [z] at h ⊢
                    rw [show diff (-r) = diff r by
                      dsimp only [diff]
                      rw [hrstable]] at h
                    exact h
                  have hwstar : star w = w := by
                    have h := hstar φ s
                    dsimp only [w] at h ⊢
                    rw [show diff (-s) = diff s by
                      dsimp only [diff]
                      rw [hsstable]] at h
                    exact h
                  have hdiff : Complex.normSq (z - w) = 1 := by
                    rw [show z - w = φ (coeff r - coeff s) by
                      dsimp only [z, w, diff]
                      simp only [map_sub]
                      ring]
                    exact hnormSq φ _ heroot
                  have hp :
                      ∀ q : ZMod 7, q ≠ 0 →
                        ‖PhaseFour.pair
                            (Cassels.phaseRoot_isPrimitive 7 m φ)
                            r z q +
                          PhaseFour.pair
                            (Cassels.phaseRoot_isPrimitive 7 m φ)
                            (r + r + r) w q‖ <
                            (76 : ℝ) / 33 := by
                    intro q hq
                    simpa only [z, w, hs] using hphase_upper φ q hq
                  simpa only [z, diff] using
                    SmallSevenCardFourPhase.normSq_left_lt_of_real_unit_difference
                      (Cassels.phaseRoot_isPrimitive 7 m φ)
                      r z w hr0 hzstar hwstar hdiff hp
                have haroot :=
                  hroot_of_lt_two r 0 (hsupport r hrD)
                    (by simpa only [a] using ha_lt) hpoint
                have hb4 :=
                  hmu_four_of_real_chain r s hsD hrstable hsstable
                    haroot heroot
                change b = 4 at hb4
                rw [hc0, hd0, heone, hvone, hb4] at hbudget
                nlinarith
          exact hfalse.elim
        · have hd_ne : coeff s ≠ coeff (-s) := hsstable
          have hd_lower : 1 ≤ d := heach s (-s) hd_ne
          have he_lower : 1 ≤ e := heach r s hcross.1
          have ha_gap := hgap r 0 (hsupport r hrD)
          have hb_gap := hgap s 0 (hsupport s hsD)
          change a = 1 ∨ (3 : ℝ) / 2 ≤ a at ha_gap
          change b = 1 ∨ (3 : ℝ) / 2 ≤ b at hb_gap
          have hone : a = 1 ∨ b = 1 := by
            rcases ha_gap with haone | haheavy
            · exact Or.inl haone
            · rcases hb_gap with hbone | hbheavy
              · exact Or.inr hbone
              · rw [hc0, hev] at hbudget
                nlinarith
          rcases hone with haone | hbone
          · have haroot :=
              hroot_one r 0 (hsupport r hrD)
                (by simpa only [a] using haone)
            have hb_lt : b < 2 := by
              rw [hc0, hev, haone] at hbudget
              nlinarith
            have hpoint (φ : K →+* ℂ) :
                Complex.normSq (φ (coeff s - coeff 0)) <
                  (13 : ℝ) / 5 := by
              let z : ℂ := φ (diff r)
              let w : ℂ := φ (diff s)
              have hzstar : star z = z := by
                have h := hstar φ r
                dsimp only [z] at h ⊢
                rw [show diff (-r) = diff r by
                  dsimp only [diff]
                  rw [hrstable]] at h
                exact h
              have hzunit : Complex.normSq z = 1 :=
                hnormSq φ _ haroot
              have hp :
                  ∀ q : ZMod 7, q ≠ 0 →
                    ‖PhaseFour.pair
                        (Cassels.phaseRoot_isPrimitive 7 m φ)
                        r z q +
                      PhaseFour.pair
                        (Cassels.phaseRoot_isPrimitive 7 m φ)
                        (r + r + r) w q‖ <
                        (76 : ℝ) / 33 := by
                intro q hq
                simpa only [z, w, hs] using hphase_upper φ q hq
              simpa only [w, diff] using
                SmallSevenCardFourPhase.normSq_right_lt_of_left_unit
                  (Cassels.phaseRoot_isPrimitive 7 m φ)
                  r z w hr0 hzstar hzunit hp
            have hbroot :=
              hroot_of_lt_two s 0 (hsupport s hsD)
                (by simpa only [b] using hb_lt) hpoint
            have hbone :=
              SmallOddSquarefree.absolute_moment_eq_one_of_isOfFinOrder
                hbroot ι
            exact ⟨haone, by
              simpa only [b, moment, coeff, G] using hbone⟩
          · have hbroot :=
              hroot_one s 0 (hsupport s hsD)
                (by simpa only [b] using hbone)
            have ha_lt : a < 2 := by
              rw [hc0, hev, hbone] at hbudget
              nlinarith
            have hpoint (φ : K →+* ℂ) :
                Complex.normSq (φ (coeff r - coeff 0)) <
                  (13 : ℝ) / 5 := by
              let z : ℂ := φ (diff r)
              let w : ℂ := φ (diff s)
              have hzstar : star z = z := by
                have h := hstar φ r
                dsimp only [z] at h ⊢
                rw [show diff (-r) = diff r by
                  dsimp only [diff]
                  rw [hrstable]] at h
                exact h
              have hwunit : Complex.normSq w = 1 :=
                hnormSq φ _ hbroot
              have hp :
                  ∀ q : ZMod 7, q ≠ 0 →
                    ‖PhaseFour.pair
                        (Cassels.phaseRoot_isPrimitive 7 m φ)
                        r z q +
                      PhaseFour.pair
                        (Cassels.phaseRoot_isPrimitive 7 m φ)
                        (r + r + r) w q‖ <
                        (76 : ℝ) / 33 := by
                intro q hq
                simpa only [z, w, hs] using hphase_upper φ q hq
              simpa only [z, diff] using
                SmallSevenCardFourPhase.normSq_left_lt_of_right_unit_arbitrary
                  (Cassels.phaseRoot_isPrimitive 7 m φ)
                  r z w hr0 hzstar hwunit hp
            have haroot :=
              hroot_of_lt_two r 0 (hsupport r hrD)
                (by simpa only [a] using ha_lt) hpoint
            have haone :=
              SmallOddSquarefree.absolute_moment_eq_one_of_isOfFinOrder
                haroot ι
            exact ⟨by
              simpa only [a, moment, coeff, G] using haone, hbone⟩
      · by_cases hsstable : coeff s = coeff (-s)
        · have hd0 : d = 0 := hzero s (-s) hsstable
          have hev : e = v := by
            calc
              e = moment (-r) (-s) := hnrns_moment.symm
              _ = moment (-r) s := by
                dsimp only [moment]
                rw [hsstable]
              _ = v := hnrs_moment
          have hc_lower : 1 ≤ c := heach r (-r) hrstable
          have he_lower : 1 ≤ e := heach r s hcross.1
          have ha_gap := hgap r 0 (hsupport r hrD)
          have hb_gap := hgap s 0 (hsupport s hsD)
          change a = 1 ∨ (3 : ℝ) / 2 ≤ a at ha_gap
          change b = 1 ∨ (3 : ℝ) / 2 ≤ b at hb_gap
          have hone : a = 1 ∨ b = 1 := by
            rcases ha_gap with haone | haheavy
            · exact Or.inl haone
            · rcases hb_gap with hbone | hbheavy
              · exact Or.inr hbone
              · rw [hd0, hev] at hbudget
                nlinarith
          rcases hone with haone | hbone
          · have haroot :=
              hroot_one r 0 (hsupport r hrD)
                (by simpa only [a] using haone)
            have hb_lt : b < 2 := by
              rw [hd0, hev, haone] at hbudget
              nlinarith
            have hpoint (φ : K →+* ℂ) :
                Complex.normSq (φ (coeff s - coeff 0)) <
                  (13 : ℝ) / 5 := by
              let z : ℂ := φ (diff r)
              let w : ℂ := φ (diff s)
              have hwstar : star w = w := by
                have h := hstar φ s
                dsimp only [w] at h ⊢
                rw [show diff (-s) = diff s by
                  dsimp only [diff]
                  rw [hsstable]] at h
                exact h
              have hzunit : Complex.normSq z = 1 :=
                hnormSq φ _ haroot
              have hp :
                  ∀ q : ZMod 7, q ≠ 0 →
                    ‖PhaseFour.pair
                        (Cassels.phaseRoot_isPrimitive 7 m φ)
                        r z q +
                      PhaseFour.pair
                        (Cassels.phaseRoot_isPrimitive 7 m φ)
                        (r + r + r) w q‖ <
                        (76 : ℝ) / 33 := by
                intro q hq
                simpa only [z, w, hs] using hphase_upper φ q hq
              simpa only [w, diff] using
                SmallSevenCardFourPhase.normSq_right_lt_of_left_unit_arbitrary
                  (Cassels.phaseRoot_isPrimitive 7 m φ)
                  r z w hr0 hzunit hwstar hp
            have hbroot :=
              hroot_of_lt_two s 0 (hsupport s hsD)
                (by simpa only [b] using hb_lt) hpoint
            have hbone :=
              SmallOddSquarefree.absolute_moment_eq_one_of_isOfFinOrder
                hbroot ι
            exact ⟨haone, by
              simpa only [b, moment, coeff, G] using hbone⟩
          · have hbroot :=
              hroot_one s 0 (hsupport s hsD)
                (by simpa only [b] using hbone)
            have ha_lt : a < 2 := by
              rw [hd0, hev, hbone] at hbudget
              nlinarith
            have hpoint (φ : K →+* ℂ) :
                Complex.normSq (φ (coeff r - coeff 0)) <
                  (13 : ℝ) / 5 := by
              let z : ℂ := φ (diff r)
              let w : ℂ := φ (diff s)
              have hwstar : star w = w := by
                have h := hstar φ s
                dsimp only [w] at h ⊢
                rw [show diff (-s) = diff s by
                  dsimp only [diff]
                  rw [hsstable]] at h
                exact h
              have hwunit : Complex.normSq w = 1 :=
                hnormSq φ _ hbroot
              have hp :
                  ∀ q : ZMod 7, q ≠ 0 →
                    ‖PhaseFour.pair
                        (Cassels.phaseRoot_isPrimitive 7 m φ)
                        r z q +
                      PhaseFour.pair
                        (Cassels.phaseRoot_isPrimitive 7 m φ)
                        (r + r + r) w q‖ <
                        (76 : ℝ) / 33 := by
                intro q hq
                simpa only [z, w, hs] using hphase_upper φ q hq
              simpa only [z, diff] using
                SmallSevenCardFourPhase.normSq_left_lt_of_right_unit
                  (Cassels.phaseRoot_isPrimitive 7 m φ)
                  r z w hr0 hwstar hwunit hp
            have haroot :=
              hroot_of_lt_two r 0 (hsupport r hrD)
                (by simpa only [a] using ha_lt) hpoint
            have haone :=
              SmallOddSquarefree.absolute_moment_eq_one_of_isOfFinOrder
                haroot ι
            exact ⟨by
              simpa only [a, moment, coeff, G] using haone, hbone⟩
        · have hc_lower : 1 ≤ c := heach r (-r) hrstable
          have hd_lower : 1 ≤ d := heach s (-s) hsstable
          have he_lower : 1 ≤ e := heach r s hcross.1
          have hv_lower : 1 ≤ v := heach r (-s) hcross.2
          have ha_gap := hgap r 0 (hsupport r hrD)
          have hb_gap := hgap s 0 (hsupport s hsD)
          have hc_gap := hgap r (-r) hrstable
          have hd_gap := hgap s (-s) hsstable
          have he_gap := hgap r s hcross.1
          have hv_gap := hgap r (-s) hcross.2
          change a = 1 ∨ (3 : ℝ) / 2 ≤ a at ha_gap
          change b = 1 ∨ (3 : ℝ) / 2 ≤ b at hb_gap
          change c = 1 ∨ (3 : ℝ) / 2 ≤ c at hc_gap
          change d = 1 ∨ (3 : ℝ) / 2 ≤ d at hd_gap
          change e = 1 ∨ (3 : ℝ) / 2 ≤ e at he_gap
          change v = 1 ∨ (3 : ℝ) / 2 ≤ v at hv_gap
          have hone : a = 1 ∨ b = 1 := by
            rcases ha_gap with haone | haheavy
            · exact Or.inl haone
            · rcases hb_gap with hbone | hbheavy
              · exact Or.inr hbone
              · nlinarith [hbudget, hc_lower, hd_lower, he_lower,
                  hv_lower]
          have hmap_sub_ne (φ : K →+* ℂ) (q w : ZMod 7)
              (hqw : coeff q ≠ coeff w) :
              φ (coeff q - coeff w) ≠ 0 := by
            intro hzero
            apply hqw
            apply sub_eq_zero.mp
            apply φ.injective
            simpa only [map_zero] using hzero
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
                intro hxz
                apply hmap_sub_ne φ q w hqw
                calc
                  φ (coeff q - coeff w) = x - z := by
                    dsimp only [x, z]
                    simp only [map_sub]
                    ring
                  _ = 0 := sub_eq_zero.mpr hxz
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
              exact
                SmallSevenMaxTwo.normSq_sub_eq_two_of_conjugate_unit_quadrilateral
                  hxz hxstar hzstar hxy hzz hyz
            dsimp only [moment]
            simp_rw [hpoint]
            simp
          have hK23_r (haone : a = 1) (heone : e = 1)
              (hvone : v = 1) : False := by
            apply SmallFiveInjective.no_two_points_with_three_common_root_distances
              (coeff r) (coeff (-r)) (coeff 0) (coeff s) (coeff (-s))
            · exact hrstable
            · exact (hsupport s hsD).symm
            · exact (hsupport (-s) hnsD).symm
            · exact hsstable
            · exact hroot_one 0 r (hsupport r hrD).symm (by
                rw [hsymm]
                simpa only [a] using haone)
            · exact hroot_one s r hcross.1.symm (by
                rw [hsymm]
                simpa only [e] using heone)
            · exact hroot_one (-s) r hcross.2.symm (by
                rw [hsymm]
                simpa only [v] using hvone)
            · exact hroot_one 0 (-r) (hsupport (-r) hnrD).symm (by
                rw [hsymm, hnr0]
                exact haone)
            · exact hroot_one s (-r) hnr_s.symm (by
                rw [hsymm, hnrs_moment]
                exact hvone)
            · exact hroot_one (-s) (-r) hnr_ns.symm (by
                rw [hsymm, hnrns_moment]
                exact heone)
          have hK23_s (hbone : b = 1) (heone : e = 1)
              (hvone : v = 1) : False := by
            apply SmallFiveInjective.no_two_points_with_three_common_root_distances
              (coeff s) (coeff (-s)) (coeff 0) (coeff r) (coeff (-r))
            · exact hsstable
            · exact (hsupport r hrD).symm
            · exact (hsupport (-r) hnrD).symm
            · exact hrstable
            · exact hroot_one 0 s (hsupport s hsD).symm (by
                rw [hsymm]
                simpa only [b] using hbone)
            · exact hroot_one r s hcross.1 (by
                simpa only [e] using heone)
            · exact hroot_one (-r) s hnr_s (by
                simpa only [hnrs_moment, v] using hvone)
            · exact hroot_one 0 (-s) (hsupport (-s) hnsD).symm (by
                rw [hsymm, hns0]
                exact hbone)
            · exact hroot_one r (-s) hcross.2 (by
                simpa only [v] using hvone)
            · exact hroot_one (-r) (-s) hnr_ns (by
                simpa only [hnrns_moment, e] using heone)
          rcases hone with haone | hbone
          · rcases hb_gap with hbone | hbheavy
            · exact ⟨haone, hbone⟩
            · have hcross_cases :
                  (e = 1 ∧ (3 : ℝ) / 2 ≤ v) ∨
                    ((3 : ℝ) / 2 ≤ e ∧ v = 1) := by
                rcases he_gap with heone | heheavy
                · rcases hv_gap with hvone | hvheavy
                  · exact (hK23_r haone heone hvone).elim
                  · exact Or.inl ⟨heone, hvheavy⟩
                · rcases hv_gap with hvone | hvheavy
                  · exact Or.inr ⟨heheavy, hvone⟩
                  · nlinarith [hbudget, hc_lower, hd_lower]
              have hc_one : c = 1 := by
                rcases hc_gap with hcone | hcheavy
                · exact hcone
                · rcases hcross_cases with ⟨heone, hvheavy⟩ |
                    ⟨heheavy, hvone⟩ <;>
                    nlinarith [hbudget, hd_lower]
              have hd_one : d = 1 := by
                rcases hd_gap with hdone | hdheavy
                · exact hdone
                · rcases hcross_cases with ⟨heone, hvheavy⟩ |
                    ⟨heheavy, hvone⟩ <;>
                    nlinarith [hbudget, hc_lower]
              rcases hcross_cases with ⟨heone, hvheavy⟩ |
                  ⟨heheavy, hvone⟩
              · have hvtwo :=
                  hmoment_two r (-s) hcross.2
                    (hroot_one r (-r) hrstable
                      (by simpa only [c] using hc_one))
                    (by
                      simpa only [neg_neg] using
                        hroot_one (-s) s (Ne.symm hsstable)
                          (by
                            rw [hsymm]
                            simpa only [d] using hd_one))
                    (hroot_one (-r) (-s) hnr_ns
                      (by simpa only [hnrns_moment, e] using heone))
                change v = 2 at hvtwo
                nlinarith [hbudget]
              · have hetwo :=
                  hmoment_two r s hcross.1
                    (hroot_one r (-r) hrstable
                      (by simpa only [c] using hc_one))
                    (hroot_one s (-s) hsstable
                      (by simpa only [d] using hd_one))
                    (hroot_one (-r) s hnr_s
                      (by simpa only [hnrs_moment, v] using hvone))
                change e = 2 at hetwo
                nlinarith [hbudget]
          · rcases ha_gap with haone | haheavy
            · exact ⟨haone, hbone⟩
            · have hcross_cases :
                  (e = 1 ∧ (3 : ℝ) / 2 ≤ v) ∨
                    ((3 : ℝ) / 2 ≤ e ∧ v = 1) := by
                rcases he_gap with heone | heheavy
                · rcases hv_gap with hvone | hvheavy
                  · exact (hK23_s hbone heone hvone).elim
                  · exact Or.inl ⟨heone, hvheavy⟩
                · rcases hv_gap with hvone | hvheavy
                  · exact Or.inr ⟨heheavy, hvone⟩
                  · nlinarith [hbudget, hc_lower, hd_lower]
              have hc_one : c = 1 := by
                rcases hc_gap with hcone | hcheavy
                · exact hcone
                · rcases hcross_cases with ⟨heone, hvheavy⟩ |
                    ⟨heheavy, hvone⟩ <;>
                    nlinarith [hbudget, hd_lower]
              have hd_one : d = 1 := by
                rcases hd_gap with hdone | hdheavy
                · exact hdone
                · rcases hcross_cases with ⟨heone, hvheavy⟩ |
                    ⟨heheavy, hvone⟩ <;>
                    nlinarith [hbudget, hc_lower]
              rcases hcross_cases with ⟨heone, hvheavy⟩ |
                  ⟨heheavy, hvone⟩
              · have hvtwo :=
                  hmoment_two r (-s) hcross.2
                    (hroot_one r (-r) hrstable
                      (by simpa only [c] using hc_one))
                    (by
                      simpa only [neg_neg] using
                        hroot_one (-s) s (Ne.symm hsstable)
                          (by
                            rw [hsymm]
                            simpa only [d] using hd_one))
                    (hroot_one (-r) (-s) hnr_ns
                      (by simpa only [hnrns_moment, e] using heone))
                change v = 2 at hvtwo
                nlinarith [hbudget]
              · have hetwo :=
                  hmoment_two r s hcross.1
                    (hroot_one r (-r) hrstable
                      (by simpa only [c] using hc_one))
                    (hroot_one s (-s) hsstable
                      (by simpa only [d] using hd_one))
                    (hroot_one (-r) s hnr_s
                      (by simpa only [hnrs_moment, v] using hvone))
                change e = 2 at hetwo
                nlinarith [hbudget]
  obtain ⟨haone, hbone⟩ := hpair_moments
  have hrr :=
    hroot_one r 0 (hsupport r hrD)
      (by simpa only [a] using haone)
  have hnr :=
    hroot_one (-r) 0 (hsupport (-r) hnrD)
      (by rw [hnr0]; exact haone)
  have hss :=
    hroot_one s 0 (hsupport s hsD)
      (by simpa only [b] using hbone)
  have hns :=
    hroot_one (-s) 0 (hsupport (-s) hnsD)
      (by rw [hns0]; exact hbone)
  intro x hx
  have hxD : x ∈ D := by simpa only [D] using hx
  rw [hD] at hxD
  simp only [Finset.mem_insert, Finset.mem_singleton] at hxD
  rcases hxD with rfl | rfl | rfl | rfl
  · simpa only [coeff] using hrr
  · simpa only [coeff] using hnr
  · simpa only [hs, coeff] using hss
  · simpa only [hs, coeff] using hns

end Submission.SmallSevenCardFour
