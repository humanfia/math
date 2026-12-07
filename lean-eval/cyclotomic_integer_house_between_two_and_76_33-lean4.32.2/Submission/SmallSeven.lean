import Submission.SevenPhase
import Submission.SmallOddSquarefreeStep

namespace Submission.SmallSeven

open NumberField
open scoped ZMod

set_option maxHeartbeats 1000000

private lemma absolute_moment_eq_one_of_isOfFinOrder
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    {x : K} (hx : IsOfFinOrder x) (ι : K →+* ℂ) :
    (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
        ∑ g : K ≃ₐ[ℚ] K, ‖ι (g x)‖ ^ 2 = 1 := by
  obtain ⟨k, hk, hxk⟩ := isOfFinOrder_iff_pow_eq_one.mp hx
  have hnorm (g : K ≃ₐ[ℚ] K) : ‖ι (g x)‖ = 1 := by
    apply Complex.norm_eq_one_of_pow_eq_one _ hk.ne'
    rw [← map_pow, ← map_pow, hxk, map_one, map_one]
  simp_rw [hnorm]
  simp

private lemma sum_subset_pairwise
    {I : Type*} [Fintype I] [DecidableEq I]
    (moment : I → I → ℝ) (S : Finset (I × I))
    (hnonneg : ∀ r s, 0 ≤ moment r s) :
    (∑ z ∈ S, moment z.1 z.2) ≤
      ∑ r : I, ∑ s : I, moment r s := by
  calc
    ∑ z ∈ S, moment z.1 z.2 ≤
        ∑ z ∈ (Finset.univ : Finset (I × I)), moment z.1 z.2 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      intro z _ _
      exact hnonneg z.1 z.2
    _ = ∑ r : I, ∑ s : I, moment r s := by
      rw [Fintype.sum_prod_type]

private lemma sum_three_disjoint_pairwise
    {I : Type*} [Fintype I] [DecidableEq I]
    (moment : I → I → ℝ) (P Q R : Finset (I × I))
    (hPQ : Disjoint P Q) (hPR : Disjoint P R) (hQR : Disjoint Q R)
    (hnonneg : ∀ r s, 0 ≤ moment r s) :
    (∑ z ∈ P, moment z.1 z.2) +
        (∑ z ∈ Q, moment z.1 z.2) +
          ∑ z ∈ R, moment z.1 z.2 ≤
      ∑ r : I, ∑ s : I, moment r s := by
  have hPQR : Disjoint (P ∪ Q) R := Finset.disjoint_union_left.mpr ⟨hPR, hQR⟩
  rw [← Finset.sum_union hPQ, ← Finset.sum_union hPQR]
  exact sum_subset_pairwise moment (P ∪ Q ∪ R) hnonneg

private lemma zmod_seven_other_pair
    (r s : ZMod 7) (hr0 : r ≠ 0) (hs0 : s ≠ 0)
    (hrs : r ≠ s) (hrns : r ≠ -s) :
    s = r + r + r ∨ s = -(r + r + r) ∨
      r = s + s + s ∨ r = -(s + s + s) := by
  revert r s
  decide

lemma negationStable_card_four_seven_normal_form
    (D : Finset (ZMod 7)) (hDneg : PeriodEnergy.NegationStable D)
    (hDcard : D.card = 4) :
    ∃ r : ZMod 7, r ≠ 0 ∧
      D = {r, -r, r + r + r, -(r + r + r)} := by
  letI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  obtain ⟨r, s, hr0, hs0, hrs, hrns, hD⟩ :=
    Cassels.neg_stable_finset_card_four (p := 7) (by norm_num)
      D hDneg hDcard
  rcases zmod_seven_other_pair r s hr0 hs0 hrs hrns with
      hs | hs | hr | hr
  · exact ⟨r, hr0, by
      rw [hD, hs]⟩
  · exact ⟨r, hr0, by
      rw [hD, hs]
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton, neg_neg]
      tauto⟩
  · exact ⟨s, hs0, by
      rw [hD, hr]
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto⟩
  · exact ⟨s, hs0, by
      rw [hD, hr]
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton, neg_neg]
      tauto⟩

theorem seven_card_four_differences_isOfFinOrder
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    [DecidableEq K]
    (m : ℕ) [NeZero m] [Fact (Nat.Prime 7)]
    [IsCyclotomicExtension {7 * m} ℚ K]
    (hpm : Nat.Coprime 7 m) (hm : LowerBudget.SmallConductorShape m)
    {β : K} (f : Polynomial ℤ)
    (hβ : ∑ r ∈ Finset.range 7,
        IsCyclotomicExtension.zeta (7 * m) ℚ K ^ r *
          (CyclotomicRepresentation.residuePart 7 r f).eval₂
            (algebraMap ℤ K)
            (IsCyclotomicExtension.zeta (7 * m) ℚ K ^ 7) = β)
    (hβ_real : β ∈ NumberField.maximalRealSubfield K)
    (ι : K →+* ℂ)
    (hM : (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
      ∑ g : K ≃ₐ[ℚ] K, ‖ι (g β)‖ ^ 2 < (15 : ℝ) / 4)
    (hcard : (SmallSquarefree.baseSupport (K := K) 7 m f).card = 4) :
    ∀ r ∈ SmallSquarefree.baseSupport (K := K) 7 m f,
      IsOfFinOrder
        (Cassels.squarefreeCoeff (K := K) 7 m f r -
          Cassels.squarefreeCoeff (K := K) 7 m f 0) := by
  classical
  letI : IsGalois ℚ K := IsCyclotomicExtension.isGalois {7 * m} ℚ K
  let G := K ≃ₐ[ℚ] K
  let coeff : ZMod 7 → K := Cassels.squarefreeCoeff (K := K) 7 m f
  let moment : ZMod 7 → ZMod 7 → ℝ := fun r s =>
    (Fintype.card G : ℝ)⁻¹ *
      ∑ g : G, ‖ι (g (coeff r - coeff s))‖ ^ 2
  let mu : ZMod 7 → ℝ := fun r => moment r 0
  let D : Finset (ZMod 7) :=
    SmallSquarefree.baseSupport (K := K) 7 m f
  have hDneg : PeriodEnergy.NegationStable D := by
    simpa only [D] using
      SmallSquarefree.baseSupport_negationStable 7 m hpm f hβ hβ_real
  have hDcard : D.card = 4 := by simpa only [D] using hcard
  obtain ⟨r, s, hr0, hs0, hrs, hrns, hD⟩ :=
    Cassels.neg_stable_finset_card_four (p := 7) (by norm_num)
      D hDneg hDcard
  have hrneg : r ≠ -r := by
    intro h
    exact hr0 ((Cassels.zmod_neg_eq_self_iff_eq_zero_of_prime_ne_two
      (p := 7) (by norm_num) r).mp h.symm)
  have hsneg : s ≠ -s := by
    intro h
    exact hs0 ((Cassels.zmod_neg_eq_self_iff_eq_zero_of_prime_ne_two
      (p := 7) (by norm_num) s).mp h.symm)
  have hnrs : -r ≠ s := by
    intro h
    exact hrns (by simpa using congrArg Neg.neg h)
  have hnrns : -r ≠ -s := by
    intro h
    exact hrs (by simpa using congrArg Neg.neg h)
  have htotal :
      12 * ((Fintype.card G : ℝ)⁻¹ *
          ∑ g : G, ‖ι (g β)‖ ^ 2) =
        ∑ x : ZMod 7, ∑ y : ZMod 7, moment x y := by
    have h :=
      Cassels.squarefree_absolute_moment_pairwise 7 m hpm f hβ ι
    norm_num at h
    simpa only [G, moment, coeff, map_sub] using h
  have htotal_lt :
      (∑ x : ZMod 7, ∑ y : ZMod 7, moment x y) < 45 := by
    rw [← htotal]
    change (Fintype.card G : ℝ)⁻¹ *
      ∑ g : G, ‖ι (g β)‖ ^ 2 < (15 : ℝ) / 4 at hM
    nlinarith
  have hnonneg (x y : ZMod 7) : 0 ≤ moment x y := by
    dsimp [moment]
    positivity
  have hsymm (x y : ZMod 7) : moment x y = moment y x := by
    dsimp [moment]
    congr 1
    apply Finset.sum_congr rfl
    intro g _
    rw [show coeff x - coeff y = -(coeff y - coeff x) by ring,
      map_neg, map_neg, norm_neg]
  have hsupport (x : ZMod 7) (hx : x ∈ D) : coeff x ≠ coeff 0 := by
    simpa only [D, SmallSquarefree.baseSupport, Finset.mem_filter,
      Finset.mem_univ, true_and, coeff] using hx
  have heach (x y : ZMod 7) (hxy : coeff x ≠ coeff y) :
      1 ≤ moment x y := by
    exact OrbitMoments.one_le_absolute_second_moment
      ((Cassels.squarefreeCoeff_isIntegral (K := K) 7 m f x).sub
        (Cassels.squarefreeCoeff_isIntegral (K := K) 7 m f y))
      (sub_ne_zero.mpr hxy) ι
  have hmu_lower (x : ZMod 7) (hx : x ∈ D) : 1 ≤ mu x :=
    heach x 0 (hsupport x hx)
  have hmu_neg (x : ZMod 7) : mu (-x) = mu x := by
    have h := Cassels.squarefreeCoeff_sub_moment_neg_eq_of_real
      7 m hpm f hβ hβ_real ι x 0
    simpa only [mu, moment, coeff, G, neg_zero] using h
  have hmu_int (x : ZMod 7) :
      ∃ z : ℤ, mu x = z := by
    have hx_int :
        IsIntegral ℤ (coeff x - coeff 0) :=
      (Cassels.squarefreeCoeff_isIntegral (K := K) 7 m f x).sub
        (Cassels.squarefreeCoeff_isIntegral (K := K) 7 m f 0)
    have hx_lower :
        coeff x - coeff 0 ∈
          Cassels.lowerCyclotomicField (K := K) 7 m :=
      sub_mem
        (Cassels.squarefreeCoeff_mem_lower (K := K) 7 m hpm f x)
        (Cassels.squarefreeCoeff_mem_lower (K := K) 7 m hpm f 0)
    obtain ⟨z, hz⟩ :=
      LowerBudget.integralMoment_of_mem_lower 7 m hm hx_int hx_lower ι
    exact ⟨z, by simpa only [mu, moment, coeff, G] using hz⟩
  let C : Finset (ZMod 7) := Finset.univ \ D
  have hCD : Disjoint C D := Finset.sdiff_disjoint
  have hCcard : C.card = 3 := by
    dsimp [C]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ D),
      Finset.card_univ, ZMod.card, hDcard]
  have hbase (x : ZMod 7) (hx : x ∈ C) : coeff x = coeff 0 := by
    have hxD : x ∉ D := (Finset.mem_sdiff.mp hx).2
    simpa only [D, SmallSquarefree.baseSupport, Finset.mem_filter,
      Finset.mem_univ, true_and, not_ne_iff, coeff] using hxD
  let P : Finset (ZMod 7 × ZMod 7) := C.product D ∪ D.product C
  have hPdisjoint : Disjoint (C.product D) (D.product C) := by
    rw [Finset.disjoint_left]
    intro z hzCD hzDC
    obtain ⟨hzC, -⟩ := Finset.mem_product.mp hzCD
    obtain ⟨hzD, -⟩ := Finset.mem_product.mp hzDC
    exact (Finset.disjoint_left.mp hCD hzC hzD).elim
  have hPsum :
      ∑ z ∈ P, moment z.1 z.2 = 12 * (mu r + mu s) := by
    have hfirst : ∑ z ∈ C.product D, moment z.1 z.2 =
        3 * ∑ x ∈ D, mu x := by
      rw [Finset.product_eq_sprod,
        Finset.sum_product C D (fun z => moment z.1 z.2)]
      calc
        ∑ x ∈ C, ∑ y ∈ D, moment x y =
            ∑ _x ∈ C, ∑ y ∈ D, mu y := by
          apply Finset.sum_congr rfl
          intro x hx
          apply Finset.sum_congr rfl
          intro y _
          rw [hsymm]
          dsimp [moment, mu]
          rw [hbase x hx]
        _ = 3 * ∑ y ∈ D, mu y := by simp [hCcard]
    have hsecond : ∑ z ∈ D.product C, moment z.1 z.2 =
        3 * ∑ x ∈ D, mu x := by
      rw [Finset.product_eq_sprod,
        Finset.sum_product D C (fun z => moment z.1 z.2)]
      calc
        ∑ x ∈ D, ∑ y ∈ C, moment x y =
            ∑ x ∈ D, ∑ _y ∈ C, mu x := by
          apply Finset.sum_congr rfl
          intro x _
          apply Finset.sum_congr rfl
          intro y hy
          dsimp [moment, mu]
          rw [hbase y hy]
        _ = 3 * ∑ x ∈ D, mu x := by
          simp [hCcard, Finset.mul_sum]
    have hDsum : ∑ x ∈ D, mu x = 2 * mu r + 2 * mu s := by
      rw [hD]
      simp [hrneg, hsneg, hrs, hrns, hnrs, hnrns, hmu_neg]
      ring
    change ∑ z ∈ C.product D ∪ D.product C, moment z.1 z.2 = _
    simp only [Finset.product_eq_sprod]
    rw [Finset.product_eq_sprod] at hfirst hsecond
    have hPdisjoint' : Disjoint (C ×ˢ D) (D ×ˢ C) := by
      simpa only [Finset.product_eq_sprod] using hPdisjoint
    rw [Finset.sum_union hPdisjoint', hfirst, hsecond, hDsum]
    ring
  have hP_le_total :
      (∑ z ∈ P, moment z.1 z.2) ≤
        ∑ x : ZMod 7, ∑ y : ZMod 7, moment x y :=
    sum_subset_pairwise moment P hnonneg
  have hr_mem : r ∈ D := by simp [hD]
  have hs_mem : s ∈ D := by simp [hD]
  let A : Finset (ZMod 7) := {r, -r}
  let B : Finset (ZMod 7) := {s, -s}
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at hxA
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at hxB
    rcases hxA with hxA | hxA <;> rcases hxB with hxB | hxB
    · exact (hrs (hxA.symm.trans hxB)).elim
    · exact (hrns (hxA.symm.trans hxB)).elim
    · exact (hnrs (hxA.symm.trans hxB)).elim
    · exact (hnrns (hxA.symm.trans hxB)).elim
  have hAsub : A ⊆ D := by
    intro x hx
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [hD]
  have hBsub : B ⊆ D := by
    intro x hx
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [hD]
  let Q : Finset (ZMod 7 × ZMod 7) := A.product B ∪ B.product A
  have hQcard : Q.card = 8 := by
    have hcard' := Cassels.card_cross_pairs A B hAB
    simpa [Q, A, B, hrneg, hsneg] using hcard'
  have hPQ : Disjoint P Q := by
    rw [Finset.disjoint_left]
    intro z hzP hzQ
    have hzQD : z.1 ∈ D ∧ z.2 ∈ D := by
      rcases Finset.mem_union.mp hzQ with hz | hz
      · obtain ⟨hzA, hzB⟩ := Finset.mem_product.mp hz
        exact ⟨hAsub hzA, hBsub hzB⟩
      · obtain ⟨hzB, hzA⟩ := Finset.mem_product.mp hz
        exact ⟨hBsub hzB, hAsub hzA⟩
    rcases Finset.mem_union.mp hzP with hz | hz
    · obtain ⟨hzC, -⟩ := Finset.mem_product.mp hz
      exact (Finset.disjoint_left.mp hCD hzC hzQD.1).elim
    · obtain ⟨-, hzC⟩ := Finset.mem_product.mp hz
      exact (Finset.disjoint_left.mp hCD hzC hzQD.2).elim
  have hpair_moments : mu r = 1 ∧ mu s = 1 := by
    by_cases heq : coeff r = coeff s ∨ coeff r = coeff (-s)
    · have hmurs : mu r = mu s := by
        rcases heq with heq | heq
        · dsimp [mu, moment]
          rw [heq]
        · have h : mu r = mu (-s) := by
            dsimp [mu, moment]
            rw [heq]
          exact h.trans (hmu_neg s)
      obtain ⟨z, hz⟩ := hmu_int r
      have hz_lower : (1 : ℝ) ≤ z := by
        rw [← hz]
        exact hmu_lower r hr_mem
      have hz_upper : (z : ℝ) < 15 / 8 := by
        rw [hPsum, ← hmurs, hz] at hP_le_total
        nlinarith [htotal_lt]
      have hz_one : z = 1 := by
        have hz_lt_real : (z : ℝ) < 2 :=
          hz_upper.trans (by norm_num)
        have hz_lt : z < 2 := by exact_mod_cast hz_lt_real
        have hz_ge : (1 : ℤ) ≤ z := by exact_mod_cast hz_lower
        omega
      constructor
      · simpa [hz_one] using hz
      · rw [← hmurs]
        simpa [hz_one] using hz
    · push Not at heq
      have hcross_ne (x : ZMod 7) (hx : x ∈ A)
          (y : ZMod 7) (hy : y ∈ B) : coeff x ≠ coeff y := by
        simp only [A, Finset.mem_insert, Finset.mem_singleton] at hx
        simp only [B, Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hx with hx | hx <;> rcases hy with hy | hy
        · simpa only [hx, hy] using heq.1
        · simpa only [hx, hy] using heq.2
        · intro h
          have h' : coeff (-r) = coeff s := by simpa only [hx, hy] using h
          exact heq.2 ((Cassels.squarefreeCoeff_neg_eq_iff_of_real
            7 m hpm f hβ hβ_real r (-s)).mp
              (by simpa only [coeff, neg_neg] using h'))
        · intro h
          have h' : coeff (-r) = coeff (-s) := by simpa only [hx, hy] using h
          exact heq.1 ((Cassels.squarefreeCoeff_neg_eq_iff_of_real
            7 m hpm f hβ hβ_real r s).mp
              (by simpa only [coeff] using h'))
      have hQlower : 8 ≤ ∑ z ∈ Q, moment z.1 z.2 := by
        calc
          (8 : ℝ) = ∑ _z ∈ Q, (1 : ℝ) := by simp [hQcard]
          _ ≤ ∑ z ∈ Q, moment z.1 z.2 := by
            apply Finset.sum_le_sum
            intro z hz
            rcases Finset.mem_union.mp hz with hz | hz
            · obtain ⟨hzA, hzB⟩ := Finset.mem_product.mp hz
              exact heach z.1 z.2 (hcross_ne z.1 hzA z.2 hzB)
            · obtain ⟨hzB, hzA⟩ := Finset.mem_product.mp hz
              exact heach z.1 z.2
                (hcross_ne z.2 hzA z.1 hzB).symm
      have hPQtotal :
          (∑ z ∈ P, moment z.1 z.2) +
              ∑ z ∈ Q, moment z.1 z.2 ≤
            ∑ x : ZMod 7, ∑ y : ZMod 7, moment x y := by
        rw [← Finset.sum_union hPQ]
        exact sum_subset_pairwise moment (P ∪ Q) hnonneg
      rw [hPsum] at hPQtotal
      obtain ⟨zr, hzr⟩ := hmu_int r
      obtain ⟨zs, hzs⟩ := hmu_int s
      have hzr_lower : (1 : ℤ) ≤ zr := by
        exact_mod_cast (hzr ▸ hmu_lower r hr_mem)
      have hzs_lower : (1 : ℤ) ≤ zs := by
        exact_mod_cast (hzs ▸ hmu_lower s hs_mem)
      have hzsum_lt : (zr : ℝ) + zs < 37 / 12 := by
        rw [hzr, hzs] at hPQtotal
        nlinarith [hQlower, htotal_lt]
      have hzsum_le : zr + zs ≤ 3 := by
        have hzsum_lt_real : (zr : ℝ) + zs < 4 :=
          hzsum_lt.trans (by norm_num)
        have : zr + zs < 4 := by exact_mod_cast hzsum_lt_real
        omega
      have hz_cases :
          (zr = 1 ∧ zs = 1) ∨
            (zr = 1 ∧ zs = 2) ∨ (zr = 2 ∧ zs = 1) := by
        omega
      rcases hz_cases with hzboth | hspecial
      · constructor
        · simpa [hzboth.1] using hzr
        · simpa [hzboth.2] using hzs
      · have hzsum : zr + zs = 3 := by
          rcases hspecial with h12 | h21
          · omega
          · omega
        have hzsum_real : (zr : ℝ) + zs = 3 := by
          exact_mod_cast hzsum
        have hPsum36 :
            ∑ z ∈ P, moment z.1 z.2 = 36 := by
          rw [hPsum, hzr, hzs, hzsum_real]
          norm_num
        have hrstable : coeff r = coeff (-r) := by
          by_contra hne
          let R : Finset (ZMod 7 × ZMod 7) := {(r, -r), (-r, r)}
          have hRcard : R.card = 2 := by simp [R, hrneg]
          have hRlower : 2 ≤ ∑ z ∈ R, moment z.1 z.2 := by
            calc
              (2 : ℝ) = ∑ _z ∈ R, (1 : ℝ) := by simp [hRcard]
              _ ≤ ∑ z ∈ R, moment z.1 z.2 := by
                apply Finset.sum_le_sum
                intro z hz
                simp only [R, Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl
                · exact heach r (-r) hne
                · exact heach (-r) r (Ne.symm hne)
          have hPR : Disjoint P R := by
            rw [Finset.disjoint_left]
            intro z hzP hzR
            have hzRD : z.1 ∈ D ∧ z.2 ∈ D := by
              simp only [R, Finset.mem_insert, Finset.mem_singleton] at hzR
              rcases hzR with rfl | rfl <;> simp [hD]
            rcases Finset.mem_union.mp hzP with hz | hz
            · obtain ⟨hzC, -⟩ := Finset.mem_product.mp hz
              exact (Finset.disjoint_left.mp hCD hzC hzRD.1).elim
            · obtain ⟨-, hzC⟩ := Finset.mem_product.mp hz
              exact (Finset.disjoint_left.mp hCD hzC hzRD.2).elim
          have hQR : Disjoint Q R := by
            rw [Finset.disjoint_left]
            intro z hzQ hzR
            have hzRA : z.1 ∈ A ∧ z.2 ∈ A := by
              simp only [R, Finset.mem_insert, Finset.mem_singleton] at hzR
              rcases hzR with rfl | rfl <;> simp [A]
            rcases Finset.mem_union.mp hzQ with hzQ | hzQ
            · obtain ⟨_, hzQB⟩ := Finset.mem_product.mp hzQ
              exact (Finset.disjoint_left.mp hAB hzRA.2 hzQB).elim
            · obtain ⟨hzQB, _⟩ := Finset.mem_product.mp hzQ
              exact (Finset.disjoint_left.mp hAB hzRA.1 hzQB).elim
          have hthree :=
            sum_three_disjoint_pairwise moment P Q R hPQ hPR hQR hnonneg
          rw [hPsum36] at hthree
          nlinarith [hQlower, hRlower, htotal_lt]
        have hsstable : coeff s = coeff (-s) := by
          by_contra hne
          let R : Finset (ZMod 7 × ZMod 7) := {(s, -s), (-s, s)}
          have hRcard : R.card = 2 := by simp [R, hsneg]
          have hRlower : 2 ≤ ∑ z ∈ R, moment z.1 z.2 := by
            calc
              (2 : ℝ) = ∑ _z ∈ R, (1 : ℝ) := by simp [hRcard]
              _ ≤ ∑ z ∈ R, moment z.1 z.2 := by
                apply Finset.sum_le_sum
                intro z hz
                simp only [R, Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl
                · exact heach s (-s) hne
                · exact heach (-s) s (Ne.symm hne)
          have hPR : Disjoint P R := by
            rw [Finset.disjoint_left]
            intro z hzP hzR
            have hzRD : z.1 ∈ D ∧ z.2 ∈ D := by
              simp only [R, Finset.mem_insert, Finset.mem_singleton] at hzR
              rcases hzR with rfl | rfl <;> simp [hD]
            rcases Finset.mem_union.mp hzP with hz | hz
            · obtain ⟨hzC, -⟩ := Finset.mem_product.mp hz
              exact (Finset.disjoint_left.mp hCD hzC hzRD.1).elim
            · obtain ⟨-, hzC⟩ := Finset.mem_product.mp hz
              exact (Finset.disjoint_left.mp hCD hzC hzRD.2).elim
          have hQR : Disjoint Q R := by
            rw [Finset.disjoint_left]
            intro z hzQ hzR
            have hzRB : z.1 ∈ B ∧ z.2 ∈ B := by
              simp only [R, Finset.mem_insert, Finset.mem_singleton] at hzR
              rcases hzR with rfl | rfl <;> simp [B]
            rcases Finset.mem_union.mp hzQ with hzQ | hzQ
            · obtain ⟨hzQA, _⟩ := Finset.mem_product.mp hzQ
              exact (Finset.disjoint_left.mp hAB hzQA hzRB.1).elim
            · obtain ⟨_, hzQA⟩ := Finset.mem_product.mp hzQ
              exact (Finset.disjoint_left.mp hAB hzQA hzRB.2).elim
          have hthree :=
            sum_three_disjoint_pairwise moment P Q R hPQ hPR hQR hnonneg
          rw [hPsum36] at hthree
          nlinarith [hQlower, hRlower, htotal_lt]
        have hQsum :
            ∑ z ∈ Q, moment z.1 z.2 = 8 * moment r s := by
          have hrs_neg : moment r (-s) = moment r s := by
            dsimp only [moment]
            rw [← hsstable]
          have hsr_neg : moment s (-r) = moment r s := by
            rw [hsymm]
            dsimp only [moment]
            rw [← hrstable]
          have hneg_neg : moment (-r) (-s) = moment r s := by
            dsimp only [moment]
            rw [← hrstable, ← hsstable]
          change ∑ z ∈ A.product B ∪ B.product A,
              moment z.1 z.2 = _
          have hprod : Disjoint (A.product B) (B.product A) := by
            simp only [Finset.product_eq_sprod]
            exact Finset.disjoint_product.mpr (Or.inl hAB)
          rw [Finset.sum_union hprod]
          rw [Finset.product_eq_sprod,
            Finset.sum_product A B (fun z => moment z.1 z.2),
            Finset.product_eq_sprod,
            Finset.sum_product B A (fun z => moment z.1 z.2)]
          simp only [A, B]
          simp [hrneg, hsneg, hsymm]
          rw [hrs_neg, hsr_neg, hneg_neg]
          ring
        have hrs_moment_lt : moment r s < (9 : ℝ) / 8 := by
          have hPQtotal' :
              (∑ z ∈ P, moment z.1 z.2) +
                  ∑ z ∈ Q, moment z.1 z.2 ≤
                ∑ x : ZMod 7, ∑ y : ZMod 7, moment x y := by
            rw [← Finset.sum_union hPQ]
            exact sum_subset_pairwise moment (P ∪ Q) hnonneg
          rw [hPsum36, hQsum] at hPQtotal'
          nlinarith [htotal_lt]
        have hone_two_impossible
            (x y : ZMod 7) (hx : x ∈ D) (hy : y ∈ D)
            (hxy : coeff x ≠ coeff y)
            (hxstable : coeff x = coeff (-x))
            (hystable : coeff y = coeff (-y))
            (hmux : mu x = 1) (hmuy : mu y = 2)
            (hmoment : moment x y < (9 : ℝ) / 8) : False := by
          have hroot_x : IsOfFinOrder (coeff x - coeff 0) := by
            apply Cassels.isOfFinOrder_of_absolute_moment_lt_three_halves
              (7 * m)
              ((Cassels.squarefreeCoeff_isIntegral (K := K) 7 m f x).sub
                (Cassels.squarefreeCoeff_isIntegral (K := K) 7 m f 0))
              (sub_ne_zero.mpr (hsupport x hx)) ι
            simpa only [mu, moment, coeff, G, hmux] using
              (show (1 : ℝ) < 3 / 2 by norm_num)
          have hroot_xy : IsOfFinOrder (coeff x - coeff y) := by
            apply Cassels.isOfFinOrder_of_absolute_moment_lt_three_halves
              (7 * m)
              ((Cassels.squarefreeCoeff_isIntegral (K := K) 7 m f x).sub
                (Cassels.squarefreeCoeff_isIntegral (K := K) 7 m f y))
              (sub_ne_zero.mpr hxy) ι
            simpa only [moment, coeff, G] using
              hmoment.trans (by norm_num)
          have hx_real :
              star (ι (coeff x - coeff 0)) = ι (coeff x - coeff 0) := by
            have h :=
              Cassels.star_embedding_squarefreeCoeff_sub_eq_neg_of_real
                7 m hpm f hβ hβ_real ι x 0
            change star (ι (coeff x - coeff 0)) =
              ι (coeff (-x) - coeff (-0)) at h
            simpa only [hxstable, neg_zero] using h
          have hxy_real :
              star (ι (coeff x - coeff y)) = ι (coeff x - coeff y) := by
            have h :=
              Cassels.star_embedding_squarefreeCoeff_sub_eq_neg_of_real
                7 m hpm f hβ hβ_real ι x y
            change star (ι (coeff x - coeff y)) =
              ι (coeff (-x) - coeff (-y)) at h
            simpa only [hxstable, hystable] using h
          have hx_sign :=
            ShortSums.eq_one_or_neg_one_of_isOfFinOrder_of_star_embedding_eq_self
              ι hroot_x hx_real
          have hxy_sign :=
            ShortSums.eq_one_or_neg_one_of_isOfFinOrder_of_star_embedding_eq_self
              ι hroot_xy hxy_real
          have hy_cases :
              coeff y - coeff 0 = 0 ∨
                coeff y - coeff 0 = 2 ∨ coeff y - coeff 0 = -2 := by
            rcases hx_sign with hx_sign | hx_sign <;>
              rcases hxy_sign with hxy_sign | hxy_sign
            all_goals
              first
              | left; linear_combination hx_sign - hxy_sign
              | right; left; linear_combination hx_sign - hxy_sign
              | right; right; linear_combination hx_sign - hxy_sign
          rcases hy_cases with hy_zero | hy_two | hy_neg_two
          · exact (hsupport y hy (sub_eq_zero.mp hy_zero)).elim
          · have htwo :=
              Cassels.absolute_moment_intCast (K := K) (2 : ℤ) ι
            norm_num at htwo
            have hmu_four : mu y = 4 := by
              dsimp only [mu, moment]
              rw [hy_two]
              simpa only [G] using htwo
            nlinarith [hmuy, hmu_four]
          · have htwo :=
              Cassels.absolute_moment_intCast (K := K) (-2 : ℤ) ι
            norm_num at htwo
            have hmu_four : mu y = 4 := by
              dsimp only [mu, moment]
              rw [hy_neg_two]
              simpa [G, map_neg] using htwo
            nlinarith [hmuy, hmu_four]
        rcases hspecial with h12 | h21
        · exfalso
          apply hone_two_impossible r s hr_mem hs_mem heq.1
            hrstable hsstable
          · simpa [h12.1] using hzr
          · simpa [h12.2] using hzs
          · exact hrs_moment_lt
        · exfalso
          apply hone_two_impossible s r hs_mem hr_mem heq.1.symm
            hsstable hrstable
          · simpa [h21.2] using hzs
          · simpa [h21.1] using hzr
          · simpa only [hsymm] using hrs_moment_lt
  have hroot (x : ZMod 7) (hx : x ∈ D)
      (hxmoment : mu x = 1) :
      IsOfFinOrder (coeff x - coeff 0) := by
    apply Cassels.isOfFinOrder_of_absolute_moment_lt_three_halves (7 * m)
      ((Cassels.squarefreeCoeff_isIntegral (K := K) 7 m f x).sub
        (Cassels.squarefreeCoeff_isIntegral (K := K) 7 m f 0))
      (sub_ne_zero.mpr (hsupport x hx)) ι
    simpa only [mu, moment, coeff, G, hxmoment] using
      (show (1 : ℝ) < 3 / 2 by norm_num)
  have hrr := hroot r hr_mem hpair_moments.1
  have hnr := hroot (-r) (by simp [hD])
    (by rw [hmu_neg, hpair_moments.1])
  have hss := hroot s hs_mem hpair_moments.2
  have hns := hroot (-s) (by simp [hD])
    (by rw [hmu_neg, hpair_moments.2])
  intro x hx
  have hxD : x ∈ D := by simpa only [D] using hx
  rw [hD] at hxD
  simp only [Finset.mem_insert, Finset.mem_singleton] at hxD
  rcases hxD with rfl | rfl | rfl | rfl
  · exact hrr
  · exact hnr
  · exact hss
  · exact hns

theorem seven_card_four_cross_equalities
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
    (hroots : ∀ x ∈ SmallSquarefree.baseSupport (K := K) 7 m f,
      IsOfFinOrder
        (Cassels.squarefreeCoeff (K := K) 7 m f x -
          Cassels.squarefreeCoeff (K := K) 7 m f 0))
    (hcard : (SmallSquarefree.baseSupport (K := K) 7 m f).card = 4) :
    ∃ r : ZMod 7, r ≠ 0 ∧
      SmallSquarefree.baseSupport (K := K) 7 m f =
        {r, -r, r + r + r, -(r + r + r)} ∧
      Cassels.squarefreeCoeff (K := K) 7 m f r -
          Cassels.squarefreeCoeff (K := K) 7 m f 0 =
        Cassels.squarefreeCoeff (K := K) 7 m f (-(r + r + r)) -
          Cassels.squarefreeCoeff (K := K) 7 m f 0 ∧
      Cassels.squarefreeCoeff (K := K) 7 m f (-r) -
          Cassels.squarefreeCoeff (K := K) 7 m f 0 =
        Cassels.squarefreeCoeff (K := K) 7 m f (r + r + r) -
          Cassels.squarefreeCoeff (K := K) 7 m f 0 ∧
      ∀ (σ : K →+* ℂ) (q : ZMod 7), q ≠ 0 →
        ‖PhaseFour.pair (Cassels.phaseRoot_isPrimitive 7 m σ)
            r (σ (Cassels.squarefreeCoeff (K := K) 7 m f r -
              Cassels.squarefreeCoeff (K := K) 7 m f 0)) q +
          PhaseFour.pair (Cassels.phaseRoot_isPrimitive 7 m σ)
            (r + r + r)
            (σ (Cassels.squarefreeCoeff (K := K) 7 m f (r + r + r) -
              Cassels.squarefreeCoeff (K := K) 7 m f 0)) q‖ <
          (76 : ℝ) / 33 := by
  classical
  let coeff : ZMod 7 → K := Cassels.squarefreeCoeff (K := K) 7 m f
  let diff : ZMod 7 → K := fun r => coeff r - coeff 0
  let D : Finset (ZMod 7) :=
    SmallSquarefree.baseSupport (K := K) 7 m f
  have hDneg : PeriodEnergy.NegationStable D := by
    simpa only [D] using
      SmallSquarefree.baseSupport_negationStable 7 m hpm f hβ hβ_real
  have hDcard : D.card = 4 := by simpa only [D] using hcard
  obtain ⟨r, hr0, hD⟩ :=
    negationStable_card_four_seven_normal_form D hDneg hDcard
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
    exact hmul (2 : ZMod 7) htwo
      (by linear_combination h)
  have hs0 : s ≠ 0 := by
    intro h
    exact hmul (3 : ZMod 7) hthree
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
    exact hmul (4 : ZMod 7) hfour
      (by rw [hs] at h; linear_combination h)
  have hnrs : -r ≠ s := by
    intro h
    exact hrns (by simpa using congrArg Neg.neg h)
  have hnrns : -r ≠ -s := by
    intro h
    exact hrs (by simpa using congrArg Neg.neg h)
  have hroot : ∀ t ∈ D, IsOfFinOrder (diff t) := by
    simpa only [D, diff, coeff] using hroots
  have hroot_normSq (σ : K →+* ℂ) (t : ZMod 7) (ht : t ∈ D) :
      Complex.normSq (σ (diff t)) = 1 := by
    rw [Complex.normSq_eq_norm_sq]
    obtain ⟨k, hk, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp (hroot t ht)
    have hmap : (σ (diff t)) ^ k = 1 := by
      rw [← map_pow, hpow, map_one]
    rw [Complex.norm_eq_one_of_pow_eq_one hmap hk.ne']
    norm_num
  have houtside (t : ZMod 7) (ht : t ∉ D) : diff t = 0 := by
    have heq : coeff t = coeff 0 := by
      by_contra hne
      exact ht (by
        simpa only [D, SmallSquarefree.baseSupport, Finset.mem_filter,
          Finset.mem_univ, true_and, coeff] using hne)
    exact sub_eq_zero.mpr heq
  have hstar (σ : K →+* ℂ) (t : ZMod 7) :
      star (σ (diff t)) = σ (diff (-t)) := by
    have h :=
      Cassels.star_embedding_squarefreeCoeff_sub_eq_neg_of_real
        7 m hpm f hβ hβ_real σ t 0
    change star (σ (diff t)) = σ (coeff (-t) - coeff (-0)) at h
    simpa only [neg_zero] using h
  have hphase_upper (σ : K →+* ℂ) (q : ZMod 7) (hq : q ≠ 0) :
      ‖PhaseFour.pair (Cassels.phaseRoot_isPrimitive 7 m σ)
          r (σ (diff r)) q +
        PhaseFour.pair (Cassels.phaseRoot_isPrimitive 7 m σ)
          s (σ (diff s)) q‖ < (76 : ℝ) / 33 := by
    let χ : AddChar (ZMod 7) ℂ := AddChar.zmodChar 7
      (Cassels.phaseRoot_isPrimitive 7 m σ).pow_eq_one
    obtain ⟨hk, hembed⟩ :=
      SquarefreeLargeOrbit.embedding_shifted_squarefreePhaseAut_eq_difference_fourier
        7 m hpm f hβ σ 0 q hq
    change σ (Cassels.squarefreePhaseAut 7 m hpm
        (q + Cassels.excludedPhase 7 m) hk β) =
      ∑ t : ZMod 7, χ (-(t * q)) * σ (diff t) at hembed
    have hsum :
        (∑ t : ZMod 7, χ (-(t * q)) * σ (diff t)) =
          χ (-(r * q)) * σ (diff r) +
            χ (-((-r) * q)) * σ (diff (-r)) +
          (χ (-(s * q)) * σ (diff s) +
            χ (-((-s) * q)) * σ (diff (-s))) := by
      calc
        (∑ t : ZMod 7, χ (-(t * q)) * σ (diff t)) =
            ∑ t ∈ D, χ (-(t * q)) * σ (diff t) := by
              symm
              apply Finset.sum_subset (Finset.subset_univ D)
              intro t _ ht
              rw [houtside t ht, map_zero, mul_zero]
        _ = _ := by
          rw [hD]
          change (∑ t ∈ {r, -r, s, -s},
            χ (-(t * q)) * σ (diff t)) = _
          simp [hrneg, hsneg, hrs, hrns, hnrs, hnrns]
          ring
    have hpair :
        (∑ t : ZMod 7, χ (-(t * q)) * σ (diff t)) =
          PhaseFour.pair (Cassels.phaseRoot_isPrimitive 7 m σ)
              r (σ (diff r)) q +
            PhaseFour.pair (Cassels.phaseRoot_isPrimitive 7 m σ)
              s (σ (diff s)) q := by
      rw [hsum]
      simp only [PhaseFour.pair, PhaseFour.phase, χ]
      rw [hstar σ r, hstar σ s]
    rw [← hpair, ← hembed]
    exact (NumberField.norm_embedding_le_house
      (Cassels.squarefreePhaseAut 7 m hpm
        (q + Cassels.excludedPhase 7 m) hk β) σ).trans_lt
          (by simpa only [Helpers.house_algEquiv] using hβ_upper)
  have hdiff_embedding (σ : K →+* ℂ) :
      ‖σ (diff r - diff (-s))‖ ^ 2 < 1 := by
    rw [map_sub, ← hstar σ s]
    rw [← Complex.normSq_eq_norm_sq]
    exact SevenPhase.normSq_sub_star_lt_one_of_three_frequency_bounds
      (Cassels.phaseRoot_isPrimitive 7 m σ) r
        (σ (diff r)) (σ (diff s))
        (hroot_normSq σ r (by simp [hD]))
        (hroot_normSq σ s (by rw [hD]; simp [hs]))
        hr0 (by simpa only [hs] using hphase_upper σ)
  have hdiff_house : house (diff r - diff (-s)) ^ 2 < 1 := by
    obtain ⟨σ, -, hσ⟩ := Finset.exists_mem_eq_sup'
      (Finset.univ_nonempty : (Finset.univ : Finset (K →+* ℂ)).Nonempty)
      (fun τ : K →+* ℂ => ‖τ (diff r - diff (-s))‖₊)
    have hhouse :
        house (diff r - diff (-s)) =
          ‖σ (diff r - diff (-s))‖ := by
      rw [NumberField.house_eq_sup', hσ]
      rfl
    rw [hhouse]
    exact hdiff_embedding σ
  have hcross : diff r = diff (-s) := by
    rw [← sub_eq_zero]
    by_contra hne
    have hint : IsIntegral ℤ (diff r - diff (-s)) := by
      dsimp [diff, coeff]
      exact ((Cassels.squarefreeCoeff_isIntegral (K := K) 7 m f r).sub
        (Cassels.squarefreeCoeff_isIntegral (K := K) 7 m f 0)).sub
          ((Cassels.squarefreeCoeff_isIntegral (K := K) 7 m f (-s)).sub
            (Cassels.squarefreeCoeff_isIntegral (K := K) 7 m f 0))
    have hroot' := Cassels.isOfFinOrder_of_house_sq_lt_three_halves
      (7 * m) hint hne (by nlinarith)
    have hone := Cassels.house_eq_one_of_isOfFinOrder hroot'
    rw [hone] at hdiff_house
    norm_num at hdiff_house
  have hcoeff_cross : coeff r = coeff (-s) :=
    sub_left_injective hcross
  have hcoeff_cross' : coeff (-r) = coeff s := by
    have h := (Cassels.squarefreeCoeff_neg_eq_iff_of_real
      7 m hpm f hβ hβ_real r (-s)).mpr hcoeff_cross
    simpa only [coeff, neg_neg] using h
  have hcross' : diff (-r) = diff s := by
    dsimp only [diff]
    rw [hcoeff_cross']
  refine ⟨r, hr0, ?_, ?_, ?_, ?_⟩
  · simpa only [D, s] using hD
  · simpa only [diff, coeff, s] using hcross
  · simpa only [diff, coeff, s] using hcross'
  · intro σ q hq
    simpa only [diff, coeff, s] using hphase_upper σ q hq

theorem seven_card_four_differences_uniform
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
    (hroots : ∀ x ∈ SmallSquarefree.baseSupport (K := K) 7 m f,
      IsOfFinOrder
        (Cassels.squarefreeCoeff (K := K) 7 m f x -
          Cassels.squarefreeCoeff (K := K) 7 m f 0))
    (hcard : (SmallSquarefree.baseSupport (K := K) 7 m f).card = 4) :
    ∃ r₀ ∈ SmallSquarefree.baseSupport (K := K) 7 m f,
      ∀ r ∈ SmallSquarefree.baseSupport (K := K) 7 m f,
        Cassels.squarefreeCoeff (K := K) 7 m f r -
            Cassels.squarefreeCoeff (K := K) 7 m f 0 =
          Cassels.squarefreeCoeff (K := K) 7 m f r₀ -
            Cassels.squarefreeCoeff (K := K) 7 m f 0 := by
  classical
  letI : IsGalois ℚ K := IsCyclotomicExtension.isGalois {7 * m} ℚ K
  let G := K ≃ₐ[ℚ] K
  let coeff : ZMod 7 → K := Cassels.squarefreeCoeff (K := K) 7 m f
  let diff : ZMod 7 → K := fun r => coeff r - coeff 0
  let moment : ZMod 7 → ZMod 7 → ℝ := fun r s =>
    (Fintype.card G : ℝ)⁻¹ *
      ∑ g : G, ‖ι (g (coeff r - coeff s))‖ ^ 2
  let mu : ZMod 7 → ℝ := fun r => moment r 0
  let D : Finset (ZMod 7) :=
    SmallSquarefree.baseSupport (K := K) 7 m f
  obtain ⟨r, hr0, hD₀, hcross₀, hcross₀', hphase₀⟩ :=
    seven_card_four_cross_equalities
      m hpm f hβ hβ_real hβ_upper hroots hcard
  let s : ZMod 7 := r + r + r
  have hs : s = r + r + r := rfl
  have hD : D = {r, -r, s, -s} := by
    simpa only [D, s] using hD₀
  have hcross : diff r = diff (-s) := by
    simpa only [diff, coeff, s] using hcross₀
  have hcross' : diff (-r) = diff s := by
    simpa only [diff, coeff, s] using hcross₀'
  have hphase (σ : K →+* ℂ) (q : ZMod 7) (hq : q ≠ 0) :
      ‖PhaseFour.pair (Cassels.phaseRoot_isPrimitive 7 m σ)
          r (σ (diff r)) q +
        PhaseFour.pair (Cassels.phaseRoot_isPrimitive 7 m σ)
          s (σ (diff s)) q‖ < (76 : ℝ) / 33 := by
    simpa only [diff, coeff, s] using hphase₀ σ q hq
  have hDcard : D.card = 4 := by simpa only [D] using hcard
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
    exact hmul (2 : ZMod 7) htwo (by linear_combination h)
  have hs0 : s ≠ 0 := by
    intro h
    exact hmul (3 : ZMod 7) hthree
      (by rw [hs] at h; linear_combination h)
  have hrneg : r ≠ -r := by
    intro h
    apply h2r
    linear_combination h
  have hsneg : s ≠ -s := by
    intro h
    exact mul_ne_zero htwo hs0 (by linear_combination h)
  have hrs : r ≠ s := by
    intro h
    apply h2r
    rw [hs] at h
    linear_combination -h
  have hrns : r ≠ -s := by
    intro h
    exact hmul (4 : ZMod 7) hfour
      (by rw [hs] at h; linear_combination h)
  have hnrs : -r ≠ s := by
    intro h
    exact hrns (by simpa using congrArg Neg.neg h)
  have hnrns : -r ≠ -s := by
    intro h
    exact hrs (by simpa using congrArg Neg.neg h)
  have hroot : ∀ t ∈ D, IsOfFinOrder (diff t) := by
    simpa only [D, diff, coeff] using hroots
  have hmu_root (t : ZMod 7) (ht : t ∈ D) : mu t = 1 := by
    simpa only [mu, moment, diff, coeff, G] using
      absolute_moment_eq_one_of_isOfFinOrder (hroot t ht) ι
  have htotal :
      12 * ((Fintype.card G : ℝ)⁻¹ *
          ∑ g : G, ‖ι (g β)‖ ^ 2) =
        ∑ x : ZMod 7, ∑ y : ZMod 7, moment x y := by
    have h := Cassels.squarefree_absolute_moment_pairwise
      7 m hpm f hβ ι
    norm_num at h
    simpa only [G, moment, coeff, map_sub] using h
  have htotal_lt :
      (∑ x : ZMod 7, ∑ y : ZMod 7, moment x y) < 45 := by
    rw [← htotal]
    change (Fintype.card G : ℝ)⁻¹ *
      ∑ g : G, ‖ι (g β)‖ ^ 2 < (15 : ℝ) / 4 at hM
    nlinarith
  have hnonneg (x y : ZMod 7) : 0 ≤ moment x y := by
    dsimp [moment]
    positivity
  have hsymm (x y : ZMod 7) : moment x y = moment y x := by
    dsimp [moment]
    congr 1
    apply Finset.sum_congr rfl
    intro g _
    rw [show coeff x - coeff y = -(coeff y - coeff x) by ring,
      map_neg, map_neg, norm_neg]
  let C : Finset (ZMod 7) := Finset.univ \ D
  have hCD : Disjoint C D := Finset.sdiff_disjoint
  have hCcard : C.card = 3 := by
    dsimp [C]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ D),
      Finset.card_univ, ZMod.card, hDcard]
  have hbase (x : ZMod 7) (hx : x ∈ C) : coeff x = coeff 0 := by
    have hxD : x ∉ D := (Finset.mem_sdiff.mp hx).2
    simpa only [D, SmallSquarefree.baseSupport, Finset.mem_filter,
      Finset.mem_univ, true_and, not_ne_iff, coeff] using hxD
  let P : Finset (ZMod 7 × ZMod 7) := C.product D ∪ D.product C
  have hPcard : P.card = 24 := by
    have h := Cassels.card_cross_pairs C D hCD
    simpa only [P, hCcard, hDcard] using h
  have hPterm (z : ZMod 7 × ZMod 7) (hz : z ∈ P) :
      moment z.1 z.2 = 1 := by
    rcases Finset.mem_union.mp hz with hz | hz
    · obtain ⟨hzC, hzD⟩ := Finset.mem_product.mp hz
      calc
        moment z.1 z.2 = moment z.2 z.1 := hsymm _ _
        _ = mu z.2 := by
          dsimp only [moment, mu]
          rw [hbase z.1 hzC]
        _ = 1 := hmu_root z.2 hzD
    · obtain ⟨hzD, hzC⟩ := Finset.mem_product.mp hz
      calc
        moment z.1 z.2 = mu z.1 := by
          dsimp only [moment, mu]
          rw [hbase z.2 hzC]
        _ = 1 := hmu_root z.1 hzD
  have hPsum : ∑ z ∈ P, moment z.1 z.2 = 24 := by
    calc
      ∑ z ∈ P, moment z.1 z.2 = ∑ _z ∈ P, (1 : ℝ) := by
        apply Finset.sum_congr rfl
        exact hPterm
      _ = 24 := by simp [hPcard]
  let A : Finset (ZMod 7) := {r, -s}
  let B : Finset (ZMod 7) := {s, -r}
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at hxA
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at hxB
    rcases hxA with hxA | hxA <;> rcases hxB with hxB | hxB
    · exact hrs (hxA.symm.trans hxB)
    · exact hrneg (hxA.symm.trans hxB)
    · exact hsneg (hxA.symm.trans hxB).symm
    · exact hnrns (hxA.symm.trans hxB).symm
  have hAsub : A ⊆ D := by
    intro x hx
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [hD]
  have hBsub : B ⊆ D := by
    intro x hx
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [hD]
  let Q : Finset (ZMod 7 × ZMod 7) := A.product B ∪ B.product A
  have hQcard : Q.card = 8 := by
    have h := Cassels.card_cross_pairs A B hAB
    have hAcard : A.card = 2 := by simp [A, hrns]
    have hsnr : s ≠ -r := Ne.symm hnrs
    have hBcard : B.card = 2 := by simp [B, hsnr]
    simpa only [Q, hAcard, hBcard] using h
  have hPQ : Disjoint P Q := by
    rw [Finset.disjoint_left]
    intro z hzP hzQ
    have hzQD : z.1 ∈ D ∧ z.2 ∈ D := by
      rcases Finset.mem_union.mp hzQ with hz | hz
      · obtain ⟨hzA, hzB⟩ := Finset.mem_product.mp hz
        exact ⟨hAsub hzA, hBsub hzB⟩
      · obtain ⟨hzB, hzA⟩ := Finset.mem_product.mp hz
        exact ⟨hBsub hzB, hAsub hzA⟩
    rcases Finset.mem_union.mp hzP with hz | hz
    · obtain ⟨hzC, -⟩ := Finset.mem_product.mp hz
      exact (Finset.disjoint_left.mp hCD hzC hzQD.1).elim
    · obtain ⟨-, hzC⟩ := Finset.mem_product.mp hz
      exact (Finset.disjoint_left.mp hCD hzC hzQD.2).elim
  have hcoeff_cross : coeff r = coeff (-s) :=
    sub_left_injective hcross
  have hcoeff_cross' : coeff (-r) = coeff s :=
    sub_left_injective hcross'
  have hABmoment (x : ZMod 7) (hx : x ∈ A)
      (y : ZMod 7) (hy : y ∈ B) :
      moment x y = moment r s := by
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · rfl
    · dsimp only [moment]
      rw [hcoeff_cross']
    · dsimp only [moment]
      rw [← hcoeff_cross]
    · dsimp only [moment]
      rw [← hcoeff_cross, hcoeff_cross']
  have hQterm (z : ZMod 7 × ZMod 7) (hz : z ∈ Q) :
      moment z.1 z.2 = moment r s := by
    rcases Finset.mem_union.mp hz with hz | hz
    · obtain ⟨hzA, hzB⟩ := Finset.mem_product.mp hz
      exact hABmoment z.1 hzA z.2 hzB
    · obtain ⟨hzB, hzA⟩ := Finset.mem_product.mp hz
      rw [hsymm]
      exact hABmoment z.2 hzA z.1 hzB
  have hQsum : ∑ z ∈ Q, moment z.1 z.2 = 8 * moment r s := by
    calc
      ∑ z ∈ Q, moment z.1 z.2 =
          ∑ _z ∈ Q, moment r s := by
            apply Finset.sum_congr rfl
            exact hQterm
      _ = 8 * moment r s := by simp [hQcard]
  have hPQtotal :
      (∑ z ∈ P, moment z.1 z.2) +
          ∑ z ∈ Q, moment z.1 z.2 ≤
        ∑ x : ZMod 7, ∑ y : ZMod 7, moment x y := by
    rw [← Finset.sum_union hPQ]
    exact sum_subset_pairwise moment (P ∪ Q) hnonneg
  have hrs_moment_lt : moment r s < (21 : ℝ) / 8 := by
    rw [hPsum, hQsum] at hPQtotal
    nlinarith [htotal_lt]
  have huv : diff r = diff s := by
    by_contra huv
    have hcoeff_ne : coeff r ≠ coeff s := by
      intro h
      apply huv
      dsimp only [diff]
      rw [h]
    have hmom_lower : 1 ≤ moment r s :=
      OrbitMoments.one_le_absolute_second_moment
        ((Cassels.squarefreeCoeff_isIntegral (K := K) 7 m f r).sub
          (Cassels.squarefreeCoeff_isIntegral (K := K) 7 m f s))
        (sub_ne_zero.mpr hcoeff_ne) ι
    have hδint : IsIntegral ℤ (diff r - diff s) := by
      dsimp [diff, coeff]
      exact ((Cassels.squarefreeCoeff_isIntegral (K := K) 7 m f r).sub
        (Cassels.squarefreeCoeff_isIntegral (K := K) 7 m f 0)).sub
          ((Cassels.squarefreeCoeff_isIntegral (K := K) 7 m f s).sub
            (Cassels.squarefreeCoeff_isIntegral (K := K) 7 m f 0))
    by_cases hmom_lt : moment r s < (3 : ℝ) / 2
    · have hδroot : IsOfFinOrder (diff r - diff s) := by
        apply Cassels.isOfFinOrder_of_absolute_moment_lt_three_halves
          (7 * m) hδint (sub_ne_zero.mpr huv) ι
        simpa only [moment, diff, coeff, G, map_sub,
          sub_sub_sub_cancel_right] using hmom_lt
      let z : ℂ := ι (diff r)
      have hz : Complex.normSq z = 1 := by
        rw [Complex.normSq_eq_norm_sq]
        obtain ⟨k, hk, hpow⟩ :=
          isOfFinOrder_iff_pow_eq_one.mp (hroot r (by simp [hD]))
        have hmap : z ^ k = 1 := by
          dsimp only [z]
          rw [← map_pow, hpow, map_one]
        rw [Complex.norm_eq_one_of_pow_eq_one hmap hk.ne']
        norm_num
      have hstar :
          star z = ι (diff s) := by
        have h :=
          Cassels.star_embedding_squarefreeCoeff_sub_eq_neg_of_real
            7 m hpm f hβ hβ_real ι r 0
        have h' : star (ι (diff r)) = ι (diff (-r)) := by
          simpa only [diff, coeff, neg_zero] using h
        rw [hcross'] at h'
        simpa only [z] using h'
      have hδnorm : Complex.normSq (z - star z) = 1 := by
        have hfin : IsOfFinOrder (ι (diff r - diff s)) :=
          Cassels.isOfFinOrder_map_of_injective ι.toMonoidHom hδroot
        have hpow_norm : ‖ι (diff r - diff s)‖ = 1 := by
          obtain ⟨k, hk, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
          exact Complex.norm_eq_one_of_pow_eq_one hpow hk.ne'
        have hmap : ι (diff r - diff s) = z - star z := by
          rw [map_sub, hstar]
        rw [← hmap, Complex.normSq_eq_norm_sq, hpow_norm]
        norm_num
      have hprod : z * star z = 1 :=
        PhaseFour.mul_star_eq_one_of_normSq_eq_one hz
      have hδstar : star (z - star z) = -(z - star z) := by
        rw [star_sub, star_star]
        ring
      have hδsq : (z - star z) ^ 2 = -1 := by
        have hnormC :
            star (z - star z) * (z - star z) = (1 : ℂ) := by
          calc
            star (z - star z) * (z - star z) =
                ((Complex.normSq (z - star z) : ℝ) : ℂ) :=
              Complex.normSq_eq_conj_mul_self.symm
            _ = 1 := by rw [hδnorm]; norm_num
        rw [hδstar] at hnormC
        linear_combination -hnormC
      have htrace : (z + star z) ^ 2 = 3 := by
        calc
          (z + star z) ^ 2 =
              (z - star z) ^ 2 + 4 * (z * star z) := by ring
          _ = (-1 : ℂ) + 4 * 1 := by rw [hδsq, hprod]
          _ = 3 := by norm_num
      apply SevenPhase.no_three_frequency_bounds_of_trace_sq_three
        (Cassels.phaseRoot_isPrimitive 7 m ι) r z hz hr0 htrace
      intro q hq
      have hp := hphase ι q hq
      rw [← hstar] at hp
      simpa only [z] using hp
    · have hmom_heavy : (3 : ℝ) / 2 ≤ moment r s :=
        le_of_not_gt hmom_lt
      let n : ℝ := Fintype.card G
      have hnpos : 0 < n := by
        dsimp only [n]
        positivity
      let normδ : G → ℝ := fun g =>
        ‖ι (g (coeff r - coeff s))‖ ^ 2
      have hsum_normδ :
          ∑ g : G, normδ g = moment r s * n := by
        have hdiv :
            (∑ g : G, normδ g) / n = moment r s := by
          dsimp only [moment, normδ, n]
          rw [div_eq_inv_mul]
        exact (div_eq_iff hnpos.ne').mp hdiv
      let z : G → ℂ := fun g => ι (g (diff r))
      let y : G → ℝ := fun g => (z g + star (z g)).re ^ 2
      have hz (g : G) : Complex.normSq (z g) = 1 := by
        rw [Complex.normSq_eq_norm_sq]
        obtain ⟨k, hk, hpow⟩ :=
          isOfFinOrder_iff_pow_eq_one.mp (hroot r (by simp [hD]))
        have hmap : (z g) ^ k = 1 := by
          dsimp only [z]
          rw [← map_pow, ← map_pow, hpow, map_one, map_one]
        rw [Complex.norm_eq_one_of_pow_eq_one hmap hk.ne']
        norm_num
      have hstar (g : G) :
          star (z g) = ι (g (diff s)) := by
        have h :=
          Cassels.star_embedding_squarefreeCoeff_sub_eq_neg_of_real
            7 m hpm f hβ hβ_real (ι.comp g.toRingHom) r 0
        have h' : star (ι (g (diff r))) = ι (g (diff (-r))) := by
          simpa [diff, coeff] using h
        rw [hcross'] at h'
        simpa only [z] using h'
      have hy_norm (g : G) :
          y g + normδ g = 4 := by
        let zg : ℂ := z g
        let tg : ℝ := (zg + star zg).re
        have ht_real : zg + star zg = (tg : ℂ) := by
          have hself : star (zg + star zg) = zg + star zg := by
            rw [star_add, star_star]
            ring
          exact (Complex.conj_eq_iff_re.mp hself).symm
        have hδmap :
            ι (g (coeff r - coeff s)) = zg - star zg := by
          have heq : coeff r - coeff s = diff r - diff s := by
            dsimp only [diff]
            ring
          dsimp only [zg, z]
          rw [heq, map_sub, map_sub, hstar g]
        have hδstar : star (zg - star zg) = -(zg - star zg) := by
          rw [star_sub, star_star]
          ring
        have hnormC :
            ((Complex.normSq (zg - star zg) : ℝ) : ℂ) =
              -(zg - star zg) ^ 2 := by
          calc
            ((Complex.normSq (zg - star zg) : ℝ) : ℂ) =
                star (zg - star zg) * (zg - star zg) :=
              Complex.normSq_eq_conj_mul_self
            _ = -(zg - star zg) ^ 2 := by rw [hδstar]; ring
        have hprod : zg * star zg = 1 :=
          PhaseFour.mul_star_eq_one_of_normSq_eq_one (hz g)
        have hsumC :
            ((Complex.normSq (zg - star zg) + tg ^ 2 : ℝ) : ℂ) = 4 := by
          push_cast
          rw [hnormC, ← ht_real]
          calc
            -(zg - star zg) ^ 2 + (zg + star zg) ^ 2 =
                4 * (zg * star zg) := by ring
            _ = 4 := by rw [hprod]; ring
        have hsumR :
            Complex.normSq (zg - star zg) + tg ^ 2 = 4 := by
          exact_mod_cast hsumC
        change tg ^ 2 + ‖ι (g (coeff r - coeff s))‖ ^ 2 = 4
        rw [hδmap, ← Complex.normSq_eq_norm_sq]
        linarith only [hsumR]
      have hsum_y :
          ∑ g : G, y g = (4 - moment r s) * n := by
        calc
          ∑ g : G, y g = ∑ g : G, (4 - normδ g) := by
            apply Finset.sum_congr rfl
            intro g _
            linarith [hy_norm g]
          _ = 4 * n - ∑ g : G, normδ g := by
            simp only [Finset.sum_sub_distrib, Finset.sum_const,
              Finset.card_univ, nsmul_eq_mul]
            dsimp only [n]
            ring
          _ = (4 - moment r s) * n := by
            rw [hsum_normδ]
            ring
      have hsum_y_sq :
          (4 - moment r s) ^ 2 * n ≤
            ∑ g : G, y g ^ 2 := by
        have hcs :
            (∑ g : G, y g) ^ 2 ≤
              (Fintype.card G : ℝ) * ∑ g : G, y g ^ 2 := by
          simpa using
            (sq_sum_le_card_mul_sum_sq
              (s := (Finset.univ : Finset G)) (f := y))
        rw [hsum_y] at hcs
        change ((4 - moment r s) * n) ^ 2 ≤
          n * ∑ g : G, y g ^ 2 at hcs
        have hscaled :
            n * ((4 - moment r s) ^ 2 * n) ≤
              n * ∑ g : G, y g ^ 2 := by
          nlinarith
        exact le_of_mul_le_mul_left hscaled hnpos
      have hagg (g : G) :
          308 + 12 * y g ^ 2 - 112 * y g ≤
            ((76 : ℝ) / 33) ^ 2 * (28 - 4 * y g) := by
        have hp : ∀ q : ZMod 7, q ≠ 0 →
            ‖PhaseFour.pair
                (Cassels.phaseRoot_isPrimitive 7 m
                  (ι.comp g.toRingHom))
                r (z g) q +
              PhaseFour.pair
                (Cassels.phaseRoot_isPrimitive 7 m
                  (ι.comp g.toRingHom))
                (r + r + r) (star (z g)) q‖ <
              (76 : ℝ) / 33 := by
          intro q hq
          have hp := hphase (ι.comp g.toRingHom) q hq
          have hp' :
              ‖PhaseFour.pair
                  (Cassels.phaseRoot_isPrimitive 7 m
                    (ι.comp g.toRingHom))
                  r (z g) q +
                PhaseFour.pair
                  (Cassels.phaseRoot_isPrimitive 7 m
                    (ι.comp g.toRingHom))
                  s (ι (g (diff s))) q‖ <
                (76 : ℝ) / 33 := by
            simpa [z] using hp
          rw [← hstar g] at hp'
          simpa only [hs] using hp'
        have h :=
          SevenPhase.aggregate_bound_of_three_frequency_bounds_star
            (Cassels.phaseRoot_isPrimitive 7 m
              (ι.comp g.toRingHom))
            r (z g) (hz g) hr0 hp
        dsimp only [y]
        convert h using 1
        all_goals ring
      have hagg_sum :
          ∑ g : G, (308 + 12 * y g ^ 2 - 112 * y g) ≤
            ∑ g : G,
              ((76 : ℝ) / 33) ^ 2 * (28 - 4 * y g) :=
        Finset.sum_le_sum fun g _ => hagg g
      have hlower :
          (308 + 12 * (4 - moment r s) ^ 2 -
              112 * (4 - moment r s)) * n ≤
            ∑ g : G, (308 + 12 * y g ^ 2 - 112 * y g) := by
        have hexpand :
            (∑ g : G, (308 + 12 * y g ^ 2 - 112 * y g)) =
              308 * n + 12 * (∑ g : G, y g ^ 2) -
                112 * (∑ g : G, y g) := by
          simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib,
            Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          simp_rw [← Finset.mul_sum]
          dsimp only [n]
          ring
        rw [hexpand, hsum_y]
        nlinarith [hsum_y_sq]
      have hright :
          (∑ g : G,
              ((76 : ℝ) / 33) ^ 2 * (28 - 4 * y g)) =
            ((76 : ℝ) / 33) ^ 2 *
              (12 + 4 * moment r s) * n := by
        rw [← Finset.mul_sum]
        simp only [Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul]
        simp_rw [← Finset.mul_sum]
        rw [hsum_y]
        dsimp only [n]
        ring
      rw [hright] at hagg_sum
      have hscaled :
          n * (308 + 12 * (4 - moment r s) ^ 2 -
              112 * (4 - moment r s)) ≤
            n * (((76 : ℝ) / 33) ^ 2 *
              (12 + 4 * moment r s)) := by
        nlinarith [hlower, hagg_sum]
      have hcoeff :
          308 + 12 * (4 - moment r s) ^ 2 -
              112 * (4 - moment r s) ≤
            ((76 : ℝ) / 33) ^ 2 *
              (12 + 4 * moment r s) :=
        le_of_mul_le_mul_left hscaled hnpos
      norm_num at hcoeff
      nlinarith [sq_nonneg (moment r s - (3 : ℝ) / 2)]
  refine ⟨r, ?_, ?_⟩
  · have hrD : r ∈ D := by simp [hD]
    simpa only [D] using hrD
  · intro x hx
    have hxD : x ∈ D := by simpa only [D] using hx
    rw [hD] at hxD
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxD
    rcases hxD with rfl | rfl | rfl | rfl
    · rfl
    · simpa only [diff, coeff] using hcross'.trans huv.symm
    · simpa only [diff, coeff] using huv.symm
    · simpa only [diff, coeff] using hcross.symm

end Submission.SmallSeven
