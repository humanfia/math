import Submission.ExceptionalThirteen

namespace Submission.SquarefreeThirteen

open NumberField
open scoped ZMod

def zeroParityCheckThirteen (S : Finset (ZMod 13)) : Bool :=
  !PeriodEnergy.negationStableBoolThirteen S ||
    !(decide (S.card = 6)) || decide ((0 : ZMod 13) ∉ S)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem zeroParityCertificateThirteen :
    PeriodEnergy.candidateSetsThirteen.all zeroParityCheckThirteen = true := by
  decide

lemma zero_not_mem_of_negationStable_card_six
    (S : Finset (ZMod 13)) (hneg : PeriodEnergy.NegationStable S)
    (hcard : S.card = 6) : (0 : ZMod 13) ∉ S := by
  have hchecked : zeroParityCheckThirteen S = true :=
    PeriodEnergy.List.mem_of_all_eq_true zeroParityCertificateThirteen
      (PeriodEnergy.mem_candidateSetsThirteen S hneg)
  have hneg_bool : PeriodEnergy.negationStableBoolThirteen S = true := by
    apply PeriodEnergy.List.all_eq_true_of_forall
    intro r _
    simp only [decide_eq_true_eq]
    exact hneg r
  simp [zeroParityCheckThirteen, hneg_bool, hcard] at hchecked
  exact hchecked

lemma partition_pair_count_lt_ninety_six
    {K : Type*} [Field K]
    (coeff : ZMod 13 → K) (moment : ZMod 13 → ZMod 13 → ℝ)
    (D B : Finset (ZMod 13)) (hBD : B ⊆ D)
    (hcross : ∀ x ∈ (Finset.univ \ D : Finset (ZMod 13)),
      ∀ y ∈ D, coeff x ≠ coeff y)
    (hpart : ∀ x ∈ B, ∀ y ∈ D \ B, coeff x ≠ coeff y)
    (heach : ∀ r s : ZMod 13, coeff r ≠ coeff s → 1 ≤ moment r s)
    (hnonneg : ∀ r s : ZMod 13, 0 ≤ moment r s)
    (htotal : (∑ r : ZMod 13, ∑ s : ZMod 13, moment r s) < 96) :
    2 * (13 - D.card) * D.card +
        2 * B.card * (D.card - B.card) < 96 := by
  classical
  let C : Finset (ZMod 13) := Finset.univ \ D
  let R : Finset (ZMod 13) := D \ B
  let P : Finset (ZMod 13 × ZMod 13) := C.product D ∪ D.product C
  let Q : Finset (ZMod 13 × ZMod 13) := B.product R ∪ R.product B
  let U : Finset (ZMod 13 × ZMod 13) := P ∪ Q
  have hCD : Disjoint C D := Finset.sdiff_disjoint
  have hBR : Disjoint B R := Finset.disjoint_sdiff
  have hCcard : C.card = 13 - D.card := by
    dsimp [C]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ D),
      Finset.card_univ, ZMod.card]
  have hRcard : R.card = D.card - B.card := by
    dsimp [R]
    rw [Finset.card_sdiff_of_subset hBD]
  have hPcard : P.card = 2 * C.card * D.card := by
    exact Cassels.card_cross_pairs C D hCD
  have hQcard : Q.card = 2 * B.card * R.card := by
    exact Cassels.card_cross_pairs B R hBR
  have hUD : Disjoint P Q := by
    rw [Finset.disjoint_left]
    intro z hzP hzQ
    rcases Finset.mem_union.mp hzP with hzP | hzP <;>
      rcases Finset.mem_union.mp hzQ with hzQ | hzQ
    · obtain ⟨hzC, -⟩ := Finset.mem_product.mp hzP
      obtain ⟨hzB, -⟩ := Finset.mem_product.mp hzQ
      exact (Finset.disjoint_left.mp hCD hzC (hBD hzB)).elim
    · obtain ⟨hzC, -⟩ := Finset.mem_product.mp hzP
      obtain ⟨hzR, -⟩ := Finset.mem_product.mp hzQ
      exact (Finset.disjoint_left.mp hCD hzC
        (Finset.mem_sdiff.mp hzR).1).elim
    · obtain ⟨-, hzC⟩ := Finset.mem_product.mp hzP
      obtain ⟨-, hzR⟩ := Finset.mem_product.mp hzQ
      exact (Finset.disjoint_left.mp hCD hzC
        (Finset.mem_sdiff.mp hzR).1).elim
    · obtain ⟨-, hzC⟩ := Finset.mem_product.mp hzP
      obtain ⟨-, hzB⟩ := Finset.mem_product.mp hzQ
      exact (Finset.disjoint_left.mp hCD hzC (hBD hzB)).elim
  have hUcard : U.card = 2 * (13 - D.card) * D.card +
      2 * B.card * (D.card - B.card) := by
    dsimp [U]
    rw [Finset.card_union_of_disjoint hUD, hPcard, hQcard, hCcard, hRcard]
  have hUdiff (z : ZMod 13 × ZMod 13) (hz : z ∈ U) :
      coeff z.1 ≠ coeff z.2 := by
    rcases Finset.mem_union.mp hz with hzP | hzQ
    · rcases Finset.mem_union.mp hzP with hz | hz
      · obtain ⟨hzC, hzD⟩ := Finset.mem_product.mp hz
        exact hcross z.1 hzC z.2 hzD
      · obtain ⟨hzD, hzC⟩ := Finset.mem_product.mp hz
        exact (hcross z.2 hzC z.1 hzD).symm
    · rcases Finset.mem_union.mp hzQ with hz | hz
      · obtain ⟨hzB, hzR⟩ := Finset.mem_product.mp hz
        exact hpart z.1 hzB z.2 hzR
      · obtain ⟨hzR, hzB⟩ := Finset.mem_product.mp hz
        exact (hpart z.2 hzB z.1 hzR).symm
  have hlower : (U.card : ℝ) ≤
      ∑ r : ZMod 13, ∑ s : ZMod 13, moment r s := by
    simpa using Cassels.sum_pairwise_lower_of_subset moment U 1
      (fun z hz => heach z.1 z.2 (hUdiff z hz)) hnonneg
  rw [hUcard] at hlower
  exact_mod_cast hlower.trans_lt htotal

theorem no_five_images_of_squarefree_support_card_six_or_seven
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K] [DecidableEq K]
    (m : ℕ) [NeZero m] [Fact (Nat.Prime 13)]
    [IsCyclotomicExtension {13 * m} ℚ K]
    (hpm : Nat.Coprime 13 m) {β : K} (f : Polynomial ℤ)
    (hβ : ∑ r ∈ Finset.range 13,
        IsCyclotomicExtension.zeta (13 * m) ℚ K ^ r *
          (CyclotomicRepresentation.residuePart 13 r f).eval₂ (algebraMap ℤ K)
            (IsCyclotomicExtension.zeta (13 * m) ℚ K ^ 13) = β)
    (hβ_real : β ∈ NumberField.maximalRealSubfield K)
    (hβ_bounds : 2 < house β ∧ house β < (76 : ℝ) / 33)
    (ι : K →+* ℂ)
    (hM : (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
      ∑ g : K ≃ₐ[ℚ] K, ‖ι (g β)‖ ^ 2 < 4)
    (r₀ : ZMod 13) (D : Finset (ZMod 13))
    (hDdef : D = Finset.univ.filter fun r =>
      Cassels.squarefreeCoeff (K := K) 13 m f r ≠
        Cassels.squarefreeCoeff (K := K) 13 m f r₀)
    (hDcard : D.card = 6 ∨ D.card = 7)
    (hneg : ∀ r s : ZMod 13,
      Cassels.squarefreeCoeff (K := K) 13 m f (-r) =
          Cassels.squarefreeCoeff (K := K) 13 m f (-s) ↔
        Cassels.squarefreeCoeff (K := K) 13 m f r =
          Cassels.squarefreeCoeff (K := K) 13 m f s)
    (hformula : β = ∑ r ∈ D,
      Cassels.squarefreeWeight (K := K) 13 m r *
        (Cassels.squarefreeCoeff (K := K) 13 m f r -
          Cassels.squarefreeCoeff (K := K) 13 m f r₀))
    (g a b c : K ≃ₐ[ℚ] K)
    (hg_ne : g β ≠ β) (ha_ne : a β ≠ β) (hag_ne : a β ≠ g β)
    (hb_ne : b β ≠ β) (hbg_ne : b β ≠ g β) (hba_ne : b β ≠ a β)
    (hc_ne : c β ≠ β) (hcg_ne : c β ≠ g β)
    (hca_ne : c β ≠ a β) (hcb_ne : c β ≠ b β) : False := by
  classical
  letI : NeZero 13 := ⟨by norm_num⟩
  letI : IsGalois ℚ K := IsCyclotomicExtension.isGalois {13 * m} ℚ K
  let G := K ≃ₐ[ℚ] K
  let coeff : ZMod 13 → K := Cassels.squarefreeCoeff (K := K) 13 m f
  let moment : ZMod 13 → ZMod 13 → ℝ := fun r s =>
    (Fintype.card G : ℝ)⁻¹ *
      ∑ u : G, ‖ι (u (coeff r - coeff s))‖ ^ 2
  let M : ℝ := (Fintype.card G : ℝ)⁻¹ * ∑ u : G, ‖ι (u β)‖ ^ 2
  have htotal : 2 * ((13 : ℝ) - 1) * M =
      ∑ r : ZMod 13, ∑ s : ZMod 13, moment r s := by
    dsimp only [G, coeff, moment, M]
    convert Cassels.squarefree_absolute_moment_pairwise 13 m hpm f hβ ι using 1
    all_goals norm_num
  have htotal_lt :
      (∑ r : ZMod 13, ∑ s : ZMod 13, moment r s) < 96 := by
    rw [← htotal]
    change M < 4 at hM
    norm_num
    linarith
  have heach (r s : ZMod 13) (hrs : coeff r ≠ coeff s) :
      1 ≤ moment r s := by
    exact OrbitMoments.one_le_absolute_second_moment
      ((Cassels.squarefreeCoeff_isIntegral (K := K) 13 m f r).sub
        (Cassels.squarefreeCoeff_isIntegral (K := K) 13 m f s))
      (sub_ne_zero.mpr hrs) ι
  have hnonneg (r s : ZMod 13) : 0 ≤ moment r s := by
    dsimp [moment]
    positivity
  have hsymm (r s : ZMod 13) : moment r s = moment s r := by
    dsimp [moment]
    congr 1
    apply Finset.sum_congr rfl
    intro u _
    rw [show coeff r - coeff s = -(coeff s - coeff r) by ring]
    rw [map_neg, map_neg, norm_neg]
  let C : Finset (ZMod 13) := Finset.univ \ D
  have hCD : Disjoint C D := Finset.sdiff_disjoint
  have hCcard : C.card = 13 - D.card := by
    dsimp [C]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ D),
      Finset.card_univ, ZMod.card]
  have hbase (r : ZMod 13) (hr : r ∈ C) : coeff r = coeff r₀ := by
    have hrD : r ∉ D := (Finset.mem_sdiff.mp hr).2
    rw [hDdef] at hrD
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, not_ne_iff] using hrD
  have hsupport (r : ZMod 13) (hr : r ∈ D) : coeff r ≠ coeff r₀ := by
    rw [hDdef] at hr
    exact (Finset.mem_filter.mp hr).2
  have hcross : ∀ x ∈ C, ∀ y ∈ D, coeff x ≠ coeff y := by
    intro x hx y hy hxy
    exact (hsupport y hy) (hxy.symm.trans (hbase x hx))
  let N : Finset (ZMod 13) := PeriodEnergy.dilate (-1) C
  have hNcard : N.card = C.card := by
    exact PeriodOrbit.dilate_card_eq (-1 : ZMod 13) (by norm_num) C
  have hNmem (r : ZMod 13) : r ∈ N ↔ coeff r = coeff (-r₀) := by
    constructor
    · intro hr
      obtain ⟨s, hsC, hsr⟩ := Finset.mem_image.mp hr
      have hrs : r = -s := by simpa using hsr.symm
      rw [hrs]
      exact (hneg s r₀).mpr (hbase s hsC)
    · intro hr
      apply Finset.mem_image.mpr
      refine ⟨-r, ?_, by simp⟩
      apply Finset.mem_sdiff.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      intro hnrD
      have hne := hsupport (-r) hnrD
      apply hne
      simpa using (hneg r (-r₀)).mpr hr
  have hbase_neg : coeff (-r₀) = coeff r₀ := by
    rcases hDcard with hcard6 | hcard7
    · have hCseven : C.card = 7 := by omega
      have hNseven : N.card = 7 := by omega
      have hinter : (C ∩ N).Nonempty :=
        Finset.inter_nonempty_of_card_lt_card_add_card
          (Finset.subset_univ C) (Finset.subset_univ N) (by
            rw [Finset.card_univ, ZMod.card, hCseven, hNseven]
            omega)
      obtain ⟨x, hxinter⟩ := hinter
      obtain ⟨hxC, hxN⟩ := Finset.mem_inter.mp hxinter
      exact ((hNmem x).mp hxN).symm.trans (hbase x hxC)
    · have hCsix : C.card = 6 := by omega
      have hNsix : N.card = 6 := by omega
      by_contra hne
      have hCN : Disjoint C N := by
        rw [Finset.disjoint_left]
        intro x hxC hxN
        exact hne ((hNmem x).mp hxN |>.symm.trans (hbase x hxC))
      have hND : N ⊆ D := by
        intro x hxN
        by_contra hxD
        have hxC : x ∈ C := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxD⟩
        exact (Finset.disjoint_left.mp hCN hxC hxN).elim
      have hpart : ∀ x ∈ N, ∀ y ∈ D \ N, coeff x ≠ coeff y := by
        intro x hxN y hyR hxy
        have hyN : y ∈ N :=
          (hNmem y).mpr (hxy.symm.trans ((hNmem x).mp hxN))
        exact (Finset.mem_sdiff.mp hyR).2 hyN
      have hbound := partition_pair_count_lt_ninety_six
        coeff moment D N hND (by simpa only [C] using hcross) hpart
        heach hnonneg htotal_lt
      rw [hcard7, hNsix] at hbound
      norm_num at hbound
  have hDneg : PeriodEnergy.NegationStable D := by
    intro r
    rw [hDdef]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have heq : coeff (-r) = coeff (-r₀) ↔ coeff r = coeff r₀ := by
      simpa only [coeff] using hneg r r₀
    rw [hbase_neg] at heq
    exact not_congr heq
  have hclass_bound (x : ZMod 13) (hxD : x ∈ D) :
      let B := D.filter fun r => coeff r = coeff x
      2 * (13 - D.card) * D.card +
          2 * B.card * (D.card - B.card) < 96 := by
    let B := D.filter fun r => coeff r = coeff x
    have hBD : B ⊆ D := Finset.filter_subset _ _
    have hpart : ∀ u ∈ B, ∀ v ∈ D \ B, coeff u ≠ coeff v := by
      intro u hu v hv huv
      have hueq : coeff u = coeff x := (Finset.mem_filter.mp hu).2
      have hvnot : v ∉ B := (Finset.mem_sdiff.mp hv).2
      apply hvnot
      apply Finset.mem_filter.mpr
      exact ⟨(Finset.mem_sdiff.mp hv).1, huv.symm.trans hueq⟩
    exact partition_pair_count_lt_ninety_six coeff moment D B hBD
      (by simpa only [C] using hcross) hpart heach hnonneg htotal_lt
  have hD_nonempty : D.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hD
    rcases hDcard with hDcard | hDcard <;> simp [hD] at hDcard
  obtain ⟨x, hxD⟩ := hD_nonempty
  have huniform (r : ZMod 13) (hrD : r ∈ D) : coeff r = coeff x := by
    by_contra hrx
    rcases hDcard with hcard6 | hcard7
    · let Bx : Finset (ZMod 13) := D.filter fun t => coeff t = coeff x
      let Br : Finset (ZMod 13) := D.filter fun t => coeff t = coeff r
      have hxBx : x ∈ Bx := Finset.mem_filter.mpr ⟨hxD, rfl⟩
      have hrBr : r ∈ Br := Finset.mem_filter.mpr ⟨hrD, rfl⟩
      obtain ⟨z, hzD, hzsmall⟩ : ∃ z ∈ D,
          (D.filter fun t => coeff t = coeff z).card ≤ 3 := by
        by_cases hxsmall : Bx.card ≤ 3
        · exact ⟨x, hxD, by simpa only [Bx] using hxsmall⟩
        · refine ⟨r, hrD, ?_⟩
          have hBrsub : Br ⊆ D \ Bx := by
            intro t htBr
            apply Finset.mem_sdiff.mpr
            refine ⟨(Finset.mem_filter.mp htBr).1, ?_⟩
            intro htBx
            have htx : coeff t = coeff x := (Finset.mem_filter.mp htBx).2
            have htr : coeff t = coeff r := (Finset.mem_filter.mp htBr).2
            exact hrx (htr.symm.trans htx)
          have hcarddiff : (D \ Bx).card = D.card - Bx.card := by
            rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
          have hBrle : Br.card ≤ (D \ Bx).card := Finset.card_le_card hBrsub
          rw [hcarddiff, hcard6] at hBrle
          have : Br.card ≤ 2 := by omega
          have hBrthree : Br.card ≤ 3 := this.trans (by norm_num)
          simpa only [Br] using hBrthree
      let B : Finset (ZMod 13) := D.filter fun t => coeff t = coeff z
      have hzB : z ∈ B := Finset.mem_filter.mpr ⟨hzD, rfl⟩
      have hBpos : 0 < B.card := Finset.card_pos.mpr ⟨z, hzB⟩
      have hbound := hclass_bound z hzD
      dsimp only at hbound
      change 2 * (13 - D.card) * D.card +
        2 * B.card * (D.card - B.card) < 96 at hbound
      have hBsmall : B.card ≤ 3 := by simpa only [B] using hzsmall
      have hBcases : B.card = 1 ∨ B.card = 2 ∨ B.card = 3 := by omega
      have hBone : B.card = 1 := by
        rcases hBcases with hB | hB | hB
        · exact hB
        · rw [hcard6, hB] at hbound
          norm_num at hbound
        · rw [hcard6, hB] at hbound
          norm_num at hbound
      obtain ⟨w, hBsingleton'⟩ := Finset.card_eq_one.mp hBone
      have hwz : w = z := by
        rw [hBsingleton'] at hzB
        exact (Finset.mem_singleton.mp hzB).symm
      have hBsingleton : B = {z} := by simpa only [hwz] using hBsingleton'
      let BN : Finset (ZMod 13) := D.filter fun t => coeff t = coeff (-z)
      have hBN_eq : BN = PeriodEnergy.dilate (-1) B := by
        ext t
        constructor
        · intro ht
          have htD : t ∈ D := (Finset.mem_filter.mp ht).1
          have hteq : coeff t = coeff (-z) := (Finset.mem_filter.mp ht).2
          apply Finset.mem_image.mpr
          refine ⟨-t, ?_, by simp⟩
          apply Finset.mem_filter.mpr
          refine ⟨(hDneg t).mpr htD, ?_⟩
          simpa only [neg_neg] using (hneg t (-z)).mpr hteq
        · intro ht
          obtain ⟨s, hsB, hst⟩ := Finset.mem_image.mp ht
          have hts : t = -s := by simpa using hst.symm
          apply Finset.mem_filter.mpr
          refine ⟨?_, ?_⟩
          · rw [hts]
            exact (hDneg s).mpr (Finset.mem_filter.mp hsB).1
          · rw [hts]
            exact (hneg s z).mpr (Finset.mem_filter.mp hsB).2
      have hBNone : BN.card = 1 := by
        rw [hBN_eq, PeriodOrbit.dilate_card_eq (-1 : ZMod 13) (by norm_num), hBone]
      have hnegzBN : -z ∈ BN := Finset.mem_filter.mpr ⟨(hDneg z).mpr hzD, rfl⟩
      obtain ⟨w, hBNsingleton'⟩ := Finset.card_eq_one.mp hBNone
      have hwnegz : w = -z := by
        rw [hBNsingleton'] at hnegzBN
        exact (Finset.mem_singleton.mp hnegzBN).symm
      have hBNsingleton : BN = {-z} := by
        simpa only [hwnegz] using hBNsingleton'
      have hz0 : z ≠ 0 := by
        have hzero := zero_not_mem_of_negationStable_card_six D hDneg hcard6
        exact fun hz => hzero (hz ▸ hzD)
      have hzneg : z ≠ -z := by
        intro hz
        have hself : -z = z := hz.symm
        exact hz0 ((Cassels.zmod_neg_eq_self_iff_eq_zero_of_prime_ne_two
          (p := 13) (by norm_num) z).mp hself)
      let Btwo : Finset (ZMod 13) := {z, -z}
      have hBtwoSub : Btwo ⊆ D := by
        intro t ht
        simp only [Btwo, Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl
        · exact hzD
        · exact (hDneg z).mpr hzD
      have hBtwoCard : Btwo.card = 2 := by simp [Btwo, hzneg]
      have hparttwo : ∀ u ∈ Btwo, ∀ v ∈ D \ Btwo,
          coeff u ≠ coeff v := by
        intro u hu v hv huv
        have hvnot : v ∉ Btwo := (Finset.mem_sdiff.mp hv).2
        simp only [Btwo, Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl
        · have hvB : v ∈ B := by
            apply Finset.mem_filter.mpr
            exact ⟨(Finset.mem_sdiff.mp hv).1, huv.symm⟩
          rw [hBsingleton] at hvB
          apply hvnot
          simp only [Btwo, Finset.mem_insert, Finset.mem_singleton]
          exact Or.inl (Finset.mem_singleton.mp hvB)
        · have hvBN : v ∈ BN := by
            apply Finset.mem_filter.mpr
            exact ⟨(Finset.mem_sdiff.mp hv).1, huv.symm⟩
          rw [hBNsingleton] at hvBN
          apply hvnot
          simp only [Btwo, Finset.mem_insert, Finset.mem_singleton]
          exact Or.inr (Finset.mem_singleton.mp hvBN)
      have hcontr := partition_pair_count_lt_ninety_six coeff moment D Btwo
        hBtwoSub (by simpa only [C] using hcross) hparttwo
        heach hnonneg htotal_lt
      rw [hcard6, hBtwoCard] at hcontr
      norm_num at hcontr
    · let B : Finset (ZMod 13) := D.filter fun t => coeff t = coeff x
      have hxB : x ∈ B := Finset.mem_filter.mpr ⟨hxD, rfl⟩
      have hrnot : r ∉ B := by
        intro hrB
        exact hrx (Finset.mem_filter.mp hrB).2
      have hBpos : 0 < B.card := Finset.card_pos.mpr ⟨x, hxB⟩
      have hBlt : B.card < D.card := by
        apply Finset.card_lt_card
        exact Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.filter_subset _ _, fun h => hrnot (h.symm ▸ hrD)⟩
      have hbound := hclass_bound x hxD
      dsimp only at hbound
      change 2 * (13 - D.card) * D.card +
        2 * B.card * (D.card - B.card) < 96 at hbound
      have hBcases : B.card = 1 ∨ B.card = 2 ∨ B.card = 3 ∨
          B.card = 4 ∨ B.card = 5 ∨ B.card = 6 := by omega
      rcases hBcases with hB | hB | hB | hB | hB | hB <;>
        rw [hcard7, hB] at hbound <;> norm_num at hbound
  let d : K := coeff x - coeff r₀
  have hd_ne : d ≠ 0 := sub_ne_zero.mpr (hsupport x hxD)
  have hd_int : IsIntegral ℤ d :=
    (Cassels.squarefreeCoeff_isIntegral (K := K) 13 m f x).sub
      (Cassels.squarefreeCoeff_isIntegral (K := K) 13 m f r₀)
  let P : Finset (ZMod 13 × ZMod 13) := C.product D ∪ D.product C
  have hPcard : P.card = 84 := by
    rw [show P.card = 2 * C.card * D.card from Cassels.card_cross_pairs C D hCD,
      hCcard]
    rcases hDcard with hDcard | hDcard
    · simp only [hDcard]
    · simp only [hDcard]
  have hPmoment (z : ZMod 13 × ZMod 13) (hz : z ∈ P) :
      moment x r₀ ≤ moment z.1 z.2 := by
    rcases Finset.mem_union.mp hz with hz | hz
    · obtain ⟨hzC, hzD⟩ := Finset.mem_product.mp hz
      simpa only [moment, hbase z.1 hzC, huniform z.2 hzD] using
        (hsymm x r₀).le
    · obtain ⟨hzD, hzC⟩ := Finset.mem_product.mp hz
      simpa only [moment, huniform z.1 hzD, hbase z.2 hzC] using
        (le_refl (moment x r₀))
  have hscaled := Cassels.sum_pairwise_lower_of_subset moment P (moment x r₀)
    hPmoment hnonneg
  rw [hPcard] at hscaled
  norm_num at hscaled
  have hdmoment : moment x r₀ < (3 : ℝ) / 2 := by
    nlinarith [htotal_lt]
  have hdroot : IsOfFinOrder d := by
    apply Cassels.isOfFinOrder_of_absolute_moment_lt_three_halves (13 * m)
      hd_int hd_ne ι
    simpa only [d, moment, coeff, G] using hdmoment
  have hformd : β = ∑ r ∈ D,
      Cassels.squarefreeWeight (K := K) 13 m r * d := by
    rw [hformula]
    apply Finset.sum_congr rfl
    intro r hr
    rw [show Cassels.squarefreeCoeff (K := K) 13 m f r = coeff x by
      simpa only [coeff] using huniform r hr]
  exact ExceptionalThirteen.no_five_images_of_uniform_squarefree_thirteen
    (K := K) m hpm hβ_real hβ_bounds D hDneg (Or.inr hDcard) hdroot hformd
    g a b c hg_ne ha_ne hag_ne hb_ne hbg_ne hba_ne
    hc_ne hcg_ne hca_ne hcb_ne

end Submission.SquarefreeThirteen
