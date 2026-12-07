import Submission.SquarefreeEleven

namespace Submission.SquarefreeElevenFive

open NumberField
open scoped ZMod

set_option maxHeartbeats 4000000 in
theorem squarefree_support_card_five_is_uniform
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K] [DecidableEq K]
    (m : ℕ) [NeZero m] [Fact (Nat.Prime 11)]
    [IsCyclotomicExtension {11 * m} ℚ K]
    (hpm : Nat.Coprime 11 m) {β : K} (f : Polynomial ℤ)
    (hβ : ∑ r ∈ Finset.range 11,
        IsCyclotomicExtension.zeta (11 * m) ℚ K ^ r *
          (CyclotomicRepresentation.residuePart 11 r f).eval₂ (algebraMap ℤ K)
            (IsCyclotomicExtension.zeta (11 * m) ℚ K ^ 11) = β)
    (hβ_real : β ∈ NumberField.maximalRealSubfield K)
    (ι : K →+* ℂ)
    (hM : (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
      ∑ g : K ≃ₐ[ℚ] K, ‖ι (g β)‖ ^ 2 < (39 : ℝ) / 10)
    (r₀ : ZMod 11) (D : Finset (ZMod 11))
    (hDdef : D = Finset.univ.filter fun r =>
      Cassels.squarefreeCoeff (K := K) 11 m f r ≠
        Cassels.squarefreeCoeff (K := K) 11 m f r₀)
    (hDcard : D.card = 5)
    (hneg : ∀ r s : ZMod 11,
      Cassels.squarefreeCoeff (K := K) 11 m f (-r) =
          Cassels.squarefreeCoeff (K := K) 11 m f (-s) ↔
        Cassels.squarefreeCoeff (K := K) 11 m f r =
          Cassels.squarefreeCoeff (K := K) 11 m f s) :
    PeriodEnergy.NegationStable D ∧
      (∀ r ∈ D, ∀ s ∈ D,
        Cassels.squarefreeCoeff (K := K) 11 m f r =
          Cassels.squarefreeCoeff (K := K) 11 m f s) ∧
      ∀ r ∈ D, IsOfFinOrder
        (Cassels.squarefreeCoeff (K := K) 11 m f r -
          Cassels.squarefreeCoeff (K := K) 11 m f r₀) := by
  classical
  letI : NeZero 11 := ⟨by norm_num⟩
  letI : IsGalois ℚ K := IsCyclotomicExtension.isGalois {11 * m} ℚ K
  let G := K ≃ₐ[ℚ] K
  let coeff : ZMod 11 → K := Cassels.squarefreeCoeff (K := K) 11 m f
  let moment : ZMod 11 → ZMod 11 → ℝ := fun r s =>
    (Fintype.card G : ℝ)⁻¹ *
      ∑ u : G, ‖ι (u (coeff r - coeff s))‖ ^ 2
  let d : ZMod 11 → K := fun r => coeff r - coeff r₀
  let μ : ZMod 11 → ℝ := fun r => moment r r₀
  let Q : Finset (ZMod 11 × ZMod 11) :=
    (D.product D).filter fun z => coeff z.1 ≠ coeff z.2
  obtain ⟨hDneg, hzeroD, -, hbudget⟩ :=
    SquarefreeEleven.support_card_five_data
      m hpm f hβ hβ_real ι hM r₀ D hDdef hDcard hneg
  have hsupport (r : ZMod 11) (hr : r ∈ D) : coeff r ≠ coeff r₀ := by
    rw [hDdef] at hr
    simpa only [coeff] using (Finset.mem_filter.mp hr).2
  have heach (r s : ZMod 11) (hrs : coeff r ≠ coeff s) :
      1 ≤ moment r s := by
    exact OrbitMoments.one_le_absolute_second_moment
      ((Cassels.squarefreeCoeff_isIntegral (K := K) 11 m f r).sub
        (Cassels.squarefreeCoeff_isIntegral (K := K) 11 m f s))
      (sub_ne_zero.mpr hrs) ι
  have hnonneg (r s : ZMod 11) : 0 ≤ moment r s := by
    dsimp [moment]
    positivity
  have hsymm (r s : ZMod 11) : moment r s = moment s r := by
    dsimp [moment]
    congr 1
    apply Finset.sum_congr rfl
    intro u _
    rw [show coeff r - coeff s = -(coeff s - coeff r) by ring,
      map_neg, map_neg, norm_neg]
  have hr₀_not : r₀ ∉ D := by simp [hDdef]
  have hneg_r₀_not : -r₀ ∉ D := by
    intro hnr
    exact hr₀_not ((hDneg r₀).mp (by simpa using hnr))
  have hbase_neg : coeff (-r₀) = coeff r₀ := by
    by_contra hne
    apply hneg_r₀_not
    rw [hDdef]
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by simpa only [coeff] using hne⟩
  have hstar (u : G) (r : ZMod 11) :
      star (ι (u (d r))) = ι (u (d (-r))) := by
    have h := Cassels.star_embedding_squarefreeCoeff_sub_eq_neg_of_real
      11 m hpm f hβ hβ_real (ι.comp u.toRingHom) r r₀
    change star (ι (u (coeff r - coeff r₀))) =
      ι (u (coeff (-r) - coeff (-r₀))) at h
    rw [hbase_neg] at h
    simpa only [d] using h
  have hmoment_neg (r : ZMod 11) : moment 0 (-r) = moment 0 r := by
    have h := Cassels.squarefreeCoeff_sub_moment_neg_eq_of_real
      11 m hpm f hβ hβ_real ι 0 r
    simpa only [moment, coeff, G, neg_zero] using h
  have hnonzero_root (r : ZMod 11) (hrD : r ∈ D) (hrzero : r ≠ 0) :
      IsOfFinOrder (d r) := by
    simpa only [d, coeff] using
      SquarefreeEleven.nonzero_differences_isOfFinOrder
        m hpm f hβ hβ_real ι hM r₀ D hDdef hDcard hneg r hrD hrzero
  have hzero_root : IsOfFinOrder (d 0) := by
    simpa only [d, coeff] using
      SquarefreeEleven.zero_difference_isOfFinOrder
        m hpm f hβ hβ_real ι hM r₀ D hDdef hDcard hneg
  have hroot (r : ZMod 11) (hrD : r ∈ D) : IsOfFinOrder (d r) := by
    by_cases hrzero : r = 0
    · simpa only [hrzero] using hzero_root
    · exact hnonzero_root r hrD hrzero
  have hmu_eq_one (r : ZMod 11) (hrD : r ∈ D) : μ r = 1 := by
    simpa only [μ, moment, d, coeff, G] using
      SquarefreeThirteenFive.absolute_moment_eq_one_of_isOfFinOrder
        (hroot r hrD) ι
  have hmu_sum : ∑ r ∈ D, μ r = 5 := by
    calc
      ∑ r ∈ D, μ r = ∑ _r ∈ D, (1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro r hrD
        exact hmu_eq_one r hrD
      _ = 5 := by simp [hDcard]
  have hQbudget : ∑ z ∈ Q, moment z.1 z.2 < 18 := by
    change 12 * (∑ r ∈ D, μ r) +
      ∑ z ∈ Q, moment z.1 z.2 < 78 at hbudget
    rw [hmu_sum] at hbudget
    norm_num at hbudget
    linarith
  have hinternal_contra (U : Finset (ZMod 11 × ZMod 11))
      (hUsub : U ⊆ Q) (hUlower : 18 ≤ ∑ z ∈ U, moment z.1 z.2) : False := by
    have hUle : (∑ z ∈ U, moment z.1 z.2) ≤
        ∑ z ∈ Q, moment z.1 z.2 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hUsub
      intro z _ _
      exact hnonneg z.1 z.2
    linarith
  have hstar_zero : star (ι (d 0)) = ι (d 0) := by
    have h := hstar (1 : G) 0
    change star (ι ((1 : K ≃ₐ[ℚ] K) (d 0))) =
      ι ((1 : K ≃ₐ[ℚ] K) (d (-0))) at h
    simpa only [AlgEquiv.one_apply, neg_zero] using h
  have hroot_normSq (u : G) {v : K} (hv : IsOfFinOrder v) :
      Complex.normSq (ι (u v)) = 1 := by
    rw [Complex.normSq_eq_norm_sq]
    obtain ⟨k, hk, hvk⟩ := isOfFinOrder_iff_pow_eq_one.mp hv
    have hp : (ι (u v)) ^ k = 1 := by
      rw [← map_pow, ← map_pow, hvk, map_one, map_one]
    rw [Complex.norm_eq_one_of_pow_eq_one hp hk.ne']
    norm_num
  have hzero_uniform : ∀ r ∈ D, coeff r = coeff 0 := by
    by_contra hnotuniform
    push Not at hnotuniform
    obtain ⟨q, hqD, hqzero⟩ := hnotuniform
    let Z : Finset (ZMod 11) := D.filter fun r => coeff r = coeff 0
    have hzeroZ : (0 : ZMod 11) ∈ Z :=
      Finset.mem_filter.mpr ⟨hzeroD, rfl⟩
    have hZneg : PeriodEnergy.NegationStable Z := by
      intro x
      simp only [Z, Finset.mem_filter]
      constructor
      · rintro ⟨hxD, hxcoeff⟩
        refine ⟨(hDneg x).mp hxD, ?_⟩
        simpa only [coeff, neg_zero] using (hneg x 0).mp
          (by simpa only [coeff, neg_zero] using hxcoeff)
      · rintro ⟨hxD, hxcoeff⟩
        refine ⟨(hDneg x).mpr hxD, ?_⟩
        simpa only [coeff, neg_zero] using (hneg x 0).mpr
          (by simpa only [coeff] using hxcoeff)
    have hZsub : Z ⊆ D := Finset.filter_subset _ _
    have hqnotZ : q ∉ Z := by
      intro hqZ
      exact hqzero (Finset.mem_filter.mp hqZ).2
    have hZlt : Z.card < 5 := by
      rw [← hDcard]
      apply Finset.card_lt_card
      exact Finset.ssubset_iff_subset_ne.mpr
        ⟨hZsub, fun h => hqnotZ (h.symm ▸ hqD)⟩
    have hZpos : 0 < Z.card := Finset.card_pos.mpr ⟨0, hzeroZ⟩
    have hZcases : Z.card = 1 ∨ Z.card = 2 ∨ Z.card = 3 ∨ Z.card = 4 := by
      omega
    have hZodd : Z.card = 1 ∨ Z.card = 3 := by
      rcases hZcases with hZone | hZtwo | hZthree | hZfour
      · exact Or.inl hZone
      · obtain ⟨x, hxzero, hZform⟩ := Cassels.neg_stable_finset_card_two
          (p := 11) (by norm_num) Z hZneg hZtwo
        have hmem : (0 : ZMod 11) = x ∨ (0 : ZMod 11) = -x := by
          simpa [hZform] using hzeroZ
        rcases hmem with hx | hx
        · exact (hxzero hx.symm).elim
        · exact (hxzero (neg_eq_zero.mp hx.symm)).elim
      · exact Or.inr hZthree
      · let R : Finset (ZMod 11) := D \ Z
        have hRcard : R.card = 1 := by
          dsimp [R]
          rw [Finset.card_sdiff_of_subset hZsub, hDcard, hZfour]
        have hRneg : PeriodEnergy.NegationStable R := by
          intro x
          simp only [R, Finset.mem_sdiff]
          rw [hDneg x, hZneg x]
        have hRform := Cassels.neg_stable_finset_card_one
          (p := 11) (by norm_num) R hRneg hRcard
        have hzeroR : (0 : ZMod 11) ∈ R := by rw [hRform]; simp
        exact ((Finset.mem_sdiff.mp hzeroR).2 hzeroZ).elim
    rcases hZodd with hZone | hZthree
    · let R : Finset (ZMod 11) := D \ Z
      have hRcard : R.card = 4 := by
        dsimp [R]
        rw [Finset.card_sdiff_of_subset hZsub, hDcard, hZone]
      have hZR : Disjoint Z R := by
        dsimp [R]
        exact Finset.sdiff_disjoint.symm
      have hRneg : PeriodEnergy.NegationStable R := by
        intro x
        simp only [R, Finset.mem_sdiff]
        rw [hDneg x, hZneg x]
      have hqR : q ∈ R := Finset.mem_sdiff.mpr ⟨hqD, hqnotZ⟩
      have hqIndex : q ≠ 0 := by
        intro h
        subst q
        exact hqnotZ hzeroZ
      by_cases hRuniform : ∀ x ∈ R, coeff x = coeff q
      · have hnegqR : -q ∈ R := (hRneg q).mpr hqR
        have hcoeffneg : coeff (-q) = coeff q := hRuniform (-q) hnegqR
        have hdneg : d (-q) = d q := by simp only [d, hcoeffneg]
        have hstarq : star (ι (d q)) = ι (d q) := by
          have h := hstar (1 : G) q
          change star (ι ((1 : K ≃ₐ[ℚ] K) (d q))) =
            ι ((1 : K ≃ₐ[ℚ] K) (d (-q))) at h
          simpa only [AlgEquiv.one_apply, hdneg] using h
        have hdne : d 0 ≠ d q := by
          intro hd
          apply hqzero
          have h := congrArg (fun z : K => z + coeff r₀) hd
          dsimp [d] at h
          simpa only [sub_add_cancel] using h.symm
        have hmoment_four : moment 0 q = 4 := by
          have h := SquarefreeThirteenFive.absolute_moment_sub_eq_four_of_real_roots_ne
            ι hzero_root (hroot q hqD) hstar_zero hstarq hdne
          have hdiff : d 0 - d q = coeff 0 - coeff q := by
            dsimp [d]
            ring
          rw [hdiff] at h
          simpa only [moment, G] using h
        let U : Finset (ZMod 11 × ZMod 11) := Z.product R ∪ R.product Z
        have hUcard : U.card = 8 := by
          change (Z.product R ∪ R.product Z).card = 8
          rw [Cassels.card_cross_pairs Z R hZR, hZone, hRcard]
        have hUsub : U ⊆ Q := by
          intro w hw
          apply Finset.mem_filter.mpr
          rcases Finset.mem_union.mp hw with hw | hw
          · obtain ⟨hwZ, hwR⟩ := Finset.mem_product.mp hw
            have hwZeq := (Finset.mem_filter.mp hwZ).2
            have hwReq := hRuniform w.2 hwR
            exact ⟨Finset.mem_product.mpr
              ⟨hZsub hwZ, (Finset.mem_sdiff.mp hwR).1⟩,
              fun heq => hqzero (hwReq.symm.trans (heq.symm.trans hwZeq))⟩
          · obtain ⟨hwR, hwZ⟩ := Finset.mem_product.mp hw
            have hwReq := hRuniform w.1 hwR
            have hwZeq := (Finset.mem_filter.mp hwZ).2
            exact ⟨Finset.mem_product.mpr
              ⟨(Finset.mem_sdiff.mp hwR).1, hZsub hwZ⟩,
              fun heq => hqzero (hwReq.symm.trans (heq.trans hwZeq))⟩
        have hUterm (w : ZMod 11 × ZMod 11) (hw : w ∈ U) :
            moment w.1 w.2 = 4 := by
          rcases Finset.mem_union.mp hw with hw | hw
          · obtain ⟨hwZ, hwR⟩ := Finset.mem_product.mp hw
            have hwZeq := (Finset.mem_filter.mp hwZ).2
            have hwReq := hRuniform w.2 hwR
            simpa only [moment, hwZeq, hwReq] using hmoment_four
          · obtain ⟨hwR, hwZ⟩ := Finset.mem_product.mp hw
            have hwReq := hRuniform w.1 hwR
            have hwZeq := (Finset.mem_filter.mp hwZ).2
            simpa only [moment, hwReq, hwZeq] using (hsymm q 0).trans hmoment_four
        have hUlower : 18 ≤ ∑ w ∈ U, moment w.1 w.2 := by
          calc
            (18 : ℝ) ≤ ∑ _w ∈ U, (4 : ℝ) := by
              simp only [Finset.sum_const, nsmul_eq_mul]
              norm_num [hUcard]
            _ = ∑ w ∈ U, moment w.1 w.2 := by
              apply Finset.sum_congr rfl
              intro w hw
              exact (hUterm w hw).symm
        exact hinternal_contra U hUsub hUlower
      · push Not at hRuniform
        obtain ⟨y, hyR, hyq⟩ := hRuniform
        have hother (x : ZMod 11) (hxD : x ∈ D)
            (hxzero : coeff x ≠ coeff 0) :
            (D.filter fun s => coeff s = coeff x).card ≤ 2 := by
          have hxZ : x ∉ Z := by
            intro hx
            exact hxzero (Finset.mem_filter.mp hx).2
          have hxR : x ∈ R := Finset.mem_sdiff.mpr ⟨hxD, hxZ⟩
          have hwitness : ∃ s ∈ D \ (D.filter fun t => coeff t = coeff 0),
              coeff s ≠ coeff x := by
            by_cases hxq : coeff x = coeff q
            · exact ⟨y, by simpa only [R, Z] using hyR,
                fun hyx => hyq (hyx.trans hxq)⟩
            · exact ⟨q, by simpa only [R, Z] using hqR, Ne.symm hxq⟩
          exact SquarefreeEleven.fiber_card_le_two_of_zero_fiber_singleton
            coeff D hDcard hDneg
              (by intro r s; simpa only [coeff] using hneg r s)
            hzeroD hZone x hxD hxzero hwitness
        have hQlt : Q.card < 18 := by
          by_contra hnot
          push Not at hnot
          have hlower : (18 : ℝ) ≤ ∑ w ∈ Q, moment w.1 w.2 := by
            calc
              (18 : ℝ) ≤ ∑ _w ∈ Q, (1 : ℝ) := by
                simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
                exact_mod_cast hnot
              _ ≤ ∑ w ∈ Q, moment w.1 w.2 := by
                apply Finset.sum_le_sum
                intro w hw
                exact heach w.1 w.2 (Finset.mem_filter.mp hw).2
          linarith
        have hfiber_neg_card (x : ZMod 11) :
            (D.filter fun s => coeff s = coeff (-x)).card =
              (D.filter fun s => coeff s = coeff x).card := by
          apply Finset.card_bij (fun s _ => -s)
          · intro s hs
            apply Finset.mem_filter.mpr
            refine ⟨(hDneg s).mpr (Finset.mem_filter.mp hs).1, ?_⟩
            simpa only [coeff, neg_neg] using
              (hneg s (-x)).mpr (Finset.mem_filter.mp hs).2
          · intro a ha b hb hab
            simpa using congrArg Neg.neg hab
          · intro s hs
            refine ⟨-s, ?_, by simp⟩
            apply Finset.mem_filter.mpr
            refine ⟨(hDneg s).mpr (Finset.mem_filter.mp hs).1, ?_⟩
            simpa only [coeff, neg_neg] using
              (hneg s x).mpr (Finset.mem_filter.mp hs).2
        have hfiber_two (x : ZMod 11) (hxR : x ∈ R) :
            (D.filter fun s => coeff s = coeff x).card = 2 := by
          have hxD := (Finset.mem_sdiff.mp hxR).1
          have hxnotZ := (Finset.mem_sdiff.mp hxR).2
          have hxzero : coeff x ≠ coeff 0 := by
            intro heq
            exact hxnotZ (Finset.mem_filter.mpr ⟨hxD, heq⟩)
          have hxmem : x ∈ D.filter fun s => coeff s = coeff x :=
            Finset.mem_filter.mpr ⟨hxD, rfl⟩
          have hxpos : 0 < (D.filter fun s => coeff s = coeff x).card :=
            Finset.card_pos.mpr ⟨x, hxmem⟩
          have hxle := hother x hxD hxzero
          have hcases : (D.filter fun s => coeff s = coeff x).card = 1 ∨
              (D.filter fun s => coeff s = coeff x).card = 2 := by omega
          rcases hcases with hcard | hcard
          · have hxIndex : x ≠ 0 := by
              intro h
              subst x
              exact hxnotZ hzeroZ
            by_cases hpair : coeff x = coeff (-x)
            · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard
              have hxA : x ∈ ({a} : Finset (ZMod 11)) := by rw [← ha]; exact hxmem
              have hnegxA : -x ∈ ({a} : Finset (ZMod 11)) := by
                rw [← ha]
                exact Finset.mem_filter.mpr
                  ⟨(hDneg x).mpr hxD, hpair.symm⟩
              have hself : -x = x :=
                (Finset.mem_singleton.mp hnegxA).trans
                  (Finset.mem_singleton.mp hxA).symm
              exact (hxIndex ((Cassels.zmod_neg_eq_self_iff_eq_zero_of_prime_ne_two
                (p := 11) (by norm_num) x).mp hself)).elim
            · have h0neg : coeff 0 ≠ coeff (-x) := by
                intro heq
                apply hxzero
                apply (hneg x 0).mp
                simpa only [coeff, neg_zero] using heq.symm
              have hnegCard :
                  (D.filter fun s => coeff s = coeff (-x)).card = 1 := by
                rw [hfiber_neg_card x, hcard]
              have h18 :=
                SquarefreeEleven.eighteen_le_unequal_pair_card_of_three_singleton_fibers
                  coeff D 0 x (-x) hDcard hzeroD hxD ((hDneg x).mpr hxD)
                  hxzero.symm h0neg hpair hZone hcard hnegCard
              exact (Nat.not_lt_of_ge h18 hQlt).elim
          · exact hcard
        let B : Finset (ZMod 11) := D.filter fun x => coeff x = coeff q
        let BN : Finset (ZMod 11) := PeriodEnergy.dilate (-1) B
        have hBcard : B.card = 2 := hfiber_two q hqR
        have hBsubR : B ⊆ R := by
          intro x hxB
          have hxD := (Finset.mem_filter.mp hxB).1
          apply Finset.mem_sdiff.mpr
          refine ⟨hxD, ?_⟩
          intro hxZ
          exact hqzero ((Finset.mem_filter.mp hxB).2.symm.trans
            (Finset.mem_filter.mp hxZ).2)
        have hBNcard : BN.card = 2 := by
          rw [show BN.card = B.card from
            PeriodOrbit.dilate_card_eq (-1 : ZMod 11) (by norm_num) B, hBcard]
        have hBNmem (x : ZMod 11) :
            x ∈ BN ↔ x ∈ D ∧ coeff x = coeff (-q) := by
          constructor
          · intro hx
            obtain ⟨s, hsB, hsx⟩ := Finset.mem_image.mp hx
            have hxs : x = -s := by simpa only [neg_one_mul] using hsx.symm
            have hsD := (Finset.mem_filter.mp hsB).1
            have hseq := (Finset.mem_filter.mp hsB).2
            rw [hxs]
            exact ⟨(hDneg s).mpr hsD,
              by simpa only [coeff] using (hneg s q).mpr hseq⟩
          · rintro ⟨hxD, hxeq⟩
            apply Finset.mem_image.mpr
            refine ⟨-x, ?_, by simp⟩
            apply Finset.mem_filter.mpr
            refine ⟨(hDneg x).mpr hxD, ?_⟩
            simpa only [coeff, neg_neg] using (hneg x (-q)).mpr hxeq
        have hBNsubR : BN ⊆ R := by
          intro x hxBN
          obtain ⟨hxD, hxeq⟩ := (hBNmem x).mp hxBN
          apply Finset.mem_sdiff.mpr
          refine ⟨hxD, ?_⟩
          intro hxZ
          apply hqzero
          apply (hneg q 0).mp
          simpa only [coeff, neg_zero] using
            hxeq.symm.trans (Finset.mem_filter.mp hxZ).2
        by_cases hpair : coeff (-q) = coeff q
        · have hBneg : PeriodEnergy.NegationStable B := by
            intro x
            simp only [B, Finset.mem_filter]
            constructor
            · rintro ⟨hxD, hxeq⟩
              refine ⟨(hDneg x).mp hxD, ?_⟩
              have hraw := (hneg x q).mp
                (by simpa only [coeff] using hxeq.trans hpair.symm)
              simpa only [coeff] using hraw
            · rintro ⟨hxD, hxeq⟩
              refine ⟨(hDneg x).mpr hxD, ?_⟩
              have hraw := (hneg x q).mpr (by simpa only [coeff] using hxeq)
              simpa only [coeff] using hraw.trans hpair
          let C : Finset (ZMod 11) := R \ B
          have hCcard : C.card = 2 := by
            dsimp [C]
            rw [Finset.card_sdiff_of_subset hBsubR, hRcard, hBcard]
          have hCneg : PeriodEnergy.NegationStable C := by
            intro x
            simp only [C, Finset.mem_sdiff]
            rw [hRneg x, hBneg x]
          have hCnonempty : C.Nonempty := Finset.card_pos.mp (by omega)
          obtain ⟨t, htC⟩ := hCnonempty
          have htR := (Finset.mem_sdiff.mp htC).1
          have htD := (Finset.mem_sdiff.mp htR).1
          have htB := (Finset.mem_sdiff.mp htC).2
          have hneg_t_C : -t ∈ C := (hCneg t).mpr htC
          let Tfiber : Finset (ZMod 11) := D.filter fun x => coeff x = coeff t
          have hTcard : Tfiber.card = 2 := hfiber_two t htR
          have hTsubC : Tfiber ⊆ C := by
            intro x hxT
            have hxD := (Finset.mem_filter.mp hxT).1
            have hxeq := (Finset.mem_filter.mp hxT).2
            have htNotZ := (Finset.mem_sdiff.mp htR).2
            have htzero : coeff t ≠ coeff 0 := by
              intro heq
              exact htNotZ (Finset.mem_filter.mpr ⟨htD, heq⟩)
            have hxR : x ∈ R := Finset.mem_sdiff.mpr ⟨hxD, by
              intro hxZ
              exact htzero (hxeq.symm.trans (Finset.mem_filter.mp hxZ).2)⟩
            apply Finset.mem_sdiff.mpr
            refine ⟨hxR, ?_⟩
            intro hxB
            exact htB (Finset.mem_filter.mpr ⟨htD,
              hxeq.symm.trans (Finset.mem_filter.mp hxB).2⟩)
          have hTC : Tfiber = C :=
            Finset.eq_of_subset_of_card_le hTsubC (by rw [hTcard, hCcard])
          have htneg : coeff (-t) = coeff t := by
            have : -t ∈ Tfiber := hTC.symm ▸ hneg_t_C
            exact (Finset.mem_filter.mp this).2
          have hdqneg : d (-q) = d q := by simp only [d, hpair]
          have hdtneg : d (-t) = d t := by simp only [d, htneg]
          have hstarq : star (ι (d q)) = ι (d q) := by
            have h := hstar (1 : G) q
            change star (ι ((1 : K ≃ₐ[ℚ] K) (d q))) =
              ι ((1 : K ≃ₐ[ℚ] K) (d (-q))) at h
            simpa only [AlgEquiv.one_apply, hdqneg] using h
          have hstart : star (ι (d t)) = ι (d t) := by
            have h := hstar (1 : G) t
            change star (ι ((1 : K ≃ₐ[ℚ] K) (d t))) =
              ι ((1 : K ≃ₐ[ℚ] K) (d (-t))) at h
            simpa only [AlgEquiv.one_apply, hdtneg] using h
          have hd0q : d 0 ≠ d q := by
            intro heq
            apply hqzero
            have h := congrArg (fun z : K => z + coeff r₀) heq
            dsimp [d] at h
            simpa only [sub_add_cancel] using h.symm
          have hd0t : d 0 ≠ d t := by
            intro heq
            have hcoeff : coeff 0 = coeff t := by
              have h := congrArg (fun z : K => z + coeff r₀) heq
              dsimp [d] at h
              simpa only [sub_add_cancel] using h
            exact (Finset.mem_sdiff.mp htR).2
              (Finset.mem_filter.mpr ⟨htD, hcoeff.symm⟩)
          have hdqt : d q ≠ d t := by
            intro heq
            have hcoeff : coeff q = coeff t := by
              have h := congrArg (fun z : K => z + coeff r₀) heq
              dsimp [d] at h
              simpa only [sub_add_cancel] using h
            exact htB (Finset.mem_filter.mpr ⟨htD, hcoeff.symm⟩)
          rcases ShortSums.eq_one_or_neg_one_of_isOfFinOrder_of_star_embedding_eq_self
              ι hzero_root hstar_zero with h0 | h0
          · rcases ShortSums.eq_one_or_neg_one_of_isOfFinOrder_of_star_embedding_eq_self
                ι (hroot q hqD) hstarq with hq | hq
            · exact hd0q (h0.trans hq.symm)
            · rcases ShortSums.eq_one_or_neg_one_of_isOfFinOrder_of_star_embedding_eq_self
                  ι (hroot t htD) hstart with ht | ht
              · exact hd0t (h0.trans ht.symm)
              · exact hdqt (hq.trans ht.symm)
          · rcases ShortSums.eq_one_or_neg_one_of_isOfFinOrder_of_star_embedding_eq_self
                ι (hroot q hqD) hstarq with hq | hq
            · rcases ShortSums.eq_one_or_neg_one_of_isOfFinOrder_of_star_embedding_eq_self
                  ι (hroot t htD) hstart with ht | ht
              · exact hdqt (hq.trans ht.symm)
              · exact hd0t (h0.trans ht.symm)
            · exact hd0q (h0.trans hq.symm)
        · have hBBN : Disjoint B BN := by
            rw [Finset.disjoint_left]
            intro x hxB hxBN
            exact hpair (((hBNmem x).mp hxBN).2.symm.trans
              (Finset.mem_filter.mp hxB).2)
          have hBRall : B ∪ BN = R := by
            apply Finset.eq_of_subset_of_card_le (Finset.union_subset hBsubR hBNsubR)
            rw [Finset.card_union_of_disjoint hBBN, hBcard, hBNcard, hRcard]
          let U₀ : Finset (ZMod 11 × ZMod 11) :=
            ({0} : Finset (ZMod 11)).product R ∪
              R.product ({0} : Finset (ZMod 11))
          let U₁ : Finset (ZMod 11 × ZMod 11) :=
            B.product BN ∪ BN.product B
          have hzeroR : Disjoint ({0} : Finset (ZMod 11)) R := by
            rw [Finset.disjoint_left]
            intro x hx0 hxR
            have hx : x = 0 := Finset.mem_singleton.mp hx0
            exact (Finset.mem_sdiff.mp hxR).2 (by simpa [hx] using hzeroZ)
          have hU₀card : U₀.card = 8 := by
            change (({0} : Finset (ZMod 11)).product R ∪
              R.product ({0} : Finset (ZMod 11))).card = 8
            rw [Cassels.card_cross_pairs ({0} : Finset (ZMod 11)) R hzeroR,
              hRcard]
            norm_num
          have hU₁card : U₁.card = 8 := by
            change (B.product BN ∪ BN.product B).card = 8
            rw [Cassels.card_cross_pairs B BN hBBN, hBcard, hBNcard]
          have hUdisjoint : Disjoint U₀ U₁ := by
            rw [Finset.disjoint_left]
            intro w hw0 hw1
            rcases Finset.mem_union.mp hw0 with hw0 | hw0 <;>
              rcases Finset.mem_union.mp hw1 with hw1 | hw1
            · exact (Finset.disjoint_left.mp hzeroR
                (Finset.mem_product.mp hw0).1
                (hBsubR (Finset.mem_product.mp hw1).1)).elim
            · exact (Finset.disjoint_left.mp hzeroR
                (Finset.mem_product.mp hw0).1
                (hBNsubR (Finset.mem_product.mp hw1).1)).elim
            · exact (Finset.disjoint_left.mp hzeroR
                (Finset.mem_product.mp hw0).2
                (hBNsubR (Finset.mem_product.mp hw1).2)).elim
            · exact (Finset.disjoint_left.mp hzeroR
                (Finset.mem_product.mp hw0).2
                (hBsubR (Finset.mem_product.mp hw1).2)).elim
          let qmoment : ℝ := moment 0 q
          let tmoment : ℝ := moment q (-q)
          have hq_lower : 1 ≤ qmoment := heach 0 q hqzero.symm
          have ht_lower : 1 ≤ tmoment := heach q (-q) (Ne.symm hpair)
          have hU₀term (w : ZMod 11 × ZMod 11) (hw : w ∈ U₀) :
              moment w.1 w.2 = qmoment := by
            rcases Finset.mem_union.mp hw with hw | hw
            · obtain ⟨hw0, hwR⟩ := Finset.mem_product.mp hw
              have hwfirst : w.1 = 0 := Finset.mem_singleton.mp hw0
              rw [← hBRall] at hwR
              rcases Finset.mem_union.mp hwR with hwB | hwBN
              · have hweq := (Finset.mem_filter.mp hwB).2
                simp only [qmoment, moment, hwfirst, hweq]
              · have hweq := (hBNmem w.2).mp hwBN |>.2
                rw [hwfirst]
                simpa only [qmoment, moment, hweq] using hmoment_neg q
            · obtain ⟨hwR, hw0⟩ := Finset.mem_product.mp hw
              have hwsecond : w.2 = 0 := Finset.mem_singleton.mp hw0
              rw [← hBRall] at hwR
              rcases Finset.mem_union.mp hwR with hwB | hwBN
              · have hweq := (Finset.mem_filter.mp hwB).2
                rw [hwsecond]
                simpa only [qmoment, moment, hweq] using hsymm q 0
              · have hweq := (hBNmem w.1).mp hwBN |>.2
                rw [hwsecond, hsymm]
                simpa only [qmoment, moment, hweq] using hmoment_neg q
          have hU₁term (w : ZMod 11 × ZMod 11) (hw : w ∈ U₁) :
              moment w.1 w.2 = tmoment := by
            rcases Finset.mem_union.mp hw with hw | hw
            · obtain ⟨hwB, hwBN⟩ := Finset.mem_product.mp hw
              have hweq := (Finset.mem_filter.mp hwB).2
              have hwneq := (hBNmem w.2).mp hwBN |>.2
              simp only [tmoment, moment, hweq, hwneq]
            · obtain ⟨hwBN, hwB⟩ := Finset.mem_product.mp hw
              have hwneq := (hBNmem w.1).mp hwBN |>.2
              have hweq := (Finset.mem_filter.mp hwB).2
              simpa only [tmoment, moment, hwneq, hweq] using hsymm (-q) q
          let U : Finset (ZMod 11 × ZMod 11) := U₀ ∪ U₁
          have hUsum : ∑ w ∈ U, moment w.1 w.2 =
              8 * qmoment + 8 * tmoment := by
            dsimp [U]
            rw [Finset.sum_union hUdisjoint]
            have hsum0 : ∑ w ∈ U₀, moment w.1 w.2 = 8 * qmoment := by
              calc
                ∑ w ∈ U₀, moment w.1 w.2 = ∑ _w ∈ U₀, qmoment := by
                  apply Finset.sum_congr rfl
                  intro w hw
                  exact hU₀term w hw
                _ = 8 * qmoment := by simp [hU₀card]
            have hsum1 : ∑ w ∈ U₁, moment w.1 w.2 = 8 * tmoment := by
              calc
                ∑ w ∈ U₁, moment w.1 w.2 = ∑ _w ∈ U₁, tmoment := by
                  apply Finset.sum_congr rfl
                  intro w hw
                  exact hU₁term w hw
                _ = 8 * tmoment := by simp [hU₁card]
            rw [hsum0, hsum1]
          have hUsub : U ⊆ Q := by
            intro w hw
            apply Finset.mem_filter.mpr
            rcases Finset.mem_union.mp hw with hw0 | hw1
            · rcases Finset.mem_union.mp hw0 with hw | hw
              · obtain ⟨hw0, hwR⟩ := Finset.mem_product.mp hw
                have hwfirst : w.1 = 0 := Finset.mem_singleton.mp hw0
                have hwD := (Finset.mem_sdiff.mp hwR).1
                refine ⟨Finset.mem_product.mpr ⟨hwfirst ▸ hzeroD, hwD⟩, ?_⟩
                rw [hwfirst]
                intro heq
                exact (Finset.mem_sdiff.mp hwR).2
                  (Finset.mem_filter.mpr ⟨hwD, heq.symm⟩)
              · obtain ⟨hwR, hw0⟩ := Finset.mem_product.mp hw
                have hwsecond : w.2 = 0 := Finset.mem_singleton.mp hw0
                have hwD := (Finset.mem_sdiff.mp hwR).1
                refine ⟨Finset.mem_product.mpr ⟨hwD, hwsecond ▸ hzeroD⟩, ?_⟩
                rw [hwsecond]
                intro heq
                exact (Finset.mem_sdiff.mp hwR).2
                  (Finset.mem_filter.mpr ⟨hwD, heq⟩)
            · rcases Finset.mem_union.mp hw1 with hw | hw
              · obtain ⟨hwB, hwBN⟩ := Finset.mem_product.mp hw
                exact ⟨Finset.mem_product.mpr
                  ⟨(Finset.mem_filter.mp hwB).1, (hBNmem w.2).mp hwBN |>.1⟩,
                  fun heq => hpair (((hBNmem w.2).mp hwBN).2.symm.trans
                    (heq.symm.trans (Finset.mem_filter.mp hwB).2))⟩
              · obtain ⟨hwBN, hwB⟩ := Finset.mem_product.mp hw
                exact ⟨Finset.mem_product.mpr
                  ⟨(hBNmem w.1).mp hwBN |>.1, (Finset.mem_filter.mp hwB).1⟩,
                  fun heq => hpair (((hBNmem w.1).mp hwBN).2.symm.trans
                    (heq.trans (Finset.mem_filter.mp hwB).2))⟩
          have hUlower : 18 ≤ ∑ w ∈ U, moment w.1 w.2 := by
            rw [hUsum]
            by_cases hq : (3 : ℝ) / 2 ≤ qmoment
            · nlinarith
            · have hq_lt : qmoment < (3 : ℝ) / 2 := lt_of_not_ge hq
              let e : K := d 0 - d q
              have he_int : IsIntegral ℤ e := by
                dsimp [e, d]
                exact ((Cassels.squarefreeCoeff_isIntegral (K := K) 11 m f 0).sub
                  (Cassels.squarefreeCoeff_isIntegral (K := K) 11 m f r₀)).sub
                    ((Cassels.squarefreeCoeff_isIntegral (K := K) 11 m f q).sub
                      (Cassels.squarefreeCoeff_isIntegral (K := K) 11 m f r₀))
              have he_ne : e ≠ 0 := by
                dsimp [e, d]
                rw [sub_sub_sub_cancel_right]
                exact sub_ne_zero.mpr hqzero.symm
              have he_root : IsOfFinOrder e := by
                apply Cassels.isOfFinOrder_of_absolute_moment_lt_three_halves
                  (11 * m) he_int he_ne ι
                simpa only [e, d, qmoment, moment, coeff, G,
                  sub_sub_sub_cancel_right] using hq_lt
              have hpoint (u : G) :
                  ‖ι (u (coeff q - coeff (-q)))‖ ^ 2 = 3 := by
                have hgeom := SquarefreeThirteenFive.normSq_sub_star_eq_three_of_unit_triangle
                  (ι (u (d 0))) (ι (u (d q)))
                  (by simpa using hstar u 0)
                  (hroot_normSq u hzero_root)
                  (hroot_normSq u (hroot q hqD))
                  (by simpa only [e, map_sub] using hroot_normSq u he_root)
                have hdiff : d q - d (-q) = coeff q - coeff (-q) := by
                  dsimp [d]
                  ring
                have himage :
                    ι (u (coeff q - coeff (-q))) =
                      ι (u (d q)) - star (ι (u (d q))) := by
                  calc
                    ι (u (coeff q - coeff (-q))) =
                        ι (u (d q - d (-q))) := by rw [hdiff]
                    _ = ι (u (d q)) - ι (u (d (-q))) := by simp
                    _ = ι (u (d q)) - star (ι (u (d q))) := by
                      rw [hstar u q]
                rw [← Complex.normSq_eq_norm_sq, himage]
                exact hgeom
              have ht_eq : tmoment = 3 := by
                dsimp [tmoment, moment]
                simp_rw [hpoint]
                simp
              rw [ht_eq]
              nlinarith
          exact hinternal_contra U hUsub hUlower
    · let R : Finset (ZMod 11) := D \ Z
      have hRcard : R.card = 2 := by
        dsimp [R]
        rw [Finset.card_sdiff_of_subset hZsub, hDcard, hZthree]
      have hZR : Disjoint Z R := by
        dsimp [R]
        exact Finset.sdiff_disjoint.symm
      have hRneg : PeriodEnergy.NegationStable R := by
        intro x
        simp only [R, Finset.mem_sdiff]
        rw [hDneg x, hZneg x]
      obtain ⟨x, hxzero, hRform⟩ := Cassels.neg_stable_finset_card_two
        (p := 11) (by norm_num) R hRneg hRcard
      have hxR : x ∈ R := by rw [hRform]; simp
      have hnegxR : -x ∈ R := by rw [hRform]; simp
      have hxD : x ∈ D := (Finset.mem_sdiff.mp hxR).1
      have hnegxD : -x ∈ D := (Finset.mem_sdiff.mp hnegxR).1
      have hxneg : x ≠ -x := by
        intro heq
        have hself : -x = x := heq.symm
        exact hxzero ((Cassels.zmod_neg_eq_self_iff_eq_zero_of_prime_ne_two
          (p := 11) (by norm_num) x).mp hself)
      have hxnotZ : x ∉ Z := (Finset.mem_sdiff.mp hxR).2
      have hxcoeff : coeff x ≠ coeff 0 := by
        intro heq
        exact hxnotZ (Finset.mem_filter.mpr ⟨hxD, heq⟩)
      by_cases hpair : coeff x = coeff (-x)
      · have hdneg : d (-x) = d x := by simp only [d, hpair.symm]
        have hstarx : star (ι (d x)) = ι (d x) := by
          have h := hstar (1 : G) x
          change star (ι ((1 : K ≃ₐ[ℚ] K) (d x))) =
            ι ((1 : K ≃ₐ[ℚ] K) (d (-x))) at h
          simpa only [AlgEquiv.one_apply, hdneg] using h
        have hdne : d 0 ≠ d x := by
          intro hd
          apply hxcoeff
          have h := congrArg (fun z : K => z + coeff r₀) hd
          dsimp [d] at h
          simpa only [sub_add_cancel] using h.symm
        have hmoment_four : moment 0 x = 4 := by
          have h := SquarefreeThirteenFive.absolute_moment_sub_eq_four_of_real_roots_ne
            ι hzero_root (hroot x hxD) hstar_zero hstarx hdne
          have hdiff : d 0 - d x = coeff 0 - coeff x := by
            dsimp [d]
            ring
          rw [hdiff] at h
          simpa only [moment, G] using h
        have hRuniform (y : ZMod 11) (hyR : y ∈ R) : coeff y = coeff x := by
          rw [hRform] at hyR
          simp only [Finset.mem_insert, Finset.mem_singleton] at hyR
          rcases hyR with rfl | rfl
          · rfl
          · exact hpair.symm
        let U : Finset (ZMod 11 × ZMod 11) := Z.product R ∪ R.product Z
        have hUcard : U.card = 12 := by
          change (Z.product R ∪ R.product Z).card = 12
          rw [Cassels.card_cross_pairs Z R hZR, hZthree, hRcard]
        have hUsub : U ⊆ Q := by
          intro w hw
          apply Finset.mem_filter.mpr
          rcases Finset.mem_union.mp hw with hw | hw
          · obtain ⟨hwZ, hwR⟩ := Finset.mem_product.mp hw
            have hwZeq := (Finset.mem_filter.mp hwZ).2
            have hwReq := hRuniform w.2 hwR
            exact ⟨Finset.mem_product.mpr
              ⟨hZsub hwZ, (Finset.mem_sdiff.mp hwR).1⟩,
              fun heq => hxcoeff (hwReq.symm.trans (heq.symm.trans hwZeq))⟩
          · obtain ⟨hwR, hwZ⟩ := Finset.mem_product.mp hw
            have hwReq := hRuniform w.1 hwR
            have hwZeq := (Finset.mem_filter.mp hwZ).2
            exact ⟨Finset.mem_product.mpr
              ⟨(Finset.mem_sdiff.mp hwR).1, hZsub hwZ⟩,
              fun heq => hxcoeff (hwReq.symm.trans (heq.trans hwZeq))⟩
        have hUterm (w : ZMod 11 × ZMod 11) (hw : w ∈ U) :
            moment w.1 w.2 = 4 := by
          rcases Finset.mem_union.mp hw with hw | hw
          · obtain ⟨hwZ, hwR⟩ := Finset.mem_product.mp hw
            have hwZeq := (Finset.mem_filter.mp hwZ).2
            have hwReq := hRuniform w.2 hwR
            simpa only [moment, hwZeq, hwReq] using hmoment_four
          · obtain ⟨hwR, hwZ⟩ := Finset.mem_product.mp hw
            have hwReq := hRuniform w.1 hwR
            have hwZeq := (Finset.mem_filter.mp hwZ).2
            simpa only [moment, hwReq, hwZeq] using (hsymm x 0).trans hmoment_four
        have hUlower : 18 ≤ ∑ w ∈ U, moment w.1 w.2 := by
          calc
            (18 : ℝ) ≤ ∑ _w ∈ U, (4 : ℝ) := by
              simp only [Finset.sum_const, nsmul_eq_mul]
              norm_num [hUcard]
            _ = ∑ w ∈ U, moment w.1 w.2 := by
              apply Finset.sum_congr rfl
              intro w hw
              exact (hUterm w hw).symm
        exact hinternal_contra U hUsub hUlower
      · let qmoment : ℝ := moment 0 x
        let tmoment : ℝ := moment x (-x)
        have hq_lower : 1 ≤ qmoment := heach 0 x hxcoeff.symm
        have ht_lower : 1 ≤ tmoment := heach x (-x) hpair
        let U₀ : Finset (ZMod 11 × ZMod 11) := Z.product R ∪ R.product Z
        let T : Finset (ZMod 11 × ZMod 11) := {(x, -x), (-x, x)}
        have hU₀card : U₀.card = 12 := by
          change (Z.product R ∪ R.product Z).card = 12
          rw [Cassels.card_cross_pairs Z R hZR, hZthree, hRcard]
        have hTcard : T.card = 2 := by simp [T, hxneg]
        have hU₀term (w : ZMod 11 × ZMod 11) (hw : w ∈ U₀) :
            moment w.1 w.2 = qmoment := by
          rcases Finset.mem_union.mp hw with hw | hw
          · obtain ⟨hwZ, hwR⟩ := Finset.mem_product.mp hw
            have hwZeq := (Finset.mem_filter.mp hwZ).2
            rw [hRform] at hwR
            simp only [Finset.mem_insert, Finset.mem_singleton] at hwR
            rcases hwR with h | h
            · rw [h]
              simp only [qmoment, moment, hwZeq]
            · rw [h]
              simpa only [qmoment, moment, hwZeq] using hmoment_neg x
          · obtain ⟨hwR, hwZ⟩ := Finset.mem_product.mp hw
            have hwZeq := (Finset.mem_filter.mp hwZ).2
            rw [hRform] at hwR
            simp only [Finset.mem_insert, Finset.mem_singleton] at hwR
            rcases hwR with h | h
            · rw [h]
              simpa only [qmoment, moment, hwZeq] using hsymm x 0
            · rw [h, hsymm]
              simpa only [qmoment, moment, hwZeq] using hmoment_neg x
        have hTterm (w : ZMod 11 × ZMod 11) (hw : w ∈ T) :
            moment w.1 w.2 = tmoment := by
          simp only [T, Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl
          · rfl
          · exact hsymm (-x) x
        have hU₀T : Disjoint U₀ T := by
          rw [Finset.disjoint_left]
          intro w hw0 hwT
          have hwclasses :
              (w.1 ∈ Z ∧ w.2 ∈ R) ∨ (w.1 ∈ R ∧ w.2 ∈ Z) := by
            rcases Finset.mem_union.mp hw0 with hw | hw
            · exact Or.inl (Finset.mem_product.mp hw)
            · exact Or.inr (Finset.mem_product.mp hw)
          simp only [T, Finset.mem_insert, Finset.mem_singleton] at hwT
          rcases hwT with rfl | rfl <;> rcases hwclasses with hw | hw
          · exact (Finset.disjoint_left.mp hZR hw.1 hxR).elim
          · exact (Finset.disjoint_left.mp hZR hw.2 hnegxR).elim
          · exact (Finset.disjoint_left.mp hZR hw.1 hnegxR).elim
          · exact (Finset.disjoint_left.mp hZR hw.2 hxR).elim
        let U : Finset (ZMod 11 × ZMod 11) := U₀ ∪ T
        have hUsum : ∑ w ∈ U, moment w.1 w.2 =
            12 * qmoment + 2 * tmoment := by
          dsimp [U]
          rw [Finset.sum_union hU₀T]
          have hsum0 : ∑ w ∈ U₀, moment w.1 w.2 = 12 * qmoment := by
            calc
              ∑ w ∈ U₀, moment w.1 w.2 = ∑ _w ∈ U₀, qmoment := by
                apply Finset.sum_congr rfl
                intro w hw
                exact hU₀term w hw
              _ = 12 * qmoment := by simp [hU₀card]
          have hsumT : ∑ w ∈ T, moment w.1 w.2 = 2 * tmoment := by
            calc
              ∑ w ∈ T, moment w.1 w.2 = ∑ _w ∈ T, tmoment := by
                apply Finset.sum_congr rfl
                intro w hw
                exact hTterm w hw
              _ = 2 * tmoment := by simp [hTcard]
          rw [hsum0, hsumT]
        have hUsub : U ⊆ Q := by
          intro w hw
          apply Finset.mem_filter.mpr
          rcases Finset.mem_union.mp hw with hw0 | hwT
          · rcases Finset.mem_union.mp hw0 with hw | hw
            · obtain ⟨hwZ, hwR⟩ := Finset.mem_product.mp hw
              have hwZeq := (Finset.mem_filter.mp hwZ).2
              refine ⟨Finset.mem_product.mpr
                ⟨hZsub hwZ, (Finset.mem_sdiff.mp hwR).1⟩, ?_⟩
              intro heq
              exact (Finset.mem_sdiff.mp hwR).2
                (Finset.mem_filter.mpr
                  ⟨(Finset.mem_sdiff.mp hwR).1, heq.symm.trans hwZeq⟩)
            · obtain ⟨hwR, hwZ⟩ := Finset.mem_product.mp hw
              have hwZeq := (Finset.mem_filter.mp hwZ).2
              refine ⟨Finset.mem_product.mpr
                ⟨(Finset.mem_sdiff.mp hwR).1, hZsub hwZ⟩, ?_⟩
              intro heq
              exact (Finset.mem_sdiff.mp hwR).2
                (Finset.mem_filter.mpr
                  ⟨(Finset.mem_sdiff.mp hwR).1, heq.trans hwZeq⟩)
          · simp only [T, Finset.mem_insert, Finset.mem_singleton] at hwT
            rcases hwT with rfl | rfl
            · exact ⟨Finset.mem_product.mpr ⟨hxD, hnegxD⟩, hpair⟩
            · exact ⟨Finset.mem_product.mpr ⟨hnegxD, hxD⟩, Ne.symm hpair⟩
        have hUlower : 18 ≤ ∑ w ∈ U, moment w.1 w.2 := by
          rw [hUsum]
          by_cases hq : (3 : ℝ) / 2 ≤ qmoment
          · nlinarith
          · have hq_lt : qmoment < (3 : ℝ) / 2 := lt_of_not_ge hq
            let e : K := d 0 - d x
            have he_int : IsIntegral ℤ e := by
              dsimp [e, d]
              exact ((Cassels.squarefreeCoeff_isIntegral (K := K) 11 m f 0).sub
                (Cassels.squarefreeCoeff_isIntegral (K := K) 11 m f r₀)).sub
                  ((Cassels.squarefreeCoeff_isIntegral (K := K) 11 m f x).sub
                    (Cassels.squarefreeCoeff_isIntegral (K := K) 11 m f r₀))
            have he_ne : e ≠ 0 := by
              dsimp [e, d]
              rw [sub_sub_sub_cancel_right]
              exact sub_ne_zero.mpr hxcoeff.symm
            have he_root : IsOfFinOrder e := by
              apply Cassels.isOfFinOrder_of_absolute_moment_lt_three_halves
                (11 * m) he_int he_ne ι
              simpa only [e, d, qmoment, moment, coeff, G,
                sub_sub_sub_cancel_right] using hq_lt
            have hpoint (u : G) :
                ‖ι (u (coeff x - coeff (-x)))‖ ^ 2 = 3 := by
              have hgeom := SquarefreeThirteenFive.normSq_sub_star_eq_three_of_unit_triangle
                (ι (u (d 0))) (ι (u (d x)))
                (by simpa using hstar u 0)
                (hroot_normSq u hzero_root)
                (hroot_normSq u (hroot x hxD))
                (by simpa only [e, map_sub] using hroot_normSq u he_root)
              have hdiff : d x - d (-x) = coeff x - coeff (-x) := by
                dsimp [d]
                ring
              have himage :
                  ι (u (coeff x - coeff (-x))) =
                    ι (u (d x)) - star (ι (u (d x))) := by
                calc
                  ι (u (coeff x - coeff (-x))) =
                      ι (u (d x - d (-x))) := by rw [hdiff]
                  _ = ι (u (d x)) - ι (u (d (-x))) := by simp
                  _ = ι (u (d x)) - star (ι (u (d x))) := by
                    rw [hstar u x]
              rw [← Complex.normSq_eq_norm_sq, himage]
              exact hgeom
            have ht_eq : tmoment = 3 := by
              dsimp [tmoment, moment]
              simp_rw [hpoint]
              simp
            rw [ht_eq]
            nlinarith
        exact hinternal_contra U hUsub hUlower
  refine ⟨hDneg, ?_, ?_⟩
  · intro r hrD s hsD
    exact (hzero_uniform r hrD).trans (hzero_uniform s hsD).symm
  · intro r hrD
    simpa only [d, coeff] using hroot r hrD

theorem no_five_images_of_squarefree_support_card_five
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K] [DecidableEq K]
    (m : ℕ) [NeZero m] [Fact (Nat.Prime 11)]
    [IsCyclotomicExtension {11 * m} ℚ K]
    (hpm : Nat.Coprime 11 m) {β : K} (f : Polynomial ℤ)
    (hβ : ∑ r ∈ Finset.range 11,
        IsCyclotomicExtension.zeta (11 * m) ℚ K ^ r *
          (CyclotomicRepresentation.residuePart 11 r f).eval₂ (algebraMap ℤ K)
            (IsCyclotomicExtension.zeta (11 * m) ℚ K ^ 11) = β)
    (hβ_real : β ∈ NumberField.maximalRealSubfield K)
    (hβ_bounds : 2 < house β ∧ house β < (76 : ℝ) / 33)
    (ι : K →+* ℂ)
    (hM : (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
      ∑ u : K ≃ₐ[ℚ] K, ‖ι (u β)‖ ^ 2 < (39 : ℝ) / 10)
    (r₀ : ZMod 11) (D : Finset (ZMod 11))
    (hDdef : D = Finset.univ.filter fun r =>
      Cassels.squarefreeCoeff (K := K) 11 m f r ≠
        Cassels.squarefreeCoeff (K := K) 11 m f r₀)
    (hDcard : D.card = 5)
    (hneg : ∀ r s : ZMod 11,
      Cassels.squarefreeCoeff (K := K) 11 m f (-r) =
          Cassels.squarefreeCoeff (K := K) 11 m f (-s) ↔
        Cassels.squarefreeCoeff (K := K) 11 m f r =
          Cassels.squarefreeCoeff (K := K) 11 m f s)
    (hformula : β = ∑ r ∈ D,
      Cassels.squarefreeWeight (K := K) 11 m r *
        (Cassels.squarefreeCoeff (K := K) 11 m f r -
          Cassels.squarefreeCoeff (K := K) 11 m f r₀))
    (g a b c : K ≃ₐ[ℚ] K)
    (hg_ne : g β ≠ β) (ha_ne : a β ≠ β) (hag_ne : a β ≠ g β)
    (hb_ne : b β ≠ β) (hbg_ne : b β ≠ g β) (hba_ne : b β ≠ a β)
    (hc_ne : c β ≠ β) (hcg_ne : c β ≠ g β)
    (hca_ne : c β ≠ a β) (hcb_ne : c β ≠ b β) : False := by
  classical
  obtain ⟨hDneg, huniform, hroot⟩ := squarefree_support_card_five_is_uniform
    m hpm f hβ hβ_real ι hM r₀ D hDdef hDcard hneg
  have hDnonempty : D.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hD
    rw [hD] at hDcard
    norm_num at hDcard
  obtain ⟨x, hxD⟩ := hDnonempty
  let d : K := Cassels.squarefreeCoeff (K := K) 11 m f x -
    Cassels.squarefreeCoeff (K := K) 11 m f r₀
  have hdroot : IsOfFinOrder d := by
    simpa only [d] using hroot x hxD
  have hformd : β = ∑ r ∈ D,
      Cassels.squarefreeWeight (K := K) 11 m r * d := by
    rw [hformula]
    apply Finset.sum_congr rfl
    intro r hrD
    rw [huniform r hrD x hxD]
  have hMfour : (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
      ∑ u : K ≃ₐ[ℚ] K, ‖ι (u β)‖ ^ 2 < 4 := by
    linarith
  exact SquarefreeBounds.no_five_images_of_uniform_squarefree_support
    11 m hpm f hβ hβ_real hβ_bounds ι hMfour r₀ D hDdef hDneg
    ⟨by omega, by omega⟩ hdroot hformd g a b c hg_ne ha_ne hag_ne
    hb_ne hbg_ne hba_ne hc_ne hcg_ne hca_ne hcb_ne

end Submission.SquarefreeElevenFive
