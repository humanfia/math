import Submission.SmallSevenMaxTwo
import Submission.SmallSevenSkewPhase
import Submission.SmallFiveLog

namespace Submission.SmallSevenComplete

open NumberField
open scoped ZMod

set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

private lemma stable_pair_complement
    (S B : Finset (ZMod 7))
    (hScard : S.card = 2) (hBcard : B.card = 2)
    (hSzero : (0 : ZMod 7) ∉ S) (hBzero : (0 : ZMod 7) ∉ B)
    (hSneg : PeriodEnergy.NegationStable S)
    (hBneg : PeriodEnergy.NegationStable B)
    (hSB : Disjoint S B) :
    ∃ t : ZMod 7, t ≠ 0 ∧ t ∉ S ∧ t ∉ B ∧
      -t ∉ S ∧ -t ∉ B ∧ -t ≠ t ∧
      insert (0 : ZMod 7) (S ∪ B ∪ {t, -t}) = Finset.univ := by
  unfold PeriodEnergy.NegationStable at hSneg hBneg
  decide +revert

private lemma skew_pair_complement
    (S : Finset (ZMod 7))
    (hScard : S.card = 2) (hSzero : (0 : ZMod 7) ∉ S)
    (hskew : Disjoint S (PeriodEnergy.dilate (-1) S)) :
    ∃ t : ZMod 7, t ≠ 0 ∧
      t ∉ S ∧ t ∉ PeriodEnergy.dilate (-1) S ∧
      -t ∉ S ∧ -t ∉ PeriodEnergy.dilate (-1) S ∧ -t ≠ t ∧
      insert (0 : ZMod 7)
        (S ∪ PeriodEnergy.dilate (-1) S ∪ {t, -t}) =
          Finset.univ := by
  unfold PeriodEnergy.dilate at hskew ⊢
  decide +revert

private lemma stable_skew_cover
    (S A : Finset (ZMod 7))
    (hScard : S.card = 2) (hAcard : A.card = 2)
    (hSzero : (0 : ZMod 7) ∉ S) (hAzero : (0 : ZMod 7) ∉ A)
    (hSneg : PeriodEnergy.NegationStable S)
    (hSA : Disjoint S A)
    (hAskew : Disjoint A (PeriodEnergy.dilate (-1) A)) :
    insert (0 : ZMod 7)
      (A ∪ PeriodEnergy.dilate (-1) A ∪ S) = Finset.univ := by
  unfold PeriodEnergy.NegationStable at hSneg
  unfold PeriodEnergy.dilate at hAskew ⊢
  decide +revert

private lemma pair_finset_coeff
    {α : Type*} [DecidableEq α] (coeff : ZMod 7 → α)
    (S : Finset (ZMod 7)) (s₀ : ZMod 7)
    (hfiber : ∀ x : ZMod 7, x ∈ S ↔ coeff x = coeff s₀) :
    ∀ x ∈ S, coeff x = coeff s₀ :=
  fun x hx => (hfiber x).mp hx

private lemma negationStable_pair (t : ZMod 7) :
    PeriodEnergy.NegationStable ({t, -t} : Finset (ZMod 7)) := by
  unfold PeriodEnergy.NegationStable
  revert t
  decide

private lemma ne_three_mul_self (r : ZMod 7) (hr : r ≠ 0) :
    r ≠ 3 * r := by
  revert r
  decide

private lemma ne_four_mul_self (r : ZMod 7) (hr : r ≠ 0) :
    r ≠ 4 * r := by
  revert r
  decide

theorem no_maximal_pair_fiber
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
    (hbase : ∀ x : ZMod 7, x ≠ 0 →
      Cassels.squarefreeCoeff (K := K) 7 m f x ≠
        Cassels.squarefreeCoeff (K := K) 7 m f 0)
    (hneg : ∀ x y : ZMod 7,
      Cassels.squarefreeCoeff (K := K) 7 m f (-x) =
          Cassels.squarefreeCoeff (K := K) 7 m f (-y) ↔
        Cassels.squarefreeCoeff (K := K) 7 m f x =
          Cassels.squarefreeCoeff (K := K) 7 m f y)
    (hunequal :
      (Finset.univ.filter fun z : ZMod 7 × ZMod 7 =>
        Cassels.squarefreeCoeff (K := K) 7 m f z.1 ≠
          Cassels.squarefreeCoeff (K := K) 7 m f z.2).card ≤ 38)
    (S : Finset (ZMod 7)) (s₀ : ZMod 7)
    (hs₀S : s₀ ∈ S) (hScard : S.card = 2)
    (hSzero : (0 : ZMod 7) ∉ S)
    (hSfiber : ∀ x : ZMod 7, x ∈ S ↔
      Cassels.squarefreeCoeff (K := K) 7 m f x =
        Cassels.squarefreeCoeff (K := K) 7 m f s₀)
    (hmax : ∀ x : ZMod 7,
      (Finset.univ.filter fun y =>
        Cassels.squarefreeCoeff (K := K) 7 m f y =
          Cassels.squarefreeCoeff (K := K) 7 m f x).card ≤ 2)
    (hshape :
      PeriodEnergy.NegationStable S ∨
        Disjoint S (PeriodEnergy.dilate (-1) S)) :
    False := by
  classical
  let coeff : ZMod 7 → K :=
    Cassels.squarefreeCoeff (K := K) 7 m f
  have hcoeffS : ∀ x ∈ S, coeff x = coeff s₀ :=
    pair_finset_coeff coeff S s₀ (by simpa only [coeff] using hSfiber)
  have hs₀0 : s₀ ≠ 0 := fun hs => hSzero (hs ▸ hs₀S)
  rcases hshape with hSstable | hSskew
  · let C : Finset (ZMod 7) := Finset.univ \ insert 0 S
    have hCnotinj : ¬Function.Injective
        (fun x : ↥C => coeff x) := by
      intro hCin
      obtain ⟨s₁, s₂, hs₁₂, hSeq⟩ := Finset.card_eq_two.mp hScard
      let Δ : Finset (ZMod 7 × ZMod 7) :=
        Finset.univ.image fun x : ZMod 7 => (x, x)
      let P : Finset (ZMod 7 × ZMod 7) :=
        {(s₁, s₂), (s₂, s₁)}
      let E : Finset (ZMod 7 × ZMod 7) :=
        Finset.univ.filter fun z => ¬coeff z.1 ≠ coeff z.2
      let O : Finset (ZMod 7 × ZMod 7) :=
        Finset.univ.filter fun z => coeff z.1 ≠ coeff z.2
      have hΔcard : Δ.card = 7 := by
        dsimp only [Δ]
        rw [Finset.card_image_of_injective]
        · simp
        · intro x y hxy
          exact congrArg Prod.fst hxy
      have hPcard : P.card = 2 := by
        simp [P, hs₁₂]
      have hΔP : Disjoint Δ P := by
        rw [Finset.disjoint_left]
        intro z hzΔ hzP
        obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hzΔ
        simp only [P, Finset.mem_insert, Finset.mem_singleton,
          Prod.mk.injEq] at hzP
        rcases hzP with hzP | hzP
        · exact hs₁₂ (hzP.1.symm.trans hzP.2)
        · exact hs₁₂ (hzP.2.symm.trans hzP.1)
      have hEsub : E ⊆ Δ ∪ P := by
        intro z hzE
        rcases z with ⟨z₁, z₂⟩
        have heq : coeff z₁ = coeff z₂ := by
          simpa only [E, Finset.mem_filter, Finset.mem_univ, true_and,
            not_ne_iff] using hzE
        by_cases hz : z₁ = z₂
        · apply Finset.mem_union_left
          apply Finset.mem_image.mpr
          exact ⟨z₁, Finset.mem_univ _, by ext <;> simp [hz]⟩
        apply Finset.mem_union_right
        have hz10 : z₁ ≠ 0 := by
          intro h
          have hz20 : z₂ ≠ 0 := fun hz2 => hz (h.trans hz2.symm)
          apply hbase z₂ hz20
          simpa only [h] using heq.symm
        have hz20 : z₂ ≠ 0 := by
          intro h
          apply hbase z₁ hz10
          simpa only [h] using heq
        by_cases hz1S : z₁ ∈ S
        · have hz2S : z₂ ∈ S := by
            apply (hSfiber z₂).mpr
            exact heq.symm.trans ((hSfiber z₁).mp hz1S)
          rw [hSeq] at hz1S hz2S
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz1S hz2S
          rcases hz1S with rfl | rfl <;>
            rcases hz2S with rfl | rfl
          · exact (hz rfl).elim
          · simp [P]
          · simp [P]
          · exact (hz rfl).elim
        · have hz2S : z₂ ∉ S := by
            intro hz2S
            apply hz1S
            apply (hSfiber z₁).mpr
            exact heq.trans ((hSfiber z₂).mp hz2S)
          have hz1C : z₁ ∈ C := by
            simp [C, hz10, hz1S]
          have hz2C : z₂ ∈ C := by
            simp [C, hz20, hz2S]
          have hsub :
              (⟨z₁, hz1C⟩ : ↥C) = ⟨z₂, hz2C⟩ :=
            hCin heq
          exact (hz (congrArg Subtype.val hsub)).elim
      have hEcard : E.card ≤ 9 := by
        calc
          E.card ≤ (Δ ∪ P).card := Finset.card_le_card hEsub
          _ = Δ.card + P.card := Finset.card_union_of_disjoint hΔP
          _ = 9 := by rw [hΔcard, hPcard]
      have hpartition : O.card + E.card = 49 := by
        have hpart :=
          Finset.card_filter_add_card_filter_not
            (s := (Finset.univ : Finset (ZMod 7 × ZMod 7)))
            (p := fun z => coeff z.1 ≠ coeff z.2)
        simpa only [O, E, Finset.card_univ, Fintype.card_prod,
          ZMod.card] using hpart
      have hOlower : 40 ≤ O.card := by omega
      have hOupper : O.card ≤ 38 := by
        simpa only [O, coeff] using hunequal
      omega
    rw [Function.Injective] at hCnotinj
    push Not at hCnotinj
    obtain ⟨x, y, hxycoeff, hxy⟩ := hCnotinj
    obtain ⟨b₀, B, hb₀B, hb₀x, hBtwo, hBzero, hBfiber, hBshape⟩ :=
      SmallSevenFibers.collision_fiber_cases coeff hbase
        (by simpa only [coeff] using hneg)
        x y (Subtype.coe_injective.ne hxy) hxycoeff
    have hBcard : B.card = 2 := by
      have hBle : B.card ≤ 2 := by
        have hBeq :
            B = Finset.univ.filter fun y => coeff y = coeff b₀ := by
          ext z
          simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using
            hBfiber z
        have hm := hmax b₀
        rw [hBeq]
        simpa only [coeff] using hm
      omega
    have hb₀0 : b₀ ≠ 0 := fun hb => hBzero (hb ▸ hb₀B)
    have hb₀S : b₀ ∉ S := by
      intro hbS
      have hxS : (x : ZMod 7) ∈ S := by
        apply (hSfiber x).mpr
        exact hb₀x.symm.trans ((hSfiber b₀).mp hbS)
      exact (Finset.mem_sdiff.mp x.property).2
        (Finset.mem_insert_of_mem hxS)
    have hSB : Disjoint S B := by
      rw [Finset.disjoint_left]
      intro z hzS hzB
      apply hb₀S
      apply (hSfiber b₀).mpr
      exact ((hBfiber z).mp hzB).symm.trans ((hSfiber z).mp hzS)
    rcases hBshape with ⟨hBstable, -⟩ | ⟨hBskew, -⟩
    · obtain ⟨t, ht0, htS, htB, hntS, hntB, hntt, hcover⟩ :=
        stable_pair_complement S B hScard hBcard hSzero hBzero
          hSstable hBstable hSB
      by_cases htcoeff : coeff t = coeff (-t)
      · exact SmallSevenMaxTwo.no_three_stable_pair_fibers
          m hpm f hβ hβ_real ι hM S B {t, -t} s₀ b₀ t
          hs₀S hb₀B (by simp)
          hScard hBcard (by simp [hntt.symm])
          hSstable hBstable (negationStable_pair t)
          hcover
          (by simpa only [coeff] using hcoeffS)
          (by
            intro z hz
            simpa only [coeff] using (hBfiber z).mp hz)
          (by
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · rfl
            · exact htcoeff.symm)
          (by simpa only [coeff] using hbase s₀ hs₀0)
          (by simpa only [coeff] using hbase b₀ hb₀0)
          (by simpa only [coeff] using hbase t ht0)
          (by
            intro h
            apply hb₀S
            exact (hSfiber b₀).mpr h.symm)
          (by
            intro h
            apply htS
            exact (hSfiber t).mpr h.symm)
          (by
            intro h
            apply htB
            exact (hBfiber t).mpr h.symm)
      · exact SmallSevenMaxTwo.no_two_stable_pairs_and_singletons
          m hpm f hβ hβ_real ι hM S B s₀ b₀ t
          hs₀S hb₀B hScard hBcard hSstable hBstable hcover
          (by simpa only [coeff] using hcoeffS)
          (by
            intro z hz
            simpa only [coeff] using (hBfiber z).mp hz)
          (by simpa only [coeff] using hbase s₀ hs₀0)
          (by simpa only [coeff] using hbase b₀ hb₀0)
          (by simpa only [coeff] using hbase t ht0)
          (by simpa only [coeff] using
            (hbase (-t) (neg_ne_zero.mpr ht0)))
          (by
            intro h
            apply hb₀S
            exact (hSfiber b₀).mpr h.symm)
          (by
            intro h
            apply htS
            exact (hSfiber t).mpr h.symm)
          (by
            intro h
            apply hntS
            exact (hSfiber (-t)).mpr h.symm)
          (by
            intro h
            apply htB
            exact (hBfiber t).mpr h.symm)
          (by
            intro h
            apply hntB
            exact (hBfiber (-t)).mpr h.symm)
          htcoeff
    · let N : Finset (ZMod 7) := PeriodEnergy.dilate (-1) B
      obtain ⟨r, hr0, hrform⟩ :=
        SmallSevenMaxTwo.skew_pair_normal_form B hBcard hBzero hBskew
      rcases hrform with hBform | hBform
      · let s : ZMod 7 := 3 * r
        have hrs : r ≠ s := by
          simpa only [s] using ne_three_mul_self r hr0
        have hrB : r ∈ B := by rw [hBform]; simp
        have hrep : coeff r = coeff b₀ := (hBfiber r).mp hrB
        have hNform : N = {-r, -s} := by
          dsimp only [N, s, PeriodEnergy.dilate]
          rw [hBform]
          ext z
          simp
        have hcover :=
          stable_skew_cover S B hScard hBcard hSzero hBzero
            hSstable hSB hBskew
        apply SmallSevenMaxTwo.no_mixed_four_block_fibers
          m hpm f hβ hβ_real hβ_upper ι hM
          B N S r s s₀ hr0 hrs (Or.inl rfl)
          hBform hNform hs₀S hBcard
        · dsimp only [N]
          rw [PeriodOrbit.dilate_card_eq (-1 : ZMod 7) (by norm_num) B,
            hBcard]
        · exact hScard
        · exact hSstable
        · exact hcover
        · intro z hz
          exact ((hBfiber z).mp hz).trans hrep.symm
        · intro z hz
          obtain ⟨w, hw, hwz⟩ := Finset.mem_image.mp hz
          have hzw : z = -w := by
            simpa only [neg_one_mul] using hwz.symm
          rw [hzw]
          exact (hneg w r).mpr (((hBfiber w).mp hw).trans hrep.symm)
        · simpa only [coeff] using hcoeffS
        · simpa only [coeff] using hbase r hr0
        · simpa only [coeff] using hbase (-r) (neg_ne_zero.mpr hr0)
        · simpa only [coeff] using hbase s₀ hs₀0
        · intro h
          have hnrB : -r ∈ B :=
            (hBfiber (-r)).mpr (h.symm.trans hrep)
          have hnrN : -r ∈ N := by
            apply Finset.mem_image.mpr
            exact ⟨r, hrB, by simp⟩
          exact (Finset.disjoint_left.mp hBskew hnrB hnrN).elim
        · intro h
          exact (Finset.disjoint_left.mp hSB
            ((hSfiber r).mpr h) hrB).elim
        · intro h
          have hstarS : coeff (-s₀) = coeff s₀ :=
            hcoeffS (-s₀) ((hSstable s₀).mpr hs₀S)
          have hnEq : coeff (-r) = coeff (-s₀) :=
            h.trans hstarS.symm
          exact (Finset.disjoint_left.mp hSB
            ((hSfiber r).mpr ((hneg r s₀).mp hnEq)) hrB).elim
      · let s : ZMod 7 := 4 * r
        have hrs : r ≠ s := by
          simpa only [s] using ne_four_mul_self r hr0
        have hrB : r ∈ B := by rw [hBform]; simp
        have hrep : coeff r = coeff b₀ := (hBfiber r).mp hrB
        have hNform : N = {-r, -s} := by
          dsimp only [N, s, PeriodEnergy.dilate]
          rw [hBform]
          ext z
          simp
        have hcover :=
          stable_skew_cover S B hScard hBcard hSzero hBzero
            hSstable hSB hBskew
        apply SmallSevenMaxTwo.no_mixed_four_block_fibers
          m hpm f hβ hβ_real hβ_upper ι hM
          B N S r s s₀ hr0 hrs (Or.inr rfl)
          hBform hNform hs₀S hBcard
        · dsimp only [N]
          rw [PeriodOrbit.dilate_card_eq (-1 : ZMod 7) (by norm_num) B,
            hBcard]
        · exact hScard
        · exact hSstable
        · exact hcover
        · intro z hz
          exact ((hBfiber z).mp hz).trans hrep.symm
        · intro z hz
          obtain ⟨w, hw, hwz⟩ := Finset.mem_image.mp hz
          have hzw : z = -w := by
            simpa only [neg_one_mul] using hwz.symm
          rw [hzw]
          exact (hneg w r).mpr (((hBfiber w).mp hw).trans hrep.symm)
        · simpa only [coeff] using hcoeffS
        · simpa only [coeff] using hbase r hr0
        · simpa only [coeff] using hbase (-r) (neg_ne_zero.mpr hr0)
        · simpa only [coeff] using hbase s₀ hs₀0
        · intro h
          have hnrB : -r ∈ B :=
            (hBfiber (-r)).mpr (h.symm.trans hrep)
          have hnrN : -r ∈ N := by
            apply Finset.mem_image.mpr
            exact ⟨r, hrB, by simp⟩
          exact (Finset.disjoint_left.mp hBskew hnrB hnrN).elim
        · intro h
          exact (Finset.disjoint_left.mp hSB
            ((hSfiber r).mpr h) hrB).elim
        · intro h
          have hstarS : coeff (-s₀) = coeff s₀ :=
            hcoeffS (-s₀) ((hSstable s₀).mpr hs₀S)
          have hnEq : coeff (-r) = coeff (-s₀) :=
            h.trans hstarS.symm
          exact (Finset.disjoint_left.mp hSB
            ((hSfiber r).mpr ((hneg r s₀).mp hnEq)) hrB).elim
  · let N : Finset (ZMod 7) := PeriodEnergy.dilate (-1) S
    obtain ⟨t, ht0, htS, htN, hntS, hntN, hntt, hcover⟩ :=
      skew_pair_complement S hScard hSzero hSskew
    obtain ⟨r, hr0, hrform⟩ :=
      SmallSevenMaxTwo.skew_pair_normal_form S hScard hSzero hSskew
    have hrS : r ∈ S := by
      rcases hrform with h | h
      · rw [h]
        simp
      · rw [h]
        simp
    have hrep : coeff r = coeff s₀ := (hSfiber r).mp hrS
    have hNcoeff : ∀ z ∈ N, coeff z = coeff (-r) := by
      intro z hz
      obtain ⟨w, hw, hwz⟩ := Finset.mem_image.mp hz
      have hzw : z = -w := by
        simpa only [neg_one_mul] using hwz.symm
      rw [hzw]
      exact (hneg w r).mpr (((hSfiber w).mp hw).trans hrep.symm)
    have hNt : N.card = 2 :=
      (PeriodOrbit.dilate_card_eq (-1 : ZMod 7) (by norm_num) S).trans hScard
    have hNzero : (0 : ZMod 7) ∉ N := by
      intro hz
      obtain ⟨w, hw, hwz⟩ := Finset.mem_image.mp hz
      have hw0 : w = 0 := by simpa using hwz
      exact hSzero (hw0 ▸ hw)
    rcases hrform with hSform | hSform
    · let s : ZMod 7 := 3 * r
      have hrs : r ≠ s := by
        simpa only [s] using ne_three_mul_self r hr0
      have hNform : N = {-r, -s} := by
        dsimp only [N, s, PeriodEnergy.dilate]
        rw [hSform]
        ext z
        simp
      by_cases htcoeff : coeff t = coeff (-t)
      · apply SmallSevenMaxTwo.no_mixed_four_block_fibers
          m hpm f hβ hβ_real hβ_upper ι hM
          S N {t, -t} r s t hr0 hrs (Or.inl rfl)
          hSform hNform (by simp) hScard hNt
          (by simp [hntt.symm])
        · exact negationStable_pair t
        · exact hcover
        · intro z hz
          exact (hcoeffS z hz).trans hrep.symm
        · exact hNcoeff
        · intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · rfl
          · exact htcoeff.symm
        · simpa only [coeff] using hbase r hr0
        · simpa only [coeff] using hbase (-r) (neg_ne_zero.mpr hr0)
        · simpa only [coeff] using hbase t ht0
        · intro h
          have hnrS : -r ∈ S :=
            (hSfiber (-r)).mpr (h.symm.trans hrep)
          have hnrN : -r ∈ N := by
            apply Finset.mem_image.mpr
            exact ⟨r, hrS, by simp⟩
          exact (Finset.disjoint_left.mp hSskew hnrS hnrN).elim
        · intro h
          apply htS
          exact (hSfiber t).mpr (h.symm.trans hrep)
        · intro h
          apply htN
          apply Finset.mem_image.mpr
          refine ⟨-t, ?_, by simp⟩
          apply (hSfiber (-t)).mpr
          have hn : coeff r = coeff (-t) :=
            (hneg r (-t)).mp (by simpa only [neg_neg] using h)
          exact hn.symm.trans hrep
      · apply SmallSevenMaxTwo.no_skew_pairs_and_singletons
          m hpm f hβ hβ_real ι hM S N r t
          (by
            rw [hSform]
            simp)
          (by
            rw [hNform]
            simp)
          hScard hNt hcover
          (by
            intro z hz
            exact (hcoeffS z hz).trans hrep.symm)
          hNcoeff
          (by simpa only [coeff] using hbase r hr0)
          (by simpa only [coeff] using
            (hbase (-r) (neg_ne_zero.mpr hr0)))
          (by simpa only [coeff] using hbase t ht0)
          (by simpa only [coeff] using
            (hbase (-t) (neg_ne_zero.mpr ht0)))
          (by
            intro h
            have hnrS : -r ∈ S :=
              (hSfiber (-r)).mpr (h.symm.trans hrep)
            have hnrN : -r ∈ N := by
              apply Finset.mem_image.mpr
              exact ⟨r, hrS, by simp⟩
            exact (Finset.disjoint_left.mp hSskew hnrS hnrN).elim)
          (by
            intro h
            apply htS
            exact (hSfiber t).mpr (h.symm.trans hrep))
          (by
            intro h
            apply hntS
            exact (hSfiber (-t)).mpr (h.symm.trans hrep))
          (by
            intro h
            apply htN
            apply Finset.mem_image.mpr
            refine ⟨-t, ?_, by simp⟩
            apply (hSfiber (-t)).mpr
            have hn : coeff r = coeff (-t) :=
              (hneg r (-t)).mp (by simpa only [neg_neg] using h)
            exact hn.symm.trans hrep)
          (by
            intro h
            apply hntN
            apply Finset.mem_image.mpr
            refine ⟨t, ?_, by simp⟩
            apply (hSfiber t).mpr
            have hn : coeff r = coeff t :=
              (hneg r t).mp h
            exact hn.symm.trans hrep)
          htcoeff
    · let s : ZMod 7 := 4 * r
      have hrs : r ≠ s := by
        simpa only [s] using ne_four_mul_self r hr0
      have hNform : N = {-r, -s} := by
        dsimp only [N, s, PeriodEnergy.dilate]
        rw [hSform]
        ext z
        simp
      by_cases htcoeff : coeff t = coeff (-t)
      · apply SmallSevenMaxTwo.no_mixed_four_block_fibers
          m hpm f hβ hβ_real hβ_upper ι hM
          S N {t, -t} r s t hr0 hrs (Or.inr rfl)
          hSform hNform (by simp) hScard hNt
          (by simp [hntt.symm])
        · exact negationStable_pair t
        · exact hcover
        · intro z hz
          exact (hcoeffS z hz).trans hrep.symm
        · exact hNcoeff
        · intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · rfl
          · exact htcoeff.symm
        · simpa only [coeff] using hbase r hr0
        · simpa only [coeff] using hbase (-r) (neg_ne_zero.mpr hr0)
        · simpa only [coeff] using hbase t ht0
        · intro h
          have hnrS : -r ∈ S :=
            (hSfiber (-r)).mpr (h.symm.trans hrep)
          have hnrN : -r ∈ N := by
            apply Finset.mem_image.mpr
            exact ⟨r, hrS, by simp⟩
          exact (Finset.disjoint_left.mp hSskew hnrS hnrN).elim
        · intro h
          apply htS
          exact (hSfiber t).mpr (h.symm.trans hrep)
        · intro h
          apply htN
          apply Finset.mem_image.mpr
          refine ⟨-t, ?_, by simp⟩
          apply (hSfiber (-t)).mpr
          have hn : coeff r = coeff (-t) :=
            (hneg r (-t)).mp (by simpa only [neg_neg] using h)
          exact hn.symm.trans hrep
      · apply SmallSevenMaxTwo.no_skew_pairs_and_singletons
          m hpm f hβ hβ_real ι hM S N r t
          (by
            rw [hSform]
            simp)
          (by
            rw [hNform]
            simp)
          hScard hNt hcover
          (by
            intro z hz
            exact (hcoeffS z hz).trans hrep.symm)
          hNcoeff
          (by simpa only [coeff] using hbase r hr0)
          (by simpa only [coeff] using
            (hbase (-r) (neg_ne_zero.mpr hr0)))
          (by simpa only [coeff] using hbase t ht0)
          (by simpa only [coeff] using
            (hbase (-t) (neg_ne_zero.mpr ht0)))
          (by
            intro h
            have hnrS : -r ∈ S :=
              (hSfiber (-r)).mpr (h.symm.trans hrep)
            have hnrN : -r ∈ N := by
              apply Finset.mem_image.mpr
              exact ⟨r, hrS, by simp⟩
            exact (Finset.disjoint_left.mp hSskew hnrS hnrN).elim)
          (by
            intro h
            apply htS
            exact (hSfiber t).mpr (h.symm.trans hrep))
          (by
            intro h
            apply hntS
            exact (hSfiber (-t)).mpr (h.symm.trans hrep))
          (by
            intro h
            apply htN
            apply Finset.mem_image.mpr
            refine ⟨-t, ?_, by simp⟩
            apply (hSfiber (-t)).mpr
            have hn : coeff r = coeff (-t) :=
              (hneg r (-t)).mp (by simpa only [neg_neg] using h)
            exact hn.symm.trans hrep)
          (by
            intro h
            apply hntN
            apply Finset.mem_image.mpr
            refine ⟨t, ?_, by simp⟩
            apply (hSfiber t).mpr
            have hn : coeff r = coeff t := (hneg r t).mp h
            exact hn.symm.trans hrep)
          htcoeff

theorem conclusion_of_full_base_support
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
    (hβ_int : IsIntegral ℤ β)
    (hβ_real : β ∈ NumberField.maximalRealSubfield K)
    (hβ_bounds : 2 < house β ∧ house β < (76 : ℝ) / 33)
    (ι : K →+* ℂ)
    (hM : (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
      ∑ u : K ≃ₐ[ℚ] K, ‖ι (u β)‖ ^ 2 < (39 : ℝ) / 10)
    (g a b c : K ≃ₐ[ℚ] K)
    (hg : g β ≠ β) (ha : a β ≠ β) (hag : a β ≠ g β)
    (hb : b β ≠ β) (hbg : b β ≠ g β) (hba : b β ≠ a β)
    (hc : c β ≠ β) (hcg : c β ≠ g β)
    (hca : c β ≠ a β) (hcb : c β ≠ b β)
    (hDcard :
      (SmallSquarefree.baseSupport (K := K) 7 m f).card = 6) :
    β ∈ Cassels.lowerCyclotomicField (K := K) 7 m ∨
      house β ≤ 2 ∨
      house β = 1 + 2 * Real.cos (2 * Real.pi / 7) := by
  classical
  let coeff : ZMod 7 → K :=
    Cassels.squarefreeCoeff (K := K) 7 m f
  let D : Finset (ZMod 7) :=
    SmallSquarefree.baseSupport (K := K) 7 m f
  have hM15 :
      (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
          ∑ u : K ≃ₐ[ℚ] K, ‖ι (u β)‖ ^ 2 < (15 : ℝ) / 4 := by
    rw [Cassels.absolute_moment_eq_normalized_second_moment_of_real
      (7 * m) hβ_real ι]
    exact
      SmallFiveLog.normalized_second_moment_lt_15_div_4_of_five_images
        (7 * m) hβ_int hβ_real hβ_bounds.2 ι g a b c
          hg ha hag hb hbg hba hc hcg hca hcb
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
  have hDall : D = (Finset.univ : Finset (ZMod 7)).erase 0 :=
    Finset.eq_of_subset_of_card_le hDsub
      (by
        rw [hEraseCard]
        dsimp only [D]
        rw [hDcard])
  have hbase : ∀ x : ZMod 7, x ≠ 0 → coeff x ≠ coeff 0 := by
    intro x hx
    have hxD : x ∈ D := by
      rw [hDall]
      simp [hx]
    simpa only [D, SmallSquarefree.baseSupport, Finset.mem_filter,
      Finset.mem_univ, true_and, coeff] using hxD
  have hneg : ∀ x y : ZMod 7,
      coeff (-x) = coeff (-y) ↔ coeff x = coeff y := by
    intro x y
    simpa only [coeff] using
      Cassels.squarefreeCoeff_neg_eq_iff_of_real
        7 m hpm f hβ hβ_real x y
  have hnoninj : ¬Function.Injective coeff := by
    simpa only [coeff] using
      SmallSquarefree.seven_squarefreeCoeff_not_injective_of_moment_lt_39_div_10
        m hpm f hβ ι hM
  obtain ⟨r, S, hrS, hStwo, hSzero, hSfiber, hmax, hshape⟩ :=
    SmallSevenFibers.maximal_collision_fiber_cases
      coeff hbase hneg hnoninj
  rcases hshape with ⟨hSstable, hcards⟩ | ⟨hSskew, hcards⟩
  · rcases hcards with hScard | hScard | hScard
    · exact (no_maximal_pair_fiber
        m hpm f hβ hβ_real hβ_bounds.2 ι hM15 hbase hneg
          (SmallSevenFull.seven_unequal_coefficient_pair_card_le_thirty_eight
            m hpm f hβ ι hM15)
          S r hrS hScard hSzero
          (by simpa only [coeff] using hSfiber)
          (by
            intro x
            have hx := hmax x
            rw [hScard] at hx
            simpa only [coeff] using hx)
          (Or.inl hSstable)).elim
    · exact SmallSevenFibers.conclusion_of_stable_four_fiber
        m hpm f hβ hβ_int hβ_real hβ_bounds ι hM15
          S hScard hSzero hSstable r hrS
          (by simpa only [coeff] using hSfiber)
          (by simpa only [coeff] using hbase)
    · left
      apply SmallSquarefree.mem_lower_of_baseSupport_uniform_on_all_nonzero
        7 m hpm f hβ hDcard r
      intro x hx
      have hSall :
          S = (Finset.univ : Finset (ZMod 7)).erase 0 := by
        apply Finset.eq_of_subset_of_card_le
        · intro z hz
          exact Finset.mem_erase.mpr
            ⟨fun h => hSzero (h ▸ hz), Finset.mem_univ z⟩
        · rw [hEraseCard, hScard]
      have hxD : x ∈ D := by simpa only [D] using hx
      have hxS : x ∈ S := by
        rw [hSall, ← hDall]
        exact hxD
      have heq : coeff x = coeff r := (hSfiber x).mp hxS
      simpa only [coeff] using congrArg (fun z : K => z - coeff 0) heq
  · rcases hcards with ⟨hScard, hScomp⟩ | hScard
    · have hSsub : S ⊆ D := by
        intro x hx
        rw [hDall]
        exact Finset.mem_erase.mpr
          ⟨fun h => hSzero (h ▸ hx), Finset.mem_univ x⟩
      have hcross : coeff (-r) ≠ coeff r := by
        intro heq
        have hnrS : -r ∈ S := (hSfiber (-r)).mpr heq
        have hnrN : -r ∈ PeriodEnergy.dilate (-1) S := by
          apply Finset.mem_image.mpr
          exact ⟨r, hrS, by simp⟩
        exact (Finset.disjoint_left.mp hSskew hnrS hnrN).elim
      have hroot_neg :
          IsOfFinOrder (coeff (-r) - coeff r) := by
        simpa only [coeff] using
          SmallSevenExceptional.skew_three_difference_isOfFinOrder
            m hpm f hβ hβ_real hβ_bounds.2 ι hM15
              r S hrS hScard hSzero
              hScomp
              (by
                intro x hx
                simpa only [coeff] using (hSfiber x).mp hx)
              (hbase r (fun h => hSzero (h ▸ hrS)))
              hcross
      have hroot : IsOfFinOrder (coeff r - coeff (-r)) := by
        have h :=
          (Cassels.finOrder_neg_one (K := K)).mul hroot_neg
        simpa only [neg_one_mul, neg_sub] using h
      exact (SmallSevenSkewPhase.no_five_images_of_skew_three
        m hpm f hβ hβ_real hβ_bounds.2 hDcard r S hrS
          hScard hSzero hScomp
          (by simpa only [D] using hSsub)
          (by
            intro x hx
            simpa only [coeff] using (hSfiber x).mp hx)
          (by simpa only [coeff] using hroot)
          g a b c hg ha hag hb hbg hba hc hcg hca hcb).elim
    · exact (no_maximal_pair_fiber
        m hpm f hβ hβ_real hβ_bounds.2 ι hM15 hbase hneg
          (SmallSevenFull.seven_unequal_coefficient_pair_card_le_thirty_eight
            m hpm f hβ ι hM15)
          S r hrS hScard hSzero
          (by simpa only [coeff] using hSfiber)
          (by
            intro x
            have hx := hmax x
            rw [hScard] at hx
            simpa only [coeff] using hx)
          (Or.inr hSskew)).elim

end Submission.SmallSevenComplete
