import Submission.SmallOddSquarefree
import Submission.SmallSevenFull
import Submission.SmallSevenMixed

namespace Submission.SmallSevenFibers

open NumberField
open scoped ZMod

set_option maxHeartbeats 1000000

lemma no_three_pairwise_root_differences_of_real
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    {x₀ x₁ x₂ : K}
    (h₀₁ : IsOfFinOrder (x₁ - x₀))
    (h₀₂ : IsOfFinOrder (x₂ - x₀))
    (h₁₂ : IsOfFinOrder (x₁ - x₂))
    (h₀₁real : x₁ - x₀ ∈ NumberField.maximalRealSubfield K)
    (h₀₂real : x₂ - x₀ ∈ NumberField.maximalRealSubfield K)
    (h₁₂real : x₁ - x₂ ∈ NumberField.maximalRealSubfield K) :
    False := by
  let ι : K →+* ℂ :=
    Classical.choice (inferInstance : Nonempty (K →+* ℂ))
  rcases Cassels.eq_one_or_neg_one_of_isOfFinOrder_of_real
      h₀₁real h₀₁ ι with h₀₁eq | h₀₁eq <;>
    rcases Cassels.eq_one_or_neg_one_of_isOfFinOrder_of_real
      h₀₂real h₀₂ ι with h₀₂eq | h₀₂eq <;>
    rcases Cassels.eq_one_or_neg_one_of_isOfFinOrder_of_real
      h₁₂real h₁₂ ι with h₁₂eq | h₁₂eq
  all_goals
    have hzero :
        (x₁ - x₀) - (x₂ - x₀) - (x₁ - x₂) = 0 := by ring
    rw [h₀₁eq, h₀₂eq, h₁₂eq] at hzero
    norm_num at hzero

lemma eq_zero_or_eq_add_of_unit_triangles
    {x y z : ℂ}
    (hx : Complex.normSq x = 1)
    (hy : Complex.normSq y = 1)
    (hxy : Complex.normSq (x - y) = 1)
    (hzx : Complex.normSq (z - x) = 1)
    (hzy : Complex.normSq (z - y) = 1) :
    z = 0 ∨ z = x + y := by
  let R : ℝ := z.re ^ 2 + z.im ^ 2
  let xy : ℝ := x.re * y.re + x.im * y.im
  let xz : ℝ := x.re * z.re + x.im * z.im
  let yz : ℝ := y.re * z.re + y.im * z.im
  have hx' : x.re ^ 2 + x.im ^ 2 = 1 := by
    simpa only [Complex.normSq_apply, pow_two] using hx
  have hy' : y.re ^ 2 + y.im ^ 2 = 1 := by
    simpa only [Complex.normSq_apply, pow_two] using hy
  have hxy' :
      (x.re - y.re) ^ 2 + (x.im - y.im) ^ 2 = 1 := by
    simpa only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      pow_two]
      using hxy
  have hzx' :
      (z.re - x.re) ^ 2 + (z.im - x.im) ^ 2 = 1 := by
    simpa only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      pow_two]
      using hzx
  have hzy' :
      (z.re - y.re) ^ 2 + (z.im - y.im) ^ 2 = 1 := by
    simpa only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      pow_two]
      using hzy
  have hxy_dot : xy = (1 : ℝ) / 2 := by
    dsimp only [xy]
    nlinarith [hx', hy', hxy']
  have hxz_dot : xz = R / 2 := by
    dsimp only [xz, R]
    nlinarith [hx', hzx']
  have hyz_dot : yz = R / 2 := by
    dsimp only [yz, R]
    nlinarith [hy', hzy']
  have hgram :
      (x.re ^ 2 + x.im ^ 2) *
            (y.re ^ 2 + y.im ^ 2) * R +
          2 * xy * xz * yz -
          (x.re ^ 2 + x.im ^ 2) * yz ^ 2 -
          (y.re ^ 2 + y.im ^ 2) * xz ^ 2 -
          R * xy ^ 2 = 0 := by
    dsimp only [R, xy, xz, yz]
    ring
  rw [hx', hy', hxy_dot, hxz_dot, hyz_dot] at hgram
  have hfactor : R * (3 - R) = 0 := by
    nlinarith
  rcases mul_eq_zero.mp hfactor with hR | hR
  · left
    apply Complex.normSq_eq_zero.mp
    simpa only [Complex.normSq_apply, R, pow_two] using hR
  · right
    have hReq : R = 3 := by linarith
    apply sub_eq_zero.mp
    apply Complex.normSq_eq_zero.mp
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.add_re, Complex.add_im]
    dsimp only [R, xy, xz, yz] at hReq hxy_dot hxz_dot hyz_dot
    nlinarith [hx', hy']

theorem no_five_points_with_two_unit_triangle_apices
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    {x₀ x₁ x₂ y₁ y₂ : K}
    (hy₁₀ : y₁ ≠ x₀) (hy₂₀ : y₂ ≠ x₀) (hy₁₂ : y₁ ≠ y₂)
    (h₁₀ : IsOfFinOrder (x₁ - x₀))
    (h₂₀ : IsOfFinOrder (x₂ - x₀))
    (h₁₂ : IsOfFinOrder (x₁ - x₂))
    (hy₁₁ : IsOfFinOrder (y₁ - x₁))
    (hy₁₂' : IsOfFinOrder (y₁ - x₂))
    (hy₂₁ : IsOfFinOrder (y₂ - x₁))
    (hy₂₂ : IsOfFinOrder (y₂ - x₂)) :
    False := by
  let ι : K →+* ℂ :=
    Classical.choice (inferInstance : Nonempty (K →+* ℂ))
  let x : ℂ := ι (x₁ - x₀)
  let y : ℂ := ι (x₂ - x₀)
  let z₁ : ℂ := ι (y₁ - x₀)
  let z₂ : ℂ := ι (y₂ - x₀)
  have hnormSq (u : K) (hu : IsOfFinOrder u) :
      Complex.normSq (ι u) = 1 := by
    rw [Complex.normSq_eq_norm_sq,
      RootGeometry.embedding_norm_eq_one_of_isOfFinOrder ι hu]
    norm_num
  have hx : Complex.normSq x = 1 := hnormSq _ h₁₀
  have hy : Complex.normSq y = 1 := hnormSq _ h₂₀
  have hxy : Complex.normSq (x - y) = 1 := by
    rw [show x - y = ι (x₁ - x₂) by
      dsimp only [x, y]
      simp only [map_sub]
      ring]
    exact hnormSq _ h₁₂
  have hz₁x : Complex.normSq (z₁ - x) = 1 := by
    rw [show z₁ - x = ι (y₁ - x₁) by
      dsimp only [z₁, x]
      simp only [map_sub]
      ring]
    exact hnormSq _ hy₁₁
  have hz₁y : Complex.normSq (z₁ - y) = 1 := by
    rw [show z₁ - y = ι (y₁ - x₂) by
      dsimp only [z₁, y]
      simp only [map_sub]
      ring]
    exact hnormSq _ hy₁₂'
  have hz₂x : Complex.normSq (z₂ - x) = 1 := by
    rw [show z₂ - x = ι (y₂ - x₁) by
      dsimp only [z₂, x]
      simp only [map_sub]
      ring]
    exact hnormSq _ hy₂₁
  have hz₂y : Complex.normSq (z₂ - y) = 1 := by
    rw [show z₂ - y = ι (y₂ - x₂) by
      dsimp only [z₂, y]
      simp only [map_sub]
      ring]
    exact hnormSq _ hy₂₂
  have hz₁_ne : z₁ ≠ 0 := by
    intro hz
    apply hy₁₀
    apply sub_eq_zero.mp
    apply ι.injective
    simpa only [z₁, map_zero] using hz
  have hz₂_ne : z₂ ≠ 0 := by
    intro hz
    apply hy₂₀
    apply sub_eq_zero.mp
    apply ι.injective
    simpa only [z₂, map_zero] using hz
  have hz₁ := eq_zero_or_eq_add_of_unit_triangles
    hx hy hxy hz₁x hz₁y
  have hz₂ := eq_zero_or_eq_add_of_unit_triangles
    hx hy hxy hz₂x hz₂y
  rcases hz₁ with hz₁ | hz₁
  · exact hz₁_ne hz₁
  rcases hz₂ with hz₂ | hz₂
  · exact hz₂_ne hz₂
  apply hy₁₂
  apply sub_eq_zero.mp
  apply ι.injective
  simp only [map_sub, map_zero]
  dsimp only [z₁, z₂] at hz₁ hz₂
  simp only [map_sub] at hz₁ hz₂
  linear_combination hz₁ - hz₂

theorem collision_fiber_cases
    {α : Type*} [DecidableEq α] (coeff : ZMod 7 → α)
    (hzero : ∀ r : ZMod 7, r ≠ 0 → coeff r ≠ coeff 0)
    (hneg : ∀ r s : ZMod 7,
      coeff (-r) = coeff (-s) ↔ coeff r = coeff s)
    (x y : ZMod 7) (hxy : x ≠ y) (heq : coeff x = coeff y) :
    ∃ r : ZMod 7, ∃ S : Finset (ZMod 7),
      r ∈ S ∧ coeff r = coeff x ∧ 2 ≤ S.card ∧
      (0 : ZMod 7) ∉ S ∧
      (∀ s : ZMod 7, s ∈ S ↔ coeff s = coeff r) ∧
      ((PeriodEnergy.NegationStable S ∧
          (S.card = 2 ∨ S.card = 4 ∨ S.card = 6)) ∨
        (Disjoint S (PeriodEnergy.dilate (-1) S) ∧
          ((S.card = 3 ∧
              PeriodEnergy.dilate (-1) S =
                Finset.univ \ insert 0 S) ∨
            S.card = 2))) := by
  classical
  letI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have hx0 : x ≠ 0 := by
    intro hx
    subst x
    have hy0 : y ≠ 0 := by simpa using hxy.symm
    exact hzero y hy0 heq.symm
  have hy0 : y ≠ 0 := by
    intro hy
    subst y
    exact hzero x hx0 heq
  let r : ZMod 7 := x
  let S : Finset (ZMod 7) :=
    Finset.univ.filter fun s => coeff s = coeff r
  let N : Finset (ZMod 7) := PeriodEnergy.dilate (-1) S
  have hrS : r ∈ S := by simp [S]
  have hyS : y ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, r]
    exact heq.symm
  have hScard : 2 ≤ S.card := by
    have hsub : ({r, y} : Finset (ZMod 7)) ⊆ S := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hrS
      · exact hyS
    have hcard := Finset.card_le_card hsub
    have hry : r ≠ y := by simpa only [r] using hxy
    simpa [hry] using hcard
  have hzeroS : (0 : ZMod 7) ∉ S := by
    intro h0S
    have heq0 : coeff 0 = coeff r :=
      (Finset.mem_filter.mp h0S).2
    exact hzero r (by simpa only [r] using hx0) heq0.symm
  have hcoeffS : ∀ s ∈ S, coeff s = coeff r := by
    intro s hs
    exact (Finset.mem_filter.mp hs).2
  have hcoeffS_iff (s : ZMod 7) : s ∈ S ↔ coeff s = coeff r := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
  have hNcard : N.card = S.card := by
    exact PeriodOrbit.dilate_card_eq
      (-1 : ZMod 7) (by norm_num) S
  have hNmem (z : ZMod 7) : z ∈ N ↔ coeff z = coeff (-r) := by
    constructor
    · intro hz
      obtain ⟨s, hs, hsz⟩ := Finset.mem_image.mp hz
      have hzs : z = -s := by
        simpa only [neg_one_mul] using hsz.symm
      rw [hzs]
      exact (hneg s r).mpr (hcoeffS s hs)
    · intro hz
      apply Finset.mem_image.mpr
      refine ⟨-z, ?_, by simp⟩
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      have h := (hneg z (-r)).mpr hz
      simpa only [neg_neg] using h
  refine ⟨r, S, hrS, rfl, hScard, hzeroS, hcoeffS_iff, ?_⟩
  by_cases hstable : coeff (-r) = coeff r
  · left
    have hSneg : PeriodEnergy.NegationStable S := by
      intro z
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      have h := hneg z r
      rw [hstable] at h
      exact h
    refine ⟨hSneg, ?_⟩
    exact SmallSquarefree.baseSupport_card_cases_seven
      S hSneg hzeroS ⟨r, hrS⟩
  · right
    have hSN : Disjoint S N := by
      rw [Finset.disjoint_left]
      intro z hzS hzN
      apply hstable
      exact ((hNmem z).mp hzN).symm.trans (hcoeffS z hzS)
    refine ⟨hSN, ?_⟩
    have hzeroN : (0 : ZMod 7) ∉ N := by
      intro h0N
      have heq0 : coeff 0 = coeff (-r) := (hNmem 0).mp h0N
      exact hzero (-r) (neg_ne_zero.mpr
        (by simpa only [r] using hx0)) heq0.symm
    have hUNsub :
        S ∪ N ⊆ (Finset.univ : Finset (ZMod 7)).erase 0 := by
      intro z hz
      apply Finset.mem_erase.mpr
      refine ⟨?_, Finset.mem_univ z⟩
      intro hz0
      subst z
      rcases Finset.mem_union.mp hz with hzS | hzN
      · exact hzeroS hzS
      · exact hzeroN hzN
    have hUNcard_le : (S ∪ N).card ≤ 6 := by
      have hcard := Finset.card_le_card hUNsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : ZMod 7)),
        Finset.card_univ] at hcard
      norm_num at hcard
      exact hcard
    have hScard_le : S.card ≤ 3 := by
      rw [Finset.card_union_of_disjoint hSN, hNcard] at hUNcard_le
      omega
    have hcases : S.card = 2 ∨ S.card = 3 := by omega
    rcases hcases with htwo | hthree
    · exact Or.inr htwo
    · left
      refine ⟨hthree, ?_⟩
      have hNsub :
          N ⊆ Finset.univ \ insert (0 : ZMod 7) S := by
        intro z hzN
        apply Finset.mem_sdiff.mpr
        refine ⟨Finset.mem_univ z, ?_⟩
        intro hz
        simp only [Finset.mem_insert] at hz
        rcases hz with rfl | hzS
        · exact hzeroN hzN
        · exact (Finset.disjoint_left.mp hSN hzS hzN).elim
      apply Finset.eq_of_subset_of_card_le hNsub
      have hInsertCard : (insert (0 : ZMod 7) S).card = 4 := by
        rw [Finset.card_insert_of_notMem hzeroS, hthree]
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_univ, hInsertCard, hNcard, hthree]
      norm_num

theorem maximal_collision_fiber_cases
    {α : Type*} [DecidableEq α] (coeff : ZMod 7 → α)
    (hzero : ∀ r : ZMod 7, r ≠ 0 → coeff r ≠ coeff 0)
    (hneg : ∀ r s : ZMod 7,
      coeff (-r) = coeff (-s) ↔ coeff r = coeff s)
    (hnoninj : ¬Function.Injective coeff) :
    ∃ r : ZMod 7, ∃ S : Finset (ZMod 7),
      r ∈ S ∧ 2 ≤ S.card ∧ (0 : ZMod 7) ∉ S ∧
      (∀ s : ZMod 7, s ∈ S ↔ coeff s = coeff r) ∧
      (∀ x : ZMod 7,
        (Finset.univ.filter fun y => coeff y = coeff x).card ≤ S.card) ∧
      ((PeriodEnergy.NegationStable S ∧
          (S.card = 2 ∨ S.card = 4 ∨ S.card = 6)) ∨
        (Disjoint S (PeriodEnergy.dilate (-1) S) ∧
          ((S.card = 3 ∧
              PeriodEnergy.dilate (-1) S =
                Finset.univ \ insert 0 S) ∨
            S.card = 2))) := by
  classical
  let fiber : ZMod 7 → Finset (ZMod 7) := fun x =>
    Finset.univ.filter fun y => coeff y = coeff x
  let cards : Finset ℕ :=
    Finset.univ.image fun x : ZMod 7 => (fiber x).card
  have hcards : cards.Nonempty := by
    refine ⟨(fiber 0).card, ?_⟩
    exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
  let k : ℕ := cards.max' hcards
  have hk_mem : k ∈ cards := Finset.max'_mem cards hcards
  obtain ⟨r, -, hrk⟩ := Finset.mem_image.mp hk_mem
  have hmax (x : ZMod 7) : (fiber x).card ≤ (fiber r).card := by
    have hxmem : (fiber x).card ∈ cards :=
      Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩
    have hxle : (fiber x).card ≤ k := Finset.le_max' cards _ hxmem
    rw [hrk]
    exact hxle
  rw [Function.Injective] at hnoninj
  push Not at hnoninj
  obtain ⟨x, y, heq, hxy⟩ := hnoninj
  have hxy_sub : ({x, y} : Finset (ZMod 7)) ⊆ fiber x := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · simp [fiber]
    · simp [fiber, heq.symm]
  have hxy_card : ({x, y} : Finset (ZMod 7)).card = 2 := by
    simp [hxy]
  have hr_two : 2 ≤ (fiber r).card := by
    calc
      2 = ({x, y} : Finset (ZMod 7)).card := hxy_card.symm
      _ ≤ (fiber x).card := Finset.card_le_card hxy_sub
      _ ≤ (fiber r).card := hmax x
  have hr_one : 1 < (fiber r).card := by omega
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hr_one
  have hu_eq : coeff u = coeff r :=
    (Finset.mem_filter.mp hu).2
  have hv_eq : coeff v = coeff r :=
    (Finset.mem_filter.mp hv).2
  obtain ⟨r', S, hr'S, hr'u, hScard, hzeroS, hcoeffS, hcases⟩ :=
    collision_fiber_cases coeff hzero hneg u v huv
      (hu_eq.trans hv_eq.symm)
  have hr'r : coeff r' = coeff r := hr'u.trans hu_eq
  have hSr : S = fiber r := by
    ext z
    rw [hcoeffS z]
    simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hz => hz.trans hr'r, fun hz => hz.trans hr'r.symm⟩
  refine ⟨r', S, hr'S, hScard, hzeroS, hcoeffS, ?_, hcases⟩
  intro z
  rw [hSr]
  simpa only [fiber] using hmax z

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

private lemma sum_three_disjoint_pairwise
    {I : Type*} [Fintype I] [DecidableEq I]
    (moment : I → I → ℝ) (P Q R : Finset (I × I))
    (hPQ : Disjoint P Q) (hPR : Disjoint P R) (hQR : Disjoint Q R)
    (hnonneg : ∀ r s, 0 ≤ moment r s) :
    (∑ z ∈ P, moment z.1 z.2) +
        (∑ z ∈ Q, moment z.1 z.2) +
          ∑ z ∈ R, moment z.1 z.2 ≤
      ∑ r : I, ∑ s : I, moment r s := by
  have hPQR : Disjoint (P ∪ Q) R :=
    Finset.disjoint_union_left.mpr ⟨hPR, hQR⟩
  rw [← Finset.sum_union hPQ, ← Finset.sum_union hPQR]
  calc
    ∑ z ∈ P ∪ Q ∪ R, moment z.1 z.2 ≤
        ∑ z ∈ (Finset.univ : Finset (I × I)), moment z.1 z.2 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      intro z _ _
      exact hnonneg z.1 z.2
    _ = ∑ r : I, ∑ s : I, moment r s := by
      rw [Fintype.sum_prod_type]

private lemma zmod_seven_neg_ne_self {x : ZMod 7} (hx : x ≠ 0) :
    -x ≠ x := by
  revert x
  decide

theorem stable_four_cross_difference_moment_lt_two
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    [DecidableEq K]
    (m : ℕ) [NeZero m] [Fact (Nat.Prime 7)]
    [IsCyclotomicExtension {7 * m} ℚ K]
    (hpm : Nat.Coprime 7 m)
    {β : K} (f : Polynomial ℤ)
    (hβ : ∑ t ∈ Finset.range 7,
        IsCyclotomicExtension.zeta (7 * m) ℚ K ^ t *
          (CyclotomicRepresentation.residuePart 7 t f).eval₂
            (algebraMap ℤ K)
            (IsCyclotomicExtension.zeta (7 * m) ℚ K ^ 7) = β)
    (hβ_real : β ∈ NumberField.maximalRealSubfield K)
    (ι : K →+* ℂ)
    (hM : (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
      ∑ g : K ≃ₐ[ℚ] K, ‖ι (g β)‖ ^ 2 < (15 : ℝ) / 4)
    (S : Finset (ZMod 7)) (hScard : S.card = 4)
    (hSzero : (0 : ZMod 7) ∉ S)
    (hSneg : PeriodEnergy.NegationStable S)
    (s₀ r : ZMod 7) (hs₀ : s₀ ∈ S) (hr0 : r ≠ 0)
    (hrS : r ∉ S)
    (hfiber : ∀ x : ZMod 7, x ∈ S ↔
      Cassels.squarefreeCoeff (K := K) 7 m f x =
        Cassels.squarefreeCoeff (K := K) 7 m f s₀)
    (hbase : ∀ x : ZMod 7, x ≠ 0 →
      Cassels.squarefreeCoeff (K := K) 7 m f x ≠
        Cassels.squarefreeCoeff (K := K) 7 m f 0) :
    (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
        ∑ g : K ≃ₐ[ℚ] K,
          ‖ι (g
            (Cassels.squarefreeCoeff (K := K) 7 m f r -
              Cassels.squarefreeCoeff (K := K) 7 m f s₀))‖ ^ 2 < 2 := by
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
  let R : Finset (ZMod 7) := {r, -r}
  let P : Finset (ZMod 7 × ZMod 7) :=
    Z.product S ∪ S.product Z
  let Q : Finset (ZMod 7 × ZMod 7) :=
    S.product R ∪ R.product S
  let U : Finset (ZMod 7 × ZMod 7) :=
    Z.product R ∪ R.product Z
  let a : ℝ := moment s₀ 0
  let b : ℝ := moment r s₀
  let c : ℝ := moment r 0
  have hcoeffS (x : ZMod 7) (hx : x ∈ S) : coeff x = coeff s₀ := by
    simpa only [coeff] using (hfiber x).mp hx
  have hs₀0 : s₀ ≠ 0 := by
    intro hs
    subst s₀
    exact hSzero hs₀
  have hsr : coeff r ≠ coeff s₀ := by
    intro h
    exact hrS ((hfiber r).mpr (by simpa only [coeff] using h))
  have hs0 : coeff s₀ ≠ coeff 0 := by
    simpa only [coeff] using hbase s₀ hs₀0
  have hrbase : coeff r ≠ coeff 0 := by
    simpa only [coeff] using hbase r hr0
  have hnr_ne_r : -r ≠ r := zmod_seven_neg_ne_self hr0
  have hnrS : -r ∉ S := by
    intro h
    exact hrS ((hSneg r).mp h)
  have hRcard : R.card = 2 := by
    simp [R, hnr_ne_r.symm]
  have hRzero : (0 : ZMod 7) ∉ R := by
    simp [R, hr0, hr0.symm]
  have hZS : Disjoint Z S := by
    simp only [Z, Finset.disjoint_singleton_left]
    exact hSzero
  have hZR : Disjoint Z R := by
    simp only [Z, Finset.disjoint_singleton_left]
    exact hRzero
  have hSR : Disjoint S R := by
    rw [Finset.disjoint_left]
    intro x hxS hxR
    simp only [R, Finset.mem_insert, Finset.mem_singleton] at hxR
    rcases hxR with rfl | rfl
    · exact hrS hxS
    · exact hnrS hxS
  obtain ⟨hPU, hPQ, hUQ⟩ :=
    cross_pairs_pairwise_disjoint Z S R hZS hZR hSR
  have hQU : Disjoint Q U := by
    simpa only [Q, U] using hUQ.symm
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
  have hPsum : ∑ z ∈ P, moment z.1 z.2 = 8 * a := by
    have h := sum_cross_pairs_eq_constant moment Z S hZS a
      (by
        intro z hz x hx
        have hz0 : z = 0 := Finset.mem_singleton.mp hz
        subst z
        rw [hsymm]
        dsimp only [a, moment]
        rw [hcoeffS x hx])
      (by
        intro x hx z hz
        have hz0 : z = 0 := Finset.mem_singleton.mp hz
        subst z
        dsimp only [a, moment]
        rw [hcoeffS x hx])
    change ∑ z ∈ Z.product S ∪ S.product Z,
      moment z.1 z.2 = 8 * a
    rw [hScard] at h
    norm_num [Z] at h ⊢
    exact h
  have hQsum : ∑ z ∈ Q, moment z.1 z.2 = 16 * b := by
    have hconst (x : ZMod 7) (hx : x ∈ S)
        (y : ZMod 7) (hy : y ∈ R) : moment x y = b := by
      simp only [R, Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · rw [hsymm]
        dsimp only [b, moment]
        rw [hcoeffS x hx]
      · have hns₀S : -s₀ ∈ S := (hSneg s₀).mpr hs₀
        calc
          moment x (-r) = moment (-s₀) (-r) := by
            dsimp only [moment]
            rw [hcoeffS x hx, hcoeffS (-s₀) hns₀S]
          _ = moment s₀ r := hnegmoment s₀ r
          _ = b := by
            rw [hsymm]
    have h := sum_cross_pairs_eq_constant moment S R hSR b
      hconst (fun y hy x hx => (hsymm y x).trans (hconst x hx y hy))
    change ∑ z ∈ S.product R ∪ R.product S,
      moment z.1 z.2 = 16 * b
    rw [hScard, hRcard] at h
    norm_num at h ⊢
    exact h
  have hUsum : ∑ z ∈ U, moment z.1 z.2 = 4 * c := by
    have hconst (y : ZMod 7) (hy : y ∈ R) : moment y 0 = c := by
      simp only [R, Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · rfl
      · simpa only [neg_zero] using hnegmoment r 0
    have h := sum_cross_pairs_eq_constant moment Z R hZR c
      (by
        intro z hz y hy
        have hz0 : z = 0 := Finset.mem_singleton.mp hz
        subst z
        exact (hsymm 0 y).trans (hconst y hy))
      (by
        intro y hy z hz
        have hz0 : z = 0 := Finset.mem_singleton.mp hz
        subst z
        exact hconst y hy)
    change ∑ z ∈ Z.product R ∪ R.product Z,
      moment z.1 z.2 = 4 * c
    rw [hRcard] at h
    norm_num [Z] at h ⊢
    exact h
  have hnonneg (x y : ZMod 7) : 0 ≤ moment x y := by
    dsimp only [moment]
    positivity
  have hsubset :
      (∑ z ∈ P, moment z.1 z.2) +
          (∑ z ∈ Q, moment z.1 z.2) +
            ∑ z ∈ U, moment z.1 z.2 ≤
        ∑ x : ZMod 7, ∑ y : ZMod 7, moment x y :=
    sum_three_disjoint_pairwise moment P Q U hPQ hPU hQU hnonneg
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
  have habc : 8 * a + 16 * b + 4 * c < 45 := by
    rw [hPsum, hQsum, hUsum] at hsubset
    linarith
  have ha : 1 ≤ a := by
    dsimp only [a, moment]
    exact OrbitMoments.one_le_absolute_second_moment
      ((Cassels.squarefreeCoeff_isIntegral (K := K) 7 m f s₀).sub
        (Cassels.squarefreeCoeff_isIntegral (K := K) 7 m f 0))
      (sub_ne_zero.mpr hs0) ι
  have hb : 1 ≤ b := by
    dsimp only [b, moment]
    exact OrbitMoments.one_le_absolute_second_moment
      ((Cassels.squarefreeCoeff_isIntegral (K := K) 7 m f r).sub
        (Cassels.squarefreeCoeff_isIntegral (K := K) 7 m f s₀))
      (sub_ne_zero.mpr hsr) ι
  have hc : 1 ≤ c := by
    dsimp only [c, moment]
    exact OrbitMoments.one_le_absolute_second_moment
      ((Cassels.squarefreeCoeff_isIntegral (K := K) 7 m f r).sub
        (Cassels.squarefreeCoeff_isIntegral (K := K) 7 m f 0))
      (sub_ne_zero.mpr hrbase) ι
  have hb_lt : b < 2 := by
    by_cases hrr : coeff (-r) = coeff r
    · by_contra hb_not
      push Not at hb_not
      have ha_lt : a < (3 : ℝ) / 2 := by nlinarith
      have hc_lt : c < (3 : ℝ) / 2 := by nlinarith
      have hAroot : IsOfFinOrder (coeff s₀ - coeff 0) := by
        apply Cassels.isOfFinOrder_of_absolute_moment_lt_three_halves
          (7 * m)
          ((Cassels.squarefreeCoeff_isIntegral (K := K) 7 m f s₀).sub
            (Cassels.squarefreeCoeff_isIntegral (K := K) 7 m f 0))
          (sub_ne_zero.mpr hs0) ι
        simpa only [a, moment, G] using ha_lt
      have hCroot : IsOfFinOrder (coeff r - coeff 0) := by
        apply Cassels.isOfFinOrder_of_absolute_moment_lt_three_halves
          (7 * m)
          ((Cassels.squarefreeCoeff_isIntegral (K := K) 7 m f r).sub
            (Cassels.squarefreeCoeff_isIntegral (K := K) 7 m f 0))
          (sub_ne_zero.mpr hrbase) ι
        simpa only [c, moment, G] using hc_lt
      have hAreal :
          coeff s₀ - coeff 0 ∈ NumberField.maximalRealSubfield K := by
        rw [NumberField.mem_maximalRealSubfield_iff]
        intro φ
        have hstar :=
          Cassels.star_embedding_squarefreeCoeff_sub_eq_neg_of_real
            7 m hpm f hβ hβ_real φ s₀ 0
        have hns₀S : -s₀ ∈ S := (hSneg s₀).mpr hs₀
        simpa only [coeff, neg_zero, hcoeffS (-s₀) hns₀S] using hstar
      have hCreal :
          coeff r - coeff 0 ∈ NumberField.maximalRealSubfield K := by
        rw [NumberField.mem_maximalRealSubfield_iff]
        intro φ
        have hstar :=
          Cassels.star_embedding_squarefreeCoeff_sub_eq_neg_of_real
            7 m hpm f hβ hβ_real φ r 0
        simpa only [coeff, neg_zero, hrr] using hstar
      let φ : K →+* ℂ :=
        Classical.choice (inferInstance : Nonempty (K →+* ℂ))
      rcases Cassels.eq_one_or_neg_one_of_isOfFinOrder_of_real
          hAreal hAroot φ with hA | hA
      · rcases Cassels.eq_one_or_neg_one_of_isOfFinOrder_of_real
            hCreal hCroot φ with hC | hC
        · apply hsr
          linear_combination hC - hA
        · have hcross : coeff r - coeff s₀ = (-2 : ℤ) := by
            rw [show coeff r - coeff s₀ =
              (coeff r - coeff 0) - (coeff s₀ - coeff 0) by ring,
              hA, hC]
            norm_num
          have htwo :=
            Cassels.absolute_moment_intCast (K := K) (-2) ι
          have hb_four : b = 4 := by
            dsimp only [b, moment]
            rw [hcross]
            calc
              (Fintype.card G : ℝ)⁻¹ *
                    ∑ g : G, ‖ι (g ((-2 : ℤ) : K))‖ ^ 2 =
                  (((-2 : ℤ) : ℝ) ^ 2) := by
                    simpa only [G] using htwo
              _ = 4 := by norm_num
          nlinarith
      · rcases Cassels.eq_one_or_neg_one_of_isOfFinOrder_of_real
            hCreal hCroot φ with hC | hC
        · have hcross : coeff r - coeff s₀ = (2 : ℤ) := by
            rw [show coeff r - coeff s₀ =
              (coeff r - coeff 0) - (coeff s₀ - coeff 0) by ring,
              hA, hC]
            norm_num
          have htwo :=
            Cassels.absolute_moment_intCast (K := K) 2 ι
          have hb_four : b = 4 := by
            dsimp only [b, moment]
            rw [hcross]
            calc
              (Fintype.card G : ℝ)⁻¹ *
                    ∑ g : G, ‖ι (g ((2 : ℤ) : K))‖ ^ 2 =
                  (((2 : ℤ) : ℝ) ^ 2) := by
                    simpa only [G] using htwo
              _ = 4 := by norm_num
          nlinarith
        · apply hsr
          linear_combination hC - hA
    · let T : Finset (ZMod 7 × ZMod 7) := R.product R
      have hTdisjP : Disjoint T P := by
        rw [Finset.disjoint_left]
        intro z hzT hzP
        obtain ⟨hz1R, hz2R⟩ := Finset.mem_product.mp hzT
        dsimp only [P] at hzP
        rcases Finset.mem_union.mp hzP with hzP | hzP
        · obtain ⟨hz1Z, -⟩ := Finset.mem_product.mp hzP
          exact (Finset.disjoint_left.mp hZR hz1Z hz1R).elim
        · obtain ⟨-, hz2Z⟩ := Finset.mem_product.mp hzP
          exact (Finset.disjoint_left.mp hZR hz2Z hz2R).elim
      have hTdisjQ : Disjoint T Q := by
        rw [Finset.disjoint_left]
        intro z hzT hzQ
        obtain ⟨hz1R, hz2R⟩ := Finset.mem_product.mp hzT
        dsimp only [Q] at hzQ
        rcases Finset.mem_union.mp hzQ with hzQ | hzQ
        · obtain ⟨hz1S, -⟩ := Finset.mem_product.mp hzQ
          exact (Finset.disjoint_left.mp hSR hz1S hz1R).elim
        · obtain ⟨-, hz2S⟩ := Finset.mem_product.mp hzQ
          exact (Finset.disjoint_left.mp hSR hz2S hz2R).elim
      have hTdisjU : Disjoint T U := by
        rw [Finset.disjoint_left]
        intro z hzT hzU
        obtain ⟨hz1R, hz2R⟩ := Finset.mem_product.mp hzT
        dsimp only [U] at hzU
        rcases Finset.mem_union.mp hzU with hzU | hzU
        · obtain ⟨hz1Z, -⟩ := Finset.mem_product.mp hzU
          exact (Finset.disjoint_left.mp hZR hz1Z hz1R).elim
        · obtain ⟨-, hz2Z⟩ := Finset.mem_product.mp hzU
          exact (Finset.disjoint_left.mp hZR hz2Z hz2R).elim
      let d : ℝ := moment (-r) r
      have hd : 1 ≤ d := by
        dsimp only [d, moment]
        exact OrbitMoments.one_le_absolute_second_moment
          ((Cassels.squarefreeCoeff_isIntegral (K := K) 7 m f (-r)).sub
            (Cassels.squarefreeCoeff_isIntegral (K := K) 7 m f r))
          (sub_ne_zero.mpr (by simpa only [coeff] using hrr)) ι
      have hTsum : ∑ z ∈ T, moment z.1 z.2 = 2 * d := by
        have hdiag (x : ZMod 7) : moment x x = 0 := by
          simp [moment]
        dsimp only [T]
        rw [Finset.product_eq_sprod,
          Finset.sum_product R R (fun z => moment z.1 z.2)]
        simp [R, hnr_ne_r.symm, hdiag, d, hsymm]
        ring
      have hPQT :
          Disjoint (P ∪ Q ∪ U) T := by
        rw [Finset.disjoint_union_left, Finset.disjoint_union_left]
        exact ⟨⟨hTdisjP.symm, hTdisjQ.symm⟩, hTdisjU.symm⟩
      have hfour :
          (∑ z ∈ P, moment z.1 z.2) +
              (∑ z ∈ Q, moment z.1 z.2) +
                (∑ z ∈ U, moment z.1 z.2) +
                  ∑ z ∈ T, moment z.1 z.2 ≤
            ∑ x : ZMod 7, ∑ y : ZMod 7, moment x y := by
        have hPQU : Disjoint (P ∪ Q) U :=
          Finset.disjoint_union_left.mpr ⟨hPU, hQU⟩
        have hsumPQU :
            (∑ z ∈ P, moment z.1 z.2) +
                (∑ z ∈ Q, moment z.1 z.2) +
                  ∑ z ∈ U, moment z.1 z.2 =
              ∑ z ∈ P ∪ Q ∪ U, moment z.1 z.2 := by
          calc
            (∑ z ∈ P, moment z.1 z.2) +
                  (∑ z ∈ Q, moment z.1 z.2) +
                    ∑ z ∈ U, moment z.1 z.2 =
                (∑ z ∈ P ∪ Q, moment z.1 z.2) +
                  ∑ z ∈ U, moment z.1 z.2 := by
                    rw [Finset.sum_union hPQ]
            _ = ∑ z ∈ P ∪ Q ∪ U, moment z.1 z.2 :=
              (Finset.sum_union hPQU).symm
        calc
          (∑ z ∈ P, moment z.1 z.2) +
                (∑ z ∈ Q, moment z.1 z.2) +
                  (∑ z ∈ U, moment z.1 z.2) +
                    ∑ z ∈ T, moment z.1 z.2 =
              (∑ z ∈ P ∪ Q ∪ U, moment z.1 z.2) +
                ∑ z ∈ T, moment z.1 z.2 := by rw [hsumPQU]
          _ = ∑ z ∈ P ∪ Q ∪ U ∪ T, moment z.1 z.2 :=
            (Finset.sum_union hPQT).symm
          _ ≤
              ∑ z ∈ (Finset.univ : Finset (ZMod 7 × ZMod 7)),
                moment z.1 z.2 := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.subset_univ _)
            intro z _ _
            exact hnonneg z.1 z.2
          _ = ∑ x : ZMod 7, ∑ y : ZMod 7, moment x y := by
            rw [Fintype.sum_prod_type]
      rw [hPsum, hQsum, hUsum, hTsum] at hfour
      nlinarith
  simpa only [b, moment, coeff, G] using hb_lt

theorem conclusion_of_stable_four_fiber
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    [DecidableEq K]
    (m : ℕ) [NeZero m] [Fact (Nat.Prime 7)]
    [IsCyclotomicExtension {7 * m} ℚ K]
    (hpm : Nat.Coprime 7 m)
    {β : K} (f : Polynomial ℤ)
    (hβ : ∑ t ∈ Finset.range 7,
        IsCyclotomicExtension.zeta (7 * m) ℚ K ^ t *
          (CyclotomicRepresentation.residuePart 7 t f).eval₂
            (algebraMap ℤ K)
            (IsCyclotomicExtension.zeta (7 * m) ℚ K ^ 7) = β)
    (hβ_int : IsIntegral ℤ β)
    (hβ_real : β ∈ NumberField.maximalRealSubfield K)
    (hβ_bounds : 2 < house β ∧ house β < (76 : ℝ) / 33)
    (ι : K →+* ℂ)
    (hM : (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
      ∑ g : K ≃ₐ[ℚ] K, ‖ι (g β)‖ ^ 2 < (15 : ℝ) / 4)
    (S : Finset (ZMod 7)) (hScard : S.card = 4)
    (hSzero : (0 : ZMod 7) ∉ S)
    (hSneg : PeriodEnergy.NegationStable S)
    (s₀ : ZMod 7) (hs₀ : s₀ ∈ S)
    (hfiber : ∀ x : ZMod 7, x ∈ S ↔
      Cassels.squarefreeCoeff (K := K) 7 m f x =
        Cassels.squarefreeCoeff (K := K) 7 m f s₀)
    (hbase : ∀ x : ZMod 7, x ≠ 0 →
      Cassels.squarefreeCoeff (K := K) 7 m f x ≠
        Cassels.squarefreeCoeff (K := K) 7 m f 0) :
    β ∈ Cassels.lowerCyclotomicField (K := K) 7 m ∨
      house β ≤ 2 ∨
      house β = 1 + 2 * Real.cos (2 * Real.pi / 7) := by
  classical
  let coeff : ZMod 7 → K :=
    Cassels.squarefreeCoeff (K := K) 7 m f
  let weight : ZMod 7 → K :=
    Cassels.squarefreeWeight (K := K) 7 m
  let C : Finset (ZMod 7) := Finset.univ \ insert 0 S
  have hInsertCard : (insert (0 : ZMod 7) S).card = 5 := by
    rw [Finset.card_insert_of_notMem hSzero, hScard]
  have hCcard : C.card = 2 := by
    dsimp only [C]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, hInsertCard]
    norm_num
  have hCne : C.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨r, hrC⟩ := hCne
  have hr0 : r ≠ 0 := by
    intro hr
    subst r
    exact (Finset.mem_sdiff.mp hrC).2 (Finset.mem_insert_self 0 S)
  have hrS : r ∉ S := by
    intro hr
    exact (Finset.mem_sdiff.mp hrC).2 (Finset.mem_insert_of_mem hr)
  have hnrC : -r ∈ C := by
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    simp only [Finset.mem_insert]
    push Not
    exact ⟨neg_ne_zero.mpr hr0, fun hnrS =>
      hrS ((hSneg r).mp hnrS)⟩
  have hnr_ne_r : -r ≠ r := zmod_seven_neg_ne_self hr0
  have hRC : ({r, -r} : Finset (ZMod 7)) ⊆ C := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hrC
    · exact hnrC
  have hCR : C = {r, -r} := by
    symm
    apply Finset.eq_of_subset_of_card_le hRC
    rw [hCcard]
    simp [hnr_ne_r.symm]
  let R : Finset (ZMod 7) := {r, -r}
  have hSR : Disjoint S R := by
    rw [Finset.disjoint_left]
    intro x hxS hxR
    have hxC : x ∈ C := by
      rw [hCR]
      exact hxR
    exact (Finset.mem_sdiff.mp hxC).2
      (Finset.mem_insert_of_mem hxS)
  have hzeroR : (0 : ZMod 7) ∉ R := by
    simp [R, hr0, hr0.symm]
  have hzeroUnion : (0 : ZMod 7) ∉ S ∪ R := by
    simp only [Finset.mem_union, not_or]
    exact ⟨hSzero, hzeroR⟩
  have huniv : insert (0 : ZMod 7) (S ∪ R) = Finset.univ := by
    change insert (0 : ZMod 7) (S ∪ {r, -r}) = Finset.univ
    rw [← hCR]
    dsimp only [C]
    ext x
    simp
    tauto
  have hcoeffS (x : ZMod 7) (hx : x ∈ S) : coeff x = coeff s₀ := by
    simpa only [coeff] using (hfiber x).mp hx
  have hs₀0 : s₀ ≠ 0 := by
    intro hs
    subst s₀
    exact hSzero hs₀
  let e : K := coeff 0 - coeff s₀
  let d : K := coeff r - coeff s₀
  let dneg : K := coeff (-r) - coeff s₀
  have hnrS : -r ∉ S := by
    intro h
    exact hrS ((hSneg r).mp h)
  have hd_moment :
      (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
          ∑ g : K ≃ₐ[ℚ] K, ‖ι (g d)‖ ^ 2 < 2 := by
    simpa only [d, coeff] using
      stable_four_cross_difference_moment_lt_two
        m hpm f hβ hβ_real ι hM S hScard hSzero hSneg
          s₀ r hs₀ hr0 hrS hfiber hbase
  have hdneg_moment :
      (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
          ∑ g : K ≃ₐ[ℚ] K, ‖ι (g dneg)‖ ^ 2 < 2 := by
    simpa only [dneg, coeff] using
      stable_four_cross_difference_moment_lt_two
        m hpm f hβ hβ_real ι hM S hScard hSzero hSneg
          s₀ (-r) hs₀ (neg_ne_zero.mpr hr0) hnrS hfiber hbase
  have he_int : IsIntegral ℤ e := by
    exact
      (Cassels.squarefreeCoeff_isIntegral (K := K) 7 m f 0).sub
        (Cassels.squarefreeCoeff_isIntegral (K := K) 7 m f s₀)
  have hd_int : IsIntegral ℤ d := by
    exact
      (Cassels.squarefreeCoeff_isIntegral (K := K) 7 m f r).sub
        (Cassels.squarefreeCoeff_isIntegral (K := K) 7 m f s₀)
  have hdneg_int : IsIntegral ℤ dneg := by
    exact
      (Cassels.squarefreeCoeff_isIntegral (K := K) 7 m f (-r)).sub
        (Cassels.squarefreeCoeff_isIntegral (K := K) 7 m f s₀)
  have he_ne : e ≠ 0 := by
    exact sub_ne_zero.mpr
      (by simpa only [coeff] using (hbase s₀ hs₀0).symm)
  have hd_ne : d ≠ 0 := by
    exact sub_ne_zero.mpr
      (by simpa only [coeff] using
        fun h => hrS ((hfiber r).mpr h))
  have hdneg_ne : dneg ≠ 0 := by
    exact sub_ne_zero.mpr
      (by simpa only [coeff] using
        fun h => hnrS ((hfiber (-r)).mpr h))
  have he_lower :
      e ∈ Cassels.lowerCyclotomicField (K := K) 7 m := by
    exact sub_mem
      (Cassels.squarefreeCoeff_mem_lower (K := K) 7 m hpm f 0)
      (Cassels.squarefreeCoeff_mem_lower (K := K) 7 m hpm f s₀)
  have hd_lower :
      d ∈ Cassels.lowerCyclotomicField (K := K) 7 m := by
    exact sub_mem
      (Cassels.squarefreeCoeff_mem_lower (K := K) 7 m hpm f r)
      (Cassels.squarefreeCoeff_mem_lower (K := K) 7 m hpm f s₀)
  have hdneg_lower :
      dneg ∈ Cassels.lowerCyclotomicField (K := K) 7 m := by
    exact sub_mem
      (Cassels.squarefreeCoeff_mem_lower (K := K) 7 m hpm f (-r))
      (Cassels.squarefreeCoeff_mem_lower (K := K) 7 m hpm f s₀)
  have he_real : e ∈ NumberField.maximalRealSubfield K := by
    rw [NumberField.mem_maximalRealSubfield_iff]
    intro φ
    have hstar :=
      Cassels.star_embedding_squarefreeCoeff_sub_eq_neg_of_real
        7 m hpm f hβ hβ_real φ 0 s₀
    have hns₀S : -s₀ ∈ S := (hSneg s₀).mpr hs₀
    simpa only [e, coeff, neg_zero, hcoeffS (-s₀) hns₀S] using hstar
  have hstar (φ : K →+* ℂ) : φ dneg = star (φ d) := by
    have h :=
      Cassels.star_embedding_squarefreeCoeff_sub_eq_neg_of_real
        7 m hpm f hβ hβ_real φ r s₀
    have hns₀S : -s₀ ∈ S := (hSneg s₀).mpr hs₀
    simpa only [d, dneg, coeff, hcoeffS (-s₀) hns₀S] using h.symm
  have hweighted :
      ∑ x : ZMod 7, weight x * coeff x = β := by
    calc
      ∑ x : ZMod 7, weight x * coeff x =
          ∑ x : ZMod 7,
            IsCyclotomicExtension.zeta (7 * m) ℚ K ^ x.val *
              Cassels.residueBlock 7 m f x := by
                apply Finset.sum_congr rfl
                intro x _
                exact Cassels.squarefreeWeight_mul_coeff 7 m f x
      _ = ∑ t ∈ Finset.range 7,
          IsCyclotomicExtension.zeta (7 * m) ℚ K ^ t *
            (CyclotomicRepresentation.residuePart 7 t f).eval₂
              (algebraMap ℤ K)
              (IsCyclotomicExtension.zeta (7 * m) ℚ K ^ 7) := by
                rw [Cassels.sum_range_eq_sum_zmod]
                rfl
      _ = β := hβ
  have hformula_all :
      β = ∑ x : ZMod 7, weight x * (coeff x - coeff 0) := by
    rw [← hweighted]
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul,
      Cassels.sum_squarefreeWeight_eq_zero 7 m hpm,
      zero_mul, sub_zero]
  have hweights :
      (∑ x ∈ S, weight x) + weight r + weight (-r) = -1 := by
    have hall :=
      Cassels.sum_squarefreeWeight_eq_zero (K := K) 7 m hpm
    change (∑ x : ZMod 7, weight x) = 0 at hall
    rw [← huniv, Finset.sum_insert hzeroUnion,
      Finset.sum_union hSR] at hall
    have hRsum : (∑ x ∈ R, weight x) = weight r + weight (-r) := by
      simp [R, hnr_ne_r.symm]
    rw [hRsum] at hall
    have hweight0 : weight 0 = 1 := by
      simp [weight, Cassels.squarefreeWeight]
    rw [hweight0] at hall
    linear_combination hall
  have hSsum :
      (∑ x ∈ S, weight x * (coeff x - coeff 0)) =
        (∑ x ∈ S, weight x) * (coeff s₀ - coeff 0) := by
    calc
      (∑ x ∈ S, weight x * (coeff x - coeff 0)) =
          ∑ x ∈ S, weight x * (coeff s₀ - coeff 0) := by
            apply Finset.sum_congr rfl
            intro x hx
            rw [hcoeffS x hx]
      _ = (∑ x ∈ S, weight x) * (coeff s₀ - coeff 0) := by
        rw [Finset.sum_mul]
  have hRsum :
      (∑ x ∈ R, weight x * (coeff x - coeff 0)) =
        weight r * (coeff r - coeff 0) +
          weight (-r) * (coeff (-r) - coeff 0) := by
    simp [R, hnr_ne_r.symm]
  have hformula :
      β = e + weight r * d + weight (-r) * dneg := by
    rw [hformula_all, ← huniv, Finset.sum_insert hzeroUnion,
      Finset.sum_union hSR, hSsum, hRsum]
    have hzero :
        weight 0 * (coeff 0 - coeff 0) = 0 := by ring
    rw [hzero, zero_add]
    dsimp only [e, d, dneg]
    linear_combination
      (coeff s₀ - coeff 0) * hweights
  have hd_root : IsOfFinOrder d := by
    apply SmallSevenMixed.isOfFinOrder_of_pair_phase_bounds_of_moment_lt_two
      m hpm hβ_bounds.2 he_lower hd_lower hdneg_lower r hr0
        (by simpa only [weight] using hformula)
        hstar hd_int hd_ne ι hd_moment
  have hformula_neg :
      β = e + weight (-r) * dneg + weight (-(-r)) * d := by
    rw [hformula]
    simp only [neg_neg]
    ring
  have hstar_neg (φ : K →+* ℂ) :
      φ d = star (φ dneg) := by
    rw [hstar φ, star_star]
  have hdneg_root : IsOfFinOrder dneg := by
    apply SmallSevenMixed.isOfFinOrder_of_pair_phase_bounds_of_moment_lt_two
      m hpm hβ_bounds.2 he_lower hdneg_lower hd_lower
        (-r) (neg_ne_zero.mpr hr0)
        (by simpa only [weight] using hformula_neg)
        hstar_neg hdneg_int hdneg_ne ι hdneg_moment
  have he_root : IsOfFinOrder e := by
    apply SmallSevenFull.isOfFinOrder_of_constant_plus_weight_pair
      m hpm hβ_bounds.2 he_int he_ne he_lower he_real
        hd_lower hdneg_lower hd_root hstar r hr0
    simpa only [weight] using hformula
  have hterm (x : ZMod 7) (u : K) (hu : IsOfFinOrder u) :
      IsOfFinOrder (weight x * u) :=
    (Cassels.squarefreeWeight_isOfFinOrder (K := K) 7 m x).mul hu
  have hbudget : TwoPower.HasRootListBudget β 3 := by
    refine ⟨[e, weight r * d, weight (-r) * dneg], ?_, ?_, ?_⟩
    · intro u hu
      simp only [List.mem_cons] at hu
      rcases hu with rfl | hu
      · exact he_root
      rcases hu with rfl | hu
      · exact hterm r d hd_root
      rcases hu with rfl | hu
      · exact hterm (-r) dneg hdneg_root
      · exact (List.not_mem_nil hu).elim
    · simpa only [List.sum_cons, List.sum_nil, add_zero, add_assoc] using
        hformula.symm
    · norm_num
  exact SmallOddSquarefree.seven_conclusion_of_root_list_budget
    m hpm hβ_int hβ_real hβ_bounds hbudget (by norm_num)

end Submission.SmallSevenFibers
