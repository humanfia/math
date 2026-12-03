import Mathlib

/-!
# Cuts of an actual convex chart chain

Adapted from: here:o141

Own code by o141/x0512, commit4962a3ab,
Submission/Obl/br3_rw_ahlfors_two_scale_gain/ChartChainCuts.lean. This is a scalar statement; actual window rates
and actual geometric chain production remain separate inputs. The stronger
positive-pencil endpoint branch is realized in the originating obligation's
EndpointRate.lean from accepted geometry. This module imports no obligations.
-/
set_option autoImplicit false

namespace Submission.Lib.BR3ChartChainCuts

open Finset

noncomputable def central (p γ D : ℝ) : ℝ :=
  if p = 0 then max 0 (D - 1) else
    max p (max (D / 2) (max ((D + p) / 2 - γ) (p + D - 1)))

noncomputable def rate (p γ D : ℝ) : ℝ := min D (min 1 (central p γ D))

noncomputable def amount (p γ L v : ℝ) : ℝ :=
  if p = 0 then max 0 (v - L) else
    max (p * L) (max (v / 2) (max ((v + p * L) / 2 - γ * L) (v + (p - 1) * L)))

noncomputable def cutCost (p γ L A B tail : ℝ) : ℝ :=
  if p = 0 then max A (B - L) + tail else
    max (A + p * L) (max ((A + B) / 2)
      (max ((A + B + p * L) / 2 - γ * L) (B + (p - 1) * L))) + tail

/-- Coarse and fine endpoint entropies enter with nonnegative coefficients. -/
theorem cutCost_mono {p γ L A B A' B' tail : ℝ}
    (hA : A ≤ A') (hB : B ≤ B') :
    cutCost p γ L A B tail ≤ cutCost p γ L A' B' tail := by
  unfold cutCost
  split_ifs
  · exact add_le_add (max_le_max hA (sub_le_sub_right hB L)) le_rfl
  · apply add_le_add _ le_rfl
    exact max_le_max (by linarith) (max_le_max (by linarith)
      (max_le_max (by linarith) (by linarith)))

theorem cutCost_eq (p γ L A B tail : ℝ) :
    cutCost p γ L A B tail = A + amount p γ L (B - A) + tail := by
  unfold cutCost amount
  split_ifs <;> simp only [add_max]
  · exact congrArg (fun x : ℝ => x + tail) (congrArg₂ max (by ring) (by ring))
  · exact congrArg (fun x : ℝ => x + tail)
      (congrArg₂ max (by ring) (congrArg₂ max (by ring)
        (congrArg₂ max (by ring) (by ring))))

theorem cutCost_zero (p γ A tail : ℝ) :
    cutCost p γ 0 A A tail = A + tail := by
  unfold cutCost
  split_ifs <;> simp

/-- Increasing the pencil exponent strengthens every central affine branch,
including the genuine zero-pencil strip rate. -/
theorem central_mono_p {p q γ D : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) :
    central p γ D ≤ central q γ D := by
  by_cases hq : q = 0
  · have hp0 : p = 0 := le_antisymm (by simpa only [hq] using hpq) hp
    simp [hq, hp0]
  by_cases hp0 : p = 0
  · simp only [central, hp0, ite_true, hq, ite_false]
    apply max_le
    · exact (by linarith : (0 : ℝ) ≤ q).trans (le_max_left _ _)
    · exact (by linarith : D - 1 ≤ q + D - 1).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  · simp only [central, hp0, ite_false, hq]
    exact max_le_max hpq (max_le_max le_rfl
      (max_le_max (by linarith) (by linarith)))

theorem central_le_dimension {p γ D : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hγ : 0 ≤ γ) (hD : p ≤ D) : central p γ D ≤ D := by
  unfold central
  split_ifs with hp0
  · apply max_le <;> linarith
  · apply max_le hD
    apply max_le (by linarith)
    apply max_le <;> linarith

theorem central_le_one {p γ D : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hγ : 0 ≤ γ) (hD : D ≤ 2 - p) : central p γ D ≤ 1 := by
  unfold central
  split_ifs with hp0
  · apply max_le <;> linarith
  · apply max_le hp1
    apply max_le (by linarith)
    apply max_le <;> linarith

theorem rate_dominates_central {p q γ D : ℝ}
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hpq : p ≤ q) (hγ : 0 ≤ γ)
    (hD : p ≤ D) (hDhi : D ≤ 2 - p) :
    central p γ D ≤ rate q γ D := by
  exact le_min (central_le_dimension hp hp1 hγ hD)
    (le_min (central_le_one hp hp1 hγ hDhi) (central_mono_p hp hpq))

theorem rate_eq_dimension {p γ D : ℝ} (_hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hD : 0 ≤ D) (hDp : D ≤ p) : rate p γ D = D := by
  apply le_antisymm (min_le_left _ _)
  refine le_min le_rfl (le_min (hDp.trans hp1) ?_)
  by_cases hp0 : p = 0
  · have hD0 : D = 0 := le_antisymm (by simpa only [hp0] using hDp) hD
    simp [central, hp0, hD0]
  · exact hDp.trans (by simp only [central, hp0, ite_false]; exact le_max_left _ _)

theorem rate_eq_one {p γ D : ℝ} (_hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hD : 2 - p ≤ D) : rate p γ D = 1 := by
  apply le_antisymm ((min_le_right _ _).trans (min_le_left _ _))
  refine le_min (by linarith) (le_min le_rfl ?_)
  by_cases hp0 : p = 0
  · simp only [central, hp0, ite_true]
    exact (by linarith : (1 : ℝ) ≤ D - 1).trans (le_max_right _ _)
  · simp only [central, hp0, ite_false]
    exact (by linarith : (1 : ℝ) ≤ p + D - 1).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))

/-- Summing an affine lower branch preserves its actual length weights. -/
theorem sum_affine_le {I : Type*} (S : Finset I) (l D R : I → ℝ) (a b : ℝ)
    (hl : ∀ i ∈ S, 0 ≤ l i) (hR : ∀ i ∈ S, a * D i + b ≤ R i) :
    a * (∑ i ∈ S, l i * D i) + b * (∑ i ∈ S, l i) ≤ ∑ i ∈ S, l i * R i := by
  calc
    _ = ∑ i ∈ S, l i * (a * D i + b) := by
      simp only [mul_sum]
      rw [show (∑ i ∈ S, l i * (a * D i + b)) =
          ∑ i ∈ S, (l i * (a * D i) + l i * b) from
        sum_congr rfl (fun i _ => by ring), sum_add_distrib]
      congr 1 <;> apply sum_congr rfl <;> intro i _ <;> ring
    _ ≤ _ := sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (hR i hi) (hl i hi))

/-- Central windows can be joined after lowering their pencil exponents to
one common value. All four affine branches, and the genuine zero case,
are retained. -/
theorem amount_sum_le {I : Type*} (S : Finset I) (l D R : I → ℝ) (p γ : ℝ)
    (hl : ∀ i ∈ S, 0 ≤ l i) (hR : ∀ i ∈ S, central p γ (D i) ≤ R i) :
    amount p γ (∑ i ∈ S, l i) (∑ i ∈ S, l i * D i) ≤ ∑ i ∈ S, l i * R i := by
  by_cases hp0 : p = 0
  · have h0 := sum_affine_le S l D R 0 0 hl (by
      intro i hi
      have hh : max 0 (D i - 1) ≤ R i := by simpa only [central, hp0, ite_true] using hR i hi
      simpa only [zero_mul, zero_add] using (le_max_left (0 : ℝ) (D i - 1)).trans hh)
    have h1 := sum_affine_le S l D R 1 (-1) hl (by
      intro i hi
      have hh := (le_max_right _ _).trans (by simpa only [central, hp0, ite_true] using hR i hi)
      simpa only [one_mul, sub_eq_add_neg] using hh)
    simp only [amount, hp0, ite_true]
    apply max_le <;> linarith only [h0, h1]
  · have hbranch (i : I) (hi : i ∈ S) :
        p ≤ R i ∧ D i / 2 ≤ R i ∧ (D i + p) / 2 - γ ≤ R i ∧ p + D i - 1 ≤ R i := by
      have hh := hR i hi
      simp only [central, hp0, ite_false] at hh
      exact ⟨(le_max_left _ _).trans hh,
        ((le_max_left _ _).trans (le_max_right _ _)).trans hh,
        ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hh,
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hh⟩
    have h0 := sum_affine_le S l D R 0 p hl (by intro i hi; simpa using (hbranch i hi).1)
    have h1 := sum_affine_le S l D R (1 / 2) 0 hl (by
      intro i hi; convert (hbranch i hi).2.1 using 1; ring)
    have h2 := sum_affine_le S l D R (1 / 2) (p / 2 - γ) hl (by
      intro i hi; convert (hbranch i hi).2.2.1 using 1; ring)
    have h3 := sum_affine_le S l D R 1 (p - 1) hl (by
      intro i hi; convert (hbranch i hi).2.2.2 using 1; ring)
    simp only [amount, hp0, ite_false]
    apply max_le
    · linarith only [h0]
    apply max_le
    · linarith only [h1]
    apply max_le <;> linarith only [h2, h3]

noncomputable def depth (l : ℕ → ℝ) (k : ℕ) : ℝ := ∑ i ∈ range k, l i
noncomputable def height (l D : ℕ → ℝ) (k : ℕ) : ℝ := ∑ i ∈ range k, l i * D i
noncomputable def chainCost (p : ℝ → ℝ) (γ : ℝ) (l D : ℕ → ℝ) (J : ℕ) : ℝ :=
  ∑ i ∈ range J, l i * rate (p (l i)) γ (D i)

/-- The two actual cuts give a lower bound depending only on the entropies
at those cuts. No replacement of the unknown convex minorant by a chosen
minorant or majorant is used. -/
theorem cut_bound_of_blocks (p : ℝ → ℝ) (γ : ℝ) (l D : ℕ → ℝ) {a b J : ℕ}
    (hab : a ≤ b) (hbJ : b ≤ J)
    (hl : ∀ i < J, 0 ≤ l i)
    (hlo : ∀ i < a, rate (p (l i)) γ (D i) = D i)
    (hhi : ∀ i, b ≤ i → i < J → rate (p (l i)) γ (D i) = 1)
    (hmid : ∀ i ∈ Ico a b,
      central (p (depth l b - depth l a)) γ (D i) ≤ rate (p (l i)) γ (D i)) :
    cutCost (p (depth l b - depth l a)) γ (depth l b - depth l a)
      (height l D a) (height l D b) (depth l J - depth l b) ≤ chainCost p γ l D J := by
  have hsum := amount_sum_le (Ico a b) l D (fun i => rate (p (l i)) γ (D i))
    (p (depth l b - depth l a)) γ
    (fun i hi => hl i ((mem_Ico.mp hi).2.trans_le hbJ)) hmid
  have hpre : (∑ i ∈ range a, l i * rate (p (l i)) γ (D i)) = height l D a := by
    apply sum_congr rfl
    intro i hi
    rw [hlo i (mem_range.mp hi)]
  have hpost : (∑ i ∈ Ico b J, l i * rate (p (l i)) γ (D i)) = depth l J - depth l b := by
    calc
      _ = ∑ i ∈ Ico b J, l i := by
        apply sum_congr rfl
        intro i hi
        rw [hhi i (mem_Ico.mp hi).1 (mem_Ico.mp hi).2, mul_one]
      _ = _ := sum_Ico_eq_sub l hbJ
  have hmidD : (∑ i ∈ Ico a b, l i * D i) = height l D b - height l D a :=
    sum_Ico_eq_sub (fun i => l i * D i) hab
  have hmidL : (∑ i ∈ Ico a b, l i) = depth l b - depth l a := sum_Ico_eq_sub l hab
  rw [hmidD, hmidL] at hsum
  have hsplit1 := sum_range_add_sum_Ico (fun i => l i * rate (p (l i)) γ (D i)) hab
  have hsplit2 := sum_range_add_sum_Ico (fun i => l i * rate (p (l i)) γ (D i)) hbJ
  rw [hpre] at hsplit1
  rw [hpost] at hsplit2
  rw [cutCost_eq]
  dsimp only [chainCost]
  linarith only [hsum, hsplit1, hsplit2]

/-- A monotone sequence of point slopes admits an initial classical block,
a final endpoint block, and a middle block with one common tail-prefix
pencil rate. The pencil law itself may be arbitrary and may vanish. -/
theorem exists_blocks (p : ℝ → ℝ) (γ : ℝ) (l D : ℕ → ℝ) (J : ℕ)
    (hγ : 0 ≤ γ) (hl : ∀ i < J, 0 < l i) (hD : ∀ i < J, 0 ≤ D i)
    (hmono : ∀ i j, i ≤ j → j < J → D i ≤ D j)
    (hp : ∀ x : ℝ, 0 < x → p x ∈ Set.Icc (0 : ℝ) 1)
    (hpmono : ∀ x y : ℝ, 0 < x → x ≤ y → p y ≤ p x) :
    ∃ a b : ℕ, a ≤ b ∧ b ≤ J ∧
      (∀ i < a, rate (p (l i)) γ (D i) = D i) ∧
      (∀ i, b ≤ i → i < J → rate (p (l i)) γ (D i) = 1) ∧
      (∀ i ∈ Ico a b,
        central (p (depth l b - depth l a)) γ (D i) ≤ rate (p (l i)) γ (D i)) := by
  classical
  let A := (range J).filter (fun i => p (l i) < D i)
  by_cases hA : A.Nonempty
  · let a := A.min' hA
    have haA : a ∈ A := min'_mem A hA
    have haJ : a < J := mem_range.mp (mem_filter.mp haA).1
    have haD : p (l a) < D a := (mem_filter.mp haA).2
    have hlo : ∀ i < a, rate (p (l i)) γ (D i) = D i := by
      intro i hia
      have hiJ : i < J := hia.trans haJ
      have hle : D i ≤ p (l i) := by
        by_contra hh
        have hiA : i ∈ A := mem_filter.mpr ⟨mem_range.mpr hiJ, lt_of_not_ge hh⟩
        have hh := min'_le A i hiA
        dsimp only [a] at hia
        omega
      exact rate_eq_dimension (hp _ (hl i hiJ)).1 (hp _ (hl i hiJ)).2 (hD i hiJ) hle
    let B := (Ico a J).filter (fun i => D i < 2 - p (l i))
    by_cases hB : B.Nonempty
    · let z := B.max' hB
      have hzB : z ∈ B := max'_mem B hB
      have hza : a ≤ z := (mem_Ico.mp (mem_filter.mp hzB).1).1
      have hzJ : z < J := (mem_Ico.mp (mem_filter.mp hzB).1).2
      have hzD : D z < 2 - p (l z) := (mem_filter.mp hzB).2
      let b := z + 1
      have hab : a < b := by dsimp only [b]; omega
      have hbJ : b ≤ J := by dsimp only [b]; omega
      have haI : a ∈ Ico a b := mem_Ico.mpr ⟨le_rfl, hab⟩
      have hzI : z ∈ Ico a b := mem_Ico.mpr ⟨hza, by dsimp [b]; omega⟩
      let L := depth l b - depth l a
      have hL (i : ℕ) (hi : i ∈ Ico a b) : l i ≤ L := by
        dsimp only [L, depth]
        rw [← sum_Ico_eq_sub l hab.le]
        exact single_le_sum (fun j hj => (hl j ((mem_Ico.mp hj).2.trans_le hbJ)).le) hi
      have hLpos : 0 < L := (hl a haJ).trans_le (hL a haI)
      have hpL := hp L hLpos
      have hpa : p L ≤ p (l a) := hpmono _ _ (hl a haJ) (hL a haI)
      have hpz : p L ≤ p (l z) := hpmono _ _ (hl z hzJ) (hL z hzI)
      refine ⟨a, b, hab.le, hbJ, hlo, ?_, ?_⟩
      · intro i hbi hiJ
        have hhigh : 2 - p (l i) ≤ D i := by
          by_contra hh
          have hiB : i ∈ B := mem_filter.mpr
            ⟨mem_Ico.mpr ⟨hab.le.trans hbi, hiJ⟩, lt_of_not_ge hh⟩
          have hh := le_max' B i hiB
          dsimp only [z, b] at hbi
          omega
        exact rate_eq_one (hp _ (hl i hiJ)).1 (hp _ (hl i hiJ)).2 hhigh
      · intro i hi
        have hiJ : i < J := (mem_Ico.mp hi).2.trans_le hbJ
        have hai : a ≤ i := (mem_Ico.mp hi).1
        have hiz : i ≤ z := by have := (mem_Ico.mp hi).2; dsimp only [b] at this; omega
        have hDi : p L ≤ D i := hpa.trans (haD.le.trans (hmono a i hai hiJ))
        have hDhi : D i ≤ 2 - p L := (hmono i z hiz hzJ).trans (by linarith)
        exact rate_dominates_central hpL.1 hpL.2
          (hpmono _ _ (hl i hiJ) (hL i hi)) hγ hDi hDhi
    · refine ⟨a, a, le_rfl, haJ.le, hlo, ?_, ?_⟩
      · intro i hai hiJ
        have hhigh : 2 - p (l i) ≤ D i := by
          by_contra hh
          exact hB ⟨i, mem_filter.mpr ⟨mem_Ico.mpr ⟨hai, hiJ⟩, lt_of_not_ge hh⟩⟩
        exact rate_eq_one (hp _ (hl i hiJ)).1 (hp _ (hl i hiJ)).2 hhigh
      · simp
  · refine ⟨J, J, le_rfl, le_rfl, ?_, ?_, ?_⟩
    · intro i hiJ
      have hle : D i ≤ p (l i) := by
        by_contra hh
        exact hA ⟨i, mem_filter.mpr ⟨mem_range.mpr hiJ, lt_of_not_ge hh⟩⟩
      exact rate_eq_dimension (hp _ (hl i hiJ)).1 (hp _ (hl i hiJ)).2 (hD i hiJ) hle
    · intro i hJi hiJ
      omega
    · simp

/-- A valid lower bound for every convex chart chain, expressed with two
actual cuts. The inherited lower profile need not be convex. -/
theorem inherited_cut_bound (p : ℝ → ℝ) (γ : ℝ) (l D F : ℕ → ℝ) (J : ℕ)
    (hγ : 0 ≤ γ) (hl : ∀ i < J, 0 < l i) (hD : ∀ i < J, 0 ≤ D i)
    (hmono : ∀ i j, i ≤ j → j < J → D i ≤ D j)
    (hp : ∀ x : ℝ, 0 < x → p x ∈ Set.Icc (0 : ℝ) 1)
    (hpmono : ∀ x y : ℝ, 0 < x → x ≤ y → p y ≤ p x)
    (hF : ∀ k, k ≤ J → F k ≤ height l D k) :
    ∃ a b : ℕ, a ≤ b ∧ b ≤ J ∧
      cutCost (p (depth l b - depth l a)) γ (depth l b - depth l a)
        (F a) (F b) (depth l J - depth l b) ≤ chainCost p γ l D J := by
  obtain ⟨a, b, hab, hbJ, hlo, hhi, hmid⟩ := exists_blocks p γ l D J hγ hl hD hmono hp hpmono
  refine ⟨a, b, hab, hbJ, ?_⟩
  exact (cutCost_mono (hF a (hab.trans hbJ)) (hF b hbJ)).trans
    (cut_bound_of_blocks p γ l D hab hbJ (fun i hi => (hl i hi).le) hlo hhi hmid)

end Submission.Lib.BR3ChartChainCuts
