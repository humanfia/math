-- Adapted from this LOT tree, o209/x0826, c1581753.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/NonnegativeChartCuts.lean.
import Submission.Lib.BR3ChartChainCuts

/-!
Remove zero-length windows before applying the accepted chart-cut
lemma. This supports the repeated cut levels of actual superlinear
partitions, while preserving every weighted prefix sum exactly.
-/

set_option autoImplicit false

namespace Submission.Obl.br3_ren_wang.Supercritical.FullChartCuts

open Finset
open Submission.Lib.BR3ChartChainCuts (rate depth height chainCost cutCost)

structure PositiveCompression (l : ℕ → ℝ) (J : ℕ) where
  size : ℕ
  index : ℕ → ℕ
  terminal : index size = J
  bounds : ∀ k ≤ size, index k ≤ J
  mono : ∀ i j : ℕ, i ≤ j → j ≤ size → index i ≤ index j
  positive : ∀ i < size, 0 < l (index i)
  interior : ∀ i < size, index i < J
  prefix_sum : ∀ (F : ℕ → ℝ) (k : ℕ), k ≤ size →
    (∑ i ∈ range k, l (index i) * F (index i)) =
      ∑ i ∈ range (index k), l i * F i

theorem exists_positive_compression (l : ℕ → ℝ) (J : ℕ)
    (hl : ∀ i < J, 0 ≤ l i) : Nonempty (PositiveCompression l J) := by
  classical
  let S := (range J).filter (fun i => 0 < l i)
  let K := S.card
  let e : Fin K ↪o ℕ := S.orderEmbOfFin rfl
  let ix := fun i : ℕ => if hi : i < K then e ⟨i, hi⟩ else J
  have hmem (i : ℕ) (hi : i < K) : ix i ∈ S := by
    dsimp only [ix]
    rw [dif_pos hi]
    exact S.orderEmbOfFin_mem rfl ⟨i, hi⟩
  have hlast : ix K = J := by
    dsimp only [ix]
    exact dite_eq_right (Nat.lt_irrefl K)
  have hbound (i : ℕ) (hi : i ≤ K) : ix i ≤ J := by
    rcases hi.eq_or_lt with rfl | hi
    · exact hlast.le
    · exact (mem_range.mp (mem_filter.mp (hmem i hi)).1).le
  have hstrict (i j : ℕ) (hij : i < j) (hj : j ≤ K) : ix i < ix j := by
    by_cases hjK : j < K
    · have hiK : i < K := hij.trans hjK
      dsimp only [ix]
      rw [dif_pos hiK, dif_pos hjK]
      exact e.strictMono (show (⟨i, hiK⟩ : Fin K) < ⟨j, hjK⟩ from hij)
    · have hj' : j = K := by omega
      subst j
      rw [hlast]
      exact mem_range.mp (mem_filter.mp (hmem i hij)).1
  have hmono (i j : ℕ) (hij : i ≤ j) (hj : j ≤ K) : ix i ≤ ix j := by
    rcases hij.eq_or_lt with rfl | hij
    · rfl
    · exact (hstrict i j hij hj).le
  have hcover (j : ℕ) (hj : j ∈ S) : ∃ i : ℕ, i < K ∧ ix i = j := by
    have himg : j ∈ univ.image e := by
      simpa only [e, image_orderEmbOfFin_univ] using hj
    obtain ⟨i, _, hi⟩ := mem_image.mp himg
    refine ⟨i, i.2, ?_⟩
    dsimp only [ix]
    rw [dif_pos i.2]
    exact hi
  refine ⟨⟨K, ix, hlast, hbound, hmono,
    (fun i hi => (mem_filter.mp (hmem i hi)).2),
    (fun i hi => mem_range.mp (mem_filter.mp (hmem i hi)).1), ?_⟩⟩
  intro F k hk
  have hsum : (∑ i ∈ range k, l (ix i) * F (ix i)) =
      ∑ j ∈ (range (ix k)).filter (fun j => 0 < l j), l j * F j := by
    apply sum_bij (fun i _ => ix i)
    · intro i hi
      have hik := mem_range.mp hi
      exact mem_filter.mpr ⟨mem_range.mpr (hstrict i k hik hk),
        (mem_filter.mp (hmem i (hik.trans_le hk))).2⟩
    · intro i hi j hj heq
      have hiK := (mem_range.mp hi).trans_le hk
      have hjK := (mem_range.mp hj).trans_le hk
      by_contra hne
      rcases lt_or_gt_of_ne hne with hij | hji
      · exact (ne_of_lt (hstrict i j hij hjK.le)) heq
      · exact (ne_of_lt (hstrict j i hji hiK.le)) heq.symm
    · intro j hj
      obtain ⟨hjk, hjpos⟩ := mem_filter.mp hj
      have hjJ : j < J := (mem_range.mp hjk).trans_le (hbound k hk)
      obtain ⟨i, hi, heq⟩ := hcover j (mem_filter.mpr ⟨mem_range.mpr hjJ, hjpos⟩)
      have hik : i < k := by
        by_contra hn
        have hh := hmono k i (le_of_not_gt hn) hi.le
        rw [heq] at hh
        exact (not_lt_of_ge hh) (mem_range.mp hjk)
      exact ⟨i, mem_range.mpr hik, heq⟩
    · intro _ _
      rfl
  apply hsum.trans
  apply sum_subset (filter_subset _ _)
  intro j hj hn
  have hjJ : j < J := (mem_range.mp hj).trans_le (hbound k hk)
  have hnot : ¬ 0 < l j := by simpa only [mem_filter, hj, true_and] using hn
  have hz : l j = 0 := le_antisymm (le_of_not_gt hnot) (hl j hjJ)
  rw [hz, zero_mul]

/-- The accepted cut functional remains valid for nonnegative lengths.
Zero windows are removed with exact preservation of all prefix heights
and depths; no artificial pencil exponent at length zero is introduced. -/
theorem inherited_cut_bound (p : ℝ → ℝ) (γ : ℝ) (l D F : ℕ → ℝ) (J : ℕ)
    (hγ : 0 ≤ γ) (hl : ∀ i < J, 0 ≤ l i) (hD : ∀ i < J, 0 ≤ D i)
    (hmono : ∀ i j, i ≤ j → j < J → D i ≤ D j)
    (hp : ∀ x : ℝ, 0 < x → p x ∈ Set.Icc (0 : ℝ) 1)
    (hpmono : ∀ x y : ℝ, 0 < x → x ≤ y → p y ≤ p x)
    (hF : ∀ k, k ≤ J → F k ≤ height l D k) :
    ∃ a b : ℕ, a ≤ b ∧ b ≤ J ∧
      cutCost (p (depth l b - depth l a)) γ (depth l b - depth l a)
        (F a) (F b) (depth l J - depth l b) ≤ chainCost p γ l D J := by
  obtain ⟨C⟩ := exists_positive_compression l J hl
  let lc := fun i => l (C.index i)
  let Dc := fun i => D (C.index i)
  let Fc := fun i => F (C.index i)
  have hd (k : ℕ) (hk : k ≤ C.size) : depth lc k = depth l (C.index k) := by
    simpa only [depth, lc, mul_one] using C.prefix_sum (fun _ => 1) k hk
  have hh (k : ℕ) (hk : k ≤ C.size) : height lc Dc k = height l D (C.index k) :=
    C.prefix_sum D k hk
  have hcost : chainCost p γ lc Dc C.size = chainCost p γ l D J := by
    have hc := C.prefix_sum (fun i => rate (p (l i)) γ (D i)) C.size le_rfl
    simpa only [chainCost, lc, Dc, C.terminal] using hc
  obtain ⟨a, b, hab, hbK, hcut⟩ := Submission.Lib.BR3ChartChainCuts.inherited_cut_bound
    p γ lc Dc Fc C.size hγ C.positive
    (fun i hi => hD _ (C.interior i hi))
    (fun i j hij hj => hmono _ _ (C.mono i j hij hj.le) (C.interior j hj)) hp hpmono
    (fun k hk => by rw [hh k hk]; exact hF _ (C.bounds k hk))
  refine ⟨C.index a, C.index b, C.mono a b hab hbK, C.bounds b hbK, ?_⟩
  rw [hd a (hab.trans hbK), hd b hbK, hd C.size le_rfl, C.terminal, hcost] at hcut
  exact hcut

end Submission.Obl.br3_ren_wang.Supercritical.FullChartCuts
