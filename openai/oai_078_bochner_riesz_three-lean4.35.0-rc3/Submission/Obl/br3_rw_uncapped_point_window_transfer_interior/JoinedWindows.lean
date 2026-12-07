/-
Adapted from this LOT tree, o164, integrated origin/x0774 commit 6b0cf09c5e847b2040d26728e5280abfa0753319.
Source: Submission/Obl/br3_rw_uncapped_point_window_transfer/JoinedWindows.lean.
This includes x0608's strict-interior proof and the peer helpers it imports.
Existing attribution comments are retained; only the local module and namespace
prefixes are changed for o207.
-/
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.PairedCap

set_option autoImplicit false

namespace Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.ProfileSelection

open Finset
open Submission.Lib.BR3Incidence (Plane)
open Submission.Obl.br3_rw_regularize (blockGrid)
open Submission.Obl.br3_rw_multiscale_of_expansion (ExactProfile mesh)
open scoped BigOperators

/-- Join the left and right partitions with a single marked window. -/
def joinedLevels (left right : ℕ → ℕ) (K : ℕ) (i : ℕ) : ℕ :=
  if i ≤ K then left i else right (i - (K + 1))

/-- Raw lower point slopes of the complements and the actual marked slope. -/
noncomputable def joinedRawDimension (K : ℕ) (c ε v : ℝ) (i : ℕ) : ℝ :=
  if i < K then c + ε * i else if i = K then v else c + ε * (i - (K + 1) : ℕ)

/-- The critical clamping is applied only to the complementary windows. -/
noncomputable def joinedDimension (K : ℕ) (c ε v s : ℝ) (i : ℕ) : ℝ :=
  if i = K then v else min (joinedRawDimension K c ε v i) (2 - s)

theorem joinedLevels_left (left right : ℕ → ℕ) {K i : ℕ} (hi : i ≤ K) :
    joinedLevels left right K i = left i := ite_eq_left hi

theorem joinedLevels_right (left right : ℕ → ℕ) {K i : ℕ} (hi : K < i) :
    joinedLevels left right K i = right (i - (K + 1)) := ite_eq_right (by omega)

theorem joinedLevels_marker {f : ℕ → ℝ} {o a b n K₁ K₂ : ℕ} {c ε : ℝ}
    (hl : SuperlinearPartition f o a K₁ c ε) (hr : SuperlinearPartition f b n K₂ c ε) :
    joinedLevels hl.cut hr.cut K₁ K₁ = a ∧ joinedLevels hl.cut hr.cut K₁ (K₁ + 1) = b := by
  constructor
  · rw [joinedLevels_left _ _ le_rfl, hl.last]
  · rw [joinedLevels_right _ _ (by omega), Nat.sub_self, hr.first]

theorem joinedLevels_first_last {f : ℕ → ℝ} {o a b n K₁ K₂ : ℕ} {c ε : ℝ}
    (hl : SuperlinearPartition f o a K₁ c ε) (hr : SuperlinearPartition f b n K₂ c ε) :
    joinedLevels hl.cut hr.cut K₁ 0 = o ∧
      joinedLevels hl.cut hr.cut K₁ (K₁ + K₂ + 1) = n := by
  constructor
  · rw [joinedLevels_left _ _ (Nat.zero_le _), hl.first]
  · rw [joinedLevels_right _ _ (by omega), show K₁ + K₂ + 1 - (K₁ + 1) = K₂ by omega, hr.last]

theorem joinedLevels_mono {f : ℕ → ℝ} {o a b n K₁ K₂ : ℕ} {c ε : ℝ}
    (hl : SuperlinearPartition f o a K₁ c ε) (hr : SuperlinearPartition f b n K₂ c ε)
    (hab : a ≤ b) :
    ∀ i : ℕ, i < K₁ + K₂ + 1 →
      joinedLevels hl.cut hr.cut K₁ i ≤ joinedLevels hl.cut hr.cut K₁ (i + 1) := by
  intro i hi
  by_cases hil : i < K₁
  · rw [joinedLevels_left _ _ hil.le, joinedLevels_left _ _ (by omega)]
    exact hl.mono i (i + 1) (by omega) (by omega)
  by_cases him : i = K₁
  · subst i
    rw [(joinedLevels_marker hl hr).1, (joinedLevels_marker hl hr).2]
    exact hab
  · rw [joinedLevels_right _ _ (by omega), joinedLevels_right _ _ (by omega)]
    exact hr.mono _ _ (by omega) (by omega)

theorem joinedLevels_bounds {f : ℕ → ℝ} {o a b n K₁ K₂ : ℕ} {c ε : ℝ}
    (hl : SuperlinearPartition f o a K₁ c ε) (hr : SuperlinearPartition f b n K₂ c ε)
    (hab : a ≤ b) {i : ℕ} (hi : i ≤ K₁ + K₂ + 1) :
    o ≤ joinedLevels hl.cut hr.cut K₁ i ∧ joinedLevels hl.cut hr.cut K₁ i ≤ n := by
  have hoa : o ≤ a := by simpa only [hl.last] using (hl.bounds K₁ le_rfl).1
  have hbn : b ≤ n := by simpa only [hr.first] using (hr.bounds 0 (Nat.zero_le _)).2
  by_cases hil : i ≤ K₁
  · rw [joinedLevels_left _ _ hil]
    exact ⟨(hl.bounds i hil).1, (hl.bounds i hil).2.trans (hab.trans hbn)⟩
  · rw [joinedLevels_right _ _ (by omega)]
    have hb := hr.bounds (i - (K₁ + 1)) (by omega)
    exact ⟨hoa.trans (hab.trans hb.1), hb.2⟩

/-- Every unmarked window retains the exact lower profile of its complement. -/
theorem joined_lower_profile {f : ℕ → ℝ} {o a b n K₁ K₂ : ℕ} {c ε v : ℝ}
    (hl : SuperlinearPartition f o a K₁ c ε) (hr : SuperlinearPartition f b n K₂ c ε)
    {i j : ℕ} (hi : i < K₁ + K₂ + 1) (him : i ≠ K₁)
    (hij : joinedLevels hl.cut hr.cut K₁ i ≤ j)
    (hjnext : j ≤ joinedLevels hl.cut hr.cut K₁ (i + 1)) :
    joinedRawDimension K₁ c ε v i * ((j : ℝ) - joinedLevels hl.cut hr.cut K₁ i) ≤
      f j - f (joinedLevels hl.cut hr.cut K₁ i) := by
  by_cases hil : i < K₁
  · rw [joinedLevels_left _ _ hil.le] at hij ⊢
    rw [joinedLevels_left _ _ (by omega)] at hjnext
    simpa only [joinedRawDimension, ite_eq_left hil] using hl.lower i hil j hij hjnext
  · rw [joinedLevels_right _ _ (by omega)] at hij ⊢
    rw [joinedLevels_right _ _ (by omega)] at hjnext
    have heq : i + 1 - (K₁ + 1) = (i - (K₁ + 1)) + 1 := by omega
    rw [heq] at hjnext
    simpa only [joinedRawDimension, ite_eq_right hil, ite_eq_right him] using
      hr.lower (i - (K₁ + 1)) (by omega) j hij hjnext

theorem joined_clipped_lower_profile {f : ℕ → ℝ} {o a b n K₁ K₂ : ℕ} {c ε v s : ℝ}
    (hl : SuperlinearPartition f o a K₁ c ε) (hr : SuperlinearPartition f b n K₂ c ε)
    {i j : ℕ} (hi : i < K₁ + K₂ + 1) (him : i ≠ K₁)
    (hij : joinedLevels hl.cut hr.cut K₁ i ≤ j)
    (hjnext : j ≤ joinedLevels hl.cut hr.cut K₁ (i + 1)) :
    joinedDimension K₁ c ε v s i * ((j : ℝ) - joinedLevels hl.cut hr.cut K₁ i) ≤
      f j - f (joinedLevels hl.cut hr.cut K₁ i) := by
  have hdim : joinedDimension K₁ c ε v s i ≤ joinedRawDimension K₁ c ε v i := by
    rw [joinedDimension, ite_eq_right him]
    exact min_le_left _ _
  exact (mul_le_mul_of_nonneg_right hdim (sub_nonneg.mpr (Nat.cast_le.mpr hij))).trans
    (joined_lower_profile hl hr hi him hij hjnext)

theorem joinedRawDimension_lower {K i : ℕ} {c ε v : ℝ} (hε : 0 ≤ ε) (hv : c ≤ v) :
    c ≤ joinedRawDimension K c ε v i := by
  dsimp [joinedRawDimension]
  split_ifs
  · exact le_add_of_nonneg_right (mul_nonneg hε (Nat.cast_nonneg _))
  · exact hv
  · exact le_add_of_nonneg_right (mul_nonneg hε (Nat.cast_nonneg _))

theorem joinedDimension_bounds {K i : ℕ} {c ε v s : ℝ}
    (hε : 0 ≤ ε) (hv : c ≤ v) (hv2 : v ≤ 2) (hcs : c ≤ 2 - s) (hs : 0 ≤ s) :
    c ≤ joinedDimension K c ε v s i ∧ joinedDimension K c ε v s i ≤ 2 := by
  by_cases hi : i = K
  · simp only [joinedDimension, ite_eq_left hi]
    exact ⟨hv, hv2⟩
  · simp only [joinedDimension, ite_eq_right hi]
    exact ⟨le_min (joinedRawDimension_lower hε hv) hcs,
      (min_le_right _ _).trans (by linarith only [hs])⟩

/-- Every unmarked point dimension belongs to one fixed finite grid. -/
theorem joinedDimension_finite {K₁ K₂ i : ℕ} {c ε v s : ℝ}
    (hi : i < K₁ + K₂ + 1) (him : i ≠ K₁) :
    ∃ j : ℕ, j < max K₁ K₂ ∧ joinedDimension K₁ c ε v s i = min (c + ε * j) (2 - s) := by
  by_cases hil : i < K₁
  · refine ⟨i, hil.trans_le (le_max_left _ _), ?_⟩
    simp only [joinedDimension, ite_eq_right him, joinedRawDimension, ite_eq_left hil]
  · refine ⟨i - (K₁ + 1), ?_, ?_⟩
    · exact (show i - (K₁ + 1) < K₂ by omega).trans_le (le_max_right _ _)
    · simp only [joinedDimension, joinedRawDimension, ite_eq_right hil, ite_eq_right him]

/-- The joined arrays supply the original population bounds for all R pieces. -/
theorem joined_population_bound {N n H R : ℕ} {P : Finset Plane}
    (hN : 0 < N) (hp : ExactProfile n (2 ^ (2 * N)) R P (blockGrid N))
    (hne : P.Nonempty) (hHn : H ≤ n) {o a b K₁ K₂ : ℕ} {c ε v s : ℝ}
    (hl : SuperlinearPartition (gridLogProfile N P) o a K₁ c ε)
    (hr : SuperlinearPartition (gridLogProfile N P) b H K₂ c ε) (hab : a ≤ b)
    {i j : ℕ} (hi : i < K₁ + K₂ + 1) (him : i ≠ K₁)
    (hij : joinedLevels hl.cut hr.cut K₁ i ≤ j)
    (hjnext : j ≤ joinedLevels hl.cut hr.cut K₁ (i + 1)) :
    (hp.population j : ℝ) ≤
      (mesh N j / mesh N (joinedLevels hl.cut hr.cut K₁ i)) ^ joinedDimension K₁ c ε v s i *
        hp.population (joinedLevels hl.cut hr.cut K₁ i) :=
  population_ratio_of_profile_lower hN hp hne hij
    ((hjnext.trans (joinedLevels_bounds hl hr hab (by omega)).2).trans hHn)
    (joined_clipped_lower_profile hl hr hi him hij hjnext)

theorem joined_rate_le_three {K i : ℕ} {c ε v s γ e : ℝ}
    (hv : v ≤ 2) (hs : 0 ≤ s) (hs1 : s ≤ 1) (hγ : 0 ≤ γ) (he : e ≤ 1) :
    (joinedDimension K c ε v s i + s) / 2 - γ + (if i = K then e else 0) ≤ 3 := by
  have hdim : joinedDimension K c ε v s i ≤ 2 := by
    by_cases hi : i = K
    · simpa only [joinedDimension, ite_eq_left hi] using hv
    · exact (by
        rw [joinedDimension, ite_eq_right hi]
        exact (min_le_right _ _).trans (by linarith only [hs]))
  have hboost : (if i = K then e else 0) ≤ 1 := by split_ifs <;> linarith only [he]
  linarith only [hdim, hs1, hγ, hboost]

/-- A fixed number of short windows has a fixed total length budget. -/
theorem short_window_length_sum (J : ℕ) (lev : ℕ → ℕ) (h : ℝ) :
    (∑ i ∈ (range J).filter (fun i => (lev (i + 1) : ℝ) - lev i ≤ h),
      ((lev (i + 1) : ℝ) - lev i)) ≤ J * max h 0 := by
  have hh : ∀ i ∈ (range J).filter (fun i => (lev (i + 1) : ℝ) - lev i ≤ h),
      (lev (i + 1) : ℝ) - lev i ≤ max h 0 := by
    intro i hi
    exact (mem_filter.mp hi).2.trans (le_max_left _ _)
  have hs := sum_le_sum hh
  simp only [sum_const, nsmul_eq_mul] at hs
  have hcard : ((range J).filter (fun i => (lev (i + 1) : ℝ) - lev i ≤ h)).card ≤ J := by
    exact (card_filter_le _ _).trans_eq (card_range J)
  exact hs.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (le_max_right _ _))

/-- All short windows can be omitted at a cost proportional to their total
length and a uniform upper bound on their scalar exponents. -/
theorem long_window_sum_lower (J : ℕ) (lev : ℕ → ℕ) (rate : ℕ → ℝ) {h C : ℝ}
    (hC : 0 ≤ C) (hmono : ∀ i : ℕ, i < J → lev i ≤ lev (i + 1))
    (hrate : ∀ i : ℕ, i < J → rate i ≤ C) :
    (∑ i ∈ range J, rate i * ((lev (i + 1) : ℝ) - lev i)) - C * J * max h 0 ≤
      ∑ i ∈ (range J).filter (fun i => h < (lev (i + 1) : ℝ) - lev i),
        rate i * ((lev (i + 1) : ℝ) - lev i) := by
  have hshort : (∑ i ∈ (range J).filter (fun i => (lev (i + 1) : ℝ) - lev i ≤ h),
      rate i * ((lev (i + 1) : ℝ) - lev i)) ≤ C * J * max h 0 := by
    calc
      _ ≤ ∑ i ∈ (range J).filter (fun i => (lev (i + 1) : ℝ) - lev i ≤ h),
          C * ((lev (i + 1) : ℝ) - lev i) := by
        apply sum_le_sum
        intro i hi
        have hiJ := mem_range.mp (mem_filter.mp hi).1
        exact mul_le_mul_of_nonneg_right (hrate i hiJ)
          (sub_nonneg.mpr (Nat.cast_le.mpr (hmono i hiJ)))
      _ = C * (∑ i ∈ (range J).filter (fun i => (lev (i + 1) : ℝ) - lev i ≤ h),
          ((lev (i + 1) : ℝ) - lev i)) := (mul_sum _ _ _).symm
      _ ≤ C * (J * max h 0) := mul_le_mul_of_nonneg_left (short_window_length_sum J lev h) hC
      _ = _ := by ring
  have hsplit := sum_filter_add_sum_filter_not (range J)
    (fun i => (lev (i + 1) : ℝ) - lev i ≤ h)
    (fun i => rate i * ((lev (i + 1) : ℝ) - lev i))
  simp only [not_le] at hsplit
  linarith only [hshort, hsplit]

/-- The marked level array carries the entire critical-clamped scalar budget. -/
theorem joined_incidence_sum_lower {f : ℕ → ℝ} {o a b n K₁ K₂ : ℕ}
    {c ε s γ e E : ℝ} (hl : SuperlinearPartition f o a K₁ c ε)
    (hr : SuperlinearPartition f b n K₂ c ε) (hab : a < b) (hE : 0 ≤ E)
    (hcapL : ∀ i : ℕ, i < K₁ →
      ((c + ε * i) - (2 - s)) * ((hl.cut (i + 1) : ℝ) - hl.cut i) ≤ E)
    (hcapR : ∀ i : ℕ, i < K₂ →
      ((c + ε * i) - (2 - s)) * ((hr.cut (i + 1) : ℝ) - hr.cut i) ≤ E) :
    (f n - f o + s * ((n : ℝ) - o)) / 2 - γ * ((n : ℝ) - o) +
        e * ((b : ℝ) - a) - ε / 2 * (((a : ℝ) - o) + ((n : ℝ) - b)) -
        (K₁ + K₂ : ℕ) * E / 2 ≤
      ∑ i ∈ range (K₁ + K₂ + 1),
        ((joinedDimension K₁ c ε (chordSlope f a b) s i + s) / 2 - γ +
          if i = K₁ then e else 0) *
            ((joinedLevels hl.cut hr.cut K₁ (i + 1) : ℝ) - joinedLevels hl.cut hr.cut K₁ i) := by
  let F : ℕ → ℝ := fun i =>
    ((joinedDimension K₁ c ε (chordSlope f a b) s i + s) / 2 - γ + if i = K₁ then e else 0) *
      ((joinedLevels hl.cut hr.cut K₁ (i + 1) : ℝ) - joinedLevels hl.cut hr.cut K₁ i)
  have hleft (i : ℕ) (hi : i < K₁) : F i =
      ((min (c + ε * i) (2 - s) + s) / 2 - γ) * ((hl.cut (i + 1) : ℝ) - hl.cut i) := by
    dsimp [F]
    rw [joinedLevels_left _ _ hi.le, joinedLevels_left _ _ (by omega)]
    simp only [joinedDimension, ite_eq_right (Nat.ne_of_lt hi), joinedRawDimension,
      ite_eq_left hi, add_zero]
  have hmarker : F K₁ = (f b - f a + s * ((b : ℝ) - a)) / 2 -
      γ * ((b : ℝ) - a) + e * ((b : ℝ) - a) := by
    dsimp [F]
    rw [(joinedLevels_marker hl hr).1, (joinedLevels_marker hl hr).2]
    simp only [joinedDimension, ite_true]
    have hh : chordSlope f a b * ((b : ℝ) - a) = f b - f a := by
      have hlen : (b : ℝ) - a ≠ 0 := ne_of_gt (sub_pos.mpr (Nat.cast_lt.mpr hab))
      dsimp [chordSlope]
      field_simp [hlen]
    linear_combination hh / 2
  have hright (i : ℕ) (_hi : i < K₂) : F (K₁ + 1 + i) =
      ((min (c + ε * i) (2 - s) + s) / 2 - γ) * ((hr.cut (i + 1) : ℝ) - hr.cut i) := by
    have hgt : K₁ < K₁ + 1 + i := by omega
    have hne : K₁ + 1 + i ≠ K₁ := by omega
    have hnot : ¬ K₁ + 1 + i < K₁ := by omega
    have heq : K₁ + 1 + i - (K₁ + 1) = i := by omega
    have heq' : K₁ + 1 + i + 1 - (K₁ + 1) = i + 1 := by omega
    dsimp [F]
    rw [joinedLevels_right _ _ hgt, joinedLevels_right _ _ (by omega), heq, heq']
    simp only [joinedDimension, ite_eq_right hne, joinedRawDimension, ite_eq_right hnot, heq, add_zero]
  have hsum : (∑ i ∈ range (K₁ + K₂ + 1), F i) =
      (∑ i ∈ range K₁, ((min (c + ε * i) (2 - s) + s) / 2 - γ) *
        ((hl.cut (i + 1) : ℝ) - hl.cut i)) +
      ((f b - f a + s * ((b : ℝ) - a)) / 2 - γ * ((b : ℝ) - a) + e * ((b : ℝ) - a)) +
      (∑ i ∈ range K₂, ((min (c + ε * i) (2 - s) + s) / 2 - γ) *
        ((hr.cut (i + 1) : ℝ) - hr.cut i)) := by
    rw [show K₁ + K₂ + 1 = (K₁ + 1) + K₂ by omega, sum_range_add, sum_range_succ, hmarker]
    have hls := sum_congr (s₁ := range K₁) rfl (fun i hi => hleft i (mem_range.mp hi))
    have hrs := sum_congr (s₁ := range K₂) rfl (fun i hi => hright i (mem_range.mp hi))
    rw [hls, hrs]
  change _ ≤ ∑ i ∈ range (K₁ + K₂ + 1), F i
  rw [hsum]
  exact two_clipped_partitions_one_gain hl hr hE hcapL hcapR

end Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.ProfileSelection
