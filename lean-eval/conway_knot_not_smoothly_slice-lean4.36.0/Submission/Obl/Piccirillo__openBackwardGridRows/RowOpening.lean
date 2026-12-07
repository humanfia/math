import Submission.Obl.Piccirillo__openBackwardGridRows.GridEdges

namespace Submission.Obl.Piccirillo__openBackwardGridRows

open Set

noncomputable section

/-- Subdivision vertices 2, 3 and 4 are the three marks of a backward row. -/
def rowFraction : ℕ → ℝ
  | 0 => 0 | 1 => 1/8 | 2 => 1/4 | 3 => 1/2 | 4 => 3/4
  | 5 => 13/16 | 6 => 7/8 | 7 => 15/16 | _ => 1

def openedTime (N a b : ℝ) : ℕ → ℝ
  | 0 => a | 1 | 2 | 3 | 4 | 5 => N | 6 | 7 => -1 | _ => b

def openingTime (N a b s : ℝ) (j : ℕ) : ℝ :=
  if b < a then mix (mix a b (rowFraction j)) (openedTime N a b j) s
  else mix a b (rowFraction j)

/-- The two shoulders lift during the motion and come back to height zero at its end. -/
def bendHeight (s : ℝ) : ℕ → ℝ
  | 0 => 0 | 1 => 10*s*(1-s) | 2 => 25*s | 3 => 50*s | 4 => 75*s
  | 5 | 6 => 100*s | 7 => 10*s*(1-s) | _ => 0

def openingHeight (a b s : ℝ) (j : ℕ) : ℝ := if b < a then bendHeight s j else 0

def rowSample (f : ℕ → ℝ) (j : ℕ) (u : ℝ) : ℝ := mix (f j) (f (j+1)) u

/-- Index 8 represents just the endpoint, and the other indices represent half-open edges. -/
def RowParam (j : ℕ) (u : ℝ) : Prop := j ≤ 8 ∧ u ∈ Ico (0:ℝ) 1 ∧ (j = 8 → u = 0)

private theorem mix_le {a b c u : ℝ} (ha : a ≤ c) (hb : b ≤ c) (hu : u ∈ Icc 0 1) :
    mix a b u ≤ c := by
  unfold mix
  nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hu.2),
    mul_nonneg (sub_nonneg.mpr hb) hu.1]

private theorem le_mix {a b c u : ℝ} (ha : c ≤ a) (hb : c ≤ b) (hu : u ∈ Icc 0 1) :
    c ≤ mix a b u := by
  unfold mix
  nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hu.2),
    mul_nonneg (sub_nonneg.mpr hb) hu.1]

private theorem mix_lt {a b c u : ℝ} (ha : a < c) (hb : b ≤ c) (hu : u ∈ Ico 0 1) :
    mix a b u < c := by
  unfold mix
  nlinarith [mul_pos (sub_pos.mpr ha) (sub_pos.mpr hu.2), mul_nonneg (sub_nonneg.mpr hb) hu.1]

private theorem mix_lt_mix {a b c d u : ℝ} (hac : a < c) (hbd : b < d)
    (hu : u ∈ Icc 0 1) : mix a b u < mix c d u := by
  by_cases he : u = 1
  · simp [he, mix, hbd]
  · unfold mix
    nlinarith [mul_pos (sub_pos.mpr hac) (sub_pos.mpr (hu.2.lt_of_ne he)),
      mul_nonneg (sub_nonneg.mpr hbd.le) hu.1]

private theorem mix_inj' {a b : ℝ} (hab : a ≠ b) : Function.Injective (mix a b) := by
  intro u v h
  exact mul_right_cancel₀ (sub_ne_zero.mpr hab.symm) (add_left_cancel h)

private theorem sample_eq_of_mono {f : ℕ → ℝ} {lo hi j k : ℕ} {u v : ℝ}
    (hj : j ∈ Icc lo hi) (hk : k ∈ Icc lo hi) (hu : RowParam j u) (hv : RowParam k v)
    (step : ∀ i ∈ Icc lo hi, i < 8 → f i < f (i+1))
    (h : rowSample f j u = rowSample f k v) : j = k ∧ u = v := by
  have sep {i l : ℕ} {x y : ℝ} (hi' : i ∈ Icc lo hi) (hl : l ∈ Icc lo hi)
      (hx : RowParam i x) (hy : RowParam l y) (hil : i < l) :
      rowSample f i x < rowSample f l y := by
    have hmax := hy.1
    have h₁ : rowSample f i x < f (i+1) := mix_lt (step i hi' (by omega)) le_rfl hx.2.1
    have walk {k : ℕ} (hik : i+1 ≤ k) (hkl : k ≤ l) : f (i+1) ≤ f k := by
      induction k, hik using Nat.le_induction with
      | base => rfl
      | succ k hk ih =>
        exact (ih (by omega)).trans (step k ⟨by have := hi'.1; omega, by have := hl.2; omega⟩ (by omega)).le
    apply (h₁.trans_le (walk hil le_rfl)).trans_le
    by_cases he : l = 8
    · simp [rowSample, hy.2.2 he, mix]
    · exact le_mix le_rfl (step l hl (by omega)).le (Ico_subset_Icc_self hy.2.1)
  rcases lt_trichotomy j k with e | rfl | e
  · exact ((sep hj hk hu hv e).ne h).elim
  · refine ⟨rfl, ?_⟩
    by_cases he : j = 8
    · rw [hu.2.2 he, hv.2.2 he]
    · exact mix_inj' (step j hj (by have := hu.1; omega)).ne h
  · exact ((sep hk hj hv hu e).ne h.symm).elim

private theorem fraction_step (j : ℕ) (hj : j < 8) : rowFraction j < rowFraction (j+1) := by
  interval_cases j <;> norm_num [rowFraction]

private theorem original_step {a b : ℝ} (hab : a < b) {j : ℕ} (hj : j < 8) :
    mix a b (rowFraction j) < mix a b (rowFraction (j+1)) := by
  unfold mix
  exact add_lt_add_right (mul_lt_mul_of_pos_right (fraction_step j hj) (sub_pos.mpr hab)) _

private theorem original_back_step {a b : ℝ} (hba : b < a) {j : ℕ} (hj : j < 8) :
    mix a b (rowFraction (j+1)) < mix a b (rowFraction j) := by
  unfold mix
  exact add_lt_add_right (mul_lt_mul_of_neg_right (fraction_step j hj) (sub_neg.mpr hba)) _

private theorem sample_neg (f : ℕ → ℝ) (j : ℕ) (u : ℝ) :
    rowSample (fun i => -f i) j u = -rowSample f j u := by simp [rowSample, mix]; ring

theorem openingHeight_nonneg {a b s : ℝ} (hs : s ∈ Icc 0 1) (j : ℕ) :
    0 ≤ openingHeight a b s j := by
  unfold openingHeight
  split
  · have h₁ := hs.1
    have h₂ := sub_nonneg.mpr hs.2
    by_cases h : j ≤ 7
    · interval_cases j <;> simp only [bendHeight] <;> positivity
    · obtain ⟨l,rfl⟩ : ∃ l, 8 + l = j := by
        exact ⟨_, (Nat.add_sub_of_le (show 8 ≤ j by omega))⟩
      simp [Nat.add_comm 8, bendHeight]
  · rfl

theorem opening_sample_nonneg {a b s u : ℝ} (hs : s ∈ Icc 0 1) (hu : u ∈ Icc 0 1) (j : ℕ) :
    0 ≤ rowSample (openingHeight a b s) j u :=
  le_mix (openingHeight_nonneg hs _) (openingHeight_nonneg hs _) hu

private theorem bend_left_step {s : ℝ} (hs : 0 < s) (hs' : s < 1) {j : ℕ} (hj : j ≤ 4) :
    bendHeight s j < bendHeight s (j+1) := by
  have hp := mul_pos hs (sub_pos.mpr hs')
  interval_cases j <;> norm_num [bendHeight] <;> nlinarith [sq_nonneg s]

private theorem bend_right_step {s : ℝ} (hs : 0 < s) (hs' : s < 1) {j : ℕ}
    (hj : 6 ≤ j) (hj' : j < 8) : bendHeight s (j+1) < bendHeight s j := by
  have hp := mul_pos hs (sub_pos.mpr hs')
  interval_cases j <;> norm_num [bendHeight] <;> nlinarith [sq_nonneg s]

private theorem lift_sample_lt {s : ℝ} (hs : 0 < s) {j : ℕ} (hj : j ≤ 4) {u : ℝ}
    (hu : u ∈ Ico 0 1) : rowSample (bendHeight s) j u < 100*s := by
  apply mix_lt _ _ hu <;> interval_cases j <;> norm_num [bendHeight] <;> nlinarith [sq_nonneg s]

private theorem drop_sample_lt {s : ℝ} (hs : 0 < s) {j : ℕ} (hj : 7 ≤ j) (hj' : j ≤ 8)
    {u : ℝ} (hu : u ∈ Ico 0 1) : rowSample (bendHeight s) j u < 100*s := by
  apply mix_lt _ _ hu <;> interval_cases j <;> norm_num [bendHeight] <;> nlinarith [sq_nonneg s]

private def timeCut (a b s : ℝ) : ℝ := mix (mix a b (27/32)) ((a+b)/2) s

private theorem left_cut {N a b s : ℝ} (hba : b < a) (ha : a < N) (hs : s ∈ Icc 0 1)
    {j : ℕ} (hj : j ≤ 5) : timeCut a b s < openingTime N a b s j := by
  rw [openingTime, ite_eq_left hba]
  apply mix_lt_mix _ _ hs
  · interval_cases j <;> norm_num [rowFraction, mix] <;> linarith
  · interval_cases j <;> norm_num [openedTime] <;> linarith

private theorem right_cut {N a b s : ℝ} (hba : b < a) (hb : 0 ≤ b) (hs : s ∈ Icc 0 1)
    {j : ℕ} (hj : 6 ≤ j) (hj' : j ≤ 9) : openingTime N a b s j < timeCut a b s := by
  rw [openingTime, ite_eq_left hba]
  apply mix_lt_mix _ _ hs
  · interval_cases j <;> norm_num [rowFraction, mix] <;> linarith
  · interval_cases j <;> norm_num [openedTime] <;> linarith

private theorem rowSample_add (f h : ℕ → ℝ) (j : ℕ) (u : ℝ) :
    rowSample (fun i => f i + h i) j u = rowSample f j u + rowSample h j u := by
  simp [rowSample, mix]
  ring

private theorem rowSample_sub (f h : ℕ → ℝ) (j : ℕ) (u : ℝ) :
    rowSample (fun i => f i - h i) j u = rowSample f j u - rowSample h j u := by
  simp [rowSample, mix]
  ring

private theorem backward_samples_ordered {N a b s : ℝ} (hba : b < a) (ha : a < N)
    (hb : 0 ≤ b) (hs : s ∈ Icc 0 1) (hs₀ : 0 < s) {j k : ℕ} {u v : ℝ}
    (hu : RowParam j u) (hv : RowParam k v) (hjk : j ≤ k)
    (ht : rowSample (openingTime N a b s) j u = rowSample (openingTime N a b s) k v)
    (hy : rowSample (bendHeight s) j u = rowSample (bendHeight s) k v) :
    j = k ∧ u = v := by
  let T := openingTime N a b s
  have hj := hu.1
  have hk := hv.1
  have bridgeH (w : ℝ) : rowSample (bendHeight s) 5 w = 100*s := by simp [rowSample, mix, bendHeight]
  by_cases hl : k ≤ 4
  · by_cases he : s = 1
    · apply sample_eq_of_mono (f := fun i => T i + bendHeight s i) (lo := 0) (hi := 4)
        ⟨Nat.zero_le _, by omega⟩ ⟨Nat.zero_le _, hl⟩ hu hv
      · intro i hi _
        have hi' := hi.2
        subst s
        interval_cases i <;> norm_num [T, openingTime, hba, mix, openedTime, bendHeight]; linarith
      · rw [rowSample_add, rowSample_add, hy]
        exact congrArg (· + _) ht
    · exact sample_eq_of_mono (f := bendHeight s) (lo := 0) (hi := 4) ⟨Nat.zero_le _, by omega⟩ ⟨Nat.zero_le _, hl⟩
        hu hv (fun _ h _ => bend_left_step hs₀ (hs.2.lt_of_ne he) h.2) hy
  by_cases hr : 6 ≤ j
  · by_cases he : s = 1
    · apply sample_eq_of_mono (f := fun i => T i - bendHeight s i) (lo := 6) (hi := 8)
        ⟨hr,hj⟩ ⟨by omega,hk⟩ hu hv
      · intro i hi hi'
        have hi'' := hi.1
        subst s
        interval_cases i <;> norm_num [T, openingTime, hba, mix, openedTime, bendHeight]; linarith
      · rw [rowSample_sub, rowSample_sub, hy]
        exact congrArg (· - _) ht
    · apply sample_eq_of_mono (f := fun i => -bendHeight s i) (lo := 6) (hi := 8)
        ⟨hr,hj⟩ ⟨by omega,hk⟩ hu hv
      · exact fun _ h h' => neg_lt_neg (bend_right_step hs₀ (hs.2.lt_of_ne he) h.1 h')
      · simpa only [sample_neg] using congrArg Neg.neg hy
  have gap : T 6 < T 5 :=
    (right_cut hba hb hs (j := 6) (by decide) (by decide)).trans (left_cut hba ha hs (by decide))
  by_cases hk₅ : k = 5
  · subst k
    by_cases hj₅ : j = 5
    · subst j
      exact ⟨rfl, mix_inj' gap.ne' ht⟩
    · exact ((lift_sample_lt hs₀ (by omega : j ≤ 4) hu.2.1).ne (hy.trans (bridgeH v))).elim
  by_cases hj₅ : j = 5
  · subst j
    by_cases hk₆ : k = 6
    · subst k
      have hsix : T 7 ≤ T 6 := by
        have hi := (original_back_step hba (j := 6) (by decide)).le
        simp only [T, openingTime, ite_eq_left hba, openedTime]
        unfold mix
        dsimp [mix] at hi
        nlinarith [mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr hs.2)]
      have hbridge : T 6 < rowSample T 5 u := by
        unfold rowSample mix
        nlinarith [mul_pos (sub_pos.mpr gap) (sub_pos.mpr hu.2.1.2)]
      exact ((mix_le le_rfl hsix (Ico_subset_Icc_self hv.2.1)).not_gt
        (ht ▸ hbridge : T 6 < rowSample T 6 v)).elim
    · exact ((drop_sample_lt hs₀ (by omega : 7 ≤ k) hk hv.2.1).ne (hy.symm.trans (bridgeH u))).elim
  have hleft : timeCut a b s < rowSample T j u := by
    have h₁ : timeCut a b s < T j := left_cut hba ha hs (by omega)
    have h₂ : timeCut a b s < T (j+1) := left_cut hba ha hs (by omega)
    have := mix_lt_mix h₁ h₂ (Ico_subset_Icc_self hu.2.1)
    simpa [rowSample, mix] using this
  have hright : rowSample T k v < timeCut a b s := by
    have h₁ : T k < timeCut a b s := right_cut hba hb hs (by omega) (by omega)
    have h₂ : T (k+1) < timeCut a b s := right_cut hba hb hs (by omega) (by omega)
    exact mix_lt h₁ h₂.le hv.2.1
  exact ((ht ▸ hleft : timeCut a b s < rowSample T k v).asymm hright).elim

/-- All segments of each moving row, together with its final point, are embedded. -/
theorem opening_samples_injective {N a b s : ℝ} (hne : a ≠ b) (ha : a < N) (hb : 0 ≤ b)
    (hs : s ∈ Icc 0 1) {j k : ℕ} {u v : ℝ} (hu : RowParam j u) (hv : RowParam k v)
    (ht : rowSample (openingTime N a b s) j u = rowSample (openingTime N a b s) k v)
    (hy : rowSample (openingHeight a b s) j u = rowSample (openingHeight a b s) k v) :
    j = k ∧ u = v := by
  rcases lt_or_gt_of_ne hne with hab | hba
  · apply sample_eq_of_mono (f := fun i => mix a b (rowFraction i)) (lo := 0) (hi := 8) ⟨Nat.zero_le _,hu.1⟩ ⟨Nat.zero_le _,hv.1⟩
      hu hv (fun _ _ hi => original_step hab hi)
    simpa only [rowSample, openingTime, ite_eq_right hab.not_gt] using ht
  by_cases hzero : s = 0
  · subst s
    apply sample_eq_of_mono (f := fun i => -mix a b (rowFraction i)) (lo := 0) (hi := 8)
      ⟨Nat.zero_le _,hu.1⟩ ⟨Nat.zero_le _,hv.1⟩ hu hv
    · exact fun _ _ hi => neg_lt_neg (original_back_step hba hi)
    · rw [sample_neg, sample_neg]
      congr 1
      simpa only [rowSample, openingTime, ite_eq_left hba, mix, zero_mul, add_zero] using ht
  have hpos := hs.1.lt_of_ne (Ne.symm hzero)
  have hy' : rowSample (bendHeight s) j u = rowSample (bendHeight s) k v := by
    simpa only [rowSample, openingHeight, ite_eq_left hba] using hy
  rcases le_total j k with h | h
  · exact backward_samples_ordered hba ha hb hs hpos hu hv h ht hy'
  · obtain ⟨h₁,h₂⟩ := backward_samples_ordered hba ha hb hs hpos hv hu h ht.symm hy'.symm
    exact ⟨h₁.symm,h₂.symm⟩

end

end Submission.Obl.Piccirillo__openBackwardGridRows
