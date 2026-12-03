import Mathlib

open Set

namespace Submission.Obl.E197__two_varying_layer_ranks_null

noncomputable section

def openHalf : Set (AddCircle (1 : ℝ)) :=
  ((↑) : ℝ → AddCircle (1 : ℝ)) '' Ioo (0 : ℝ) (1 / 2)

theorem isOpen_openHalf : IsOpen openHalf := QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo

private theorem half_indicator {n : ℤ} {t : ℝ} (hlo : (n : ℝ) < 2*t)
    (hhi : 2*t < (n : ℝ)+1) :
    openHalf.indicator (fun _ ↦ (1 : ℝ)) (t : AddCircle (1 : ℝ)) =
      if n % 2 = 0 then 1 else 0 := by
  let k := n / 2
  have hk0 : ((k : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    rw [AddCircle.coe_eq_zero_iff]
    exact ⟨k, by simp [zsmul_eq_mul]⟩
  have he : ((t-(k : ℝ) : ℝ) : AddCircle (1 : ℝ)) = (t : AddCircle (1 : ℝ)) := by
    rw [AddCircle.coe_sub, hk0, sub_zero]
  split_ifs with h
  · apply indicator_of_mem
    have hn : n = 2*k := by dsimp [k]; omega
    have hnr : (n : ℝ) = 2*(k : ℝ) := by exact_mod_cast hn
    exact ⟨t-k, ⟨by linarith, by linarith⟩, he⟩
  · apply indicator_of_notMem
    rintro ⟨w, hw, hwc⟩
    have hn : n = 2*k+1 := by dsimp [k]; omega
    have hnr : (n : ℝ) = 2*(k : ℝ)+1 := by exact_mod_cast hn
    have hw' : w ∈ Ico (0 : ℝ) (0+1) := ⟨hw.1.le, by linarith [hw.2]⟩
    have ht' : t-k ∈ Ico (0 : ℝ) (0+1) := ⟨by linarith, by linarith⟩
    have := (AddCircle.coe_eq_coe_iff_of_mem_Ico hw' ht').mp (hwc.trans he.symm)
    linarith [hw.2]

private theorem origin_tile {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    ∃ (n : ℤ) (q : ℚ), 0 < q ∧ ∀ x ∈ Ioo (0 : ℝ) (q : ℝ),
      (n : ℝ) < 2*(a*x+b) ∧ 2*(a*x+b) < (n : ℝ)+1 := by
  rcases lt_or_gt_of_ne ha with hneg | hpos
  · let n := ⌈2*b⌉ - 1
    have hn : (n : ℝ) = (⌈2*b⌉ : ℝ)-1 := by dsimp [n]; push_cast; rfl
    have hlo : (n : ℝ) < 2*b := by linarith [Int.ceil_lt_add_one (2*b)]
    have hhi : 2*b ≤ (n : ℝ)+1 := by linarith [Int.le_ceil (2*b)]
    have hd : 0 < -2*a := by linarith
    obtain ⟨q, hq, hqr⟩ := exists_rat_btwn (div_pos (sub_pos.mpr hlo) hd)
    refine ⟨n,q,by exact_mod_cast hq, fun x hx => ?_⟩
    have := (lt_div_iff₀ hd).mp (hx.2.trans hqr)
    constructor <;> nlinarith [mul_neg_of_neg_of_pos hneg hx.1]
  · let n := ⌊2*b⌋
    have hlo : (n : ℝ) ≤ 2*b := Int.floor_le _
    have hhi : 2*b < (n : ℝ)+1 := Int.lt_floor_add_one _
    have hd := mul_pos (by norm_num : (0 : ℝ)<2) hpos
    obtain ⟨q, hq, hqr⟩ := exists_rat_btwn (div_pos (sub_pos.mpr hhi) hd)
    refine ⟨n,q,by exact_mod_cast hq, fun x hx => ?_⟩
    have := (lt_div_iff₀ hd).mp (hx.2.trans hqr)
    constructor <;> nlinarith [mul_pos hpos hx.1]

/-- At fixed angle, a moving half-arc has a constant indicator on an initial
band, and the opposite indicator on its translate by one half-period. -/
theorem half_indicator_intervals (z : AddCircle (1 : ℝ)) {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    ∃ (q : ℚ) (s v : ℝ), 0 < q ∧ 0 < s ∧ (v = 0 ∨ v = 1) ∧
      (∀ x ∈ Ioo (0 : ℝ) (q : ℝ), openHalf.indicator (fun _ ↦ (1 : ℝ))
        (z - ((a*x+b : ℝ) : AddCircle (1 : ℝ))) = v) ∧
      (∀ x ∈ Ioo s (s+(q : ℝ)), openHalf.indicator (fun _ ↦ (1 : ℝ))
        (z - ((a*x+b : ℝ) : AddCircle (1 : ℝ))) = 1-v) := by
  obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective z
  let A := -a
  let B := u-b
  have hA : A ≠ 0 := neg_ne_zero.mpr ha
  have hz (x : ℝ) : (u : AddCircle (1 : ℝ)) - ((a*x+b : ℝ) : AddCircle (1 : ℝ)) =
      ((A*x+B : ℝ) : AddCircle (1 : ℝ)) := by
    rw [← AddCircle.coe_sub]
    congr 1; dsimp [A, B]; ring
  obtain ⟨n,q,hq,hn⟩ := origin_tile hA B
  let s := 1 / (2 * |A|)
  have hs : 0 < s := by dsimp [s]; positivity
  let v : ℝ := if n%2=0 then 1 else 0
  refine ⟨q,s,v,hq,hs,by dsimp [v]; split_ifs <;> simp,?_,?_⟩
  · intro x hx
    rw [hz]
    exact half_indicator (hn x hx).1 (hn x hx).2
  · intro x hx
    rw [hz]
    have hy := hn (x-s) ⟨by linarith [hx.1], by linarith [hx.2]⟩
    obtain ⟨i, hi, he⟩ : ∃ i : ℤ, (i=1 ∨ i= -1) ∧ 2*A*s = (i : ℝ) := by
      rcases lt_or_gt_of_ne hA with hneg | hpos
      · refine ⟨-1, Or.inr rfl, ?_⟩; dsimp [s]; rw [abs_of_neg hneg]; field_simp; norm_num
      · refine ⟨1, Or.inl rfl, ?_⟩; dsimp [s]; rw [abs_of_pos hpos]; field_simp; norm_num
    rw [half_indicator (n := n+i) (by push_cast; linarith [hy.1]) (by push_cast; linarith [hy.2])]
    dsimp only [v]
    rcases hi with rfl | rfl <;> split_ifs <;> norm_num <;> omega

end
end Submission.Obl.E197__two_varying_layer_ranks_null
