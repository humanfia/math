import Submission.Obl.Surgery__localizedTetrahedronTori.LinkedSpines

/-! The three source positions on each drilled page are 0, 1 and 2. Two
smooth steps position their images at the assigned edge blocks. -/

namespace Submission.Obl.Surgery__localizedTetrahedronTori
namespace PageHeights

open LinkedSpines
open scoped ContDiff

noncomputable section

def leaf : Fin 4 → Fin 3 → Leaf := ![
  ![(true,0),(false,1),(true,3)],
  ![(true,2),(false,3),(true,4)],
  ![(false,0),(false,2),(true,5)],
  ![(true,1),(false,4),(false,5)]]

theorem owner_leaf : ∀ i j, owner (leaf i j) = i := by decide

theorem leaf_of_owner : ∀ i l, owner l = i → ∃ j, leaf i j = l := by decide

def sgn (j : Fin 3) (t : ℝ) : ℝ := if t < (j.val:ℝ) then -1 else if (j.val:ℝ) < t then 1 else 0

theorem sgn_sign (j : Fin 3) (t : ℝ) :
    sgn j t = (SignType.sign (t-(j.val:ℝ)) : ℝ) := by
  rcases lt_trichotomy t (j.val:ℝ) with h | h | h
  · simp [sgn,h,sub_neg.mpr h]
  · simp [sgn,h]
  · simp [sgn,h,h.not_gt,sub_pos.mpr h]

theorem monotone_sgn (j : Fin 3) : Monotone (sgn j) := by
  intro s t h
  unfold sgn
  split_ifs <;> linarith

private theorem sgn_bounds (j : Fin 3) (t : ℝ) : -1 ≤ sgn j t ∧ sgn j t ≤ 1 := by
  unfold sgn
  split_ifs <;> norm_num

def offset (i : Fin 4) (t : ℝ) : ℝ := ∑ j : Fin 3, radius (leaf i j)*sgn j t

def anchor (i : Fin 4) (j : Fin 3) : ℝ := center (leaf i j)-offset i j.val

private theorem anchor_le (i : Fin 4) : anchor i 0 ≤ anchor i 1 ∧ anchor i 1 ≤ anchor i 2 := by
  fin_cases i <;> norm_num [anchor,offset,Fin.sum_univ_three,leaf,sgn,center,layer,radius]

private theorem anchor_bounds (i : Fin 4) :
    -3 ≤ anchor i 0 - ∑ j : Fin 3, radius (leaf i j) ∧
    anchor i 2 + ∑ j : Fin 3, radius (leaf i j) ≤ 44 := by
  fin_cases i <;> norm_num [anchor,offset,Fin.sum_univ_three,leaf,sgn,center,layer,radius]

private def step (t : ℝ) : ℝ := Real.smoothTransition (2*t-1/2)

private theorem step_smooth : ContDiff ℝ ∞ step :=
  Real.smoothTransition.contDiff.comp (by fun_prop : ContDiff ℝ ∞ (fun t : ℝ ↦ 2*t-1/2))

private theorem step_mono : Monotone step :=
  Real.smoothTransition.monotone.comp (show Monotone (fun t : ℝ ↦ 2*t-1/2) from fun _ _ h ↦ by dsimp; linarith)

def drift (i : Fin 4) (t : ℝ) : ℝ :=
  anchor i 0+(anchor i 1-anchor i 0)*step t+(anchor i 2-anchor i 1)*step (t-1)

theorem smooth_drift (i : Fin 4) : ContDiff ℝ ∞ (drift i) :=
  (contDiff_const.add (contDiff_const.mul step_smooth)).add
    (contDiff_const.mul (step_smooth.comp (contDiff_id.sub contDiff_const)))

theorem monotone_drift (i : Fin 4) : Monotone (drift i) := by
  intro t s h
  exact add_le_add (add_le_add_right (mul_le_mul_of_nonneg_left (step_mono h) (sub_nonneg.mpr (anchor_le i).1)) _)
    (mul_le_mul_of_nonneg_left (step_mono (sub_le_sub_right h _)) (sub_nonneg.mpr (anchor_le i).2))

private theorem step_low {x : ℝ} (hx : x ≤ 1/4) : step x = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
private theorem step_high {x : ℝ} (hx : 3/4 ≤ x) : step x = 1 := Real.smoothTransition.one_of_one_le (by linarith)

theorem drift_slab (i : Fin 4) (j : Fin 3) {t : ℝ} (ht : |t-(j.val:ℝ)| ≤ 1/4) :
    drift i t = anchor i j := by
  have h := abs_le.mp ht
  fin_cases j <;> norm_num at h <;> unfold drift
  · change _ = anchor i 0
    rw [step_low (by linarith),step_low (by linarith)]; ring
  · change _ = anchor i 1
    rw [step_high (by linarith),step_low (by linarith)]; ring
  · change _ = anchor i 2
    rw [step_high (by linarith),step_high (by linarith)]; ring

private theorem drift_bounds (i : Fin 4) (t : ℝ) : anchor i 0 ≤ drift i t ∧ drift i t ≤ anchor i 2 := by
  have h (s : ℝ) : 0 ≤ step s ∧ step s ≤ 1 := ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
  have ha := sub_nonneg.mpr (anchor_le i).1
  have hb := sub_nonneg.mpr (anchor_le i).2
  dsimp [drift]
  constructor
  · linarith [mul_nonneg ha (h t).1,mul_nonneg hb (h (t-1)).1]
  · linarith [mul_le_mul_of_nonneg_left (h t).2 ha,mul_le_mul_of_nonneg_left (h (t-1)).2 hb]

def height (i : Fin 4) (t : ℝ) : ℝ := drift i t + offset i t

theorem height_at (i : Fin 4) (j : Fin 3) : height i j.val = center (leaf i j) := by
  rw [height,drift_slab i j (by simp)]
  unfold anchor
  abel

theorem wire_time (i : Fin 4) {t : ℝ} (h : ∀ j : Fin 3, t ≠ (j.val:ℝ)) : height i t ∈ wireTimes i := by
  constructor
  · have hu : offset i t ≤ ∑ j : Fin 3, radius (leaf i j) :=
      Finset.sum_le_sum fun j _ ↦ by
        simpa using mul_le_mul_of_nonneg_left (sgn_bounds j t).2 (radius_pos (leaf i j)).le
    have hl : -(∑ j : Fin 3, radius (leaf i j)) ≤ offset i t := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_le_sum
      intro j _
      simpa using mul_le_mul_of_nonneg_left (sgn_bounds j t).1 (radius_pos (leaf i j)).le
    exact ⟨by dsimp [height]; linarith [(anchor_bounds i).1,(drift_bounds i t).1],
      by dsimp [height]; linarith [(anchor_bounds i).2,(drift_bounds i t).2]⟩
  intro l hl
  obtain ⟨j,rfl⟩ := leaf_of_owner i l hl
  let rest (s : ℝ) := drift i s + ∑ k ∈ Finset.univ.erase j, radius (leaf i k)*sgn k s
  have hm : Monotone rest := by
    intro s t hst
    exact add_le_add (monotone_drift i hst) (Finset.sum_le_sum fun k _ ↦
      mul_le_mul_of_nonneg_left (monotone_sgn k hst) (radius_pos _).le)
  have he (s : ℝ) : height i s = rest s + radius (leaf i j)*sgn j s := by
    unfold height rest offset
    rw [add_assoc,Finset.sum_erase_add _ _ (Finset.mem_univ j)]
  have hr : rest j.val = center (leaf i j) := by
    simpa [he,sgn] using height_at i j
  rw [he]
  rcases lt_or_gt_of_ne (h j) with h | h
  · rw [show sgn j t = -1 by simp [sgn,h]]
    have HH := hm h.le
    rw [hr] at HH
    nlinarith [sq_nonneg (rest t - center (leaf i j)),mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr HH) (radius_pos (leaf i j)).le]
  · rw [show sgn j t = 1 by simp [sgn,h,h.not_gt]]
    have HH := hm h.le
    rw [hr] at HH
    nlinarith [sq_nonneg (rest t - center (leaf i j)),mul_nonneg
      (sub_nonneg.mpr HH) (radius_pos (leaf i j)).le]

end
end PageHeights
end Submission.Obl.Surgery__localizedTetrahedronTori
