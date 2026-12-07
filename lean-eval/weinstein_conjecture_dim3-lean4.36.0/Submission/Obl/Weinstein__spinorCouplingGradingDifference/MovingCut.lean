import Mathlib

/-! # Bounding a window index by a moving cutoff -/

noncomputable section

open Set Filter
open scoped Topology

namespace Submission.Obl.Weinstein__spinorCouplingGradingDifference

/-- A comparison that holds on either side of every point of a closed interval
propagates from the left endpoint to the right endpoint. -/
private theorem propagate_le {f : ℝ → ℤ} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ x ∈ Icc a b, ∃ δ > 0, ∀ y ∈ Icc a b, |y - x| < δ →
      (y ≤ x → f y ≤ f x) ∧ (x ≤ y → f x ≤ f y)) : f a ≤ f b := by
  let U := {x | f a ≤ f x}
  let T := U ∩ Icc a b
  have ha : a ∈ T := ⟨show f a ≤ f a from le_rfl, left_mem_Icc.mpr hab⟩
  have hbd : BddAbove T := ⟨b, fun _ hx ↦ hx.2.2⟩
  refine mem_of_csSup_mem_of_forall_exists_gt (s := U) ?_ ha.1 hab ?_
  · let x := sSup T
    have hx : x ∈ Icc a b := ⟨le_csSup hbd ha, csSup_le ⟨a, ha⟩ (fun _ hy ↦ hy.2.2)⟩
    obtain ⟨δ, hδ, H⟩ := h x hx
    obtain ⟨y, hy, hyx⟩ := (lt_csSup_iff hbd ⟨a, ha⟩).1 (show x - δ < x by linarith)
    have hle : y ≤ x := le_csSup hbd hy
    exact hy.1.trans ((H y hy.2 (by rw [abs_of_nonpos (sub_nonpos.mpr hle)]; linarith)).1 hle)
  · rintro x ⟨hx, hxI⟩
    have hx' : x ∈ Icc a b := Ico_subset_Icc_self hxI
    obtain ⟨δ, hδ, H⟩ := h x hx'
    obtain ⟨y, hxy, hy⟩ := exists_between (lt_min hxI.2 (show x < x + δ by linarith))
    obtain ⟨hyb, hyd⟩ := lt_min_iff.mp hy
    exact ⟨y, hx.trans ((H y ⟨hxI.1.trans hxy.le, hyb.le⟩
      (by rw [abs_of_pos (sub_pos.mpr hxy)]; linarith)).2 hxy.le), hxy, hyb.le⟩

/-- The positive cutoff `c + K*t` moves faster than every spectral cluster.
On an interval with a fixed gap `w`, its window rank gains at least the
window increment at `w`. The half-open convention permits an eigenvalue at
the moving cutoff itself. -/
theorem moving_cut_increment (gap : ℝ → ℝ → Prop) (R : ℝ → ℝ → ℤ)
    {a b w c B K : ℝ} (hab : a ≤ b)
    (hB : 0 ≤ B) (hK : B < K) (hc : ∀ t ∈ Icc a b, 0 < c + K*t)
    (hcone : ∀ t ∈ Icc a b, ∀ z : ℝ, ∃ ε > 0, ∀ s ∈ Icc a b, ∀ e : ℝ,
      |s-t| < ε → |e-z| < ε → B * |s-t| < |e-z| → gap s e)
    (hmono : ∀ t ∈ Icc a b, Monotone (R t))
    (hempty : ∀ t ∈ Icc a b, ∀ l h, l ≤ h → (∀ e ∈ Ico l h, gap t e) → R t l = R t h)
    (htransport : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → ∀ l, 0 < l →
      (∀ v ∈ Icc x y, gap v l) → R x l - R x w = R y l - R y w) :
    R b w - R a w ≤ R b (c + K*b) - R a (c + K*a) := by
  suffices R a (c + K*a) - R a w ≤ R b (c + K*b) - R b w by omega
  apply propagate_le (f := fun t ↦ R t (c + K*t) - R t w) hab
  intro t ht
  let z := c + K*t
  have hz : 0 < z := hc t ht
  obtain ⟨ε, hε, H⟩ := hcone t ht z
  let d := min ε z / 2
  have hd : 0 < d := half_pos (lt_min hε hz)
  have hdε : d < ε := lt_of_le_of_lt (div_le_div_of_nonneg_right (min_le_left ..) (by norm_num)) (half_lt_self hε)
  have hdz : d < z := lt_of_le_of_lt (div_le_div_of_nonneg_right (min_le_right ..) (by norm_num)) (half_lt_self hz)
  have hK' : 0 < K := hB.trans_lt hK
  let δ := min ε (d / K)
  have hδ : 0 < δ := lt_min hε (div_pos hd hK')
  have small : ∀ s : ℝ, |s-t| < δ → K*|s-t| < d := by
    intro s hs
    simpa [mul_comm] using (lt_div_iff₀ hK').mp (hs.trans_le (min_le_right ..))
  have sides (s : ℝ) (hs : s ∈ Icc a b) (hst : |s-t| < δ) :
      gap s (z-d) ∧ gap s (z+d) := by
    have hsε := hst.trans_le (min_le_left ε (d/K))
    have hBd := ((mul_le_mul_of_nonneg_right hK.le (abs_nonneg (s-t))).trans_lt (small s hst))
    constructor
    · apply H s hs (z-d) hsε <;> simpa [abs_of_pos hd] using ‹_›
    · apply H s hs (z+d) hsε <;> simpa [abs_of_pos hd] using ‹_›
  refine ⟨δ, hδ, ?_⟩
  intro y hy hyt
  change (y ≤ t → R y (c+K*y) - R y w ≤ R t z - R t w) ∧
    (t ≤ y → R t z - R t w ≤ R y (c+K*y) - R y w)
  constructor
  · intro hle
    rcases hle.eq_or_lt with rfl | hlt
    · exact le_rfl
    have hnorm : |y-t| = t-y := by rw [abs_of_nonpos (sub_nonpos.mpr hlt.le)]; ring
    have hsmall := small y hyt
    rw [hnorm] at hsmall
    have hlow : z-d ≤ c+K*y := by dsimp [z]; nlinarith
    have hgap : ∀ e ∈ Ico (z-d) (c+K*y), gap y e := by
      intro e he
      have hez : e < z := by dsimp [z]; nlinarith [he.2, mul_pos hK' (sub_pos.mpr hlt)]
      apply H y hy e (hyt.trans_le (min_le_left ..))
      · rw [abs_of_neg (sub_neg.mpr hez)]; linarith [he.1]
      · rw [hnorm, abs_of_neg (sub_neg.mpr hez)]
        dsimp [z] at *
        nlinarith [he.2, mul_pos (sub_pos.mpr hK) (sub_pos.mpr hlt)]
    rw [← hempty y hy _ _ hlow hgap]
    have hh := htransport y hy t ht hlt.le (z-d) (sub_pos.mpr hdz) (fun v hv ↦
      (sides v (Icc_subset_Icc hy.1 ht.2 hv) (by
        rw [abs_of_nonpos (sub_nonpos.mpr hv.2)]
        rw [hnorm] at hyt
        linarith [hv.1])).1)
    exact hh.le.trans (sub_le_sub_right (hmono t ht (show z-d ≤ z by linarith)) _)
  · intro hle
    rcases hle.eq_or_lt with rfl | hlt
    · exact le_rfl
    have hnorm := abs_of_pos (sub_pos.mpr hlt)
    have hsmall := small y hyt
    rw [hnorm] at hsmall
    have hhigh : c+K*y ≤ z+d := by dsimp [z]; nlinarith
    have hgap : ∀ e ∈ Ico (c+K*y) (z+d), gap y e := by
      intro e he
      have hez : z < e := by dsimp [z]; nlinarith [he.1, mul_pos hK' (sub_pos.mpr hlt)]
      apply H y hy e (hyt.trans_le (min_le_left ..))
      · rw [abs_of_pos (sub_pos.mpr hez)]; linarith [he.2]
      · rw [hnorm, abs_of_pos (sub_pos.mpr hez)]
        dsimp [z] at *
        nlinarith [he.1, mul_pos (sub_pos.mpr hK) (sub_pos.mpr hlt)]
    rw [hempty y hy _ _ hhigh hgap]
    have hh := htransport t ht y hy hlt.le (z+d) (by linarith) (fun v hv ↦
      (sides v (Icc_subset_Icc ht.1 hy.2 hv) (by
        rw [abs_of_nonneg (sub_nonneg.mpr hv.1)]
        rw [hnorm] at hyt
        linarith [hv.2])).2)
    exact (sub_le_sub_right (hmono t ht (show z ≤ z+d by linarith)) _).trans hh.le

/-- Upper and lower bounds for an index written as a sum of window increments.
The forward cut starts at width one. The second cut travels in the reverse
direction, so each bound uses the wide window at its own terminal endpoint. -/
theorem moving_cut_sum (gap : ℝ → ℝ → Prop) (R : ℝ → ℝ → ℤ)
    {B K : ℝ} (hB : 0 ≤ B) (hK : B < K)
    (hcone : ∀ t ∈ Icc (0:ℝ) 1, ∀ z : ℝ, ∃ ε > 0, ∀ s ∈ Icc (0:ℝ) 1, ∀ e : ℝ,
      |s-t| < ε → |e-z| < ε → B * |s-t| < |e-z| → gap s e)
    (hpos : ∀ t w, 0 ≤ R t w)
    (hmono : ∀ t ∈ Icc (0:ℝ) 1, Monotone (R t))
    (hempty : ∀ t ∈ Icc (0:ℝ) 1, ∀ l h, l ≤ h → (∀ e ∈ Ico l h, gap t e) → R t l = R t h)
    (htrans : ∀ x y : ℝ, x ≤ y → ∀ l w : ℝ, 0 < l → 0 < w →
      (∀ v ∈ Icc x y, gap v l ∧ gap v w) → R x l - R x w = R y l - R y w)
    {N : ℕ} (s : Fin (N+1) → ℝ) (w : Fin N → ℝ)
    (hs0 : s 0 = 0) (hs1 : s (Fin.last N) = 1) (hsm : Monotone s)
    (hw : ∀ j, 0 < w j ∧ ∀ x ∈ Icc (s j.castSucc) (s j.succ), gap x (w j)) :
    let n := ∑ j, (R (s j.succ) (w j) - R (s j.castSucc) (w j));
    -R 0 (1+K) ≤ n ∧ n ≤ R 1 (1+K) := by
  have hs (i : Fin (N+1)) : s i ∈ Icc (0:ℝ) 1 :=
    ⟨hs0 ▸ hsm (Fin.zero_le i), hs1 ▸ hsm (Fin.le_last i)⟩
  have piece (j : Fin N) : Icc (s j.castSucc) (s j.succ) ⊆ Icc (0:ℝ) 1 :=
    Icc_subset_Icc (hs _).1 (hs _).2
  have tel (f : ℝ → ℤ) : (∑ j : Fin N, (f (s j.succ) - f (s j.castSucc))) = f 1 - f 0 := by
    have h := (Fin.sum_univ_succ (f ∘ s)).symm.trans (Fin.sum_univ_castSucc (f ∘ s))
    simp only [Function.comp_apply,hs0,hs1] at h
    rw [Finset.sum_sub_distrib]
    omega
  have hK₀ : 0 ≤ K := hB.trans hK.le
  have hinc (j : Fin N) := moving_cut_increment gap R (w := w j) (c := 1)
    (hsm j.castSucc_le_succ) hB hK (fun t ht ↦ by
      have := (piece j ht).1
      positivity)
    (fun t ht z ↦ by
      obtain ⟨ε, hε, H⟩ := hcone t (piece j ht) z
      exact ⟨ε, hε, fun y hy ↦ H y (piece j hy)⟩)
    (fun t ht ↦ hmono t (piece j ht)) (fun t ht ↦ hempty t (piece j ht))
    (fun x hx y hy hxy l hl H ↦ htrans x y hxy l (w j) hl (hw j).1 fun v hv ↦
      ⟨H v hv, (hw j).2 v (Icc_subset_Icc hx.1 hy.2 hv)⟩)
  have hdec (j : Fin N) :
      R (s j.castSucc) (w j) - R (s j.succ) (w j) ≤
      R (s j.castSucc) (1 + K*(1-s j.castSucc)) - R (s j.succ) (1 + K*(1-s j.succ)) := by
    let a := s j.castSucc
    let b := s j.succ
    have back : ∀ {t : ℝ}, t ∈ Icc (1-b) (1-a) → 1-t ∈ Icc a b := by
      rintro t ⟨hl, hr⟩
      constructor <;> linarith
    have H := moving_cut_increment (fun t ↦ gap (1-t)) (fun t ↦ R (1-t)) (w := w j) (c := 1)
      (sub_le_sub_left (hsm j.castSucc_le_succ) 1) hB hK (fun t ht ↦ by
        have ht' := (hs j.succ).2
        have ht'' := ht.1
        have : 0 ≤ t := by linarith
        positivity)
      (fun t ht z ↦ by
        obtain ⟨ε, hε, h⟩ := hcone (1-t) (piece j (back ht)) z
        refine ⟨ε, hε, fun y hy e ↦ ?_⟩
        simpa [sub_sub_sub_cancel_left, abs_sub_comm t y] using h (1-y) (piece j (back hy)) e)
      (fun t ht ↦ hmono (1-t) (piece j (back ht)))
      (fun t ht ↦ hempty (1-t) (piece j (back ht)))
      (fun x hx y hy hxy l hl h ↦ (htrans (1-y) (1-x) (sub_le_sub_left hxy 1) l (w j) hl (hw j).1
        (fun v hv ↦ by
          have hv' : 1-v ∈ Icc x y := ⟨by linarith [hv.2], by linarith [hv.1]⟩
          exact ⟨by simpa using h (1-v) hv', (hw j).2 v
            (Icc_subset_Icc (back hy).1 (back hx).2 hv)⟩)).symm)
    simpa only [sub_sub_cancel] using H
  have hu := Finset.sum_le_sum (s := Finset.univ) (fun j _ ↦ hinc j)
  have hl := Finset.sum_le_sum (s := Finset.univ) (fun j _ ↦ hdec j)
  rw [show (∑ j : Fin N, (R (s j.castSucc) (1 + K*(1-s j.castSucc)) -
      R (s j.succ) (1 + K*(1-s j.succ)))) =
      -(∑ j : Fin N, (R (s j.succ) (1 + K*(1-s j.succ)) -
      R (s j.castSucc) (1 + K*(1-s j.castSucc)))) by
        simp only [← Finset.sum_neg_distrib, neg_sub]] at hl
  rw [tel (fun t ↦ R t (1+K*t))] at hu
  rw [tel (fun t ↦ R t (1+K*(1-t)))] at hl
  simp only [mul_zero, mul_one, sub_self, sub_zero, add_zero] at hu hl
  dsimp only
  simp only [Finset.sum_sub_distrib] at hu hl ⊢
  constructor <;> linarith [hpos 0 1, hpos 1 1]

end Submission.Obl.Weinstein__spinorCouplingGradingDifference
