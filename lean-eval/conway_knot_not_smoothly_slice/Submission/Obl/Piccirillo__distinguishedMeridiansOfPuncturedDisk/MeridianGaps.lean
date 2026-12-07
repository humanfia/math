-- Adapted from o011/x0019, b0b4384, MeridianGaps.lean (shared by x0085).
import Submission.Obl.Piccirillo__distinguishedMeridiansOfPuncturedDisk.SlitDisk

namespace Submission.Obl.Piccirillo__distinguishedMeridiansOfPuncturedDisk.Meridians

open Set Function Complex Filter
open scoped Topology unitInterval

variable {m : ℕ} {c : Fin m → ℂ}

/-- The vertical strip after precisely the first j branch values. -/
def InGap (c : Fin m → ℂ) (j : Fin (m+1)) (z : ℂ) : Prop :=
  (∀ i : Fin m, i.val < j.val → (c i).re < z.re) ∧
  (∀ i : Fin m, j.val ≤ i.val → z.re < (c i).re)

theorem InGap.ne_re {j : Fin (m+1)} {p : ℂ} (h : InGap c j p) (i : Fin m) :
    p.re ≠ (c i).re := (lt_or_ge i.val j.val).elim (fun e => (h.1 i e).ne') (fun e => (h.2 i e).ne)

theorem InGap.overlap {j : Fin (m+1)} {p : Base c} (h : InGap c j p.val) :
    p ∈ slit c (-1) ∩ slit c 1 :=
  ⟨fun i e => (h.ne_re i e).elim,fun i e => (h.ne_re i e).elim⟩

theorem exists_gap (mono : StrictMono fun i => (c i).re) {p : Base c}
    (hp : p ∈ slit c (-1) ∩ slit c 1) : ∃ j, InGap c j p.val := by
  classical
  let S := Finset.univ.filter (fun i : Fin m => (c i).re < p.val.re)
  have hcard : S.card ≤ m := by simpa using Finset.card_le_univ S
  refine ⟨⟨S.card,by omega⟩,?_,?_⟩
  · intro i hi
    by_contra! h
    have sub : S ⊆ Finset.Iio i := by
      intro k hk
      apply Finset.mem_Iio.mpr
      apply mono.lt_iff_lt.mp
      exact (Finset.mem_filter.mp hk).2.trans_le h
    have hle := Finset.card_le_card sub
    rw [Fin.card_Iio] at hle
    exact (not_lt_of_ge hle) hi
  · intro i hi
    have ne : p.val.re ≠ (c i).re := fun h => by
      have a := hp.1 i h
      have b := hp.2 i h
      linarith
    apply lt_of_le_of_ne _ ne
    by_contra! h
    have sub : Finset.Iic i ⊆ S := fun k hk =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,(mono.monotone (Finset.mem_Iic.mp hk)).trans_lt h⟩
    have hle := Finset.card_le_card sub
    rw [Fin.card_Iic] at hle
    change S.card ≤ i.val at hi
    omega

private theorem strict_between {u v a t : ℝ} (hu : a < u) (hv : a < v) (ht : 0 ≤ t) (h₁ : t ≤ 1) :
    a < (1-t)*u+t*v := by
  rcases ht.eq_or_lt with h | h
  · simp [← h,hu]
  · nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr hu.le),mul_pos h (sub_pos.mpr hv)]

private theorem on_segment {j : Fin (m+1)} {x y : ℂ} (hx : InGap c j x) (hy : InGap c j y)
    (t : I) : InGap c j ((1-(t:ℝ)) • x + (t:ℝ) • y) := by
  constructor
  · intro i hi
    simpa [Complex.smul_re] using strict_between (hx.1 i hi) (hy.1 i hi) t.2.1 t.2.2
  · intro i hi
    have h := strict_between (neg_lt_neg (hx.2 i hi)) (neg_lt_neg (hy.2 i hi)) t.2.1 t.2.2
    simp only [Complex.add_re, Complex.smul_re,smul_eq_mul]
    linarith

theorem joined_gap {j : Fin (m+1)} {p q : Base c} (hp : InGap c j p.val) (hq : InGap c j q.val) :
    JoinedIn (slit c (-1) ∩ slit c 1) p q := by
  let z (t : I) := (1-(t:ℝ)) • p.val + (t:ℝ) • q.val
  have hd (t : I) : ‖z t‖ ≤ 1 := mem_closedBall_zero_iff.mp
    ((convex_closedBall (0 : ℂ) 1 : Convex ℝ _) (mem_closedBall_zero_iff.mpr p.property.1)
      (mem_closedBall_zero_iff.mpr q.property.1) (sub_nonneg.mpr t.2.2) t.2.1 (sub_add_cancel 1 (t:ℝ)))
  let f (t : I) : Base c := ⟨z t, hd t,fun i e => (on_segment hp hq t).ne_re i (congrArg Complex.re e)⟩
  exact ⟨⟨⟨f, (show Continuous z by dsimp [z]; fun_prop).subtype_mk _⟩,
    Subtype.ext (by simp [f,z]),Subtype.ext (by simp [f,z])⟩,fun t => (on_segment hp hq t).overlap⟩

theorem left_gap (hc : ∀ i, ‖c i‖ < 1) : InGap c 0 (-1) := by
  refine ⟨fun _ h => (Nat.not_lt_zero _ h).elim, fun i _ => ?_⟩
  simpa only [neg_re,one_re] using (abs_lt.mp ((abs_re_le_norm _).trans_lt (hc i))).1

theorem right_gap (hc : ∀ i, ‖c i‖ < 1) : InGap c (Fin.last m) 1 := by
  refine ⟨fun i _ => ?_,fun i h => (Nat.not_le_of_gt i.isLt h).elim⟩
  exact (abs_lt.mp ((abs_re_le_norm _).trans_lt (hc i))).2

noncomputable def leftPoint (c : Fin m → ℂ) (hc : ∀ i, ‖c i‖ < 1) : Base c :=
  ⟨-1,by simp,fun i e => (left_gap hc).ne_re i (congrArg Complex.re e)⟩

noncomputable def rightPoint (c : Fin m → ℂ) (hc : ∀ i, ‖c i‖ < 1) : Base c :=
  ⟨1,by simp,fun i e => (right_gap hc).ne_re i (congrArg Complex.re e)⟩

/-- A sufficiently small disk about a puncture misses all other slit lines.
Its left and right endpoints lie in the two adjacent overlap strips. -/
theorem small_radius (hc : ∀ i, ‖c i‖ < 1) (mono : StrictMono fun i => (c i).re) (i : Fin m) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ‖c i‖ + r < 1 ∧ 0 < r ∧
      (∀ k : Fin m, k < i → (c k).re < (c i).re-r) ∧ (∀ k : Fin m, i < k → (c i).re+r < (c k).re) := by
  have hr : ∀ᶠ r : ℝ in 𝓝 0, ‖c i‖+r < 1 := (isOpen_lt (continuous_const.add continuous_id) continuous_const).mem_nhds (show ‖c i‖ + (0 : ℝ) < 1 by rw [add_zero]; exact hc i)
  have lo (k : Fin m) : ∀ᶠ r : ℝ in 𝓝 0, k < i → (c k).re < (c i).re-r := by
    by_cases h : k < i
    · filter_upwards [(isOpen_lt continuous_const (continuous_const.sub continuous_id)).mem_nhds
        (show (c k).re < (c i).re - 0 by simpa using mono h)] with r h' _ using h'
    · exact .of_forall fun _ e => (h e).elim
  have hi (k : Fin m) : ∀ᶠ r : ℝ in 𝓝 0, i < k → (c i).re+r < (c k).re := by
    by_cases h : i < k
    · filter_upwards [(isOpen_lt (continuous_const.add continuous_id) continuous_const).mem_nhds
        (show (c i).re + 0 < (c k).re by simpa using mono h)] with r h' _ using h'
    · exact .of_forall fun _ e => (h e).elim
  exact (hr.filter_mono nhdsWithin_le_nhds).and ((show ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r from self_mem_nhdsWithin).and
    (((Filter.eventually_all.mpr lo).and (Filter.eventually_all.mpr hi)).filter_mono nhdsWithin_le_nhds))

theorem adjacent_gaps {i : Fin m} {r : ℝ} (hr : 0 < r)
    (lo : ∀ k : Fin m, k < i → (c k).re < (c i).re-r)
    (hi : ∀ k : Fin m, i < k → (c i).re+r < (c k).re) :
    InGap c i.castSucc (c i - r) ∧ InGap c i.succ (c i + r) := by
  simp only [InGap,Complex.add_re,Complex.sub_re,Complex.ofReal_re,Fin.val_castSucc,Fin.val_succ]
  refine ⟨⟨fun k h => lo k h,fun k h => ?_⟩,⟨fun k h => ?_,fun k h => hi k h⟩⟩
  · rcases lt_or_eq_of_le h with h | h
    · linarith [hi k h]
    · rw [Fin.ext h]
      linarith
  · rcases lt_or_eq_of_le (Nat.le_of_lt_succ h) with h | h
    · linarith [lo k h]
    · rw [Fin.ext h]
      linarith

theorem gap_point (hc : ∀ i, ‖c i‖ < 1) (mono : StrictMono fun i => (c i).re) (j : Fin (m+1)) :
    ∃ p : Base c, InGap c j p.val := by
  cases j using Fin.cases with
  | zero => exact ⟨leftPoint c hc,left_gap hc⟩
  | succ i =>
    obtain ⟨r,hd,hr,lo,hi⟩ := (small_radius hc mono i).exists
    have h := (adjacent_gaps hr lo hi).2
    have norm : ‖c i + r‖ ≤ 1 := (norm_add_le _ _).trans (by simpa [abs_of_pos hr] using hd.le)
    exact ⟨⟨_,norm,fun k e => h.ne_re k (congrArg Complex.re e)⟩,h⟩

end Submission.Obl.Piccirillo__distinguishedMeridiansOfPuncturedDisk.Meridians
