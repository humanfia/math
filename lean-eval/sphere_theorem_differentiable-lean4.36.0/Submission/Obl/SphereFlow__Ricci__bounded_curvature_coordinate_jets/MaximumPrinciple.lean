import Mathlib

open Set Filter
open scoped Topology

namespace Submission.Obl.SphereFlow__Ricci__bounded_curvature_coordinate_jets

/-- A maximum principle on a compact space and a half-open time interval.
At a spatial maximum above the barrier, a nonpositive time derivative prevents
crossing the barrier. No differentiable structure on the compact space is needed. -/
lemma maximum_bound_on_half_open_interval
    {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (u : ℝ → K → ℝ) (a T B : ℝ)
    (hcont : ContinuousOn (fun p : ℝ × K => u p.1 p.2) (Ico a T ×ˢ univ))
    (hinit : ∀ x, u a x ≤ B)
    (hmax : ∀ t ∈ Ioo a T, ∀ x, (∀ y, u t y ≤ u t x) → B < u t x →
      ∃ d : ℝ, HasDerivAt (fun s => u s x) d t ∧ d ≤ 0) :
    ∀ t ∈ Ico a T, ∀ x, u t x ≤ B := by
  intro t ht x
  by_contra hnot
  have hu : B < u t x := lt_of_not_ge hnot
  have hat : a < t := by
    rcases ht.1.eq_or_lt with heq | hlt
    · subst t
      exact (hu.not_ge (hinit x)).elim
    · exact hlt
  let ε : ℝ := (u t x - B) / (2 * (t - a))
  have hε : 0 < ε := div_pos (sub_pos.mpr hu) (by linarith)
  have hεmul : ε * (t - a) = (u t x - B) / 2 := by
    dsimp [ε]
    field_simp [sub_ne_zero.mpr hat.ne']
  let w : ℝ × K → ℝ := fun p => u p.1 p.2 - ε * (p.1 - a)
  have hw : ContinuousOn w (Icc a t ×ˢ univ) :=
    (hcont.mono (fun p (hp : p ∈ Icc a t ×ˢ (univ : Set K)) =>
      ⟨⟨hp.1.1, hp.1.2.trans_lt ht.2⟩, hp.2⟩)).sub
      (continuous_const.mul (continuous_fst.sub continuous_const)).continuousOn
  have hpoint : (t, x) ∈ Icc a t ×ˢ (univ : Set K) := ⟨⟨hat.le, le_rfl⟩, mem_univ x⟩
  obtain ⟨⟨r, z⟩, hrz, hrmax⟩ := (isCompact_Icc.prod isCompact_univ).exists_isMaxOn
    ⟨(t, x), hpoint⟩ hw
  have hlarge : B < w (r, z) := by
    have hle := hrmax hpoint
    dsimp [w] at hle ⊢
    linarith
  have har : a < r := by
    rcases hrz.1.1.eq_or_lt with heq | hlt
    · change a = r at heq
      subst r
      have hz := hinit z
      dsimp [w] at hlarge
      simp only [sub_self, mul_zero, sub_zero] at hlarge
      exact (hlarge.not_ge hz).elim
    · exact hlt
  have hrT : r < T := hrz.1.2.trans_lt ht.2
  have hspatial : ∀ y, u r y ≤ u r z := by
    intro y
    have hle := hrmax (show (r, y) ∈ Icc a t ×ˢ (univ : Set K) from ⟨hrz.1, mem_univ y⟩)
    dsimp [w] at hle
    linarith
  have habove : B < u r z := by
    have hnonneg : 0 ≤ ε * (r - a) := mul_nonneg hε.le (sub_nonneg.mpr har.le)
    dsimp [w] at hlarge
    linarith
  obtain ⟨d, hd, hdle⟩ := hmax r ⟨har, hrT⟩ z hspatial habove
  have hdw : HasDerivAt (fun s => w (s, z)) (d - ε) r := by
    convert! hd.fun_sub (((hasDerivAt_id r).sub_const a).const_mul ε) using 1
    simp
  have hdneg : d - ε < 0 := by linarith
  have hleft := (hasDerivAt_iff_tendsto_slope_left_right.mp hdw).1
  obtain ⟨q, hqneg, hq⟩ := ((hleft.eventually (gt_mem_nhds hdneg)).and
    (Ioo_mem_nhdsLT har)).exists
  have hqw := hrmax (show (q, z) ∈ Icc a t ×ˢ (univ : Set K) from
    ⟨⟨hq.1.le, hq.2.le.trans hrz.1.2⟩, mem_univ z⟩)
  rw [slope_def_field] at hqneg
  have hnonneg : 0 ≤ (w (q, z) - w (r, z)) / (q - r) :=
    div_nonneg_of_nonpos (sub_nonpos.mpr hqw) (sub_nonpos.mpr hq.2.le)
  exact hqneg.not_ge hnonneg

/-- A negative quadratic reaction at each spatial maximum gives a uniform bound
on a finite or half-open time interval. This is the scalar comparison step used
for Bernstein quantities once their evolution inequality has been established. -/
lemma bound_of_quadratic_dissipation
    {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (u : ℝ → K → ℝ) (a T B₀ C c : ℝ) (hc : 0 < c)
    (hcont : ContinuousOn (fun p : ℝ × K => u p.1 p.2) (Ico a T ×ˢ univ))
    (hinit : ∀ x, u a x ≤ B₀)
    (hevol : ∀ t ∈ Ioo a T, ∀ x, (∀ y, u t y ≤ u t x) →
      ∃ d : ℝ, HasDerivAt (fun s => u s x) d t ∧ d ≤ C - c * (u t x) ^ 2) :
    ∀ t ∈ Ico a T, ∀ x, u t x ≤ max B₀ (|C| / c + 1) := by
  apply maximum_bound_on_half_open_interval u a T (max B₀ (|C| / c + 1)) hcont
    (fun x => (hinit x).trans (le_max_left _ _))
  intro t ht x hx hu
  obtain ⟨d, hd, hde⟩ := hevol t ht x hx
  refine ⟨d, hd, ?_⟩
  have hux : |C| / c + 1 < u t x := (le_max_right _ _).trans_lt hu
  have hdiv : 0 ≤ |C| / c := div_nonneg (abs_nonneg C) hc.le
  have huone : 1 ≤ u t x := by linarith
  have hmul := (div_lt_iff₀ hc).mp (show |C| / c < u t x from by linarith)
  have hsq : u t x ≤ (u t x) ^ 2 := by nlinarith
  have hcsq := mul_le_mul_of_nonneg_left hsq hc.le
  nlinarith [le_abs_self C]

end Submission.Obl.SphereFlow__Ricci__bounded_curvature_coordinate_jets
