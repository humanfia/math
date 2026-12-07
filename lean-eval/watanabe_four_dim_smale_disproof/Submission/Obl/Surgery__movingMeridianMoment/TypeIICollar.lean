-- Adapted from o012/x0027, Surgery__nonzeroClutchedTetrahedronIntegral/TypeIICollar.lean, in this LOT tree.
-- Adapted from o005/x0066, commit c2a3d7c, Submission/Obl/Disk__framedTetrahedronPeriod/TypeIICollar.lean.
import Submission.Obl.Surgery__movingMeridianMoment.TypeIICrossing
import Submission.Obl.Surgery__movingMeridianMoment.TypeIIRegluing

/-!
# Insertion of the meridian cap into the actual pushed-ball collar

The radius of the excised moving ball is r/2. Flatten its surrounding
collar onto the center, insert the cap there, and keep the actual meridian
coordinates of the ball motion outside. The formulas coincide on a band.
-/

namespace Submission.Obl.Surgery__movingMeridianMoment.TypeIICollar

open Set Metric Topology Filter TypeIISurface TypeIIFlux TypeIIMeridians TypeIICap TypeIIPush
open scoped unitInterval ContDiff

noncomputable section

variable (M : Model)

def radius (x : V) := ‖x-mark‖

private theorem mark_norm : ‖mark‖ ≤ 3/2 := by
  have h := WithLp.prod_norm_sq_eq_of_L2 mark
  change ‖mark‖^2 = ‖(1:ℂ)‖^2 + ‖(1:ℝ)‖^2 at h
  simp only [norm_one, one_pow] at h
  nlinarith [norm_nonneg mark]

private theorem mark_peg : ‖mark-peg‖ = 1 := by
  have h := WithLp.prod_norm_sq_eq_of_L2 (mark-peg)
  change ‖mark-peg‖^2 = ‖(1:ℂ)-1‖^2 + ‖(1:ℝ)-0‖^2 at h
  norm_num at h
  rcases h with h | h
  · exact h
  · linarith [norm_nonneg (mark-peg)]

theorem distance_bounds (x : V) :
    ‖x‖ ≤ 3/2+radius x ∧ 1 ≤ ‖x.fst‖+radius x ∧ 1 ≤ ‖x-peg‖+radius x := by
  have he := norm_add_le (x-mark) mark
  rw [sub_add_cancel] at he
  have h := norm_sub_norm_le (1:ℂ) x.fst
  rw [norm_sub_rev, norm_one] at h
  have hv : ‖x.fst-1‖ ≤ ‖x-mark‖ := WithLp.norm_fst_le ℂ (x-mark)
  have hp := norm_sub_le_norm_sub_add_norm_sub mark x peg
  rw [mark_peg, norm_sub_rev mark x] at hp
  unfold radius
  exact ⟨by linarith [mark_norm], by linarith, by linarith⟩

theorem region_bounds {x : V} (hx : x ∈ M.region) :
    M.r ≤ ‖x.fst‖ ∧ M.r ≤ ‖x-peg‖ ∧ M.r/2 ≤ radius x := by
  change 0 ≤ M.clearance x at hx
  unfold Model.clearance at hx
  simp only [le_min_iff, sub_nonneg] at hx
  exact hx.2

def flattenScale (r : ℝ) := Real.smoothTransition ((4*r-3*M.r)/M.r)
def flatten (x : V) := mark + flattenScale M (radius x) • (x-mark)
def capRadius (x : V) := 8*(radius x-M.r/2)/M.r

theorem flatten_inner {x : V} (hx : radius x ≤ 3*M.r/4) : flatten M x = mark := by
  have hs : flattenScale M (radius x) = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) M.positive.le)
  simp [flatten, hs]

theorem flatten_outer {x : V} (hx : M.r ≤ radius x) : flatten M x = x := by
  have hs : flattenScale M (radius x) = 1 :=
    Real.smoothTransition.one_of_one_le ((one_le_div M.positive).mpr (by linarith))
  simp [flatten, hs]

theorem flatten_nearer (x : V) : radius (flatten M x) ≤ radius x := by
  change ‖mark + _ - mark‖ ≤ _
  rw [add_sub_cancel_left, norm_smul, flattenScale, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)

theorem flatten_avoids {x : V} (hx : x ∈ M.region) :
    (flatten M x).fst ≠ 0 ∧ flatten M x ≠ peg := by
  rcases le_total M.r (radius x) with h | h
  · rw [flatten_outer M h]
    have hb := region_bounds M hx
    exact ⟨norm_pos_iff.mp (M.positive.trans_le hb.1),
      sub_ne_zero.mp (norm_pos_iff.mp (M.positive.trans_le hb.2.1))⟩
  · have hb := distance_bounds (flatten M x)
    have hd := (flatten_nearer M x).trans h
    exact ⟨norm_pos_iff.mp (by linarith [hb.2.1, M.small]),
      sub_ne_zero.mp (norm_pos_iff.mp (by linarith [hb.2.2, M.small]))⟩

theorem flow_avoids (s t : I) {x : V} (hx : x.fst ≠ 0) (hp : x ≠ peg) :
    (M.move (s,t) x).fst ≠ 0 ∧ M.move (s,t) x ≠ peg := by
  constructor
  · intro h
    have he := M.tunnel s t (M.move (s,t) x) (by rw [h, norm_zero]; linarith [M.positive])
    exact hx ((congrArg (fun y : V ↦ y.fst) ((M.move (s,t)).injective he)).symm.trans h)
  · intro h
    have he := M.stationaryBall s t peg (by simp; linarith [M.positive])
    exact hp ((M.move (s,t)).injective (h.trans he.symm))

theorem flatten_commutes (s : I) (x : V) :
    M.move (s,1) (flatten M x) = flatten M (M.move (s,1) x) := by
  by_cases h : radius x ≤ M.r
  · rw [M.return_mark s x h, M.return_mark s _ ((flatten_nearer M x).trans h)]
  · have hh : M.r ≤ radius (M.move (s,1) x) := by
      by_contra! hy
      have he := M.return_mark s _ hy.le
      exact h (((M.move (s,1)).injective he) ▸ hy.le)
    rw [flatten_outer M (le_of_not_ge h), flatten_outer M hh]

private theorem moved_center (s t : I) : M.move (s,t) mark = track (s,t) := by
  simpa using M.translate s t 0 (by simp [M.positive.le])

def stationary (x : V) : Target := physical (flatten M x)

def moving (p : ℝ × ℝ) (x : V) : Target :=
  physical (M.move p (flatten M x)) +
    (pair (capRadius M x) (coordinate p) - physical (track p))

theorem moving_inner (s t : I) {x : V} (hx : radius x ≤ 3*M.r/4) :
    moving M (s,t) x = pair (capRadius M x) (coordinate (s,t)) := by
  simp [moving, flatten_inner M hx, moved_center]

theorem moving_outer (s t : ℝ) {x : V} (hx : 5*M.r/8 ≤ radius x) :
    moving M (s,t) x = physical (M.move (s,t) (flatten M x)) := by
  have h : 1 ≤ capRadius M x := (one_le_div M.positive).mpr (by linarith)
  simp [moving, pair_top _ h, track]

theorem coordinate_collar {s t : ℝ} (h : s ≤ 1/8 ∨ 7/8 ≤ s ∨ t ≤ 1/8 ∨ 7/8 ≤ t) :
    6 ≤ |(coordinate (s,t)).re| ∨ 6 ≤ |(coordinate (s,t)).im| := by
  simp only [coordinate, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_I_re, Complex.mul_I_im, neg_zero, add_zero, zero_add]
  rcases h with h | h | h | h
  · exact Or.inl ((by linarith : 6 ≤ -(16*s-8)).trans (neg_le_abs _))
  · exact Or.inl ((by linarith : 6 ≤ 16*s-8).trans (le_abs_self _))
  · exact Or.inr ((by linarith : 6 ≤ -(16*t-8)).trans (neg_le_abs _))
  · exact Or.inr ((by linarith : 6 ≤ 16*t-8).trans (le_abs_self _))

theorem moving_on_collar {s t : ℝ} (x : V) (h : s ≤ 1/8 ∨ 7/8 ≤ s ∨ t ≤ 1/8 ∨ 7/8 ≤ t) :
    moving M (s,t) x = physical (M.move (s,t) (flatten M x)) := by
  simp [moving, pair_border _ (coordinate_collar h), track_on_collar h]

theorem moving_start (s : ℝ) (x : V) : moving M (s,0) x = stationary M x := by
  rw [moving_on_collar M x (Or.inr (Or.inr (Or.inl (by norm_num)))), M.start]
  rfl

theorem moving_end (s : I) (x : V) : moving M (s,1) x = stationary M (M.move (s,1) x) := by
  rw [moving_on_collar M x (Or.inr (Or.inr (Or.inr (by norm_num)))), flatten_commutes]
  rfl

theorem moving_seam {s : ℝ} (t : ℝ) (x : V) (h : s ≤ 1/8 ∨ 7/8 ≤ s) :
    moving M (s,t) x = stationary M x := by
  rw [moving_on_collar M x (h.imp_right Or.inl), M.parameter_collar s t h]
  rfl

private theorem outer_fixed (s t : I) {x : V} (h0 : M.clearance x ≤ 0)
    (h : M.r/2 < radius x) : M.move (s,t) x = x := by
  by_cases he : M.R-M.r ≤ ‖x‖
  · exact M.exterior s t x he
  by_cases ht : ‖x.fst‖ ≤ 2*M.r
  · exact M.tunnel s t x ht
  by_cases hp : ‖x-peg‖ ≤ 2*M.r
  · exact M.stationaryBall s t x hp
  have h1 : 0 < M.clearance x := lt_min (by linarith [M.positive])
    (lt_min (by linarith [M.positive]) (lt_min (by linarith [M.positive]) (sub_pos.mpr h)))
  exact (h1.not_ge h0).elim

private theorem boundary_outer_radius {x : V} (h0 : M.clearance x ≤ 0) (h : M.r/2 < radius x) :
    M.r ≤ radius x := by
  by_contra! hr
  obtain ⟨he,ht,hp⟩ := distance_bounds x
  have h1 : 0 < M.clearance x := lt_min (by linarith [M.room])
    (lt_min (by linarith [M.small]) (lt_min (by linarith [M.small]) (sub_pos.mpr h)))
  exact h1.not_ge h0

theorem moving_outside (s t : I) {x : V} (hf : M.clearance x ≤ 0) :
    moving M (s,t) x = stationary M x := by
  rcases le_or_gt (radius x) (M.r/2) with h | h
  · have hd : radius x ≤ 3*M.r/4 := by linarith [M.positive]
    rw [moving_inner M s t hd, stationary, flatten_inner M hd, pair_bottom]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) M.positive.le
  · have hr := boundary_outer_radius M hf h
    rw [moving_outer M _ _ (by linarith [M.positive] : 5*M.r/8 ≤ radius x),
      stationary, flatten_outer M hr, outer_fixed M s t hf h]

theorem moving_side (s t : I) {x : V} (_ : x ∈ M.region) (hf : x ∈ frontier M.region) :
    moving M (s,t) x = stationary M x := moving_outside M s t (M.clearance_frontier hf)

theorem smooth_physical {x : V} (ha : x.fst ≠ 0) (hp : x ≠ peg) :
    ContDiffAt ℝ ∞ physical x := by
  have hf : ContDiff ℝ ∞ (fun y : V ↦ y.fst) :=
    contDiff_fst.comp (WithLp.prodContinuousLinearEquiv 2 ℝ ℂ ℝ).contDiff
  exact ((smooth_axial ha).comp x hf.contDiffAt).prodMk (smooth_pegSphere hp)

theorem smooth_pair : ContDiff ℝ ∞ (fun p : Domain ↦ pair p.1 p.2) :=
  (smooth_turns.comp smooth_capLift).prodMk smooth_capSphere

theorem smooth_radius {x : V} (h : x ≠ mark) : ContDiffAt ℝ ∞ radius x :=
  (contDiffAt_norm ℝ (sub_ne_zero.mpr h)).comp x (contDiffAt_id.sub contDiffAt_const)

theorem away_mark {x : V} (hx : x ∈ M.region) : x ≠ mark :=
  sub_ne_zero.mp (norm_pos_iff.mp ((half_pos M.positive).trans_le (region_bounds M hx).2.2))

theorem smooth_flatten {x : V} (hx : x ≠ mark) : ContDiffAt ℝ ∞ (flatten M) x := by
  have hf : ContDiff ℝ ∞ (flattenScale M) := Real.smoothTransition.contDiff.comp
    (((contDiff_const.mul contDiff_id).sub contDiff_const).div_const _)
  exact contDiffAt_const.add ((hf.contDiffAt.comp x (smooth_radius hx)).smul
    (contDiffAt_id.sub contDiffAt_const))

theorem smooth_stationary {x : V} (hx : x ∈ M.region) : ContDiffAt ℝ ∞ (stationary M) x := by
  rcases flatten_avoids M hx with ⟨ha,hp⟩
  exact (smooth_physical ha hp).comp x (smooth_flatten M (away_mark M hx))

theorem smooth_moving_of_regular (s t : I) {x : V} (hx0 : x ≠ mark)
    (hf : (flatten M x).fst ≠ 0 ∧ flatten M x ≠ peg) :
    ContDiffAt ℝ ∞ (fun z : (ℝ × ℝ) × V ↦ moving M z.1 z.2) (((s:ℝ),(t:ℝ)),x) := by
  let p : (ℝ × ℝ) × V := ((s,t),x)
  have hv := flow_avoids M s t hf.1 hf.2
  have hfl : ContDiffAt ℝ ∞ (fun z : (ℝ × ℝ) × V ↦ flatten M z.2) p :=
    (smooth_flatten M hx0).fun_comp (f := Prod.snd) p contDiffAt_snd
  have hmove : ContDiffAt ℝ ∞ (fun z : (ℝ × ℝ) × V ↦ M.move z.1 (flatten M z.2)) p :=
    M.smooth.contDiffAt.comp₂ (f₁ := Prod.fst) (f₂ := fun z ↦ flatten M z.2) contDiffAt_fst hfl
  have h0 : ContDiffAt ℝ ∞ (fun z : (ℝ × ℝ) × V ↦ physical (M.move z.1 (flatten M z.2))) p :=
    (smooth_physical hv.1 hv.2).fun_comp (f := fun z : (ℝ × ℝ) × V ↦ M.move z.1 (flatten M z.2)) p hmove
  have hr : ContDiffAt ℝ ∞ (capRadius M) x :=
    (contDiffAt_const.mul ((smooth_radius hx0).sub contDiffAt_const)).div_const _
  have hrc : ContDiffAt ℝ ∞ (fun z : (ℝ × ℝ) × V ↦ capRadius M z.2) p :=
    hr.fun_comp (f := Prod.snd) p contDiffAt_snd
  have hw : ContDiffAt ℝ ∞ (fun z : (ℝ × ℝ) × V ↦ coordinate z.1) p :=
    smooth_coordinate.contDiffAt.fun_comp (f := Prod.fst) p contDiffAt_fst
  have hrcw := hrc.prodMk hw
  have hc := ContDiffAt.comp (𝕜 := ℝ) (n := ∞)
    (g := fun u : Domain ↦ pair u.1 u.2)
    (f := fun z : (ℝ × ℝ) × V ↦ (capRadius M z.2,coordinate z.1))
    p smooth_pair.contDiffAt hrcw
  have ht : ContDiffAt ℝ ∞ (fun z : (ℝ × ℝ) × V ↦ physical (track z.1)) p :=
    (smooth_physical (misses_axis (coordinate p.1)) (misses_peg (coordinate p.1))).fun_comp
      (f := fun z : (ℝ × ℝ) × V ↦ track z.1) p (smooth_track.comp contDiff_fst).contDiffAt
  exact h0.add (hc.sub ht)

theorem smooth_moving (s t : I) {x : V} (hx : x ∈ M.region) :
    ContDiffAt ℝ ∞ (fun z : (ℝ × ℝ) × V ↦ moving M z.1 z.2) (((s:ℝ),(t:ℝ)),x) :=
  smooth_moving_of_regular M s t (away_mark M hx) (flatten_avoids M hx)

def level := 29*M.r/48

theorem level_pos : 0 < level M := by unfold level; linarith [M.positive]

private theorem radial_cross (x : V) : capRadius M x = 5/6 ↔ radius x = level M := by
  rw [capRadius, div_eq_iff M.positive.ne', level]
  constructor <;> intro h <;> linarith

theorem coordinate_cross (s t : ℝ) :
    coordinate (s,t) = 3 ↔ s = 11/16 ∧ t = 1/2 := by
  rw [Complex.ext_iff]
  simp [coordinate]
  constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith

theorem moving_crossing (s t : I) {x : V} (hx : x ∈ M.region) :
    moving M (s,t) x = target ↔ radius x = level M ∧ (s:ℝ) = 11/16 ∧ (t:ℝ) = 1/2 := by
  by_cases hr : radius x ≤ 3*M.r/4
  · rw [moving_inner M s t hr, pair_crossing, radial_cross, coordinate_cross]
  · rw [moving_outer M _ _ (by linarith [M.positive] : 5*M.r/8 ≤ radius x)]
    have h := flatten_avoids M hx
    have hn := (flow_avoids M s t h.1 h.2).2
    have he : radius x ≠ level M := by unfold level; linarith [M.positive]
    simp [physical_avoids hn, he]

theorem stationary_avoids {x : V} (hx : x ∈ M.region) : stationary M x ≠ target :=
  physical_avoids (flatten_avoids M hx).2

theorem level_in_region {x : V} (hx : radius x = level M) : x ∈ M.region := by
  obtain ⟨he,ht,hp⟩ := distance_bounds x
  change 0 ≤ M.clearance x
  unfold Model.clearance
  simp only [le_min_iff, sub_nonneg]
  change _ ∧ _ ∧ _ ∧ M.r/2 ≤ radius x
  unfold level at hx
  exact ⟨by linarith [M.room, M.positive], by linarith [M.small],
    by linarith [M.small], by linarith [M.positive]⟩

end
end Submission.Obl.Surgery__movingMeridianMoment.TypeIICollar
