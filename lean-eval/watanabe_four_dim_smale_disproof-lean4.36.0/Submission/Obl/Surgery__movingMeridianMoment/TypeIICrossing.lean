-- Adapted from o012/x0027, Surgery__nonzeroClutchedTetrahedronIntegral/TypeIICrossing.lean, in this LOT tree.
-- Adapted from o005/x0066, commit c2a3d7c, Submission/Obl/Disk__framedTetrahedronPeriod/TypeIICrossing.lean.
import Submission.Obl.Surgery__movingMeridianMoment.TypeIICap

/-! # The single common meridian crossing of the type-II cap -/

namespace Submission.Obl.Surgery__movingMeridianMoment.TypeIICap

open Set Topology Filter TypeIISurface TypeIIFlux TypeIIMeridians
open scoped ContDiff

noncomputable section

abbrev Target := ℂ × (ℂ × ℝ)

/-- The axial phase and stationary-peg sphere direction in physical space. -/
def physical (p : V) : Target := (axial p.fst, pegSphere p)

def pair (r : ℝ) (w : ℂ) : Target := (turns (capLift (r,w)), capSphere (r,w))

def target : Target := (-1,0,-1)

theorem physical_avoids {p : V} (hp : p ≠ peg) : physical p ≠ target := by
  intro h
  have a := congrArg Prod.fst h
  have b := congrArg (fun v : Target ↦ v.2.2) h
  change (pegSphere p).2 = -1 at b
  have e := (pegSphere_front (by linarith : (pegSphere p).2 ≤ 0) hp).eq_of_nhds
  change axial p.fst = -1 at a
  rw [show axial p.fst = 1 from e] at a
  norm_num at a

theorem pair_top (r : ℝ) (hr : 1 ≤ r) (w : ℂ) : pair r w = physical (surface w) := by
  have h1 : ramp r = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  have h0 : release r = 0 := by
    rw [release, Real.smoothTransition.one_of_one_le (by linarith), sub_self]
  simp [pair, physical, capLift, capSphere, h1, h0, eraseTunnel_start, lift_projects]

theorem pair_bottom (r : ℝ) (hr : r ≤ 0) (w : ℂ) : pair r w = physical mark := by
  have h0 : ramp r = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
  have h1 : release r = 1 := by
    rw [release, Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]
  simp [pair, physical, capLift, capSphere, h0, h1, eraseTunnel_end, turns, axial, mark, correction]

theorem pair_border (r : ℝ) {w : ℂ} (h : 6 ≤ |w.re| ∨ 6 ≤ |w.im|) :
    pair r w = physical mark := by
  rcases cap_border r h with ⟨h₁,h₂⟩
  simp [pair, h₁, h₂, turns, physical, mark, axial, correction]

private theorem half_transition (x : ℝ) : Real.smoothTransition x = 1/2 ↔ x = 1/2 := by
  constructor
  · intro h
    have hp : 0 < x := by
      by_contra! hn
      rw [Real.smoothTransition.zero_of_nonpos hn] at h
      norm_num at h
    have hq : x < 1 := by
      by_contra! hn
      rw [Real.smoothTransition.one_of_one_le hn] at h
      norm_num at h
    rw [Real.smoothTransition, div_eq_iff (Real.smoothTransition.pos_denom x).ne'] at h
    have he : expNegInvGlue x = expNegInvGlue (1-x) := by linarith
    simp [expNegInvGlue, hp.not_ge, (sub_pos.mpr hq).not_ge] at he
    linarith
  · rintro rfl
    rw [Real.smoothTransition, div_eq_iff (Real.smoothTransition.pos_denom _).ne',
      show 1-(1/2:ℝ) = 1/2 by norm_num]
    ring

private theorem half_turn (s : ℝ) (hs : s ∈ Icc 0 1) : turns s = -1 ↔ s = 1/2 := by
  constructor
  · intro h
    rw [turns, ← Complex.exp_pi_mul_I, Complex.exp_eq_exp_iff_exists_int] at h
    obtain ⟨k,hk⟩ := h
    have hi := congrArg Complex.im hk
    simp at hi
    have he : 2*s = 1+2*(k:ℝ) := by
      apply mul_left_cancel₀ Real.pi_ne_zero
      linear_combination hi
    have hmin : (-1:ℝ) < (k:ℝ) := by linarith [hs.1]
    have hmax : (k:ℝ) < 1 := by linarith [hs.2]
    norm_cast at hmin hmax
    have : k = 0 := by omega
    simp [this] at he
    linarith
  · rintro rfl
    rw [turns, show 2*Real.pi*(1/2) = Real.pi by ring, Complex.exp_pi_mul_I]

private theorem leaf_zero : leaf 0 = (0,-1) := by
  have hb : bump 0 = 1 := bump.one_of_mem_closedBall
    (mem_closedBall_zero_iff.mpr (by simp [bump]))
  simp [leaf,horiz,height,denom,hb]

private theorem right_south {w : ℂ} (hr : ‖right w‖ ≤ 1) :
    pegSphere (surface w) = (0,-1) ↔ w = 3 := by
  rw [pegSphere_right hr]
  constructor
  · intro h
    rcases Prod.mk.inj (show (horiz (right w),height (right w)) = (0,-1) from h) with ⟨hz,hh⟩
    apply (second_ray w).mp
    rw [cover_right (by rwa [← norm_right]), hz, hh, add_zero]
    norm_num
  · rintro rfl
    simpa [right] using leaf_zero

/-- Both test meridians hit their prescribed values just once in the three active variables. -/
theorem pair_crossing (r : ℝ) (w : ℂ) : pair r w = target ↔ r = 5/6 ∧ w = 3 := by
  constructor
  · intro he
    rcases Prod.mk.inj (show (turns (ramp r*lift w),capSphere (r,w)) = (-1,0,-1) from he)
      with ⟨ha,hb⟩
    have h0 : 2/3 < r := by
      by_contra! h
      rw [show ramp r = 0 from Real.smoothTransition.zero_of_nonpos (by linarith)] at ha
      norm_num [turns] at ha
    have hrel : release r = 0 := by
      rw [release, Real.smoothTransition.one_of_one_le (by linarith), sub_self]
    rw [capSphere, hrel, eraseTunnel_start] at hb
    by_cases hleft : ‖left w‖ ≤ 1
    · rw [lift_left hleft] at ha
      norm_num [turns] at ha
    by_cases hright : ‖right w‖ ≤ 1
    · have hw := (right_south hright).mp hb
      rw [lift_right hright, mul_one] at ha
      have hhalf := (half_turn _ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩).mp ha
      have ht := (half_transition _).mp hhalf
      exact ⟨by linarith, hw⟩
    · have hp : (surface w).snd = 1 := by
        rw [surface, cover_else (le_of_not_ge hleft) ((norm_right w) ▸ (le_of_not_ge hright))]
        rfl
      have hge := pegSphere_upper hp
      rw [hb] at hge
      norm_num at hge
  · rintro ⟨rfl,rfl⟩
    have hr : ‖right 3‖ ≤ 1 := by norm_num [right]
    have ht : ramp (5/6) = 1/2 := (half_transition _).mpr (by norm_num)
    have hrel : release (5/6) = 0 := by
      rw [release, Real.smoothTransition.one_of_one_le (by norm_num), sub_self]
    simp only [pair, target, capLift, ht, lift_right hr, mul_one, (half_turn _ (by norm_num : (1/2:ℝ) ∈ Icc 0 1)).mpr rfl,
      capSphere, hrel, eraseTunnel_start, (right_south hr).mpr rfl]

end
end Submission.Obl.Surgery__movingMeridianMoment.TypeIICap
