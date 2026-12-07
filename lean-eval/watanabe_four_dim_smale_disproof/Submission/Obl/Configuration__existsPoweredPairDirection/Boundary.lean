import Submission.Lib.TetrahedronDegree
import Submission.Obl.Configuration__existsClutchingPropagator.Geometry
import Mathlib.Analysis.Quaternion
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# The vector field prescribing the boundary directions

Use the half chord length and midpoint as coordinates. Both the framed secant
and the exterior secant are divided differences, smooth through length zero.
They agree on the parameter sides. A radial cutoff interpolates between them
inside a bounded region, where the interpolated vector can have zeros.
-/

namespace Submission.Obl.Configuration__existsPoweredPairDirection

open Submission.Lib TetrahedronIntegral TetrahedronDegree
open Submission.Obl.Configuration__existsClutchingPropagator
open NormedSpace Set Metric Filter Topology
open scoped ContDiff unitInterval Quaternion

noncomputable section

abbrev TruncationSpace := Base × E × ℝ
abbrev DirectionChart := TruncationSpace × E

def midChart (z : PolarChart) : DirectionChart :=
  ((z.1, z.2.1 + (z.2.2.1 / 2) • z.2.2.2, z.2.2.1 / 2), z.2.2.2)

theorem smooth_midChart : ContDiff ℝ ∞ midChart := by unfold midChart; fun_prop

def ends (v : TruncationSpace) (u : E) : PairChart :=
  (v.1, v.2.1 - v.2.2 • u, v.2.1 + v.2.2 • u)

/-- The divided exterior chord, including its value at zero length. -/
def outer (p : SmoothLoop) (v : TruncationSpace) (u : E) : E :=
  (1 - v.1.1) • u + v.1.1 • chordDerivative (motionAt p v.1.2) v.2.1 v.2.2 u

theorem smooth_outer (p : SmoothLoop) :
    ContDiff ℝ ∞ (fun z : DirectionChart ↦ outer p z.1 z.2) := by
  have hf : ContDiff ℝ ∞ (Function.uncurry fun (z : DirectionChart) (y : E) ↦
      motionAt p z.1.1.2 y) := by
    exact p.smooth_motion.comp (by fun_prop)
  have hc := contDiff_chordDerivative (f := fun (z : DirectionChart) ↦ motionAt p z.1.1.2)
    (c := fun z ↦ z.1.2.1) (r := fun z ↦ z.1.2.2) (u := Prod.snd) hf
    (by fun_prop) (by fun_prop) contDiff_snd
  have hs : ContDiff ℝ ∞ (fun z : DirectionChart ↦ z.1.1.1) := by fun_prop
  exact ((contDiff_const.sub hs).smul contDiff_snd).add (hs.smul hc)

theorem smul_outer (p : SmoothLoop) {v : TruncationSpace} (hq : v.1 ∈ square) (u : E) :
    (2 * v.2.2) • outer p v u = exteriorDifference p (ends v u) := by
  let t : unitInterval := ⟨v.1.2, hq.2⟩
  have h := smul_secant (p.path t).val.1.val v.2.1 v.2.2 u
  unfold secant at h
  rw [← motionAt_eq p t] at h
  change (2 * v.2.2) • chordDerivative (motionAt p v.1.2) v.2.1 v.2.2 u =
    p.motion (v.1.2, _) - p.motion (v.1.2, _) at h
  unfold outer exteriorDifference ends
  dsimp only
  rw [smul_add, smul_comm (2 * v.2.2) v.1.1, h]
  module

def secantBump : ContDiffBump (0 : ℝ) := ⟨2, 3, by norm_num, by norm_num⟩

def boundaryVector (p : SmoothLoop) (v : TruncationSpace) (u : E) : E :=
  secantBump v.2.2 • framedSecant p v.1 v.2.1 v.2.2 u + (1 - secantBump v.2.2) • outer p v u

theorem smoothAt_boundaryVector (p : SmoothLoop) {z : DirectionChart} (hq : z.1.1 ∈ square) :
    ContDiffAt ℝ ∞ (fun w : DirectionChart ↦ boundaryVector p w.1 w.2) z := by
  have hb : ContDiff ℝ ∞ (fun w : DirectionChart ↦ secantBump w.1.2.2) := secantBump.contDiff.comp (by fun_prop)
  have hi := smoothAt_framedSecant (q := fun w : DirectionChart ↦ w.1.1)
    (c := fun w ↦ w.1.2.1) (h := fun w ↦ w.1.2.2) (u := Prod.snd) p hq
    (by fun_prop) (by fun_prop) (by fun_prop) contDiff_snd
  exact (hb.contDiffAt.smul hi).add ((contDiff_const.sub hb).contDiffAt.smul (smooth_outer p).contDiffAt)

theorem boundaryVector_reverse (p : SmoothLoop) {v : TruncationSpace} (hq : v.1 ∈ square) (u : E) :
    boundaryVector p v (-u) = -boundaryVector p v u := by
  let t : unitInterval := ⟨v.1.2, hq.2⟩
  have hm : motionAt p v.1.2 = _ := motionAt_eq p t
  simp [boundaryVector, framedSecant_reverse p hq, outer, hm, secant_reverse]
  abel

theorem boundaryVector_collision (p : SmoothLoop) {q : Base} (hq : q ∈ square) (c u : E) :
    boundaryVector p (q, c, 0) u = p.frame (q, c) u := by
  have hb : secantBump 0 = 1 := secantBump.one_of_mem_closedBall (by simp [secantBump])
  simp [boundaryVector, hb, framedSecant_collision p hq]

theorem boundaryVector_long (p : SmoothLoop) {v : TruncationSpace} (hr : 3 ≤ v.2.2) (u : E) :
    boundaryVector p v u = outer p v u := by
  have hb : secantBump v.2.2 = 0 := secantBump.zero_of_le_dist
    (by simpa [secantBump, abs_of_nonneg (show 0 ≤ v.2.2 by linarith)] using hr)
  simp [boundaryVector, hb]

theorem boundaryVector_eq_outer (p : SmoothLoop) {v : TruncationSpace} {u : E}
    (h : framedSecant p v.1 v.2.1 v.2.2 u = outer p v u) :
    boundaryVector p v u = outer p v u := by
  rw [boundaryVector, h, ← add_smul]
  simp

theorem boundaryVector_bottom (p : SmoothLoop) (t : unitInterval) (c : E) (h : ℝ) (u : E) :
    boundaryVector p ((0, t), c, h) u = u := by
  rw [boundaryVector_eq_outer]
  · simp [outer]
  · simp [framedSecant_bottom, outer]

theorem boundaryVector_top (p : SmoothLoop) (t : unitInterval) (c : E) (h : ℝ) (u : E) :
    boundaryVector p ((1, t), c, h) u = chordDerivative (motionAt p t) c h u := by
  rw [boundaryVector_eq_outer]
  · simp [outer]
  · simp [framedSecant_top, outer]

theorem boundaryVector_based (p : SmoothLoop) {t : unitInterval} (ht : p.path t = FramedDisk.basepoint 4)
    (s : unitInterval) (c : E) (h : ℝ) (u : E) : boundaryVector p ((s, t), c, h) u = u := by
  have he : outer p ((s, t), c, h) u = u := by
    simp only [outer, motion_at_based_time p ht, chordDerivative, fderiv_id,
      ContinuousLinearMap.id_apply, intervalIntegral.integral_const, sub_zero, one_smul, ← add_smul, sub_add_cancel]
  rw [boundaryVector_eq_outer, he]
  rw [he, framedSecant_based_time p ht]

theorem boundaryVector_far (p : SmoothLoop) {v : TruncationSpace} (hq : v.1 ∈ square)
    (hr : 0 ≤ v.2.2) {u : E} (hu : ‖u‖ = 1) (hf : 10 ≤ ‖v.2.1‖ ∨ 4 ≤ v.2.2) :
    boundaryVector p v u = outer p v u := by
  by_cases h : 3 ≤ v.2.2
  · exact boundaryVector_long p h u
  have hfar : 1 + |v.2.2| < ‖v.2.1‖ := by
    rw [abs_of_nonneg hr]
    rcases hf with hf | hf <;> linarith
  let t : unitInterval := ⟨v.1.2, hq.2⟩
  have htop : ((1, (t : ℝ)) : Base) ∈ square := ⟨⟨zero_le_one, le_rfl⟩, t.prop⟩
  have hout := framedSecant_far p htop v.2.1 v.2.2 hu.le hfar
  rw [framedSecant_top] at hout
  apply boundaryVector_eq_outer
  rw [framedSecant_far p hq _ _ hu.le hfar]
  change u = (1 - v.1.1) • u + v.1.1 • chordDerivative (motionAt p t) _ _ u
  rw [hout, ← add_smul]
  simp

def forced (v : TruncationSpace) : Prop :=
  v.1.1 = 0 ∨ v.1.1 = 1 ∨ v.1.2 = 0 ∨ v.1.2 = 1 ∨ v.2.2 = 0 ∨ 10 ≤ ‖v.2.1‖ ∨ 4 ≤ v.2.2

theorem nonzero_on_forced (p : SmoothLoop) {v : TruncationSpace} (hq : v.1 ∈ square)
    (hr : 0 ≤ v.2.2) {u : E} (hu : ‖u‖ = 1) (hf : forced v) : boundaryVector p v u ≠ 0 := by
  rcases v with ⟨⟨s,t⟩, c, h⟩
  let s' : unitInterval := ⟨s, hq.1⟩
  let t' : unitInterval := ⟨t, hq.2⟩
  have hn : u ≠ 0 := by intro he; simp [he] at hu
  rcases hf with a | a | a | a | a | hf
  · change s = 0 at a
    subst s
    rw [boundaryVector_bottom p t' c h u]
    exact hn
  · change s = 1 at a
    subst s
    rw [boundaryVector_top p t' c h u, motionAt_eq p t']
    exact secant_ne_zero _ _ _ _ hn
  · change t = 0 at a
    subst t
    rw [show boundaryVector p ((s, 0), c, h) u = u from boundaryVector_based p p.path.source s' c h u]
    exact hn
  · change t = 1 at a
    subst t
    rw [show boundaryVector p ((s, 1), c, h) u = u from boundaryVector_based p p.path.target s' c h u]
    exact hn
  · change h = 0 at a
    subst h
    rw [boundaryVector_collision p hq]
    exact fun he ↦ hn (frame_injective p hq c (he.trans (map_zero _).symm))
  · by_cases hl : 3 ≤ h
    · rw [boundaryVector_long p hl]
      intro he
      have he' := smul_outer p hq u
      rw [he, smul_zero] at he'
      refine exterior_ne_of_long p (z := ends ((s,t),c,h) u) hq ?_ he'.symm
      have hv : c + h • u - (c - h • u) = (2*h) • u := by module
      change 4 < ‖c + h • u - (c - h • u)‖
      rw [hv, norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ 2*h), hu, mul_one]
      linarith
    · have hfar : 1 + |h| < ‖c‖ := by
        rw [abs_of_nonneg hr]
        change 10 ≤ ‖c‖ ∨ 4 ≤ h at hf
        rcases hf with hf | hf <;> linarith
      have htop : ((1, (t' : ℝ)) : Base) ∈ square := ⟨⟨zero_le_one, le_rfl⟩, t'.prop⟩
      have hout := framedSecant_far p htop c h hu.le hfar
      rw [framedSecant_top] at hout
      rw [boundaryVector_far p hq hr hu hf]
      change (1 - s) • u + s • chordDerivative (motionAt p t') c h u ≠ 0
      rw [hout, ← add_smul]
      simpa using hn

/-- Coordinates of the truncated parameter region in the closed unit ball for the product norm. -/
def pack (v : TruncationSpace) : TruncationSpace :=
  ((2*v.1.1-1, 2*v.1.2-1), (10:ℝ)⁻¹ • v.2.1, v.2.2/2-1)

def unpack (a : TruncationSpace) : TruncationSpace :=
  (((a.1.1+1)/2, (a.1.2+1)/2), (10:ℝ) • a.2.1, 2*(a.2.2+1))

theorem pack_unpack (a : TruncationSpace) : pack (unpack a) = a := by
  rcases a with ⟨⟨s,t⟩,c,h⟩
  simp [pack, unpack, smul_smul]
  grind

theorem unpack_pack (v : TruncationSpace) : unpack (pack v) = v := by
  rcases v with ⟨⟨s,t⟩,c,h⟩
  simp [pack, unpack, smul_smul]
  grind

theorem smooth_pack : ContDiff ℝ ∞ pack := by unfold pack; fun_prop

theorem smooth_unpack : ContDiff ℝ ∞ unpack := by unfold unpack; fun_prop

theorem pack_norm_lt (v : TruncationSpace) :
    ‖pack v‖ < 1 ↔
      ((0 < v.1.1 ∧ v.1.1 < 1) ∧ (0 < v.1.2 ∧ v.1.2 < 1)) ∧ ‖v.2.1‖ < 10 ∧ (0 < v.2.2 ∧ v.2.2 < 4) := by
  simp only [pack, Prod.norm_def, max_lt_iff, Real.norm_eq_abs, norm_smul,
    Real.norm_of_nonneg (by norm_num : 0 ≤ (10:ℝ)⁻¹), abs_lt]
  norm_num
  grind

theorem pack_norm_le (v : TruncationSpace) :
    ‖pack v‖ ≤ 1 ↔ v.1 ∈ square ∧ ‖v.2.1‖ ≤ 10 ∧ 0 ≤ v.2.2 ∧ v.2.2 ≤ 4 := by
  simp only [pack, Prod.norm_def, max_le_iff, Real.norm_eq_abs, norm_smul,
    Real.norm_of_nonneg (by norm_num : 0 ≤ (10:ℝ)⁻¹), abs_le, square, mem_prod, mem_Icc]
  norm_num
  grind

theorem forced_iff (v : TruncationSpace) (hq : v.1 ∈ square) (hr : 0 ≤ v.2.2) :
    forced v ↔ ¬ ‖pack v‖ < 1 := by
  rw [pack_norm_lt, forced]
  change v.1.1 ∈ Icc 0 1 ∧ v.1.2 ∈ Icc 0 1 at hq
  rcases hq with ⟨⟨_,_⟩,_,_⟩
  grind

end

end Submission.Obl.Configuration__existsPoweredPairDirection
