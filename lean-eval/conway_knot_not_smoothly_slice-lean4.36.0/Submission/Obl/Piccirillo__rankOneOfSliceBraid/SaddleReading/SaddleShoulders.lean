-- Adapted from this LOT tree, o011/x0328 at 573ba9e, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/SaddleShoulders.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.SaddleReading.SaddleAngle

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.SaddleReading.SaddleGerm

open Function Set LeanEval.KnotTheory LeanEval.KnotTheory.BraidClosure
open Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass (phaseCircle)
open Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass.TubeCoords
open scoped unitInterval
noncomputable section

theorem chord_start {q : ℝ} (hq : q ∈ Ioo 0 (1/3:ℝ)) (i j : Bool) :
    point q i j 0 = tilt.H 1 (inRadius q i • input i) := by
  rw [point_on_chord hq (show (0:ℝ) ∈ Icc 0 1 by simp)]
  simp [chordTime]

theorem chord_end {q : ℝ} (hq : q ∈ Ioo 0 (1/3:ℝ)) (i j : Bool) :
    point q i j 1 = tilt.H 1 (outRadius q • output j) := by
  rw [point_on_chord hq (show (1:ℝ) ∈ Icc 0 1 by simp)]
  simp [chordTime,den]

theorem incoming_contacts {q r : ℝ} (hq : q ∈ Ioo 0 (1/3:ℝ)) (i : Bool)
    (hr : r ∈ Icc (inRadius q i) 1) (h : I)
    (angle : heading (tilt.H 1 (r • input i)) = phaseCircle (throughWindow q h)) :
    h = 0 ∧ r = inRadius q i := by
  have rp := (radius_mem hq i).1.1.le.trans hr.1
  have x : 0 < 2+sign i*r := by cases i <;> simp [sign] <;> linarith [hr.2]
  rw [tilt_input i rp] at angle
  have nz : planar (mkR3 (2+sign i*r) (-r) 0) ≠ 0 :=
    fun e => x.ne' (congrArg Complex.re e)
  obtain ⟨_,yy⟩ := slope_of_heading _ nz angle
  change -r = (2+sign i*r) * (q*(2*(h:ℝ)-1)) at yy
  have bound : 0 < 1-q*sign i := by cases i <;> simp [sign] <;> linarith [hq.1,hq.2]
  have pos := mul_nonneg (mul_nonneg x.le hq.1.le) h.2.1
  have le : r ≤ inRadius q i := (le_div_iff₀ bound).mpr (by nlinarith only [yy,pos])
  have eq := le_antisymm le hr.1
  have er : r*(1-q*sign i) = 2*q := (eq_div_iff bound.ne').mp eq
  have zero : (2+sign i*r)*q*h = 0 := by nlinarith only [yy,er]
  have hzero := (mul_eq_zero.mp zero).resolve_left (mul_pos x hq.1).ne'
  exact ⟨Subtype.ext hzero,eq⟩

theorem outgoing_contacts {q r : ℝ} (hq : q ∈ Ioo 0 (1/3:ℝ)) (j : Bool)
    (hr : outRadius q ≤ r) (h : I)
    (angle : heading (tilt.H 1 (r • output j)) = phaseCircle (throughWindow q h)) :
    h = 1 ∧ r = outRadius q := by
  have rp := ((radius_mem hq j).2.1.le.trans hr)
  rw [tilt_output j rp] at angle
  have nz : planar (mkR3 2 r (sign j*r)) ≠ 0 := by
    intro e; exact (by norm_num : (2:ℝ) ≠ 0) (congrArg Complex.re e)
  obtain ⟨_,yy⟩ := slope_of_heading _ nz angle
  change r = 2*(q*(2*(h:ℝ)-1)) at yy
  have hi := mul_nonneg hq.1.le (sub_nonneg.mpr h.2.2)
  have le : r ≤ outRadius q := by unfold outRadius; nlinarith only [yy,hi]
  have eq := le_antisymm le hr
  have zero : q*(1-(h:ℝ)) = 0 := by dsimp [outRadius] at eq; nlinarith only [yy,eq]
  have one := (mul_eq_zero.mp zero).resolve_left hq.1.ne'
  exact ⟨Subtype.ext (show (h:ℝ) = 1 by linarith only [one]),eq⟩

/-- The portions of the four fixed spokes lying between the small angular
window and their marked outer tips. The outer radii are independently chosen. -/
def shoulders (q : ℝ) (a b : Bool → ℝ) : Set R3 :=
  (⋃ i, (fun r : ℝ => tilt.H 1 (r • input i)) '' Icc (inRadius q i) (a i)) ∪
  (⋃ j, (fun r : ℝ => tilt.H 1 (r • output j)) '' Icc (outRadius q) (b j))

def chordPair (q : ℝ) (sw : Bool) : Set R3 :=
  ⋃ i : Bool, range (fun h : I => point q i (if sw then !i else i) h)

/-- Every shoulder point in a window page is already a chord endpoint in
both resolutions. This includes the two pages where the pieces are joined. -/
theorem shoulders_share {q : ℝ} (hq : q ∈ Ioo 0 (1/3:ℝ)) {a b : Bool → ℝ}
    (ha : ∀ i, a i ≤ 1) {p : R3} (hs : p ∈ shoulders q a b) {t : I}
    (dir : heading p = phaseCircle (throughWindow q t)) (sw : Bool) :
    p ∈ range (fun i : Bool => point q i (if sw then !i else i) t) := by
  rcases hs with h|h
  · obtain ⟨i,⟨r,hr,rfl⟩⟩ := mem_iUnion.mp h
    obtain ⟨et,er⟩ := incoming_contacts hq i ⟨hr.1,hr.2.trans (ha i)⟩ t dir
    subst t r
    exact ⟨i,chord_start hq i _⟩
  · obtain ⟨j,⟨r,hr,rfl⟩⟩ := mem_iUnion.mp h
    obtain ⟨et,er⟩ := outgoing_contacts hq j hr.1 t dir
    subst t r
    cases sw
    · exact ⟨j,chord_end hq j j⟩
    · exact ⟨!j,by simpa using chord_end hq (!j) j⟩

theorem chord_window {q : ℝ} (hq : q ∈ Ioo 0 (1/3:ℝ)) (sw : Bool) (t : I) :
    {p ∈ chordPair q sw | heading p = phaseCircle (throughWindow q t)} =
      range (fun i : Bool => point q i (if sw then !i else i) t) := by
  ext p
  constructor
  · rintro ⟨hp,dir⟩
    obtain ⟨i,⟨u,rfl⟩⟩ := mem_iUnion.mp hp
    have eq := window_injective hq.1 ((phase_at_point hq i _ u).symm.trans dir)
    exact ⟨i,eq ▸ rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨mem_iUnion.mpr ⟨i,mem_range_self t⟩,phase_at_point hq i _ t⟩

theorem chord_outside {q : ℝ} (hq : q ∈ Ioo 0 (1/3:ℝ)) (t : I) :
    {p ∈ chordPair q false | heading p = phaseCircle (aroundWindow q t)} =
      {p ∈ chordPair q true | heading p = phaseCircle (aroundWindow q t)} := by
  suffices changePair : ∀ {i j : Bool} {u : I}, heading (point q i j u) = phaseCircle (aroundWindow q t) →
      ∀ sw : Bool, point q i j u ∈ chordPair q sw by
    ext p
    constructor <;> rintro ⟨hp,dir⟩ <;> obtain ⟨i,⟨u,rfl⟩⟩ := mem_iUnion.mp hp <;> exact ⟨changePair dir _,dir⟩
  intro i j u dir sw
  rcases windows_meet_at_ends hq.1 ((phase_at_point hq i j u).symm.trans dir) with ⟨rfl,_⟩|⟨rfl,_⟩
  · cases sw
    · exact mem_iUnion.mpr ⟨j,1,(chord_end hq j j).trans (chord_end hq i j).symm⟩
    · exact mem_iUnion.mpr ⟨!j,1,by simpa using (chord_end hq (!j) j).trans (chord_end hq i j).symm⟩
  · exact mem_iUnion.mpr ⟨i,0,(chord_start hq i _).trans (chord_start hq i j).symm⟩

end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.SaddleReading.SaddleGerm
