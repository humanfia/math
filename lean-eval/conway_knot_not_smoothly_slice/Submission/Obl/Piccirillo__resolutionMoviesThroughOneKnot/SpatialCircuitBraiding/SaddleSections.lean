-- Adapted from this LOT tree, o108/x0322 at 44842c1, Submission/Obl/Piccirillo__bandWordMotionOfSpatialBands/SpatialCircuitBraiding/SaddleSections.lean.
-- Adapted from o004/x0003 ce9c957, Submission/Obl/Piccirillo__rankOneOfSliceBraid/SaddleSections.lean.
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.SaddleSectors
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.SpatialResolutionMovie

namespace Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.BraidingEdge

open Set Function LeanEval.KnotTheory
open Lib.DiskMeridians Lib.RibbonBoundary Lib.RibbonPresentation Lib.BraidBands
open Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass TubeCoords
open SaddleReading.SaddleGerm
open scoped unitInterval

noncomputable section

def chordCarrier (q : ℝ) (sw : Bool) : Set R3 := ⋃ t : I, chordSection q sw t

def outerArms (q : ℝ) : Set R3 :=
  {x | (∃ i a, inRadius q i ≤ a ∧ a ≤ 1 ∧ tilt.H 1 (a • input i) = x) ∨
       (∃ j b, outRadius q ≤ b ∧ b ≤ 1 ∧ tilt.H 1 (b • output j) = x)}

/-- This section is in the coordinates before the common projectivity. -/
def beforeSection (S : Set R3) (t : ℝ) : Set R3 :=
  {x ∈ S | longitude (planar (projectiveTurn.H 1 x)) = phaseCircle t}

private theorem chord_zero {q : ℝ} (hq : q ∈ Ioo 0 (1/3:ℝ)) (i j : Bool) :
    point q i j 0 = tilt.H 1 (inRadius q i • input i) := by
  rw [point_on_chord hq (by simp)]; simp [chordTime]

private theorem chord_one {q : ℝ} (hq : q ∈ Ioo 0 (1/3:ℝ)) (i j : Bool) :
    point q i j 1 = tilt.H 1 (outRadius q • output j) := by
  rw [point_on_chord hq (by simp)]; simp [chordTime,den]

private theorem arm_in_chords {q : ℝ} (hq : q ∈ Ioo 0 (1/3:ℝ)) (sw : Bool) (t : I)
    {x : R3} (arm : x ∈ outerArms q)
    (angle : longitude (planar (projectiveTurn.H 1 x)) = phaseCircle (throughWindow q t)) :
    x ∈ chordSection q sw t := by
  have ray := (slope_of_longitude (s := slope q t) angle).2
  rcases arm with ⟨i,a,ha,ha',rfl⟩|⟨j,b,hb,hb',rfl⟩
  · obtain ⟨radius,_⟩ := radius_mem hq i
    have nonneg := radius.1.le.trans ha
    rw [tilt_input i nonneg] at ray
    change -a = (2+sign i*a)*slope q t at ray
    have plane : 0 < 2+sign i*a := by cases i <;> simp [sign] <;> linarith
    have slope_lo : -q ≤ slope q t := by
      dsimp [SaddleReading.SaddleGerm.slope]; nlinarith only [mul_nonneg hq.1.le t.property.1]
    have denom : 0 < 1 - q*sign i := by
      simpa [den] using den_pos ⟨hq.1,by linarith [hq.2]⟩ (show (0:ℝ) ∈ Icc 0 1 by simp) i
    have le : a ≤ inRadius q i := by
      apply (le_div_iff₀ denom).mpr
      nlinarith only [ray,mul_nonneg plane.le (sub_nonneg.mpr slope_lo)]
    have sa := le_antisymm le ha
    have eq : a*(1-q*sign i) = 2*q := (eq_div_iff denom.ne').mp sa
    have st : slope q t = -q := (mul_left_cancel₀ plane.ne' (by linarith only [ray,show (2+sign i*a)*(-q) = -a by nlinarith only [eq]] :
      (2+sign i*a)*slope q t = (2+sign i*a)*(-q)))
    have tz : t = 0 := by
      apply Subtype.ext
      apply (slope_strictMono hq.1).injective
      simpa [SaddleReading.SaddleGerm.slope] using st
    subst t
    exact ⟨i,by simpa [sa] using chord_zero hq i (if sw then !i else i)⟩
  · obtain ⟨_,radius⟩ := radius_mem hq j
    rw [tilt_output j (radius.1.le.trans hb)] at ray
    change b = 2*slope q t at ray
    have upper : slope q t ≤ q := by
      dsimp [SaddleReading.SaddleGerm.slope]; nlinarith only [mul_nonneg hq.1.le (sub_nonneg.mpr t.property.2)]
    change 2*q ≤ b at hb
    have sb : b = outRadius q := by change b = 2*q; linarith
    have t_one : t = 1 := by
      apply Subtype.ext
      apply (slope_strictMono hq.1).injective
      change slope q t = slope q 1
      have : slope q t = q := by linarith
      rw [show SaddleReading.SaddleGerm.slope q 1 = q by unfold SaddleReading.SaddleGerm.slope; ring]
      exact this
    subst t
    cases sw
    · exact ⟨j,by simpa [sb] using chord_one hq j j⟩
    · exact ⟨!j,by simpa [sb] using chord_one hq (!j) j⟩

theorem through_carrier {q : ℝ} (hq : q ∈ Ioo 0 (1/3:ℝ)) {C A : Set R3} (arms : A ⊆ outerArms q)
    (sw : Bool) (t : I) :
    beforeSection (C ∪ A ∪ chordCarrier q sw) (throughWindow q t) =
      chordSection q sw t ∪ beforeSection C (throughWindow q t) := by
  ext x
  constructor
  · rintro ⟨(h|h)|h,angle⟩
    · exact Or.inr ⟨h,angle⟩
    · exact Or.inl (arm_in_chords hq sw t (arms h) angle)
    · obtain ⟨u,⟨i,rfl⟩⟩ := mem_iUnion.mp h
      have eq := through_unique hq.1 ((chord_longitude hq i _ u).symm.trans angle)
      subst u
      exact Or.inl (mem_range_self i)
  · rintro (h|h)
    · obtain ⟨i,rfl⟩ := h
      exact ⟨Or.inr (mem_iUnion.mpr ⟨t,mem_range_self i⟩),chord_longitude hq i _ t⟩
    · exact ⟨Or.inl (Or.inl h.1),h.2⟩

private theorem transfer_chord_end {q : ℝ} (hq : q ∈ Ioo 0 (1/3:ℝ)) (sw sw' : Bool) (u : I)
    (endpt : u = 0 ∨ u = 1) : chordSection q sw u ⊆ chordSection q sw' u := by
  rintro x ⟨i,rfl⟩
  rcases endpt with rfl|rfl
  · exact ⟨i,(chord_zero hq i _).trans (chord_zero hq i _).symm⟩
  · let j := if sw then !i else i
    let k := if sw' then !j else j
    have eq : (if sw' then !k else k) = j := by cases sw' <;> simp [k]
    exact ⟨k,(chord_one hq k _).trans ((congrArg (fun l => tilt.H 1 (outRadius q • output l)) eq).trans
      (chord_one hq i j).symm)⟩

theorem around_carrier {q : ℝ} (hq : q ∈ Ioo 0 (1/3:ℝ)) (C A : Set R3) (t : I) :
    beforeSection (C ∪ A ∪ chordCarrier q false) (aroundWindow q t) =
      beforeSection (C ∪ A ∪ chordCarrier q true) (aroundWindow q t) := by
  have subset (s s' : Bool) : beforeSection (C ∪ A ∪ chordCarrier q s) (aroundWindow q t) ⊆
      beforeSection (C ∪ A ∪ chordCarrier q s') (aroundWindow q t) := by
    rintro x ⟨h|h,angle⟩
    · exact ⟨Or.inl h,angle⟩
    · obtain ⟨u,hu⟩ := mem_iUnion.mp h
      obtain ⟨i,ei⟩ := hu
      have eq := (chord_longitude hq i (if s then !i else i) u).symm.trans (ei ▸ angle)
      have endpt := around_through_ends hq.1 eq
      exact ⟨Or.inr (mem_iUnion.mpr ⟨u,transfer_chord_end hq s s' u endpt ⟨i,ei⟩⟩),angle⟩
  exact (subset false true).antisymm (subset true false)

theorem section_of_carrier {ι : Type*} (L : ClockedLink ι) {S : Set R3}
    (h : (⋃ i, range (L.curve i)) = projectiveTurn.H 1 '' S) (t : ℝ) :
    L.sectionAt t = projectiveTurn.H 1 '' beforeSection S t := by
  rw [ClockedLink.sectionAt,h]
  ext x
  constructor
  · rintro ⟨⟨y,hy,rfl⟩,angle⟩
    exact ⟨y,⟨hy,angle⟩,rfl⟩
  · rintro ⟨y,⟨hy,angle⟩,rfl⟩
    exact ⟨mem_image_of_mem _ hy,angle⟩

/-- Two positive spatial resolutions with the same exterior and the indicated
straight saddle chords differ by one word band. Their entire carriers suffice.
The common arms may be truncated anywhere outside the short resolving chords. -/
theorem one_band_of_saddle_carriers {ι κ : Type*} [Fintype ι] [Fintype κ]
    (L : ClockedLink ι) (M : ClockedLink κ) {q : ℝ} (hq : q ∈ Ioo 0 (1/3:ℝ)) {C A : Set R3}
    (clear : DiskClear q C) (arms : A ⊆ outerArms q)
    (lower : (⋃ i, range (L.curve i)) = projectiveTurn.H 1 '' (C ∪ A ∪ chordCarrier q false))
    (upper : (⋃ j, range (M.curve j)) = projectiveTurn.H 1 '' (C ∪ A ∪ chordCarrier q true)) :
    ∃ (m : ℕ) (w : List ℤ) (B : Band), WordValid (m+2) w ∧ B.Valid (m+2) ∧
      Movie ⟨m+2,w⟩ ⟨m+2,B.word++w⟩ 1 ∧
      LinkIsotopic (fun i => ⇑(L.curve i)) (Lib.OrientedBraidClosure.component ⟨m+2,w⟩) ∧
      LinkIsotopic (fun j => ⇑(M.curve j)) (Lib.OrientedBraidClosure.component ⟨m+2,B.word++w⟩) := by
  apply one_band_of_spatial_resolutions L M hq clear (fun t => beforeSection C (throughWindow q t))
  · intro t x hx
    exact ⟨hx.1,slope_of_longitude hx.2⟩
  · intro t
    rw [section_of_carrier L lower,section_of_carrier M upper,around_carrier hq]
  · intro t
    rw [section_of_carrier L lower,through_carrier hq arms]
  · intro t
    rw [section_of_carrier M upper,through_carrier hq arms]

end
end Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.BraidingEdge
