-- Adapted from this LOT tree, o108/x0322 at 44842c1, Submission/Obl/Piccirillo__bandWordMotionOfSpatialBands/SpatialCircuitBraiding/SaddleReading/SaddleGerm.lean.
-- Adapted from o004/x0003 ce9c957, Submission/Obl/Piccirillo__rankOneOfSliceBraid/SaddleReading/SaddleGerm.lean.
-- From this LOT tree, o011/x0019, SaddleGerm.lean at ae59e0d (x0085).
import Submission.Lib.BraidSaddleMoves.SaddleBox

namespace Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.SaddleReading.SaddleGerm

open Set Function LeanEval.KnotTheory LeanEval.KnotTheory.BraidClosure
open Submission.Lib.BraidSaddleMoves.SaddleBox (mk_cont mk_ext)
noncomputable section

def sign (i : Bool) : ℝ := if i then 1 else -1

private def forward (s : ℝ) (p : R3) :=
  mkR3 (p 0 + 2*s) (p 1 + s*(|p 2| - |p 0|)) (p 2)
private def backward (s : ℝ) (p : R3) :=
  mkR3 (p 0 - 2*s) (p 1 - s*(|p 2| - |p 0-2*s|)) (p 2)

/-- The two incoming and two outgoing rays of the saddle become positively
directed in the angular coordinate about the vertical axis. -/
def tilt : TopAmbientIsotopy where
  H := forward
  Hinv := backward
  continuous := by unfold uncurry forward; apply mk_cont <;> fun_prop
  continuous_inv := by unfold uncurry backward; apply mk_cont <;> fun_prop
  inv_left s x := by apply mk_ext <;> simp [forward,backward,mkR3]
  inv_right s x := by apply mk_ext <;> simp [forward,backward,mkR3]
  start := by funext x; apply mk_ext <;> simp [forward,mkR3]

def input (i : Bool) : R3 := mkR3 (sign i) 0 0
def output (j : Bool) : R3 := mkR3 0 0 (sign j)
def center : R3 := mkR3 2 0 0

theorem tilt_input (i : Bool) {a : ℝ} (ha : 0 ≤ a) :
    tilt.H 1 (a • input i) = mkR3 (2 + sign i*a) (-a) 0 := by
  cases i <;> apply mk_ext <;> simp [tilt,forward,input,sign,mkR3,abs_of_nonneg ha] <;> ring

theorem tilt_output (j : Bool) {b : ℝ} (hb : 0 ≤ b) :
    tilt.H 1 (b • output j) = mkR3 2 b (sign j*b) := by
  cases j <;> apply mk_ext <;> simp [tilt,forward,output,sign,mkR3,abs_of_nonneg hb]

theorem tilt_chord (i j : Bool) {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : t ∈ Icc 0 1) :
    tilt.H 1 (AffineMap.lineMap (a • input i) (b • output j) t) =
    AffineMap.lineMap (tilt.H 1 (a • input i)) (tilt.H 1 (b • output j)) t := by
  rw [tilt_input i ha,tilt_output j hb]
  have h₁ := mul_nonneg (sub_nonneg.mpr ht.2) ha
  have h₂ := mul_nonneg ht.1 hb
  cases i <;> cases j <;> rw [AffineMap.lineMap_apply_module,AffineMap.lineMap_apply_module] <;>
    apply mk_ext <;> simp [tilt,forward,input,output,sign,mkR3,abs_mul,abs_of_nonneg ha,
      abs_of_nonneg hb,abs_of_nonneg ht.1,abs_of_nonneg (sub_nonneg.mpr ht.2)] <;> ring

def inRadius (q : ℝ) (i : Bool) := 2*q/(1-q*sign i)
def outRadius (q : ℝ) := 2*q
def slope (q h : ℝ) := q*(2*h-1)
def den (q : ℝ) (i : Bool) (h : ℝ) := 1-q*sign i*(1-h)
def xCoord (q : ℝ) (i : Bool) (h : ℝ) := 2/den q i h

/-- The angular-page parametrization of the inner chord, common to both
resolutions. Only the choice of outgoing sign distinguishes the two chords. -/
def point (q : ℝ) (i j : Bool) (h : ℝ) : R3 :=
  mkR3 (xCoord q i h) (xCoord q i h*slope q h) (q*xCoord q i h*(sign j*h))

theorem den_pos {q h : ℝ} (hq : q ∈ Ioo 0 1) (hh : h ∈ Icc 0 1) (i : Bool) :
    0 < den q i h := by
  cases i <;> simp [den,sign] <;>
    nlinarith [hq.1,hq.2,hh.1,hh.2,mul_nonneg hq.1.le (sub_nonneg.mpr hh.2),
      mul_nonneg hq.1.le hh.1]

theorem radius_mem {q : ℝ} (hq : q ∈ Ioo 0 (1/3:ℝ)) (i : Bool) :
    inRadius q i ∈ Ioo 0 1 ∧ outRadius q ∈ Ioo 0 1 := by
  have d : 0 < 1-q*sign i := by cases i <;> simp [sign] <;> linarith [hq.1,hq.2]
  constructor
  · exact ⟨div_pos (by linarith [hq.1]) d, (div_lt_iff₀ d).mpr (by
        cases i <;> simp [sign] <;> linarith [hq.1,hq.2])⟩
  · unfold outRadius
    constructor <;> linarith [hq.1,hq.2]

/-- Position on the physical straight edge as a function of angular time. -/
def chordTime (q : ℝ) (i : Bool) (h : ℝ) := h / den q i h

theorem chordTime_mem {q h : ℝ} (hq : q ∈ Ioo 0 1) (hh : h ∈ Icc 0 1) (i : Bool) :
    chordTime q i h ∈ Icc 0 1 := by
  have d := den_pos hq hh i
  refine ⟨div_nonneg hh.1 d.le,(div_le_iff₀ d).mpr ?_⟩
  have d₀ := den_pos hq (show (0:ℝ) ∈ Icc 0 1 by simp) i
  have p := mul_nonneg d₀.le (sub_nonneg.mpr hh.2)
  dsimp [den] at p ⊢
  nlinarith

theorem point_on_chord {q h : ℝ} (hq : q ∈ Ioo 0 (1/3:ℝ)) (hh : h ∈ Icc 0 1)
    (i j : Bool) :
    point q i j h = tilt.H 1 (AffineMap.lineMap (inRadius q i • input i)
      (outRadius q • output j) (chordTime q i h)) := by
  have hq' : q ∈ Ioo 0 1 := ⟨hq.1,by linarith [hq.2]⟩
  obtain ⟨ha,hb⟩ := radius_mem hq i
  rw [tilt_chord i j ha.1.le hb.1.le (chordTime_mem hq' hh i),
    tilt_input i ha.1.le,tilt_output j hb.1.le,AffineMap.lineMap_apply_module]
  have d₀ : 1-q*sign i ≠ 0 := by simpa [den] using
    (den_pos hq' (show (0:ℝ) ∈ Icc 0 1 by simp) i).ne'
  have d : den q i h ≠ 0 := (den_pos hq' hh i).ne'
  apply mk_ext <;> simp [point,mkR3,xCoord,slope,chordTime,inRadius,outRadius] <;>
    field_simp [d₀,d] <;> unfold den <;> ring_nf
  field_simp [d₀]
  ring

theorem chordTime_range {q : ℝ} (hq : q ∈ Ioo 0 1) (i : Bool) :
    chordTime q i '' Icc 0 1 = Icc 0 1 := by
  apply Subset.antisymm
  · rintro _ ⟨h,hh,rfl⟩
    exact chordTime_mem hq hh i
  · have dcont : Continuous (den q i) := by unfold den; fun_prop
    have cont : ContinuousOn (chordTime q i) (Icc 0 1) :=
      continuous_id.continuousOn.div dcont.continuousOn (fun h hh => (den_pos hq hh i).ne')
    have iv := intermediate_value_Icc (a := (0:ℝ)) (b := 1) (by norm_num) cont
    simpa [chordTime,den] using iv

theorem point_image {q : ℝ} (hq : q ∈ Ioo 0 (1/3:ℝ)) (i j : Bool) :
    point q i j '' Icc 0 1 = tilt.H 1 '' segment ℝ (inRadius q i • input i)
      (outRadius q • output j) := by
  conv_rhs =>
    rw [segment_eq_image_lineMap,← chordTime_range (show q ∈ Ioo 0 1 from ⟨hq.1,by linarith [hq.2]⟩) i]
    simp only [← image_comp]
  apply EqOn.image_eq
  intro h hh
  exact point_on_chord hq hh i j

theorem slope_strictMono {q : ℝ} (hq : 0 < q) : StrictMono (slope q) := by
  intro a b hab
  apply mul_lt_mul_of_pos_left _ hq
  linarith

open Filter Topology

/-- Both resolutions fit inside the same arbitrarily small neighborhood of
the marked saddle vertex, even when the exterior motion has already been chosen. -/
theorem small_window {O : Set R3} (hO : O ∈ 𝓝 center) :
    ∀ᶠ q in 𝓝[>] (0:ℝ), q ∈ Ioo 0 (1/3:ℝ) ∧
      ∀ i j, point q i j '' Icc 0 1 ⊆ O := by
  obtain ⟨ε,hε,inside⟩ := Metric.mem_nhds_iff.mp hO
  let B := Metric.ball center ε
  have ia (i : Bool) : Tendsto (fun q => tilt.H 1 (inRadius q i • input i)) (𝓝 0) (𝓝 center) := by
    have d : ContinuousAt (inRadius · i) 0 := by unfold inRadius; fun_prop (disch := norm_num)
    have f : Continuous (tilt.H 1) := tilt.continuous.comp (continuous_const.prodMk continuous_id)
    have c : ContinuousAt (fun q => tilt.H 1 (inRadius q i • input i)) 0 :=
      f.continuousAt.comp (d.smul (continuousAt_const (y := input i)))
    have atZero : tilt.H 1 (inRadius 0 i • input i) = center := by simp [inRadius,tilt,forward,center,mkR3]
    exact atZero ▸ c.tendsto
  have ob (j : Bool) : Tendsto (fun q => tilt.H 1 (outRadius q • output j)) (𝓝 0) (𝓝 center) := by
    have f : Continuous (tilt.H 1) := tilt.continuous.comp (continuous_const.prodMk continuous_id)
    have d : Continuous outRadius := by unfold outRadius; fun_prop
    have c : ContinuousAt (fun q => tilt.H 1 (outRadius q • output j)) 0 :=
      f.continuousAt.comp (d.continuousAt.smul (continuousAt_const (y := output j)))
    have atZero : tilt.H 1 (outRadius 0 • output j) = center := by simp [outRadius,tilt,forward,center,mkR3]
    exact atZero ▸ c.tendsto
  have allA : ∀ᶠ q in 𝓝 (0:ℝ), ∀ i, tilt.H 1 (inRadius q i • input i) ∈ B :=
    Filter.eventually_all.mpr fun i => (ia i) (Metric.ball_mem_nhds _ hε)
  have allB : ∀ᶠ q in 𝓝 (0:ℝ), ∀ j, tilt.H 1 (outRadius q • output j) ∈ B :=
    Filter.eventually_all.mpr fun j => (ob j) (Metric.ball_mem_nhds _ hε)
  filter_upwards [allA.filter_mono nhdsWithin_le_nhds,allB.filter_mono nhdsWithin_le_nhds,
    (nhdsWithin_le_nhds (Iio_mem_nhds (show (0:ℝ) < 1/3 by norm_num)) : Iio (1/3:ℝ) ∈ 𝓝[>] 0),
    (self_mem_nhdsWithin : Ioi (0:ℝ) ∈ 𝓝[>] 0)] with q hi hj hq₁ hq₀
  have qsmall : q ∈ Ioo 0 (1/3:ℝ) := ⟨hq₀,hq₁⟩
  refine ⟨qsmall,?_⟩
  rintro i j _ ⟨h,hh,rfl⟩
  obtain ⟨ha,hb⟩ := radius_mem qsmall i
  have ht := chordTime_mem (show q ∈ Ioo 0 1 from ⟨hq₀,by linarith [qsmall.2]⟩) hh i
  rw [point_on_chord qsmall hh i j,tilt_chord i j ha.1.le hb.1.le ht]
  exact inside ((convex_ball center ε).segment_subset (hi i) (hj j) (lineMap_mem_segment _ _ _ ht))

end
end Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.SaddleReading.SaddleGerm
