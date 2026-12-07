-- From o045, branch x0112 at 1ed384f, Submission/Obl/Piccirillo__matchSplitRims/Square.lean.
import Submission.Obl.Piccirillo__roundUnusedRectangles.Rectangle
import Submission.Obl.Piccirillo__embedTraceOfTransverseDisk.Collar

namespace Submission.Obl.Piccirillo__roundUnusedRectangles

open Function Filter Set LeanEval.KnotTheory
open Lib.KnotTrace Piccirillo__existsCollaredSliceDisk
open scoped Topology unitInterval

private theorem radius_le (p : Plane) : radius p ≤ 2*‖p‖ := by
  have hx := norm_fst_le p
  have hy := norm_snd_le p
  rw [Real.norm_eq_abs] at hx hy
  have hs (x : ℝ) (h : |x| ≤ ‖p‖) : x^2 ≤ ‖p‖^2 := by
    simpa using (sq_le_sq₀ (abs_nonneg x) (norm_nonneg p)).mpr h
  exact (sq_le_sq₀ (radius_nonneg p) (by positivity)).mp
    (by nlinarith only [hs _ hx,hs _ hy,radius_sq p,sq_nonneg ‖p‖])

/-- Interpolate the radial stretch from the Euclidean unit circle to the boundary
of the square. Its scale is constant on each punctured ray. -/
private noncomputable def scale (a : ℝ) (p : Plane) : ℝ :=
  if p = 0 then 1 else 1 + a*(radius p/‖p‖-1)

private theorem scale_mem {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (p : Plane) :
    scale a p ∈ Icc (1:ℝ) 2 := by
  by_cases hp : p = 0
  · simp [scale,hp]
  · rw [scale,ite_eq_right hp]
    have hl : 1 ≤ radius p / ‖p‖ :=
      (one_le_div (norm_pos_iff.mpr hp)).mpr (Piccirillo__embedTraceOfTransverseDisk.norm_le_radius p)
    have hr := (div_le_iff₀ (norm_pos_iff.mpr hp)).mpr (radius_le p)
    constructor
    · linarith only [mul_nonneg ha.1 (sub_nonneg.mpr hl)]
    · linarith only [mul_le_mul_of_nonneg_right ha.2 (sub_nonneg.mpr hl), hr]

private theorem scale_smul (a r : ℝ) (hr : r ≠ 0) (p : Plane) : scale a (r • p) = scale a p := by
  by_cases hp : p = 0
  · simp [hp]
  · simp only [scale,ite_eq_right hp,ite_eq_right (smul_ne_zero hr hp),radius_smul,norm_smul,Real.norm_eq_abs]
    rw [mul_div_mul_left _ _ (abs_ne_zero.mpr hr)]

private noncomputable def deform (inv : Bool) (a : ℝ) (p : Plane) : Plane :=
  (if inv then (scale a p)⁻¹ else scale a p) • p

private theorem deform_cont {X : Type*} [TopologicalSpace X] (b : Bool)
    {a : X → ℝ} {p : X → Plane} (ha : Continuous a) (ha' : ∀ x, a x ∈ Icc (0:ℝ) 1)
    (hp : Continuous p) : Continuous (fun x => deform b (a x) (p x)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hz : p x = 0
  · change Tendsto _ _ (𝓝 (deform b (a x) (p x)))
    rw [hz,show deform b (a x) 0 = 0 from smul_zero _]
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _) (g := fun y => 2*‖p y‖)
    · intro y
      have hb := scale_mem (ha' y) (p y)
      have hpos : 0 < scale (a y) (p y) := zero_lt_one.trans_le hb.1
      simp only [deform,norm_smul,Real.norm_eq_abs]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      cases b
      · simpa [abs_of_pos hpos] using hb.2
      · simpa [abs_of_pos hpos] using (inv_le_one_of_one_le₀ hb.1).trans (by norm_num : (1:ℝ) ≤ 2)
    · simpa [hz] using (continuous_const.mul hp.norm).continuousAt (x := x) |>.tendsto (f := fun y => 2*‖p y‖)
  · have he : ∀ᶠ y in 𝓝 x, p y ≠ 0 := hp.continuousAt.eventually_ne hz
    have hc : ContinuousAt (fun y => scale (a y) (p y)) x := by
      apply ContinuousAt.congr_of_eventuallyEq (f := fun y => 1+a y*(radius (p y)/‖p y‖-1))
      · have hr := (Piccirillo__embedTraceOfTransverseDisk.radius_continuous.comp hp).continuousAt (x := x)
        fun_prop (disch := exact norm_ne_zero_iff.mpr hz)
      · filter_upwards [he] with y hy using ite_eq_right hy
    have hpos : scale (a x) (p x) ≠ 0 := (zero_lt_one.trans_le (scale_mem (ha' x) _).1).ne'
    cases b
    · exact hc.smul hp.continuousAt
    · exact (hc.inv₀ hpos).smul hp.continuousAt

private theorem deform_inverse {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (p : Plane) (b : Bool) :
    deform (!b) a (deform b a p) = p := by
  have hpos : scale a p ≠ 0 := (zero_lt_one.trans_le (scale_mem ha p).1).ne'
  cases b <;> simp [deform,scale_smul _ _ hpos,scale_smul _ _ (inv_ne_zero hpos),smul_smul,hpos]

private theorem deform_zero (b : Bool) (p : Plane) : deform b 0 p = p := by
  have h : scale 0 p = 1 := by by_cases hp : p = 0 <;> simp [scale,hp]
  simp [deform,h]

private theorem norm_deform_one (p : Plane) : ‖deform false 1 p‖ = radius p := by
  by_cases hz : p = 0
  · simp [deform,hz,radius_zero]
  · simp [deform,scale,hz,norm_smul,radius_nonneg]

private theorem deform_circle :
    deform false 1 '' circle1 = {v : Plane | ‖v‖ = 1} := by
  apply Subset.antisymm
  · rintro _ ⟨p,hp,rfl⟩
    exact (norm_deform_one p).trans (mem_circle.mp hp)
  · intro y hy
    have inv := deform_inverse (a := 1) (by simp) y true
    refine ⟨deform true 1 y,mem_circle.mpr ?_,inv⟩
    exact (norm_deform_one _).symm.trans ((congrArg norm inv).trans hy)

private noncomputable def clip (t : ℝ) := max 0 (min t 1)

private theorem clip_mem (t : ℝ) : clip t ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_left ..,max_le zero_le_one (min_le_right ..)⟩

private theorem clip_cont : Continuous clip := continuous_const.max (continuous_id.min continuous_const)

/-- The same radial change in each unused strand plane, tapering to the identity in
the gap between the original knot and the nearest such plane. -/
theorem ellipse_to_square (n : ℕ) {m : ℝ} (hm : 0 < m) :
    ∃ G : TopAmbientIsotopy, EqOn (G.H 1) id {x : R3 | x 0 ≤ (n:ℝ)} ∧
      ∀ x : ℝ, n+1 ≤ x → G.H 1 '' (place x m '' circle1) = place x m '' {v : Plane | ‖v‖ = 1} := by
  let a (t x : ℝ) := clip t * clip (x-n)
  have ha (t x : ℝ) : a t x ∈ Icc (0:ℝ) 1 :=
    ⟨mul_nonneg (clip_mem _).1 (clip_mem _).1,
      (mul_le_mul_of_nonneg_right (clip_mem t).2 (clip_mem _).1).trans (by simpa using (clip_mem (x-n)).2)⟩
  let F (b : Bool) (t : ℝ) (v : R3) := place (v 0) m (deform b (a t (v 0)) (planeCoords m v))
  have h₀ (x : ℝ) (p : Plane) : place x m p 0 = x := rfl
  have ci (b : Bool) : Continuous (uncurry (F b)) := by
    have hx : Continuous (fun z : ℝ × R3 => z.2 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp continuous_snd
    have hc := deform_cont b
      ((clip_cont.comp continuous_fst).mul (clip_cont.comp (hx.sub continuous_const)))
      (fun z => ha z.1 (z.2 0)) ((coords_contDiff m).continuous.comp continuous_snd)
    change Continuous (fun z : ℝ × R3 => place _ _ _)
    apply (show Continuous (fun w : ℝ × Plane => place w.1 m w.2) from
      (place_contDiff m contDiff_fst contDiff_snd).continuous).comp (hx.prodMk hc)
  have hinv (b : Bool) (t : ℝ) (v : R3) : F (!b) t (F b t v) = v := by
    simp only [F,h₀,coords_place _ hm.ne',deform_inverse (ha ..),place_coords hm.ne']
  have hstart (v : R3) : F false 0 v = v := by
    simp [F,a,clip,deform_zero,place_coords hm.ne']
  refine ⟨⟨F false,F true,ci false,ci true,hinv false,hinv true,funext hstart⟩,?_,?_⟩
  · intro v hv
    have h : clip (v 0-n) = 0 := max_eq_left ((min_le_left ..).trans (sub_nonpos.mpr hv))
    simp [F,a,h,deform_zero,place_coords hm.ne']
  · intro x hx
    have h : clip (x-n) = 1 := by simp [clip, min_eq_right (by linarith : 1 ≤ x-n)]
    change F false 1 '' _ = _
    rw [image_image,← deform_circle,image_image]
    apply image_congr
    intro p _
    simp only [F,h₀,a,coords_place _ hm.ne',h,show clip 1 = 1 by norm_num [clip],mul_one]

end Submission.Obl.Piccirillo__roundUnusedRectangles
