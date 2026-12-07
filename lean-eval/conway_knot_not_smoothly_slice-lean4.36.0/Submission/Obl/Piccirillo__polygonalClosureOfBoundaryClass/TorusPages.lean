-- Adapted from o004 x0003, 7199164.
import Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass.BoundaryTrace

open LeanEval.KnotTheory Function Set Filter Complex
open scoped Topology

namespace Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass

noncomputable section

private def horizontal (x : R3) : ℂ := ⟨x 0,x 1⟩
private def page (x : R3) : ℂ := ⟨‖horizontal x‖-2,x 2⟩

private theorem chorizontal : Continuous horizontal :=
  equivRealProdCLM.symm.continuous.comp
    ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).prodMk (PiLp.continuous_apply 2 _ 1))

private theorem cpage : Continuous page :=
  equivRealProdCLM.symm.continuous.comp
    ((chorizontal.norm.sub continuous_const).prodMk (PiLp.continuous_apply 2 _ 2))

theorem tubePoint_continuous : Continuous (fun v : ℂ × ℂ => tubePoint v.1 v.2) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact (continuous_const.add (continuous_re.comp continuous_snd)).mul (continuous_re.comp continuous_fst)
  · exact (continuous_const.add (continuous_re.comp continuous_snd)).mul (continuous_im.comp continuous_fst)
  · exact continuous_im.comp continuous_snd

private def direction (z : ℂ) : Circle :=
  if h : z = 0 then 1 else
    ⟨z / (‖z‖ : ℂ), mem_sphere_zero_iff_norm.mpr (by simp [h])⟩

private theorem dir_continuousAt {z : ℂ} (h : z ≠ 0) : ContinuousAt direction z := by
  apply tendsto_subtype_rng.mpr
  change ContinuousAt (fun y => (direction y:ℂ)) z
  have c : ContinuousAt (fun y : ℂ => y / (‖y‖:ℂ)) z :=
    continuousAt_id.div (continuous_ofReal.continuousAt.comp continuous_norm.continuousAt)
      (by simpa using h)
  apply c.congr_of_eventuallyEq
  filter_upwards [eventually_ne_nhds h] with y hy
  simp [direction,hy]

private theorem radial_direction (z : ℂ) : (‖z‖:ℂ) * (direction z:ℂ) = z := by
  by_cases h : z = 0
  · simp [h]
  · simp [direction,h,field]

private theorem horizontal_tube (z w : ℂ) :
    horizontal (tubePoint z w) = ((2+w.re:ℝ):ℂ)*z := by
  apply Complex.ext
  · exact (re_ofReal_mul _ _).symm
  · exact (im_ofReal_mul _ _).symm

private theorem horizontal_ext {x y : R3} (h : horizontal x = horizontal y) (v : x 2 = y 2) :
    x = y := by
  ext i
  fin_cases i
  · exact congrArg Complex.re h
  · exact congrArg Complex.im h
  · exact v

private theorem reconstruct (x : R3) : tubePoint (direction (horizontal x)) (page x) = x := by
  refine horizontal_ext ?_ rfl
  rw [horizontal_tube]
  change (((2+(‖horizontal x‖-2)):ℝ):ℂ) * _ = _
  rw [show 2 + (‖horizontal x‖-2) = ‖horizontal x‖ by ring]
  exact radial_direction _

private theorem coords_tube (z : Circle) (w : ℂ) (hw : 0 < 2+w.re) :
    direction (horizontal (tubePoint z w)) = z ∧ page (tubePoint z w) = w := by
  have hnorm : ‖horizontal (tubePoint z w)‖ = 2+w.re := by
    rw [horizontal_tube,norm_mul,Circle.norm_coe,mul_one,norm_real,Real.norm_eq_abs,abs_of_pos hw]
  have hn : horizontal (tubePoint z w) ≠ 0 := norm_pos_iff.mp (hnorm.trans_gt hw)
  constructor
  · apply Subtype.ext
    have val (y : ℂ) (hy : y ≠ 0) : (direction y : ℂ) = y / (‖y‖:ℂ) := by simp [direction,hy]
    rw [val _ hn,hnorm,horizontal_tube]
    exact mul_div_cancel_left₀ _ (ofReal_ne_zero.mpr hw.ne')
  · refine Complex.ext ?_ rfl
    change ‖horizontal (tubePoint z w)‖-2 = w.re
    rw [hnorm]
    ring

private def pageExtension (v : Circle → ℂ → ℂ) (x : R3) : R3 :=
  let z := direction (horizontal x)
  tubePoint z (v z (page x))

private theorem pageExtension_tube (v : Circle → ℂ → ℂ) (z : Circle) (w : ℂ) (hw : 0 < 2+w.re) :
    pageExtension v (tubePoint z w) = tubePoint z (v z w) := by
  obtain ⟨hz,hp⟩ := coords_tube z w hw
  simp only [pageExtension,hz,hp]

private theorem near_axis {x : R3} (h : ‖horizontal x‖ < 1/2) : 3/2 ≤ ‖page x‖ := by
  have hle := (neg_le_abs (page x).re).trans (abs_re_le_norm (page x))
  change -(‖horizontal x‖-2) ≤ ‖page x‖ at hle
  linarith

private theorem cpageExtension {T : Type*} [TopologicalSpace T] (v : T → Circle → ℂ → ℂ)
    (cv : Continuous (fun p : T × Circle × ℂ => v p.1 p.2.1 p.2.2))
    (fix : ∀ s z w, 3/2 ≤ ‖w‖ → v s z w = w) :
    Continuous (fun p : T × R3 => pageExtension (v p.1) p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  by_cases h : horizontal p.2 = 0
  · apply continuous_snd.continuousAt.congr_of_eventuallyEq
    have ht : ∀ᶠ q : T × R3 in 𝓝 p, ‖horizontal q.2‖ < 1/2 :=
      (isOpen_lt (chorizontal.comp continuous_snd).norm continuous_const).mem_nhds (by simp [h])
    filter_upwards [ht] with q hq
    exact (congrArg (tubePoint (direction (horizontal q.2))) (fix _ _ _ (near_axis hq))).trans (reconstruct _)
  · have cz : ContinuousAt (fun q : T × R3 => direction (horizontal q.2)) p :=
      (dir_continuousAt h).comp_of_eq (chorizontal.comp continuous_snd).continuousAt rfl
    have cparam : ContinuousAt (fun q : T × R3 => (q.1,direction (horizontal q.2),page q.2)) p :=
      continuous_fst.continuousAt.prodMk (cz.prodMk ((cpage.comp continuous_snd).continuousAt))
    have cw : ContinuousAt (fun q : T × R3 => v q.1 (direction (horizontal q.2)) (page q.2)) p :=
      cv.continuousAt.comp cparam
    have cc : Continuous (fun z : Circle => (z:ℂ)) := continuous_subtype_val
    have ca : ContinuousAt (fun q : T × R3 => (direction (horizontal q.2) : ℂ)) p :=
      cc.continuousAt.comp cz
    have cp : ContinuousAt (fun q : T × R3 => ((direction (horizontal q.2):ℂ),
        v q.1 (direction (horizontal q.2)) (page q.2))) p := ca.prodMk cw
    let u (q : T × R3) := ((direction (horizontal q.2):ℂ),v q.1 (direction (horizontal q.2)) (page q.2))
    change ContinuousAt ((fun y : ℂ × ℂ => tubePoint y.1 y.2) ∘ u) p
    exact (tubePoint_continuous.continuousAt (x := u p)).comp (f := u) cp

private theorem preserve_radius (v : ℂ → ℂ) (hv : Injective v) (fix : ∀ w, 3/2 ≤ ‖w‖ → v w = w)
    {w : ℂ} (hw : 0 < 2+w.re) : 0 < 2+(v w).re := by
  by_contra! h
  have hle := (neg_le_abs (v w).re).trans (abs_re_le_norm (v w))
  have eq := hv (fix (v w) (by linarith))
  rw [eq] at h
  linarith

private theorem inverse_extensions (f g : Circle → ℂ → ℂ) (left : ∀ z, LeftInverse (g z) (f z))
    (ff : ∀ z w, 3/2 ≤ ‖w‖ → f z w = w) (fg : ∀ z w, 3/2 ≤ ‖w‖ → g z w = w) :
    LeftInverse (pageExtension g) (pageExtension f) := by
  intro x
  by_cases h : horizontal x = 0
  · have hp : 3/2 ≤ ‖page x‖ := near_axis (by simp [h])
    have fix (v : Circle → ℂ → ℂ) (hv : ∀ z w, 3/2 ≤ ‖w‖ → v z w = w) :
        pageExtension v x = x := by rw [pageExtension,hv _ _ hp,reconstruct]
    rw [fix f ff,fix g fg]
  · let z := direction (horizontal x)
    have hw : 0 < 2+(page x).re := by
      change 0 < 2 + (‖horizontal x‖-2)
      linarith [norm_pos_iff.mpr h]
    have hfw := preserve_radius (f z) (left z).injective (ff z) hw
    change pageExtension g (tubePoint z (f z (page x))) = x
    rw [pageExtension_tube _ _ _ hfw,left z,reconstruct]

/-- Extend a jointly continuous isotopy on the disk pages to three-space.
The support bound gives a common neighborhood of the axis on which every
page map fixes its points. -/
theorem ambient_of_pages (F G : ℝ → Circle → ℂ → ℂ)
    (cf : Continuous (fun p : ℝ × Circle × ℂ => F p.1 p.2.1 p.2.2))
    (cg : Continuous (fun p : ℝ × Circle × ℂ => G p.1 p.2.1 p.2.2))
    (left : ∀ s z, LeftInverse (G s z) (F s z))
    (right : ∀ s z, RightInverse (G s z) (F s z))
    (fix : ∀ s z w, 3/2 ≤ ‖w‖ → F s z w = w) (start : ∀ z w, F 0 z w = w) :
    ∃ Φ : TopAmbientIsotopy, ∀ s (z : Circle) w, 0 < 2+w.re →
      Φ.H s (tubePoint z w) = tubePoint z (F s z w) := by
  have ig (s : ℝ) (z : Circle) (w : ℂ) (hw : 3/2 ≤ ‖w‖) : G s z w = w := by
    rw [← fix s z w hw, left s z,fix s z w hw]
  let Φ : TopAmbientIsotopy := {
    H := fun s => pageExtension (F s)
    Hinv := fun s => pageExtension (G s)
    continuous := cpageExtension F cf fix
    continuous_inv := cpageExtension G cg ig
    inv_left := fun s => inverse_extensions _ _ (left s) (fix s) (ig s)
    inv_right := fun s => inverse_extensions _ _ (right s) (ig s) (fix s)
    start := funext fun x => by rw [pageExtension,start,reconstruct]; rfl }
  exact ⟨Φ,fun s => pageExtension_tube (F s)⟩

namespace TubeCoords

abbrev planar := horizontal
abbrev fiber := page
abbrev longitude := direction
theorem continuous_planar : Continuous planar := chorizontal
theorem continuousAt_longitude {z : ℂ} (h : z ≠ 0) : ContinuousAt longitude z := dir_continuousAt h
theorem planar_tubePoint (z w : ℂ) :
    planar (tubePoint z w) = ((2+w.re : ℝ) : ℂ)*z := horizontal_tube z w
theorem tube_coordinates (z : Circle) (w : ℂ) (h : 0 < 2+w.re) :
    longitude (planar (tubePoint z w)) = z ∧ fiber (tubePoint z w) = w := coords_tube z w h

end TubeCoords

end
end Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass
