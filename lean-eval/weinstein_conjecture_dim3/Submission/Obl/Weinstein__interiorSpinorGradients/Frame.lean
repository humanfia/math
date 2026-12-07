import Submission.Obl.Weinstein__interiorSpinorGradients.Mean
import Submission.Obl.Weinstein__vortexDiskCompactness.Rescale
import Submission.Lib.ContactMonopole

noncomputable section
namespace Submission.Obl.Weinstein__interiorSpinorGradients

open Submission.Lib.ContactMonopole Submission.Lib.MonopoleVortices
open Metric Set Complex Filter
open scoped ContDiff Topology

abbrev Potential := BoxSpace → BoxSpace →L[ℝ] ℝ

def vec (τ : ℝ) (q : BoxFrame) : Fin 3 → BoxSpace → BoxSpace :=
  ![fun _ ↦ (τ⁻¹, 0), q.X, q.Y]

theorem vec_smooth (τ : ℝ) (q : BoxFrame) (i : Fin 3) : ContDiffOn ℝ ∞ (vec τ q i) wideBox := by
  fin_cases i
  · exact contDiffOn_const
  · exact q.smoothX
  · exact q.smoothY

def frameMap (τ : ℝ) (q : BoxFrame) (p : BoxSpace) : Coords →L[ℝ] BoxSpace :=
  ∑ i, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).smulRight (vec τ q i p)

lemma frameMap_apply (τ : ℝ) (q : BoxFrame) (p : BoxSpace) (z : Coords) :
    frameMap τ q p z = ∑ i, z i • vec τ q i p := by simp [frameMap]

lemma frameMap_axis (τ : ℝ) (q : BoxFrame) (p : BoxSpace) (i : Fin 3) :
    frameMap τ q p (axis i) = vec τ q i p := by
  simp [frameMap_apply, axis, Pi.single_apply, ite_smul]

lemma frameMap_cont (τ : ℝ) (q : BoxFrame) : ContinuousOn (frameMap τ q) wideBox := by
  unfold frameMap
  apply continuousOn_finsetSum
  intro i _
  exact ((ContinuousLinearMap.smulRightL ℝ Coords BoxSpace) _).continuous.comp_continuousOn
    (vec_smooth τ q i).continuousOn

lemma frameMap_invertible {τ : ℝ} (ht : 0 < τ) (q : BoxFrame) {p : BoxSpace} (hp : p ∈ wideBox) :
    (frameMap τ q p).IsInvertible := by
  let L := frameMap τ q p
  have hinj : Function.Injective L := by
    apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    change frameMap τ q p z = 0 at hz
    rw [frameMap_apply, Fin.sum_univ_three] at hz
    have hxy := congrArg Prod.snd hz
    have h0 := congrArg Prod.fst hz
    change z 0 • (0 : ℂ) + z 1 • (q.X p).2 + z 2 • (q.Y p).2 = 0 at hxy
    simp only [smul_zero, zero_add] at hxy
    have hh := Submission.Obl.Weinstein__vortexDiskCompactness.frame_injective (q.oriented p hp)
    have he : (⟨z 1, z 2⟩ : ℂ) = 0 := hh (by
      simpa [Submission.Obl.Weinstein__vortexDiskCompactness.frame] using hxy)
    have h1 := congrArg Complex.re he
    have h2 := congrArg Complex.im he
    change z 1 = 0 at h1
    change z 2 = 0 at h2
    change z 0 * τ⁻¹ + z 1 * (q.X p).1 + z 2 * (q.Y p).1 = 0 at h0
    simp [h1, h2, ht.ne'] at h0
    ext i
    fin_cases i <;> assumption
  have hr : Module.finrank ℝ Coords = Module.finrank ℝ BoxSpace := by
    simp [Coords, BoxSpace, Module.finrank_prod, Complex.finrank_real_complex]
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L.toLinearMap) hr).mp hinj
  exact ⟨ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hinj) (LinearMap.range_eq_top.mpr hsurj), rfl⟩

def region : Set BoxSpace := ball 0 (7/4)
lemma region_wide : region ⊆ wideBox := ball_subset_ball (by norm_num)
lemma region_compact_wide : closedBall (0 : BoxSpace) (7/4 : ℝ) ⊆ wideBox :=
  closedBall_subset_ball (by norm_num)

structure FrameBounds (τ : ℝ) (q : BoxFrame) (N : ℝ) : Prop where
  one : 1 ≤ N
  direct : ∀ p ∈ region, ‖frameMap τ q p‖ ≤ N
  inv : ∀ p ∈ region, ‖(frameMap τ q p).inverse‖ ≤ N
  derivative : ∀ i p, p ∈ region → ‖fderiv ℝ (vec τ q i) p‖ ≤ N

theorem frame_bounds {τ : ℝ} (ht : 0 < τ) (q : BoxFrame) : ∃ N, FrameBounds τ q N := by
  let S := closedBall (0 : BoxSpace) (7/4 : ℝ)
  have hc : IsCompact S := isCompact_closedBall ..
  have hs : S ⊆ wideBox := region_compact_wide
  have hr : region ⊆ S := ball_subset_closedBall
  obtain ⟨a, ha⟩ := hc.exists_bound_of_continuousOn ((frameMap_cont τ q).mono hs)
  have hinv : ContinuousOn (fun p ↦ (frameMap τ q p).inverse) S := by
    intro p hp
    exact ((frameMap_invertible ht q (hs hp)).contDiffAt_map_inverse (n := 0)).continuousAt.comp_continuousWithinAt
      ((frameMap_cont τ q).mono hs p hp)
  obtain ⟨b, hb⟩ := hc.exists_bound_of_continuousOn hinv
  have hv i := hc.exists_bound_of_continuousOn (((vec_smooth τ q i).fderiv_of_isOpen isOpen_ball
    (m := 0) (by simp)).continuousOn.mono hs)
  choose d hd using hv
  refine ⟨max (cap d) (max a b), ⟨(cap_one d).trans (le_max_left ..), ?_, ?_, ?_⟩⟩
  · intro p hp; exact (ha p (hr hp)).trans ((le_max_left ..).trans (le_max_right ..))
  · intro p hp; exact (hb p (hr hp)).trans ((le_max_right ..).trans (le_max_right ..))
  · intro i p hp; exact (hd i p (hr hp)).trans ((le_cap d i).trans (le_max_left ..))

variable {τ N : ℝ} {q : BoxFrame}

theorem FrameBounds.vec_le (b : FrameBounds τ q N) {p : BoxSpace} (hp : p ∈ region) (i : Fin 3) :
    ‖vec τ q i p‖ ≤ N := by
  rw [← frameMap_axis]
  exact ((frameMap τ q p).le_opNorm _).trans (by simpa [axis_norm] using b.direct p hp)

theorem FrameBounds.change_le (b : FrameBounds τ q N) {p x : BoxSpace} (hp : p ∈ region)
    (hx : x ∈ region) (i : Fin 3) : ‖vec τ q i x - vec τ q i p‖ ≤ N * ‖x - p‖ := by
  apply Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) _ _ (convex_ball _ _) hp hx
  · intro z hz
    exact ((vec_smooth τ q i).contDiffAt (isOpen_ball.mem_nhds (region_wide hz))).differentiableAt (by simp)
  · exact fun z hz ↦ b.derivative i z hz

lemma FrameBounds.from_axes {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (b : FrameBounds τ q N) (ht : 0 < τ) {p : BoxSpace} (hp : p ∈ region)
    (L : BoxSpace →L[ℝ] F) {D : ℝ} (_hd : 0 ≤ D) (hl : ∀ i, ‖L (vec τ q i p)‖ ≤ D) (v : BoxSpace) :
    ‖L v‖ ≤ (3*N) * D * ‖v‖ := by
  let T := frameMap τ q p
  let z := T.inverse v
  have hv : T z = v := (frameMap_invertible ht q (region_wide hp)).self_apply_inverse v
  have hz i : ‖z i‖ ≤ N * ‖v‖ := (norm_le_pi_norm z i).trans
    ((T.inverse.le_opNorm v).trans (mul_le_mul_of_nonneg_right (b.inv p hp) (norm_nonneg _)))
  calc
    ‖L v‖ = ‖∑ i, z i • L (vec τ q i p)‖ := by
      conv_lhs => rw [← hv, show T z = _ from frameMap_apply τ q p z, map_sum]
      simp
    _ ≤ ∑ i : Fin 3, (N * ‖v‖) * D := by
      apply (norm_sum_le ..).trans (Finset.sum_le_sum _)
      intro i _
      rw [norm_smul]
      exact mul_le_mul (hz i) (hl i) (norm_nonneg _)
        (mul_nonneg (by linarith [b.one]) (norm_nonneg _))
    _ = _ := by simp; ring

def cdMap (A : Potential) (f : BoxSpace → ℂ) (p : BoxSpace) : BoxSpace →L[ℝ] ℂ :=
  fderiv ℝ f p + (A p).smulRight (I * f p)

lemma cdMap_apply (A : Potential) (f : BoxSpace → ℂ) (p v : BoxSpace) :
    cdMap A f p v = cov A f p v := by
  simp [cdMap, cov, Complex.real_smul]; ring

lemma cdMap_smooth {A : Potential} {f : BoxSpace → ℂ} (hA : ContDiffOn ℝ ∞ A wideBox)
    (hf : ContDiffOn ℝ ∞ f wideBox) : ContDiffOn ℝ ∞ (cdMap A f) wideBox :=
  (hf.fderiv_of_isOpen isOpen_ball (by simp)).add
    ((((ContinuousLinearMap.smulRightL ℝ BoxSpace ℂ).contDiff.comp_contDiffOn hA)).clm_apply
      (contDiffOn_const.mul hf))

def cd (A : Potential) (f : BoxSpace → ℂ) (X : BoxSpace → BoxSpace) (x : BoxSpace) :=
  cov A f x (X x)

lemma cd_smooth {A : Potential} {f : BoxSpace → ℂ} {X : BoxSpace → BoxSpace}
    (hA : ContDiffOn ℝ ∞ A wideBox) (hf : ContDiffOn ℝ ∞ f wideBox)
    (hX : ContDiffOn ℝ ∞ X wideBox) : ContDiffOn ℝ ∞ (cd A f X) wideBox := by
  unfold cd
  simpa only [cdMap_apply] using (cdMap_smooth hA hf).clm_apply hX

def covLap (V : Fin 3 → BoxSpace → BoxSpace) (A : Potential) (f : BoxSpace → ℂ) (x : BoxSpace) :=
  ∑ i, cd A (cd A f (V i)) (V i) x

end Submission.Obl.Weinstein__interiorSpinorGradients
