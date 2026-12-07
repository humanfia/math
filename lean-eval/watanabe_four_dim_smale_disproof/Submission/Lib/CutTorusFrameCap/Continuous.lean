import Submission.Lib.TetrahedronTorus
import Submission.Lib.CubicalLoopPowers

/-! The frame on the marked cutting circle of a surgery torus.
Adapted from: here:o003
-/

namespace Submission.Lib.CutTorusFrameCap

open Submission.Lib FramedDisk TetrahedronIntegral TetrahedronTorus
open Set Metric Topology
open scoped unitInterval ContDiff

noncomputable section

theorem periodic_fract {X : Type*} {f : ℝ → X} (h : Function.Periodic f 1) (t : ℝ) :
    f (Int.fract t) = f t := by
  have e := h.int_mul ⌊t⌋ (Int.fract t)
  simpa [Int.fract_add_floor] using e.symm

/-- The marked frame is invertible at every real parameter by periodicity. -/
def circleFrame (T : CutTorus) : C(ℝ × E, Frame 4) where
  toFun z := ⟨T.frame ((0,z.1),z.2), by
    rw [← periodic_fract (T.periodic_frame 0 z.2) z.1]
    exact T.frame_bijective _ ⟨⟨le_rfl, zero_le_one⟩, Int.fract_nonneg _, (Int.fract_lt_one _).le⟩ _⟩
  continuous_toFun := (T.smooth_frame.continuous.comp
    ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)).subtype_mk _

private theorem circleFrame_collar (T : CutTorus) :
    ∃ r < (1 : ℝ), ∀ t x, r < ‖x‖ → circleFrame T (t,x) = standard 4 := by
  obtain ⟨r, hr, h⟩ := T.collar
  refine ⟨r,hr,?_⟩
  intro t x hx
  apply Subtype.ext
  change T.frame ((0,t),x) = _
  rw [← periodic_fract (T.periodic_frame 0 x) t]
  exact (h _ ⟨⟨le_rfl, zero_le_one⟩, Int.fract_nonneg _, (Int.fract_lt_one _).le⟩ _ hx).2

/-- Project onto the unit disk after rescaling the disk of radius R.
Outside that smaller disk the projected point is on the unit sphere. -/
private def project (R : ℝ) (hR : 0 < R) : C(E, ↥(FixedDisk.ball 4)) where
  toFun x := ⟨(max R ‖x‖)⁻¹ • x, by
    apply mem_closedBall_zero_iff.mpr
    have hpos := lt_of_lt_of_le hR (le_max_left R ‖x‖)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), ← div_eq_inv_mul]
    exact (div_le_one hpos).mpr (le_max_right _ _)⟩
  continuous_toFun := (((continuous_const.max continuous_norm).inv₀
    (fun x ↦ (lt_of_lt_of_le hR (le_max_left R ‖x‖)).ne')).smul continuous_id).subtype_mk _

private theorem project_interior {R : ℝ} (hR : 0 < R) {x : E} (hx : ‖x‖ ≤ R) :
    R • (project R hR x).val = x := by
  change R • (max R ‖x‖)⁻¹ • x = x
  rw [max_eq_left hx, smul_smul, mul_inv_cancel₀ hR.ne', one_smul]

private theorem project_boundary {R : ℝ} (hR : 0 < R) {x : E} (hx : R ≤ ‖x‖) :
    ‖(project R hR x).val‖ = 1 := by
  change ‖(max R ‖x‖)⁻¹ • x‖ = _
  rw [max_eq_right hx, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hR.trans_le hx)),
    inv_mul_cancel₀ (hR.trans_le hx).ne']

/-- A finite time cover of the cutting-circle frame bounds a continuous
family of invertible fields, constant on a uniform exterior collar. -/
theorem exists_continuous_cap (T : CutTorus)
    (e : (Fin 4 → I) ≃ₜ ↥(FixedDisk.ball 4))
    (he : ∀ u, u ∈ Cube.boundary _ ↔ ‖(e u).val‖ = 1)
    (ht : ∀ a : HomotopyGroup.Pi 5 (Frame 4) (standard 4), IsOfFinOrder a) :
    ∃ (d : ℕ) (_ : 0 < d) (R : ℝ) (_ : 0 < R) (_ : R < 1) (H : C(I × (I × E), Frame 4)),
      (∀ t x, (H (0,t,x)).val = T.frame ((0, d * (t:ℝ)),x)) ∧
      (∀ t x, H (1,t,x) = standard 4) ∧
      (∀ s x, H (s,0,x) = standard 4 ∧ H (s,1,x) = standard 4) ∧
      (∀ s t x, R ≤ ‖x‖ → H (s,t,x) = standard 4) := by
  obtain ⟨r, hr, hc⟩ := circleFrame_collar T
  obtain ⟨R, hR, hR1⟩ := exists_between (max_lt hr zero_lt_one)
  have hR0 := (le_max_right r 0).trans_lt hR
  have hrR := (le_max_left r 0).trans_lt hR
  let D := ↥(FixedDisk.ball 4)
  let F : C(ℝ × D, Frame 4) :=
    ⟨fun z ↦ circleFrame T (z.1,R • z.2.val),
      (circleFrame T).continuous.comp (continuous_fst.prodMk
        ((continuous_subtype_val.comp continuous_snd).const_smul R))⟩
  obtain ⟨d,hd,K,hstart,hend,hside,hrim⟩ :=
    CubicalLoopPowers.exists_relative_cap 4 e {z : D | ‖z.val‖ = 1} he
      (standard 4) ht F
      (fun t z ↦ Subtype.ext (T.periodic_frame 0 _ t))
      (fun z ↦ Subtype.ext (T.marked _))
      (fun t z hz ↦ hc _ _ (by
        change r < ‖R • z.val‖
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR0, show ‖z.val‖ = 1 from hz, mul_one]
        exact hrR))
  let H : C(I × (I × E), Frame 4) :=
    ⟨fun z ↦ K (z.1,z.2.1,project R hR0 z.2.2),
      K.continuous.comp (continuous_fst.prodMk
        (continuous_snd.fst.prodMk ((project R hR0).continuous.comp continuous_snd.snd)))⟩
  refine ⟨d,hd,R,hR0,hR1,H,?_,fun t x ↦ hend t _,fun s x ↦ hside s _,?_⟩
  · intro t x
    change (K (0,t,project R hR0 x)).val = _
    rw [hstart]
    by_cases hx : ‖x‖ ≤ R
    · change T.frame ((0,d*(t:ℝ)),R • (project R hR0 x).val) = _
      rw [project_interior hR0 hx]
    · have hnorm := project_boundary hR0 (le_of_not_ge hx)
      have hsrc : F (d*(t:ℝ),project R hR0 x) = standard 4 := hc _ _ (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR0, hnorm, mul_one]
        exact hrR)
      rw [hsrc]
      exact (congrArg Subtype.val (hc (d*(t:ℝ)) x (hrR.trans (lt_of_not_ge hx)))).symm
  · intro s t x hx
    exact hrim s t _ (project_boundary hR0 hx)

end
end Submission.Lib.CutTorusFrameCap
