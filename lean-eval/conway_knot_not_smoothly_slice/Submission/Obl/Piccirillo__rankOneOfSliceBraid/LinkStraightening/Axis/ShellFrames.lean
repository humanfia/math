-- Adapted from this LOT tree, o154/x0408 at 45e6b78, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/ShellFrames.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.ShellSurface

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis

open Set Filter Geometry LeanEval.KnotTheory
open scoped Topology

abbrev SurfaceFrame := (ℝ × ℝ) × ℝ

/-- Put a nonconstant ambient affine height into the last coordinate, with
the origin placed at a prescribed point of its zero level. -/
theorem frame_for_height (L : R3 →ᵃ[ℝ] ℝ) {x v : R3} (zero : L x = 0) (one : L.linear v = 1) :
    ∃ e : SurfaceFrame ≃ₜ R3, e 0 = x ∧ ∀ z, L (e z) = z.2 := by
  let K := L.linear.ker
  have surj : Function.Surjective L.linear := fun t => ⟨t • v,by simp [map_smul,one]⟩
  have dim := L.linear.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr surj,finrank_top] at dim
  have dk : Module.finrank ℝ (ℝ × ℝ) = Module.finrank ℝ K := by
    change _ = Module.finrank ℝ L.linear.ker
    rw [show Module.finrank ℝ R3 = 3 by simp [R3],Module.finrank_self] at dim
    simp [Module.finrank_prod]
    omega
  let a := ContinuousLinearEquiv.ofFinrankEq dk
  let F (z : SurfaceFrame) := ((a z.1 : K) : R3) + z.2 • v + x
  have coord (z : SurfaceFrame) : L (F z) = z.2 := by
    have action := L.map_vadd x ((a z.1 : R3)+z.2 • v)
    change L (F z) = L.linear ((a z.1 : R3)+z.2 • v) + L x at action
    rw [action,map_add,map_smul,show L.linear (a z.1 : R3) = 0 from (a z.1).2,one,zero]
    simp
  have lk (y : R3) : y-x-L y • v ∈ K := by
    change L.linear (y-x-L y • v) = 0
    have sub := L.linear_apply_vsub y x
    change L.linear (y-x) = L y-L x at sub
    rw [map_sub,map_smul,one,sub,zero]
    simp
  let I (y : R3) : SurfaceFrame := (a.symm ⟨y-x-L y • v,lk y⟩,L y)
  have cL := L.continuous_of_finiteDimensional
  have cF : Continuous F := ((continuous_subtype_val.comp (a.continuous.comp continuous_fst)).add
    (continuous_snd.smul continuous_const)).add continuous_const
  have cI : Continuous I := (a.symm.continuous.comp
    (((continuous_id.sub continuous_const).sub (cL.smul continuous_const)).subtype_mk lk)).prodMk cL
  let e : SurfaceFrame ≃ₜ R3 := {
    toFun := F
    invFun := I
    left_inv z := by
      apply Prod.ext _ (coord z)
      change a.symm _ = z.1
      apply a.symm_apply_eq.mpr
      apply Subtype.ext
      change F z-x-L (F z) • v = (a z.1 : R3)
      rw [coord]; dsimp [F]; abel
    right_inv y := by
      change ((a (a.symm _) : K) : R3)+L y • v+x = y
      rw [a.apply_symm_apply]
      change y-x-L y • v+L y • v+x=y
      abel
    continuous_toFun := cF
    continuous_invFun := cI }
  refine ⟨e,?_,coord⟩
  change ((a 0 : K) : R3)+(0:ℝ) • v+x = x
  simp

/-- In the angular coordinates near a pole, the ray is the horizontal
half-plane and the polar axis is its boundary line. -/
noncomputable def polarSurfaceFrame (s t : ℝ) : SurfaceFrame ≃ₜ R3 where
  toFun z := !₂[z.2 - s*z.1.2, t+z.1.1, z.1.2]
  invFun y := ((y 1-t,y 2), y 0+s*y 2)
  left_inv := by
    rintro ⟨⟨u,v⟩,w⟩
    change ((t+u-t,v),w-s*v+s*v) = ((u,v),w)
    simp [add_sub_cancel_left]
  right_inv y := by
    ext i
    fin_cases i
    · change y 0+s*y 2-s*y 2=y 0
      abel
    · change t+(y 1-t) = y 1
      abel
    · rfl
  continuous_toFun := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    apply continuous_pi
    intro i
    fin_cases i <;> dsimp <;> fun_prop
  continuous_invFun := by fun_prop

theorem polarSurfaceFrame_origin (s t : ℝ) : polarSurfaceFrame s t 0 = axialPoint t := by
  ext i
  fin_cases i <;> simp [polarSurfaceFrame,axialPoint]

theorem polarSurfaceFrame_height (s t : ℝ) (z : SurfaceFrame) :
    rayHeight s (axisNormal (polarSurfaceFrame s t z)) = z.2 := by
  change z.2-s*z.1.2+s*z.1.2 = z.2
  abel

/-- A single form of the two charts used to count incident faces. The
Boolean records whether the chart cuts the horizontal plane at its boundary. -/
def ShellPointChart (S : Set R3) (y : R3) (boundary : Bool) : Prop :=
  ∃ e : SurfaceFrame ≃ₜ R3, e 0 = y ∧ ∀ᶠ z in 𝓝 0,
    e z ∈ S ↔ z.2 = 0 ∧ (boundary = true → 0 ≤ z.1.2)

theorem interior_shell_chart {S : Set R3} {m : R3} (G : R3 ≃ₜ R3)
    (L : R3 →ᵃ[ℝ] ℝ) (v : R3) (fix : G m = m) (zero : L m = 0) (one : L.linear v = 1)
    (localForm : ∀ᶠ y in 𝓝 m, G y ∈ S ↔ L y = 0) : ShellPointChart S m false := by
  obtain ⟨e,atZero,height⟩ := frame_for_height L zero one
  refine ⟨e.trans G,(congrArg G atZero).trans fix,?_⟩
  have near : Tendsto e (𝓝 0) (𝓝 m) := atZero ▸ e.continuous.tendsto 0
  filter_upwards [near.eventually localForm] with z hz
  simpa only [Homeomorph.trans_apply,height,Bool.false_eq_true,false_implies,and_true] using hz

theorem boundary_shell_chart {S : Set R3} (h : R3 ≃ₜ R3) (s t : ℝ)
    (localForm : ∀ᶠ y in 𝓝 (axialPoint t),
      h y ∈ S ↔ rayHeight s (axisNormal y) = 0 ∧ 0 ≤ (axisNormal y).im) :
    ShellPointChart S (h (axialPoint t)) true := by
  let e := polarSurfaceFrame s t
  have atZero : e 0 = axialPoint t := polarSurfaceFrame_origin s t
  have near : Tendsto e (𝓝 0) (𝓝 (axialPoint t)) := atZero ▸ e.continuous.tendsto 0
  refine ⟨e.trans h,congrArg h atZero,?_⟩
  filter_upwards [near.eventually localForm] with z hz
  have height : rayHeight s (axisNormal (e z)) = z.2 := polarSurfaceFrame_height s t z
  have normal : (axisNormal (e z)).im = z.1.2 := rfl
  simpa only [Homeomorph.trans_apply,height,normal,true_implies] using hz

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis
