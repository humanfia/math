import Submission.Obl.Piccirillo__placeDrillOnMeridianFiber.Tubes
import Submission.Obl.Piccirillo__placeDrillOnMeridianFiber.Charts
import Submission.Obl.Piccirillo__placeDrillOnMeridianFiber.Frame

namespace Submission.Obl.Piccirillo__placeDrillOnMeridianFiber

open Set Filter Topology Function Metric
open LeanEval.KnotTheory Lib.KnotTrace Lib.MeridianModels
open Lib.MarkedHandles (tubeImage floorPoint redCircle)
open Submission.Obl.Piccirillo__existsCollaredSliceDisk
open Submission.Obl.Piccirillo__embedTraceOfTransverseDisk (norm_le_radius)
open Submission.Obl.Piccirillo__sliceOfTraceEmbedding (RegularAt)
open Submission.Obl.Piccirillo__axialMarkingOfPiercedTriangle (liftPlane)
open scoped ContDiff

noncomputable section

/-- A homotopy of coordinate disks from a horizontal orthogonal
parametrization to the prescribed fiber, valid on one neighborhood of zero. -/
structure Approach (t : Tube) (u : Plane) where
  Q : Plane →L[ℝ] Plane
  radius_Q : ∀ v, radius (Q v) = radius v
  injective_Q : Injective Q
  H : ℝ → Plane → R3
  smooth : ContDiff ℝ ∞ (uncurry H)
  start : ∀ v, H 0 v = floorPoint (Q v)
  center : ∀ s ∈ Icc (0:ℝ) 1, H s 0 = 0
  b : ℝ
  pos : 0 < b
  le_one : b ≤ 1
  V : Set Plane
  open_V : IsOpen V
  contains : ∀ r ∈ Icc 0 b, MapsTo (fun v : Plane => r • v) disk2 V
  charts : ∀ s ∈ Icc (0:ℝ) 1, InjOn (xy ∘ H s) V ∧
    ∀ v ∈ V, RegularAt (xy ∘ H s) v ∧ H s v ∈ closedBall 0 2
  finish : ∀ v ∈ V, H 1 v = t (u,v)

theorem prepare_approach {J : Bool → Knot} {t : Tube} (ax : AxialPassage J)
    (fr : IsZeroFraming (J false) t) {u : Plane} (hu : u ∈ circle1) (hz : t (u,0) = 0) :
    Nonempty (Approach t u) := by
  obtain ⟨F,sF,germ⟩ := smooth_fiber_germ fr hu
  have cf := (horizontal_regular ax fr hu hz).congr (germ.fun_comp xy)
  let A := fderiv ℝ (xy ∘ F) 0
  obtain ⟨Q,qr,qi⟩ := orthogonal_start A cf.inj
  have qinj : Injective Q := by simpa using qi 0 (by constructor <;> norm_num)
  let H (s : ℝ) (v : Plane) := (1-s) • floorPoint (Q v) + s • F v
  have sh : ContDiff ℝ ∞ (uncurry H) :=
    ((contDiff_const.sub contDiff_fst).smul (liftPlane.toContinuousLinearMap.contDiff.comp
      (Q.contDiff.comp contDiff_snd))).add (contDiff_fst.smul (sF.comp contDiff_snd))
  have cz (s : ℝ) : H s 0 = 0 := by
    have z : floorPoint 0 = 0 := liftPlane.map_zero
    simp [H,z,germ.eq_of_nhds.trans hz]
  have endH (v : Plane) : H 1 v = F v := by simp [H]
  have reg (s : ℝ) (hs : s ∈ Icc 0 1) : Injective (fderiv ℝ (xy ∘ H s) 0) := by
    have form : xy ∘ H s = (1-s) • (Q : Plane → Plane) + s • (xy ∘ F) := by
      ext1 v
      change xy ((1-s) • floorPoint (Q v) + s • F v) = (1-s) • Q v + s • xy (F v)
      rw [map_add,map_smul,map_smul,xy_floor]
    have da := (xy.contDiff.comp sF).differentiable (by decide) (0 : Plane)
    rw [form,((Q.hasFDerivAt.const_smul (1-s)).add (da.hasFDerivAt.const_smul s)).fderiv]
    exact qi s hs
  obtain ⟨W,op,w0,charts⟩ := uniform_charts H sh (fun s _ => cz s) reg
  obtain ⟨δ,hδ,sub⟩ := Metric.mem_nhds_iff.mp (inter_mem (op.mem_nhds w0) germ)
  let b := min (δ/2) 1
  refine ⟨⟨Q,qr,qinj,H,sh,fun v => by simp [H],fun s _ => cz s,b,
    lt_min (half_pos hδ) zero_lt_one,min_le_right _ _,ball 0 δ,isOpen_ball,?_,?_,?_⟩⟩
  · intro r hr v hv
    rw [mem_ball,dist_zero_right,norm_smul,Real.norm_of_nonneg hr.1]
    have nv := (norm_le_radius v).trans (mem_disk.mp hv)
    calc r * ‖v‖ ≤ r * 1 := mul_le_mul_of_nonneg_left nv hr.1
      _ < δ := by rw [mul_one]; exact (hr.2.trans (min_le_left _ _)).trans_lt (half_lt_self hδ)
  · intro s hs
    refine ⟨(charts s hs).1.mono (fun v h => (sub h).1),fun v h => (charts s hs).2 v (sub h).1⟩
  · intro v hv
    exact (endH v).trans (sub hv).2

theorem norm_floorPoint (p : Plane) : ‖floorPoint p‖ = radius p := by
  rw [EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_three,radius,floorPoint,BraidClosure.mkR3]

namespace Approach

variable {t : Tube} {u : Plane} (D : Approach t u)

/-- All rims swept before the last contraction in fiber coordinates. -/
def track : Set R3 :=
  (fun p : ℝ × Plane => D.H 0 (p.1 • p.2)) '' (Icc D.b 1 ×ˢ circle1) ∪
    (fun p : ℝ × Plane => D.H p.1 (D.b • p.2)) '' (Icc 0 1 ×ˢ circle1)

theorem track_compact : IsCompact D.track := by
  have sh := D.smooth.continuous
  exact ((isCompact_Icc.prod circle_compact).image (sh.comp (continuous_const.prodMk
    (continuous_fst.smul continuous_snd)))).union
    ((isCompact_Icc.prod circle_compact).image (sh.comp (continuous_fst.prodMk
      ((continuous_const (y := D.b)).smul continuous_snd))))

theorem red_subset : redCircle ⊆ D.track := by
  rintro x ⟨v,hv,rfl⟩
  obtain ⟨w,hw⟩ := LinearMap.surjective_of_injective (f := D.Q.toLinearMap) D.injective_Q v
  apply Or.inl
  refine ⟨(1,w),⟨⟨D.le_one,le_rfl⟩,mem_circle.mpr ?_⟩,?_⟩
  · exact (D.radius_Q w).symm.trans ((congrArg radius hw).trans (mem_circle.mp hv))
  · change D.H 0 ((1:ℝ) • w) = floorPoint v
    rw [one_smul,D.start,show D.Q w = v from hw]

theorem track_location {x : R3} (hx : x ∈ D.track) :
    x ∈ closedBall 0 2 ∧ xy x ≠ 0 := by
  rcases hx with ⟨⟨r,v⟩,⟨hr,hv⟩,rfl⟩ | ⟨⟨s,v⟩,⟨hs,hv⟩,rfl⟩
  · change D.H 0 (r • v) ∈ closedBall 0 2 ∧ xy (D.H 0 (r • v)) ≠ 0
    rw [D.start,mem_closedBall,dist_zero_right,norm_floorPoint,xy_floor,D.radius_Q,radius_smul,
      abs_of_pos (D.pos.trans_le hr.1),mem_circle.mp hv,mul_one]
    refine ⟨hr.2.trans (by norm_num),fun h => ?_⟩
    have z : r • v = 0 := D.injective_Q (h.trans D.Q.map_zero.symm)
    have vz := (smul_eq_zero.mp z).resolve_left (D.pos.trans_le hr.1).ne'
    simpa [vz,radius_zero] using mem_circle.mp hv
  · have Vb := D.contains D.b ⟨D.pos.le,le_rfl⟩ (show v ∈ disk2 from hv.le)
    have V0 : (0 : Plane) ∈ D.V := by
      simpa using D.contains 0 ⟨le_rfl,D.pos.le⟩ (show (0:Plane) ∈ disk2 by norm_num [disk2])
    refine ⟨((D.charts s hs).2 _ Vb).2,fun he => ?_⟩
    have eq : (xy ∘ D.H s) (D.b • v) = (xy ∘ D.H s) 0 := by
      simpa only [comp_apply,D.center s hs,map_zero] using he
    have vz : v = 0 := (smul_eq_zero.mp ((D.charts s hs).1 Vb V0 eq)).resolve_left D.pos.ne'
    simpa [vz,radius_zero] using mem_circle.mp hv

end Approach
end
end Submission.Obl.Piccirillo__placeDrillOnMeridianFiber
