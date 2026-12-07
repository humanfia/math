import Submission.Obl.Piccirillo__realizeTorusWindingPL.Model

/-! The boundary marking of the polygon sweep and its radial comparison. -/

noncomputable section
namespace Submission.Obl.Piccirillo__realizeTorusWindingPL

open Set Metric Function LeanEval.KnotTheory
open Submission.Lib.PolyhedralTorus Submission.Lib.SolidTorusSlopes
open Submission.Lib.PolygonProductTube
open Submission.Obl.Piccirillo__productTubeOfEdgeCircle.TubeModel

private def chartArgument : Square × Disk ≃ₜ Submission.Lib.SquareTubeGeometry.productDisk 1 where
  toFun p := ⟨(p.1,p.2.val),trivial,p.2.property⟩
  invFun p := (p.val.1,⟨p.val.2,p.property.2⟩)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

open Submission.Lib.SquareTubeGeometry in
def radialChart : Submission.Lib.SolidTorusSlopes.Square × Disk ≃ₜ tube :=
  chartArgument.trans (squareChart.homeomorphOfImageSubsetSource
    (productDisk_source (by norm_num : (1:ℝ) < 2)) (squareChart_image_disk (by norm_num)))

def changeChart := model.trans radialChart.symm

theorem changeChart_snd (p : ProductTube) : (changeChart p).2 = p.2 := by
  apply Subtype.ext
  exact transverse_modelPoint p

theorem changeChart_symm_snd (p : Square × Disk) : (changeChart.symm p).2 = p.2 := by
  rw [← changeChart_snd,changeChart.apply_symm_apply]

/-- Angular identification on one fixed transverse coordinate. -/
def sideParam (v : Disk) : Angle ≃ₜ Square where
  toFun a := (changeChart (a,v)).1
  invFun a := (changeChart.symm (a,v)).1
  left_inv a := by
    have he : ((changeChart (a,v)).1,v) = changeChart (a,v) :=
      Prod.ext rfl (changeChart_snd (a,v)).symm
    dsimp only
    rw [he,changeChart.symm_apply_apply]
  right_inv a := by
    have he : ((changeChart.symm (a,v)).1,v) = changeChart.symm (a,v) :=
      Prod.ext rfl (changeChart_symm_snd (a,v)).symm
    dsimp only
    rw [he,changeChart.apply_symm_apply]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem sideParam_spec (s : Angle) (v : Disk) :
    radialChart (sideParam v s,v) = model (s,v) := by
  have he : (sideParam v s,v) = changeChart (s,v) := Prod.ext rfl (changeChart_snd (s,v)).symm
  rw [he]; exact radialChart.apply_symm_apply _

def perimeter : Angle ≃ₜ Square := sideParam diskZero

/-- Coordinates on the four oriented sides, including their scaled versions. -/
def side {T : Type*} [Neg T] (i : Fin 4) (r y : T) : T × T :=
  ![(r,y),(y,-r),(-r,-y),(-y,r)] i

theorem perimeter_quarter {s : ℝ} (i : Fin 4) (hs : 4*s-i ∈ Icc (0 : ℝ) 1) :
    (perimeter (s : Angle)).val = side i 1 (1-2*(4*s-i)) := by
  have he := congrArg Subtype.val (sideParam_spec (s:Angle) diskZero)
  change WithLp.toLp 2 ![(2 + 0) * (perimeter (s:Angle)).val.1,(2 + 0) * (perimeter (s:Angle)).val.2,0] =
    modelPoint ((s:Angle),diskZero) at he
  rw [model_sector s i hs] at he
  have hb := bend_zero_width width (4*s-i) (by positivity [hs.1])
  have h₀ := congrArg (fun x : R3 => x 0) he
  have h₁ := congrArg (fun x : R3 => x 1) he
  fin_cases i <;> apply Prod.ext <;>
    simp [radius,level,lateral,scaledFiber,diskZero,turn,side,xyz,BraidClosure.mkR3] at h₀ h₁ ⊢ <;>
    simp at hb <;> linarith

def polarPoint (r : unitInterval) (a : Angle) : Disk :=
  ⟨(r:ℝ) • (perimeter a).val, mem_closedBall_zero_iff.mpr (by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg r.2.1,
      mem_sphere_zero_iff_norm.mp (perimeter a).2, mul_one]
    exact r.2.2)⟩

theorem polar_norm (r : unitInterval) (a : Angle) : ‖(polarPoint r a).val‖ = (r:ℝ) := by
  change ‖(r:ℝ) • _‖ = _
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg r.2.1,
    mem_sphere_zero_iff_norm.mp (perimeter a).2,mul_one]

theorem polar_continuous : Continuous (fun p : unitInterval × Angle => polarPoint p.1 p.2) := by
  unfold polarPoint; fun_prop

def reparam : Angle ≃ₜ Angle := perimeter.trans squareParam.symm

/-- Change from the two polygonal angles to the prescribed radial marking. -/
def marking : Torus ≃ₜ Torus where
  toFun z := (squareParam.symm (sideParam (polarPoint 1 z.2) z.1),reparam z.2)
  invFun z := ((sideParam (polarPoint 1 (reparam.symm z.2))).symm (squareParam z.1),reparam.symm z.2)
  left_inv z := by simp
  right_inv z := by simp
  continuous_toFun := by
    change Continuous (fun z : Torus =>
      (squareParam.symm (changeChart (z.1,polarPoint 1 z.2)).1,reparam z.2))
    exact (squareParam.symm.continuous.comp (changeChart.continuous.comp
      (continuous_fst.prodMk (polar_continuous.comp (continuous_const.prodMk continuous_snd)))).fst).prodMk
      (reparam.continuous.comp continuous_snd)
  continuous_invFun := by
    change Continuous (fun z : Torus =>
      ((changeChart.symm (squareParam z.1,polarPoint 1 (reparam.symm z.2))).1,reparam.symm z.2))
    exact (changeChart.symm.continuous.comp ((squareParam.continuous.comp continuous_fst).prodMk
      (polar_continuous.comp (continuous_const.prodMk (reparam.symm.continuous.comp continuous_snd))))).fst.prodMk
      (reparam.symm.continuous.comp continuous_snd)

theorem marking_spec (z : Torus) : boundaryPoint (marking z) = model (z.1,polarPoint 1 z.2) := by
  let rim (w : Square) : Disk := ⟨w.val,sphere_subset_closedBall w.property⟩
  have point (a : Torus) : boundaryPoint a = radialChart (squareParam a.1,rim (squareParam a.2)) := rfl
  rw [point,← sideParam_spec]
  apply congrArg radialChart
  refine Prod.ext (squareParam.apply_symm_apply _) (Subtype.ext ?_)
  change (squareParam (squareParam.symm (perimeter z.2))).val = (1:ℝ) • (perimeter z.2).val
  rw [squareParam.apply_symm_apply,one_smul]

/-- Moving the transverse coordinate to zero compares both angles with
the same reparametrization of the circle. -/
theorem marking_homotopic :
    (marking : C(Torus,Torus)).Homotopic (reparam.prodCongr reparam : C(Torus,Torus)) := by
  apply ContinuousMap.Homotopic.symm
  refine ⟨{ toFun := fun p => (squareParam.symm (sideParam (polarPoint p.1 p.2.2) p.2.1),reparam p.2.2)
            continuous_toFun := ?_,map_zero_left := ?_,map_one_left := ?_ }⟩
  · change Continuous (fun p : unitInterval × Torus =>
      (squareParam.symm (changeChart (p.2.1,polarPoint p.1 p.2.2)).1,reparam p.2.2))
    exact (squareParam.symm.continuous.comp (changeChart.continuous.comp
      (continuous_snd.fst.prodMk (polar_continuous.comp (continuous_fst.prodMk continuous_snd.snd)))).fst).prodMk
      (reparam.continuous.comp continuous_snd.snd)
  · intro z
    have he : polarPoint 0 z.2 = diskZero := Subtype.ext (by simp [polarPoint,diskZero])
    rw [he]; rfl
  · intro z; rfl

end Submission.Obl.Piccirillo__realizeTorusWindingPL
