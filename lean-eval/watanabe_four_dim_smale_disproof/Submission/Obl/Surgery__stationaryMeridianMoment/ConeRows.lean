import Submission.Obl.Surgery__stationaryMeridianMoment.ConeSphere

/-! # Factorization into the two physical tunnel rows and the cap area -/

namespace Submission.Obl.Surgery__stationaryMeridianMoment.ConeRows
open Submission.Lib.SurgeryVertex
open Area Area.StationaryConeChart Area.StaticVertexFields Area.GreenRectangle
open ConeMeasure Set Function Filter Topology
open scoped ContDiff
noncomputable section

private abbrev frame := Pi.basisFun ℝ (Fin 4)
private abbrev Row := X →L[ℝ] ℝ

private theorem rowDet_linear (rows : Fin 4 → Row) :
    rowDet rows = (ContinuousLinearMap.pi rows).det := by
  change _ = LinearMap.det (ContinuousLinearMap.pi rows).toLinearMap
  rw [← LinearMap.det_toMatrix frame]
  apply congrArg Matrix.det
  ext i j
  simp [frame]

private theorem rowDet_comp (rows : Fin 4 → Row) (L : X →L[ℝ] X) :
    rowDet (fun i ↦ (rows i).comp L) = L.det * rowDet rows := by
  rw [rowDet_linear,rowDet_linear]
  change LinearMap.det ((ContinuousLinearMap.pi rows).toLinearMap ∘ₗ L.toLinearMap) = _
  rw [LinearMap.det_comp]
  exact mul_comm _ _

private theorem block (a b c d : Row) (hc₀ : c (frame 0) = 0) (hc₁ : c (frame 1) = 0)
    (hd₀ : d (frame 0) = 0) (hd₁ : d (frame 1) = 0) :
    rowDet ![a,b,c,d] = (a (frame 0)*b (frame 1)-a (frame 1)*b (frame 0)) *
      (c (frame 2)*d (frame 3)-c (frame 3)*d (frame 2)) := by
  simp only [frame,Pi.basisFun_apply] at hc₀ hc₁ hd₀ hd₁
  unfold rowDet
  rw [Matrix.det_succ_row _ 2,Fin.sum_univ_four]
  norm_num [Matrix.of_apply,Matrix.det_fin_three,Matrix.submatrix_apply,Fin.succAbove,
    Fin.castSucc,Fin.succ,frame,hc₀,hc₁,hd₀,hd₁]
  ring

private def axial : Q →L[ℝ] X := ContinuousLinearMap.pi
  ![ContinuousLinearMap.fst ℝ ℝ ℝ,ContinuousLinearMap.snd ℝ ℝ ℝ,0,0]

private theorem insert_der (w : ℂ) (q : Q) : HasFDerivAt (insert w) axial q := by
  apply hasFDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  · exact (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  · exact hasFDerivAt_const _ _
  · exact hasFDerivAt_const _ _

private theorem axial_x : axial dx = frame 0 := by
  funext i; fin_cases i <;> simp [axial,dx,Pi.basisFun_apply]
private theorem axial_y : axial dy = frame 1 := by
  funext i; fin_cases i <;> simp [axial,dy,Pi.basisFun_apply]

private theorem slope_frame (j : Fin 4) : slopeL (frame j) = ![(0:ℂ),0,1,Complex.I] j := by
  fin_cases j <;> apply Complex.ext <;> simp [slopeL,proj,Pi.basisFun_apply,
    Complex.equivRealProdCLM_symm_apply]

private theorem slice_row {u : X → Plane} {w : ℂ} {q : Q} {f : Q → ℂ}
    (hu : DifferentiableAt ℝ u (insert w q)) (h : u ∘ insert w = fun y ↦ circle (f y)) :
    (pullCircle u (insert w q)).comp axial = MeridianRectangle.angular f q := by
  have he : u (insert w q) = circle (f q) := congrFun h q
  rw [pullCircle,MeridianRectangle.angular,← h,fderiv_comp q hu (insert_der w q).differentiableAt,
    (insert_der w q).fderiv,he]
  rfl

variable (S : Stationary) (F : S.Flags)

private theorem change_rows {x : X} (hx : x ∈ domain S) :
    (fderiv ℝ (chart S) x).det * End.density S F (chart S x) =
      rowDet ![pullCircle (End.a S F ∘ chart S) x,pullCircle (End.b S F ∘ chart S) x,
        pullSphere (End.v S ∘ chart S) x 0,pullSphere (End.v S ∘ chart S) x 1] := by
  obtain ⟨ha,hb,hv⟩ := End.regular S F (chart_mem S hx)
  have hg := (smooth_chart S).differentiable (by simp) x
  unfold End.density
  rw [← rowDet_comp]
  apply congrArg rowDet
  funext i
  fin_cases i
  · simp [pullCircle,fderiv_comp x (ha.differentiableAt (by simp)) hg,ContinuousLinearMap.comp_assoc]
  · simp [pullCircle,fderiv_comp x (hb.differentiableAt (by simp)) hg,ContinuousLinearMap.comp_assoc]
  · simp [pullSphere,fderiv_comp x (hv.differentiableAt (by simp)) hg,ContinuousLinearMap.comp_assoc]
  · simp [pullSphere,fderiv_comp x (hv.differentiableAt (by simp)) hg,ContinuousLinearMap.comp_assoc]

theorem density {w : ℂ} (hw : w ∈ cap S) {q : Q} (hq : q ∈ box) :
    (fderiv ℝ (chart S) (insert w q)).det * End.density S F (chart S (insert w q)) =
      -MeridianRectangle.density (StaticRectangleArea.fields S F w) q * weight S w := by
  let x := insert w q
  have hx : x ∈ domain S := (insert_mem S (z := (w,q))).mpr ⟨hw,hq⟩
  let f := StaticRectangleArea.fields S F w
  let a := pullCircle (End.a S F ∘ chart S) x
  let b := pullCircle (End.b S F ∘ chart S) x
  let c := pullSphere (End.v S ∘ chart S) x
  obtain ⟨ha,hb,_⟩ := End.regular S F (chart_mem S hx)
  have hg := (smooth_chart S).differentiable (by simp) x
  have hA : a.comp axial = MeridianRectangle.angular (fun y ↦ (f y).2) q := by
    apply slice_row ((ha.differentiableAt (by simp)).comp x hg)
    funext y
    change circle (tunnels S F (pagePoint (chart S (insert w y)))).2 = _
    rw [chart_page, slope_insert]; rfl
  have hB : b.comp axial = MeridianRectangle.angular (fun y ↦ (f y).1) q := by
    apply slice_row ((hb.differentiableAt (by simp)).comp x hg)
    funext y
    change circle (tunnels S F (pagePoint (chart S (insert w y)))).1 = _
    rw [chart_page, slope_insert]; rfl
  have hs (i : Fin 2) (j : Fin 4) :
      c i (frame j) = ConeSphere.row S w i (![(0:ℂ),0,1,Complex.I] j) := by
    change pullSphere (End.v S ∘ chart S) x i _ = _
    rw [ConeSphere.chart_row S hx,ContinuousLinearMap.comp_apply,slope_frame,
      show slopeL x = w from slope_insert w q]
  have zero₀ (i : Fin 2) : c i (frame 0) = 0 := (hs i 0).trans (map_zero _)
  have zero₁ (i : Fin 2) : c i (frame 1) = 0 := (hs i 1).trans (map_zero _)
  rw [change_rows S F hx]
  change rowDet ![a,b,c 0,c 1] = _
  rw [block _ _ _ _ (zero₀ 0) (zero₁ 0) (zero₀ 1) (zero₁ 1),
    hs 0 2,hs 1 3,hs 0 3,hs 1 2]
  change _ * (ConeSphere.row S w 0 1 * ConeSphere.row S w 1 Complex.I -
    ConeSphere.row S w 0 Complex.I * ConeSphere.row S w 1 1) = _
  rw [ConeSphere.minor]
  apply congrArg (fun r : ℝ ↦ r * weight S w)
  rw [← axial_x, ← axial_y]
  change a.comp axial dx * b.comp axial dy - a.comp axial dy * b.comp axial dx = _
  rw [hA,hB]
  change _ = -MeridianRectangle.density f q
  unfold MeridianRectangle.density
  ring

end
end Submission.Obl.Surgery__stationaryMeridianMoment.ConeRows
