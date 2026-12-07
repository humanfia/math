-- Adapted from o050/x0157, 575c718, StationaryConeChart.lean.
import Submission.Obl.Surgery__stationaryMeridianMoment.Area.StaticRectangleArea
import Mathlib.MeasureTheory.Function.Jacobian

/-! # Upper cone coordinates on the drilled stationary page

The parameter order is height, inward radius, real slope, imaginary slope.
The physical order is the three Cartesian coordinates followed by height. -/

namespace Submission.Obl.Surgery__stationaryMeridianMoment.Area.StationaryConeChart
open Submission.Lib.SurgeryVertex
open StaticVertexFields GreenRectangle Set Function Filter Topology Metric MeasureTheory
open scoped ContDiff unitInterval
noncomputable section

abbrev X := Local 4

def proj (i : Fin 4) : X →L[ℝ] ℝ := ContinuousLinearMap.proj i

def slopeL : X →L[ℝ] ℂ :=
  Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp ((proj 2).prod (proj 3))

def qt (x : X) : Q := (x 0,x 1)

def amp (w : ℂ) : ℝ := ‖StaticRayCone.rise w‖⁻¹

theorem amp_pos (w : ℂ) : 0 < amp w := inv_pos.mpr (norm_pos_iff.mpr (StaticRayCone.rise_ne w))

theorem amp_smooth : ContDiff ℝ ∞ amp := by
  have hr : ContDiff ℝ ∞ StaticRayCone.rise :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℂ ℝ).symm.contDiff.comp (contDiff_id.prodMk contDiff_const)
  exact contDiff_iff_contDiffAt.mpr fun w ↦
    (hr.contDiffAt.norm ℝ (StaticRayCone.rise_ne w)).inv (norm_ne_zero_iff.mpr (StaticRayCone.rise_ne w))

variable (S : Stationary)

def radius (t : ℝ) := (1-t)*S.push.R + t*(S.push.r/2)

def altitude (x : X) := radius S (x 1) * amp (slopeL x)

def chart (x : X) : X :=
  ![altitude S x * x 2, altitude S x * x 3, altitude S x, x 0]

theorem smooth_radius : ContDiff ℝ ∞ (radius S) := by unfold radius; fun_prop

theorem smooth_altitude : ContDiff ℝ ∞ (altitude S) :=
  ((smooth_radius S).comp (proj 1).contDiff).mul (amp_smooth.comp slopeL.contDiff)

theorem smooth_chart : ContDiff ℝ ∞ (chart S) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact (smooth_altitude S).mul (proj 2).contDiff
  · exact (smooth_altitude S).mul (proj 3).contDiff
  · exact smooth_altitude S
  · exact (proj 0).contDiff

theorem chart_page (x : X) :
    pagePoint (chart S x) = rayPoint S (slopeL x) (qt x) := by
  apply Prod.ext
  · rfl
  · apply (WithLp.ext_iff 2).mpr
    apply Prod.ext
    · change (⟨altitude S x * x 2,altitude S x * x 3⟩ : ℂ) =
        radius S (x 1) • (amp (slopeL x) • slopeL x)
      rw [smul_smul]
      apply Complex.ext
      · rw [Complex.smul_re,smul_eq_mul]; rfl
      · rw [Complex.smul_im,smul_eq_mul]; rfl
    · change radius S (x 1) * amp (slopeL x) = radius S (x 1) * (amp (slopeL x) * 1)
      ring

def cap : Set ℂ := {w | S.push.R * ‖w‖ ≤ 1/4}
def domain : Set X := {x | qt x ∈ box ∧ slopeL x ∈ cap S}
def physical : Set X := pagePoint ⁻¹' body false S.push.r S.push.R

theorem cap_closed : IsClosed (cap S) :=
  isClosed_le (continuous_const.mul continuous_norm) continuous_const

theorem cap_compact : IsCompact (cap S) := by
  have h : 0 < S.push.R := by linarith [S.push.room,S.push.positive]
  have he : cap S = closedBall 0 ((1/4)/S.push.R) := by
    ext w
    change S.push.R * ‖w‖ ≤ 1/4 ↔ w ∈ closedBall 0 _
    rw [mem_closedBall_zero_iff,le_div_iff₀ h,mul_comm]
  rw [he]; exact isCompact_closedBall _ _

theorem domain_closed : IsClosed (domain S) :=
  ((isClosed_Icc.preimage ((proj 0).continuous.prodMk (proj 1).continuous))).inter
    ((cap_closed S).preimage slopeL.continuous)

theorem domain_height {x : X} (hx : x ∈ domain S) : x 0 ∈ Icc (0:ℝ) 1 := ⟨hx.1.1.1,hx.1.2.1⟩
theorem domain_radial {x : X} (hx : x ∈ domain S) : x 1 ∈ Icc (0:ℝ) 1 := ⟨hx.1.1.2,hx.1.2.2⟩

theorem radius_mem {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    radius S t ∈ Icc (S.push.r/2) S.push.R :=
  StaticRayCone.rad_bounds (model S.push) ⟨t,ht⟩

theorem radius_pos {x : X} (h : x ∈ domain S) : 0 < radius S (x 1) :=
  (half_pos S.push.positive).trans_le (radius_mem S (domain_radial S h)).1

theorem altitude_pos {x : X} (h : x ∈ domain S) : 0 < altitude S x :=
  mul_pos (radius_pos S h) (amp_pos _)

theorem chart_mem {x : X} (h : x ∈ domain S) : chart S x ∈ physical S := by
  change pagePoint (chart S x) ∈ body false S.push.r S.push.R
  rw [chart_page]
  exact rayPoint_mem S ⟨slopeL x,h.2⟩ (⟨x 0,domain_height S h⟩,⟨x 1,domain_radial S h⟩)

def slopeOf (p : Page) : ℂ := p.2.snd⁻¹ • p.2.fst

theorem slope_chart {x : X} (h : x ∈ domain S) : slopeOf (pagePoint (chart S x)) = slopeL x := by
  have he : (pagePoint (chart S x)).2.fst = altitude S x • slopeL x := by
    apply Complex.ext
    · rw [Complex.smul_re,smul_eq_mul]; rfl
    · rw [Complex.smul_im,smul_eq_mul]; rfl
  unfold slopeOf
  rw [he,smul_smul]
  change ((altitude S x)⁻¹ * altitude S x) • slopeL x = _
  rw [inv_mul_cancel₀ (altitude_pos S h).ne',one_smul]

theorem norm_chart {x : X} (h : x ∈ domain S) :
    ‖(pagePoint (chart S x)).2‖ = radius S (x 1) := by
  rw [chart_page]
  exact StaticRayCone.norm_point (model S.push) (slopeL x) ⟨x 1,domain_radial S h⟩

theorem chart_inj : InjOn (chart S) (domain S) := by
  intro x hx y hy h
  have hs := (slope_chart S hx).symm.trans ((congrArg (slopeOf ∘ pagePoint) h).trans (slope_chart S hy))
  have hr := (norm_chart S hx).symm.trans
    ((congrArg (fun u ↦ ‖(pagePoint u).2‖) h).trans (norm_chart S hy))
  have ht : x 1 = y 1 := by
    unfold radius at hr
    have hd : S.push.r / 2 - S.push.R ≠ 0 := by linarith [S.push.room,S.push.positive]
    apply (mul_right_cancel₀ hd)
    linarith only [hr]
  funext i
  fin_cases i
  · exact congrFun h 3
  · exact ht
  · exact congrArg Complex.re hs
  · exact congrArg Complex.im hs

private theorem radius_inverse (r : ℝ) :
    radius S ((S.push.R-r)/(S.push.R-S.push.r/2)) = r := by
  have hn : S.push.R-S.push.r/2 ≠ 0 := by linarith [S.push.room,S.push.positive]
  have h (A B : ℝ) (hAB : A-B ≠ 0) : (1-(A-r)/(A-B))*A + ((A-r)/(A-B))*B = r := by
    field_simp; ring
  exact h _ _ hn

theorem chart_image :
    chart S '' domain S =
      {x ∈ physical S | 0 < (pagePoint x).2.snd ∧ slopeOf (pagePoint x) ∈ cap S} := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨chart_mem S hx,altitude_pos S hx,(slope_chart S hx).symm ▸ hx.2⟩
  · rintro ⟨hy,hz,hw⟩
    let p := pagePoint y
    let w := slopeOf p
    let t := (S.push.R-‖p.2‖)/(S.push.R-S.push.r/2)
    let x : X := ![p.1,t,w.re,w.im]
    have hd : 0 < S.push.R-S.push.r/2 := by linarith [S.push.room,S.push.positive]
    have hD := (region_iff S p).mp hy
    have ht : t ∈ Icc (0:ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr hD.2.1) hd.le,
        (div_le_one hd).mpr (sub_le_sub_left hD.2.2.2.2 _)⟩
    have hs : slopeL x = w := by apply Complex.ext <;> rfl
    have hx : x ∈ domain S :=
      ⟨⟨⟨hD.1.1,ht.1⟩,⟨hD.1.2,ht.2⟩⟩,hs.symm ▸ hw⟩
    have hv : p.2.snd • StaticRayCone.rise w = p.2 := by
      apply (WithLp.ext_iff 2).mpr
      apply Prod.ext
      · change p.2.snd • (p.2.snd⁻¹ • p.2.fst) = p.2.fst
        rw [smul_smul,mul_inv_cancel₀ hz.ne',one_smul]
      · change p.2.snd * 1 = p.2.snd
        exact mul_one _
    have ha : altitude S x = p.2.snd := by
      change radius S t * amp (slopeL x) = _
      rw [hs,radius_inverse,← hv, norm_smul,Real.norm_eq_abs,abs_of_pos hz]
      change p.2.snd * ‖StaticRayCone.rise w‖ * ‖StaticRayCone.rise w‖⁻¹ = _
      rw [mul_assoc,mul_inv_cancel₀ (norm_ne_zero_iff.mpr (StaticRayCone.rise_ne w)),mul_one,hv]
    refine ⟨x,hx,?_⟩
    have he : p.2.snd • w = p.2.fst := congrArg WithLp.fst hv
    funext j
    fin_cases j
    · change altitude S x * w.re = y 0
      rw [ha]; exact (Complex.smul_re _ _).symm.trans (congrArg Complex.re he)
    · change altitude S x * w.im = y 1
      rw [ha]; exact (Complex.smul_im _ _).symm.trans (congrArg Complex.im he)
    · exact ha
    · rfl

private abbrev basis := Pi.basisFun ℝ (Fin 4)

private theorem alt_derivative (x : X) :
    fderiv ℝ (altitude S) x (basis 1) = (S.push.r/2 - S.push.R) * amp (slopeL x) := by
  let k := S.push.r/2 - S.push.R
  have hr : HasFDerivAt (fun y : X ↦ radius S (y 1)) (k • proj 1) x := by
    convert (((proj 1).hasFDerivAt (x := x)).const_smul (c := k)).const_add S.push.R using 1
    funext y
    change (1-y 1)*S.push.R + y 1*(S.push.r/2) = S.push.R + k*(y 1)
    dsimp [k]; ring
  have ha := (amp_smooth.differentiable (by simp) (slopeL x)).hasFDerivAt.comp x slopeL.hasFDerivAt
  have hs : slopeL (basis 1) = 0 := by apply Complex.ext <;> norm_num [slopeL,proj,Pi.basisFun_apply,Pi.single_apply,Complex.equivRealProdCLM_symm_apply]
  change fderiv ℝ ((fun y ↦ radius S (y 1)) * (amp ∘ slopeL)) x (basis 1) = _
  rw [(hr.mul ha).fderiv]
  have hp : proj 1 (basis 1) = 1 := by simp [proj,Pi.basisFun_apply]
  simp only [add_apply,smul_apply,
    ContinuousLinearMap.comp_apply,hs,map_zero,smul_eq_mul,hp,mul_one,comp_apply]
  dsimp [k]; ring

private theorem matrix_det (a u v : ℝ) (D : Fin 4 → ℝ) :
    Matrix.det (!![u*D 0,u*D 1,a+u*D 2,u*D 3;
       v*D 0,v*D 1,v*D 2,a+v*D 3;
       D 0,D 1,D 2,D 3; 1,0,0,0] : Matrix (Fin 4) (Fin 4) ℝ) = -(D 1) * a^2 := by
  rw [Matrix.det_succ_row _ 3,Fin.sum_univ_four]
  norm_num [Matrix.of_apply,Matrix.det_fin_three,Matrix.submatrix_apply,Fin.succAbove,
    Fin.castSucc,Fin.succ]
  ring

theorem det_chart (x : X) : (fderiv ℝ (chart S) x).det =
    (S.push.R-S.push.r/2) * amp (slopeL x) * (altitude S x)^2 := by
  let L := fderiv ℝ (altitude S) x
  let a := altitude S x
  let D : Fin 4 → ℝ := fun j ↦ L (basis j)
  let rows : Fin 4 → X →L[ℝ] ℝ := ![a • proj 2 + x 2 • L,a • proj 3 + x 3 • L,L,proj 0]
  have ha := (smooth_altitude S).differentiable (by simp) x
  have h : HasFDerivAt (chart S) (ContinuousLinearMap.pi rows) x := by
    apply hasFDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact ha.hasFDerivAt.mul (proj 2).hasFDerivAt
    · exact ha.hasFDerivAt.mul (proj 3).hasFDerivAt
    · exact ha.hasFDerivAt
    · exact (proj 0).hasFDerivAt
  have hm : LinearMap.toMatrix basis basis (ContinuousLinearMap.pi rows).toLinearMap =
      !![x 2*D 0,x 2*D 1,a+x 2*D 2,x 2*D 3;
         x 3*D 0,x 3*D 1,x 3*D 2,a+x 3*D 3;
         D 0,D 1,D 2,D 3; 1,0,0,0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rows,proj,D,basis,Pi.basisFun_apply]
  rw [h.fderiv]
  change LinearMap.det (ContinuousLinearMap.pi rows).toLinearMap = _
  rw [← LinearMap.det_toMatrix basis,hm,matrix_det]
  change -(fderiv ℝ (altitude S) x (basis 1)) * a^2 = _
  rw [alt_derivative]
  dsimp [a]; ring

theorem det_pos {x : X} (hx : x ∈ domain S) : 0 < (fderiv ℝ (chart S) x).det := by
  rw [det_chart]
  exact mul_pos (mul_pos (by linarith [S.push.positive,S.push.room]) (amp_pos _))
    (sq_pos_of_pos (altitude_pos S hx))


end
end Submission.Obl.Surgery__stationaryMeridianMoment.Area.StationaryConeChart
