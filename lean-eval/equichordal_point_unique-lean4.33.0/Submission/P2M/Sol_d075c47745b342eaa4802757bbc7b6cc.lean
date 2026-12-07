import Submission.P2M.Context_224f892a7e604091afe16837af4b2061
import Submission.Definitions.Def_Geometry_Equichordal_CircleArcCharts
import Submission.Theorems.Thm_Geometry_Equichordal_frontierEquiv_of_radialExit
import Submission.Theorems.Thm_Geometry_Equichordal_ray_inter_frontier_unique
import Submission.Theorems.Thm_Geometry_Equichordal_witness_eq_radial_exit
import Submission.Definitions.Def_Geometry_Equichordal_GeneralizedConfig
import Mathlib.Tactic
                                                           
                                                                    
                                                                  
                                                               
                                                             
                     

namespace Geometry.Equichordal
open LeanEval.Geometry.Equichordal Topology Filter Metric Set

private abbrev xCoord (p : Plane) : ℝ := p 0
private abbrev yCoord (p : Plane) : ℝ := p 1

private structure ArcInput where
  K : Set Plane
  compact_K : IsCompact K
  convex_K : Convex ℝ K
  center : ℝ
  interior_center : axisPoint center ∈ interior K
  p : frontier K
  q : frontier K
  left_of_center : p.1 0 < center
  center_lt_right : center < q.1 0
  axial : ∀ x : frontier K, x.1 1 = 0 ↔ x = p ∨ x = q

private noncomputable def planeSphereCircleHomeomorph :
    sphere (0 : Plane) 1 ≃ₜ Circle where
  toFun u := ⟨planeComplexIso u.1, by
    change planeComplexIso u.1 ∈ sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, planeComplexIso.norm_map]
    exact mem_sphere_zero_iff_norm.mp u.2⟩
  invFun z := ⟨planeComplexIso.symm z.1, by
    rw [mem_sphere_zero_iff_norm, planeComplexIso.symm.norm_map]
    exact Circle.norm_coe z⟩
  left_inv u := by
    apply Subtype.ext
    exact planeComplexIso.symm_apply_apply u.1
  right_inv z := by
    apply Circle.ext
    exact planeComplexIso.apply_symm_apply z.1
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact planeComplexIso.continuous.comp continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact planeComplexIso.symm.continuous.comp continuous_subtype_val

private def circleUpperArc : Set Circle := {z | 0 < z.1.im}

private def circleLowerArc : Set Circle := {z | z.1.im < 0}

private noncomputable def positiveAngleCircleHomeomorph :
    Set.Ioo (0 : ℝ) Real.pi ≃ₜ circleUpperArc where
  toFun t := ⟨Circle.exp t.1, by
    change 0 < (Circle.exp t.1 : ℂ).im
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
    exact Real.sin_pos_of_pos_of_lt_pi t.2.1 t.2.2⟩
  invFun z := ⟨Complex.arg z.1, by
    constructor
    · have hnonneg := Complex.arg_nonneg_iff.mpr z.2.le
      have hne : Complex.arg z.1 ≠ 0 := by
        intro h
        exact z.2.ne' (Complex.arg_eq_zero_iff.mp h).2
      exact lt_of_le_of_ne hnonneg hne.symm
    · exact Complex.arg_lt_pi_iff.mpr (Or.inr z.2.ne')⟩
  left_inv t := by
    apply Subtype.ext
    exact Circle.arg_exp (by linarith [t.2.1, Real.pi_pos]) t.2.2.le
  right_inv z := by
    apply Subtype.ext
    exact Circle.exp_arg z.1
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact Circle.exp.continuous.comp continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    rw [continuous_iff_continuousAt]
    intro z
    have hcoe : Continuous (fun w : circleUpperArc ↦ (w.1.1 : ℂ)) :=
      continuous_subtype_val.comp continuous_subtype_val
    exact (Complex.continuousAt_arg (Or.inr z.2.ne')).comp
      hcoe.continuousAt

private noncomputable def negativeAngleCircleHomeomorph :
    Set.Ioo (-Real.pi) (0 : ℝ) ≃ₜ circleLowerArc where
  toFun t := ⟨Circle.exp t.1, by
    change (Circle.exp t.1 : ℂ).im < 0
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
    exact Real.sin_neg_of_neg_of_neg_pi_lt t.2.2 t.2.1⟩
  invFun z := ⟨Complex.arg z.1, by
    exact ⟨Complex.neg_pi_lt_arg z.1, Complex.arg_neg_iff.mpr z.2⟩⟩
  left_inv t := by
    apply Subtype.ext
    exact Circle.arg_exp t.2.1 (by linarith [t.2.2, Real.pi_pos])
  right_inv z := by
    apply Subtype.ext
    exact Circle.exp_arg z.1
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact Circle.exp.continuous.comp continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    rw [continuous_iff_continuousAt]
    intro z
    have hcoe : Continuous (fun w : circleLowerArc ↦ (w.1.1 : ℂ)) :=
      continuous_subtype_val.comp continuous_subtype_val
    exact (Complex.continuousAt_arg (Or.inr z.2.ne)).comp
      hcoe.continuousAt

private noncomputable def unitToUpperCircleArc :
    Set.Ioo (0 : ℝ) 1 ≃ₜ circleUpperArc :=
  ({
    toFun := fun t ↦ ⟨Real.pi * (1 - t.1), by
      constructor
      · exact mul_pos Real.pi_pos (sub_pos.mpr t.2.2)
      · nlinarith [Real.pi_pos, t.2.1]⟩
    invFun := fun θ ↦ ⟨1 - θ.1 / Real.pi, by
      constructor
      · exact sub_pos.mpr (div_lt_one Real.pi_pos |>.mpr θ.2.2)
      · have := div_pos θ.2.1 Real.pi_pos
        linarith⟩
    left_inv := fun t ↦ by
      apply Subtype.ext
      field_simp [Real.pi_ne_zero]
      ring
    right_inv := fun θ ↦ by
      apply Subtype.ext
      field_simp [Real.pi_ne_zero]
      ring
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop } :
      Set.Ioo (0 : ℝ) 1 ≃ₜ Set.Ioo (0 : ℝ) Real.pi).trans
    positiveAngleCircleHomeomorph

private noncomputable def unitToLowerCircleArc :
    Set.Ioo (0 : ℝ) 1 ≃ₜ circleLowerArc :=
  ({
    toFun := fun t ↦ ⟨-Real.pi + Real.pi * t.1, by
      constructor
      · nlinarith [Real.pi_pos, t.2.1]
      · nlinarith [Real.pi_pos, t.2.2]⟩
    invFun := fun θ ↦ ⟨(θ.1 + Real.pi) / Real.pi, by
      constructor
      · exact div_pos (by linarith [θ.2.1]) Real.pi_pos
      · exact (div_lt_one Real.pi_pos).mpr (by linarith [θ.2.2])⟩
    left_inv := fun t ↦ by
      apply Subtype.ext
      field_simp [Real.pi_ne_zero]
      ring
    right_inv := fun θ ↦ by
      apply Subtype.ext
      field_simp [Real.pi_ne_zero]
      ring
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop } :
      Set.Ioo (0 : ℝ) 1 ≃ₜ Set.Ioo (-Real.pi) (0 : ℝ)).trans
    negativeAngleCircleHomeomorph

private noncomputable def leftRadialFrontierHomeomorph
    (cfg : ArcInput) :
    sphere (0 : Plane) 1 ≃ₜ frontier cfg.K :=
  Classical.choose (frontierEquiv_of_radialExit cfg.compact_K cfg.convex_K
    cfg.interior_center)

private theorem leftRadialFrontierHomeomorph_apply
    (cfg : ArcInput) (u : sphere (0 : Plane) 1) :
    (leftRadialFrontierHomeomorph cfg u).1 =
      axisPoint cfg.center +
        radialExit cfg.K (axisPoint cfg.center) u.1 • u.1 :=
  Classical.choose_spec (frontierEquiv_of_radialExit cfg.compact_K
    cfg.convex_K cfg.interior_center) u

private noncomputable def leftRadialCircleHomeomorph
    (cfg : ArcInput) : Circle ≃ₜ frontier cfg.K :=
  planeSphereCircleHomeomorph.symm.trans (leftRadialFrontierHomeomorph cfg)

private theorem leftRadialCircleHomeomorph_yCoord
    (cfg : ArcInput) (z : Circle) :
    yCoord (leftRadialCircleHomeomorph cfg z).1 =
      radialExit cfg.K (axisPoint cfg.center)
          (planeComplexIso.symm z.1) * z.1.im := by
  rw [leftRadialCircleHomeomorph, Homeomorph.trans_apply,
    leftRadialFrontierHomeomorph_apply]
  have hdir : (planeSphereCircleHomeomorph.symm z).1 =
      planeComplexIso.symm z.1 := rfl
  rw [hdir]
  simp [planeComplexIso, yCoord, axisPoint]

private theorem leftRadialCircleHomeomorph_radius_pos
    (cfg : ArcInput) (z : Circle) :
    0 < radialExit cfg.K (axisPoint cfg.center)
      (planeComplexIso.symm z.1) := by
  have hu : planeComplexIso.symm z.1 ∈ sphere (0 : Plane) 1 := by
    rw [mem_sphere_zero_iff_norm, planeComplexIso.symm.norm_map]
    exact Circle.norm_coe z
  obtain ⟨r, hr, _hrUnique⟩ := ray_inter_frontier_unique
    cfg.compact_K cfg.convex_K cfg.interior_center hu
  have hre := witness_eq_radial_exit cfg.compact_K cfg.convex_K
    cfg.interior_center hu hr.1 hr.2
  simpa only [← hre] using hr.1

private theorem leftRadialCircleHomeomorph_xCoord
    (cfg : ArcInput) (z : Circle) :
    xCoord (leftRadialCircleHomeomorph cfg z).1 =
      cfg.center + radialExit cfg.K (axisPoint cfg.center)
          (planeComplexIso.symm z.1) * z.1.re := by
  rw [leftRadialCircleHomeomorph, Homeomorph.trans_apply,
    leftRadialFrontierHomeomorph_apply]
  have hdir : (planeSphereCircleHomeomorph.symm z).1 =
      planeComplexIso.symm z.1 := rfl
  rw [hdir]
  simp [planeComplexIso, xCoord, axisPoint]

private def upperBoundaryArc (cfg : ArcInput) :
    Set (frontier cfg.K) := {p | 0 < yCoord p.1}

private def lowerBoundaryArc (cfg : ArcInput) :
    Set (frontier cfg.K) := {p | yCoord p.1 < 0}

private theorem leftRadialCircle_image_upper (cfg : ArcInput) :
    leftRadialCircleHomeomorph cfg '' circleUpperArc =
      upperBoundaryArc cfg := by
  ext p
  constructor
  · rintro ⟨z, hz, rfl⟩
    change 0 < yCoord (leftRadialCircleHomeomorph cfg z).1
    rw [leftRadialCircleHomeomorph_yCoord]
    exact mul_pos (leftRadialCircleHomeomorph_radius_pos cfg z) hz
  · intro hp
    let z : Circle := (leftRadialCircleHomeomorph cfg).symm p
    have hy := leftRadialCircleHomeomorph_yCoord cfg z
    have hr := leftRadialCircleHomeomorph_radius_pos cfg z
    have him : 0 < z.1.im := by
      rw [(leftRadialCircleHomeomorph cfg).apply_symm_apply p] at hy
      change 0 < yCoord p.1 at hp
      nlinarith
    exact ⟨z, him,
      (leftRadialCircleHomeomorph cfg).apply_symm_apply p⟩

private theorem leftRadialCircle_image_lower (cfg : ArcInput) :
    leftRadialCircleHomeomorph cfg '' circleLowerArc =
      lowerBoundaryArc cfg := by
  ext p
  constructor
  · rintro ⟨z, hz, rfl⟩
    change yCoord (leftRadialCircleHomeomorph cfg z).1 < 0
    rw [leftRadialCircleHomeomorph_yCoord]
    exact mul_neg_of_pos_of_neg
      (leftRadialCircleHomeomorph_radius_pos cfg z) hz
  · intro hp
    let z : Circle := (leftRadialCircleHomeomorph cfg).symm p
    have hy := leftRadialCircleHomeomorph_yCoord cfg z
    have hr := leftRadialCircleHomeomorph_radius_pos cfg z
    have him : z.1.im < 0 := by
      rw [(leftRadialCircleHomeomorph cfg).apply_symm_apply p] at hy
      change yCoord p.1 < 0 at hp
      nlinarith
    exact ⟨z, him,
      (leftRadialCircleHomeomorph cfg).apply_symm_apply p⟩

private noncomputable def upperBoundaryArcHomeomorph
    (cfg : ArcInput) :
    Set.Ioo (0 : ℝ) 1 ≃ₜ upperBoundaryArc cfg :=
  unitToUpperCircleArc |>.trans
    ((leftRadialCircleHomeomorph cfg).image circleUpperArc |>.trans
      (Homeomorph.setCongr (leftRadialCircle_image_upper cfg)))

private noncomputable def lowerBoundaryArcHomeomorph
    (cfg : ArcInput) :
    Set.Ioo (0 : ℝ) 1 ≃ₜ lowerBoundaryArc cfg :=
  unitToLowerCircleArc |>.trans
    ((leftRadialCircleHomeomorph cfg).image circleLowerArc |>.trans
      (Homeomorph.setCongr (leftRadialCircle_image_lower cfg)))

private noncomputable def boundaryArc (cfg : ArcInput) :
    Bool → Set (frontier cfg.K)
  | false => upperBoundaryArc cfg
  | true => lowerBoundaryArc cfg

private noncomputable def boundaryArcHomeomorph
    (cfg : ArcInput) :
    ∀ ε, Set.Ioo (0 : ℝ) 1 ≃ₜ boundaryArc cfg ε
  | false => upperBoundaryArcHomeomorph cfg
  | true => lowerBoundaryArcHomeomorph cfg

private theorem leftRadialCircle_exp_zero (cfg : ArcInput) :
    leftRadialCircleHomeomorph cfg (Circle.exp 0) = cfg.q := by
  let x := leftRadialCircleHomeomorph cfg (Circle.exp 0)
  have hxy : x.1 1 = 0 := by
    change yCoord (leftRadialCircleHomeomorph cfg (Circle.exp 0)).1 = 0
    rw [leftRadialCircleHomeomorph_yCoord]
    simp
  rcases (cfg.axial x).mp hxy with hp | hq
  · have hxx := leftRadialCircleHomeomorph_xCoord cfg (Circle.exp 0)
    have hr := leftRadialCircleHomeomorph_radius_pos cfg (Circle.exp 0)
    change x.1 0 = _ at hxx
    rw [hp] at hxx
    simp at hr hxx
    linarith [cfg.left_of_center]
  · exact hq

private theorem leftRadialCircle_exp_pi (cfg : ArcInput) :
    leftRadialCircleHomeomorph cfg (Circle.exp Real.pi) = cfg.p := by
  let x := leftRadialCircleHomeomorph cfg (Circle.exp Real.pi)
  have hxy : x.1 1 = 0 := by
    change yCoord (leftRadialCircleHomeomorph cfg (Circle.exp Real.pi)).1 = 0
    rw [leftRadialCircleHomeomorph_yCoord]
    simp [Circle.coe_exp]
  rcases (cfg.axial x).mp hxy with hp | hq
  · exact hp
  · have hxx := leftRadialCircleHomeomorph_xCoord cfg (Circle.exp Real.pi)
    have hr := leftRadialCircleHomeomorph_radius_pos cfg (Circle.exp Real.pi)
    change x.1 0 = _ at hxx
    rw [hq] at hxx
    simp [Circle.coe_exp] at hr hxx
    linarith [cfg.center_lt_right]

private theorem upperBoundaryArc_open (cfg : ArcInput) :
    IsOpen (upperBoundaryArc cfg) := by
  have hcontinuous : Continuous
      (fun p : frontier cfg.K ↦ yCoord p.1) := by
    unfold yCoord
    fun_prop
  change IsOpen ((fun p : frontier cfg.K ↦ yCoord p.1) ⁻¹' Set.Ioi 0)
  exact isOpen_Ioi.preimage hcontinuous

private theorem lowerBoundaryArc_open (cfg : ArcInput) :
    IsOpen (lowerBoundaryArc cfg) := by
  have hcontinuous : Continuous
      (fun p : frontier cfg.K ↦ yCoord p.1) := by
    unfold yCoord
    fun_prop
  change IsOpen ((fun p : frontier cfg.K ↦ yCoord p.1) ⁻¹' Set.Iio 0)
  exact isOpen_Iio.preimage hcontinuous

private theorem boundaryArc_partition (cfg : ArcInput) :
    ({cfg.p, cfg.q} : Set (frontier cfg.K))ᶜ =
      boundaryArc cfg false ∪ boundaryArc cfg true := by
  ext x
  have h := cfg.axial x
  change (¬(x = cfg.p ∨ x = cfg.q)) ↔ 0 < x.1 1 ∨ x.1 1 < 0
  rw [← h]
  exact ne_iff_lt_or_gt.trans or_comm

private theorem boundaryArc_disjoint (cfg : ArcInput) :
    Disjoint (boundaryArc cfg false) (boundaryArc cfg true) := by
  rw [Set.disjoint_left]
  intro p hp hq
  change 0 < yCoord p.1 at hp
  change yCoord p.1 < 0 at hq
  linarith

private noncomputable def boundaryArcParam
    (cfg : ArcInput) : Bool → ℝ → frontier cfg.K
  | false => fun t ↦ leftRadialCircleHomeomorph cfg
      (Circle.exp (Real.pi * (1 - t)))
  | true => fun t ↦ leftRadialCircleHomeomorph cfg
      (Circle.exp (-Real.pi + Real.pi * t))

private theorem boundaryArcParam_eq (cfg : ArcInput) :
    ∀ ε (t : Set.Ioo (0 : ℝ) 1),
      boundaryArcParam cfg ε t.1 = boundaryArcHomeomorph cfg ε t := by
  intro ε t
  cases ε <;>
    rfl

private theorem boundaryArcParam_zero (cfg : ArcInput) :
    ∀ ε, boundaryArcParam cfg ε 0 = cfg.p
  | false => by
      simpa only [boundaryArcParam, sub_zero, mul_one] using leftRadialCircle_exp_pi cfg
  | true => by
      change leftRadialCircleHomeomorph cfg (Circle.exp (-Real.pi + Real.pi * 0)) = cfg.p
      rw [show -Real.pi + Real.pi * 0 = -Real.pi by ring]
      rw [show Circle.exp (-Real.pi) = Circle.exp Real.pi by
        apply Circle.ext
        simp [Circle.coe_exp]]
      exact leftRadialCircle_exp_pi cfg

private theorem boundaryArcParam_one (cfg : ArcInput) :
    ∀ ε, boundaryArcParam cfg ε 1 = cfg.q
  | false => by
      simpa only [boundaryArcParam, sub_self, mul_zero] using leftRadialCircle_exp_zero cfg
  | true => by
      simpa only [boundaryArcParam, mul_one, neg_add_cancel] using leftRadialCircle_exp_zero cfg

private theorem boundaryArcParam_continuous (cfg : ArcInput) :
    ∀ ε, Continuous (boundaryArcParam cfg ε)
  | false => by
      simp only [boundaryArcParam]
      fun_prop
  | true => by
      simp only [boundaryArcParam]
      fun_prop

private noncomputable def arcCharts (cfg : ArcInput) : CircleArcCharts cfg.p cfg.q where
  circle_equiv := ⟨(leftRadialCircleHomeomorph cfg).symm⟩
  ne := by
    intro h
    have hlt := cfg.left_of_center.trans cfg.center_lt_right
    rw [h] at hlt
    exact (lt_self_iff_false _).mp hlt
  arc := boundaryArc cfg
  arc_open := fun
    | false => upperBoundaryArc_open cfg
    | true => lowerBoundaryArc_open cfg
  arc_partition := boundaryArc_partition cfg
  arc_disjoint := boundaryArc_disjoint cfg
  arcEquiv := boundaryArcHomeomorph cfg
  param := boundaryArcParam cfg
  param_eq := boundaryArcParam_eq cfg
  continuous_param := boundaryArcParam_continuous cfg
  param_zero := boundaryArcParam_zero cfg
  param_one := boundaryArcParam_one cfg

end Geometry.Equichordal

open Geometry.Equichordal LeanEval.Geometry.Equichordal Topology Filter Metric Set

theorem _root_.P2M_Sol_d075c47745b342eaa4802757bbc7b6cc.solution (K : Set Plane) (hK : IsCompact K) (hconv : Convex ℝ K)
    (a : ℝ) (ha : axisPoint a ∈ interior K) (p q : frontier K)
    (hp : p.1 0 < a) (hq : a < q.1 0)
    (haxis : ∀ x : frontier K, x.1 1 = 0 ↔ x = p ∨ x = q) :
    ∃ A : CircleArcCharts p q, ∀ ε (x : frontier K),
      x ∈ A.arc ε ↔ if ε then x.1 1 < 0 else 0 < x.1 1 := by
  let cfg : ArcInput := ⟨K, hK, hconv, a, ha, p, q, hp, hq, haxis⟩
  refine ⟨arcCharts cfg, ?_⟩
  intro ε x
  cases ε <;> rfl

