import Submission.CompactInvariant

open LeanEval.KnotTheory
open Submission.Helpers Submission.CompactInvariant
open scoped ContinuousMap

namespace Submission.UnknotCompact

noncomputable section

abbrev R4 := EuclideanSpace ℝ (Fin 4)

def north : R4 := EuclideanSpace.single (3 : Fin 4) 1

@[simp]
theorem north_norm : ‖north‖ = 1 := by
  simp [north]

theorem north_ne_zero : north ≠ 0 := by
  intro h
  have h3 := congrArg (fun p : R4 => p.ofLp 3) h
  norm_num [north] at h3

noncomputable local instance : Fact (Module.finrank ℝ R4 = 3 + 1) :=
  ⟨by simp [R4]⟩

def equatorEquiv : R3 ≃ₗᵢ[ℝ] (ℝ ∙ north)ᗮ :=
  (OrthonormalBasis.fromOrthogonalSpanSingleton 3 north_ne_zero).repr.symm

noncomputable def ambientSphereHomeomorph :
    OnePoint R3 ≃ₜ Metric.sphere (0 : R4) 1 :=
  (equatorEquiv.toHomeomorph.onePointCongr).trans
    (onePointHyperplaneHomeoUnitSphere north_norm)

theorem scaledRoundCurve_norm (t : ℝ) : ‖scaledRoundCurve t‖ = 2 := by
  rw [scaledRoundCurve, norm_smul, Real.norm_eq_abs]
  have hr : ‖roundCurve t‖ ^ 2 = 1 := by
    simpa [roundCurve, Real.cos_sq_add_sin_sq] using
      (r3_norm_sq (Real.cos t) (Real.sin t) 0)
  have hnr : ‖roundCurve t‖ = 1 := by nlinarith [norm_nonneg (roundCurve t)]
  rw [hnr]
  norm_num

theorem ambientSphere_scaledRoundCurve (t : ℝ) :
    (ambientSphereHomeomorph (scaledRoundCurve t : OnePoint R3) : R4) =
      equatorEquiv (roundCurve t) := by
  change (stereoInvFun north_norm (equatorEquiv (scaledRoundCurve t)) : R4) = _
  rw [show (stereoInvFun north_norm (equatorEquiv (scaledRoundCurve t)) : R4) =
      stereoInvFunAux north (equatorEquiv (scaledRoundCurve t)) from rfl]
  rw [stereoInvFunAux_apply]
  have heNorm : ‖equatorEquiv (scaledRoundCurve t)‖ = 2 := by
    rw [equatorEquiv.norm_map, scaledRoundCurve_norm]
  have heNormCoe : ‖(equatorEquiv (scaledRoundCurve t) : R4)‖ = 2 := by
    rw [← Submodule.coe_norm]
    exact heNorm
  rw [heNormCoe]
  norm_num [scaledRoundCurve, smul_smul]

def sphereRoundCurve (t : ℝ) : Metric.sphere (0 : R4) 1 :=
  ⟨equatorEquiv (roundCurve t), by
    rw [Metric.mem_sphere, dist_zero_right, ← Submodule.coe_norm,
      equatorEquiv.norm_map]
    have hr : ‖roundCurve t‖ ^ 2 = 1 := by
      simpa [roundCurve, Real.cos_sq_add_sin_sq] using
        (r3_norm_sq (Real.cos t) (Real.sin t) 0)
    nlinarith [norm_nonneg (roundCurve t)]⟩

theorem ambientSphere_scaledRoundCurve_eq (t : ℝ) :
    ambientSphereHomeomorph (scaledRoundCurve t : OnePoint R3) = sphereRoundCurve t := by
  apply Subtype.ext
  exact ambientSphere_scaledRoundCurve t

theorem ambientSphere_image_scaledRoundCurve :
    ambientSphereHomeomorph ''
        Set.range (fun t => (scaledRoundKnot.curve t : OnePoint R3)) =
      Set.range sphereRoundCurve := by
  ext p
  constructor
  · rintro ⟨q, ⟨t, rfl⟩, rfl⟩
    exact ⟨t, (ambientSphere_scaledRoundCurve_eq t).symm⟩
  · rintro ⟨t, rfl⟩
    exact ⟨(scaledRoundCurve t : OnePoint R3), ⟨t, rfl⟩,
      ambientSphere_scaledRoundCurve_eq t⟩

abbrev sphereRoundComplement :=
  {p : Metric.sphere (0 : R4) 1 // p ∉ Set.range sphereRoundCurve}

noncomputable def ambientRoundSphereComplementHomeomorph :
    AmbientKnotComplement scaledRoundKnot ≃ₜ sphereRoundComplement :=
  ambientSphereHomeomorph.subtype fun p => by
    rw [← ambientSphere_image_scaledRoundCurve]
    constructor
    · intro hp himage
      rcases himage with ⟨q, hq, heq⟩
      exact hp ((ambientSphereHomeomorph.injective heq) ▸ hq)
    · intro hp hprange
      exact hp ⟨p, hprange, rfl⟩

end

end Submission.UnknotCompact

namespace Submission.UnknotCompact

noncomputable section

private def roundE0 : R3 := r3 1 0 0
private def roundE1 : R3 := r3 0 1 0

private theorem roundCurve_eq_basis (t : ℝ) :
    roundCurve t = Real.cos t • roundE0 + Real.sin t • roundE1 := by
  ext i
  fin_cases i <;> simp [roundCurve, roundE0, roundE1]

def pole : Metric.sphere (0 : R4) 1 := sphereRoundCurve 0

@[simp]
theorem pole_coe : (pole : R4) = equatorEquiv roundE0 := by
  simp [pole, sphereRoundCurve, roundCurve, roundE0]

@[simp]
theorem pole_norm : ‖(pole : R4)‖ = 1 := by
  exact norm_eq_of_mem_sphere pole

abbrev poleHyperplane := (ℝ ∙ (pole : R4))ᗮ

private theorem roundE1_inner_roundE0 : @inner ℝ R3 _ roundE1 roundE0 = 0 := by
  simp [roundE0, roundE1, r3, PiLp.inner_apply]

def lineDirection : poleHyperplane :=
  ⟨equatorEquiv roundE1, by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, pole_coe,
      ← Submodule.coe_inner, equatorEquiv.inner_map_map]
    exact roundE1_inner_roundE0⟩

@[simp]
theorem lineDirection_norm : ‖lineDirection‖ = 1 := by
  change ‖(equatorEquiv roundE1 : R4)‖ = 1
  rw [← Submodule.coe_norm, equatorEquiv.norm_map]
  have hs : ‖roundE1‖ ^ 2 = 1 := by
    simpa [roundE1] using (r3_norm_sq 0 1 0)
  nlinarith [norm_nonneg roundE1]

private theorem sphereRoundCurve_vector (t : ℝ) :
    (sphereRoundCurve t : R4) =
      Real.cos t • (pole : R4) + Real.sin t • (lineDirection : R4) := by
  rw [sphereRoundCurve, pole_coe]
  change (equatorEquiv (roundCurve t) : R4) = _
  rw [roundCurve_eq_basis, map_add, map_smul, map_smul]
  rfl

private theorem pole_mem_sphereRoundCurve_range : pole ∈ Set.range sphereRoundCurve :=
  ⟨0, rfl⟩

private theorem sphereRoundComplement_ne_pole (p : sphereRoundComplement) :
    (p : Metric.sphere (0 : R4) 1) ≠ pole := by
  intro h
  exact p.property (h ▸ pole_mem_sphereRoundCurve_range)

private theorem lineDirection_mem_poleHyperplane :
    (lineDirection : R4) ∈ poleHyperplane := lineDirection.property

private theorem pole_projection_eq_zero :
    poleHyperplane.orthogonalProjectionOnto (pole : R4) = 0 := by
  exact Submodule.orthogonalProjectionOnto_orthogonalComplement_singleton_eq_zero _

private theorem lineDirection_projection_eq_self :
    poleHyperplane.orthogonalProjectionOnto (lineDirection : R4) = lineDirection := by
  exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self lineDirection

private theorem stereographic_sphereRoundCurve_mem_line (t : ℝ)
    (_ht : sphereRoundCurve t ≠ pole) :
    stereographic pole_norm (sphereRoundCurve t) ∈
      Set.range (fun a : ℝ => a • lineDirection) := by
  rw [stereographic_apply, sphereRoundCurve_vector]
  rw [map_add, map_smul, map_smul, pole_projection_eq_zero,
    lineDirection_projection_eq_self, smul_zero, zero_add, smul_smul]
  exact ⟨(2 / (1 - @inner ℝ R4 _ (pole : R4)
      (Real.cos t • (pole : R4) + Real.sin t • (lineDirection : R4)))) *
      Real.sin t, rfl⟩

end

end Submission.UnknotCompact

namespace Submission.UnknotCompact

noncomputable section

private theorem four_pos : (0 : ℝ) < 4 := by norm_num

private theorem coeff_circle (a : ℝ) :
    ((a ^ 2 - 4) / (a ^ 2 + 4)) ^ 2 +
      ((4 * a) / (a ^ 2 + 4)) ^ 2 = 1 := by
  have hd : a ^ 2 + 4 ≠ 0 := by nlinarith [sq_nonneg a]
  field_simp
  ring

private theorem exists_angle_coeff (a : ℝ) :
    ∃ t : ℝ,
      Real.cos t = (a ^ 2 - 4) / (a ^ 2 + 4) ∧
      Real.sin t = (4 * a) / (a ^ 2 + 4) := by
  let p := r3 ((a ^ 2 - 4) / (a ^ 2 + 4)) ((4 * a) / (a ^ 2 + 4)) 0
  have hp : p ∈ Set.range roundCurve := by
    rw [Submission.Unknot.mem_roundCurve_range_iff]
    constructor
    · simpa [p] using coeff_circle a
    · simp [p]
  rcases hp with ⟨t, ht⟩
  refine ⟨t, ?_, ?_⟩
  · have h0 := congrArg (fun q : R3 => q.ofLp 0) ht
    simpa [roundCurve, p] using h0
  · have h1 := congrArg (fun q : R3 => q.ofLp 1) ht
    simpa [roundCurve, p] using h1

private theorem norm_linePoint_sq (a : ℝ) : ‖a • lineDirection‖ ^ 2 = a ^ 2 := by
  rw [norm_smul, lineDirection_norm, mul_one, Real.norm_eq_abs, sq_abs]

private theorem stereographic_symm_linePoint_vector (a : ℝ) :
    (((stereographic pole_norm).symm (a • lineDirection) :
        Metric.sphere (0 : R4) 1) : R4) =
      ((a ^ 2 - 4) / (a ^ 2 + 4)) • (pole : R4) +
        ((4 * a) / (a ^ 2 + 4)) • (lineDirection : R4) := by
  change stereoInvFunAux (pole : R4) (a • lineDirection : poleHyperplane) = _
  rw [stereoInvFunAux_apply]
  have hn : ‖(a • lineDirection : poleHyperplane)‖ ^ 2 = a ^ 2 := norm_linePoint_sq a
  have hnCoe : ‖((a • lineDirection : poleHyperplane) : R4)‖ ^ 2 = a ^ 2 := by
    rw [← Submodule.coe_norm]
    exact hn
  rw [hnCoe]
  have hd : a ^ 2 + 4 ≠ 0 := by nlinarith [sq_nonneg a]
  simp only [Submodule.coe_smul]
  module

private theorem stereographic_symm_line_mem_circle (a : ℝ) :
    (stereographic pole_norm).symm (a • lineDirection) ∈
      Set.range sphereRoundCurve := by
  rcases exists_angle_coeff a with ⟨t, hcos, hsin⟩
  refine ⟨t, ?_⟩
  apply Subtype.ext
  rw [stereographic_symm_linePoint_vector, sphereRoundCurve_vector, hcos, hsin]

end

end Submission.UnknotCompact

namespace Submission.UnknotCompact

noncomputable section

abbrev lineComplement :=
  {q : poleHyperplane // q ∉ Set.range (fun a : ℝ => a • lineDirection)}

private theorem sphereToLine_not_mem (p : sphereRoundComplement) :
    stereographic pole_norm (p : Metric.sphere (0 : R4) 1) ∉
      Set.range (fun a : ℝ => a • lineDirection) := by
  rintro ⟨a, ha⟩
  apply p.property
  have hsource : (p : Metric.sphere (0 : R4) 1) ∈ (stereographic pole_norm).source := by
    rw [stereographic_source]
    exact sphereRoundComplement_ne_pole p
  have hinv := (stereographic pole_norm).left_inv hsource
  have hc := stereographic_symm_line_mem_circle a
  change a • lineDirection = stereographic pole_norm (p : Metric.sphere (0 : R4) 1) at ha
  rw [ha, hinv] at hc
  exact hc

private theorem lineToSphere_not_mem (q : lineComplement) :
    (stereographic pole_norm).symm (q : poleHyperplane) ∉
      Set.range sphereRoundCurve := by
  rintro ⟨t, ht⟩
  have htarget : (q : poleHyperplane) ∈ (stereographic pole_norm).target := by simp
  have hsource := (stereographic pole_norm).map_target htarget
  have hne : sphereRoundCurve t ≠ pole := by
    rw [stereographic_source] at hsource
    change (stereographic pole_norm).symm (q : poleHyperplane) ≠ pole at hsource
    exact fun h => hsource (ht.symm.trans h)
  rcases stereographic_sphereRoundCurve_mem_line t hne with ⟨a, ha⟩
  apply q.property
  refine ⟨a, ?_⟩
  have hinv := (stereographic pole_norm).right_inv htarget
  rw [ht, hinv] at ha
  exact ha

def sphereToLine (p : sphereRoundComplement) : lineComplement :=
  ⟨stereographic pole_norm (p : Metric.sphere (0 : R4) 1), sphereToLine_not_mem p⟩

def lineToSphere (q : lineComplement) : sphereRoundComplement :=
  ⟨(stereographic pole_norm).symm (q : poleHyperplane), lineToSphere_not_mem q⟩

noncomputable def sphereRoundLineComplementHomeomorph :
    sphereRoundComplement ≃ₜ lineComplement where
  toFun := sphereToLine
  invFun := lineToSphere
  left_inv p := by
    apply Subtype.ext
    exact (stereographic pole_norm).left_inv (by
      rw [stereographic_source]
      exact sphereRoundComplement_ne_pole p)
  right_inv q := by
    apply Subtype.ext
    exact (stereographic pole_norm).right_inv (by simp)
  continuous_toFun := by
    apply Continuous.subtype_mk
    simpa [Function.comp_def] using
      (stereographic pole_norm).continuousOn.comp_continuous continuous_subtype_val
        (fun p => by
          rw [stereographic_source]
          exact sphereRoundComplement_ne_pole p)
  continuous_invFun := by
    apply Continuous.subtype_mk
    simpa [Function.comp_def] using
      (stereographic pole_norm).symm.continuousOn.comp_continuous continuous_subtype_val
        (fun _ => by simp)

end

end Submission.UnknotCompact

namespace Submission.UnknotCompact

noncomputable section

theorem lineDirection_ne_zero : lineDirection ≠ 0 := by
  intro h
  have hn := lineDirection_norm
  rw [h, norm_zero] at hn
  norm_num at hn

abbrev lineSubspace : Submodule ℝ poleHyperplane := ℝ ∙ lineDirection
abbrev normalPlane : Submodule ℝ poleHyperplane := lineSubspaceᗮ

private theorem line_mem_iff (q : poleHyperplane) :
    q ∈ Set.range (fun a : ℝ => a • lineDirection) ↔ q ∈ lineSubspace := by
  exact Submodule.mem_span_singleton.symm

def normalPart (q : poleHyperplane) : normalPlane :=
  normalPlane.orthogonalProjectionOnto q

theorem normalPart_ne_zero (q : lineComplement) : normalPart q ≠ 0 := by
  intro h
  have hk : (q : poleHyperplane) ∈ normalPlaneᗮ := by
    rw [← Submodule.ker_orthogonalProjectionOnto]
    exact h
  rw [show normalPlaneᗮ = lineSubspace by
    exact Submodule.orthogonal_orthogonal lineSubspace] at hk
  exact q.property (line_mem_iff q |>.mpr hk)

abbrev normalCircle := Metric.sphere (0 : normalPlane) 1

def lineToNormalCircle (q : lineComplement) : normalCircle :=
  ⟨‖normalPart q‖⁻¹ • normalPart q, by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (normalPart_ne_zero q))]⟩

private theorem normalPart_of_normal (v : normalPlane) :
    normalPart (v : poleHyperplane) = v := by
  exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self v

private theorem normalCircle_coe_ne_zero (z : normalCircle) :
    (z : normalPlane) ≠ 0 := by
  intro h
  have hz := norm_eq_of_mem_sphere z
  rw [h, norm_zero] at hz
  norm_num at hz

private theorem normal_not_mem_line (v : normalPlane) (hv : v ≠ 0) :
    (v : poleHyperplane) ∉ Set.range (fun a : ℝ => a • lineDirection) := by
  rintro ⟨a, ha⟩
  have hi : @inner ℝ poleHyperplane _ (v : poleHyperplane) lineDirection = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_left.mp v.property
  rw [← ha, inner_smul_left] at hi
  have huu : @inner ℝ poleHyperplane _ lineDirection lineDirection = 1 := by
    rw [real_inner_self_eq_norm_sq, lineDirection_norm]
    norm_num
  rw [huu, mul_one] at hi
  apply hv
  have ha0 : a = 0 := by simpa using hi
  apply Subtype.ext
  simpa [ha0] using ha.symm

def normalCircleToLine (z : normalCircle) : lineComplement :=
  ⟨(z : normalPlane), normal_not_mem_line z (normalCircle_coe_ne_zero z)⟩

@[simp]
theorem lineToNormalCircle_section (z : normalCircle) :
    lineToNormalCircle (normalCircleToLine z) = z := by
  apply Subtype.ext
  change ‖normalPart ((z : normalPlane) : poleHyperplane)‖⁻¹ •
      normalPart ((z : normalPlane) : poleHyperplane) = (z : normalPlane)
  rw [normalPart_of_normal]
  have hz := norm_eq_of_mem_sphere z
  simp [hz]

end

end Submission.UnknotCompact

namespace Submission.UnknotCompact

noncomputable section

def linePart (q : poleHyperplane) : lineSubspace :=
  lineSubspace.orthogonalProjectionOnto q

private theorem line_add_normalPart (q : poleHyperplane) :
    (linePart q : poleHyperplane) + (normalPart q : poleHyperplane) = q := by
  change (lineSubspace.orthogonalProjectionOnto q : poleHyperplane) +
      ((lineSubspaceᗮ).orthogonalProjectionOnto q : poleHyperplane) = q
  rw [Submodule.orthogonalProjectionOnto_orthogonal]
  simp

private theorem normalPart_eq_zero_of_mem_line {q : poleHyperplane}
    (hq : q ∈ lineSubspace) : normalPart q = 0 := by
  have hk : q ∈ (normalPlane.orthogonalProjectionOnto :
      poleHyperplane →L[ℝ] normalPlane).ker := by
    rw [Submodule.ker_orthogonalProjectionOnto,
      show normalPlaneᗮ = lineSubspace from Submodule.orthogonal_orthogonal lineSubspace]
    exact hq
  exact hk

private theorem not_mem_line_of_normalPart_ne_zero {q : poleHyperplane}
    (hq : normalPart q ≠ 0) :
    q ∉ Set.range (fun a : ℝ => a • lineDirection) := by
  intro h
  exact hq (normalPart_eq_zero_of_mem_line ((line_mem_iff q).mp h))

def radialCoeff (u : Set.Icc (0 : ℝ) 1) (q : lineComplement) : ℝ :=
  (1 - (u : ℝ)) * ‖normalPart q‖⁻¹ + (u : ℝ)

private theorem radialCoeff_pos (u : Set.Icc (0 : ℝ) 1) (q : lineComplement) :
    0 < radialCoeff u q := by
  have hn : 0 < ‖normalPart q‖ := norm_pos_iff.mpr (normalPart_ne_zero q)
  have hu0 : 0 ≤ (u : ℝ) := u.property.1
  have hu1 : (u : ℝ) ≤ 1 := u.property.2
  by_cases hu : (u : ℝ) = 0
  · change 0 < (1 - (u : ℝ)) * ‖normalPart q‖⁻¹ + (u : ℝ)
    rw [hu]
    simpa using inv_pos.mpr hn
  · have huPos : 0 < (u : ℝ) := lt_of_le_of_ne hu0 (Ne.symm hu)
    have hterm : 0 ≤ (1 - (u : ℝ)) * ‖normalPart q‖⁻¹ :=
      mul_nonneg (sub_nonneg.mpr hu1) (inv_nonneg.mpr hn.le)
    change 0 < (1 - (u : ℝ)) * ‖normalPart q‖⁻¹ + (u : ℝ)
    exact add_pos_of_nonneg_of_pos hterm huPos

def lineRetractionPoint (u : Set.Icc (0 : ℝ) 1) (q : lineComplement) :
    poleHyperplane :=
  (u : ℝ) • (linePart q : poleHyperplane) +
    radialCoeff u q • (normalPart q : poleHyperplane)

private theorem normalPart_lineRetractionPoint
    (u : Set.Icc (0 : ℝ) 1) (q : lineComplement) :
    normalPart (lineRetractionPoint u q) = radialCoeff u q • normalPart q := by
  rw [normalPart, lineRetractionPoint, map_add, map_smul, map_smul]
  have hline : (linePart q : poleHyperplane) ∈ lineSubspace := (linePart q).property
  have hz : normalPlane.orthogonalProjectionOnto (linePart q : poleHyperplane) = 0 := by
    exact normalPart_eq_zero_of_mem_line hline
  rw [hz, smul_zero, zero_add]
  congr 1
  exact normalPart_of_normal (normalPart q)

private theorem lineRetractionPoint_not_mem
    (u : Set.Icc (0 : ℝ) 1) (q : lineComplement) :
    lineRetractionPoint u q ∉ Set.range (fun a : ℝ => a • lineDirection) := by
  apply not_mem_line_of_normalPart_ne_zero
  rw [normalPart_lineRetractionPoint]
  exact smul_ne_zero (ne_of_gt (radialCoeff_pos u q)) (normalPart_ne_zero q)

def lineRetraction (u : Set.Icc (0 : ℝ) 1) (q : lineComplement) : lineComplement :=
  ⟨lineRetractionPoint u q, lineRetractionPoint_not_mem u q⟩

private theorem lineRetraction_zero (q : lineComplement) :
    lineRetraction 0 q = normalCircleToLine (lineToNormalCircle q) := by
  apply Subtype.ext
  change (0 : ℝ) • (linePart q : poleHyperplane) +
      ((1 - 0) * ‖normalPart q‖⁻¹ + 0) • (normalPart q : poleHyperplane) =
    ((‖normalPart q‖⁻¹ • normalPart q : normalPlane) : poleHyperplane)
  simp

private theorem lineRetraction_one (q : lineComplement) : lineRetraction 1 q = q := by
  apply Subtype.ext
  change (1 : ℝ) • (linePart q : poleHyperplane) +
      ((1 - 1) * ‖normalPart q‖⁻¹ + 1) • (normalPart q : poleHyperplane) = q
  simpa using line_add_normalPart q

end

end Submission.UnknotCompact

namespace Submission.UnknotCompact

noncomputable section

private theorem continuous_normalPart : Continuous (fun q : lineComplement => normalPart q) :=
  normalPlane.orthogonalProjectionOnto.continuous.comp continuous_subtype_val

private theorem continuous_linePart : Continuous (fun q : lineComplement => linePart q) :=
  lineSubspace.orthogonalProjectionOnto.continuous.comp continuous_subtype_val

private theorem continuous_lineToNormalCircle : Continuous lineToNormalCircle := by
  apply Continuous.subtype_mk
  exact ((continuous_norm.comp continuous_normalPart).inv₀
    (fun q => norm_ne_zero_iff.mpr (normalPart_ne_zero q))).smul continuous_normalPart

private theorem continuous_normalCircleToLine : Continuous normalCircleToLine := by
  apply Continuous.subtype_mk
  exact continuous_subtype_val.comp continuous_subtype_val

private theorem continuous_lineRetraction :
    Continuous (fun p : Set.Icc (0 : ℝ) 1 × lineComplement => lineRetraction p.1 p.2) := by
  apply Continuous.subtype_mk
  have hu : Continuous (fun p : Set.Icc (0 : ℝ) 1 × lineComplement => (p.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hq : Continuous (fun p : Set.Icc (0 : ℝ) 1 × lineComplement => (p.2 : poleHyperplane)) :=
    continuous_subtype_val.comp continuous_snd
  have hn : Continuous (fun p : Set.Icc (0 : ℝ) 1 × lineComplement => normalPart p.2) :=
    continuous_normalPart.comp continuous_snd
  have hl : Continuous (fun p : Set.Icc (0 : ℝ) 1 × lineComplement => linePart p.2) :=
    continuous_linePart.comp continuous_snd
  have hinv : Continuous (fun p : Set.Icc (0 : ℝ) 1 × lineComplement => ‖normalPart p.2‖⁻¹) :=
    (continuous_norm.comp hn).inv₀
      (fun p => norm_ne_zero_iff.mpr (normalPart_ne_zero p.2))
  have hc : Continuous (fun p : Set.Icc (0 : ℝ) 1 × lineComplement => radialCoeff p.1 p.2) := by
    exact ((continuous_const.sub hu).mul hinv).add hu
  exact hu.smul (continuous_subtype_val.comp hl) |>.add
    (hc.smul (continuous_subtype_val.comp hn))

def lineToNormalCircleMap : C(lineComplement, normalCircle) :=
  ⟨lineToNormalCircle, continuous_lineToNormalCircle⟩

def normalCircleToLineMap : C(normalCircle, lineComplement) :=
  ⟨normalCircleToLine, continuous_normalCircleToLine⟩

def lineRetractionHomotopy :
    (normalCircleToLineMap.comp lineToNormalCircleMap).Homotopy
      (ContinuousMap.id lineComplement) :=
  ContinuousMap.Homotopy.mk
    ⟨fun p => lineRetraction p.1 p.2, continuous_lineRetraction⟩
    lineRetraction_zero lineRetraction_one

def normalCircleSectionHomotopy :
    (lineToNormalCircleMap.comp normalCircleToLineMap).Homotopy
      (ContinuousMap.id normalCircle) :=
  ContinuousMap.Homotopy.mk
    ⟨fun p => p.2, continuous_snd⟩
    (fun z => (lineToNormalCircle_section z).symm) (fun _ => rfl)

noncomputable def lineComplementNormalCircleHomotopyEquiv :
    lineComplement ≃ₕ normalCircle where
  toFun := lineToNormalCircleMap
  invFun := normalCircleToLineMap
  left_inv := ⟨lineRetractionHomotopy⟩
  right_inv := ⟨normalCircleSectionHomotopy⟩

end

end Submission.UnknotCompact

namespace Submission.UnknotCompact

noncomputable section

noncomputable local instance factR4 : Fact (Module.finrank ℝ R4 = 3 + 1) :=
  ⟨by simp [R4]⟩

private theorem pole_ne_zero : (pole : R4) ≠ 0 := by
  intro h
  have hn := pole_norm
  rw [h, norm_zero] at hn
  norm_num at hn

noncomputable local instance factPoleHyperplane :
    Fact (Module.finrank ℝ poleHyperplane = 2 + 1) :=
  ⟨Submodule.finrank_orthogonal_span_singleton pole_ne_zero⟩

def normalPlaneBasis : OrthonormalBasis (Fin 2) ℝ normalPlane :=
  OrthonormalBasis.fromOrthogonalSpanSingleton 2 lineDirection_ne_zero

abbrev R2 := EuclideanSpace ℝ (Fin 2)

def normalPlaneEquivR2 : normalPlane ≃ₗᵢ[ℝ] R2 := normalPlaneBasis.repr

noncomputable def normalCircleR2Homeomorph :
    normalCircle ≃ₜ Metric.sphere (0 : R2) 1 :=
  normalPlaneEquivR2.toHomeomorph.subtype fun z => by
    simp only [Metric.mem_sphere, dist_zero_right]
    change ‖z‖ = 1 ↔ ‖normalPlaneEquivR2 z‖ = 1
    rw [normalPlaneEquivR2.norm_map]

private def e20 : R2 := EuclideanSpace.single (0 : Fin 2) 1
private def e21 : R2 := EuclideanSpace.single (1 : Fin 2) 1

private def r2 (x y : ℝ) : R2 := x • e20 + y • e21

@[simp]
private theorem r2_apply_zero (x y : ℝ) : (r2 x y).ofLp 0 = x := by
  simp [r2, e20, e21]

@[simp]
private theorem r2_apply_one (x y : ℝ) : (r2 x y).ofLp 1 = y := by
  simp [r2, e20, e21]

private theorem r2_norm_sq (x y : ℝ) : ‖r2 x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_succ, r2, e20, e21, Real.norm_eq_abs, sq_abs]

def r2ComplexHomeomorph : R2 ≃ₜ ℂ where
  toFun p := (p.ofLp 0 : ℂ) + (p.ofLp 1 : ℂ) * Complex.I
  invFun z := r2 z.re z.im
  left_inv p := by
    ext i
    fin_cases i <;> simp
  right_inv z := by
    apply Complex.ext <;> simp
  continuous_toFun := by
    exact (Complex.continuous_ofReal.comp (EuclideanSpace.proj (0 : Fin 2)).continuous).add
      ((Complex.continuous_ofReal.comp (EuclideanSpace.proj (1 : Fin 2)).continuous).mul
        continuous_const)
  continuous_invFun := by
    exact (Complex.continuous_re.smul continuous_const).add
      (Complex.continuous_im.smul continuous_const)

private theorem r2Complex_norm (p : R2) : ‖r2ComplexHomeomorph p‖ = ‖p‖ := by
  have hc : ‖r2ComplexHomeomorph p‖ ^ 2 = p.ofLp 0 ^ 2 + p.ofLp 1 ^ 2 := by
    change ‖(p.ofLp 0 : ℂ) + (p.ofLp 1 : ℂ) * Complex.I‖ ^ 2 = _
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp
    ring
  have hp : ‖p‖ ^ 2 = p.ofLp 0 ^ 2 + p.ofLp 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_succ, Real.norm_eq_abs, sq_abs]
  nlinarith [norm_nonneg (r2ComplexHomeomorph p), norm_nonneg p]

noncomputable def r2CircleHomeomorph : Metric.sphere (0 : R2) 1 ≃ₜ Circle :=
  r2ComplexHomeomorph.subtype fun p => by
    rw [Metric.mem_sphere, dist_zero_right]
    simp [Submonoid.unitSphere, r2Complex_norm]

noncomputable def normalCircleHomeomorphCircle : normalCircle ≃ₜ Circle :=
  normalCircleR2Homeomorph.trans r2CircleHomeomorph

end

end Submission.UnknotCompact

namespace Submission.UnknotCompact

open Submission.Algebra Submission.Unknot

noncomputable section

noncomputable def ambientRoundCircleHomotopyEquiv :
    AmbientKnotComplement scaledRoundKnot ≃ₕ Circle :=
  ambientRoundSphereComplementHomeomorph.toHomotopyEquiv |>.trans
    sphereRoundLineComplementHomeomorph.toHomotopyEquiv |>.trans
      lineComplementNormalCircleHomotopyEquiv |>.trans
        normalCircleHomeomorphCircle.toHomotopyEquiv

noncomputable def ambientRoundFundamentalGroupEquiv
    (x : AmbientKnotComplement scaledRoundKnot) :
    FundamentalGroup (AmbientKnotComplement scaledRoundKnot) x ≃* Multiplicative ℤ :=
  (fundamentalGroupMulEquivOfHomotopyEquiv ambientRoundCircleHomotopyEquiv x).trans
    (circleFundamentalGroupEquiv (ambientRoundCircleHomotopyEquiv x))

theorem ambientScaledRoundRepCount_eq_six
    (x : AmbientKnotComplement scaledRoundKnot) :
    ambientRepCount scaledRoundKnot x = 6 := by
  rw [ambientRepCount]
  calc
    Nat.card (FundamentalGroup (AmbientKnotComplement scaledRoundKnot) x →*
        DihedralGroup 3) =
        Nat.card (Multiplicative ℤ →* DihedralGroup 3) :=
      Nat.card_congr
        (MulEquiv.monoidHomCongrLeftEquiv (ambientRoundFundamentalGroupEquiv x))
    _ = 6 := integers_d3_hom_card

end

end Submission.UnknotCompact
