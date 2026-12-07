import Submission.SphereTheorem.Comparison

open LeanEval.Geometry.SphereTheorem
open scoped Manifold ContDiff Bundle Topology
open Bundle ContDiff Set VectorField CovariantDerivative Metric Filter

namespace Submission.SphereTheorem

theorem no_set_of_uniform_lower_bound_of_shrink
    (bad : Set ℝ) {floor ratio : ℝ}
    (hfloor : 0 < floor) (hratio : 0 < ratio) (hratioOne : ratio < 1)
    (hlower : ∀ value ∈ bad, floor ≤ value)
    (hshrink : ∀ value ∈ bad, ∃ smaller ∈ bad, smaller < ratio * value) :
    bad = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro value hvalue
  have hnonempty : bad.Nonempty := ⟨value, hvalue⟩
  have hbdd : BddBelow bad := ⟨floor, hlower⟩
  have hinfFloor : floor ≤ sInf bad := le_csInf hnonempty hlower
  have hinfPositive : 0 < sInf bad := hfloor.trans_le hinfFloor
  have hinfLt : sInf bad < sInf bad / ratio := by
    apply (lt_div_iff₀ hratio).2
    nlinarith
  obtain ⟨near, hnear, hnearLt⟩ :=
    exists_lt_of_csInf_lt hnonempty hinfLt
  obtain ⟨smaller, hsmaller, hshrinkLt⟩ := hshrink near hnear
  have hscaled : ratio * near < ratio * (sInf bad / ratio) :=
    mul_lt_mul_of_pos_left hnearLt hratio
  have hratioNe : ratio ≠ 0 := hratio.ne'
  have hbelow : smaller < sInf bad := by
    calc
      smaller < ratio * near := hshrinkLt
      _ < ratio * (sInf bad / ratio) := hscaled
      _ = sInf bad := by field_simp
  exact (notMem_of_lt_csInf hbelow hbdd) hsmaller

theorem antitone_succ_sub_tendsto_zero
    (values : ℕ → ℝ) (hanti : Antitone values)
    (lower : ℝ) (hlower : ∀ index, lower ≤ values index) :
    Tendsto (fun index => values index - values (index + 1))
      atTop (𝓝 0) := by
  have hbdd : BddBelow (Set.range values) := by
    refine ⟨lower, ?_⟩
    rintro _ ⟨index, rfl⟩
    exact hlower index
  have hlimit := tendsto_atTop_ciInf hanti hbdd
  have hshift := hlimit.comp (Filter.tendsto_add_atTop_nat 1)
  have hsub := hlimit.sub hshift
  simpa only [Function.comp_apply, sub_self] using hsub

theorem no_persistent_gap_of_tendsto_defect_zero
    (outer modelChord : ℕ → ℝ) (actual : ℝ)
    (hmodel : Antitone modelChord)
    (hactual : ∀ index, actual ≤ outer index)
    (hdefect :
      Tendsto (fun index => outer index - modelChord index)
        atTop (𝓝 0)) :
    ¬ modelChord 0 < actual := by
  intro hgap
  have hlower :
      ∀ index, actual - modelChord 0 ≤ outer index - modelChord index := by
    intro index
    have hmodelIndex := hmodel (Nat.zero_le index)
    linarith [hactual index]
  have hlimit : actual - modelChord 0 ≤ 0 :=
    ge_of_tendsto hdefect (Filter.Eventually.of_forall hlower)
  linarith

theorem modelHingeDistance_rotate_tendsto_sum
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {curvature fixed limit : ℝ} {first orthogonal : V}
    (hcurvature : 0 < curvature)
    (hfixed : 0 ≤ fixed) (hlimit : 0 ≤ limit)
    (hsum : fixed + limit ≤ Real.pi / Real.sqrt curvature)
    (hfirst : ‖first‖ = 1)
    (radii angles : ℕ → ℝ)
    (hradii : Tendsto radii atTop (𝓝 limit))
    (hangles : Tendsto angles atTop (𝓝 Real.pi)) :
    Tendsto (fun index => modelHingeDistance curvature fixed (radii index)
      first (rotateOrthonormalDirection first orthogonal (angles index)))
      atTop (𝓝 (fixed + limit)) := by
  have hcontinuous : Continuous (fun pair : ℝ × ℝ =>
      modelHingeDistance curvature fixed pair.1 first
        (rotateOrthonormalDirection first orthogonal pair.2)) := by
    unfold modelHingeDistance modelHingeAngle modelPolarPoint
      rotateOrthonormalDirection
    fun_prop
  have hpairs : Tendsto (fun index => (radii index, angles index)) atTop
      (𝓝 (limit, Real.pi)) := by
    simpa only [nhds_prod_eq] using hradii.prodMk hangles
  have hmodel := hcontinuous.continuousAt.tendsto.comp hpairs
  change Tendsto (fun index =>
      modelHingeDistance curvature fixed (radii index) first
        (rotateOrthonormalDirection first orthogonal (angles index)))
    atTop
    (𝓝 (modelHingeDistance curvature fixed limit first
      (rotateOrthonormalDirection first orthogonal Real.pi))) at hmodel
  simpa only [rotateOrthonormalDirection_pi,
    modelHingeDistance_antipodal first hcurvature hfirst hfixed hlimit hsum]
    using hmodel

theorem modelHingeDistance_rotate_defect_tendsto_zero
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {curvature fixed limit : ℝ} {first orthogonal : V}
    (hcurvature : 0 < curvature)
    (hfixed : 0 ≤ fixed) (hlimit : 0 ≤ limit)
    (hsum : fixed + limit ≤ Real.pi / Real.sqrt curvature)
    (hfirst : ‖first‖ = 1)
    (radii angles : ℕ → ℝ)
    (hradii : Tendsto radii atTop (𝓝 limit))
    (hangles : Tendsto angles atTop (𝓝 Real.pi)) :
    Tendsto (fun index =>
      fixed + radii index -
        modelHingeDistance curvature fixed (radii index)
          first (rotateOrthonormalDirection first orthogonal (angles index)))
      atTop (𝓝 0) := by
  have houter : Tendsto (fun index => fixed + radii index)
      atTop (𝓝 (fixed + limit)) :=
    tendsto_const_nhds.add hradii
  have hmodel := modelHingeDistance_rotate_tendsto_sum
    (orthogonal := orthogonal)
    hcurvature hfixed hlimit hsum hfirst radii angles hradii hangles
  have hsub := houter.sub hmodel
  simpa only [sub_self] using hsub

theorem no_persistent_model_gap_of_antipodal_limit
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {curvature fixed limit actual : ℝ} {first orthogonal : V}
    (hcurvature : 0 < curvature)
    (hfixed : 0 ≤ fixed) (hlimit : 0 ≤ limit)
    (hsum : fixed + limit ≤ Real.pi / Real.sqrt curvature)
    (hfirst : ‖first‖ = 1)
    (radii angles : ℕ → ℝ)
    (hradii : Tendsto radii atTop (𝓝 limit))
    (hangles : Tendsto angles atTop (𝓝 Real.pi))
    (hmodel : Antitone (fun index =>
      modelHingeDistance curvature fixed (radii index)
        first (rotateOrthonormalDirection first orthogonal (angles index))))
    (hactual : ∀ index, actual ≤ fixed + radii index) :
    ¬ modelHingeDistance curvature fixed (radii 0)
        first (rotateOrthonormalDirection first orthogonal (angles 0)) <
      actual := by
  apply no_persistent_gap_of_tendsto_defect_zero
    (fun index => fixed + radii index)
    (fun index => modelHingeDistance curvature fixed (radii index)
      first (rotateOrthonormalDirection first orthogonal (angles index)))
    actual hmodel hactual
  exact modelHingeDistance_rotate_defect_tendsto_zero
    hcurvature hfixed hlimit hsum hfirst radii angles hradii hangles

set_option maxHeartbeats 1000000 in
theorem tendsto_pi_of_sphericalCosineLaw
    {curvature fixed limit : ℝ}
    (hcurvature : 0 < curvature)
    (hfixed : 0 < fixed) (hlimit : 0 < limit)
    (hsum : fixed + limit < Real.pi / Real.sqrt curvature)
    (radii opposite angles : ℕ → ℝ)
    (hradii : Tendsto radii atTop (𝓝 limit))
    (hopposite : Tendsto opposite atTop (𝓝 (fixed + limit)))
    (hangleNonnegative : ∀ index, 0 ≤ angles index)
    (hanglePi : ∀ index, angles index ≤ Real.pi)
    (hdenominator : ∀ index,
      0 < Real.sin (Real.sqrt curvature * radii index) *
        Real.sin (Real.sqrt curvature * fixed))
    (hcosine : ∀ index,
      Real.cos (Real.sqrt curvature * opposite index) =
        Real.cos (Real.sqrt curvature * radii index) *
            Real.cos (Real.sqrt curvature * fixed) +
          Real.sin (Real.sqrt curvature * radii index) *
            Real.sin (Real.sqrt curvature * fixed) *
              Real.cos (angles index)) :
    Tendsto angles atTop (𝓝 Real.pi) := by
  let root := Real.sqrt curvature
  let numerator : ℕ → ℝ := fun index =>
    Real.cos (root * opposite index) -
      Real.cos (root * radii index) * Real.cos (root * fixed)
  let denominator : ℕ → ℝ := fun index =>
    Real.sin (root * radii index) * Real.sin (root * fixed)
  have hroot : 0 < root := by
    dsimp only [root]
    positivity
  have hlimitBound : limit < Real.pi / root := by
    dsimp only [root] at hsum ⊢
    linarith
  have hfixedBound : fixed < Real.pi / root := by
    dsimp only [root] at hsum ⊢
    linarith
  have hlimitSin : 0 < Real.sin (root * limit) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · positivity
    · simpa only [mul_comm] using (lt_div_iff₀ hroot).mp hlimitBound
  have hfixedSin : 0 < Real.sin (root * fixed) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · positivity
    · simpa only [mul_comm] using (lt_div_iff₀ hroot).mp hfixedBound
  have hrScaled : Tendsto (fun index => root * radii index) atTop
      (𝓝 (root * limit)) :=
    tendsto_const_nhds.mul hradii
  have hoScaled : Tendsto (fun index => root * opposite index) atTop
      (𝓝 (root * (fixed + limit))) :=
    tendsto_const_nhds.mul hopposite
  have hcosR := Real.continuous_cos.continuousAt.tendsto.comp hrScaled
  have hsinR := Real.continuous_sin.continuousAt.tendsto.comp hrScaled
  have hcosO := Real.continuous_cos.continuousAt.tendsto.comp hoScaled
  have hnum : Tendsto numerator atTop
      (𝓝 (Real.cos (root * (fixed + limit)) -
        Real.cos (root * limit) * Real.cos (root * fixed))) := by
    exact hcosO.sub (hcosR.mul tendsto_const_nhds)
  have hden : Tendsto denominator atTop
      (𝓝 (Real.sin (root * limit) * Real.sin (root * fixed))) := by
    exact hsinR.mul tendsto_const_nhds
  have hcosEq : ∀ index, Real.cos (angles index) =
      numerator index / denominator index := by
    intro index
    have hdenPositive := hdenominator index
    dsimp only [numerator, denominator, root]
    apply (eq_div_iff hdenPositive.ne').2
    nlinarith [hcosine index]
  have hquotient : Tendsto
      (fun index => numerator index / denominator index)
      atTop (𝓝 (-1)) := by
    have hdiv := hnum.div hden (mul_ne_zero hlimitSin.ne' hfixedSin.ne')
    have hlimitEq :
        (Real.cos (root * (fixed + limit)) -
            Real.cos (root * limit) * Real.cos (root * fixed)) /
          (Real.sin (root * limit) * Real.sin (root * fixed)) = -1 := by
      rw [show root * (fixed + limit) =
          root * fixed + root * limit by ring,
        Real.cos_add]
      field_simp
      ring
    change Tendsto (fun index => numerator index / denominator index) atTop
      (𝓝 ((Real.cos (root * (fixed + limit)) -
          Real.cos (root * limit) * Real.cos (root * fixed)) /
        (Real.sin (root * limit) * Real.sin (root * fixed)))) at hdiv
    rw [hlimitEq] at hdiv
    exact hdiv
  have hcosAngles : Tendsto (fun index => Real.cos (angles index))
      atTop (𝓝 (-1)) := by
    convert hquotient using 1
    funext index
    exact hcosEq index
  have harccos :=
    Real.continuous_arccos.continuousAt.tendsto.comp hcosAngles
  convert harccos using 1
  · funext index
    exact (Real.arccos_cos
      (hangleNonnegative index) (hanglePi index)).symm
  · simp

theorem angle_rotateOrthonormalDirection
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {first orthogonal : V}
    (hfirst : ‖first‖ = 1) (horthogonal : ‖orthogonal‖ = 1)
    (hinner : inner ℝ first orthogonal = 0)
    {angle : ℝ} (hangle : angle ∈ Icc (0 : ℝ) Real.pi) :
    InnerProductGeometry.angle first
        (rotateOrthonormalDirection first orthogonal angle) = angle := by
  have hrotated :=
    rotateOrthonormalDirection_norm hfirst horthogonal hinner angle
  rw [← arccos_inner_eq_angle_of_norm_eq_one hfirst hrotated]
  have hfirstInner : inner ℝ first first = 1 := by
    rw [real_inner_self_eq_norm_sq, hfirst]
    norm_num
  simp only [rotateOrthonormalDirection, inner_add_right,
    real_inner_smul_right, hfirstInner, hinner, mul_one, mul_zero, add_zero]
  exact Real.arccos_cos hangle.1 hangle.2

theorem modelHingeDistance_radius_comm
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (curvature firstRadius lastRadius : ℝ) (first last : V) :
    modelHingeDistance curvature firstRadius lastRadius first last =
      modelHingeDistance curvature lastRadius firstRadius first last := by
  unfold modelHingeDistance modelHingeAngle
  rw [modelPolarPoint_inner, modelPolarPoint_inner]
  ring_nf

theorem modelHingeDistance_eq_of_angle_eq
    {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (curvature firstRadius lastRadius : ℝ)
    {first last : V} {otherFirst otherLast : W}
    (hfirst : ‖first‖ = 1) (hlast : ‖last‖ = 1)
    (hotherFirst : ‖otherFirst‖ = 1)
    (hotherLast : ‖otherLast‖ = 1)
    (hangle :
      InnerProductGeometry.angle first last =
        InnerProductGeometry.angle otherFirst otherLast) :
    modelHingeDistance curvature firstRadius lastRadius first last =
      modelHingeDistance curvature firstRadius lastRadius
        otherFirst otherLast := by
  have hinner :
      inner ℝ first last = inner ℝ otherFirst otherLast := by
    rw [InnerProductGeometry.inner_eq_cos_angle_of_norm_eq_one hfirst hlast,
      InnerProductGeometry.inner_eq_cos_angle_of_norm_eq_one
        hotherFirst hotherLast, hangle]
  unfold modelHingeDistance modelHingeAngle
  congr 2
  rw [modelPolarPoint_inner, modelPolarPoint_inner, hinner]

theorem abs_radius_sub_le_modelHingeDistance
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {curvature firstRadius lastRadius : ℝ} {first last : V}
    (hcurvature : 0 < curvature)
    (hfirst : ‖first‖ = 1) (hlast : ‖last‖ = 1)
    (hfirstNonnegative : 0 ≤ firstRadius)
    (hlastNonnegative : 0 ≤ lastRadius)
    (hfirstBound : firstRadius ≤ Real.pi / Real.sqrt curvature)
    (hlastBound : lastRadius ≤ Real.pi / Real.sqrt curvature) :
    |firstRadius - lastRadius| ≤
      modelHingeDistance curvature firstRadius lastRadius first last := by
  have hfirstTriangle := modelSphereDistance_triangle hcurvature
    (modelPolarPoint curvature 0 first)
    (modelPolarPoint curvature lastRadius last)
    (modelPolarPoint curvature firstRadius first)
    (modelPolarPoint_norm curvature 0 first hfirst)
    (modelPolarPoint_norm curvature lastRadius last hlast)
    (modelPolarPoint_norm curvature firstRadius first hfirst)
  have hlastTriangle := modelSphereDistance_triangle hcurvature
    (modelPolarPoint curvature 0 last)
    (modelPolarPoint curvature firstRadius first)
    (modelPolarPoint curvature lastRadius last)
    (modelPolarPoint_norm curvature 0 last hlast)
    (modelPolarPoint_norm curvature firstRadius first hfirst)
    (modelPolarPoint_norm curvature lastRadius last hlast)
  change modelHingeDistance curvature 0 firstRadius first first ≤
      modelHingeDistance curvature 0 lastRadius first last +
        modelHingeDistance curvature lastRadius firstRadius last first
    at hfirstTriangle
  change modelHingeDistance curvature 0 lastRadius last last ≤
      modelHingeDistance curvature 0 firstRadius last first +
        modelHingeDistance curvature firstRadius lastRadius first last
    at hlastTriangle
  have hcomm :
      modelHingeDistance curvature lastRadius firstRadius last first =
        modelHingeDistance curvature firstRadius lastRadius first last := by
    unfold modelHingeDistance modelHingeAngle
    rw [real_inner_comm]
  rw [modelHingeDistance_zero_left first first hcurvature hfirst
      hfirstNonnegative hfirstBound,
    modelHingeDistance_zero_left first last hcurvature hlast
      hlastNonnegative hlastBound,
    hcomm]
      at hfirstTriangle
  rw [modelHingeDistance_zero_left last last hcurvature hlast
      hlastNonnegative hlastBound,
    modelHingeDistance_zero_left last first hcurvature hfirst
      hfirstNonnegative hfirstBound]
      at hlastTriangle
  rw [abs_le]
  constructor <;> linarith

set_option maxHeartbeats 2000000 in
theorem modelHingeDistance_rotate_extension_eq
    {Vα Vγ V : Type*}
    [NormedAddCommGroup Vα] [InnerProductSpace ℝ Vα]
    [NormedAddCommGroup Vγ] [InnerProductSpace ℝ Vγ]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {curvature a b c d : ℝ}
    {alphaFirst alphaLast : Vα} {gammaFirst gammaLast : Vγ}
    {first orthogonal : V}
    (hcurvature : 0 < curvature)
    (ha : 0 < a) (hb : 0 < b)
    (habBound : a + b < Real.pi / Real.sqrt curvature)
    (halphaFirst : ‖alphaFirst‖ = 1) (halphaLast : ‖alphaLast‖ = 1)
    (hgammaFirst : ‖gammaFirst‖ = 1) (hgammaLast : ‖gammaLast‖ = 1)
    (halphaExact :
      modelHingeDistance curvature a d alphaFirst alphaLast = c)
    (hgammaExact :
      modelHingeDistance curvature a c gammaFirst gammaLast = d)
    (hfirst : ‖first‖ = 1) (horthogonal : ‖orthogonal‖ = 1)
    (hinner : inner ℝ first orthogonal = 0) :
    modelHingeDistance curvature b d first
        (rotateOrthonormalDirection first orthogonal
          (Real.pi - InnerProductGeometry.angle alphaFirst alphaLast)) =
      modelHingeDistance curvature (a + b) c first
        (rotateOrthonormalDirection first orthogonal
          (InnerProductGeometry.angle gammaFirst gammaLast)) := by
  let root := Real.sqrt curvature
  let alpha := InnerProductGeometry.angle alphaFirst alphaLast
  let gamma := InnerProductGeometry.angle gammaFirst gammaLast
  let nextAngle := Real.pi - alpha
  let nextChord := modelHingeDistance curvature b d first
    (rotateOrthonormalDirection first orthogonal nextAngle)
  let continuedChord := modelHingeDistance curvature (a + b) c first
    (rotateOrthonormalDirection first orthogonal gamma)
  have hroot : 0 < root := Real.sqrt_pos.2 hcurvature
  have halpha : alpha ∈ Icc (0 : ℝ) Real.pi :=
    ⟨InnerProductGeometry.angle_nonneg _ _,
      InnerProductGeometry.angle_le_pi _ _⟩
  have hgamma : gamma ∈ Icc (0 : ℝ) Real.pi :=
    ⟨InnerProductGeometry.angle_nonneg _ _,
      InnerProductGeometry.angle_le_pi _ _⟩
  have hnextAngle : nextAngle ∈ Icc (0 : ℝ) Real.pi := by
    dsimp only [nextAngle]
    constructor <;> linarith [halpha.1, halpha.2]
  have hnextUnit :
      ‖rotateOrthonormalDirection first orthogonal nextAngle‖ = 1 :=
    rotateOrthonormalDirection_norm hfirst horthogonal hinner nextAngle
  have hcontinuedUnit :
      ‖rotateOrthonormalDirection first orthogonal gamma‖ = 1 :=
    rotateOrthonormalDirection_norm hfirst horthogonal hinner gamma
  have hcosC := modelHingeDistance_cosineLaw hcurvature
    halphaFirst halphaLast halphaExact
  have hcosD := modelHingeDistance_cosineLaw hcurvature
    hgammaFirst hgammaLast hgammaExact
  have hcosNext := modelHingeDistance_cosineLaw hcurvature
    hfirst hnextUnit (show modelHingeDistance curvature b d first
      (rotateOrthonormalDirection first orthogonal nextAngle) = nextChord by rfl)
  have hcosContinued := modelHingeDistance_cosineLaw hcurvature
    hfirst hcontinuedUnit
      (show modelHingeDistance curvature (a + b) c first
        (rotateOrthonormalDirection first orthogonal gamma) =
          continuedChord by rfl)
  rw [angle_rotateOrthonormalDirection hfirst horthogonal hinner hnextAngle]
    at hcosNext
  rw [angle_rotateOrthonormalDirection hfirst horthogonal hinner hgamma]
    at hcosContinued
  have hA : 0 < root * a := mul_pos hroot ha
  have hApi : root * a < Real.pi := by
    have hab : a < Real.pi / root := by
      dsimp only [root] at habBound ⊢
      linarith [hb]
    simpa only [mul_comm] using (lt_div_iff₀ hroot).mp hab
  have hsinA : 0 < Real.sin (root * a) :=
    Real.sin_pos_of_pos_of_lt_pi hA hApi
  have hcosExtension :
      Real.cos (root * (a + b)) * Real.cos (root * c) +
          Real.sin (root * (a + b)) * Real.sin (root * c) *
            Real.cos gamma =
        Real.cos (root * b) * Real.cos (root * d) -
          Real.sin (root * b) * Real.sin (root * d) *
            Real.cos alpha := by
    have haux :
        -Real.sin (root * a) * Real.cos (root * c) +
            Real.cos (root * a) * Real.sin (root * c) *
              Real.cos gamma =
          -Real.sin (root * d) * Real.cos alpha := by
      apply (mul_left_cancel₀ hsinA.ne')
      calc
        Real.sin (root * a) *
              (-Real.sin (root * a) * Real.cos (root * c) +
                Real.cos (root * a) * Real.sin (root * c) *
                  Real.cos gamma) =
            Real.cos (root * a) *
                (Real.cos (root * a) * Real.cos (root * c) +
                  Real.sin (root * a) * Real.sin (root * c) *
                    Real.cos gamma) -
              Real.cos (root * c) := by
                have htrig := congrArg
                  (fun value : ℝ => value * Real.cos (root * c))
                  (Real.sin_sq_add_cos_sq (root * a))
                ring_nf at htrig ⊢
                linarith
        _ = Real.cos (root * a) * Real.cos (root * d) -
              Real.cos (root * c) := by
            rw [← hcosD]
        _ = -Real.sin (root * a) * Real.sin (root * d) *
              Real.cos alpha := by
            rw [hcosC]
            ring
        _ = Real.sin (root * a) *
              (-Real.sin (root * d) * Real.cos alpha) := by ring
    rw [show root * (a + b) = root * a + root * b by ring,
      Real.cos_add, Real.sin_add]
    rw [show
      (Real.cos (root * a) * Real.cos (root * b) -
          Real.sin (root * a) * Real.sin (root * b)) *
            Real.cos (root * c) +
        (Real.sin (root * a) * Real.cos (root * b) +
          Real.cos (root * a) * Real.sin (root * b)) *
            Real.sin (root * c) * Real.cos gamma =
        Real.cos (root * b) *
            (Real.cos (root * a) * Real.cos (root * c) +
              Real.sin (root * a) * Real.sin (root * c) *
                Real.cos gamma) +
          Real.sin (root * b) *
            (-Real.sin (root * a) * Real.cos (root * c) +
              Real.cos (root * a) * Real.sin (root * c) *
                Real.cos gamma) by ring]
    rw [← hcosD, haux]
    ring
  have hcosEq :
      Real.cos (root * nextChord) =
        Real.cos (root * continuedChord) := by
    calc
      Real.cos (root * nextChord) =
          Real.cos (root * b) * Real.cos (root * d) +
            Real.sin (root * b) * Real.sin (root * d) *
              Real.cos nextAngle := hcosNext
      _ = Real.cos (root * b) * Real.cos (root * d) -
            Real.sin (root * b) * Real.sin (root * d) *
              Real.cos alpha := by
          dsimp only [nextAngle]
          rw [Real.cos_pi_sub]
          ring
      _ = Real.cos (root * (a + b)) * Real.cos (root * c) +
            Real.sin (root * (a + b)) * Real.sin (root * c) *
              Real.cos gamma := hcosExtension.symm
      _ = Real.cos (root * continuedChord) := hcosContinued.symm
  have hscaledMem
      (firstRadius lastRadius : ℝ) (firstDirection lastDirection : V) :
      root * modelHingeDistance curvature firstRadius lastRadius
          firstDirection lastDirection ∈ Icc (0 : ℝ) Real.pi := by
    have hscale :
        root * modelHingeDistance curvature firstRadius lastRadius
            firstDirection lastDirection =
          modelHingeAngle curvature firstRadius lastRadius
            firstDirection lastDirection := by
      dsimp only [root]
      unfold modelHingeDistance
      field_simp [hroot.ne']
    rw [hscale]
    exact ⟨modelHingeAngle_nonneg _ _ _ _ _,
      modelHingeAngle_le_pi _ _ _ _ _⟩
  have hscaledEq : root * nextChord = root * continuedChord :=
    Real.injOn_cos
      (hscaledMem b d first
        (rotateOrthonormalDirection first orthogonal nextAngle))
      (hscaledMem (a + b) c first
        (rotateOrthonormalDirection first orthogonal gamma))
      hcosEq
  have hchord : nextChord = continuedChord :=
    mul_left_cancel₀ hroot.ne' hscaledEq
  exact hchord

structure SphericalCatCradleCertificate
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (curvature actual : ℝ) where
  first : V
  orthogonal : V
  fixed : ℝ
  margin : ℝ
  values : ℕ → ℝ
  transitionAngles : ℕ → ℝ
  modelAngles : ℕ → ℝ
  curvature_positive : 0 < curvature
  first_unit : ‖first‖ = 1
  fixed_positive : 0 < fixed
  margin_positive : 0 < margin
  values_antitone : Antitone values
  values_lower : ∀ index, 2 * fixed + margin ≤ values index
  values_zero_lt_diameter :
    values 0 < Real.pi / Real.sqrt curvature
  transition_angle_nonnegative :
    ∀ index, 0 ≤ transitionAngles index
  transition_angle_le_pi :
    ∀ index, transitionAngles index ≤ Real.pi
  model_angle_le_pi : ∀ index, modelAngles index ≤ Real.pi
  transition_le_model :
    ∀ index, transitionAngles index ≤ modelAngles index
  transition_denominator_positive : ∀ index,
    0 < Real.sin (Real.sqrt curvature * (values index - 2 * fixed)) *
      Real.sin (Real.sqrt curvature * fixed)
  transition_cosine_law : ∀ index,
    Real.cos (Real.sqrt curvature * (values (index + 1) - fixed)) =
      Real.cos (Real.sqrt curvature * (values index - 2 * fixed)) *
          Real.cos (Real.sqrt curvature * fixed) +
        Real.sin (Real.sqrt curvature * (values index - 2 * fixed)) *
          Real.sin (Real.sqrt curvature * fixed) *
            Real.cos (transitionAngles index)
  model_chord_antitone : Antitone (fun index =>
    modelHingeDistance curvature fixed (values index - fixed)
      first (rotateOrthonormalDirection first orthogonal (modelAngles index)))
  actual_le_values : ∀ index, actual ≤ values index

set_option maxHeartbeats 1000000 in
theorem SphericalCatCradleCertificate.not_initial_failure
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {curvature actual : ℝ}
    (certificate : SphericalCatCradleCertificate (V := V)
      curvature actual) :
    ¬ modelHingeDistance curvature certificate.fixed
          (certificate.values 0 - certificate.fixed)
          certificate.first
          (rotateOrthonormalDirection certificate.first certificate.orthogonal
            (certificate.modelAngles 0)) <
        actual := by
  let limit := ⨅ index, certificate.values index
  have hbdd : BddBelow (Set.range certificate.values) := by
    refine ⟨2 * certificate.fixed + certificate.margin, ?_⟩
    rintro _ ⟨index, rfl⟩
    exact certificate.values_lower index
  have hvalues : Tendsto certificate.values atTop (𝓝 limit) :=
    tendsto_atTop_ciInf certificate.values_antitone hbdd
  have hlimitLower :
      2 * certificate.fixed + certificate.margin ≤ limit :=
    ge_of_tendsto hvalues
      (Filter.Eventually.of_forall certificate.values_lower)
  have hlimitUpper : limit ≤ certificate.values 0 :=
    ciInf_le hbdd 0
  have htransitionLimit : 0 < limit - 2 * certificate.fixed := by
    linarith [certificate.margin_positive]
  have hmodelLimit : 0 < limit - certificate.fixed := by
    linarith [certificate.fixed_positive, certificate.margin_positive]
  have htransitionSum :
      certificate.fixed + (limit - 2 * certificate.fixed) <
        Real.pi / Real.sqrt curvature := by
    calc
      certificate.fixed + (limit - 2 * certificate.fixed) =
          limit - certificate.fixed := by ring
      _ < limit := sub_lt_self limit certificate.fixed_positive
      _ ≤ certificate.values 0 := hlimitUpper
      _ < Real.pi / Real.sqrt curvature :=
        certificate.values_zero_lt_diameter
  have hmodelSum :
      certificate.fixed + (limit - certificate.fixed) ≤
        Real.pi / Real.sqrt curvature := by
    linarith [certificate.values_zero_lt_diameter]
  have htransitionRadii :
      Tendsto (fun index => certificate.values index - 2 * certificate.fixed)
        atTop (𝓝 (limit - 2 * certificate.fixed)) := by
    exact hvalues.sub tendsto_const_nhds
  have hshiftedValues :
      Tendsto (fun index => certificate.values (index + 1))
        atTop (𝓝 limit) := by
    exact hvalues.comp (Filter.tendsto_add_atTop_nat 1)
  have htransitionOpposite :
      Tendsto (fun index => certificate.values (index + 1) - certificate.fixed)
        atTop (𝓝 (certificate.fixed +
          (limit - 2 * certificate.fixed))) := by
    have hfixedTendsto :
        Tendsto (fun _ : ℕ => certificate.fixed) atTop
          (𝓝 certificate.fixed) :=
      tendsto_const_nhds
    have hsub := hshiftedValues.sub hfixedTendsto
    have hlimitEq :
        limit - certificate.fixed =
          certificate.fixed + (limit - 2 * certificate.fixed) := by
      ring
    rw [← hlimitEq]
    exact hsub
  have htransitionAngles :
      Tendsto certificate.transitionAngles atTop (𝓝 Real.pi) := by
    apply tendsto_pi_of_sphericalCosineLaw
      certificate.curvature_positive certificate.fixed_positive
      htransitionLimit htransitionSum
      (fun index => certificate.values index - 2 * certificate.fixed)
      (fun index => certificate.values (index + 1) - certificate.fixed)
      certificate.transitionAngles htransitionRadii htransitionOpposite
      certificate.transition_angle_nonnegative
      certificate.transition_angle_le_pi
      certificate.transition_denominator_positive
      certificate.transition_cosine_law
  have hmodelAngles :
      Tendsto certificate.modelAngles atTop (𝓝 Real.pi) := by
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le
      htransitionAngles tendsto_const_nhds
      certificate.transition_le_model certificate.model_angle_le_pi
  have hmodelRadii :
      Tendsto (fun index => certificate.values index - certificate.fixed)
        atTop (𝓝 (limit - certificate.fixed)) :=
    hvalues.sub tendsto_const_nhds
  exact no_persistent_model_gap_of_antipodal_limit
    certificate.curvature_positive certificate.fixed_positive.le
    hmodelLimit.le hmodelSum certificate.first_unit
    (fun index => certificate.values index - certificate.fixed)
    certificate.modelAngles hmodelRadii hmodelAngles
    certificate.model_chord_antitone
    (fun index => by
      have hradiusEq :
          certificate.fixed +
              (certificate.values index - certificate.fixed) =
            certificate.values index := by
        ring
      rw [hradiusEq]
      exact certificate.actual_le_values index)

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [Nonempty M]
  [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M]

structure PositiveHingeCounterexample
    (curvature perimeter : ℝ) where
  vertex : M
  firstPoint : M
  lastPoint : M
  first : TangentSpace I vertex
  last : TangentSpace I vertex
  first_unit : ‖first‖ = 1
  last_unit : ‖last‖ = 1
  first_endpoint :
    expMap (I := I) (M := M) vertex
        ((dist vertex firstPoint) • first) = firstPoint
  last_endpoint :
    expMap (I := I) (M := M) vertex
        ((dist vertex lastPoint) • last) = lastPoint
  first_positive : 0 < dist vertex firstPoint
  last_positive : 0 < dist vertex lastPoint
  perimeter_eq :
    perimeter =
      dist vertex firstPoint + dist vertex lastPoint + dist firstPoint lastPoint
  violates :
    modelHingeDistance curvature
        (dist vertex firstPoint) (dist vertex lastPoint) first last <
      dist firstPoint lastPoint

noncomputable def positiveHingeCounterexamplePerimeters
    (curvature : ℝ) : Set ℝ :=
  {perimeter |
    Nonempty (PositiveHingeCounterexample (I := I) (M := M)
      curvature perimeter)}

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [Nonempty M] [I.Boundaryless]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem modelHingeDistance_comm
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (curvature firstRadius lastRadius : ℝ) (first last : V) :
    modelHingeDistance curvature firstRadius lastRadius first last =
      modelHingeDistance curvature lastRadius firstRadius last first := by
  unfold modelHingeDistance modelHingeAngle
  rw [real_inner_comm]

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [Nonempty M] [I.Boundaryless]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
noncomputable def PositiveHingeCounterexample.reverse
    {curvature perimeter : ℝ}
    (counterexample : PositiveHingeCounterexample (I := I) (M := M)
      curvature perimeter) :
    PositiveHingeCounterexample (I := I) (M := M)
      curvature perimeter where
  vertex := counterexample.vertex
  firstPoint := counterexample.lastPoint
  lastPoint := counterexample.firstPoint
  first := counterexample.last
  last := counterexample.first
  first_unit := counterexample.last_unit
  last_unit := counterexample.first_unit
  first_endpoint := counterexample.last_endpoint
  last_endpoint := counterexample.first_endpoint
  first_positive := counterexample.last_positive
  last_positive := counterexample.first_positive
  perimeter_eq := by
    calc
      perimeter =
          dist counterexample.vertex counterexample.firstPoint +
              dist counterexample.vertex counterexample.lastPoint +
                dist counterexample.firstPoint counterexample.lastPoint :=
        counterexample.perimeter_eq
      _ = dist counterexample.vertex counterexample.lastPoint +
              dist counterexample.vertex counterexample.firstPoint +
                dist counterexample.lastPoint counterexample.firstPoint := by
        rw [dist_comm counterexample.lastPoint counterexample.firstPoint]
        ring
  violates := by
    rw [← modelHingeDistance_comm curvature
      (dist counterexample.vertex counterexample.firstPoint)
      (dist counterexample.vertex counterexample.lastPoint)
      counterexample.first counterexample.last]
    simpa only [dist_comm counterexample.lastPoint counterexample.firstPoint]
      using counterexample.violates

omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
theorem PositiveHingeCounterexample.exists_firstRadius_le_lastRadius
    {curvature perimeter : ℝ}
    (counterexample : PositiveHingeCounterexample (I := I) (M := M)
      curvature perimeter) :
    ∃ normalized : PositiveHingeCounterexample (I := I) (M := M)
        curvature perimeter,
      dist normalized.vertex normalized.firstPoint ≤
        dist normalized.vertex normalized.lastPoint := by
  by_cases horder :
      dist counterexample.vertex counterexample.firstPoint ≤
        dist counterexample.vertex counterexample.lastPoint
  · exact ⟨counterexample, horder⟩
  · exact ⟨counterexample.reverse, le_of_not_ge horder⟩

set_option maxHeartbeats 2000000 in
theorem PositiveHingeCounterexample.localRadius_le_perimeter
    [RegularSpace M] [SigmaCompactSpace M]
    (hdim : 2 ≤ Module.finrank ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    {perimeter : ℝ}
    (counterexample : PositiveHingeCounterexample (I := I) (M := M)
      (pinchingConstant (I := I) hdim cov htor) perimeter) :
    Real.pi / 2 /
        Real.sqrt (pinchingConstant (I := I) hdim cov htor) ≤
      perimeter := by
  by_contra hbound
  have hperimeterBound :
      perimeter <
        Real.pi / 2 /
          Real.sqrt (pinchingConstant (I := I) hdim cov htor) :=
    lt_of_not_ge hbound
  have hfirstLt : dist counterexample.vertex counterexample.firstPoint <
      perimeter := by
    calc
      dist counterexample.vertex counterexample.firstPoint <
          dist counterexample.vertex counterexample.firstPoint +
              dist counterexample.vertex counterexample.lastPoint +
                dist counterexample.firstPoint counterexample.lastPoint := by
        nlinarith [counterexample.last_positive,
          dist_nonneg (x := counterexample.firstPoint)
            (y := counterexample.lastPoint)]
      _ = perimeter := counterexample.perimeter_eq.symm
  have hlastLt : dist counterexample.vertex counterexample.lastPoint <
      perimeter := by
    calc
      dist counterexample.vertex counterexample.lastPoint <
          dist counterexample.vertex counterexample.firstPoint +
              dist counterexample.vertex counterexample.lastPoint +
                dist counterexample.firstPoint counterexample.lastPoint := by
        nlinarith [counterexample.first_positive,
          dist_nonneg (x := counterexample.firstPoint)
            (y := counterexample.lastPoint)]
      _ = perimeter := counterexample.perimeter_eq.symm
  have hlocal := localWeakHingeDistanceInequality
    (I := I) hdim cov htor hmet hpinch counterexample.vertex
      counterexample.first counterexample.last
      (dist counterexample.vertex counterexample.firstPoint)
      (dist counterexample.vertex counterexample.lastPoint)
      counterexample.first_unit counterexample.last_unit
      counterexample.first_positive counterexample.last_positive
      (hfirstLt.trans hperimeterBound) (hlastLt.trans hperimeterBound)
  rw [counterexample.first_endpoint, counterexample.last_endpoint] at hlocal
  exact (not_lt_of_ge hlocal) counterexample.violates

set_option maxHeartbeats 3000000 in
theorem positiveAngleGlobalWeakHingeComparison_of_counterexampleShrink
    [RegularSpace M] [SigmaCompactSpace M]
    (hdim : 2 ≤ Module.finrank ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    (hshrink :
      ∀ perimeter ∈ positiveHingeCounterexamplePerimeters
          (I := I) (M := M)
          (pinchingConstant (I := I) hdim cov htor),
        ∃ smaller ∈ positiveHingeCounterexamplePerimeters
            (I := I) (M := M)
            (pinchingConstant (I := I) hdim cov htor),
          smaller < (4 / 5 : ℝ) * perimeter) :
    PositiveAngleGlobalWeakHingeComparison (I := I) (N := M)
      (pinchingConstant (I := I) hdim cov htor) := by
  let curvature := pinchingConstant (I := I) hdim cov htor
  let localRadius := Real.pi / 2 / Real.sqrt curvature
  let bad := positiveHingeCounterexamplePerimeters
    (I := I) (M := M) curvature
  have hcurvature : 0 < curvature := by
    dsimp only [curvature]
    linarith [one_lt_pinchingConstant (I := I) hdim cov htor hpinch]
  have hlocalRadius : 0 < localRadius := by
    dsimp only [localRadius]
    positivity
  have hlower : ∀ perimeter ∈ bad, localRadius ≤ perimeter := by
    intro perimeter hperimeter
    obtain ⟨counterexample⟩ := hperimeter
    exact counterexample.localRadius_le_perimeter
      hdim cov htor hmet hpinch
  have hbad : bad = ∅ := by
    apply no_set_of_uniform_lower_bound_of_shrink bad
      hlocalRadius (by norm_num : (0 : ℝ) < 4 / 5)
      (by norm_num : (4 / 5 : ℝ) < 1) hlower
    simpa only [bad, curvature] using hshrink
  intro vertex firstPoint lastPoint first last hfirstUnit hlastUnit
    hfirstEndpoint hlastEndpoint hfirstPositive hlastPositive
    hanglePositive hanglePi
  by_contra hcomparison
  let perimeter :=
    dist vertex firstPoint + dist vertex lastPoint + dist firstPoint lastPoint
  have hcounterexample :
      Nonempty (PositiveHingeCounterexample (I := I) (M := M)
        curvature perimeter) := ⟨{
    vertex := vertex
    firstPoint := firstPoint
    lastPoint := lastPoint
    first := first
    last := last
    first_unit := hfirstUnit
    last_unit := hlastUnit
    first_endpoint := hfirstEndpoint
    last_endpoint := hlastEndpoint
    first_positive := hfirstPositive
    last_positive := hlastPositive
    perimeter_eq := rfl
    violates := by
      simpa only [curvature] using lt_of_not_ge hcomparison }⟩
  have hmem : perimeter ∈ bad := by
    change Nonempty (PositiveHingeCounterexample (I := I) (M := M)
      curvature perimeter)
    exact hcounterexample
  rw [hbad] at hmem
  exact hmem

end Submission.SphereTheorem
