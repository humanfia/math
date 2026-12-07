import Submission.MorseAttachment
import Mathlib.Topology.Category.TopCat.Limits.Pullbacks
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.ContinuousMap.Interval
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic

open scoped ContinuousMap Topology
open LeanEval.Geometry.WeakMorseInequality

namespace Submission

noncomputable section

namespace MorseModel

open CategoryTheory CategoryTheory.Limits Function Set Topology

universe u v

abbrev UnitInterval := Set.Icc (0 : ℝ) 1

structure HomotopyExtension
    {S D : Type u} {Y : Type v}
    [TopologicalSpace S] [TopologicalSpace D] [TopologicalSpace Y]
    (i : C(S, D)) (g : C(D, Y)) {h : C(S, Y)}
    (F : ContinuousMap.Homotopy (g.comp i) h) where
  endpoint : C(D, Y)
  homotopy : ContinuousMap.Homotopy g endpoint
  boundary : ∀ p : UnitInterval × S,
    homotopy (p.1, i p.2) = F p

def HasHomotopyExtensionProperty
    {S D : Type u} [TopologicalSpace S] [TopologicalSpace D]
    (i : C(S, D)) : Prop :=
  ∀ {Y : Type u} [TopologicalSpace Y] (g : C(D, Y))
    {h : C(S, Y)} (F : ContinuousMap.Homotopy (g.comp i) h),
    Nonempty (HomotopyExtension i g F)

abbrev ClosedBallCell (V : Type u) [NormedAddCommGroup V] (radius : ℝ) :=
  ↥(Metric.closedBall (0 : V) radius)

abbrev SphereCell (V : Type u) [NormedAddCommGroup V] (radius : ℝ) :=
  ↥(Metric.sphere (0 : V) radius)

def sphereCellInclusion
    {V : Type u} [NormedAddCommGroup V] (radius : ℝ) :
    C(SphereCell V radius, ClosedBallCell V radius) where
  toFun z := ⟨z.1, Metric.sphere_subset_closedBall z.2⟩
  continuous_toFun := continuous_subtype_val.subtype_mk _

def cylinderBottomInclusion
    {V : Type u} [NormedAddCommGroup V] (radius : ℝ) :
    C(SphereCell V radius, UnitInterval × SphereCell V radius) where
  toFun z := (0, z)
  continuous_toFun := continuous_const.prodMk continuous_id

abbrev BallCylinderPushout
    (V : Type u) [NormedAddCommGroup V] (radius : ℝ) :=
  pushout (TopCat.ofHom (sphereCellInclusion (V := V) radius))
    (TopCat.ofHom (cylinderBottomInclusion (V := V) radius))

def ballCylinderScale
    {V : Type u} [NormedAddCommGroup V] (radius : ℝ)
    (p : UnitInterval × ClosedBallCell V radius) : ℝ :=
  2 * radius /
    max (radius * (2 - (p.1 : ℝ))) (2 * ‖p.2.1‖)

theorem ballCylinder_denominator_pos
    {V : Type u} [NormedAddCommGroup V] {radius : ℝ} (hradius : 0 < radius)
    (p : UnitInterval × ClosedBallCell V radius) :
    0 < max (radius * (2 - (p.1 : ℝ))) (2 * ‖p.2.1‖) := by
  have htime : 0 < 2 - (p.1 : ℝ) := by linarith [p.1.2.2]
  exact (mul_pos hradius htime).trans_le (le_max_left _ _)

theorem ballCylinder_denominator_le
    {V : Type u} [NormedAddCommGroup V] {radius : ℝ} (hradius : 0 < radius)
    (p : UnitInterval × ClosedBallCell V radius) :
    max (radius * (2 - (p.1 : ℝ))) (2 * ‖p.2.1‖) ≤ 2 * radius := by
  apply max_le
  · nlinarith [p.1.2.1]
  · have hnorm : ‖p.2.1‖ ≤ radius := by
      have hp := p.2.2
      change dist p.2.1 0 ≤ radius at hp
      simpa [dist_zero_right] using hp
    linarith

theorem ballCylinderScale_one_le
    {V : Type u} [NormedAddCommGroup V] {radius : ℝ} (hradius : 0 < radius)
    (p : UnitInterval × ClosedBallCell V radius) :
    1 ≤ ballCylinderScale radius p := by
  rw [ballCylinderScale, le_div_iff₀ (ballCylinder_denominator_pos hradius p)]
  simpa using ballCylinder_denominator_le hradius p

theorem ballCylinderScale_nonneg
    {V : Type u} [NormedAddCommGroup V] {radius : ℝ} (hradius : 0 < radius)
    (p : UnitInterval × ClosedBallCell V radius) :
    0 ≤ ballCylinderScale radius p :=
  (zero_le_one.trans (ballCylinderScale_one_le hradius p))

theorem ballCylinderScale_mul_norm_le
    {V : Type u} [NormedAddCommGroup V] {radius : ℝ} (hradius : 0 < radius)
    (p : UnitInterval × ClosedBallCell V radius) :
    ballCylinderScale radius p * ‖p.2.1‖ ≤ radius := by
  let denominator :=
    max (radius * (2 - (p.1 : ℝ))) (2 * ‖p.2.1‖)
  have hdenominator : 0 < denominator := ballCylinder_denominator_pos hradius p
  have hmax : 2 * ‖p.2.1‖ ≤ denominator := le_max_right _ _
  rw [ballCylinderScale, div_mul_eq_mul_div, div_le_iff₀ hdenominator]
  dsimp [denominator] at hmax ⊢
  nlinarith

theorem ballCylinderScale_mul_time_le
    {V : Type u} [NormedAddCommGroup V] {radius : ℝ} (hradius : 0 < radius)
    (p : UnitInterval × ClosedBallCell V radius) :
    ballCylinderScale radius p * (2 - (p.1 : ℝ)) ≤ 2 := by
  let denominator :=
    max (radius * (2 - (p.1 : ℝ))) (2 * ‖p.2.1‖)
  have hdenominator : 0 < denominator := ballCylinder_denominator_pos hradius p
  have hmax : radius * (2 - (p.1 : ℝ)) ≤ denominator := le_max_left _ _
  rw [ballCylinderScale, div_mul_eq_mul_div, div_le_iff₀ hdenominator]
  dsimp [denominator] at hmax ⊢
  nlinarith

def ballCylinderPoint
    {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {radius : ℝ} (hradius : 0 < radius)
    (p : UnitInterval × ClosedBallCell V radius) : ClosedBallCell V radius :=
  ⟨ballCylinderScale radius p • p.2.1, by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (ballCylinderScale_nonneg hradius p)]
    exact ballCylinderScale_mul_norm_le hradius p⟩

def ballCylinderTime
    {V : Type u} [NormedAddCommGroup V] {radius : ℝ} (hradius : 0 < radius)
    (p : UnitInterval × ClosedBallCell V radius) : UnitInterval :=
  ⟨2 - ballCylinderScale radius p * (2 - (p.1 : ℝ)), by
    constructor
    · linarith [ballCylinderScale_mul_time_le hradius p]
    · have htime : 0 ≤ 2 - (p.1 : ℝ) := by linarith [p.1.2.2]
      have hscale := ballCylinderScale_one_le hradius p
      have hmul : 2 - (p.1 : ℝ) ≤
          ballCylinderScale radius p * (2 - (p.1 : ℝ)) := by
        nlinarith
      linarith [p.1.2.2]
  ⟩

theorem continuous_ballCylinderScale
    {V : Type u} [NormedAddCommGroup V] {radius : ℝ} (hradius : 0 < radius) :
    Continuous (ballCylinderScale (V := V) radius) := by
  have hnum : Continuous
      (fun _ : UnitInterval × ClosedBallCell V radius ↦ 2 * radius) := continuous_const
  have hden : Continuous (fun p : UnitInterval × ClosedBallCell V radius ↦
      max (radius * (2 - (p.1 : ℝ))) (2 * ‖p.2.1‖)) := by
    fun_prop
  exact hnum.div hden (fun p ↦ (ballCylinder_denominator_pos hradius p).ne')

theorem continuous_ballCylinderPoint
    {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {radius : ℝ} (hradius : 0 < radius) :
    Continuous (ballCylinderPoint (V := V) hradius) := by
  apply Continuous.subtype_mk
  exact (continuous_ballCylinderScale (V := V) hradius).smul
    (continuous_subtype_val.comp continuous_snd)

theorem continuous_ballCylinderTime
    {V : Type u} [NormedAddCommGroup V] {radius : ℝ} (hradius : 0 < radius) :
    Continuous (ballCylinderTime (V := V) hradius) := by
  apply Continuous.subtype_mk
  exact continuous_const.sub
    ((continuous_ballCylinderScale (V := V) hradius).mul
      (continuous_const.sub (continuous_subtype_val.comp continuous_fst)))

noncomputable def radialSpherePoint
    {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {radius : ℝ} (hradius : 0 < radius) (base : SphereCell V radius)
    (u : V) : SphereCell V radius := by
  classical
  exact if hu : u = 0 then base else
    ⟨(radius / ‖u‖) • u, by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (div_nonneg hradius.le (norm_nonneg u))]
      field_simp [norm_ne_zero_iff.mpr hu]
    ⟩

@[simp]
theorem radialSpherePoint_of_mem_sphere
    {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {radius : ℝ} (hradius : 0 < radius) (base : SphereCell V radius)
    (u : SphereCell V radius) : radialSpherePoint hradius base u.1 = u := by
  apply Subtype.ext
  have hnorm : ‖u.1‖ = radius := by
    have huSphere := u.2
    change dist u.1 0 = radius at huSphere
    simp only [dist_zero_right] at huSphere
    exact huSphere
  have hu : u.1 ≠ 0 := by
    intro h
    apply hradius.ne'
    simpa [h] using hnorm.symm
  simp [radialSpherePoint, hu, hnorm, hradius.ne']

theorem continuousOn_radialSpherePoint
    {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {radius : ℝ} (hradius : 0 < radius) (base : SphereCell V radius) :
    ContinuousOn (radialSpherePoint hradius base) {u : V | u ≠ 0} := by
  intro u hu
  apply ContinuousAt.continuousWithinAt
  apply (tendsto_subtype_rng).2
  have hnorm : ContinuousAt (fun v : V => ‖v‖) u := continuous_norm.continuousAt
  have hdiv : ContinuousAt (fun v : V => radius / ‖v‖) u :=
    continuousAt_const.div hnorm (norm_ne_zero_iff.mpr hu)
  have hformula : (fun v : V => (radialSpherePoint hradius base v).1) =ᶠ[𝓝 u]
      fun v => (radius / ‖v‖) • v := by
    filter_upwards [eventually_ne_nhds hu] with v hv
    simp [radialSpherePoint, hv]
  exact (hdiv.smul continuousAt_id).congr_of_eventuallyEq hformula

noncomputable def ballCylinderBottomMap
    {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {radius : ℝ} (hradius : 0 < radius)
    (p : UnitInterval × ClosedBallCell V radius) : BallCylinderPushout V radius :=
  pushout.inl (TopCat.ofHom (sphereCellInclusion (V := V) radius))
    (TopCat.ofHom (cylinderBottomInclusion (V := V) radius))
    (ballCylinderPoint hradius p)

noncomputable def ballCylinderSideMap
    {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {radius : ℝ} (hradius : 0 < radius) (base : SphereCell V radius)
    (p : UnitInterval × ClosedBallCell V radius) : BallCylinderPushout V radius :=
  pushout.inr (TopCat.ofHom (sphereCellInclusion (V := V) radius))
    (TopCat.ofHom (cylinderBottomInclusion (V := V) radius))
    (ballCylinderTime hradius p, radialSpherePoint hradius base p.2.1)

theorem continuous_ballCylinderBottomMap
    {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {radius : ℝ} (hradius : 0 < radius) :
    Continuous (ballCylinderBottomMap (V := V) hradius) :=
  (pushout.inl (TopCat.ofHom (sphereCellInclusion (V := V) radius))
      (TopCat.ofHom (cylinderBottomInclusion (V := V) radius))).hom.continuous.comp
    (continuous_ballCylinderPoint hradius)

theorem continuousOn_ballCylinderSideMap
    {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {radius : ℝ} (hradius : 0 < radius) (base : SphereCell V radius) :
    ContinuousOn (ballCylinderSideMap hradius base)
      {p : UnitInterval × ClosedBallCell V radius |
        radius * (2 - (p.1 : ℝ)) ≤ 2 * ‖p.2.1‖} := by
  have hnonzero : MapsTo
      (fun p : UnitInterval × ClosedBallCell V radius => p.2.1)
      {p : UnitInterval × ClosedBallCell V radius |
        radius * (2 - (p.1 : ℝ)) ≤ 2 * ‖p.2.1‖}
      {u : V | u ≠ 0} := by
    intro p hp
    have htime : 0 < 2 - (p.1 : ℝ) := by linarith [p.1.2.2]
    have hpositive : 0 < radius * (2 - (p.1 : ℝ)) := mul_pos hradius htime
    change radius * (2 - (p.1 : ℝ)) ≤ 2 * ‖p.2.1‖ at hp
    exact norm_pos_iff.mp (by
      have : 0 < 2 * ‖p.2.1‖ := hpositive.trans_le hp
      nlinarith)
  have hsphere : ContinuousOn
      (fun p : UnitInterval × ClosedBallCell V radius =>
        radialSpherePoint hradius base p.2.1)
      {p : UnitInterval × ClosedBallCell V radius |
        radius * (2 - (p.1 : ℝ)) ≤ 2 * ‖p.2.1‖} :=
    (continuousOn_radialSpherePoint hradius base).comp
      (continuous_subtype_val.comp continuous_snd).continuousOn hnonzero
  exact (pushout.inr (TopCat.ofHom (sphereCellInclusion (V := V) radius))
      (TopCat.ofHom (cylinderBottomInclusion (V := V) radius))).hom.continuous.continuousOn.comp
    ((continuous_ballCylinderTime hradius).continuousOn.prodMk hsphere) (mapsTo_univ _ _)

theorem ballCylinderMaps_eq_of_boundary
    {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {radius : ℝ} (hradius : 0 < radius) (base : SphereCell V radius)
    (p : UnitInterval × ClosedBallCell V radius)
    (hp : 2 * ‖p.2.1‖ = radius * (2 - (p.1 : ℝ))) :
    ballCylinderBottomMap hradius p = ballCylinderSideMap hradius base p := by
  have htime : 0 < 2 - (p.1 : ℝ) := by linarith [p.1.2.2]
  have hnorm : 0 < ‖p.2.1‖ := by nlinarith [hradius]
  have hscale : ballCylinderScale radius p = radius / ‖p.2.1‖ := by
    rw [ballCylinderScale, max_eq_left hp.le]
    field_simp [hnorm.ne']
    exact hp
  let spherePoint := radialSpherePoint hradius base p.2.1
  have hspherePoint : spherePoint.1 = ballCylinderPoint hradius p := by
    change (radialSpherePoint hradius base p.2.1).1 =
      (ballCylinderPoint hradius p).1
    simp [radialSpherePoint, norm_pos_iff.mp hnorm, ballCylinderPoint, hscale]
  have hballPoint : sphereCellInclusion radius spherePoint = ballCylinderPoint hradius p :=
    Subtype.ext hspherePoint
  have htimeZero : ballCylinderTime hradius p = 0 := by
    apply Subtype.ext
    change 2 - ballCylinderScale radius p * (2 - (p.1 : ℝ)) = 0
    rw [hscale]
    field_simp [hnorm.ne']
    nlinarith
  have hcondition := ConcreteCategory.congr_hom
    (pushout.condition
      (f := TopCat.ofHom (sphereCellInclusion (V := V) radius))
      (g := TopCat.ofHom (cylinderBottomInclusion (V := V) radius))) spherePoint
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hcondition
  unfold ballCylinderBottomMap ballCylinderSideMap
  rw [← hballPoint, htimeZero]
  change pushout.inl (TopCat.ofHom (sphereCellInclusion (V := V) radius))
      (TopCat.ofHom (cylinderBottomInclusion (V := V) radius))
      (sphereCellInclusion radius spherePoint) =
    pushout.inr (TopCat.ofHom (sphereCellInclusion (V := V) radius))
      (TopCat.ofHom (cylinderBottomInclusion (V := V) radius))
      (cylinderBottomInclusion radius spherePoint)
  exact hcondition

noncomputable def ballCylinderRetraction
    {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {radius : ℝ} (hradius : 0 < radius) (base : SphereCell V radius) :
    C(UnitInterval × ClosedBallCell V radius, BallCylinderPushout V radius) where
  toFun p := if 2 * ‖p.2.1‖ ≤ radius * (2 - (p.1 : ℝ)) then
      ballCylinderBottomMap hradius p
    else ballCylinderSideMap hradius base p
  continuous_toFun := continuous_if_le
    (by fun_prop) (by fun_prop)
    (continuous_ballCylinderBottomMap hradius).continuousOn
    (continuousOn_ballCylinderSideMap hradius base)
    (fun p hp => ballCylinderMaps_eq_of_boundary hradius base p hp)

theorem ballCylinderScale_zero
    {V : Type u} [NormedAddCommGroup V] {radius : ℝ} (hradius : 0 < radius)
    (z : ClosedBallCell V radius) : ballCylinderScale radius (0, z) = 1 := by
  have hz := z.2
  change dist z.1 0 ≤ radius at hz
  have hnorm : ‖z.1‖ ≤ radius := by simpa [dist_zero_right] using hz
  rw [ballCylinderScale]
  simp only [UnitInterval, Set.Icc.coe_zero, sub_zero]
  rw [max_eq_left (by nlinarith)]
  field_simp [hradius.ne']

theorem ballCylinderPoint_zero
    {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {radius : ℝ} (hradius : 0 < radius) (z : ClosedBallCell V radius) :
    ballCylinderPoint hradius (0, z) = z := by
  apply Subtype.ext
  simp [ballCylinderPoint, ballCylinderScale_zero hradius z]

theorem ballCylinderRetraction_zero
    {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {radius : ℝ} (hradius : 0 < radius) (base : SphereCell V radius)
    (z : ClosedBallCell V radius) :
    ballCylinderRetraction hradius base (0, z) =
      pushout.inl (TopCat.ofHom (sphereCellInclusion (V := V) radius))
        (TopCat.ofHom (cylinderBottomInclusion (V := V) radius)) z := by
  have hz := z.2
  change dist z.1 0 ≤ radius at hz
  have hnorm : ‖z.1‖ ≤ radius := by simpa [dist_zero_right] using hz
  rw [ballCylinderRetraction]
  simp only [ContinuousMap.coe_mk]
  rw [if_pos (by simp only [UnitInterval, Set.Icc.coe_zero]; nlinarith)]
  simp [ballCylinderBottomMap, ballCylinderPoint_zero hradius z]

theorem ballCylinderScale_sphere
    {V : Type u} [NormedAddCommGroup V] {radius : ℝ} (hradius : 0 < radius)
    (t : UnitInterval) (z : SphereCell V radius) :
    ballCylinderScale radius (t, sphereCellInclusion radius z) = 1 := by
  have hz := z.2
  change dist z.1 0 = radius at hz
  have hnorm : ‖z.1‖ = radius := by
    simpa only [dist_zero_right] using hz
  change 2 * radius /
    max (radius * (2 - (t : ℝ))) (2 * ‖z.1‖) = 1
  rw [hnorm]
  rw [max_eq_right (by nlinarith [t.2.1])]
  field_simp [hradius.ne']

theorem ballCylinderTime_sphere
    {V : Type u} [NormedAddCommGroup V] {radius : ℝ} (hradius : 0 < radius)
    (t : UnitInterval) (z : SphereCell V radius) :
    ballCylinderTime hradius (t, sphereCellInclusion radius z) = t := by
  apply Subtype.ext
  simp [ballCylinderTime, ballCylinderScale_sphere hradius t z]

theorem ballCylinderRetraction_sphere
    {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {radius : ℝ} (hradius : 0 < radius) (base : SphereCell V radius)
    (t : UnitInterval) (z : SphereCell V radius) :
    ballCylinderRetraction hradius base (t, sphereCellInclusion radius z) =
      pushout.inr (TopCat.ofHom (sphereCellInclusion (V := V) radius))
        (TopCat.ofHom (cylinderBottomInclusion (V := V) radius)) (t, z) := by
  have hz := z.2
  change dist z.1 0 = radius at hz
  have hnorm : ‖z.1‖ = radius := by
    simpa only [dist_zero_right] using hz
  by_cases ht : (t : ℝ) = 0
  · have htSubtype : t = 0 := Subtype.ext ht
    subst t
    rw [ballCylinderRetraction_zero hradius base]
    have hcondition := ConcreteCategory.congr_hom
      (pushout.condition
        (f := TopCat.ofHom (sphereCellInclusion (V := V) radius))
        (g := TopCat.ofHom (cylinderBottomInclusion (V := V) radius))) z
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hcondition
    exact hcondition
  · have htpos : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht)
    rw [ballCylinderRetraction]
    simp only [ContinuousMap.coe_mk]
    have hif : ¬2 * ‖(sphereCellInclusion radius z).1‖ ≤
        radius * (2 - (t : ℝ)) := by
      change ¬2 * ‖z.1‖ ≤ radius * (2 - (t : ℝ))
      rw [hnorm]
      nlinarith [hradius]
    rw [if_neg hif]
    change pushout.inr (TopCat.ofHom (sphereCellInclusion (V := V) radius))
        (TopCat.ofHom (cylinderBottomInclusion (V := V) radius))
        (ballCylinderTime hradius (t, sphereCellInclusion radius z),
          radialSpherePoint hradius base z.1) = _
    rw [ballCylinderTime_sphere hradius t z,
      radialSpherePoint_of_mem_sphere hradius base z]

noncomputable def sphereCellHomotopyExtension
    {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Y : Type u} [TopologicalSpace Y] {radius : ℝ}
    (hradius : 0 < radius) (base : SphereCell V radius)
    (g : C(ClosedBallCell V radius, Y)) {h : C(SphereCell V radius, Y)}
    (F : ContinuousMap.Homotopy (g.comp (sphereCellInclusion radius)) h) :
    HomotopyExtension (sphereCellInclusion radius) g F := by
  let condition :
      TopCat.ofHom (sphereCellInclusion (V := V) radius) ≫ TopCat.ofHom g =
        TopCat.ofHom (cylinderBottomInclusion (V := V) radius) ≫
          TopCat.ofHom F.toContinuousMap := by
    apply ConcreteCategory.hom_ext
    intro z
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
    change g (sphereCellInclusion radius z) = F (0, z)
    exact (F.map_zero_left z).symm
  let desc : BallCylinderPushout V radius ⟶ TopCat.of Y :=
    pushout.desc (TopCat.ofHom g) (TopCat.ofHom F.toContinuousMap) condition
  let total : C(UnitInterval × ClosedBallCell V radius, Y) :=
    desc.hom.comp (ballCylinderRetraction hradius base)
  let endpoint : C(ClosedBallCell V radius, Y) := {
    toFun := fun z => total (1, z)
    continuous_toFun := total.continuous.comp (continuous_const.prodMk continuous_id)
  }
  let extension : ContinuousMap.Homotopy g endpoint := {
    toFun := total
    continuous_toFun := total.continuous
    map_zero_left := by
      intro z
      change desc (ballCylinderRetraction hradius base (0, z)) = g z
      rw [ballCylinderRetraction_zero hradius base]
      exact ConcreteCategory.congr_hom
        (pushout.inl_desc (TopCat.ofHom g) (TopCat.ofHom F.toContinuousMap) condition) z
    map_one_left := by
      intro z
      rfl
  }
  exact {
    endpoint := endpoint
    homotopy := extension
    boundary := by
      intro p
      change desc (ballCylinderRetraction hradius base
        (p.1, sphereCellInclusion radius p.2)) = F p
      rw [ballCylinderRetraction_sphere hradius base]
      exact ConcreteCategory.congr_hom
        (pushout.inr_desc (TopCat.ofHom g) (TopCat.ofHom F.toContinuousMap) condition) p
  }

theorem sphereCellInclusion_hasHomotopyExtensionProperty
    {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {radius : ℝ} (hradius : 0 < radius) (base : SphereCell V radius) :
    HasHomotopyExtensionProperty (sphereCellInclusion (V := V) radius) := by
  intro Y _ g h F
  exact ⟨sphereCellHomotopyExtension hradius base g F⟩

theorem emptyDomain_hasHomotopyExtensionProperty
    {S D : Type u} [TopologicalSpace S] [TopologicalSpace D]
    (i : C(S, D)) [IsEmpty S] : HasHomotopyExtensionProperty i := by
  intro Y _ g h F
  exact ⟨{
    endpoint := g
    homotopy := ContinuousMap.Homotopy.refl g
    boundary := fun p => isEmptyElim p.2
  }⟩

open MorseAttachment MorseFiltration MorseFlow MorseHandle

def cellCoreDiskHomeomorphClosedBall
    (index coindex : ℕ) (radius : ℝ) :
    ↥(cellCoreDisk index coindex radius) ≃ₜ ClosedBallCell (NegativeSpace index) radius where
  toFun z := ⟨z.1.1, z.2.1⟩
  invFun u := ⟨(u.1, 0), ⟨u.2, by simp⟩⟩
  left_inv z := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · simpa using z.2.2.symm
  right_inv _ := rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_fst.comp continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.prodMk continuous_const

def cellCoreBoundaryHomeomorphSphere
    (index coindex : ℕ) (radius : ℝ) :
    ↥(cellCoreBoundary index coindex radius) ≃ₜ SphereCell (NegativeSpace index) radius where
  toFun z := ⟨z.1.1, z.2.1⟩
  invFun u := ⟨(u.1, 0), ⟨u.2, by simp⟩⟩
  left_inv z := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · simpa using z.2.2.symm
  right_inv _ := rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_fst.comp continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.prodMk continuous_const

theorem cellCoreHomeomorph_boundary_commutes
    (index coindex : ℕ) (radius : ℝ)
    (z : ↥(cellCoreBoundary index coindex radius)) :
    cellCoreDiskHomeomorphClosedBall index coindex radius
        ⟨z.1, by
          rcases z.2 with ⟨hz, hzero⟩
          exact ⟨Metric.sphere_subset_closedBall hz, hzero⟩⟩ =
      sphereCellInclusion radius
        (cellCoreBoundaryHomeomorphSphere index coindex radius z) := rfl

theorem sphereCell_zero_isEmpty
    {radius : ℝ} (hradius : 0 < radius) :
    IsEmpty (SphereCell (NegativeSpace 0) radius) := by
  constructor
  intro z
  have hz := z.2
  change dist z.1 0 = radius at hz
  have hzero : z.1 = 0 := Subsingleton.elim _ _
  rw [hzero, dist_self] at hz
  exact hradius.ne' hz.symm

noncomputable def sphereCellPointOfPositiveIndex
    (index : ℕ) (radius : ℝ) (hindex : 0 < index) (hradius : 0 < radius) :
    SphereCell (NegativeSpace index) radius := by
  let first : Fin index := ⟨0, hindex⟩
  refine ⟨EuclideanSpace.single first radius, ?_⟩
  rw [Metric.mem_sphere, dist_zero_right, PiLp.norm_single, Real.norm_eq_abs,
    abs_of_pos hradius]

theorem homeomorphicHomotopyExtensionProperty
    {S D S' D' : Type u}
    [TopologicalSpace S] [TopologicalSpace D]
    [TopologicalSpace S'] [TopologicalSpace D']
    (i : C(S, D)) (i' : C(S', D'))
    (source : S ≃ₜ S') (target : D ≃ₜ D')
    (commutes : ∀ s, target (i s) = i' (source s))
    (hep : HasHomotopyExtensionProperty i') :
    HasHomotopyExtensionProperty i := by
  intro Y _ g h F
  let transformedBase : C(D', Y) := g.comp target.symm
  let transformedTarget : C(S', Y) := h.comp source.symm
  let transformedHomotopy : ContinuousMap.Homotopy
      (transformedBase.comp i') transformedTarget := {
    toFun := fun p => F (p.1, source.symm p.2)
    continuous_toFun := F.continuous.comp
      (continuous_fst.prodMk (source.symm.continuous.comp continuous_snd))
    map_zero_left := by
      intro s
      change F (0, source.symm s) = g (target.symm (i' s))
      calc
        F (0, source.symm s) = g (i (source.symm s)) := F.map_zero_left _
        _ = g (target.symm (i' s)) := by
          congr 1
          apply target.injective
          rw [commutes]
          simp
    map_one_left := by
      intro s
      change F (1, source.symm s) = h (source.symm s)
      exact F.map_one_left _
  }
  let transformedExtension := Classical.choice (hep transformedBase transformedHomotopy)
  let endpoint : C(D, Y) := transformedExtension.endpoint.comp target
  let pulledHomotopy :=
    transformedExtension.homotopy.compContinuousMap (target : C(D, D'))
  have initial_eq : transformedBase.comp (target : C(D, D')) = g := by
    ext d
    simp [transformedBase]
  let homotopy : ContinuousMap.Homotopy g endpoint :=
    pulledHomotopy.cast initial_eq rfl
  exact ⟨{
    endpoint := endpoint
    homotopy := homotopy
    boundary := by
      intro p
      change transformedExtension.homotopy (p.1, target (i p.2)) = F p
      rw [commutes p.2]
      rw [transformedExtension.boundary (p.1, source p.2)]
      change F (p.1, source.symm (source p.2)) = F p
      rw [source.symm_apply_apply]
  }⟩

variable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {f : M → ℝ} {data : CriticalValueFiltration I f} {c : data.CriticalValue}

noncomputable def criticalCellBoundaryInclusion
    (family : SimultaneousLocalAttachments I f data c)
    (x : CriticalFiber I f data c) :
    C(family.CriticalCellBoundary x, family.CriticalCell x) where
  toFun := family.boundaryAsCell x
  continuous_toFun := family.continuous_boundaryAsCell x

theorem criticalCellBoundaryInclusion_hasHomotopyExtensionProperty
    (family : SimultaneousLocalAttachments I f data c)
    (x : CriticalFiber I f data c) :
    HasHomotopyExtensionProperty (criticalCellBoundaryInclusion family x) := by
  let index := morseIndex I f x.1
  let coindex := Module.finrank ℝ E - index
  let radius := (family.attachments x).radius
  have hradius : 0 < radius := (family.attachments x).radius_pos
  let source : family.CriticalCellBoundary x ≃ₜ
      SphereCell (NegativeSpace index) radius :=
    cellCoreBoundaryHomeomorphSphere index coindex radius
  let target : family.CriticalCell x ≃ₜ
      ClosedBallCell (NegativeSpace index) radius :=
    cellCoreDiskHomeomorphClosedBall index coindex radius
  rcases isEmpty_or_nonempty (family.CriticalCellBoundary x) with hempty | hnonempty
  · letI : IsEmpty (family.CriticalCellBoundary x) := hempty
    intro Y _ g h F
    exact ⟨{
      endpoint := g
      homotopy := ContinuousMap.Homotopy.refl g
      boundary := fun p => isEmptyElim p.2
    }⟩
  · let base : SphereCell (NegativeSpace index) radius :=
      source (Classical.choice hnonempty)
    apply homeomorphicHomotopyExtensionProperty
      (criticalCellBoundaryInclusion family x)
      (sphereCellInclusion (V := NegativeSpace index) radius) source target
    · intro z
      rfl
    · exact sphereCellInclusion_hasHomotopyExtensionProperty hradius base

noncomputable def sigmaInclusion
    {ι : Type u} {S D : ι → Type u}
    [∀ j, TopologicalSpace (S j)] [∀ j, TopologicalSpace (D j)]
    (maps : ∀ j, C(S j, D j)) : C((Σ j, S j), Σ j, D j) where
  toFun z := ⟨z.1, maps z.1 z.2⟩
  continuous_toFun := continuous_sigma fun j =>
    continuous_sigmaMk.comp (maps j).continuous

theorem sigmaInclusion_hasHomotopyExtensionProperty
    {ι : Type u} {S D : ι → Type u}
    [∀ j, TopologicalSpace (S j)] [∀ j, TopologicalSpace (D j)]
    (maps : ∀ j, C(S j, D j))
    (hep : ∀ j, HasHomotopyExtensionProperty (maps j)) :
    HasHomotopyExtensionProperty (sigmaInclusion maps) := by
  intro Y _ g h F
  let componentBase (j : ι) : C(D j, Y) := g.comp (ContinuousMap.sigmaMk j)
  let componentTarget (j : ι) : C(S j, Y) := h.comp (ContinuousMap.sigmaMk j)
  let componentHomotopy (j : ι) : ContinuousMap.Homotopy
      ((componentBase j).comp (maps j)) (componentTarget j) := {
    toFun := fun p => F (p.1, ⟨j, p.2⟩)
    continuous_toFun := F.continuous.comp
      (continuous_fst.prodMk (continuous_sigmaMk.comp continuous_snd))
    map_zero_left := by
      intro s
      change F (0, ⟨j, s⟩) = g ⟨j, maps j s⟩
      exact F.map_zero_left ⟨j, s⟩
    map_one_left := by
      intro s
      change F (1, ⟨j, s⟩) = h ⟨j, s⟩
      exact F.map_one_left ⟨j, s⟩
  }
  let componentExtension (j : ι) :=
    Classical.choice (hep j (componentBase j) (componentHomotopy j))
  let endpoint : C((Σ j, D j), Y) := {
    toFun := fun z => (componentExtension z.1).endpoint z.2
    continuous_toFun := continuous_sigma fun j =>
      (componentExtension j).endpoint.continuous
  }
  have rearrange_continuous : Continuous
      (fun p : UnitInterval × (Σ j, D j) => ⟨p.2.1, (p.1, p.2.2)⟩ :
        UnitInterval × (Σ j, D j) → Σ j, UnitInterval × D j) := by
    have fiberSwap : Continuous
        (fun q : Σ j, D j × UnitInterval => ⟨q.1, (q.2.2, q.2.1)⟩ :
          (Σ j, D j × UnitInterval) → Σ j, UnitInterval × D j) :=
      continuous_sigma fun _ => continuous_sigmaMk.comp
        (continuous_snd.prodMk continuous_fst)
    exact fiberSwap.comp
      ((Homeomorph.sigmaProdDistrib (X := D) (Y := UnitInterval)).continuous.comp
        (Homeomorph.prodComm UnitInterval (Σ j, D j)).continuous)
  let homotopy : ContinuousMap.Homotopy g endpoint := {
    toFun := fun p => (componentExtension p.2.1).homotopy (p.1, p.2.2)
    continuous_toFun := by
      let assembled : (Σ j, UnitInterval × D j) → Y :=
        fun q => (componentExtension q.1).homotopy q.2
      have assembled_continuous : Continuous assembled :=
        continuous_sigma fun j => (componentExtension j).homotopy.continuous
      exact assembled_continuous.comp rearrange_continuous
    map_zero_left := by
      intro z
      exact (componentExtension z.1).homotopy.map_zero_left z.2
    map_one_left := by
      intro z
      exact (componentExtension z.1).homotopy.map_one_left z.2
  }
  exact ⟨{
    endpoint := endpoint
    homotopy := homotopy
    boundary := by
      rintro ⟨t, ⟨j, s⟩⟩
      exact (componentExtension j).boundary (t, s)
  }⟩

theorem boundaryToCells_hasHomotopyExtensionProperty
    (family : SimultaneousLocalAttachments I f data c) :
    HasHomotopyExtensionProperty family.boundaryToCells := by
  change HasHomotopyExtensionProperty
    (sigmaInclusion (fun x => criticalCellBoundaryInclusion family x))
  exact sigmaInclusion_hasHomotopyExtensionProperty
    (fun x => criticalCellBoundaryInclusion family x)
    (fun x => criticalCellBoundaryInclusion_hasHomotopyExtensionProperty family x)

abbrev AttachmentPushout
    {S A D : Type u} [TopologicalSpace S] [TopologicalSpace A] [TopologicalSpace D]
    (a : C(S, A)) (i : C(S, D)) :=
  pushout (TopCat.ofHom a) (TopCat.ofHom i)

def sumAttachingLeft
    {S A D : Type u} [TopologicalSpace S] [TopologicalSpace A] [TopologicalSpace D]
    (a : C(S, A)) : C(S, A ⊕ D) where
  toFun s := Sum.inl (a s)
  continuous_toFun := continuous_inl.comp a.continuous

def sumAttachingRight
    {S A D : Type u} [TopologicalSpace S] [TopologicalSpace A] [TopologicalSpace D]
    (i : C(S, D)) : C(S, A ⊕ D) where
  toFun s := Sum.inr (i s)
  continuous_toFun := continuous_inr.comp i.continuous

noncomputable def sumToAttachmentPushout
    {S A D : Type u} [TopologicalSpace S] [TopologicalSpace A] [TopologicalSpace D]
    (a : C(S, A)) (i : C(S, D)) : C(A ⊕ D, AttachmentPushout a i) where
  toFun
    | Sum.inl x => pushout.inl (TopCat.ofHom a) (TopCat.ofHom i) x
    | Sum.inr y => pushout.inr (TopCat.ofHom a) (TopCat.ofHom i) y
  continuous_toFun := continuous_sum_dom.mpr
    ⟨(pushout.inl (TopCat.ofHom a) (TopCat.ofHom i)).hom.continuous,
      (pushout.inr (TopCat.ofHom a) (TopCat.ofHom i)).hom.continuous⟩

noncomputable def attachmentPushoutCofork
    {S A D : Type u} [TopologicalSpace S] [TopologicalSpace A] [TopologicalSpace D]
    (a : C(S, A)) (i : C(S, D)) :
    Cofork (TopCat.ofHom (sumAttachingLeft (D := D) a))
      (TopCat.ofHom (sumAttachingRight (A := A) i)) :=
  Cofork.ofπ (TopCat.ofHom (sumToAttachmentPushout a i)) (by
    ext s
    exact ConcreteCategory.congr_hom
      (pushout.condition (f := TopCat.ofHom a) (g := TopCat.ofHom i)) s)

noncomputable def attachmentPushoutCoforkIsColimit
    {S A D : Type u} [TopologicalSpace S] [TopologicalSpace A] [TopologicalSpace D]
    (a : C(S, A)) (i : C(S, D)) :
    IsColimit (attachmentPushoutCofork a i) := by
  apply Cofork.IsColimit.mk'
  intro s
  let left : TopCat.of A ⟶ s.pt := TopCat.ofHom {
    toFun := fun x => s.π (Sum.inl x)
    continuous_toFun := s.π.hom.continuous.comp continuous_inl
  }
  let right : TopCat.of D ⟶ s.pt := TopCat.ofHom {
    toFun := fun x => s.π (Sum.inr x)
    continuous_toFun := s.π.hom.continuous.comp continuous_inr
  }
  have condition : TopCat.ofHom a ≫ left = TopCat.ofHom i ≫ right := by
    apply ConcreteCategory.hom_ext
    intro x
    have h := ConcreteCategory.congr_hom s.condition x
    simpa [left, right, sumAttachingLeft, sumAttachingRight,
      ConcreteCategory.comp_apply] using h
  let desc := pushout.desc left right condition
  refine ⟨desc, ?_, ?_⟩
  · apply ConcreteCategory.hom_ext
    intro x
    cases x with
    | inl x =>
        change desc (pushout.inl (TopCat.ofHom a) (TopCat.ofHom i) x) = s.π (Sum.inl x)
        exact ConcreteCategory.congr_hom (pushout.inl_desc left right condition) x
    | inr x =>
        change desc (pushout.inr (TopCat.ofHom a) (TopCat.ofHom i) x) = s.π (Sum.inr x)
        exact ConcreteCategory.congr_hom (pushout.inr_desc left right condition) x
  · intro m hm
    apply pushout.hom_ext
    · apply ConcreteCategory.hom_ext
      intro x
      have h := ConcreteCategory.congr_hom hm (Sum.inl x)
      change m (pushout.inl (TopCat.ofHom a) (TopCat.ofHom i) x) =
        s.π (Sum.inl x) at h
      calc
        m (pushout.inl (TopCat.ofHom a) (TopCat.ofHom i) x) = s.π (Sum.inl x) := h
        _ = desc (pushout.inl (TopCat.ofHom a) (TopCat.ofHom i) x) :=
          (ConcreteCategory.congr_hom (pushout.inl_desc left right condition) x).symm
    · apply ConcreteCategory.hom_ext
      intro x
      have h := ConcreteCategory.congr_hom hm (Sum.inr x)
      change m (pushout.inr (TopCat.ofHom a) (TopCat.ofHom i) x) =
        s.π (Sum.inr x) at h
      calc
        m (pushout.inr (TopCat.ofHom a) (TopCat.ofHom i) x) = s.π (Sum.inr x) := h
        _ = desc (pushout.inr (TopCat.ofHom a) (TopCat.ofHom i) x) :=
          (ConcreteCategory.congr_hom (pushout.inr_desc left right condition) x).symm

theorem isQuotientMap_sumToAttachmentPushout
    {S A D : Type u} [TopologicalSpace S] [TopologicalSpace A] [TopologicalSpace D]
    (a : C(S, A)) (i : C(S, D)) :
    IsQuotientMap (sumToAttachmentPushout a i) :=
  TopCat.isQuotientMap_of_isColimit_cofork
    (attachmentPushoutCofork a i) (attachmentPushoutCoforkIsColimit a i)

noncomputable def pushoutHomotopyDesc
    {S A D X : Type u}
    [TopologicalSpace S] [TopologicalSpace A] [TopologicalSpace D]
    [TopologicalSpace X]
    (a : C(S, A)) (i : C(S, D))
    {fA₀ fA₁ : C(A, X)} {fD₀ fD₁ : C(D, X)}
    (FA : ContinuousMap.Homotopy fA₀ fA₁)
    (FD : ContinuousMap.Homotopy fD₀ fD₁)
    (condition₀ : TopCat.ofHom a ≫ TopCat.ofHom fA₀ =
      TopCat.ofHom i ≫ TopCat.ofHom fD₀)
    (condition₁ : TopCat.ofHom a ≫ TopCat.ofHom fA₁ =
      TopCat.ofHom i ≫ TopCat.ofHom fD₁)
    (boundary : ∀ p : UnitInterval × S,
      FA (p.1, a p.2) = FD (p.1, i p.2)) :
    ContinuousMap.Homotopy
      (pushout.desc (TopCat.ofHom fA₀) (TopCat.ofHom fD₀) condition₀).hom
      (pushout.desc (TopCat.ofHom fA₁) (TopCat.ofHom fD₁) condition₁).hom := by
  let leftAt (t : UnitInterval) : C(A, X) := {
    toFun := fun x => FA (t, x)
    continuous_toFun := FA.continuous.comp (continuous_const.prodMk continuous_id)
  }
  let rightAt (t : UnitInterval) : C(D, X) := {
    toFun := fun x => FD (t, x)
    continuous_toFun := FD.continuous.comp (continuous_const.prodMk continuous_id)
  }
  have conditionAt (t : UnitInterval) :
      TopCat.ofHom a ≫ TopCat.ofHom (leftAt t) =
        TopCat.ofHom i ≫ TopCat.ofHom (rightAt t) := by
    apply ConcreteCategory.hom_ext
    intro s
    exact boundary (t, s)
  let descAt (t : UnitInterval) :
      AttachmentPushout a i ⟶ TopCat.of X :=
    pushout.desc (TopCat.ofHom (leftAt t)) (TopCat.ofHom (rightAt t))
      (conditionAt t)
  let toFun : UnitInterval × AttachmentPushout a i → X :=
    fun p => descAt p.1 p.2
  let split : (UnitInterval × A) ⊕ (UnitInterval × D) → X
    | Sum.inl p => FA p
    | Sum.inr p => FD p
  have split_continuous : Continuous split := continuous_sum_dom.mpr
    ⟨FA.continuous, FD.continuous⟩
  have raw_continuous : Continuous fun p : UnitInterval × (A ⊕ D) =>
      split (Homeomorph.prodSumDistrib p) :=
    split_continuous.comp Homeomorph.prodSumDistrib.continuous
  have toFun_comp (p : UnitInterval × (A ⊕ D)) :
      toFun (p.1, sumToAttachmentPushout a i p.2) =
        split (Homeomorph.prodSumDistrib p) := by
    rcases p with ⟨t, x⟩
    cases x with
    | inl x =>
        dsimp [toFun, sumToAttachmentPushout, split]
        change descAt t
            (pushout.inl (TopCat.ofHom a) (TopCat.ofHom i) x) = FA (t, x)
        exact ConcreteCategory.congr_hom
          (pushout.inl_desc (TopCat.ofHom (leftAt t))
            (TopCat.ofHom (rightAt t)) (conditionAt t)) x
    | inr x =>
        dsimp [toFun, sumToAttachmentPushout, split]
        change descAt t
            (pushout.inr (TopCat.ofHom a) (TopCat.ofHom i) x) = FD (t, x)
        exact ConcreteCategory.congr_hom
          (pushout.inr_desc (TopCat.ofHom (leftAt t))
            (TopCat.ofHom (rightAt t)) (conditionAt t)) x
  have toFun_continuous : Continuous toFun :=
    (isQuotientMap_sumToAttachmentPushout a i).continuous_lift_prod_right (by
      convert raw_continuous using 1
      funext p
      exact toFun_comp p)
  refine {
    toFun := toFun
    continuous_toFun := toFun_continuous
    map_zero_left := ?_
    map_one_left := ?_
  }
  · intro p
    change descAt 0 p = _
    let source := pushout.desc (TopCat.ofHom fA₀) (TopCat.ofHom fD₀) condition₀
    have hdesc : descAt 0 = source := by
      apply pushout.hom_ext
      · apply ConcreteCategory.hom_ext
        intro x
        rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
        calc
          descAt 0 (pushout.inl (TopCat.ofHom a) (TopCat.ofHom i) x) = fA₀ x :=
            by
              have h := ConcreteCategory.congr_hom
                (pushout.inl_desc (TopCat.ofHom (leftAt 0))
                  (TopCat.ofHom (rightAt 0)) (conditionAt 0)) x
              rw [ConcreteCategory.comp_apply] at h
              simpa [descAt, leftAt] using h
          _ = source (pushout.inl (TopCat.ofHom a) (TopCat.ofHom i) x) :=
            (ConcreteCategory.congr_hom
              (pushout.inl_desc (TopCat.ofHom fA₀) (TopCat.ofHom fD₀) condition₀) x).symm
      · apply ConcreteCategory.hom_ext
        intro x
        rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
        calc
          descAt 0 (pushout.inr (TopCat.ofHom a) (TopCat.ofHom i) x) = fD₀ x :=
            by
              have h := ConcreteCategory.congr_hom
                (pushout.inr_desc (TopCat.ofHom (leftAt 0))
                  (TopCat.ofHom (rightAt 0)) (conditionAt 0)) x
              rw [ConcreteCategory.comp_apply] at h
              simpa [descAt, rightAt] using h
          _ = source (pushout.inr (TopCat.ofHom a) (TopCat.ofHom i) x) :=
            (ConcreteCategory.congr_hom
              (pushout.inr_desc (TopCat.ofHom fA₀) (TopCat.ofHom fD₀) condition₀) x).symm
    exact ConcreteCategory.congr_hom hdesc p

  · intro p
    change descAt 1 p = _
    let target := pushout.desc (TopCat.ofHom fA₁) (TopCat.ofHom fD₁) condition₁
    have hdesc : descAt 1 = target := by
      apply pushout.hom_ext
      · apply ConcreteCategory.hom_ext
        intro x
        rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
        calc
          descAt 1 (pushout.inl (TopCat.ofHom a) (TopCat.ofHom i) x) = fA₁ x :=
            by
              have h := ConcreteCategory.congr_hom
                (pushout.inl_desc (TopCat.ofHom (leftAt 1))
                  (TopCat.ofHom (rightAt 1)) (conditionAt 1)) x
              rw [ConcreteCategory.comp_apply] at h
              simpa [descAt, leftAt] using h
          _ = target (pushout.inl (TopCat.ofHom a) (TopCat.ofHom i) x) :=
            (ConcreteCategory.congr_hom
              (pushout.inl_desc (TopCat.ofHom fA₁) (TopCat.ofHom fD₁) condition₁) x).symm
      · apply ConcreteCategory.hom_ext
        intro x
        rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
        calc
          descAt 1 (pushout.inr (TopCat.ofHom a) (TopCat.ofHom i) x) = fD₁ x :=
            by
              have h := ConcreteCategory.congr_hom
                (pushout.inr_desc (TopCat.ofHom (leftAt 1))
                  (TopCat.ofHom (rightAt 1)) (conditionAt 1)) x
              rw [ConcreteCategory.comp_apply] at h
              simpa [descAt, rightAt] using h
          _ = target (pushout.inr (TopCat.ofHom a) (TopCat.ofHom i) x) :=
            (ConcreteCategory.congr_hom
              (pushout.inr_desc (TopCat.ofHom fA₁) (TopCat.ofHom fD₁) condition₁) x).symm
    exact ConcreteCategory.congr_hom hdesc p

theorem pushoutRestrictionCondition
    {S A D X : Type u}
    [TopologicalSpace S] [TopologicalSpace A] [TopologicalSpace D]
    [TopologicalSpace X]
    (a : C(S, A)) (i : C(S, D)) (m : C(AttachmentPushout a i, X)) :
    TopCat.ofHom a ≫ TopCat.ofHom
        (m.comp (pushout.inl (TopCat.ofHom a) (TopCat.ofHom i)).hom) =
      TopCat.ofHom i ≫ TopCat.ofHom
        (m.comp (pushout.inr (TopCat.ofHom a) (TopCat.ofHom i)).hom) := by
  apply ConcreteCategory.hom_ext
  intro s
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
  exact congrArg m (ConcreteCategory.congr_hom
    (pushout.condition (f := TopCat.ofHom a) (g := TopCat.ofHom i)) s)

noncomputable def pushoutRestrictionDesc
    {S A D X : Type u}
    [TopologicalSpace S] [TopologicalSpace A] [TopologicalSpace D]
    [TopologicalSpace X]
    (a : C(S, A)) (i : C(S, D)) (m : C(AttachmentPushout a i, X)) :
    AttachmentPushout a i ⟶ TopCat.of X :=
  pushout.desc
    (TopCat.ofHom (m.comp (pushout.inl (TopCat.ofHom a) (TopCat.ofHom i)).hom))
    (TopCat.ofHom (m.comp (pushout.inr (TopCat.ofHom a) (TopCat.ofHom i)).hom))
    (pushoutRestrictionCondition a i m)

theorem pushoutRestrictionDesc_eq
    {S A D X : Type u}
    [TopologicalSpace S] [TopologicalSpace A] [TopologicalSpace D]
    [TopologicalSpace X]
    (a : C(S, A)) (i : C(S, D)) (m : C(AttachmentPushout a i, X)) :
    (pushoutRestrictionDesc a i m).hom = m := by
  have hTop : pushoutRestrictionDesc a i m = TopCat.ofHom m := by
    apply pushout.hom_ext
    · exact pushout.inl_desc _ _ _
    · exact pushout.inr_desc _ _ _
  exact congrArg TopCat.Hom.hom hTop

noncomputable def pushoutHomotopyOfRestrictions
    {S A D X : Type u}
    [TopologicalSpace S] [TopologicalSpace A] [TopologicalSpace D]
    [TopologicalSpace X]
    (a : C(S, A)) (i : C(S, D))
    (m₀ m₁ : C(AttachmentPushout a i, X))
    (FA : ContinuousMap.Homotopy
      (m₀.comp (pushout.inl (TopCat.ofHom a) (TopCat.ofHom i)).hom)
      (m₁.comp (pushout.inl (TopCat.ofHom a) (TopCat.ofHom i)).hom))
    (FD : ContinuousMap.Homotopy
      (m₀.comp (pushout.inr (TopCat.ofHom a) (TopCat.ofHom i)).hom)
      (m₁.comp (pushout.inr (TopCat.ofHom a) (TopCat.ofHom i)).hom))
    (boundary : ∀ p : UnitInterval × S,
      FA (p.1, a p.2) = FD (p.1, i p.2)) :
    ContinuousMap.Homotopy m₀ m₁ :=
  (pushoutHomotopyDesc a i FA FD
    (pushoutRestrictionCondition a i m₀)
    (pushoutRestrictionCondition a i m₁) boundary).cast
      (pushoutRestrictionDesc_eq a i m₀) (pushoutRestrictionDesc_eq a i m₁)

def homotopyPathMap
    {D X : Type u} [TopologicalSpace D] [TopologicalSpace X]
    {f₀ f₁ : C(D, X)} (F : ContinuousMap.Homotopy f₀ f₁) :
    C(D, C(UnitInterval, X)) :=
  (F.toContinuousMap.comp
    (ContinuousMap.prodSwap : C(D × UnitInterval, UnitInterval × D))).curry

structure HomotopyBoundaryCoherence
    {S A D X : Type u}
    [TopologicalSpace S] [TopologicalSpace A] [TopologicalSpace D]
    [TopologicalSpace X]
    (a : C(S, A)) (i : C(S, D))
    {fA₀ fA₁ : C(A, X)} {fD₀ fD₁ : C(D, X)}
    (FA : ContinuousMap.Homotopy fA₀ fA₁)
    (FD : ContinuousMap.Homotopy fD₀ fD₁) where
  homotopy : ContinuousMap.Homotopy
    ((homotopyPathMap FD).comp i) ((homotopyPathMap FA).comp a)
  zero_fixed : ∀ p : UnitInterval × S,
    homotopy (p.1, p.2) 0 = FA (0, a p.2)
  one_fixed : ∀ p : UnitInterval × S,
    homotopy (p.1, p.2) 1 = FA (1, a p.2)

noncomputable def coherentRestrictionExtension
    {S A D X : Type u}
    [TopologicalSpace S] [TopologicalSpace A] [TopologicalSpace D]
    [TopologicalSpace X]
    (a : C(S, A)) (i : C(S, D)) (hep : HasHomotopyExtensionProperty i)
    {fA₀ fA₁ : C(A, X)} {fD₀ fD₁ : C(D, X)}
    (FA : ContinuousMap.Homotopy fA₀ fA₁)
    (FD : ContinuousMap.Homotopy fD₀ fD₁)
    (coherence : HomotopyBoundaryCoherence a i FA FD) :
    HomotopyExtension i (homotopyPathMap FD) coherence.homotopy :=
  Classical.choice (hep (homotopyPathMap FD) coherence.homotopy)

def pathFamilyEval
    {D X : Type u} [TopologicalSpace D] [TopologicalSpace X]
    (paths : C(D, C(UnitInterval, X))) (t : UnitInterval) : C(D, X) where
  toFun d := paths d t
  continuous_toFun := continuous_eval_const t |>.comp paths.continuous

noncomputable def coherentRestrictionVerticalZero
    {S A D X : Type u}
    [TopologicalSpace S] [TopologicalSpace A] [TopologicalSpace D]
    [TopologicalSpace X]
    (a : C(S, A)) (i : C(S, D)) (hep : HasHomotopyExtensionProperty i)
    {fA₀ fA₁ : C(A, X)} {fD₀ fD₁ : C(D, X)}
    (FA : ContinuousMap.Homotopy fA₀ fA₁)
    (FD : ContinuousMap.Homotopy fD₀ fD₁)
    (coherence : HomotopyBoundaryCoherence a i FA FD) :
    ContinuousMap.Homotopy fD₀
      (pathFamilyEval (coherentRestrictionExtension a i hep FA FD coherence).endpoint 0) where
  toFun p := (coherentRestrictionExtension a i hep FA FD coherence).homotopy p 0
  continuous_toFun := continuous_eval_const 0 |>.comp
    (coherentRestrictionExtension a i hep FA FD coherence).homotopy.continuous
  map_zero_left := by
    intro d
    calc
      (coherentRestrictionExtension a i hep FA FD coherence).homotopy (0, d) 0 =
          homotopyPathMap FD d 0 := congrArg (fun path : C(UnitInterval, X) => path 0)
        ((coherentRestrictionExtension a i hep FA FD coherence).homotopy.map_zero_left d)
      _ = FD (0, d) := rfl
      _ = fD₀ d := FD.map_zero_left d
  map_one_left := by
    intro d
    exact congrArg (fun path : C(UnitInterval, X) => path 0)
      ((coherentRestrictionExtension a i hep FA FD coherence).homotopy.map_one_left d)

noncomputable def coherentRestrictionTop
    {S A D X : Type u}
    [TopologicalSpace S] [TopologicalSpace A] [TopologicalSpace D]
    [TopologicalSpace X]
    (a : C(S, A)) (i : C(S, D)) (hep : HasHomotopyExtensionProperty i)
    {fA₀ fA₁ : C(A, X)} {fD₀ fD₁ : C(D, X)}
    (FA : ContinuousMap.Homotopy fA₀ fA₁)
    (FD : ContinuousMap.Homotopy fD₀ fD₁)
    (coherence : HomotopyBoundaryCoherence a i FA FD) :
    ContinuousMap.Homotopy
      (pathFamilyEval (coherentRestrictionExtension a i hep FA FD coherence).endpoint 0)
      (pathFamilyEval (coherentRestrictionExtension a i hep FA FD coherence).endpoint 1) where
  toFun p := (coherentRestrictionExtension a i hep FA FD coherence).endpoint p.2 p.1
  continuous_toFun := by
    exact (ContinuousMap.uncurry
      (coherentRestrictionExtension a i hep FA FD coherence).endpoint).continuous.comp
        (ContinuousMap.prodSwap : C(UnitInterval × D, D × UnitInterval)).continuous
  map_zero_left := by intro d; rfl
  map_one_left := by intro d; rfl

noncomputable def coherentRestrictionVerticalOne
    {S A D X : Type u}
    [TopologicalSpace S] [TopologicalSpace A] [TopologicalSpace D]
    [TopologicalSpace X]
    (a : C(S, A)) (i : C(S, D)) (hep : HasHomotopyExtensionProperty i)
    {fA₀ fA₁ : C(A, X)} {fD₀ fD₁ : C(D, X)}
    (FA : ContinuousMap.Homotopy fA₀ fA₁)
    (FD : ContinuousMap.Homotopy fD₀ fD₁)
    (coherence : HomotopyBoundaryCoherence a i FA FD) :
    ContinuousMap.Homotopy fD₁
      (pathFamilyEval (coherentRestrictionExtension a i hep FA FD coherence).endpoint 1) where
  toFun p := (coherentRestrictionExtension a i hep FA FD coherence).homotopy p 1
  continuous_toFun := continuous_eval_const 1 |>.comp
    (coherentRestrictionExtension a i hep FA FD coherence).homotopy.continuous
  map_zero_left := by
    intro d
    calc
      (coherentRestrictionExtension a i hep FA FD coherence).homotopy (0, d) 1 =
          homotopyPathMap FD d 1 := congrArg (fun path : C(UnitInterval, X) => path 1)
        ((coherentRestrictionExtension a i hep FA FD coherence).homotopy.map_zero_left d)
      _ = FD (1, d) := rfl
      _ = fD₁ d := FD.map_one_left d
  map_one_left := by
    intro d
    exact congrArg (fun path : C(UnitInterval, X) => path 1)
      ((coherentRestrictionExtension a i hep FA FD coherence).homotopy.map_one_left d)

noncomputable def coherentRestrictionCellHomotopy
    {S A D X : Type u}
    [TopologicalSpace S] [TopologicalSpace A] [TopologicalSpace D]
    [TopologicalSpace X]
    (a : C(S, A)) (i : C(S, D)) (hep : HasHomotopyExtensionProperty i)
    {fA₀ fA₁ : C(A, X)} {fD₀ fD₁ : C(D, X)}
    (FA : ContinuousMap.Homotopy fA₀ fA₁)
    (FD : ContinuousMap.Homotopy fD₀ fD₁)
    (coherence : HomotopyBoundaryCoherence a i FA FD) :
    ContinuousMap.Homotopy fD₀ fD₁ :=
  (coherentRestrictionVerticalZero a i hep FA FD coherence).trans
    ((coherentRestrictionTop a i hep FA FD coherence).trans
      (coherentRestrictionVerticalOne a i hep FA FD coherence).symm)

def pausedHomotopy
    {A X : Type u} [TopologicalSpace A] [TopologicalSpace X]
    {f₀ f₁ : C(A, X)} (F : ContinuousMap.Homotopy f₀ f₁) :
    ContinuousMap.Homotopy f₀ f₁ :=
  (ContinuousMap.Homotopy.refl f₀).trans
    (F.trans (ContinuousMap.Homotopy.refl f₁))

structure HomotopyCoherence
    {S X : Type u} [TopologicalSpace S] [TopologicalSpace X]
    {f₀ f₁ : C(S, X)}
    (F G : ContinuousMap.Homotopy f₀ f₁) where
  homotopy : ContinuousMap.Homotopy (homotopyPathMap F) (homotopyPathMap G)
  zero_fixed : ∀ p : UnitInterval × S,
    homotopy (p.1, p.2) 0 = f₀ p.2
  one_fixed : ∀ p : UnitInterval × S,
    homotopy (p.1, p.2) 1 = f₁ p.2

theorem homotopy_heq_of_pointwise
    {S X : Type u} [TopologicalSpace S] [TopologicalSpace X]
    {f₀ f₁ g₀ g₁ : C(S, X)}
    (F : ContinuousMap.Homotopy f₀ f₁)
    (G : ContinuousMap.Homotopy g₀ g₁)
    (h₀ : f₀ = g₀) (h₁ : f₁ = g₁)
    (h : ∀ p, F p = G p) : HEq F G := by
  subst g₀
  subst g₁
  exact heq_of_eq (ContinuousMap.Homotopy.ext h)

def HomotopyCoherence.refl
    {S X : Type u} [TopologicalSpace S] [TopologicalSpace X]
    {f₀ f₁ : C(S, X)} (F : ContinuousMap.Homotopy f₀ f₁) :
    HomotopyCoherence F F where
  homotopy := ContinuousMap.Homotopy.refl (homotopyPathMap F)
  zero_fixed := by
    intro p
    exact F.map_zero_left p.2
  one_fixed := by
    intro p
    exact F.map_one_left p.2

def HomotopyCoherence.symm
    {S X : Type u} [TopologicalSpace S] [TopologicalSpace X]
    {f₀ f₁ : C(S, X)} {F G : ContinuousMap.Homotopy f₀ f₁}
    (coherence : HomotopyCoherence F G) : HomotopyCoherence G F where
  homotopy := coherence.homotopy.symm
  zero_fixed := by
    intro p
    exact coherence.zero_fixed (unitInterval.symm p.1, p.2)
  one_fixed := by
    intro p
    exact coherence.one_fixed (unitInterval.symm p.1, p.2)

def HomotopyCoherence.trans
    {S X : Type u} [TopologicalSpace S] [TopologicalSpace X]
    {f₀ f₁ : C(S, X)} {F G K : ContinuousMap.Homotopy f₀ f₁}
    (left : HomotopyCoherence F G) (right : HomotopyCoherence G K) :
    HomotopyCoherence F K where
  homotopy := left.homotopy.trans right.homotopy
  zero_fixed := by
    intro p
    rw [ContinuousMap.Homotopy.trans_apply]
    split_ifs
    · convert left.zero_fixed (_, p.2) using 1
    · convert right.zero_fixed (_, p.2) using 1
  one_fixed := by
    intro p
    rw [ContinuousMap.Homotopy.trans_apply]
    split_ifs
    · convert left.one_fixed (_, p.2) using 1
    · convert right.one_fixed (_, p.2) using 1

def unitIntervalSymmContinuousMap : C(UnitInterval, UnitInterval) where
  toFun := unitInterval.symm
  continuous_toFun := unitInterval.continuous_symm

def HomotopyCoherence.reverse
    {S X : Type u} [TopologicalSpace S] [TopologicalSpace X]
    {f₀ f₁ : C(S, X)} {F G : ContinuousMap.Homotopy f₀ f₁}
    (coherence : HomotopyCoherence F G) :
    HomotopyCoherence F.symm G.symm where
  homotopy := {
    toFun := fun p => (coherence.homotopy p).comp unitIntervalSymmContinuousMap
    continuous_toFun := (ContinuousMap.continuous_precomp unitIntervalSymmContinuousMap).comp
      coherence.homotopy.continuous
    map_zero_left := by
      intro s
      ext t
      exact congrArg (fun path : C(UnitInterval, X) => path (unitInterval.symm t))
        (coherence.homotopy.map_zero_left s)
    map_one_left := by
      intro s
      ext t
      exact congrArg (fun path : C(UnitInterval, X) => path (unitInterval.symm t))
        (coherence.homotopy.map_one_left s)
  }
  zero_fixed := by
    intro p
    change coherence.homotopy (p.1, p.2) (unitInterval.symm 0) = f₁ p.2
    simp only [unitInterval.symm_zero]
    exact coherence.one_fixed p
  one_fixed := by
    intro p
    change coherence.homotopy (p.1, p.2) (unitInterval.symm 1) = f₀ p.2
    simp only [unitInterval.symm_one]
    exact coherence.zero_fixed p

def HomotopyCoherence.hcomp
    {S X : Type u} [TopologicalSpace S] [TopologicalSpace X]
    {f₀ f₁ f₂ : C(S, X)}
    {F₀ F₁ : ContinuousMap.Homotopy f₀ f₁}
    {G₀ G₁ : ContinuousMap.Homotopy f₁ f₂}
    (left : HomotopyCoherence F₀ F₁)
    (right : HomotopyCoherence G₀ G₁) :
    HomotopyCoherence (F₀.trans G₀) (F₁.trans G₁) := by
  let combined : ContinuousMap.Homotopy
      (homotopyPathMap (F₀.trans G₀)) (homotopyPathMap (F₁.trans G₁)) := {
    toFun := fun p => {
      toFun := fun t => if (t : ℝ) ≤ 1 / 2 then
        ContinuousMap.IccExtendCM (left.homotopy (p.1, p.2)) (2 * t)
      else
        ContinuousMap.IccExtendCM (right.homotopy (p.1, p.2)) (2 * t - 1)
      continuous_toFun := by
        apply continuous_if_le (by fun_prop) continuous_const
        · exact (ContinuousMap.IccExtendCM
            (left.homotopy (p.1, p.2))).continuous.comp (by fun_prop) |>.continuousOn
        · exact (ContinuousMap.IccExtendCM
            (right.homotopy (p.1, p.2))).continuous.comp (by fun_prop) |>.continuousOn
        · intro t ht
          have hleft := left.one_fixed p
          have hright := right.zero_fixed p
          rw [ht]
          calc
            ContinuousMap.IccExtendCM (left.homotopy (p.1, p.2)) (2 * (1 / 2)) =
                left.homotopy (p.1, p.2) 1 := by
              rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num]
              exact ContinuousMap.IccExtendCM_of_mem
                (f := left.homotopy (p.1, p.2)) unitInterval.one_mem
            _ = right.homotopy (p.1, p.2) 0 := hleft.trans hright.symm
            _ = ContinuousMap.IccExtendCM (right.homotopy (p.1, p.2))
                (2 * (1 / 2) - 1) := by
              rw [show (2 : ℝ) * (1 / 2) - 1 = 0 by norm_num]
              exact (ContinuousMap.IccExtendCM_of_mem
                (f := right.homotopy (p.1, p.2)) unitInterval.zero_mem).symm
    }
    continuous_toFun := by
      apply ContinuousMap.continuous_of_continuous_uncurry
      apply continuous_if_le (by fun_prop) continuous_const
      · exact (ContinuousMap.IccExtendCM.continuous.comp
          (left.homotopy.continuous.comp continuous_fst)).eval
            (by fun_prop) |>.continuousOn
      · exact (ContinuousMap.IccExtendCM.continuous.comp
          (right.homotopy.continuous.comp continuous_fst)).eval
            (by fun_prop) |>.continuousOn
      · intro p hp
        have hleft := left.one_fixed (p.1.1, p.1.2)
        have hright := right.zero_fixed (p.1.1, p.1.2)
        rw [hp]
        calc
          ContinuousMap.IccExtendCM (left.homotopy (p.1.1, p.1.2)) (2 * (1 / 2)) =
              left.homotopy (p.1.1, p.1.2) 1 := by
            rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num]
            exact ContinuousMap.IccExtendCM_of_mem
              (f := left.homotopy (p.1.1, p.1.2)) unitInterval.one_mem
          _ = right.homotopy (p.1.1, p.1.2) 0 := hleft.trans hright.symm
          _ = ContinuousMap.IccExtendCM (right.homotopy (p.1.1, p.1.2))
              (2 * (1 / 2) - 1) := by
            rw [show (2 : ℝ) * (1 / 2) - 1 = 0 by norm_num]
            exact (ContinuousMap.IccExtendCM_of_mem
              (f := right.homotopy (p.1.1, p.1.2)) unitInterval.zero_mem).symm
    map_zero_left := by
      intro s
      ext t
      change (if (t : ℝ) ≤ 1 / 2 then
          ContinuousMap.IccExtendCM (left.homotopy (0, s)) (2 * t)
        else ContinuousMap.IccExtendCM (right.homotopy (0, s)) (2 * t - 1)) =
        (F₀.trans G₀) (t, s)
      rw [ContinuousMap.Homotopy.trans_apply]
      split_ifs with h
      · calc
          ContinuousMap.IccExtendCM (left.homotopy (0, s)) (2 * t) =
              ContinuousMap.IccExtendCM (homotopyPathMap F₀ s) (2 * t) :=
            congrArg (fun path : C(UnitInterval, X) =>
              ContinuousMap.IccExtendCM path (2 * t))
              (left.homotopy.map_zero_left s)
          _ = F₀.extend (2 * t) s := rfl
          _ = F₀ (⟨2 * t,
              (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨t.2.1, h⟩⟩, s) :=
            F₀.extend_apply_of_mem_I
              ((unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨t.2.1, h⟩) s
      · calc
          ContinuousMap.IccExtendCM (right.homotopy (0, s)) (2 * t - 1) =
              ContinuousMap.IccExtendCM (homotopyPathMap G₀ s) (2 * t - 1) :=
            congrArg (fun path : C(UnitInterval, X) =>
              ContinuousMap.IccExtendCM path (2 * t - 1))
              (right.homotopy.map_zero_left s)
          _ = G₀.extend (2 * t - 1) s := rfl
          _ = G₀ (⟨2 * t - 1, unitInterval.two_mul_sub_one_mem_iff.2
              ⟨(not_le.mp h).le, t.2.2⟩⟩, s) :=
            G₀.extend_apply_of_mem_I (unitInterval.two_mul_sub_one_mem_iff.2
              ⟨(not_le.mp h).le, t.2.2⟩) s
    map_one_left := by
      intro s
      ext t
      change (if (t : ℝ) ≤ 1 / 2 then
          ContinuousMap.IccExtendCM (left.homotopy (1, s)) (2 * t)
        else ContinuousMap.IccExtendCM (right.homotopy (1, s)) (2 * t - 1)) =
        (F₁.trans G₁) (t, s)
      rw [ContinuousMap.Homotopy.trans_apply]
      split_ifs with h
      · calc
          ContinuousMap.IccExtendCM (left.homotopy (1, s)) (2 * t) =
              ContinuousMap.IccExtendCM (homotopyPathMap F₁ s) (2 * t) :=
            congrArg (fun path : C(UnitInterval, X) =>
              ContinuousMap.IccExtendCM path (2 * t))
              (left.homotopy.map_one_left s)
          _ = F₁.extend (2 * t) s := rfl
          _ = F₁ (⟨2 * t,
              (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨t.2.1, h⟩⟩, s) :=
            F₁.extend_apply_of_mem_I
              ((unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨t.2.1, h⟩) s
      · calc
          ContinuousMap.IccExtendCM (right.homotopy (1, s)) (2 * t - 1) =
              ContinuousMap.IccExtendCM (homotopyPathMap G₁ s) (2 * t - 1) :=
            congrArg (fun path : C(UnitInterval, X) =>
              ContinuousMap.IccExtendCM path (2 * t - 1))
              (right.homotopy.map_one_left s)
          _ = G₁.extend (2 * t - 1) s := rfl
          _ = G₁ (⟨2 * t - 1, unitInterval.two_mul_sub_one_mem_iff.2
              ⟨(not_le.mp h).le, t.2.2⟩⟩, s) :=
            G₁.extend_apply_of_mem_I (unitInterval.two_mul_sub_one_mem_iff.2
              ⟨(not_le.mp h).le, t.2.2⟩) s
  }
  have combined_apply (p : UnitInterval × S) (t : UnitInterval) :
      combined p t = if (t : ℝ) ≤ 1 / 2 then
        ContinuousMap.IccExtendCM (left.homotopy p) (2 * t)
      else ContinuousMap.IccExtendCM (right.homotopy p) (2 * t - 1) := rfl
  have combined_zero (p : UnitInterval × S) :
      combined p 0 = left.homotopy p 0 := by
    rw [combined_apply, if_pos (by norm_num)]
    norm_num
  have combined_one (p : UnitInterval × S) :
      combined p 1 = right.homotopy p 1 := by
    rw [combined_apply, if_neg (by norm_num)]
    norm_num [ContinuousMap.IccExtendCM_of_mem]
  exact {
    homotopy := combined
    zero_fixed := by
      intro p
      exact (combined_zero p).trans (left.zero_fixed p)
    one_fixed := by
      intro p
      exact (combined_one p).trans (right.one_fixed p)
  }

def HomotopyCoherence.postcomp
    {S X Y : Type u}
    [TopologicalSpace S] [TopologicalSpace X] [TopologicalSpace Y]
    {f₀ f₁ : C(S, X)} {F G : ContinuousMap.Homotopy f₀ f₁}
    (coherence : HomotopyCoherence F G) (h : C(X, Y)) :
    HomotopyCoherence
      ((ContinuousMap.Homotopy.refl h).comp F)
      ((ContinuousMap.Homotopy.refl h).comp G) where
  homotopy := {
    toFun := fun p => h.comp (coherence.homotopy p)
    continuous_toFun := (ContinuousMap.continuous_postcomp h).comp
      coherence.homotopy.continuous
    map_zero_left := by
      intro s
      exact congrArg (fun path : C(UnitInterval, X) => h.comp path)
        (coherence.homotopy.map_zero_left s)
    map_one_left := by
      intro s
      exact congrArg (fun path : C(UnitInterval, X) => h.comp path)
        (coherence.homotopy.map_one_left s)
  }
  zero_fixed := by
    intro p
    exact congrArg h (coherence.zero_fixed p)
  one_fixed := by
    intro p
    exact congrArg h (coherence.one_fixed p)

def HomotopyCoherence.precomp
    {T S X : Type u}
    [TopologicalSpace T] [TopologicalSpace S] [TopologicalSpace X]
    {f₀ f₁ : C(S, X)} {F G : ContinuousMap.Homotopy f₀ f₁}
    (coherence : HomotopyCoherence F G) (k : C(T, S)) :
    HomotopyCoherence (F.compContinuousMap k) (G.compContinuousMap k) where
  homotopy := {
    toFun := fun p => coherence.homotopy (p.1, k p.2)
    continuous_toFun := coherence.homotopy.continuous.comp
      (continuous_fst.prodMk (k.continuous.comp continuous_snd))
    map_zero_left := by
      intro t
      exact coherence.homotopy.map_zero_left (k t)
    map_one_left := by
      intro t
      exact coherence.homotopy.map_one_left (k t)
  }
  zero_fixed := by
    intro p
    exact coherence.zero_fixed (p.1, k p.2)
  one_fixed := by
    intro p
    exact coherence.one_fixed (p.1, k p.2)

def HomotopyCoherence.cast
    {S X : Type u} [TopologicalSpace S] [TopologicalSpace X]
    {f₀ f₁ g₀ g₁ : C(S, X)}
    {F G : ContinuousMap.Homotopy f₀ f₁}
    (coherence : HomotopyCoherence F G)
    (h₀ : f₀ = g₀) (h₁ : f₁ = g₁) :
    HomotopyCoherence (F.cast h₀ h₁) (G.cast h₀ h₁) where
  homotopy := coherence.homotopy
  zero_fixed := by
    intro p
    exact (coherence.zero_fixed p).trans (ContinuousMap.congr_fun h₀ p.2)
  one_fixed := by
    intro p
    exact (coherence.one_fixed p).trans (ContinuousMap.congr_fun h₁ p.2)

def homotopyReparamBetween
    {S X : Type u} [TopologicalSpace S] [TopologicalSpace X]
    {f₀ f₁ : C(S, X)} (F : ContinuousMap.Homotopy f₀ f₁)
    {t₀ t₁ : UnitInterval} (p : Path t₀ t₁) :
    ContinuousMap.Homotopy (F.curry t₀) (F.curry t₁) where
  toFun z := F (p z.1, z.2)
  continuous_toFun := F.continuous.comp
    (p.continuous.comp continuous_fst |>.prodMk continuous_snd)
  map_zero_left := by
    intro s
    simp only [Path.source]
    rfl
  map_one_left := by
    intro s
    simp only [Path.target]
    rfl

def homotopyReparamCast
    {S X : Type u} [TopologicalSpace S] [TopologicalSpace X]
    {f₀ f₁ g₀ g₁ : C(S, X)} (F : ContinuousMap.Homotopy f₀ f₁)
    {t₀ t₁ : UnitInterval} (p : Path t₀ t₁)
    (h₀ : F.curry t₀ = g₀) (h₁ : F.curry t₁ = g₁) :
    ContinuousMap.Homotopy g₀ g₁ :=
  (homotopyReparamBetween F p).cast h₀ h₁

def HomotopyCoherence.reparamCast
    {S X : Type u} [TopologicalSpace S] [TopologicalSpace X]
    {f₀ f₁ g₀ g₁ : C(S, X)} (F : ContinuousMap.Homotopy f₀ f₁)
    {t₀ t₁ : UnitInterval} {p q : Path t₀ t₁} (K : Path.Homotopy p q)
    (h₀ : F.curry t₀ = g₀) (h₁ : F.curry t₁ = g₁) :
    HomotopyCoherence (homotopyReparamCast F p h₀ h₁)
      (homotopyReparamCast F q h₀ h₁) where
  homotopy := {
    toFun := fun z => {
      toFun := fun t => F (K (z.1, t), z.2)
      continuous_toFun := F.continuous.comp
        (K.continuous.comp (continuous_const.prodMk continuous_id) |>.prodMk continuous_const)
    }
    continuous_toFun := by
      apply ContinuousMap.continuous_of_continuous_uncurry
      exact F.continuous.comp
        (K.continuous.comp (continuous_fst.comp continuous_fst |>.prodMk continuous_snd) |>.prodMk
          (continuous_snd.comp continuous_fst))
    map_zero_left := by
      intro s
      ext t
      exact congrArg (fun z : UnitInterval => F (z, s))
        (K.toHomotopy.map_zero_left t)
    map_one_left := by
      intro s
      ext t
      exact congrArg (fun z : UnitInterval => F (z, s))
        (K.toHomotopy.map_one_left t)
  }
  zero_fixed := by
    intro z
    change F (K (z.1, 0), z.2) = g₀ z.2
    rw [Path.Homotopy.source]
    exact ContinuousMap.congr_fun h₀ z.2
  one_fixed := by
    intro z
    change F (K (z.1, 1), z.2) = g₁ z.2
    rw [Path.Homotopy.target]
    exact ContinuousMap.congr_fun h₁ z.2

theorem homotopyCurryZero
    {S X : Type u} [TopologicalSpace S] [TopologicalSpace X]
    {f₀ f₁ : C(S, X)} (F : ContinuousMap.Homotopy f₀ f₁) :
    F.curry 0 = f₀ := by
  ext s
  exact F.map_zero_left s

theorem homotopyCurryOne
    {S X : Type u} [TopologicalSpace S] [TopologicalSpace X]
    {f₀ f₁ : C(S, X)} (F : ContinuousMap.Homotopy f₀ f₁) :
    F.curry 1 = f₁ := by
  ext s
  exact F.map_one_left s

theorem homotopyReparamCast_id
    {S X : Type u} [TopologicalSpace S] [TopologicalSpace X]
    {f₀ f₁ : C(S, X)} (F : ContinuousMap.Homotopy f₀ f₁) :
    homotopyReparamCast F Path.id (homotopyCurryZero F) (homotopyCurryOne F) = F := by
  ext z
  rfl

theorem homotopyReparamCast_reflTrans
    {S X : Type u} [TopologicalSpace S] [TopologicalSpace X]
    {f₀ f₁ : C(S, X)} (F : ContinuousMap.Homotopy f₀ f₁) :
    homotopyReparamCast F ((Path.refl (0 : UnitInterval)).trans Path.id)
        (homotopyCurryZero F) (homotopyCurryOne F) =
      (ContinuousMap.Homotopy.refl f₀).trans F := by
  ext z
  change F (_, z.2) = _
  rw [ContinuousMap.Homotopy.trans_apply, Path.trans_apply]
  split_ifs
  · change F (0, z.2) = f₀ z.2
    exact F.map_zero_left z.2
  · rfl

theorem homotopyReparamCast_transRefl
    {S X : Type u} [TopologicalSpace S] [TopologicalSpace X]
    {f₀ f₁ : C(S, X)} (F : ContinuousMap.Homotopy f₀ f₁) :
    homotopyReparamCast F (Path.id.trans (Path.refl (1 : UnitInterval)))
        (homotopyCurryZero F) (homotopyCurryOne F) =
      F.trans (ContinuousMap.Homotopy.refl f₁) := by
  ext z
  change F (_, z.2) = _
  rw [ContinuousMap.Homotopy.trans_apply, Path.trans_apply]
  split_ifs
  · rfl
  · change F (1, z.2) = f₁ z.2
    exact F.map_one_left z.2

theorem homotopyReparamCast_transSymm
    {S X : Type u} [TopologicalSpace S] [TopologicalSpace X]
    {f₀ f₁ : C(S, X)} (F : ContinuousMap.Homotopy f₀ f₁) :
    homotopyReparamCast F (Path.id.trans Path.id.symm)
        (homotopyCurryZero F) (homotopyCurryZero F) = F.trans F.symm := by
  ext z
  change F (_, z.2) = _
  rw [ContinuousMap.Homotopy.trans_apply, Path.trans_apply]
  split_ifs <;> rfl

theorem homotopyReparamCast_reflZero
    {S X : Type u} [TopologicalSpace S] [TopologicalSpace X]
    {f₀ f₁ : C(S, X)} (F : ContinuousMap.Homotopy f₀ f₁) :
    homotopyReparamCast F (Path.refl (0 : UnitInterval))
        (homotopyCurryZero F) (homotopyCurryZero F) =
      ContinuousMap.Homotopy.refl f₀ := by
  ext z
  change F (0, z.2) = f₀ z.2
  exact F.map_zero_left z.2

noncomputable def homotopyTransAssocPath : Path (0 : UnitInterval) 1 :=
  Path.id.reparam
    (fun t => ⟨Path.Homotopy.transAssocReparamAux t,
      Path.Homotopy.transAssocReparamAux_mem_I t⟩)
    (by fun_prop)
    (Subtype.ext Path.Homotopy.transAssocReparamAux_zero)
    (Subtype.ext Path.Homotopy.transAssocReparamAux_one)

theorem homotopyReparamCast_transAssoc
    {S X : Type u} [TopologicalSpace S] [TopologicalSpace X]
    {f₀ f₁ f₂ f₃ : C(S, X)}
    (F : ContinuousMap.Homotopy f₀ f₁)
    (G : ContinuousMap.Homotopy f₁ f₂)
    (H : ContinuousMap.Homotopy f₂ f₃) :
    homotopyReparamCast (F.trans (G.trans H)) homotopyTransAssocPath
        (homotopyCurryZero (F.trans (G.trans H)))
        (homotopyCurryOne (F.trans (G.trans H))) =
      (F.trans G).trans H := by
  ext z
  have hs := Path.Homotopy.trans_assoc_reparam
    (F.evalAt z.2) (G.evalAt z.2) (H.evalAt z.2)
  exact (congrArg (fun p => p z.1) hs).symm

def HomotopyCoherence.reflTrans
    {S X : Type u} [TopologicalSpace S] [TopologicalSpace X]
    {f₀ f₁ : C(S, X)} (F : ContinuousMap.Homotopy f₀ f₁) :
    HomotopyCoherence ((ContinuousMap.Homotopy.refl f₀).trans F) F := by
  rw [← homotopyReparamCast_reflTrans F, ← homotopyReparamCast_id F]
  exact HomotopyCoherence.reparamCast F (Path.Homotopy.reflTrans Path.id)
    (homotopyCurryZero F) (homotopyCurryOne F)

def HomotopyCoherence.transRefl
    {S X : Type u} [TopologicalSpace S] [TopologicalSpace X]
    {f₀ f₁ : C(S, X)} (F : ContinuousMap.Homotopy f₀ f₁) :
    HomotopyCoherence (F.trans (ContinuousMap.Homotopy.refl f₁)) F := by
  rw [← homotopyReparamCast_transRefl F, ← homotopyReparamCast_id F]
  exact HomotopyCoherence.reparamCast F (Path.Homotopy.transRefl Path.id)
    (homotopyCurryZero F) (homotopyCurryOne F)

def HomotopyCoherence.transSymm
    {S X : Type u} [TopologicalSpace S] [TopologicalSpace X]
    {f₀ f₁ : C(S, X)} (F : ContinuousMap.Homotopy f₀ f₁) :
    HomotopyCoherence (F.trans F.symm) (ContinuousMap.Homotopy.refl f₀) := by
  rw [← homotopyReparamCast_transSymm F, ← homotopyReparamCast_reflZero F]
  exact HomotopyCoherence.reparamCast F (Path.Homotopy.reflTransSymm Path.id).symm
    (homotopyCurryZero F) (homotopyCurryZero F)

def HomotopyCoherence.transAssoc
    {S X : Type u} [TopologicalSpace S] [TopologicalSpace X]
    {f₀ f₁ f₂ f₃ : C(S, X)}
    (F : ContinuousMap.Homotopy f₀ f₁)
    (G : ContinuousMap.Homotopy f₁ f₂)
    (H : ContinuousMap.Homotopy f₂ f₃) :
    HomotopyCoherence ((F.trans G).trans H) (F.trans (G.trans H)) := by
  rw [← homotopyReparamCast_transAssoc F G H,
    ← homotopyReparamCast_id (F.trans (G.trans H))]
  exact HomotopyCoherence.reparamCast (F.trans (G.trans H))
    (Path.Homotopy.reparam Path.id
      (fun t => ⟨Path.Homotopy.transAssocReparamAux t,
        Path.Homotopy.transAssocReparamAux_mem_I t⟩)
      (by fun_prop)
      (Subtype.ext Path.Homotopy.transAssocReparamAux_zero)
      (Subtype.ext Path.Homotopy.transAssocReparamAux_one)).symm
    (homotopyCurryZero (F.trans (G.trans H)))
    (homotopyCurryOne (F.trans (G.trans H)))

noncomputable def homotopyNaturalityLowerPath :
    Path ((0, 0) : UnitInterval × UnitInterval) (1, 1) :=
  ((Path.refl (0 : UnitInterval)).prod Path.id).trans
    (Path.id.prod (Path.refl (1 : UnitInterval)))

noncomputable def homotopyNaturalityUpperPath :
    Path ((0, 0) : UnitInterval × UnitInterval) (1, 1) :=
  (Path.id.prod (Path.refl (0 : UnitInterval))).trans
    ((Path.refl (1 : UnitInterval)).prod Path.id)

noncomputable def homotopyNaturalitySquare :
    Path.Homotopy homotopyNaturalityLowerPath homotopyNaturalityUpperPath where
  toFun z :=
    (Set.Icc.convexComb (homotopyNaturalityLowerPath z.2).1
        (homotopyNaturalityUpperPath z.2).1 z.1,
      Set.Icc.convexComb (homotopyNaturalityLowerPath z.2).2
        (homotopyNaturalityUpperPath z.2).2 z.1)
  continuous_toFun := by fun_prop
  map_zero_left := by
    intro t
    simp
  map_one_left := by
    intro t
    simp
  prop' u t ht := by
    rcases ht with rfl | ht
    · simp [homotopyNaturalityLowerPath, homotopyNaturalityUpperPath]
    · rw [Set.mem_singleton_iff] at ht
      subst t
      simp [homotopyNaturalityLowerPath, homotopyNaturalityUpperPath]

noncomputable def HomotopyCoherence.naturality
    {S X Y : Type u} [TopologicalSpace S] [TopologicalSpace X] [TopologicalSpace Y]
    {f₀ f₁ : C(S, X)} {h₀ h₁ : C(X, Y)}
    (H : ContinuousMap.Homotopy h₀ h₁) (F : ContinuousMap.Homotopy f₀ f₁) :
    HomotopyCoherence
      (((ContinuousMap.Homotopy.refl h₀).comp F).trans (H.compContinuousMap f₁))
      ((H.compContinuousMap f₀).trans ((ContinuousMap.Homotopy.refl h₁).comp F)) where
  homotopy := {
    toFun := fun z => {
      toFun := fun t => H ((homotopyNaturalitySquare (z.1, t)).1,
        F ((homotopyNaturalitySquare (z.1, t)).2, z.2))
      continuous_toFun := by fun_prop
    }
    continuous_toFun := by
      apply ContinuousMap.continuous_of_continuous_uncurry
      let square : C((UnitInterval × S) × UnitInterval,
          UnitInterval × UnitInterval) := {
        toFun := fun z => homotopyNaturalitySquare (z.1.1, z.2)
        continuous_toFun := homotopyNaturalitySquare.continuous.comp
          (continuous_fst.comp continuous_fst |>.prodMk continuous_snd)
      }
      exact H.continuous.comp
        (square.continuous.fst.prodMk
          (F.continuous.comp (square.continuous.snd.prodMk
            (continuous_snd.comp continuous_fst))))
    map_zero_left := by
      intro s
      ext t
      change H ((homotopyNaturalitySquare (0, t)).1,
        F ((homotopyNaturalitySquare (0, t)).2, s)) = _
      have hk := homotopyNaturalitySquare.toHomotopy.map_zero_left t
      change homotopyNaturalitySquare (0, t) = homotopyNaturalityLowerPath t at hk
      rw [hk]
      change H ((homotopyNaturalityLowerPath t).1,
        F ((homotopyNaturalityLowerPath t).2, s)) =
        (((ContinuousMap.Homotopy.refl h₀).comp F).trans
          (H.compContinuousMap f₁)) (t, s)
      rw [ContinuousMap.Homotopy.trans_apply]
      unfold homotopyNaturalityLowerPath
      rw [Path.trans_apply]
      split_ifs
      · change H (0, F (_, s)) = h₀ (F (_, s))
        exact H.map_zero_left _
      · change H (_, F (1, s)) = H (_, f₁ s)
        exact congrArg (fun x => H (_, x)) (F.map_one_left s)
    map_one_left := by
      intro s
      ext t
      change H ((homotopyNaturalitySquare (1, t)).1,
        F ((homotopyNaturalitySquare (1, t)).2, s)) = _
      have hk := homotopyNaturalitySquare.toHomotopy.map_one_left t
      change homotopyNaturalitySquare (1, t) = homotopyNaturalityUpperPath t at hk
      rw [hk]
      change H ((homotopyNaturalityUpperPath t).1,
        F ((homotopyNaturalityUpperPath t).2, s)) =
        ((H.compContinuousMap f₀).trans
          ((ContinuousMap.Homotopy.refl h₁).comp F)) (t, s)
      rw [ContinuousMap.Homotopy.trans_apply]
      unfold homotopyNaturalityUpperPath
      rw [Path.trans_apply]
      split_ifs
      · change H (_, F (0, s)) = H (_, f₀ s)
        exact congrArg (fun x => H (_, x)) (F.map_zero_left s)
      · change H (1, F (_, s)) = h₁ (F (_, s))
        exact H.map_one_left _
  }
  zero_fixed := by
    intro z
    change H ((homotopyNaturalitySquare (z.1, 0)).1,
      F ((homotopyNaturalitySquare (z.1, 0)).2, z.2)) = h₀ (f₀ z.2)
    rw [Path.Homotopy.source]
    calc
      H (0, F (0, z.2)) = h₀ (F (0, z.2)) := H.map_zero_left _
      _ = h₀ (f₀ z.2) := congrArg h₀ (F.map_zero_left z.2)
  one_fixed := by
    intro z
    change H ((homotopyNaturalitySquare (z.1, 1)).1,
      F ((homotopyNaturalitySquare (z.1, 1)).2, z.2)) = h₁ (f₁ z.2)
    rw [Path.Homotopy.target]
    calc
      H (1, F (1, z.2)) = h₁ (F (1, z.2)) := H.map_one_left _
      _ = h₁ (f₁ z.2) := congrArg h₁ (F.map_one_left z.2)

def HomotopyCoherent
    {S X : Type u} [TopologicalSpace S] [TopologicalSpace X]
    {f₀ f₁ : C(S, X)}
    (F G : ContinuousMap.Homotopy f₀ f₁) : Prop :=
  Nonempty (HomotopyCoherence F G)

theorem homotopyCoherent_equivalence
    {S X : Type u} [TopologicalSpace S] [TopologicalSpace X]
    {f₀ f₁ : C(S, X)} :
    Equivalence (HomotopyCoherent :
      ContinuousMap.Homotopy f₀ f₁ → ContinuousMap.Homotopy f₀ f₁ → Prop) where
  refl F := ⟨HomotopyCoherence.refl F⟩
  symm h := ⟨h.some.symm⟩
  trans h₁ h₂ := ⟨h₁.some.trans h₂.some⟩

def homotopyCoherenceSetoid
    {S X : Type u} [TopologicalSpace S] [TopologicalSpace X]
    (f₀ f₁ : C(S, X)) : Setoid (ContinuousMap.Homotopy f₀ f₁) where
  r := HomotopyCoherent
  iseqv := homotopyCoherent_equivalence

abbrev HomotopyCoherenceClass
    {S X : Type u} [TopologicalSpace S] [TopologicalSpace X]
    (f₀ f₁ : C(S, X)) :=
  Quotient (homotopyCoherenceSetoid f₀ f₁)

namespace HomotopyCoherenceClass

def mk
    {S X : Type u} [TopologicalSpace S] [TopologicalSpace X]
    {f₀ f₁ : C(S, X)}
    (F : ContinuousMap.Homotopy f₀ f₁) : HomotopyCoherenceClass f₀ f₁ :=
  Quotient.mk _ F

def refl
    {S X : Type u} [TopologicalSpace S] [TopologicalSpace X]
    (f : C(S, X)) : HomotopyCoherenceClass f f :=
  mk (ContinuousMap.Homotopy.refl f)

def reverse
    {S X : Type u} [TopologicalSpace S] [TopologicalSpace X]
    {f₀ f₁ : C(S, X)} :
    HomotopyCoherenceClass f₀ f₁ → HomotopyCoherenceClass f₁ f₀ :=
  Quotient.map ContinuousMap.Homotopy.symm (fun _ _ h => ⟨h.some.reverse⟩)

def trans
    {S X : Type u} [TopologicalSpace S] [TopologicalSpace X]
    {f₀ f₁ f₂ : C(S, X)} :
    HomotopyCoherenceClass f₀ f₁ → HomotopyCoherenceClass f₁ f₂ →
      HomotopyCoherenceClass f₀ f₂ :=
  Quotient.map₂ ContinuousMap.Homotopy.trans
    (fun _ _ hF _ _ hG => ⟨hF.some.hcomp hG.some⟩)

def postcomp
    {S X Y : Type u}
    [TopologicalSpace S] [TopologicalSpace X] [TopologicalSpace Y]
    {f₀ f₁ : C(S, X)} (h : C(X, Y)) :
    HomotopyCoherenceClass f₀ f₁ →
      HomotopyCoherenceClass (h.comp f₀) (h.comp f₁) :=
  Quotient.map (fun F => (ContinuousMap.Homotopy.refl h).comp F)
    (fun _ _ coherence => ⟨coherence.some.postcomp h⟩)

def precomp
    {T S X : Type u}
    [TopologicalSpace T] [TopologicalSpace S] [TopologicalSpace X]
    {f₀ f₁ : C(S, X)} (k : C(T, S)) :
    HomotopyCoherenceClass f₀ f₁ →
      HomotopyCoherenceClass (f₀.comp k) (f₁.comp k) :=
  Quotient.map (fun F => F.compContinuousMap k)
    (fun _ _ coherence => ⟨coherence.some.precomp k⟩)

def cast
    {S X : Type u} [TopologicalSpace S] [TopologicalSpace X]
    {f₀ f₁ g₀ g₁ : C(S, X)}
    (F : HomotopyCoherenceClass f₀ f₁)
    (h₀ : f₀ = g₀) (h₁ : f₁ = g₁) : HomotopyCoherenceClass g₀ g₁ :=
  Quotient.map (fun H => H.cast h₀ h₁)
    (fun F G (coherence : HomotopyCoherent F G) =>
      ⟨HomotopyCoherence.cast (Classical.choice coherence) h₀ h₁⟩) F

@[simp]
theorem cast_mk
    {S X : Type u} [TopologicalSpace S] [TopologicalSpace X]
    {f₀ f₁ g₀ g₁ : C(S, X)}
    (F : ContinuousMap.Homotopy f₀ f₁)
    (h₀ : f₀ = g₀) (h₁ : f₁ = g₁) :
    cast (mk F) h₀ h₁ = mk (F.cast h₀ h₁) := rfl

@[simp]
theorem cast_rfl
    {S X : Type u} [TopologicalSpace S] [TopologicalSpace X]
    {f₀ f₁ : C(S, X)} (F : HomotopyCoherenceClass f₀ f₁) :
    cast F rfl rfl = F := by
  induction F using Quotient.inductionOn with
  | _ F => rfl

theorem cast_trans
    {S X : Type u} [TopologicalSpace S] [TopologicalSpace X]
    {f₀ f₁ f₂ g₀ g₁ g₂ : C(S, X)}
    (F : HomotopyCoherenceClass f₀ f₁)
    (G : HomotopyCoherenceClass f₁ f₂)
    (h₀ : f₀ = g₀) (h₁ : f₁ = g₁) (h₂ : f₂ = g₂) :
    cast (trans F G) h₀ h₂ = trans (cast F h₀ h₁) (cast G h₁ h₂) := by
  induction F using Quotient.inductionOn with
  | _ F =>
      induction G using Quotient.inductionOn with
      | _ G => rfl

theorem cast_cast
    {S X : Type u} [TopologicalSpace S] [TopologicalSpace X]
    {f₀ f₁ g₀ g₁ k₀ k₁ : C(S, X)}
    (F : HomotopyCoherenceClass f₀ f₁)
    (h₀ : f₀ = g₀) (h₁ : f₁ = g₁)
    (k₀ : g₀ = k₀) (k₁ : g₁ = k₁) :
    cast (cast F h₀ h₁) k₀ k₁ = cast F (h₀.trans k₀) (h₁.trans k₁) := by
  subst g₀
  subst g₁
  subst k₀
  subst k₁
  simp

theorem cast_proof_irrel
    {S X : Type u} [TopologicalSpace S] [TopologicalSpace X]
    {f₀ f₁ g₀ g₁ : C(S, X)}
    (F : HomotopyCoherenceClass f₀ f₁)
    (h₀ k₀ : f₀ = g₀) (h₁ k₁ : f₁ = g₁) :
    cast F h₀ h₁ = cast F k₀ k₁ := by
  congr

@[simp]
theorem cast_self
    {S X : Type u} [TopologicalSpace S] [TopologicalSpace X]
    {f₀ f₁ : C(S, X)} (F : HomotopyCoherenceClass f₀ f₁)
    (h₀ : f₀ = f₀) (h₁ : f₁ = f₁) :
    cast F h₀ h₁ = F := by
  exact (cast_proof_irrel F h₀ rfl h₁ rfl).trans (cast_rfl F)

theorem reverse_cast
    {S X : Type u} [TopologicalSpace S] [TopologicalSpace X]
    {f₀ f₁ g₀ g₁ : C(S, X)}
    (F : HomotopyCoherenceClass f₀ f₁)
    (h₀ : f₀ = g₀) (h₁ : f₁ = g₁) :
    reverse (cast F h₀ h₁) = cast (reverse F) h₁ h₀ := by
  subst g₀
  subst g₁
  simp

theorem postcomp_cast
    {S X Y : Type u}
    [TopologicalSpace S] [TopologicalSpace X] [TopologicalSpace Y]
    {f₀ f₁ g₀ g₁ : C(S, X)} (h : C(X, Y))
    (F : HomotopyCoherenceClass f₀ f₁)
    (h₀ : f₀ = g₀) (h₁ : f₁ = g₁) :
    postcomp h (cast F h₀ h₁) = cast (postcomp h F)
      (congrArg (fun k => h.comp k) h₀)
      (congrArg (fun k => h.comp k) h₁) := by
  subst g₀
  subst g₁
  simp

theorem precomp_cast
    {T S X : Type u}
    [TopologicalSpace T] [TopologicalSpace S] [TopologicalSpace X]
    {f₀ f₁ g₀ g₁ : C(S, X)} (k : C(T, S))
    (F : HomotopyCoherenceClass f₀ f₁)
    (h₀ : f₀ = g₀) (h₁ : f₁ = g₁) :
    precomp k (cast F h₀ h₁) = cast (precomp k F)
      (congrArg (fun h => h.comp k) h₀)
      (congrArg (fun h => h.comp k) h₁) := by
  subst g₀
  subst g₁
  simp

@[simp]
theorem reverse_reverse
    {S X : Type u} [TopologicalSpace S] [TopologicalSpace X]
    {f₀ f₁ : C(S, X)} (F : HomotopyCoherenceClass f₀ f₁) :
    reverse (reverse F) = F := by
  induction F using Quotient.inductionOn with
  | _ F =>
      change mk F.symm.symm = mk F
      rw [ContinuousMap.Homotopy.symm_symm]

@[simp]
theorem refl_trans
    {S X : Type u} [TopologicalSpace S] [TopologicalSpace X]
    {f₀ f₁ : C(S, X)} (F : HomotopyCoherenceClass f₀ f₁) :
    trans (refl f₀) F = F := by
  induction F using Quotient.inductionOn with
  | _ F => exact Quotient.sound ⟨HomotopyCoherence.reflTrans F⟩

@[simp]
theorem trans_refl
    {S X : Type u} [TopologicalSpace S] [TopologicalSpace X]
    {f₀ f₁ : C(S, X)} (F : HomotopyCoherenceClass f₀ f₁) :
    trans F (refl f₁) = F := by
  induction F using Quotient.inductionOn with
  | _ F => exact Quotient.sound ⟨HomotopyCoherence.transRefl F⟩

@[simp]
theorem trans_reverse
    {S X : Type u} [TopologicalSpace S] [TopologicalSpace X]
    {f₀ f₁ : C(S, X)} (F : HomotopyCoherenceClass f₀ f₁) :
    trans F (reverse F) = refl f₀ := by
  induction F using Quotient.inductionOn with
  | _ F => exact Quotient.sound ⟨HomotopyCoherence.transSymm F⟩

@[simp]
theorem reverse_trans
    {S X : Type u} [TopologicalSpace S] [TopologicalSpace X]
    {f₀ f₁ : C(S, X)} (F : HomotopyCoherenceClass f₀ f₁) :
    trans (reverse F) F = refl f₁ := by
  induction F using Quotient.inductionOn with
  | _ F =>
      have coherence := HomotopyCoherence.transSymm F.symm
      rw [ContinuousMap.Homotopy.symm_symm] at coherence
      exact Quotient.sound ⟨coherence⟩

theorem trans_assoc
    {S X : Type u} [TopologicalSpace S] [TopologicalSpace X]
    {f₀ f₁ f₂ f₃ : C(S, X)}
    (F : HomotopyCoherenceClass f₀ f₁)
    (G : HomotopyCoherenceClass f₁ f₂)
    (H : HomotopyCoherenceClass f₂ f₃) :
    trans (trans F G) H = trans F (trans G H) := by
  induction F using Quotient.inductionOn with
  | _ F =>
      induction G using Quotient.inductionOn with
      | _ G =>
          induction H using Quotient.inductionOn with
          | _ H => exact Quotient.sound ⟨HomotopyCoherence.transAssoc F G H⟩

theorem trans_congr
    {S X : Type u} [TopologicalSpace S] [TopologicalSpace X]
    {f₀ f₁ f₂ : C(S, X)}
    {F F' : HomotopyCoherenceClass f₀ f₁}
    {G G' : HomotopyCoherenceClass f₁ f₂}
    (hF : F = F') (hG : G = G') : trans F G = trans F' G' := by
  subst F'
  subst G'
  rfl

theorem reverse_trans_order
    {S X : Type u} [TopologicalSpace S] [TopologicalSpace X]
    {f₀ f₁ f₂ : C(S, X)}
    (F : HomotopyCoherenceClass f₀ f₁)
    (G : HomotopyCoherenceClass f₁ f₂) :
    reverse (trans F G) = trans (reverse G) (reverse F) := by
  induction F using Quotient.inductionOn with
  | _ F =>
      induction G using Quotient.inductionOn with
      | _ G =>
          change mk (F.trans G).symm = mk (G.symm.trans F.symm)
          rw [ContinuousMap.Homotopy.symm_trans]

theorem trans_left_cancel
    {S X : Type u} [TopologicalSpace S] [TopologicalSpace X]
    {f₀ f₁ f₂ : C(S, X)}
    (F : HomotopyCoherenceClass f₀ f₁)
    {G H : HomotopyCoherenceClass f₁ f₂}
    (h : trans F G = trans F H) : G = H := by
  calc
    G = trans (refl f₁) G := (refl_trans G).symm
    _ = trans (trans (reverse F) F) G := by rw [reverse_trans]
    _ = trans (reverse F) (trans F G) := trans_assoc _ _ _
    _ = trans (reverse F) (trans F H) := congrArg (trans (reverse F)) h
    _ = trans (trans (reverse F) F) H := (trans_assoc _ _ _).symm
    _ = trans (refl f₁) H := by rw [reverse_trans]
    _ = H := refl_trans H

theorem trans_right_cancel
    {S X : Type u} [TopologicalSpace S] [TopologicalSpace X]
    {f₀ f₁ f₂ : C(S, X)}
    {F G : HomotopyCoherenceClass f₀ f₁}
    (H : HomotopyCoherenceClass f₁ f₂)
    (h : trans F H = trans G H) : F = G := by
  calc
    F = trans F (refl f₁) := (trans_refl F).symm
    _ = trans F (trans H (reverse H)) := by rw [trans_reverse]
    _ = trans (trans F H) (reverse H) := (trans_assoc _ _ _).symm
    _ = trans (trans G H) (reverse H) := congrArg (fun K => trans K (reverse H)) h
    _ = trans G (trans H (reverse H)) := trans_assoc _ _ _
    _ = trans G (refl f₁) := by rw [trans_reverse]
    _ = G := trans_refl G

@[simp]
theorem postcomp_refl
    {S X Y : Type u}
    [TopologicalSpace S] [TopologicalSpace X] [TopologicalSpace Y]
    (h : C(X, Y)) (f : C(S, X)) :
    postcomp h (refl f) = refl (h.comp f) := rfl

theorem postcomp_trans
    {S X Y : Type u}
    [TopologicalSpace S] [TopologicalSpace X] [TopologicalSpace Y]
    {f₀ f₁ f₂ : C(S, X)} (h : C(X, Y))
    (F : HomotopyCoherenceClass f₀ f₁)
    (G : HomotopyCoherenceClass f₁ f₂) :
    postcomp h (trans F G) = trans (postcomp h F) (postcomp h G) := by
  induction F using Quotient.inductionOn with
  | _ F =>
      induction G using Quotient.inductionOn with
      | _ G =>
          apply congrArg mk
          ext z
          change h ((F.trans G) z) = _
          conv_rhs => rw [ContinuousMap.Homotopy.trans_apply]
          rw [ContinuousMap.Homotopy.trans_apply]
          split_ifs <;> rfl

@[simp]
theorem postcomp_reverse
    {S X Y : Type u}
    [TopologicalSpace S] [TopologicalSpace X] [TopologicalSpace Y]
    {f₀ f₁ : C(S, X)} (h : C(X, Y))
    (F : HomotopyCoherenceClass f₀ f₁) :
    postcomp h (reverse F) = reverse (postcomp h F) := by
  induction F using Quotient.inductionOn with
  | _ F => rfl

@[simp]
theorem precomp_refl
    {T S X : Type u}
    [TopologicalSpace T] [TopologicalSpace S] [TopologicalSpace X]
    (k : C(T, S)) (f : C(S, X)) :
    precomp k (refl f) = refl (f.comp k) := rfl

theorem precomp_trans
    {T S X : Type u}
    [TopologicalSpace T] [TopologicalSpace S] [TopologicalSpace X]
    {f₀ f₁ f₂ : C(S, X)} (k : C(T, S))
    (F : HomotopyCoherenceClass f₀ f₁)
    (G : HomotopyCoherenceClass f₁ f₂) :
    precomp k (trans F G) = trans (precomp k F) (precomp k G) := by
  induction F using Quotient.inductionOn with
  | _ F =>
      induction G using Quotient.inductionOn with
      | _ G => rfl

@[simp]
theorem precomp_reverse
    {T S X : Type u}
    [TopologicalSpace T] [TopologicalSpace S] [TopologicalSpace X]
    {f₀ f₁ : C(S, X)} (k : C(T, S))
    (F : HomotopyCoherenceClass f₀ f₁) :
    precomp k (reverse F) = reverse (precomp k F) := by
  induction F using Quotient.inductionOn with
  | _ F => rfl

@[simp]
theorem precomp_id
    {S X : Type u} [TopologicalSpace S] [TopologicalSpace X]
    {f₀ f₁ : C(S, X)} (F : HomotopyCoherenceClass f₀ f₁) :
    precomp (ContinuousMap.id S) F = F := by
  induction F using Quotient.inductionOn with
  | _ F => rfl

@[simp]
theorem postcomp_id
    {S X : Type u} [TopologicalSpace S] [TopologicalSpace X]
    {f₀ f₁ : C(S, X)} (F : HomotopyCoherenceClass f₀ f₁) :
    postcomp (ContinuousMap.id X) F = F := by
  induction F using Quotient.inductionOn with
  | _ F => rfl

theorem precomp_comp
    {T U S X : Type u}
    [TopologicalSpace T] [TopologicalSpace U] [TopologicalSpace S] [TopologicalSpace X]
    {f₀ f₁ : C(S, X)} (k : C(U, S)) (l : C(T, U))
    (F : HomotopyCoherenceClass f₀ f₁) :
    precomp l (precomp k F) = precomp (k.comp l) F := by
  induction F using Quotient.inductionOn with
  | _ F => rfl

theorem postcomp_comp
    {S X Y Z : Type u}
    [TopologicalSpace S] [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {f₀ f₁ : C(S, X)} (h : C(X, Y)) (k : C(Y, Z))
    (F : HomotopyCoherenceClass f₀ f₁) :
    postcomp k (postcomp h F) = postcomp (k.comp h) F := by
  induction F using Quotient.inductionOn with
  | _ F => rfl

theorem precomp_postcomp
    {T S X Y : Type u}
    [TopologicalSpace T] [TopologicalSpace S] [TopologicalSpace X] [TopologicalSpace Y]
    {f₀ f₁ : C(S, X)} (k : C(T, S)) (h : C(X, Y))
    (F : HomotopyCoherenceClass f₀ f₁) :
    precomp k (postcomp h F) = postcomp h (precomp k F) := by
  induction F using Quotient.inductionOn with
  | _ F => rfl

theorem naturality
    {S X Y : Type u} [TopologicalSpace S] [TopologicalSpace X] [TopologicalSpace Y]
    {f₀ f₁ : C(S, X)} {h₀ h₁ : C(X, Y)}
    (H : HomotopyCoherenceClass h₀ h₁)
    (F : HomotopyCoherenceClass f₀ f₁) :
    trans (postcomp h₀ F) (precomp f₁ H) =
      trans (precomp f₀ H) (postcomp h₁ F) := by
  induction H using Quotient.inductionOn with
  | _ H =>
      induction F using Quotient.inductionOn with
      | _ F => exact Quotient.sound ⟨HomotopyCoherence.naturality H F⟩

theorem self_naturality
    {X : Type u} [TopologicalSpace X]
    {f₀ : C(X, X)}
    (F : HomotopyCoherenceClass f₀ (ContinuousMap.id X)) :
    cast (postcomp f₀ F) rfl (ContinuousMap.comp_id f₀) =
      cast (precomp f₀ F) rfl (ContinuousMap.id_comp f₀) := by
  apply trans_right_cancel F
  induction F using Quotient.inductionOn with
  | _ H =>
      apply Quotient.sound
      refine ⟨?_⟩
      let P := ((ContinuousMap.Homotopy.refl f₀).comp H).cast
        rfl (ContinuousMap.comp_id f₀)
      let Q := (H.compContinuousMap f₀).cast
        rfl (ContinuousMap.id_comp f₀)
      have coherence := HomotopyCoherence.naturality H H
      have totalEnd : (ContinuousMap.id X).comp (ContinuousMap.id X) =
          ContinuousMap.id X := ContinuousMap.comp_id _
      have normalized := coherence.cast rfl totalEnd
      have left_eq :
          ((((ContinuousMap.Homotopy.refl f₀).comp H).trans
            (H.compContinuousMap (ContinuousMap.id X))).cast rfl totalEnd) = P.trans H := by
        ext z
        change (((ContinuousMap.Homotopy.refl f₀).comp H).trans
          (H.compContinuousMap (ContinuousMap.id X))) z = (P.trans H) z
        conv_lhs => rw [ContinuousMap.Homotopy.trans_apply]
        rw [ContinuousMap.Homotopy.trans_apply]
        split_ifs <;> rfl
      have right_eq :
          (((H.compContinuousMap f₀).trans
            ((ContinuousMap.Homotopy.refl (ContinuousMap.id X)).comp H)).cast
              rfl totalEnd) = Q.trans H := by
        ext z
        change ((H.compContinuousMap f₀).trans
          ((ContinuousMap.Homotopy.refl (ContinuousMap.id X)).comp H)) z = (Q.trans H) z
        conv_lhs => rw [ContinuousMap.Homotopy.trans_apply]
        rw [ContinuousMap.Homotopy.trans_apply]
        split_ifs <;> rfl
      rw [left_eq, right_eq] at normalized
      exact normalized

end HomotopyCoherenceClass

def boundaryRestrictedCellHomotopy
    {S A D X : Type u}
    [TopologicalSpace S] [TopologicalSpace A] [TopologicalSpace D]
    [TopologicalSpace X]
    (a : C(S, A)) (i : C(S, D))
    {fA₀ fA₁ : C(A, X)} {fD₀ fD₁ : C(D, X)}
    (_FA : ContinuousMap.Homotopy fA₀ fA₁)
    (FD : ContinuousMap.Homotopy fD₀ fD₁)
    (zero : fD₀.comp i = fA₀.comp a)
    (one : fD₁.comp i = fA₁.comp a) :
    ContinuousMap.Homotopy (fA₀.comp a) (fA₁.comp a) :=
  (FD.compContinuousMap i).cast zero one

theorem homotopyPathMap_boundaryRestrictedCellHomotopy
    {S A D X : Type u}
    [TopologicalSpace S] [TopologicalSpace A] [TopologicalSpace D]
    [TopologicalSpace X]
    (a : C(S, A)) (i : C(S, D))
    {fA₀ fA₁ : C(A, X)} {fD₀ fD₁ : C(D, X)}
    (FA : ContinuousMap.Homotopy fA₀ fA₁)
    (FD : ContinuousMap.Homotopy fD₀ fD₁)
    (zero : fD₀.comp i = fA₀.comp a)
    (one : fD₁.comp i = fA₁.comp a) :
    homotopyPathMap (boundaryRestrictedCellHomotopy a i FA FD zero one) =
      (homotopyPathMap FD).comp i := by
  ext s t
  rfl

theorem homotopyPathMap_compContinuousMap
    {S A X : Type u}
    [TopologicalSpace S] [TopologicalSpace A] [TopologicalSpace X]
    (a : C(S, A)) {f₀ f₁ : C(A, X)}
    (F : ContinuousMap.Homotopy f₀ f₁) :
    homotopyPathMap (F.compContinuousMap a) = (homotopyPathMap F).comp a := by
  ext s t
  rfl

def HomotopyBoundaryCoherence.ofCoherence
    {S A D X : Type u}
    [TopologicalSpace S] [TopologicalSpace A] [TopologicalSpace D]
    [TopologicalSpace X]
    (a : C(S, A)) (i : C(S, D))
    {fA₀ fA₁ : C(A, X)} {fD₀ fD₁ : C(D, X)}
    (FA : ContinuousMap.Homotopy fA₀ fA₁)
    (FD : ContinuousMap.Homotopy fD₀ fD₁)
    (zero : fD₀.comp i = fA₀.comp a)
    (one : fD₁.comp i = fA₁.comp a)
    (coherence : HomotopyCoherence
      (boundaryRestrictedCellHomotopy a i FA FD zero one)
      (FA.compContinuousMap a)) :
    HomotopyBoundaryCoherence a i FA FD where
  homotopy := coherence.homotopy.cast
    (homotopyPathMap_boundaryRestrictedCellHomotopy a i FA FD zero one)
    (homotopyPathMap_compContinuousMap a FA)
  zero_fixed := by
    intro p
    exact (coherence.zero_fixed p).trans (FA.map_zero_left (a p.2)).symm
  one_fixed := by
    intro p
    exact (coherence.one_fixed p).trans (FA.map_one_left (a p.2)).symm

theorem coherentRestrictionVerticalZero_boundary
    {S A D X : Type u}
    [TopologicalSpace S] [TopologicalSpace A] [TopologicalSpace D]
    [TopologicalSpace X]
    (a : C(S, A)) (i : C(S, D)) (hep : HasHomotopyExtensionProperty i)
    {fA₀ fA₁ : C(A, X)} {fD₀ fD₁ : C(D, X)}
    (FA : ContinuousMap.Homotopy fA₀ fA₁)
    (FD : ContinuousMap.Homotopy fD₀ fD₁)
    (coherence : HomotopyBoundaryCoherence a i FA FD)
    (p : UnitInterval × S) :
    coherentRestrictionVerticalZero a i hep FA FD coherence (p.1, i p.2) =
      FA (0, a p.2) := by
  calc
    (coherentRestrictionExtension a i hep FA FD coherence).homotopy (p.1, i p.2) 0 =
        coherence.homotopy (p.1, p.2) 0 :=
      congrArg (fun path : C(UnitInterval, X) => path 0)
        ((coherentRestrictionExtension a i hep FA FD coherence).boundary p)
    _ = FA (0, a p.2) := coherence.zero_fixed p

theorem coherentRestrictionTop_boundary
    {S A D X : Type u}
    [TopologicalSpace S] [TopologicalSpace A] [TopologicalSpace D]
    [TopologicalSpace X]
    (a : C(S, A)) (i : C(S, D)) (hep : HasHomotopyExtensionProperty i)
    {fA₀ fA₁ : C(A, X)} {fD₀ fD₁ : C(D, X)}
    (FA : ContinuousMap.Homotopy fA₀ fA₁)
    (FD : ContinuousMap.Homotopy fD₀ fD₁)
    (coherence : HomotopyBoundaryCoherence a i FA FD)
    (p : UnitInterval × S) :
    coherentRestrictionTop a i hep FA FD coherence (p.1, i p.2) =
      FA (p.1, a p.2) := by
  calc
    (coherentRestrictionExtension a i hep FA FD coherence).endpoint (i p.2) p.1 =
        (coherentRestrictionExtension a i hep FA FD coherence).homotopy (1, i p.2) p.1 :=
      congrArg (fun path : C(UnitInterval, X) => path p.1)
        ((coherentRestrictionExtension a i hep FA FD coherence).homotopy.map_one_left
          (i p.2)).symm
    _ = coherence.homotopy (1, p.2) p.1 :=
      congrArg (fun path : C(UnitInterval, X) => path p.1)
        ((coherentRestrictionExtension a i hep FA FD coherence).boundary (1, p.2))
    _ = homotopyPathMap FA (a p.2) p.1 :=
      congrArg (fun path : C(UnitInterval, X) => path p.1)
        (coherence.homotopy.map_one_left p.2)
    _ = FA (p.1, a p.2) := rfl

theorem coherentRestrictionVerticalOne_boundary
    {S A D X : Type u}
    [TopologicalSpace S] [TopologicalSpace A] [TopologicalSpace D]
    [TopologicalSpace X]
    (a : C(S, A)) (i : C(S, D)) (hep : HasHomotopyExtensionProperty i)
    {fA₀ fA₁ : C(A, X)} {fD₀ fD₁ : C(D, X)}
    (FA : ContinuousMap.Homotopy fA₀ fA₁)
    (FD : ContinuousMap.Homotopy fD₀ fD₁)
    (coherence : HomotopyBoundaryCoherence a i FA FD)
    (p : UnitInterval × S) :
    coherentRestrictionVerticalOne a i hep FA FD coherence (p.1, i p.2) =
      FA (1, a p.2) := by
  calc
    (coherentRestrictionExtension a i hep FA FD coherence).homotopy (p.1, i p.2) 1 =
        coherence.homotopy (p.1, p.2) 1 :=
      congrArg (fun path : C(UnitInterval, X) => path 1)
        ((coherentRestrictionExtension a i hep FA FD coherence).boundary p)
    _ = FA (1, a p.2) := coherence.one_fixed p

theorem coherentRestrictionCellHomotopy_boundary
    {S A D X : Type u}
    [TopologicalSpace S] [TopologicalSpace A] [TopologicalSpace D]
    [TopologicalSpace X]
    (a : C(S, A)) (i : C(S, D)) (hep : HasHomotopyExtensionProperty i)
    {fA₀ fA₁ : C(A, X)} {fD₀ fD₁ : C(D, X)}
    (FA : ContinuousMap.Homotopy fA₀ fA₁)
    (FD : ContinuousMap.Homotopy fD₀ fD₁)
    (coherence : HomotopyBoundaryCoherence a i FA FD)
    (p : UnitInterval × S) :
    pausedHomotopy FA (p.1, a p.2) =
      coherentRestrictionCellHomotopy a i hep FA FD coherence (p.1, i p.2) := by
  unfold pausedHomotopy coherentRestrictionCellHomotopy
  rw [ContinuousMap.Homotopy.trans_apply, ContinuousMap.Homotopy.trans_apply]
  split_ifs with houter
  · change fA₀ (a p.2) =
      coherentRestrictionVerticalZero a i hep FA FD coherence (_, i p.2)
    have hboundary := coherentRestrictionVerticalZero_boundary a i hep FA FD coherence
      (⟨2 * (p.1 : ℝ), by constructor <;> linarith [p.1.2.1, houter]⟩, p.2)
    exact (hboundary.trans (FA.map_zero_left (a p.2))).symm
  · rw [ContinuousMap.Homotopy.trans_apply, ContinuousMap.Homotopy.trans_apply]
    split_ifs with hinner
    · apply Eq.symm
      convert coherentRestrictionTop_boundary a i hep FA FD coherence
        (_, p.2) using 1
    · change fA₁ (a p.2) =
        coherentRestrictionVerticalOne a i hep FA FD coherence
          (unitInterval.symm _, i p.2)
      let t₁ : UnitInterval := ⟨2 * (p.1 : ℝ) - 1,
        unitInterval.two_mul_sub_one_mem_iff.2 ⟨(not_le.mp houter).le, p.1.2.2⟩⟩
      let t₂ : UnitInterval := ⟨2 * (t₁ : ℝ) - 1,
        unitInterval.two_mul_sub_one_mem_iff.2 ⟨(not_le.mp hinner).le, t₁.2.2⟩⟩
      have hboundary := coherentRestrictionVerticalOne_boundary a i hep FA FD coherence
        (unitInterval.symm t₂, p.2)
      convert (hboundary.trans (FA.map_one_left (a p.2))).symm using 1

noncomputable def pushoutHomotopyOfCoherentRestrictions
    {S A D X : Type u}
    [TopologicalSpace S] [TopologicalSpace A] [TopologicalSpace D]
    [TopologicalSpace X]
    (a : C(S, A)) (i : C(S, D)) (hep : HasHomotopyExtensionProperty i)
    (m₀ m₁ : C(AttachmentPushout a i, X))
    (FA : ContinuousMap.Homotopy
      (m₀.comp (pushout.inl (TopCat.ofHom a) (TopCat.ofHom i)).hom)
      (m₁.comp (pushout.inl (TopCat.ofHom a) (TopCat.ofHom i)).hom))
    (FD : ContinuousMap.Homotopy
      (m₀.comp (pushout.inr (TopCat.ofHom a) (TopCat.ofHom i)).hom)
      (m₁.comp (pushout.inr (TopCat.ofHom a) (TopCat.ofHom i)).hom))
    (coherence : HomotopyBoundaryCoherence a i FA FD) :
    ContinuousMap.Homotopy m₀ m₁ :=
  pushoutHomotopyOfRestrictions a i m₀ m₁ (pausedHomotopy FA)
    (coherentRestrictionCellHomotopy a i hep FA FD coherence)
    (coherentRestrictionCellHomotopy_boundary a i hep FA FD coherence)

noncomputable def homotopyEquivLeftHomotopy
    {A B : Type u} [TopologicalSpace A] [TopologicalSpace B]
    (e : A ≃ₕ B) :
    ContinuousMap.Homotopy (e.invFun.comp e.toFun) (ContinuousMap.id A) :=
  Classical.choice e.left_inv

noncomputable def homotopyEquivRightHomotopy
    {A B : Type u} [TopologicalSpace A] [TopologicalSpace B]
    (e : A ≃ₕ B) :
    ContinuousMap.Homotopy (e.toFun.comp e.invFun) (ContinuousMap.id B) :=
  Classical.choice e.right_inv

noncomputable def homotopyEquivMiddleAdjustment
    {A B : Type u} [TopologicalSpace A] [TopologicalSpace B]
    (e : A ≃ₕ B) :
    ContinuousMap.Homotopy (e.toFun.comp e.invFun)
      ((e.toFun.comp e.invFun).comp (e.toFun.comp e.invFun)) :=
  ((ContinuousMap.Homotopy.refl e.toFun).comp
      (homotopyEquivLeftHomotopy e).symm).compContinuousMap e.invFun

noncomputable def homotopyEquivAdjustedUnit
    {A B : Type u} [TopologicalSpace A] [TopologicalSpace B]
    (e : A ≃ₕ B) :
    ContinuousMap.Homotopy (ContinuousMap.id B) (e.toFun.comp e.invFun) :=
  (homotopyEquivRightHomotopy e).symm.trans
    ((homotopyEquivMiddleAdjustment e).trans
      ((homotopyEquivRightHomotopy e).compContinuousMap
        (e.toFun.comp e.invFun)))

noncomputable def homotopyEquivAdjustedRightHomotopy
    {A B : Type u} [TopologicalSpace A] [TopologicalSpace B]
    (e : A ≃ₕ B) :
    ContinuousMap.Homotopy (e.toFun.comp e.invFun) (ContinuousMap.id B) :=
  (homotopyEquivAdjustedUnit e).symm

open HomotopyCoherenceClass

noncomputable def homotopyEquivLeftHomotopyClass
    {A B : Type u} [TopologicalSpace A] [TopologicalSpace B]
    (e : A ≃ₕ B) :
    HomotopyCoherenceClass (e.invFun.comp e.toFun) (ContinuousMap.id A) :=
  mk (homotopyEquivLeftHomotopy e)

noncomputable def homotopyEquivRightHomotopyClass
    {A B : Type u} [TopologicalSpace A] [TopologicalSpace B]
    (e : A ≃ₕ B) :
    HomotopyCoherenceClass (e.toFun.comp e.invFun) (ContinuousMap.id B) :=
  mk (homotopyEquivRightHomotopy e)

noncomputable def homotopyEquivAdjustedRightHomotopyClass
    {A B : Type u} [TopologicalSpace A] [TopologicalSpace B]
    (e : A ≃ₕ B) :
    HomotopyCoherenceClass (e.toFun.comp e.invFun) (ContinuousMap.id B) :=
  mk (homotopyEquivAdjustedRightHomotopy e)

theorem homotopyEquivAdjustedRight_triangle_toFun
    {A B : Type u} [TopologicalSpace A] [TopologicalSpace B]
    (e : A ≃ₕ B) :
    precomp e.toFun (homotopyEquivAdjustedRightHomotopyClass e) =
      cast (postcomp e.toFun (homotopyEquivLeftHomotopyClass e))
        (ContinuousMap.comp_assoc e.toFun e.invFun e.toFun).symm
        ((ContinuousMap.comp_id e.toFun).trans
          (ContinuousMap.id_comp e.toFun).symm) := by
  let eta : HomotopyCoherenceClass (ContinuousMap.id B)
      (e.toFun.comp e.invFun) :=
    trans (reverse (homotopyEquivRightHomotopyClass e))
      (trans
        (precomp e.invFun
          (postcomp e.toFun (reverse (homotopyEquivLeftHomotopyClass e))))
        (precomp (e.toFun.comp e.invFun) (homotopyEquivRightHomotopyClass e)))
  have hadjusted : homotopyEquivAdjustedRightHomotopyClass e = reverse eta := rfl
  rw [hadjusted]
  rw [precomp_reverse e.toFun eta]
  have heta : eta =
      trans (reverse (homotopyEquivRightHomotopyClass e))
        (trans
          (precomp e.invFun
            (postcomp e.toFun (reverse (homotopyEquivLeftHomotopyClass e))))
          (precomp (e.toFun.comp e.invFun) (homotopyEquivRightHomotopyClass e))) := rfl
  let rest :=
    trans
      (precomp e.invFun
        (postcomp e.toFun (reverse (homotopyEquivLeftHomotopyClass e))))
      (precomp (e.toFun.comp e.invFun) (homotopyEquivRightHomotopyClass e))
  let distributed : HomotopyCoherenceClass
      ((ContinuousMap.id B).comp e.toFun)
      ((e.toFun.comp e.invFun).comp e.toFun) :=
    trans (precomp e.toFun (reverse (homotopyEquivRightHomotopyClass e)))
      (precomp e.toFun rest)
  have hdistributed : precomp e.toFun eta = distributed := by
    rw [heta]
    exact precomp_trans e.toFun (reverse (homotopyEquivRightHomotopyClass e)) rest
  rw [hdistributed]
  let reverseDistributed : HomotopyCoherenceClass
      ((e.toFun.comp e.invFun).comp e.toFun)
      ((ContinuousMap.id B).comp e.toFun) :=
    trans (reverse (precomp e.toFun rest))
      (reverse (precomp e.toFun (reverse (homotopyEquivRightHomotopyClass e))))
  have hreverseDistributed : reverse distributed = reverseDistributed := by
    dsimp only [distributed, reverseDistributed]
    exact reverse_trans_order _ _
  rw [hreverseDistributed]
  let middleInv :=
    precomp e.invFun
      (postcomp e.toFun (reverse (homotopyEquivLeftHomotopyClass e)))
  let rhoFg :=
    precomp (e.toFun.comp e.invFun) (homotopyEquivRightHomotopyClass e)
  have hrest : rest = trans middleInv rhoFg := rfl
  let firstPart :=
    trans (reverse (precomp e.toFun rhoFg))
      (reverse (precomp e.toFun middleInv))
  have hfirst : reverse (precomp e.toFun rest) = firstPart := by
    have hpre : precomp e.toFun rest =
        trans (precomp e.toFun middleInv) (precomp e.toFun rhoFg) := by
      rw [hrest]
      exact precomp_trans _ _ _
    rw [hpre]
    exact reverse_trans_order _ _
  have hlast :
      reverse (precomp e.toFun (reverse (homotopyEquivRightHomotopyClass e))) =
        precomp e.toFun (homotopyEquivRightHomotopyClass e) := by
    rw [precomp_reverse, reverse_reverse]
  let expanded : HomotopyCoherenceClass
      ((e.toFun.comp e.invFun).comp e.toFun)
      ((ContinuousMap.id B).comp e.toFun) :=
    trans firstPart (precomp e.toFun (homotopyEquivRightHomotopyClass e))
  have hexpanded : reverseDistributed = expanded := by
    dsimp only [reverseDistributed, expanded]
    calc
      trans (reverse (precomp e.toFun rest))
          (reverse (precomp e.toFun (reverse (homotopyEquivRightHomotopyClass e)))) =
          trans firstPart
            (reverse (precomp e.toFun (reverse (homotopyEquivRightHomotopyClass e)))) :=
        congrArg (fun K => trans K
          (reverse (precomp e.toFun (reverse (homotopyEquivRightHomotopyClass e)))))
          hfirst
      _ = trans firstPart (precomp e.toFun (homotopyEquivRightHomotopyClass e)) :=
        congrArg (trans firstPart) hlast
  rw [hexpanded]
  let u := (e.toFun.comp e.invFun).comp e.toFun
  let P : HomotopyCoherenceClass u e.toFun :=
    cast (postcomp e.toFun (homotopyEquivLeftHomotopyClass e))
      (ContinuousMap.comp_assoc e.toFun e.invFun e.toFun).symm
      (ContinuousMap.comp_id e.toFun)
  let Aclass := postcomp (e.toFun.comp e.invFun) P
  let Bclass := precomp e.toFun (homotopyEquivRightHomotopyClass e)
  let Craw := precomp u (homotopyEquivRightHomotopyClass e)
  let Cclass : HomotopyCoherenceClass
      ((e.toFun.comp e.invFun).comp u) u :=
    cast Craw rfl (ContinuousMap.id_comp u)
  let Draw := postcomp (ContinuousMap.id B) P
  let Dclass : HomotopyCoherenceClass u ((ContinuousMap.id B).comp e.toFun) :=
    cast Draw (ContinuousMap.id_comp u) rfl
  have hnatRaw := naturality (homotopyEquivRightHomotopyClass e) P
  have hright : trans Craw Draw = trans Cclass Dclass := by
    have hcast := cast_trans Craw Draw rfl (ContinuousMap.id_comp u) rfl
    simpa only [cast_rfl] using hcast
  have hnat : trans Aclass Bclass = trans Cclass Dclass :=
    hnatRaw.trans hright
  have hconjugate : trans (reverse Cclass) (trans Aclass Bclass) = Dclass := by
    calc
      trans (reverse Cclass) (trans Aclass Bclass) =
          trans (reverse Cclass) (trans Cclass Dclass) :=
        congrArg (trans (reverse Cclass)) hnat
      _ = trans (trans (reverse Cclass) Cclass) Dclass :=
        (trans_assoc _ _ _).symm
      _ = Dclass := by simp
  have hCsegment : reverse (precomp e.toFun rhoFg) = reverse Cclass := by
    dsimp only [rhoFg, Cclass, Craw]
    rw [precomp_comp]
    rw [reverse_cast]
    exact (cast_self _ _ _).symm
  have hMiddleSegment : reverse (precomp e.toFun middleInv) = Aclass := by
    have hself := self_naturality (homotopyEquivLeftHomotopyClass e)
    have hselfF := congrArg (postcomp e.toFun) hself
    rw [postcomp_cast, postcomp_cast] at hselfF
    have hMiddleRaw : reverse (precomp e.toFun middleInv) =
        postcomp e.toFun
          (precomp (e.invFun.comp e.toFun) (homotopyEquivLeftHomotopyClass e)) := by
      dsimp only [middleInv]
      rw [precomp_comp, precomp_postcomp, precomp_reverse, postcomp_reverse]
      exact reverse_reverse _
    rw [hMiddleRaw]
    exact hselfF.symm
  have hExpandedConjugate : expanded =
      trans (reverse Cclass) (trans Aclass Bclass) := by
    have hFirstPart : firstPart = trans (reverse Cclass) Aclass := by
      dsimp only [firstPart]
      exact trans_congr hCsegment hMiddleSegment
    have hAll := trans_congr hFirstPart (rfl : Bclass = Bclass)
    exact hAll.trans (trans_assoc _ _ _)
  rw [hExpandedConjugate, hconjugate]
  have hD : Dclass = cast (postcomp e.toFun (homotopyEquivLeftHomotopyClass e))
      (ContinuousMap.comp_assoc e.toFun e.invFun e.toFun).symm
      ((ContinuousMap.comp_id e.toFun).trans
        (ContinuousMap.id_comp e.toFun).symm) := by
    dsimp only [Dclass, Draw, P, homotopyEquivLeftHomotopyClass,
      HomotopyCoherenceClass.postcomp, HomotopyCoherenceClass.cast,
      HomotopyCoherenceClass.mk]
    apply congrArg (Quotient.mk (homotopyCoherenceSetoid _ _))
    ext z
    rfl
  exact hD

theorem homotopyEquivAdjustedRight_triangle_invFun
    {A B : Type u} [TopologicalSpace A] [TopologicalSpace B]
    (e : A ≃ₕ B) :
    cast (postcomp e.invFun (homotopyEquivAdjustedRightHomotopyClass e))
        (ContinuousMap.comp_assoc e.invFun e.toFun e.invFun).symm
        ((ContinuousMap.comp_id e.invFun).trans
          (ContinuousMap.id_comp e.invFun).symm) =
      precomp e.invFun (homotopyEquivLeftHomotopyClass e) := by
  let v := (e.invFun.comp e.toFun).comp e.invFun
  let q : HomotopyCoherenceClass v e.invFun :=
    cast (postcomp e.invFun (homotopyEquivAdjustedRightHomotopyClass e))
      (ContinuousMap.comp_assoc e.invFun e.toFun e.invFun).symm
      (ContinuousMap.comp_id e.invFun)
  let p : HomotopyCoherenceClass v e.invFun :=
    cast (precomp e.invFun (homotopyEquivLeftHomotopyClass e))
      rfl (ContinuousMap.id_comp e.invFun)
  have hfirst := homotopyEquivAdjustedRight_triangle_toFun e
  have hselfR := self_naturality (homotopyEquivAdjustedRightHomotopyClass e)
  have hgf : postcomp (e.invFun.comp e.toFun) q =
      postcomp (e.invFun.comp e.toFun) p := by
    have hs := congrArg (postcomp e.invFun) hselfR
    rw [postcomp_cast, postcomp_cast] at hs
    have hf := congrArg (precomp e.invFun) hfirst
    rw [precomp_cast] at hf
    have hfg := congrArg (postcomp e.invFun) hf
    rw [postcomp_cast] at hfg
    have hchain := hs.trans hfg
    exact hchain
  have hnatRaw := naturality (homotopyEquivLeftHomotopyClass e) q
  have hnatQ : trans (postcomp (e.invFun.comp e.toFun) q) p =
      trans (precomp v (homotopyEquivLeftHomotopyClass e)) q :=
    hnatRaw
  have hnatPRaw := naturality (homotopyEquivLeftHomotopyClass e) p
  have hnatP : trans (postcomp (e.invFun.comp e.toFun) p) p =
      trans (precomp v (homotopyEquivLeftHomotopyClass e)) p :=
    hnatPRaw
  have hcomposite : trans (precomp v (homotopyEquivLeftHomotopyClass e)) q =
      trans (precomp v (homotopyEquivLeftHomotopyClass e)) p := by
    calc
      trans (precomp v (homotopyEquivLeftHomotopyClass e)) q =
          trans (postcomp (e.invFun.comp e.toFun) q) p := hnatQ.symm
      _ = trans (postcomp (e.invFun.comp e.toFun) p) p :=
        congrArg (fun K => trans K p) hgf
      _ = trans (precomp v (homotopyEquivLeftHomotopyClass e)) p := hnatP
  have hqp : q = p :=
    trans_left_cancel (precomp v (homotopyEquivLeftHomotopyClass e)) hcomposite
  rw [show cast (postcomp e.invFun (homotopyEquivAdjustedRightHomotopyClass e))
      (ContinuousMap.comp_assoc e.invFun e.toFun e.invFun).symm
      ((ContinuousMap.comp_id e.invFun).trans
        (ContinuousMap.id_comp e.invFun).symm) =
      cast q rfl (ContinuousMap.id_comp e.invFun).symm by
    dsimp only [q]
    rw [HomotopyCoherenceClass.cast_cast]]
  rw [hqp]
  dsimp only [p]
  rw [HomotopyCoherenceClass.cast_cast]
  exact cast_self _ _ _

noncomputable def homotopyEquivAdjustedRight_triangle_invFunCoherence
    {A B : Type u} [TopologicalSpace A] [TopologicalSpace B]
    (e : A ≃ₕ B) :
    HomotopyCoherence
      (((ContinuousMap.Homotopy.refl e.invFun).comp
        (homotopyEquivAdjustedRightHomotopy e)).cast
          (ContinuousMap.comp_assoc e.invFun e.toFun e.invFun).symm
          ((ContinuousMap.comp_id e.invFun).trans
            (ContinuousMap.id_comp e.invFun).symm))
      ((homotopyEquivLeftHomotopy e).compContinuousMap e.invFun) :=
  Classical.choice
    (Quotient.exact (homotopyEquivAdjustedRight_triangle_invFun e))

noncomputable def attachmentBaseCoprojection
    {S A D : Type u} [TopologicalSpace S] [TopologicalSpace A] [TopologicalSpace D]
    (a : C(S, A)) (i : C(S, D)) : C(A, AttachmentPushout a i) :=
  (pushout.inl (TopCat.ofHom a) (TopCat.ofHom i)).hom

noncomputable def attachmentCellCoprojection
    {S A D : Type u} [TopologicalSpace S] [TopologicalSpace A] [TopologicalSpace D]
    (a : C(S, A)) (i : C(S, D)) : C(D, AttachmentPushout a i) :=
  (pushout.inr (TopCat.ofHom a) (TopCat.ofHom i)).hom

noncomputable def pushoutBaseChangeBoundaryHomotopy
    {S A B D : Type u}
    [TopologicalSpace S] [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace D]
    (e : A ≃ₕ B) (i : C(S, D)) (a : C(S, B)) :
    ContinuousMap.Homotopy
      ((attachmentCellCoprojection a i).comp i)
      (((attachmentBaseCoprojection a i).comp e.toFun).comp (e.invFun.comp a)) where
  toFun p := attachmentBaseCoprojection a i
    ((homotopyEquivAdjustedRightHomotopy e).symm (p.1, a p.2))
  continuous_toFun := (attachmentBaseCoprojection a i).continuous.comp
    ((homotopyEquivAdjustedRightHomotopy e).symm.continuous.comp
      (continuous_fst.prodMk (a.continuous.comp continuous_snd)))
  map_zero_left := by
    intro s
    have hcondition := ConcreteCategory.congr_hom
      (pushout.condition (f := TopCat.ofHom a) (g := TopCat.ofHom i)) s
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hcondition
    calc
      attachmentBaseCoprojection a i
          ((homotopyEquivAdjustedRightHomotopy e).symm (0, a s)) =
          attachmentBaseCoprojection a i (a s) :=
        congrArg (attachmentBaseCoprojection a i)
          ((homotopyEquivAdjustedRightHomotopy e).symm.map_zero_left (a s))
      _ = attachmentCellCoprojection a i (i s) := hcondition
  map_one_left := by
    intro s
    exact congrArg (attachmentBaseCoprojection a i)
      ((homotopyEquivAdjustedRightHomotopy e).symm.map_one_left (a s))

noncomputable def pushoutBaseChangeExtension
    {S A B D : Type u}
    [TopologicalSpace S] [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace D]
    (e : A ≃ₕ B) (i : C(S, D))
    (hep : HasHomotopyExtensionProperty i) (a : C(S, B)) :
    HomotopyExtension i (attachmentCellCoprojection a i)
      (pushoutBaseChangeBoundaryHomotopy e i a) :=
  Classical.choice (hep (attachmentCellCoprojection a i)
    (pushoutBaseChangeBoundaryHomotopy e i a))

noncomputable def pushoutBaseChangeCorrectedCell
    {S A B D : Type u}
    [TopologicalSpace S] [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace D]
    (e : A ≃ₕ B) (i : C(S, D))
    (hep : HasHomotopyExtensionProperty i) (a : C(S, B)) :
    C(D, AttachmentPushout a i) :=
  (pushoutBaseChangeExtension e i hep a).endpoint

theorem pushoutBaseChangeForwardCondition
    {S A B D : Type u}
    [TopologicalSpace S] [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace D]
    (e : A ≃ₕ B) (i : C(S, D))
    (hep : HasHomotopyExtensionProperty i) (a : C(S, B)) :
    TopCat.ofHom (e.invFun.comp a) ≫
        TopCat.ofHom ((attachmentBaseCoprojection a i).comp e.toFun) =
      TopCat.ofHom i ≫ TopCat.ofHom
        (pushoutBaseChangeCorrectedCell e i hep a) := by
  apply ConcreteCategory.hom_ext
  intro s
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
  have hboundary := (pushoutBaseChangeExtension e i hep a).boundary (1, s)
  calc
    attachmentBaseCoprojection a i (e.toFun (e.invFun (a s))) =
        pushoutBaseChangeBoundaryHomotopy e i a (1, s) :=
      (pushoutBaseChangeBoundaryHomotopy e i a).map_one_left s |>.symm
    _ = (pushoutBaseChangeExtension e i hep a).homotopy (1, i s) :=
      hboundary.symm
    _ = pushoutBaseChangeCorrectedCell e i hep a (i s) :=
      (pushoutBaseChangeExtension e i hep a).homotopy.map_one_left (i s)

noncomputable def pushoutBaseChangeForward
    {S A B D : Type u}
    [TopologicalSpace S] [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace D]
    (e : A ≃ₕ B) (i : C(S, D))
    (hep : HasHomotopyExtensionProperty i) (a : C(S, B)) :
    C(AttachmentPushout (e.invFun.comp a) i, AttachmentPushout a i) :=
  (pushout.desc
    (TopCat.ofHom ((attachmentBaseCoprojection a i).comp e.toFun))
    (TopCat.ofHom (pushoutBaseChangeCorrectedCell e i hep a))
    (pushoutBaseChangeForwardCondition e i hep a)).hom

theorem pushoutBaseChangeInverseCondition
    {S A B D : Type u}
    [TopologicalSpace S] [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace D]
    (e : A ≃ₕ B) (i : C(S, D)) (a : C(S, B)) :
    TopCat.ofHom a ≫ TopCat.ofHom
        ((attachmentBaseCoprojection (e.invFun.comp a) i).comp e.invFun) =
      TopCat.ofHom i ≫ TopCat.ofHom
        (attachmentCellCoprojection (e.invFun.comp a) i) := by
  apply ConcreteCategory.hom_ext
  intro s
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
  have hcondition := ConcreteCategory.congr_hom
    (pushout.condition (f := TopCat.ofHom (e.invFun.comp a)) (g := TopCat.ofHom i)) s
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hcondition
  exact hcondition

noncomputable def pushoutBaseChangeInverse
    {S A B D : Type u}
    [TopologicalSpace S] [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace D]
    (e : A ≃ₕ B) (i : C(S, D)) (a : C(S, B)) :
    C(AttachmentPushout a i, AttachmentPushout (e.invFun.comp a) i) :=
  (pushout.desc
    (TopCat.ofHom ((attachmentBaseCoprojection (e.invFun.comp a) i).comp e.invFun))
    (TopCat.ofHom (attachmentCellCoprojection (e.invFun.comp a) i))
    (pushoutBaseChangeInverseCondition e i a)).hom

@[simp]
theorem pushoutBaseChangeForward_base
    {S A B D : Type u}
    [TopologicalSpace S] [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace D]
    (e : A ≃ₕ B) (i : C(S, D))
    (hep : HasHomotopyExtensionProperty i) (a : C(S, B)) (x : A) :
    pushoutBaseChangeForward e i hep a
        (attachmentBaseCoprojection (e.invFun.comp a) i x) =
      attachmentBaseCoprojection a i (e.toFun x) :=
  ConcreteCategory.congr_hom
    (pushout.inl_desc
      (TopCat.ofHom ((attachmentBaseCoprojection a i).comp e.toFun))
      (TopCat.ofHom (pushoutBaseChangeCorrectedCell e i hep a))
      (pushoutBaseChangeForwardCondition e i hep a)) x

@[simp]
theorem pushoutBaseChangeForward_cell
    {S A B D : Type u}
    [TopologicalSpace S] [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace D]
    (e : A ≃ₕ B) (i : C(S, D))
    (hep : HasHomotopyExtensionProperty i) (a : C(S, B)) (x : D) :
    pushoutBaseChangeForward e i hep a
        (attachmentCellCoprojection (e.invFun.comp a) i x) =
      pushoutBaseChangeCorrectedCell e i hep a x :=
  ConcreteCategory.congr_hom
    (pushout.inr_desc
      (TopCat.ofHom ((attachmentBaseCoprojection a i).comp e.toFun))
      (TopCat.ofHom (pushoutBaseChangeCorrectedCell e i hep a))
      (pushoutBaseChangeForwardCondition e i hep a)) x

@[simp]
theorem pushoutBaseChangeInverse_base
    {S A B D : Type u}
    [TopologicalSpace S] [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace D]
    (e : A ≃ₕ B) (i : C(S, D)) (a : C(S, B)) (x : B) :
    pushoutBaseChangeInverse e i a (attachmentBaseCoprojection a i x) =
      attachmentBaseCoprojection (e.invFun.comp a) i (e.invFun x) :=
  ConcreteCategory.congr_hom
    (pushout.inl_desc
      (TopCat.ofHom ((attachmentBaseCoprojection (e.invFun.comp a) i).comp e.invFun))
      (TopCat.ofHom (attachmentCellCoprojection (e.invFun.comp a) i))
      (pushoutBaseChangeInverseCondition e i a)) x

@[simp]
theorem pushoutBaseChangeInverse_cell
    {S A B D : Type u}
    [TopologicalSpace S] [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace D]
    (e : A ≃ₕ B) (i : C(S, D)) (a : C(S, B)) (x : D) :
    pushoutBaseChangeInverse e i a (attachmentCellCoprojection a i x) =
      attachmentCellCoprojection (e.invFun.comp a) i x :=
  ConcreteCategory.congr_hom
    (pushout.inr_desc
      (TopCat.ofHom ((attachmentBaseCoprojection (e.invFun.comp a) i).comp e.invFun))
      (TopCat.ofHom (attachmentCellCoprojection (e.invFun.comp a) i))
      (pushoutBaseChangeInverseCondition e i a)) x

noncomputable def pushoutBaseChangeRightComposite
    {S A B D : Type u}
    [TopologicalSpace S] [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace D]
    (e : A ≃ₕ B) (i : C(S, D))
    (hep : HasHomotopyExtensionProperty i) (a : C(S, B)) :
    C(AttachmentPushout a i, AttachmentPushout a i) :=
  (pushoutBaseChangeForward e i hep a).comp (pushoutBaseChangeInverse e i a)

noncomputable def pushoutBaseChangeRightBaseHomotopy
    {S A B D : Type u}
    [TopologicalSpace S] [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace D]
    (e : A ≃ₕ B) (i : C(S, D))
    (hep : HasHomotopyExtensionProperty i) (a : C(S, B)) :
    ContinuousMap.Homotopy
      ((pushoutBaseChangeRightComposite e i hep a).comp
        (attachmentBaseCoprojection a i))
      ((ContinuousMap.id (AttachmentPushout a i)).comp
        (attachmentBaseCoprojection a i)) where
  toFun p := attachmentBaseCoprojection a i (homotopyEquivAdjustedRightHomotopy e p)
  continuous_toFun := (attachmentBaseCoprojection a i).continuous.comp
    (homotopyEquivAdjustedRightHomotopy e).continuous
  map_zero_left := by
    intro b
    calc
      attachmentBaseCoprojection a i (homotopyEquivAdjustedRightHomotopy e (0, b)) =
          attachmentBaseCoprojection a i (e.toFun (e.invFun b)) :=
        congrArg (attachmentBaseCoprojection a i)
          ((homotopyEquivAdjustedRightHomotopy e).map_zero_left b)
      _ = pushoutBaseChangeRightComposite e i hep a
          (attachmentBaseCoprojection a i b) := by
        simp [pushoutBaseChangeRightComposite]
  map_one_left := by
    intro b
    exact congrArg (attachmentBaseCoprojection a i)
      ((homotopyEquivAdjustedRightHomotopy e).map_one_left b)

noncomputable def pushoutBaseChangeRightCellHomotopy
    {S A B D : Type u}
    [TopologicalSpace S] [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace D]
    (e : A ≃ₕ B) (i : C(S, D))
    (hep : HasHomotopyExtensionProperty i) (a : C(S, B)) :
    ContinuousMap.Homotopy
      ((pushoutBaseChangeRightComposite e i hep a).comp
        (attachmentCellCoprojection a i))
      ((ContinuousMap.id (AttachmentPushout a i)).comp
        (attachmentCellCoprojection a i)) where
  toFun := (pushoutBaseChangeExtension e i hep a).homotopy.symm
  continuous_toFun :=
    (pushoutBaseChangeExtension e i hep a).homotopy.symm.continuous
  map_zero_left := by
    intro d
    calc
      (pushoutBaseChangeExtension e i hep a).homotopy.symm (0, d) =
          pushoutBaseChangeCorrectedCell e i hep a d :=
        (pushoutBaseChangeExtension e i hep a).homotopy.symm.map_zero_left d
      _ = pushoutBaseChangeRightComposite e i hep a
          (attachmentCellCoprojection a i d) := by
        simp [pushoutBaseChangeRightComposite]
  map_one_left := by
    intro d
    exact (pushoutBaseChangeExtension e i hep a).homotopy.symm.map_one_left d

noncomputable def pushoutBaseChangeRightHomotopy
    {S A B D : Type u}
    [TopologicalSpace S] [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace D]
    (e : A ≃ₕ B) (i : C(S, D))
    (hep : HasHomotopyExtensionProperty i) (a : C(S, B)) :
    ContinuousMap.Homotopy
      (pushoutBaseChangeRightComposite e i hep a)
      (ContinuousMap.id (AttachmentPushout a i)) :=
  pushoutHomotopyOfRestrictions a i
    (pushoutBaseChangeRightComposite e i hep a)
    (ContinuousMap.id (AttachmentPushout a i))
    (pushoutBaseChangeRightBaseHomotopy e i hep a)
    (pushoutBaseChangeRightCellHomotopy e i hep a) (by
      intro p
      change attachmentBaseCoprojection a i
          (homotopyEquivAdjustedRightHomotopy e (p.1, a p.2)) =
        (pushoutBaseChangeExtension e i hep a).homotopy.symm (p.1, i p.2)
      rw [ContinuousMap.Homotopy.symm_apply]
      have hboundary := (pushoutBaseChangeExtension e i hep a).boundary
        (unitInterval.symm p.1, p.2)
      rw [hboundary]
      change attachmentBaseCoprojection a i
          (homotopyEquivAdjustedRightHomotopy e (p.1, a p.2)) =
        attachmentBaseCoprojection a i
          ((homotopyEquivAdjustedRightHomotopy e).symm
            (unitInterval.symm p.1, a p.2))
      rw [ContinuousMap.Homotopy.symm_apply, unitInterval.symm_symm])

noncomputable def pushoutBaseChangeLeftComposite
    {S A B D : Type u}
    [TopologicalSpace S] [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace D]
    (e : A ≃ₕ B) (i : C(S, D))
    (hep : HasHomotopyExtensionProperty i) (a : C(S, B)) :
    C(AttachmentPushout (e.invFun.comp a) i,
      AttachmentPushout (e.invFun.comp a) i) :=
  (pushoutBaseChangeInverse e i a).comp (pushoutBaseChangeForward e i hep a)

noncomputable def pushoutBaseChangeLeftBaseHomotopy
    {S A B D : Type u}
    [TopologicalSpace S] [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace D]
    (e : A ≃ₕ B) (i : C(S, D))
    (hep : HasHomotopyExtensionProperty i) (a : C(S, B)) :
    ContinuousMap.Homotopy
      ((pushoutBaseChangeLeftComposite e i hep a).comp
        (attachmentBaseCoprojection (e.invFun.comp a) i))
      ((ContinuousMap.id (AttachmentPushout (e.invFun.comp a) i)).comp
        (attachmentBaseCoprojection (e.invFun.comp a) i)) where
  toFun p := attachmentBaseCoprojection (e.invFun.comp a) i
    (homotopyEquivLeftHomotopy e p)
  continuous_toFun := (attachmentBaseCoprojection (e.invFun.comp a) i).continuous.comp
    (homotopyEquivLeftHomotopy e).continuous
  map_zero_left := by
    intro x
    calc
      attachmentBaseCoprojection (e.invFun.comp a) i
          (homotopyEquivLeftHomotopy e (0, x)) =
          attachmentBaseCoprojection (e.invFun.comp a) i (e.invFun (e.toFun x)) :=
        congrArg (attachmentBaseCoprojection (e.invFun.comp a) i)
          ((homotopyEquivLeftHomotopy e).map_zero_left x)
      _ = pushoutBaseChangeLeftComposite e i hep a
          (attachmentBaseCoprojection (e.invFun.comp a) i x) := by
        simp [pushoutBaseChangeLeftComposite]
  map_one_left := by
    intro x
    exact congrArg (attachmentBaseCoprojection (e.invFun.comp a) i)
      ((homotopyEquivLeftHomotopy e).map_one_left x)

noncomputable def pushoutBaseChangeLeftCellHomotopy
    {S A B D : Type u}
    [TopologicalSpace S] [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace D]
    (e : A ≃ₕ B) (i : C(S, D))
    (hep : HasHomotopyExtensionProperty i) (a : C(S, B)) :
    ContinuousMap.Homotopy
      ((pushoutBaseChangeLeftComposite e i hep a).comp
        (attachmentCellCoprojection (e.invFun.comp a) i))
      ((ContinuousMap.id (AttachmentPushout (e.invFun.comp a) i)).comp
        (attachmentCellCoprojection (e.invFun.comp a) i)) where
  toFun p := pushoutBaseChangeInverse e i a
    ((pushoutBaseChangeExtension e i hep a).homotopy.symm p)
  continuous_toFun := (pushoutBaseChangeInverse e i a).continuous.comp
    (pushoutBaseChangeExtension e i hep a).homotopy.symm.continuous
  map_zero_left := by
    intro d
    calc
      pushoutBaseChangeInverse e i a
          ((pushoutBaseChangeExtension e i hep a).homotopy.symm (0, d)) =
          pushoutBaseChangeInverse e i a
            (pushoutBaseChangeCorrectedCell e i hep a d) :=
        congrArg (pushoutBaseChangeInverse e i a)
          ((pushoutBaseChangeExtension e i hep a).homotopy.symm.map_zero_left d)
      _ = pushoutBaseChangeLeftComposite e i hep a
          (attachmentCellCoprojection (e.invFun.comp a) i d) := by
        simp [pushoutBaseChangeLeftComposite]
  map_one_left := by
    intro d
    calc
      pushoutBaseChangeInverse e i a
          ((pushoutBaseChangeExtension e i hep a).homotopy.symm (1, d)) =
          pushoutBaseChangeInverse e i a (attachmentCellCoprojection a i d) :=
        congrArg (pushoutBaseChangeInverse e i a)
          ((pushoutBaseChangeExtension e i hep a).homotopy.symm.map_one_left d)
      _ = attachmentCellCoprojection (e.invFun.comp a) i d :=
        pushoutBaseChangeInverse_cell e i a d

noncomputable def pushoutBaseChangeLeftBoundaryCoherence
    {S A B D : Type u}
    [TopologicalSpace S] [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace D]
    (e : A ≃ₕ B)
    (i : C(S, D)) (hep : HasHomotopyExtensionProperty i) (a : C(S, B)) :
    HomotopyBoundaryCoherence (e.invFun.comp a) i
      (pushoutBaseChangeLeftBaseHomotopy e i hep a)
      (pushoutBaseChangeLeftCellHomotopy e i hep a) := by
  let a₀ := e.invFun.comp a
  let m₀ := pushoutBaseChangeLeftComposite e i hep a
  let m₁ := ContinuousMap.id (AttachmentPushout a₀ i)
  let FA := pushoutBaseChangeLeftBaseHomotopy e i hep a
  let FD := pushoutBaseChangeLeftCellHomotopy e i hep a
  have zero :
      (m₀.comp (attachmentCellCoprojection a₀ i)).comp i =
        (m₀.comp (attachmentBaseCoprojection a₀ i)).comp a₀ := by
    ext s
    have hcondition := ConcreteCategory.congr_hom
      (pushout.condition (f := TopCat.ofHom a₀) (g := TopCat.ofHom i)) s
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hcondition
    exact congrArg m₀ hcondition.symm
  have one :
      (m₁.comp (attachmentCellCoprojection a₀ i)).comp i =
        (m₁.comp (attachmentBaseCoprojection a₀ i)).comp a₀ := by
    ext s
    have hcondition := ConcreteCategory.congr_hom
      (pushout.condition (f := TopCat.ofHom a₀) (g := TopCat.ofHom i)) s
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hcondition
    exact congrArg m₁ hcondition.symm
  apply HomotopyBoundaryCoherence.ofCoherence a₀ i FA FD zero one
  let triangle :=
    ((homotopyEquivAdjustedRight_triangle_invFunCoherence e).precomp a).postcomp
      (attachmentBaseCoprojection a₀ i)
  convert triangle using 1
  · ext s
    simp [a₀, pushoutBaseChangeLeftComposite]
  · ext s
    rfl
  · apply homotopy_heq_of_pointwise <;> try assumption
    intro p
    change pushoutBaseChangeInverse e i a
        ((pushoutBaseChangeExtension e i hep a).homotopy.symm (p.1, i p.2)) =
      attachmentBaseCoprojection a₀ i
        (e.invFun (homotopyEquivAdjustedRightHomotopy e (p.1, a p.2)))
    rw [ContinuousMap.Homotopy.symm_apply]
    have hboundary := (pushoutBaseChangeExtension e i hep a).boundary
      (unitInterval.symm p.1, p.2)
    rw [hboundary]
    change pushoutBaseChangeInverse e i a
        (attachmentBaseCoprojection a i
          ((homotopyEquivAdjustedRightHomotopy e).symm
            (unitInterval.symm p.1, a p.2))) = _
    rw [ContinuousMap.Homotopy.symm_apply, unitInterval.symm_symm,
      pushoutBaseChangeInverse_base]
  · apply homotopy_heq_of_pointwise <;> try assumption
    intro p
    rfl

noncomputable def pushoutBaseChangeLeftHomotopy
    {S A B D : Type u}
    [TopologicalSpace S] [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace D]
    (e : A ≃ₕ B)
    (i : C(S, D)) (hep : HasHomotopyExtensionProperty i) (a : C(S, B)) :
    ContinuousMap.Homotopy
      (pushoutBaseChangeLeftComposite e i hep a)
      (ContinuousMap.id (AttachmentPushout (e.invFun.comp a) i)) :=
  pushoutHomotopyOfCoherentRestrictions (e.invFun.comp a) i hep
    (pushoutBaseChangeLeftComposite e i hep a)
    (ContinuousMap.id (AttachmentPushout (e.invFun.comp a) i))
    (pushoutBaseChangeLeftBaseHomotopy e i hep a)
    (pushoutBaseChangeLeftCellHomotopy e i hep a)
    (pushoutBaseChangeLeftBoundaryCoherence e i hep a)

noncomputable def pushoutBaseChangeHomotopyEquiv
    {S A B D : Type u}
    [TopologicalSpace S] [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace D]
    (e : A ≃ₕ B) (i : C(S, D))
    (hep : HasHomotopyExtensionProperty i) (a : C(S, B)) :
    AttachmentPushout (e.invFun.comp a) i ≃ₕ AttachmentPushout a i where
  toFun := pushoutBaseChangeForward e i hep a
  invFun := pushoutBaseChangeInverse e i a
  left_inv := ⟨pushoutBaseChangeLeftHomotopy e i hep a⟩
  right_inv := ⟨pushoutBaseChangeRightHomotopy e i hep a⟩

@[simp]
theorem pushoutBaseChangeHomotopyEquiv_base
    {S A B D : Type u}
    [TopologicalSpace S] [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace D]
    (e : A ≃ₕ B) (i : C(S, D))
    (hep : HasHomotopyExtensionProperty i) (a : C(S, B)) (x : A) :
    pushoutBaseChangeHomotopyEquiv e i hep a
        (attachmentBaseCoprojection (e.invFun.comp a) i x) =
      attachmentBaseCoprojection a i (e.toFun x) :=
  pushoutBaseChangeForward_base e i hep a x

@[simp]
theorem pushoutBaseChangeHomotopyEquiv_cell
    {S A B D : Type u}
    [TopologicalSpace S] [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace D]
    (e : A ≃ₕ B) (i : C(S, D))
    (hep : HasHomotopyExtensionProperty i) (a : C(S, B)) (x : D) :
    pushoutBaseChangeHomotopyEquiv e i hep a
        (attachmentCellCoprojection (e.invFun.comp a) i x) =
      pushoutBaseChangeCorrectedCell e i hep a x :=
  pushoutBaseChangeForward_cell e i hep a x

noncomputable def criticalCellsPushoutBaseChangeHomotopyEquiv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {f : M → ℝ} {filtration : CriticalValueFiltration I f}
    {c : filtration.CriticalValue}
    {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (family : SimultaneousLocalAttachments I f filtration c)
    (e : A ≃ₕ B) (a : C(family.CellBoundarySpace, B)) :
    AttachmentPushout (e.invFun.comp a) family.boundaryToCells ≃ₕ
      AttachmentPushout a family.boundaryToCells :=
  pushoutBaseChangeHomotopyEquiv e family.boundaryToCells
    (boundaryToCells_hasHomotopyExtensionProperty family) a

noncomputable def crossingPushoutBaseChangeHomotopyEquiv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {f : M → ℝ} {filtration : CriticalValueFiltration I f}
    {c : filtration.CriticalValue}
    {A : Type} [TopologicalSpace A]
    (attachment : CrossingCellAttachment I f filtration c)
    (stageEquiv : A ≃ₕ SublevelType f (filtration.crossingLower c)) :
    AttachmentPushout
        ((stageEquiv.trans attachment.lowerFlankEquivalence).invFun.comp
          attachment.family.attachingMap)
        attachment.family.boundaryToCells ≃ₕ
      SublevelType f (filtration.crossingUpper c) :=
  (criticalCellsPushoutBaseChangeHomotopyEquiv attachment.family
      (stageEquiv.trans attachment.lowerFlankEquivalence)
      attachment.family.attachingMap).trans attachment.crossingUpperEquivalence

@[simp]
theorem criticalCellsPushoutBaseChangeHomotopyEquiv_base
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {f : M → ℝ} {filtration : CriticalValueFiltration I f}
    {c : filtration.CriticalValue}
    {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (family : SimultaneousLocalAttachments I f filtration c)
    (e : A ≃ₕ B) (a : C(family.CellBoundarySpace, B)) (x : A) :
    criticalCellsPushoutBaseChangeHomotopyEquiv family e a
        (attachmentBaseCoprojection (e.invFun.comp a) family.boundaryToCells x) =
      attachmentBaseCoprojection a family.boundaryToCells (e.toFun x) :=
  pushoutBaseChangeHomotopyEquiv_base e family.boundaryToCells
    (boundaryToCells_hasHomotopyExtensionProperty family) a x

@[simp]
theorem criticalCellsPushoutBaseChangeHomotopyEquiv_cell
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {f : M → ℝ} {filtration : CriticalValueFiltration I f}
    {c : filtration.CriticalValue}
    {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (family : SimultaneousLocalAttachments I f filtration c)
    (e : A ≃ₕ B) (a : C(family.CellBoundarySpace, B)) (x : family.CellSpace) :
    criticalCellsPushoutBaseChangeHomotopyEquiv family e a
        (attachmentCellCoprojection (e.invFun.comp a) family.boundaryToCells x) =
      pushoutBaseChangeCorrectedCell e family.boundaryToCells
        (boundaryToCells_hasHomotopyExtensionProperty family) a x :=
  pushoutBaseChangeHomotopyEquiv_cell e family.boundaryToCells
    (boundaryToCells_hasHomotopyExtensionProperty family) a x

@[simp]
theorem crossingPushoutBaseChangeHomotopyEquiv_base
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {f : M → ℝ} {filtration : CriticalValueFiltration I f}
    {c : filtration.CriticalValue}
    {A : Type} [TopologicalSpace A]
    (attachment : CrossingCellAttachment I f filtration c)
    (stageEquiv : A ≃ₕ SublevelType f (filtration.crossingLower c)) (x : A) :
    crossingPushoutBaseChangeHomotopyEquiv attachment stageEquiv
        (attachmentBaseCoprojection
          ((stageEquiv.trans attachment.lowerFlankEquivalence).invFun.comp
            attachment.family.attachingMap)
          attachment.family.boundaryToCells x) =
      attachment.crossingUpperEquivalence
        (attachmentBaseCoprojection attachment.family.attachingMap
          attachment.family.boundaryToCells
          ((stageEquiv.trans attachment.lowerFlankEquivalence).toFun x)) := by
  change attachment.crossingUpperEquivalence
      (criticalCellsPushoutBaseChangeHomotopyEquiv attachment.family
        (stageEquiv.trans attachment.lowerFlankEquivalence)
        attachment.family.attachingMap
        (attachmentBaseCoprojection
          ((stageEquiv.trans attachment.lowerFlankEquivalence).invFun.comp
            attachment.family.attachingMap)
          attachment.family.boundaryToCells x)) = _
  rw [criticalCellsPushoutBaseChangeHomotopyEquiv_base]

@[simp]
theorem crossingPushoutBaseChangeHomotopyEquiv_cell
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {f : M → ℝ} {filtration : CriticalValueFiltration I f}
    {c : filtration.CriticalValue}
    {A : Type} [TopologicalSpace A]
    (attachment : CrossingCellAttachment I f filtration c)
    (stageEquiv : A ≃ₕ SublevelType f (filtration.crossingLower c))
    (x : attachment.family.CellSpace) :
    crossingPushoutBaseChangeHomotopyEquiv attachment stageEquiv
        (attachmentCellCoprojection
          ((stageEquiv.trans attachment.lowerFlankEquivalence).invFun.comp
            attachment.family.attachingMap)
          attachment.family.boundaryToCells x) =
      attachment.crossingUpperEquivalence
        (pushoutBaseChangeCorrectedCell
          (stageEquiv.trans attachment.lowerFlankEquivalence)
          attachment.family.boundaryToCells
          (boundaryToCells_hasHomotopyExtensionProperty attachment.family)
          attachment.family.attachingMap x) := by
  change attachment.crossingUpperEquivalence
      (criticalCellsPushoutBaseChangeHomotopyEquiv attachment.family
        (stageEquiv.trans attachment.lowerFlankEquivalence)
        attachment.family.attachingMap
        (attachmentCellCoprojection
          ((stageEquiv.trans attachment.lowerFlankEquivalence).invFun.comp
            attachment.family.attachingMap)
          attachment.family.boundaryToCells x)) = _
  rw [criticalCellsPushoutBaseChangeHomotopyEquiv_cell]

end MorseModel

end

end Submission
