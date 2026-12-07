import Submission.SphereDegreeNormalization

open scoped ContDiff Topology unitInterval

noncomputable section

namespace Submission.SpherePolynomialGenerator

open Set
open Submission.SmoothSphereApprox
open Submission.SphereDegreeClose
open Submission.SphereDegreeIntegral
open Submission.SphereDegreeInvariant
open Submission.SphereFineApprox
open Submission.SphereRegularApprox

variable {m : ℕ}

/-- Center ordinary cubical coordinates at the origin. -/
def centered (v : CubeAmbient m) (i : Fin (m + 1)) : ℝ :=
  2 * v i - 1

/-- A polynomial which is one at the center of the cube and zero on every
face. -/
def weight (v : CubeAmbient m) : ℝ :=
  ∏ i, (1 - centered v i ^ 2)

/-- A polynomial ambient representative of the sphere generator. -/
def raw (v : CubeAmbient m) : Target m :=
  WithLp.toLp 2 <|
    Fin.lastCases (2 * weight v - 1)
      fun i => weight v * centered v i

@[simp]
theorem raw_last (v : CubeAmbient m) :
    raw v (Fin.last (m + 1)) = 2 * weight v - 1 := by
  simp [raw]

@[simp]
theorem raw_castSucc (v : CubeAmbient m) (i : Fin (m + 1)) :
    raw v i.castSucc = weight v * centered v i := by
  simp [raw]

@[fun_prop]
theorem contDiff_centered :
    ContDiff ℝ ∞ (centered (m := m)) := by
  unfold centered
  fun_prop

@[fun_prop]
theorem contDiff_weight :
    ContDiff ℝ ∞ (weight (m := m)) := by
  unfold weight
  fun_prop

@[fun_prop]
theorem contDiff_raw :
    ContDiff ℝ ∞ (raw (m := m)) := by
  refine PiLp.contDiff_toLp.comp ?_
  rw [contDiff_pi]
  intro i
  cases i using Fin.lastCases with
  | last =>
      simp only [Fin.lastCases_last]
      change ContDiff ℝ ∞ (fun v : CubeAmbient m => 2 * weight v - 1)
      fun_prop
  | cast i =>
      simp only [Fin.lastCases_castSucc]
      change ContDiff ℝ ∞
        (fun v : CubeAmbient m => weight v * centered v i)
      fun_prop

theorem raw_ne_zero (v : CubeAmbient m) :
    raw v ≠ 0 := by
  intro hzero
  have hlast :=
    congrArg (fun w : Target m => w (Fin.last (m + 1))) hzero
  simp only [raw_last, PiLp.zero_apply] at hlast
  have hweight : weight v = 1 / 2 := by
    linarith
  have hcentered : ∀ i, centered v i = 0 := by
    intro i
    have hi := congrArg (fun w : Target m => w i.castSucc) hzero
    simp only [raw_castSucc, PiLp.zero_apply, hweight] at hi
    linarith
  have hweightOne : weight v = 1 := by
    simp [weight, hcentered]
  linarith

/-- Normalize the polynomial raw map to the unit sphere. -/
def polynomialMap (v : CubeAmbient m) : UnitSphere m :=
  ⟨NormedSpace.normalize (raw v), by
    rw [Metric.mem_sphere, dist_zero_right]
    exact NormedSpace.norm_normalize (raw_ne_zero v)⟩

@[fun_prop]
theorem contDiff_polynomialMap_coe :
    ContDiff ℝ ∞
      (fun v : CubeAmbient m => (polynomialMap v : Target m)) := by
  change ContDiff ℝ ∞ (fun v => ‖raw v‖⁻¹ • raw v)
  exact
    (((contDiff_raw.norm ℝ raw_ne_zero).inv fun v =>
      norm_ne_zero_iff.mpr (raw_ne_zero v)).smul contDiff_raw)

theorem continuous_polynomialMap :
    Continuous (polynomialMap (m := m)) :=
  Continuous.subtype_mk contDiff_polynomialMap_coe.continuous _

theorem weight_eq_zero_of_mem_boundary
    (t : Fin (m + 1) → I)
    (ht : t ∈ Cube.boundary (Fin (m + 1))) :
    weight (cubeCoe t) = 0 := by
  obtain ⟨i, hi | hi⟩ := ht
  · apply Finset.prod_eq_zero (Finset.mem_univ i)
    norm_num [centered, cubeCoe, hi]
  · apply Finset.prod_eq_zero (Finset.mem_univ i)
    norm_num [centered, cubeCoe, hi]

theorem raw_eq_basepoint_of_weight_eq_zero
    {v : CubeAmbient m} (hv : weight v = 0) :
    raw v =
      (SphereGenerator.canonicalBasepoint m : Target m) := by
  rw [SphereRegularApprox.coe_canonicalBasepoint]
  ext i
  cases i using Fin.lastCases with
  | last =>
      norm_num [raw, hv]
  | cast j =>
      simp [raw, hv]

theorem polynomialMap_eq_basepoint_of_weight_eq_zero
    {v : CubeAmbient m} (hv : weight v = 0) :
    polynomialMap v = SphereGenerator.canonicalBasepoint m := by
  apply Subtype.ext
  change NormedSpace.normalize (raw v) =
    (SphereGenerator.canonicalBasepoint m : Target m)
  rw [raw_eq_basepoint_of_weight_eq_zero hv]
  exact NormedSpace.normalize_eq_self_of_norm_eq_one
    (SphereGenerator.sphere_norm_eq_one m
      (SphereGenerator.canonicalBasepoint m))

theorem polynomialMap_boundary
    (t : Fin (m + 1) → I)
    (ht : t ∈ Cube.boundary (Fin (m + 1))) :
    polynomialMap (cubeCoe t) =
      SphereGenerator.canonicalBasepoint m :=
  polynomialMap_eq_basepoint_of_weight_eq_zero
    (weight_eq_zero_of_mem_boundary t ht)

/-- The polynomial generator before applying a boundary collar. -/
def polynomialGenLoop :
    GenLoop (Fin (m + 1)) (UnitSphere m)
      (SphereGenerator.canonicalBasepoint m) :=
  ⟨⟨fun t => polynomialMap (cubeCoe t),
      continuous_polynomialMap.comp continuous_cubeCoe⟩,
    polynomialMap_boundary⟩

/-- Apply the standard smooth transition coordinatewise. -/
def smoothCoordinates (v : CubeAmbient m) : CubeAmbient m :=
  fun i => Real.smoothTransition (v i)

@[fun_prop]
theorem contDiff_smoothCoordinates :
    ContDiff ℝ ∞ (smoothCoordinates (m := m)) := by
  unfold smoothCoordinates
  fun_prop

/-- A smooth boundary-preserving reparametrization of the polynomial
generator. -/
def smoothGenLoop :
    GenLoop (Fin (m + 1)) (UnitSphere m)
      (SphereGenerator.canonicalBasepoint m) :=
  ⟨⟨fun t => polynomialMap (smoothCoordinates (cubeCoe t)),
      continuous_polynomialMap.comp <|
        contDiff_smoothCoordinates.continuous.comp continuous_cubeCoe⟩,
    fun t ht => by
      apply polynomialMap_eq_basepoint_of_weight_eq_zero
      obtain ⟨i, hi | hi⟩ := ht
      · apply Finset.prod_eq_zero (Finset.mem_univ i)
        norm_num [weight, centered, smoothCoordinates, cubeCoe, hi]
      · apply Finset.prod_eq_zero (Finset.mem_univ i)
        norm_num [weight, centered, smoothCoordinates, cubeCoe, hi]⟩

/-- The smooth collar coordinate used by the ambient approximation. -/
def collarCoordinates (v : CubeAmbient m) : CubeAmbient m :=
  fun i => Real.smoothTransition (2 * v i - 1 / 2)

@[fun_prop]
theorem contDiff_collarCoordinates :
    ContDiff ℝ ∞ (collarCoordinates (m := m)) := by
  unfold collarCoordinates
  fun_prop

/-- The normalized polynomial generator with a genuine smooth ambient
collar. -/
def collaredMap (v : CubeAmbient m) : Target m :=
  polynomialMap (collarCoordinates v)

@[fun_prop]
theorem contDiff_collaredMap :
    ContDiff ℝ ∞ (collaredMap (m := m)) :=
  contDiff_polynomialMap_coe.comp contDiff_collarCoordinates

theorem norm_collaredMap (v : CubeAmbient m) :
    ‖collaredMap v‖ = 1 :=
  SphereGenerator.sphere_norm_eq_one m
    (polynomialMap (collarCoordinates v))

theorem collaredMap_ne_zero (v : CubeAmbient m) :
    collaredMap v ≠ 0 := by
  intro hzero
  have hnorm := norm_collaredMap v
  rw [hzero, norm_zero] at hnorm
  norm_num at hnorm

theorem collaredMap_eq_basepoint_on_collar
    {v : CubeAmbient m}
    (hv : v ∈ ambientClosedCollar (Fin (m + 1))) :
    collaredMap v =
      (SphereGenerator.canonicalBasepoint m : Target m) := by
  obtain ⟨i, hi | hi⟩ := hv
  · apply congrArg Subtype.val
    apply polynomialMap_eq_basepoint_of_weight_eq_zero
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    change
      1 -
        (2 * Real.smoothTransition (2 * v i - 1 / 2) - 1) ^ 2 =
          0
    rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
    norm_num
  · apply congrArg Subtype.val
    apply polynomialMap_eq_basepoint_of_weight_eq_zero
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    change
      1 -
        (2 * Real.smoothTransition (2 * v i - 1 / 2) - 1) ^ 2 =
          0
    rw [Real.smoothTransition.one_of_one_le (by linarith)]
    norm_num

theorem smoothTransition_two_project_sub_half (x : ℝ) :
    Real.smoothTransition
        (2 * (projIcc 0 1 zero_le_one x : ℝ) - 1 / 2) =
      Real.smoothTransition (2 * x - 1 / 2) := by
  rw [coe_projIcc]
  by_cases hx0 : x ≤ 0
  · have hmin : min 1 x ≤ 0 := (min_le_right 1 x).trans hx0
    rw [max_eq_left hmin]
    rw [Real.smoothTransition.zero_of_nonpos (by norm_num)]
    exact (Real.smoothTransition.zero_of_nonpos (by linarith)).symm
  by_cases hx1 : 1 ≤ x
  · rw [min_eq_left hx1, max_eq_right (by norm_num : (0 : ℝ) ≤ 1)]
    rw [Real.smoothTransition.one_of_one_le (by norm_num)]
    exact (Real.smoothTransition.one_of_one_le (by linarith)).symm
  · have hx0' : 0 ≤ x := (lt_of_not_ge hx0).le
    have hx1' : x ≤ 1 := (lt_of_not_ge hx1).le
    rw [min_eq_right hx1', max_eq_right hx0']

/-- The ambient collared polynomial map is exactly the extension used by the
controlled approximation construction. -/
theorem collaredMap_eq_extended (v : CubeAmbient m) :
    collaredMap v =
      extended (smoothGenLoop (m := m)) v := by
  change
    (polynomialMap (collarCoordinates v) : Target m) =
      (polynomialMap
        (smoothCoordinates
          (cubeCoe
            (CubeCollar.cubeMap (project v)))) : Target m)
  apply congrArg Subtype.val
  apply congrArg polynomialMap
  funext i
  change
    Real.smoothTransition (2 * v i - 1 / 2) =
      Real.smoothTransition
        (CubeCollar.coordinate ((project v) i) : ℝ)
  rw [CubeCollar.coordinate, Real.smoothTransition.projIcc]
  exact (smoothTransition_two_project_sub_half (v i)).symm

/-- The collar-compatible polynomial representative, packaged as a
controlled approximation. -/
def polynomialApproximation :
    SphereFineApprox.Approximation
      (smoothGenLoop (m := m)) where
  toApproximation := {
    raw := collaredMap
    contDiff_raw := contDiff_collaredMap
    raw_ne_zero := collaredMap_ne_zero
    representative := CubeCollar.collared smoothGenLoop
    representative_apply := fun t => by
      have hraw := collaredMap_eq_extended (m := m) (cubeCoe t)
      rw [extended_cubeCoe] at hraw
      rw [hraw]
      symm
      exact NormedSpace.normalize_eq_self_of_norm_eq_one
        (SphereGenerator.sphere_norm_eq_one m
          (CubeCollar.collared (smoothGenLoop (m := m)) t))
    homotopic := CubeCollar.homotopic_collared smoothGenLoop
  }
  raw_close := fun v => by
    rw [collaredMap_eq_extended, dist_self]
    norm_num
  raw_eq_basepoint_on_collar :=
    fun _ hv => collaredMap_eq_basepoint_on_collar hv

@[simp]
theorem normalized_polynomialApproximation (v : CubeAmbient m) :
    normalized (polynomialApproximation (m := m)) v =
      collaredMap v := by
  unfold normalized polynomialApproximation
  exact NormedSpace.normalize_eq_self_of_norm_eq_one
    (norm_collaredMap v)

theorem degree_polynomialApproximation :
    degree (polynomialApproximation (m := m)) =
      mapDegree (collaredMap (m := m)) := by
  unfold degree
  congr 1
  funext v
  exact normalized_polynomialApproximation v

theorem classDegree_smoothGenLoop :
    classDegree
        (Quotient.mk' (smoothGenLoop (m := m)) :
          HomotopyGroup.Pi (m + 1) (UnitSphere m)
            (SphereGenerator.canonicalBasepoint m)) =
      mapDegree (collaredMap (m := m)) := by
  rw [classDegree_mk]
  exact
    (degree_eq_of_same_loop
      (chosenApproximation (smoothGenLoop (m := m)))
      polynomialApproximation).trans
      degree_polynomialApproximation

/-- The smooth transition regarded as a self-map of the unit interval. -/
def smoothUnitCoordinate (t : I) : I :=
  ⟨Real.smoothTransition t,
    Real.smoothTransition.nonneg _,
    Real.smoothTransition.le_one _⟩

@[continuity, fun_prop]
theorem continuous_smoothUnitCoordinate :
    Continuous smoothUnitCoordinate :=
  Continuous.subtype_mk
    (Real.smoothTransition.continuous.comp continuous_subtype_val) _

@[simp]
theorem smoothUnitCoordinate_zero :
    smoothUnitCoordinate 0 = 0 := by
  apply Subtype.ext
  simp [smoothUnitCoordinate]

@[simp]
theorem smoothUnitCoordinate_one :
    smoothUnitCoordinate 1 = 1 := by
  apply Subtype.ext
  simp [smoothUnitCoordinate]

/-- Interpolate between the identity cube map and the coordinatewise smooth
transition. -/
def smoothCoordinateHomotopy
    (z : I × (Fin (m + 1) → I)) :
    Fin (m + 1) → I :=
  fun i =>
    Icc.convexComb (z.2 i) (smoothUnitCoordinate (z.2 i)) z.1

@[continuity, fun_prop]
theorem continuous_smoothCoordinateHomotopy :
    Continuous (smoothCoordinateHomotopy (m := m)) := by
  unfold smoothCoordinateHomotopy
  fun_prop

@[simp]
theorem smoothCoordinateHomotopy_zero
    (t : Fin (m + 1) → I) :
    smoothCoordinateHomotopy (0, t) = t := by
  funext i
  simp [smoothCoordinateHomotopy]

@[simp]
theorem smoothCoordinateHomotopy_one
    (t : Fin (m + 1) → I) :
    smoothCoordinateHomotopy (1, t) =
      fun i => smoothUnitCoordinate (t i) := by
  funext i
  simp [smoothCoordinateHomotopy]

theorem smoothCoordinateHomotopy_mem_boundary
    (s : I) {t : Fin (m + 1) → I}
    (ht : t ∈ Cube.boundary (Fin (m + 1))) :
    smoothCoordinateHomotopy (s, t) ∈
      Cube.boundary (Fin (m + 1)) := by
  obtain ⟨i, hi | hi⟩ := ht
  · exact ⟨i, Or.inl (by
      apply Subtype.ext
      simp [smoothCoordinateHomotopy, hi, smoothUnitCoordinate])⟩
  · exact ⟨i, Or.inr (by
      apply Subtype.ext
      simp [smoothCoordinateHomotopy, hi, smoothUnitCoordinate])⟩

/-- Smoothing every cubical coordinate does not change the polynomial
generator's boundary-relative homotopy class. -/
def polynomialToSmoothHomotopyRel :
    (polynomialGenLoop (m := m)).1.HomotopyRel
      (smoothGenLoop (m := m)).1
      (Cube.boundary (Fin (m + 1))) where
  toFun z :=
    polynomialMap
      (cubeCoe (smoothCoordinateHomotopy z))
  continuous_toFun :=
    continuous_polynomialMap.comp <|
      continuous_cubeCoe.comp
        continuous_smoothCoordinateHomotopy
  map_zero_left t := by
    simp [polynomialGenLoop]
  map_one_left t := by
    change
      polynomialMap
          (cubeCoe (smoothCoordinateHomotopy (1, t))) =
        polynomialMap (smoothCoordinates (cubeCoe t))
    congr 1
    funext i
    simp [smoothCoordinates, cubeCoe, smoothUnitCoordinate]
  prop' s t ht := by
    calc
      polynomialMap
          (cubeCoe (smoothCoordinateHomotopy (s, t))) =
          SphereGenerator.canonicalBasepoint m :=
        polynomialMap_boundary _
          (smoothCoordinateHomotopy_mem_boundary s ht)
      _ = polynomialGenLoop t :=
        (polynomialGenLoop.property t ht).symm

theorem polynomialGenLoop_homotopic_smoothGenLoop :
    GenLoop.Homotopic
      (polynomialGenLoop (m := m))
      (smoothGenLoop (m := m)) :=
  ⟨polynomialToSmoothHomotopyRel⟩

/-- The radial coordinate implicit in the polynomial raw map. -/
def polynomialRadius (v : CubeAmbient m) : ℝ :=
  1 - weight v

/-- Interpolate between the sup-radial generator and the polynomial radial
coordinate. -/
def interpolatedRadius
    (z : I × (Fin (m + 1) → I)) : ℝ :=
  (1 - (z.1 : ℝ)) * SphereGenerator.cubeRadius m z.2 +
    (z.1 : ℝ) * polynomialRadius (cubeCoe z.2)

theorem continuous_interpolatedRadius :
    Continuous (interpolatedRadius (m := m)) := by
  unfold interpolatedRadius polynomialRadius
  exact
    (continuous_const.sub
      (continuous_subtype_val.comp continuous_fst)).mul
        ((SphereGenerator.continuous_cubeRadius m).comp continuous_snd) |>.add <|
      (continuous_subtype_val.comp continuous_fst).mul <|
        continuous_const.sub <|
          contDiff_weight.continuous.comp <|
            continuous_cubeCoe.comp continuous_snd

@[simp]
theorem interpolatedRadius_zero
    (t : Fin (m + 1) → I) :
    interpolatedRadius (0, t) =
      SphereGenerator.cubeRadius m t := by
  simp [interpolatedRadius]

@[simp]
theorem interpolatedRadius_one
    (t : Fin (m + 1) → I) :
    interpolatedRadius (1, t) =
      polynomialRadius (cubeCoe t) := by
  simp [interpolatedRadius]

theorem interpolatedRadius_boundary
    (s : I) (t : Fin (m + 1) → I)
    (ht : t ∈ Cube.boundary (Fin (m + 1))) :
    interpolatedRadius (s, t) = 1 := by
  rw [interpolatedRadius,
    SphereGenerator.cubeRadius_eq_one_of_mem_boundary m t ht,
    polynomialRadius, weight_eq_zero_of_mem_boundary t ht]
  ring

/-- The nonvanishing raw vector for the radial comparison homotopy. -/
def interpolatedRaw
    (z : I × (Fin (m + 1) → I)) : Target m :=
  WithLp.toLp 2 <|
    Fin.lastCases (1 - 2 * interpolatedRadius z)
      fun i =>
        (1 - interpolatedRadius z) *
          SphereGenerator.centered m z.2 i

@[simp]
theorem interpolatedRaw_last
    (z : I × (Fin (m + 1) → I)) :
    interpolatedRaw z (Fin.last (m + 1)) =
      1 - 2 * interpolatedRadius z := by
  simp [interpolatedRaw]

@[simp]
theorem interpolatedRaw_castSucc
    (z : I × (Fin (m + 1) → I))
    (i : Fin (m + 1)) :
    interpolatedRaw z i.castSucc =
      (1 - interpolatedRadius z) *
        SphereGenerator.centered m z.2 i := by
  simp [interpolatedRaw]

theorem continuous_interpolatedRaw :
    Continuous (interpolatedRaw (m := m)) := by
  refine (PiLp.continuous_toLp 2
    (fun _ : Fin (m + 2) => ℝ)).comp ?_
  apply continuous_pi
  intro i
  cases i using Fin.lastCases with
  | last =>
      simp only [Fin.lastCases_last]
      change Continuous
        (fun z : I × (Fin (m + 1) → I) =>
          1 - 2 * interpolatedRadius z)
      exact continuous_const.sub <|
        continuous_const.mul continuous_interpolatedRadius
  | cast i =>
      simp only [Fin.lastCases_castSucc]
      change Continuous
        (fun z : I × (Fin (m + 1) → I) =>
          (1 - interpolatedRadius z) *
            SphereGenerator.centered m z.2 i)
      have hcentered :
          Continuous
            (fun z : I × (Fin (m + 1) → I) =>
              SphereGenerator.centered m z.2 i) :=
        ((PiLp.continuous_apply (p := 2)
          (β := fun _ : Fin (m + 1) => ℝ) i).comp
            (SphereGenerator.continuous_centered m)).comp continuous_snd
      exact
        (continuous_const.sub continuous_interpolatedRadius).mul hcentered

theorem interpolatedRaw_ne_zero
    (z : I × (Fin (m + 1) → I)) :
    interpolatedRaw z ≠ 0 := by
  intro hzero
  have hlast :=
    congrArg (fun w : Target m => w (Fin.last (m + 1))) hzero
  simp only [interpolatedRaw_last, PiLp.zero_apply] at hlast
  have hradius : interpolatedRadius z = 1 / 2 := by
    linarith
  have hcentered :
      SphereGenerator.centered m z.2 = 0 := by
    apply PiLp.ext
    intro i
    change SphereGenerator.centered m z.2 i = 0
    have hi := congrArg (fun w : Target m => w i.castSucc) hzero
    simp only [interpolatedRaw_castSucc, PiLp.zero_apply,
      hradius] at hi
    norm_num at hi
    exact hi
  have hcube :
      SphereGenerator.cubeRadius m z.2 = 0 := by
    unfold SphereGenerator.cubeRadius
    simp [hcentered]
  have hweight :
      weight (cubeCoe z.2) = 1 := by
    apply Finset.prod_eq_one
    intro i _
    have hi : centered (cubeCoe z.2) i = 0 := by
      have hi' := congrArg (fun v : Domain m => v i) hcentered
      simpa [centered, cubeCoe, SphereGenerator.centered_apply] using hi'
    simp [hi]
  have hpoly :
      polynomialRadius (cubeCoe z.2) = 0 := by
    simp [polynomialRadius, hweight]
  have : interpolatedRadius z = 0 := by
    simp [interpolatedRadius, hcube, hpoly]
  linarith

@[simp]
theorem interpolatedRaw_zero
    (t : Fin (m + 1) → I) :
    interpolatedRaw (0, t) =
      SphereGenerator.rawGenerator m t := by
  ext i
  cases i using Fin.lastCases with
  | last =>
      simp [interpolatedRaw, SphereGenerator.rawGenerator]
  | cast j =>
      simp [interpolatedRaw, SphereGenerator.rawGenerator]

@[simp]
theorem interpolatedRaw_one
    (t : Fin (m + 1) → I) :
    interpolatedRaw (1, t) =
      raw (cubeCoe t) := by
  ext i
  cases i using Fin.lastCases with
  | last =>
      simp [interpolatedRaw, raw, polynomialRadius]
      ring
  | cast j =>
      simp [interpolatedRaw, raw, polynomialRadius,
        centered, SphereGenerator.centered_apply, cubeCoe]

/-- The polynomial and sup-radial cubical generators represent the same
homotopy class. -/
def canonicalToPolynomialHomotopyRel :
    (SphereGenerator.canonicalGenLoop m).1.HomotopyRel
      (polynomialGenLoop (m := m)).1
      (Cube.boundary (Fin (m + 1))) where
  toFun z :=
    ⟨NormedSpace.normalize (interpolatedRaw z), by
      rw [Metric.mem_sphere, dist_zero_right]
      exact NormedSpace.norm_normalize
        (interpolatedRaw_ne_zero z)⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    change Continuous
      (fun z => ‖interpolatedRaw z‖⁻¹ • interpolatedRaw z)
    exact
      ((continuous_interpolatedRaw.norm.inv₀ fun z =>
        norm_ne_zero_iff.mpr
          (interpolatedRaw_ne_zero z)).smul
            continuous_interpolatedRaw)
  map_zero_left t := by
    apply Subtype.ext
    change
      NormedSpace.normalize (interpolatedRaw (0, t)) =
        NormedSpace.normalize (SphereGenerator.rawGenerator m t)
    rw [interpolatedRaw_zero]
  map_one_left t := by
    apply Subtype.ext
    change
      NormedSpace.normalize (interpolatedRaw (1, t)) =
        NormedSpace.normalize (raw (cubeCoe t))
    rw [interpolatedRaw_one]
  prop' s t ht := by
    apply Subtype.ext
    change
      NormedSpace.normalize (interpolatedRaw (s, t)) =
        (SphereGenerator.canonicalGenerator m t : Target m)
    have hradius :
        interpolatedRadius (s, t) = 1 :=
      interpolatedRadius_boundary s t ht
    have hraw :
        interpolatedRaw (s, t) =
          (SphereGenerator.canonicalBasepoint m : Target m) := by
      rw [SphereRegularApprox.coe_canonicalBasepoint]
      ext i
      cases i using Fin.lastCases with
      | last =>
          norm_num [interpolatedRaw, hradius]
      | cast j =>
          simp [interpolatedRaw, hradius]
    rw [hraw]
    calc
      NormedSpace.normalize
          (SphereGenerator.canonicalBasepoint m : Target m) =
          (SphereGenerator.canonicalBasepoint m : Target m) :=
        NormedSpace.normalize_eq_self_of_norm_eq_one
          (SphereGenerator.sphere_norm_eq_one m
            (SphereGenerator.canonicalBasepoint m))
      _ = (SphereGenerator.canonicalGenerator m t : Target m) :=
        congrArg Subtype.val
          (SphereGenerator.canonicalGenerator_boundary m t ht).symm

theorem canonicalGenLoop_homotopic_smoothGenLoop :
    GenLoop.Homotopic
      (SphereGenerator.canonicalGenLoop m)
      (smoothGenLoop (m := m)) :=
  (show GenLoop.Homotopic
      (SphereGenerator.canonicalGenLoop m)
      (polynomialGenLoop (m := m)) from
    ⟨canonicalToPolynomialHomotopyRel⟩).trans
      polynomialGenLoop_homotopic_smoothGenLoop

theorem classDegree_canonicalGeneratorClass :
    classDegree (SphereGenerator.canonicalGeneratorClass m) =
      mapDegree (collaredMap (m := m)) := by
  rw [SphereGenerator.canonicalGeneratorClass]
  calc
    classDegree
        (Quotient.mk' (SphereGenerator.canonicalGenLoop m)) =
        classDegree
          (Quotient.mk' (smoothGenLoop (m := m))) :=
      congrArg classDegree
        (Quotient.sound canonicalGenLoop_homotopic_smoothGenLoop)
    _ = mapDegree (collaredMap (m := m)) :=
      classDegree_smoothGenLoop

end Submission.SpherePolynomialGenerator
