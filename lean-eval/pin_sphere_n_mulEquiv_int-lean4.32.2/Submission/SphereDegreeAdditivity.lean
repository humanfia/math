import Submission.SphereDegreeMul
import Submission.SphereSurjective

open scoped ContDiff Topology unitInterval

noncomputable section

namespace Submission.SphereDegreeAdditivity

open Filter MeasureTheory Set
open Submission.SmoothSphereApprox
open Submission.SphereDegreeIntegral
open Submission.SphereFineApprox
open Submission.SphereRegularApprox

variable {m : ℕ}
variable {p q : GenLoop (Fin (m + 1)) (UnitSphere m)
  (SphereGenerator.canonicalBasepoint m)}

def stretchSlope (i : Fin (m + 1)) : ℝ :=
  if i = 0 then 2 else 1

def stretchFDeriv :
    CubeAmbient m →L[ℝ] CubeAmbient m :=
  ContinuousLinearMap.pi fun i =>
    stretchSlope i • ContinuousLinearMap.proj i

@[simp]
theorem stretchFDeriv_apply
    (v : CubeAmbient m) (i : Fin (m + 1)) :
    stretchFDeriv v i =
      if i = 0 then 2 * v 0 else v i := by
  by_cases hi : i = 0
  · subst i
    simp [stretchFDeriv, stretchSlope]
  · simp [stretchFDeriv, stretchSlope, hi]

theorem leftStretch_eq_stretchFDeriv (v : CubeAmbient m) :
    SphereDegreeMul.leftStretch v = stretchFDeriv v := by
  ext i
  by_cases hi : i = 0
  · subst i
    simp [SphereDegreeMul.leftStretch]
  · simp [SphereDegreeMul.leftStretch, hi]

theorem hasFDerivAt_leftStretch (v : CubeAmbient m) :
    HasFDerivAt (SphereDegreeMul.leftStretch (m := m))
      stretchFDeriv v := by
  rw [show SphereDegreeMul.leftStretch (m := m) =
      stretchFDeriv from funext leftStretch_eq_stretchFDeriv]
  exact stretchFDeriv.hasFDerivAt

def rightOffset : CubeAmbient m :=
  fun i => if i = 0 then -1 else 0

theorem rightStretch_eq (v : CubeAmbient m) :
    SphereDegreeMul.rightStretch v =
      rightOffset + stretchFDeriv v := by
  ext i
  by_cases hi : i = 0
  · subst i
    simp [SphereDegreeMul.rightStretch, rightOffset]
    ring
  · simp [SphereDegreeMul.rightStretch, rightOffset, hi]

theorem hasFDerivAt_rightStretch (v : CubeAmbient m) :
    HasFDerivAt (SphereDegreeMul.rightStretch (m := m))
      stretchFDeriv v := by
  rw [show SphereDegreeMul.rightStretch (m := m) =
      fun w => rightOffset + stretchFDeriv w from
    funext rightStretch_eq]
  simpa using
    (hasFDerivAt_const
      (c := rightOffset (m := m)) (x := v)).add
      (stretchFDeriv (m := m)).hasFDerivAt

theorem stretchFDeriv_toLinearMap :
    (stretchFDeriv (m := m) :
      CubeAmbient m →ₗ[ℝ] CubeAmbient m) =
      (Matrix.diagonal (stretchSlope (m := m))).toLin' := by
  ext v i
  simp [stretchFDeriv, Matrix.toLin'_apply,
    Matrix.mulVec_diagonal]

theorem stretchFDeriv_det :
    (stretchFDeriv (m := m)).det = 2 := by
  change
    LinearMap.det
      (stretchFDeriv (m := m) :
        CubeAmbient m →ₗ[ℝ] CubeAmbient m) = 2
  rw [stretchFDeriv_toLinearMap, LinearMap.det_toLin',
    Matrix.det_diagonal]
  simp [stretchSlope]

theorem det_fderiv_leftStretch (v : CubeAmbient m) :
    (fderiv ℝ (SphereDegreeMul.leftStretch (m := m)) v).det = 2 := by
  rw [(hasFDerivAt_leftStretch v).fderiv]
  exact stretchFDeriv_det

theorem det_fderiv_rightStretch (v : CubeAmbient m) :
    (fderiv ℝ (SphereDegreeMul.rightStretch (m := m)) v).det = 2 := by
  rw [(hasFDerivAt_rightStretch v).fderiv]
  exact stretchFDeriv_det

theorem leftStretch_injective :
    Function.Injective
      (SphereDegreeMul.leftStretch (m := m)) := by
  intro v w hvw
  ext i
  by_cases hi : i = 0
  · subst i
    have h := congrFun hvw 0
    simp [SphereDegreeMul.leftStretch] at h
    linarith
  · have h := congrFun hvw i
    simpa [SphereDegreeMul.leftStretch, hi] using h

theorem rightStretch_injective :
    Function.Injective
      (SphereDegreeMul.rightStretch (m := m)) := by
  intro v w hvw
  ext i
  by_cases hi : i = 0
  · subst i
    have h := congrFun hvw 0
    simp [SphereDegreeMul.rightStretch] at h
    linarith
  · have h := congrFun hvw i
    simpa [SphereDegreeMul.rightStretch, hi] using h

def leftHalf (m : ℕ) : Set (CubeAmbient m) :=
  unitCube m ∩ {v | v 0 < 1 / 2}

def rightHalf (m : ℕ) : Set (CubeAmbient m) :=
  unitCube m ∩ {v | 1 / 2 < v 0}

theorem measurableSet_leftHalf :
    MeasurableSet (leftHalf m) :=
  measurableSet_Icc.inter <|
    measurableSet_lt (measurable_pi_apply 0) measurable_const

theorem measurableSet_rightHalf :
    MeasurableSet (rightHalf m) :=
  measurableSet_Icc.inter <|
    measurableSet_lt measurable_const (measurable_pi_apply 0)

theorem leftHalf_subset_unitCube :
    leftHalf m ⊆ unitCube m :=
  inter_subset_left

theorem rightHalf_subset_unitCube :
    rightHalf m ⊆ unitCube m :=
  inter_subset_left

theorem disjoint_leftHalf_rightHalf :
    Disjoint (leftHalf m) (rightHalf m) := by
  rw [Set.disjoint_left]
  rintro v hvLeft hvRight
  change v ∈ unitCube m ∧ v 0 < 1 / 2 at hvLeft
  change v ∈ unitCube m ∧ 1 / 2 < v 0 at hvRight
  exact (not_lt_of_ge hvLeft.2.le hvRight.2)

def leftUnstretch (v : CubeAmbient m) : CubeAmbient m :=
  Function.update v 0 (v 0 / 2)

def rightUnstretch (v : CubeAmbient m) : CubeAmbient m :=
  Function.update v 0 ((v 0 + 1) / 2)

theorem leftStretch_image_leftHalf :
    SphereDegreeMul.leftStretch '' leftHalf m =
      unitCube m ∩ {v | v 0 < 1} := by
  ext w
  constructor
  · rintro ⟨v, ⟨hvCube, hvHalf⟩, rfl⟩
    change v 0 < 1 / 2 at hvHalf
    have hv0 : 0 ≤ v 0 := hvCube.1 0
    have hv1 : v 0 ≤ 1 := hvCube.2 0
    constructor
    · constructor
      · intro i
        by_cases hi : i = 0
        · subst i
          simp [SphereDegreeMul.leftStretch]
          linarith
        · simpa [SphereDegreeMul.leftStretch, hi] using hvCube.1 i
      · intro i
        by_cases hi : i = 0
        · subst i
          simp [SphereDegreeMul.leftStretch]
          linarith
        · simpa [SphereDegreeMul.leftStretch, hi] using hvCube.2 i
    · simpa [SphereDegreeMul.leftStretch] using
        (show 2 * v 0 < 1 by linarith)
  · rintro ⟨hwCube, hwOne⟩
    change w 0 < 1 at hwOne
    have hw0 : 0 ≤ w 0 := hwCube.1 0
    have hw1 : w 0 ≤ 1 := hwCube.2 0
    refine ⟨leftUnstretch w, ?_, ?_⟩
    · constructor
      · constructor
        · intro i
          by_cases hi : i = 0
          · subst i
            simp [leftUnstretch]
            linarith
          · simpa [leftUnstretch, hi] using hwCube.1 i
        · intro i
          by_cases hi : i = 0
          · subst i
            simp [leftUnstretch]
            linarith
          · simpa [leftUnstretch, hi] using hwCube.2 i
      · simp [leftUnstretch]
        linarith
    · ext i
      by_cases hi : i = 0
      · subst i
        simp [leftUnstretch, SphereDegreeMul.leftStretch]
        ring
      · simp [leftUnstretch, SphereDegreeMul.leftStretch, hi]

theorem rightStretch_image_rightHalf :
    SphereDegreeMul.rightStretch '' rightHalf m =
      unitCube m ∩ {v | 0 < v 0} := by
  ext w
  constructor
  · rintro ⟨v, ⟨hvCube, hvHalf⟩, rfl⟩
    change 1 / 2 < v 0 at hvHalf
    have hv0 : 0 ≤ v 0 := hvCube.1 0
    have hv1 : v 0 ≤ 1 := hvCube.2 0
    constructor
    · constructor
      · intro i
        by_cases hi : i = 0
        · subst i
          simp [SphereDegreeMul.rightStretch]
          linarith
        · simpa [SphereDegreeMul.rightStretch, hi] using hvCube.1 i
      · intro i
        by_cases hi : i = 0
        · subst i
          simp [SphereDegreeMul.rightStretch]
          linarith [hvCube.2 0]
        · simpa [SphereDegreeMul.rightStretch, hi] using hvCube.2 i
    · simpa [SphereDegreeMul.rightStretch] using
        (show 0 < 2 * v 0 - 1 by linarith)
  · rintro ⟨hwCube, hwZero⟩
    change 0 < w 0 at hwZero
    have hw0 : 0 ≤ w 0 := hwCube.1 0
    have hw1 : w 0 ≤ 1 := hwCube.2 0
    refine ⟨rightUnstretch w, ?_, ?_⟩
    · constructor
      · constructor
        · intro i
          by_cases hi : i = 0
          · subst i
            simp [rightUnstretch]
            linarith
          · simpa [rightUnstretch, hi] using hwCube.1 i
        · intro i
          by_cases hi : i = 0
          · subst i
            simp [rightUnstretch]
            linarith [hwCube.2 0]
          · simpa [rightUnstretch, hi] using hwCube.2 i
      · simp [rightUnstretch]
        linarith
    · ext i
      by_cases hi : i = 0
      · subst i
        simp [rightUnstretch, SphereDegreeMul.rightStretch]
        ring
      · simp [rightUnstretch, SphereDegreeMul.rightStretch, hi]

theorem ae_eval_zero_ne (c : ℝ) :
    ∀ᵐ v : CubeAmbient m, v 0 ≠ c := by
  rw [MeasureTheory.volume_pi]
  exact Measure.ae_eval_ne
    (fun _ : Fin (m + 1) => (volume : Measure ℝ)) 0 c

theorem image_leftHalf_ae_unitCube :
    SphereDegreeMul.leftStretch '' leftHalf m
      =ᵐ[volume] unitCube m := by
  rw [leftStretch_image_leftHalf]
  filter_upwards [ae_eval_zero_ne (m := m) 1] with v hv
  apply propext
  change (v ∈ unitCube m ∧ v 0 < 1) ↔ v ∈ unitCube m
  constructor
  · exact fun h => h.1
  · intro h
    exact ⟨h, lt_of_le_of_ne (h.2 0) hv⟩

theorem image_rightHalf_ae_unitCube :
    SphereDegreeMul.rightStretch '' rightHalf m
      =ᵐ[volume] unitCube m := by
  rw [rightStretch_image_rightHalf]
  filter_upwards [ae_eval_zero_ne (m := m) 0] with v hv
  apply propext
  change (v ∈ unitCube m ∧ 0 < v 0) ↔ v ∈ unitCube m
  constructor
  · exact fun h => h.1
  · intro h
    exact ⟨h, lt_of_le_of_ne (h.1 0) hv.symm⟩

theorem union_halves_ae_unitCube :
    (leftHalf m ∪ rightHalf m : Set (CubeAmbient m))
      =ᵐ[volume] unitCube m := by
  filter_upwards [ae_eval_zero_ne (m := m) (1 / 2)] with v hv
  apply propext
  change
    ((v ∈ unitCube m ∧ v 0 < 1 / 2) ∨
      (v ∈ unitCube m ∧ 1 / 2 < v 0)) ↔
        v ∈ unitCube m
  constructor
  · rintro (h | h)
    · exact h.1
    · exact h.1
  · intro hCube
    rcases lt_or_gt_of_ne hv with hlt | hgt
    · exact Or.inl ⟨hCube, hlt⟩
    · exact Or.inr ⟨hCube, hgt⟩

theorem mapDensity_joinedMap_eq_left
    (a : SphereFineApprox.Approximation p)
    (b : SphereFineApprox.Approximation q)
    {v : CubeAmbient m} (hv : v 0 < 1 / 2) :
    mapDensity (SphereDegreeMul.joinedMap a b) v =
      2 * mapDensity (normalized b)
        (SphereDegreeMul.leftStretch v) := by
  have heq :
      SphereDegreeMul.joinedMap a b =ᶠ[𝓝 v]
        normalized b ∘ SphereDegreeMul.leftStretch := by
    filter_upwards [
      (isOpen_lt (continuous_apply 0) continuous_const).mem_nhds hv] with w hw
    exact SphereDegreeMul.joinedMap_eq_left a b hw.le
  calc
    mapDensity (SphereDegreeMul.joinedMap a b) v =
        mapDensity
          (normalized b ∘ SphereDegreeMul.leftStretch) v := by
      unfold mapDensity mapPulledVolume
      rw [heq.eq_of_nhds, heq.fderiv_eq]
    _ =
        (fderiv ℝ (SphereDegreeMul.leftStretch (m := m)) v).det *
          mapDensity (normalized b)
            (SphereDegreeMul.leftStretch v) := by
      exact SphereDegreeReparam.mapDensity_comp
        (normalized b) SphereDegreeMul.leftStretch v
        ((contDiff_normalized b).differentiable
          (by simp) |>.differentiableAt)
        ((SphereDegreeMul.contDiff_leftStretch (m := m)).differentiable
          (by simp) |>.differentiableAt)
    _ = _ := by rw [det_fderiv_leftStretch]

theorem mapDensity_joinedMap_eq_right
    (a : SphereFineApprox.Approximation p)
    (b : SphereFineApprox.Approximation q)
    {v : CubeAmbient m} (hv : 1 / 2 < v 0) :
    mapDensity (SphereDegreeMul.joinedMap a b) v =
      2 * mapDensity (normalized a)
        (SphereDegreeMul.rightStretch v) := by
  have heq :
      SphereDegreeMul.joinedMap a b =ᶠ[𝓝 v]
        normalized a ∘ SphereDegreeMul.rightStretch := by
    filter_upwards [
      (isOpen_lt continuous_const (continuous_apply 0)).mem_nhds hv] with w hw
    exact SphereDegreeMul.joinedMap_eq_right a b (not_le.mpr hw)
  calc
    mapDensity (SphereDegreeMul.joinedMap a b) v =
        mapDensity
          (normalized a ∘ SphereDegreeMul.rightStretch) v := by
      unfold mapDensity mapPulledVolume
      rw [heq.eq_of_nhds, heq.fderiv_eq]
    _ =
        (fderiv ℝ (SphereDegreeMul.rightStretch (m := m)) v).det *
          mapDensity (normalized a)
            (SphereDegreeMul.rightStretch v) := by
      exact SphereDegreeReparam.mapDensity_comp
        (normalized a) SphereDegreeMul.rightStretch v
        ((contDiff_normalized a).differentiable
          (by simp) |>.differentiableAt)
        ((SphereDegreeMul.contDiff_rightStretch (m := m)).differentiable
          (by simp) |>.differentiableAt)
    _ = _ := by rw [det_fderiv_rightStretch]

theorem integral_leftHalf_joinedMap
    (a : SphereFineApprox.Approximation p)
    (b : SphereFineApprox.Approximation q) :
    ∫ v in leftHalf m,
        mapDensity (SphereDegreeMul.joinedMap a b) v =
      degree b := by
  calc
    ∫ v in leftHalf m,
        mapDensity (SphereDegreeMul.joinedMap a b) v =
        ∫ v in leftHalf m,
          2 * mapDensity (normalized b)
            (SphereDegreeMul.leftStretch v) := by
      apply setIntegral_congr_fun measurableSet_leftHalf
      intro v hv
      change v ∈ unitCube m ∧ v 0 < 1 / 2 at hv
      exact mapDensity_joinedMap_eq_left a b hv.2
    _ =
        ∫ v in leftHalf m,
          |(stretchFDeriv (m := m)).det| •
            mapDensity (normalized b)
              (SphereDegreeMul.leftStretch v) := by
      simp [stretchFDeriv_det]
    _ =
        ∫ w in SphereDegreeMul.leftStretch '' leftHalf m,
          mapDensity (normalized b) w := by
      symm
      exact integral_image_eq_integral_abs_det_fderiv_smul volume
        measurableSet_leftHalf
        (fun v _ => (hasFDerivAt_leftStretch v).hasFDerivWithinAt)
        leftStretch_injective.injOn
        (mapDensity (normalized b))
    _ = ∫ w in unitCube m, mapDensity (normalized b) w :=
      setIntegral_congr_set image_leftHalf_ae_unitCube
    _ = degree b := rfl

theorem integral_rightHalf_joinedMap
    (a : SphereFineApprox.Approximation p)
    (b : SphereFineApprox.Approximation q) :
    ∫ v in rightHalf m,
        mapDensity (SphereDegreeMul.joinedMap a b) v =
      degree a := by
  calc
    ∫ v in rightHalf m,
        mapDensity (SphereDegreeMul.joinedMap a b) v =
        ∫ v in rightHalf m,
          2 * mapDensity (normalized a)
            (SphereDegreeMul.rightStretch v) := by
      apply setIntegral_congr_fun measurableSet_rightHalf
      intro v hv
      change v ∈ unitCube m ∧ 1 / 2 < v 0 at hv
      exact mapDensity_joinedMap_eq_right a b hv.2
    _ =
        ∫ v in rightHalf m,
          |(stretchFDeriv (m := m)).det| •
            mapDensity (normalized a)
              (SphereDegreeMul.rightStretch v) := by
      simp [stretchFDeriv_det]
    _ =
        ∫ w in SphereDegreeMul.rightStretch '' rightHalf m,
          mapDensity (normalized a) w := by
      symm
      exact integral_image_eq_integral_abs_det_fderiv_smul volume
        measurableSet_rightHalf
        (fun v _ => (hasFDerivAt_rightStretch v).hasFDerivWithinAt)
        rightStretch_injective.injOn
        (mapDensity (normalized a))
    _ = ∫ w in unitCube m, mapDensity (normalized a) w :=
      setIntegral_congr_set image_rightHalf_ae_unitCube
    _ = degree a := rfl

theorem mapDegree_joinedMap
    (a : SphereFineApprox.Approximation p)
    (b : SphereFineApprox.Approximation q) :
    mapDegree (SphereDegreeMul.joinedMap a b) =
      degree a + degree b := by
  have hIntegrable :
      IntegrableOn
        (mapDensity (SphereDegreeMul.joinedMap a b))
        (unitCube m) :=
    (continuous_mapDensity (SphereDegreeMul.contDiff_joinedMap a b))
      |>.continuousOn.integrableOn_compact isCompact_Icc
  unfold mapDegree
  rw [← setIntegral_congr_set union_halves_ae_unitCube]
  rw [setIntegral_union disjoint_leftHalf_rightHalf
    measurableSet_rightHalf
    (hIntegrable.mono_set leftHalf_subset_unitCube)
    (hIntegrable.mono_set rightHalf_subset_unitCube)]
  rw [integral_leftHalf_joinedMap, integral_rightHalf_joinedMap]
  exact add_comm _ _

end Submission.SphereDegreeAdditivity
