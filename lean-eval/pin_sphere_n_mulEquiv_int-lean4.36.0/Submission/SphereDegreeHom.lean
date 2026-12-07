import Submission.SphereDegreeAdditivity

open scoped ContDiff Topology unitInterval

noncomputable section

namespace Submission.SphereDegreeHom

open Filter Set
open Submission.SmoothSphereApprox
open Submission.SphereDegreeIntegral
open Submission.SphereFineApprox
open Submission.SphereRegularApprox

variable {m : ℕ}
variable {p q : GenLoop (Fin (m + 1)) (UnitSphere m)
  (SphereGenerator.canonicalBasepoint m)}

def transitionCoordinate (t : I) : I :=
  ⟨Real.smoothTransition (t : ℝ),
    Real.smoothTransition.nonneg _,
    Real.smoothTransition.le_one _⟩

def transitionCubeMap (t : Fin (m + 1) → I) :
    Fin (m + 1) → I :=
  fun i => transitionCoordinate (t i)

@[fun_prop]
theorem continuous_transitionCubeMap :
    Continuous (transitionCubeMap (m := m)) := by
  unfold transitionCubeMap transitionCoordinate
  fun_prop

theorem transitionCubeMap_mem_boundary
    {t : Fin (m + 1) → I}
    (ht : t ∈ Cube.boundary (Fin (m + 1))) :
    transitionCubeMap t ∈ Cube.boundary (Fin (m + 1)) := by
  obtain ⟨i, hi | hi⟩ := ht
  · refine ⟨i, Or.inl ?_⟩
    apply Subtype.ext
    simp [transitionCubeMap, transitionCoordinate, hi]
  · refine ⟨i, Or.inr ?_⟩
    apply Subtype.ext
    simp [transitionCubeMap, transitionCoordinate, hi]

def transitionGenLoop
    (r : GenLoop (Fin (m + 1)) (UnitSphere m)
      (SphereGenerator.canonicalBasepoint m)) :
    GenLoop (Fin (m + 1)) (UnitSphere m)
  (SphereGenerator.canonicalBasepoint m) :=
  ⟨r.1.comp ⟨transitionCubeMap, continuous_transitionCubeMap⟩,
    fun t ht =>
      r.property (transitionCubeMap t)
        (transitionCubeMap_mem_boundary ht)⟩

def transitionCubeHomotopy
    (z : I × (Fin (m + 1) → I)) :
    Fin (m + 1) → I :=
  fun i =>
    Icc.convexComb (z.2 i) (transitionCubeMap z.2 i) z.1

@[fun_prop]
theorem continuous_transitionCubeHomotopy :
    Continuous (transitionCubeHomotopy (m := m)) := by
  unfold transitionCubeHomotopy
  fun_prop

@[simp]
theorem transitionCubeHomotopy_zero
    (t : Fin (m + 1) → I) :
    transitionCubeHomotopy (0, t) = t := by
  ext i
  simp [transitionCubeHomotopy]

@[simp]
theorem transitionCubeHomotopy_one
    (t : Fin (m + 1) → I) :
    transitionCubeHomotopy (1, t) = transitionCubeMap t := by
  ext i
  simp [transitionCubeHomotopy]

theorem transitionCubeHomotopy_mem_boundary
    (s : I) {t : Fin (m + 1) → I}
    (ht : t ∈ Cube.boundary (Fin (m + 1))) :
    transitionCubeHomotopy (s, t) ∈
      Cube.boundary (Fin (m + 1)) := by
  obtain ⟨i, hi | hi⟩ := ht
  · refine ⟨i, Or.inl ?_⟩
    apply Subtype.ext
    simp [transitionCubeHomotopy, transitionCubeMap,
      transitionCoordinate, hi]
  · refine ⟨i, Or.inr ?_⟩
    apply Subtype.ext
    simp [transitionCubeHomotopy, transitionCubeMap,
      transitionCoordinate, hi]

def transitionHomotopyRel
    (r : GenLoop (Fin (m + 1)) (UnitSphere m)
      (SphereGenerator.canonicalBasepoint m)) :
    r.1.HomotopyRel (transitionGenLoop r).1
      (Cube.boundary (Fin (m + 1))) where
  toFun z := r (transitionCubeHomotopy z)
  continuous_toFun :=
    r.1.continuous.comp continuous_transitionCubeHomotopy
  map_zero_left t := by simp
  map_one_left t := by simp [transitionGenLoop]
  prop' s t ht := by
    calc
      r (transitionCubeHomotopy (s, t)) =
          SphereGenerator.canonicalBasepoint m :=
        r.property _ (transitionCubeHomotopy_mem_boundary s ht)
      _ = r t := (r.property t ht).symm

theorem homotopic_transition
    (r : GenLoop (Fin (m + 1)) (UnitSphere m)
      (SphereGenerator.canonicalBasepoint m)) :
    GenLoop.Homotopic r (transitionGenLoop r) :=
  ⟨transitionHomotopyRel r⟩

def collarCoordinate (t : I) : I :=
  ⟨Real.smoothTransition (2 * (t : ℝ) - 1 / 2),
    Real.smoothTransition.nonneg _,
    Real.smoothTransition.le_one _⟩

def collarCubeMap (t : Fin (m + 1) → I) :
    Fin (m + 1) → I :=
  fun i => collarCoordinate (t i)

@[fun_prop]
theorem continuous_collarCubeMap :
    Continuous (collarCubeMap (m := m)) := by
  unfold collarCubeMap collarCoordinate
  fun_prop

theorem collarCubeMap_mem_boundary
    {t : Fin (m + 1) → I}
    (ht : t ∈ Cube.boundary (Fin (m + 1))) :
    collarCubeMap t ∈ Cube.boundary (Fin (m + 1)) := by
  obtain ⟨i, hi | hi⟩ := ht
  · refine ⟨i, Or.inl ?_⟩
    apply Subtype.ext
    simp [collarCubeMap, collarCoordinate, hi,
      Real.smoothTransition.zero_of_nonpos]
  · refine ⟨i, Or.inr ?_⟩
    apply Subtype.ext
    change
      Real.smoothTransition (2 * (t i : ℝ) - 1 / 2) = 1
    rw [hi]
    apply Real.smoothTransition.one_of_one_le
    norm_num

def collarGenLoop
    (r : GenLoop (Fin (m + 1)) (UnitSphere m)
      (SphereGenerator.canonicalBasepoint m)) :
    GenLoop (Fin (m + 1)) (UnitSphere m)
  (SphereGenerator.canonicalBasepoint m) :=
  ⟨r.1.comp ⟨collarCubeMap, continuous_collarCubeMap⟩,
    fun t ht =>
      r.property (collarCubeMap t)
        (collarCubeMap_mem_boundary ht)⟩

def collarCubeHomotopy
    (z : I × (Fin (m + 1) → I)) :
    Fin (m + 1) → I :=
  fun i =>
    Icc.convexComb (z.2 i) (collarCubeMap z.2 i) z.1

@[fun_prop]
theorem continuous_collarCubeHomotopy :
    Continuous (collarCubeHomotopy (m := m)) := by
  unfold collarCubeHomotopy
  fun_prop

@[simp]
theorem collarCubeHomotopy_zero
    (t : Fin (m + 1) → I) :
    collarCubeHomotopy (0, t) = t := by
  ext i
  simp [collarCubeHomotopy]

@[simp]
theorem collarCubeHomotopy_one
    (t : Fin (m + 1) → I) :
    collarCubeHomotopy (1, t) = collarCubeMap t := by
  ext i
  simp [collarCubeHomotopy]

theorem collarCubeHomotopy_mem_boundary
    (s : I) {t : Fin (m + 1) → I}
    (ht : t ∈ Cube.boundary (Fin (m + 1))) :
    collarCubeHomotopy (s, t) ∈
      Cube.boundary (Fin (m + 1)) := by
  obtain ⟨i, hi | hi⟩ := ht
  · refine ⟨i, Or.inl ?_⟩
    apply Subtype.ext
    simp [collarCubeHomotopy, collarCubeMap,
      collarCoordinate, hi, Real.smoothTransition.zero_of_nonpos]
  · refine ⟨i, Or.inr ?_⟩
    apply Subtype.ext
    change
      (1 - (s : ℝ)) * (t i : ℝ) +
          (s : ℝ) *
            Real.smoothTransition (2 * (t i : ℝ) - 1 / 2) =
        1
    rw [hi]
    rw [Real.smoothTransition.one_of_one_le (by norm_num)]
    simp

def collarHomotopyRel
    (r : GenLoop (Fin (m + 1)) (UnitSphere m)
      (SphereGenerator.canonicalBasepoint m)) :
    r.1.HomotopyRel (collarGenLoop r).1
      (Cube.boundary (Fin (m + 1))) where
  toFun z := r (collarCubeHomotopy z)
  continuous_toFun :=
    r.1.continuous.comp continuous_collarCubeHomotopy
  map_zero_left t := by simp
  map_one_left t := by simp [collarGenLoop]
  prop' s t ht := by
    calc
      r (collarCubeHomotopy (s, t)) =
          SphereGenerator.canonicalBasepoint m :=
        r.property _ (collarCubeHomotopy_mem_boundary s ht)
      _ = r t := (r.property t ht).symm

theorem homotopic_collar
    (r : GenLoop (Fin (m + 1)) (UnitSphere m)
      (SphereGenerator.canonicalBasepoint m)) :
    GenLoop.Homotopic r (collarGenLoop r) :=
  ⟨collarHomotopyRel r⟩

def collarAmbientCube (v : CubeAmbient m) :
    Fin (m + 1) → I :=
  fun i =>
    ⟨Real.smoothTransition (2 * v i - 1 / 2),
      Real.smoothTransition.nonneg _,
      Real.smoothTransition.le_one _⟩

@[simp]
theorem cubeCoe_collarAmbientCube (v : CubeAmbient m) :
    cubeCoe (collarAmbientCube v) =
      SpherePolynomialGenerator.collarCoordinates v :=
  rfl

def collaredJoinedRaw
    (a : SphereFineApprox.Approximation p)
    (b : SphereFineApprox.Approximation q)
    (v : CubeAmbient m) : Target m :=
  SphereDegreeMul.joinedMap a b
    (SpherePolynomialGenerator.collarCoordinates v)

@[fun_prop]
theorem contDiff_collaredJoinedRaw
    (a : SphereFineApprox.Approximation p)
    (b : SphereFineApprox.Approximation q) :
    ContDiff ℝ ∞ (collaredJoinedRaw a b) :=
  (SphereDegreeMul.contDiff_joinedMap a b).comp
    SpherePolynomialGenerator.contDiff_collarCoordinates

theorem norm_collaredJoinedRaw
    (a : SphereFineApprox.Approximation p)
    (b : SphereFineApprox.Approximation q)
    (v : CubeAmbient m) :
    ‖collaredJoinedRaw a b v‖ = 1 :=
  SphereDegreeMul.norm_joinedMap a b _

theorem collaredJoinedRaw_ne_zero
    (a : SphereFineApprox.Approximation p)
    (b : SphereFineApprox.Approximation q)
    (v : CubeAmbient m) :
    collaredJoinedRaw a b v ≠ 0 := by
  intro hzero
  have hnorm := norm_collaredJoinedRaw a b v
  rw [hzero, norm_zero] at hnorm
  norm_num at hnorm

theorem smoothTransition_affine_projIcc (x : ℝ) :
    Real.smoothTransition
        (2 * (projIcc 0 1 zero_le_one x : ℝ) - 1 / 2) =
      Real.smoothTransition (2 * x - 1 / 2) := by
  by_cases hx0 : x ≤ 0
  · rw [projIcc_of_le_left zero_le_one hx0]
    rw [Real.smoothTransition.zero_of_nonpos (by norm_num)]
    rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
  · by_cases hx1 : 1 ≤ x
    · rw [projIcc_of_right_le zero_le_one hx1]
      rw [Real.smoothTransition.one_of_one_le (by norm_num)]
      rw [Real.smoothTransition.one_of_one_le (by linarith)]
    · rw [projIcc_of_mem zero_le_one
        ⟨le_of_not_ge hx0, le_of_not_ge hx1⟩]

theorem collaredJoinedRaw_eq_extended_transition
    (a : SphereFineApprox.Approximation p)
    (b : SphereFineApprox.Approximation q)
    (v : CubeAmbient m) :
    collaredJoinedRaw a b v =
      extended
        (transitionGenLoop (SphereDegreeMul.joinedGenLoop a b)) v := by
  unfold collaredJoinedRaw extended transitionGenLoop
  change
    SphereDegreeMul.joinedMap a b
        (SpherePolynomialGenerator.collarCoordinates v) =
      SphereDegreeMul.joinedMap a b
        (cubeCoe
          (transitionCubeMap
            (CubeCollar.cubeMap (project v))))
  congr 1
  funext i
  simpa [SpherePolynomialGenerator.collarCoordinates,
    cubeCoe, transitionCubeMap, transitionCoordinate,
    CubeCollar.cubeMap, CubeCollar.coordinate, project] using
      (smoothTransition_affine_projIcc (v i)).symm

theorem collaredJoinedRaw_eq_basepoint_on_collar
    (a : SphereFineApprox.Approximation p)
    (b : SphereFineApprox.Approximation q)
    {v : CubeAmbient m}
    (hv : v ∈ ambientClosedCollar (Fin (m + 1))) :
    collaredJoinedRaw a b v =
      (SphereGenerator.canonicalBasepoint m : Target m) := by
  rw [show collaredJoinedRaw a b v =
      SphereDegreeMul.joinedMap a b
        (cubeCoe (collarAmbientCube v)) by rfl]
  apply SphereDegreeMul.joinedMap_eq_basepoint_of_boundary
  obtain ⟨i, hi | hi⟩ := hv
  · refine ⟨i, Or.inl ?_⟩
    apply Subtype.ext
    change
      Real.smoothTransition (2 * v i - 1 / 2) = 0
    rw [Real.smoothTransition.zero_of_nonpos]
    linarith
  · refine ⟨i, Or.inr ?_⟩
    apply Subtype.ext
    change
      Real.smoothTransition (2 * v i - 1 / 2) = 1
    rw [Real.smoothTransition.one_of_one_le]
    linarith

theorem collarGenLoop_joined_apply
    (a : SphereFineApprox.Approximation p)
    (b : SphereFineApprox.Approximation q)
    (t : Fin (m + 1) → I) :
    ((collarGenLoop (SphereDegreeMul.joinedGenLoop a b) t :
        UnitSphere m) : Target m) =
      collaredJoinedRaw a b (cubeCoe t) := by
  rfl

def joinedApproximation
    (a : SphereFineApprox.Approximation p)
    (b : SphereFineApprox.Approximation q) :
    SphereFineApprox.Approximation
      (transitionGenLoop (SphereDegreeMul.joinedGenLoop a b)) where
  toApproximation := {
    raw := collaredJoinedRaw a b
    contDiff_raw := contDiff_collaredJoinedRaw a b
    raw_ne_zero := collaredJoinedRaw_ne_zero a b
    representative :=
      collarGenLoop (SphereDegreeMul.joinedGenLoop a b)
    representative_apply := fun t => by
      rw [collarGenLoop_joined_apply]
      symm
      exact NormedSpace.normalize_eq_self_of_norm_eq_one
        (norm_collaredJoinedRaw a b (cubeCoe t))
    homotopic :=
      (homotopic_transition
        (SphereDegreeMul.joinedGenLoop a b)).symm.trans
        (homotopic_collar
          (SphereDegreeMul.joinedGenLoop a b))
  }
  raw_close := fun v => by
    rw [collaredJoinedRaw_eq_extended_transition]
    simp
  raw_eq_basepoint_on_collar :=
    fun _ hv => collaredJoinedRaw_eq_basepoint_on_collar a b hv

@[simp]
theorem normalized_joinedApproximation
    (a : SphereFineApprox.Approximation p)
    (b : SphereFineApprox.Approximation q)
    (v : CubeAmbient m) :
    normalized (joinedApproximation a b) v =
      collaredJoinedRaw a b v :=
  NormedSpace.normalize_eq_self_of_norm_eq_one
    (norm_collaredJoinedRaw a b v)

def collarInterpolation
    (z : SphereDegreeStokes.HomotopyAmbient m) :
    CubeAmbient m :=
  fun i =>
    (1 - z 0) * z i.succ +
      z 0 *
        SpherePolynomialGenerator.collarCoordinates
          (Fin.tail z) i

@[fun_prop]
theorem contDiff_collarInterpolation :
    ContDiff ℝ ∞ (collarInterpolation (m := m)) := by
  unfold collarInterpolation
  have htail :
      ContDiff ℝ ∞
        (fun z : SphereDegreeStokes.HomotopyAmbient m =>
          (Fin.tail z : CubeAmbient m)) := by
    rw [contDiff_pi]
    intro i
    change ContDiff ℝ ∞
      (fun z : SphereDegreeStokes.HomotopyAmbient m => z i.succ)
    fun_prop
  have hcollar :
      ContDiff ℝ ∞
        (fun z : SphereDegreeStokes.HomotopyAmbient m =>
          SpherePolynomialGenerator.collarCoordinates (Fin.tail z)) :=
    SpherePolynomialGenerator.contDiff_collarCoordinates.comp htail
  rw [contDiff_pi]
  intro i
  change ContDiff ℝ ∞
    (fun z : SphereDegreeStokes.HomotopyAmbient m =>
      (1 - z 0) * z i.succ +
        z 0 *
          SpherePolynomialGenerator.collarCoordinates (Fin.tail z) i)
  have hzero :
      ContDiff ℝ ∞
        (fun z : SphereDegreeStokes.HomotopyAmbient m => z 0) := by
    fun_prop
  have hsucc :
      ContDiff ℝ ∞
        (fun z : SphereDegreeStokes.HomotopyAmbient m => z i.succ) := by
    fun_prop
  exact ((contDiff_const.sub hzero).mul hsucc).add
    (hzero.mul ((contDiff_pi.mp hcollar) i))

def joinedCollarHomotopy
    (a : SphereFineApprox.Approximation p)
    (b : SphereFineApprox.Approximation q)
    (z : SphereDegreeStokes.HomotopyAmbient m) :
    Target m :=
  SphereDegreeMul.joinedMap a b (collarInterpolation z)

@[fun_prop]
theorem contDiff_joinedCollarHomotopy
    (a : SphereFineApprox.Approximation p)
    (b : SphereFineApprox.Approximation q) :
    ContDiff ℝ ∞ (joinedCollarHomotopy a b) :=
  (SphereDegreeMul.contDiff_joinedMap a b).comp
    contDiff_collarInterpolation

@[simp]
theorem collarInterpolation_cons_zero (v : CubeAmbient m) :
    collarInterpolation (Fin.cons 0 v) = v := by
  ext i
  simp [collarInterpolation]

@[simp]
theorem collarInterpolation_cons_one (v : CubeAmbient m) :
    collarInterpolation (Fin.cons 1 v) =
      SpherePolynomialGenerator.collarCoordinates v := by
  ext i
  simp [collarInterpolation]

@[simp]
theorem joinedCollarHomotopy_cons_zero
    (a : SphereFineApprox.Approximation p)
    (b : SphereFineApprox.Approximation q)
    (v : CubeAmbient m) :
    joinedCollarHomotopy a b (Fin.cons 0 v) =
      SphereDegreeMul.joinedMap a b v := by
  simp [joinedCollarHomotopy]

@[simp]
theorem joinedCollarHomotopy_cons_one
    (a : SphereFineApprox.Approximation p)
    (b : SphereFineApprox.Approximation q)
    (v : CubeAmbient m) :
    joinedCollarHomotopy a b (Fin.cons 1 v) =
      collaredJoinedRaw a b v := by
  simp [joinedCollarHomotopy, collaredJoinedRaw]

theorem joinedMap_eq_basepoint_of_low
    (a : SphereFineApprox.Approximation p)
    (b : SphereFineApprox.Approximation q)
    (i : Fin (m + 1)) {v : CubeAmbient m}
    (hi : v i < 1 / 16) :
    SphereDegreeMul.joinedMap a b v =
      (SphereGenerator.canonicalBasepoint m : Target m) := by
  by_cases hv : v 0 ≤ 1 / 2
  · rw [SphereDegreeMul.joinedMap_eq_left a b hv]
    apply SphereDegreeMul.normalized_eq_basepoint_on_collar
    by_cases hi0 : i = 0
    · subst i
      refine ⟨0, Or.inl ?_⟩
      simp [SphereDegreeMul.leftStretch]
      linarith
    · refine ⟨i, Or.inl ?_⟩
      have hsmall : v i ≤ (1 / 8 : ℝ) :=
        hi.le.trans (by norm_num)
      simpa [SphereDegreeMul.leftStretch, hi0] using hsmall
  · rw [SphereDegreeMul.joinedMap_eq_right a b hv]
    apply SphereDegreeMul.normalized_eq_basepoint_on_collar
    by_cases hi0 : i = 0
    · subst i
      refine ⟨0, Or.inl ?_⟩
      simp [SphereDegreeMul.rightStretch]
      linarith
    · refine ⟨i, Or.inl ?_⟩
      have hsmall : v i ≤ (1 / 8 : ℝ) :=
        hi.le.trans (by norm_num)
      simpa [SphereDegreeMul.rightStretch, hi0] using hsmall

theorem joinedMap_eq_basepoint_of_high
    (a : SphereFineApprox.Approximation p)
    (b : SphereFineApprox.Approximation q)
    (i : Fin (m + 1)) {v : CubeAmbient m}
    (hi : 15 / 16 < v i) :
    SphereDegreeMul.joinedMap a b v =
      (SphereGenerator.canonicalBasepoint m : Target m) := by
  by_cases hv : v 0 ≤ 1 / 2
  · rw [SphereDegreeMul.joinedMap_eq_left a b hv]
    apply SphereDegreeMul.normalized_eq_basepoint_on_collar
    by_cases hi0 : i = 0
    · subst i
      refine ⟨0, Or.inr ?_⟩
      simp [SphereDegreeMul.leftStretch]
      linarith
    · refine ⟨i, Or.inr ?_⟩
      have hlarge : (7 / 8 : ℝ) ≤ v i :=
        (show (7 / 8 : ℝ) ≤ 15 / 16 by norm_num).trans hi.le
      simpa [SphereDegreeMul.leftStretch, hi0] using hlarge
  · rw [SphereDegreeMul.joinedMap_eq_right a b hv]
    apply SphereDegreeMul.normalized_eq_basepoint_on_collar
    by_cases hi0 : i = 0
    · subst i
      refine ⟨0, Or.inr ?_⟩
      simp [SphereDegreeMul.rightStretch]
      linarith
    · refine ⟨i, Or.inr ?_⟩
      have hlarge : (7 / 8 : ℝ) ≤ v i :=
        (show (7 / 8 : ℝ) ≤ 15 / 16 by norm_num).trans hi.le
      simpa [SphereDegreeMul.rightStretch, hi0] using hlarge

theorem collarInterpolation_insertNth_zero
    (i : Fin (m + 1))
    (v : CubeAmbient m) :
    collarInterpolation (i.succ.insertNth 0 v) i = 0 := by
  have htail :
      Fin.tail
          ((i.succ.insertNth (0 : ℝ) v :
            SphereDegreeStokes.HomotopyAmbient m)) i =
        0 := by
    change
      ((i.succ.insertNth (0 : ℝ) v :
        SphereDegreeStokes.HomotopyAmbient m)) i.succ =
        0
    simp
  simp [collarInterpolation,
    SpherePolynomialGenerator.collarCoordinates, htail]

theorem collarInterpolation_insertNth_one
    (i : Fin (m + 1))
    (v : CubeAmbient m) :
    collarInterpolation (i.succ.insertNth 1 v) i = 1 := by
  have htail :
      Fin.tail
          ((i.succ.insertNth (1 : ℝ) v :
            SphereDegreeStokes.HomotopyAmbient m)) i =
        1 := by
    change
      ((i.succ.insertNth (1 : ℝ) v :
        SphereDegreeStokes.HomotopyAmbient m)) i.succ =
        1
    simp
  simp [collarInterpolation,
    SpherePolynomialGenerator.collarCoordinates, htail]
  rw [Real.smoothTransition.one_of_one_le (by norm_num)]
  ring

theorem eventually_joinedCollarHomotopy_eq_basepoint_insertNth_zero
    (a : SphereFineApprox.Approximation p)
    (b : SphereFineApprox.Approximation q)
    (i : Fin (m + 1)) (v : CubeAmbient m) :
    joinedCollarHomotopy a b =ᶠ[
        𝓝 (i.succ.insertNth 0 v)]
      fun _ => (SphereGenerator.canonicalBasepoint m : Target m) := by
  have hcontinuous :
      Continuous
        (fun z : SphereDegreeStokes.HomotopyAmbient m =>
          collarInterpolation z i) :=
    (continuous_apply i).comp
      (contDiff_collarInterpolation (m := m)).continuous
  have hvalue :
      collarInterpolation (i.succ.insertNth 0 v) i = 0 :=
    collarInterpolation_insertNth_zero i v
  filter_upwards [
    (isOpen_lt hcontinuous continuous_const).mem_nhds
      (show collarInterpolation (i.succ.insertNth 0 v) i <
          1 / 16 by rw [hvalue]; norm_num)] with z hz
  exact joinedMap_eq_basepoint_of_low a b i hz

theorem eventually_joinedCollarHomotopy_eq_basepoint_insertNth_one
    (a : SphereFineApprox.Approximation p)
    (b : SphereFineApprox.Approximation q)
    (i : Fin (m + 1)) (v : CubeAmbient m) :
    joinedCollarHomotopy a b =ᶠ[
        𝓝 (i.succ.insertNth 1 v)]
      fun _ => (SphereGenerator.canonicalBasepoint m : Target m) := by
  have hcontinuous :
      Continuous
        (fun z : SphereDegreeStokes.HomotopyAmbient m =>
          collarInterpolation z i) :=
    (continuous_apply i).comp
      (contDiff_collarInterpolation (m := m)).continuous
  have hvalue :
      collarInterpolation (i.succ.insertNth 1 v) i = 1 :=
    collarInterpolation_insertNth_one i v
  filter_upwards [
    hcontinuous.continuousAt.eventually (lt_mem_nhds
      (show (15 / 16 : ℝ) <
          collarInterpolation (i.succ.insertNth 1 v) i by
        rw [hvalue]; norm_num))] with z hz
  exact joinedMap_eq_basepoint_of_high a b i hz

theorem mapDegree_collaredJoinedRaw
    (a : SphereFineApprox.Approximation p)
    (b : SphereFineApprox.Approximation q) :
    mapDegree (SphereDegreeMul.joinedMap a b) =
      mapDegree (collaredJoinedRaw a b) := by
  apply SphereDegreeHomotopy.mapDegree_eq_of_homotopy
    (SphereDegreeMul.joinedMap a b)
    (collaredJoinedRaw a b)
    (joinedCollarHomotopy a b)
  · intro z _
    exact
      (contDiff_joinedCollarHomotopy a b).contDiffAt.of_le
        (m := (2 : ℕ∞ω)) (WithTop.coe_le_coe.2 le_top)
  · intro z _
    filter_upwards [] with y
    exact SphereDegreeMul.norm_joinedMap a b _
  · intro v
    apply SphereDegreeClose.flux_zero_eq_mapDensity_of_slice
    · exact
        (contDiff_joinedCollarHomotopy a b).differentiable
          (by simp) |>.differentiableAt
    · exact
        (contDiff_collaredJoinedRaw a b).differentiable
          (by simp) |>.differentiableAt
    · exact joinedCollarHomotopy_cons_one a b
  · intro v
    apply SphereDegreeClose.flux_zero_eq_mapDensity_of_slice
    · exact
        (contDiff_joinedCollarHomotopy a b).differentiable
          (by simp) |>.differentiableAt
    · exact
        (SphereDegreeMul.contDiff_joinedMap a b).differentiable
          (by simp) |>.differentiableAt
    · exact joinedCollarHomotopy_cons_zero a b
  · intro i v
    exact SphereDegreeClose.flux_apply_eq_zero_of_eventuallyEq_const
      (SphereGenerator.canonicalBasepoint m : Target m)
      (eventually_joinedCollarHomotopy_eq_basepoint_insertNth_one
        a b i v) i.succ
  · intro i v
    exact SphereDegreeClose.flux_apply_eq_zero_of_eventuallyEq_const
      (SphereGenerator.canonicalBasepoint m : Target m)
      (eventually_joinedCollarHomotopy_eq_basepoint_insertNth_zero
        a b i v) i.succ

theorem degree_joinedApproximation
    (a : SphereFineApprox.Approximation p)
    (b : SphereFineApprox.Approximation q) :
    degree (joinedApproximation a b) =
      mapDegree (SphereDegreeMul.joinedMap a b) := by
  unfold degree
  rw [show normalized (joinedApproximation a b) =
      collaredJoinedRaw a b by
    funext v
    exact normalized_joinedApproximation a b v]
  exact (mapDegree_collaredJoinedRaw a b).symm

end Submission.SphereDegreeHom
