import Submission.SphereDegreeHomotopy

open scoped ContDiff Topology unitInterval

noncomputable section

namespace Submission.SphereDegreeClose

open Filter Set
open Submission.SphereDegreeHomotopy
open Submission.SphereDegreeIntegral
open Submission.SphereDegreeStokes
open Submission.SphereFineApprox
open Submission.SphereRegularApprox

variable {m : ℕ}

/-- Drop the time coordinate from a homotopy point. -/
def spatialPart (z : HomotopyAmbient m) : CubeAmbient m :=
  fun i => z i.succ

@[simp]
theorem spatialPart_cons (c : ℝ) (v : CubeAmbient m) :
    spatialPart (Fin.cons c v) = v := by
  funext i
  rfl

/-- The ambient straight line between two controlled raw approximations. -/
def rawHomotopy
    {p q : GenLoop (Fin (m + 1)) (UnitSphere m)
      (SphereGenerator.canonicalBasepoint m)}
    (a : Approximation p) (b : Approximation q)
    (z : HomotopyAmbient m) : Target m :=
  (1 - z 0) • a.toApproximation.raw (spatialPart z) +
    z 0 • b.toApproximation.raw (spatialPart z)

/-- Normalize the raw straight line.  It is nonzero on a neighborhood of
the homotopy cube whenever the two original loops are uniformly close. -/
def normalizedHomotopy
    {p q : GenLoop (Fin (m + 1)) (UnitSphere m)
      (SphereGenerator.canonicalBasepoint m)}
    (a : Approximation p) (b : Approximation q)
    (z : HomotopyAmbient m) : Target m :=
  NormedSpace.normalize (rawHomotopy a b z)

@[fun_prop]
theorem contDiff_rawHomotopy
    {p q : GenLoop (Fin (m + 1)) (UnitSphere m)
      (SphereGenerator.canonicalBasepoint m)}
    (a : Approximation p) (b : Approximation q) :
    ContDiff ℝ ∞ (rawHomotopy a b) := by
  have hspatial : ContDiff ℝ ∞ (spatialPart (m := m)) := by
    unfold spatialPart
    fun_prop
  have ha : ContDiff ℝ ∞
      (fun z => a.toApproximation.raw (spatialPart z)) :=
    a.toApproximation.contDiff_raw.comp hspatial
  have hb : ContDiff ℝ ∞
      (fun z => b.toApproximation.raw (spatialPart z)) :=
    b.toApproximation.contDiff_raw.comp hspatial
  unfold rawHomotopy
  fun_prop

theorem rawHomotopy_ne_zero_of_mem
    {p q : GenLoop (Fin (m + 1)) (UnitSphere m)
      (SphereGenerator.canonicalBasepoint m)}
    (a : Approximation p) (b : Approximation q)
    (hpq : Close p q)
    {z : HomotopyAmbient m}
    (hz : z ∈ Icc (0 : HomotopyAmbient m) 1) :
    rawHomotopy a b z ≠ 0 := by
  let s : I := ⟨z 0, hz.1 0, hz.2 0⟩
  have h :=
    SphereFineApprox.rawLine_ne_zero a b hpq
      (s, spatialPart z)
  simpa [SphereFineApprox.rawLine, rawHomotopy, s] using h

theorem contDiffAt_normalizedHomotopy_of_ne
    {p q : GenLoop (Fin (m + 1)) (UnitSphere m)
      (SphereGenerator.canonicalBasepoint m)}
    (a : Approximation p) (b : Approximation q)
    {z : HomotopyAmbient m}
    (hne : rawHomotopy a b z ≠ 0) :
    ContDiffAt ℝ 2 (normalizedHomotopy a b) z := by
  have hraw : ContDiffAt ℝ 2 (rawHomotopy a b) z :=
    (contDiff_infty.mp (contDiff_rawHomotopy a b) 2).contDiffAt
  change ContDiffAt ℝ 2
    (fun y => ‖rawHomotopy a b y‖⁻¹ • rawHomotopy a b y) z
  exact ((hraw.norm ℝ hne).inv
    (norm_ne_zero_iff.mpr hne)).smul hraw

theorem contDiffAt_normalizedHomotopy
    {p q : GenLoop (Fin (m + 1)) (UnitSphere m)
      (SphereGenerator.canonicalBasepoint m)}
    (a : Approximation p) (b : Approximation q)
    (hpq : Close p q)
    {z : HomotopyAmbient m}
    (hz : z ∈ Icc (0 : HomotopyAmbient m) 1) :
    ContDiffAt ℝ 2 (normalizedHomotopy a b) z :=
  contDiffAt_normalizedHomotopy_of_ne a b
    (rawHomotopy_ne_zero_of_mem a b hpq hz)

theorem eventually_norm_normalizedHomotopy_eq_one
    {p q : GenLoop (Fin (m + 1)) (UnitSphere m)
      (SphereGenerator.canonicalBasepoint m)}
    (a : Approximation p) (b : Approximation q)
    (hpq : Close p q)
    {z : HomotopyAmbient m}
    (hz : z ∈ Icc (0 : HomotopyAmbient m) 1) :
    (fun y => ‖normalizedHomotopy a b y‖) =ᶠ[𝓝 z]
      fun _ => 1 := by
  have hne : rawHomotopy a b z ≠ 0 :=
    rawHomotopy_ne_zero_of_mem a b hpq hz
  have hneEventually :
      ∀ᶠ y in 𝓝 z, rawHomotopy a b y ≠ 0 :=
    (contDiff_rawHomotopy a b).continuous.continuousAt.eventually_ne hne
  filter_upwards [hneEventually] with y hy
  exact NormedSpace.norm_normalize hy

@[simp]
theorem normalizedHomotopy_cons_zero
    {p q : GenLoop (Fin (m + 1)) (UnitSphere m)
      (SphereGenerator.canonicalBasepoint m)}
    (a : Approximation p) (b : Approximation q)
    (v : CubeAmbient m) :
    normalizedHomotopy a b (Fin.cons 0 v) = normalized a v := by
  simp [normalizedHomotopy, normalized, rawHomotopy]

@[simp]
theorem normalizedHomotopy_cons_one
    {p q : GenLoop (Fin (m + 1)) (UnitSphere m)
      (SphereGenerator.canonicalBasepoint m)}
    (a : Approximation p) (b : Approximation q)
    (v : CubeAmbient m) :
    normalizedHomotopy a b (Fin.cons 1 v) = normalized b v := by
  simp [normalizedHomotopy, normalized, rawHomotopy]

theorem eventually_normalizedHomotopy_eq_basepoint_of_spatial_lt
    {p q : GenLoop (Fin (m + 1)) (UnitSphere m)
      (SphereGenerator.canonicalBasepoint m)}
    (a : Approximation p) (b : Approximation q)
    (i : Fin (m + 1)) {z : HomotopyAmbient m}
    (hz : z i.succ < 1 / 8) :
    normalizedHomotopy a b =ᶠ[𝓝 z]
      fun _ => (SphereGenerator.canonicalBasepoint m : Target m) := by
  have hnear :
      {y : HomotopyAmbient m | y i.succ < 1 / 8} ∈ 𝓝 z :=
    (isOpen_lt (continuous_apply i.succ) continuous_const).mem_nhds hz
  filter_upwards [hnear] with y hy
  have hcollar :
      spatialPart y ∈ ambientClosedCollar (Fin (m + 1)) :=
    ⟨i, Or.inl hy.le⟩
  have hraw :
      rawHomotopy a b y =
        (SphereGenerator.canonicalBasepoint m : Target m) := by
    unfold rawHomotopy
    rw [a.raw_eq_basepoint_on_collar _ hcollar,
      b.raw_eq_basepoint_on_collar _ hcollar]
    module
  rw [normalizedHomotopy, hraw]
  exact NormedSpace.normalize_eq_self_of_norm_eq_one
    (SphereGenerator.sphere_norm_eq_one m
      (SphereGenerator.canonicalBasepoint m))

theorem eventually_normalizedHomotopy_eq_basepoint_of_seven_eighths_lt
    {p q : GenLoop (Fin (m + 1)) (UnitSphere m)
      (SphereGenerator.canonicalBasepoint m)}
    (a : Approximation p) (b : Approximation q)
    (i : Fin (m + 1)) {z : HomotopyAmbient m}
    (hz : 7 / 8 < z i.succ) :
    normalizedHomotopy a b =ᶠ[𝓝 z]
      fun _ => (SphereGenerator.canonicalBasepoint m : Target m) := by
  have hnear :
      {y : HomotopyAmbient m | 7 / 8 < y i.succ} ∈ 𝓝 z :=
    (isOpen_lt continuous_const (continuous_apply i.succ)).mem_nhds hz
  filter_upwards [hnear] with y hy
  have hcollar :
      spatialPart y ∈ ambientClosedCollar (Fin (m + 1)) :=
    ⟨i, Or.inr hy.le⟩
  have hraw :
      rawHomotopy a b y =
        (SphereGenerator.canonicalBasepoint m : Target m) := by
    unfold rawHomotopy
    rw [a.raw_eq_basepoint_on_collar _ hcollar,
      b.raw_eq_basepoint_on_collar _ hcollar]
    module
  rw [normalizedHomotopy, hraw]
  exact NormedSpace.normalize_eq_self_of_norm_eq_one
    (SphereGenerator.sphere_norm_eq_one m
      (SphereGenerator.canonicalBasepoint m))

theorem eventually_normalizedHomotopy_eq_basepoint_insertNth_zero
    {p q : GenLoop (Fin (m + 1)) (UnitSphere m)
      (SphereGenerator.canonicalBasepoint m)}
    (a : Approximation p) (b : Approximation q)
    (i : Fin (m + 1)) (v : CubeAmbient m) :
    normalizedHomotopy a b =ᶠ[
        𝓝 (i.succ.insertNth 0 v)]
      fun _ => (SphereGenerator.canonicalBasepoint m : Target m) := by
  apply eventually_normalizedHomotopy_eq_basepoint_of_spatial_lt a b i
  simp

theorem eventually_normalizedHomotopy_eq_basepoint_insertNth_one
    {p q : GenLoop (Fin (m + 1)) (UnitSphere m)
      (SphereGenerator.canonicalBasepoint m)}
    (a : Approximation p) (b : Approximation q)
    (i : Fin (m + 1)) (v : CubeAmbient m) :
    normalizedHomotopy a b =ᶠ[
        𝓝 (i.succ.insertNth 1 v)]
      fun _ => (SphereGenerator.canonicalBasepoint m : Target m) := by
  apply
    eventually_normalizedHomotopy_eq_basepoint_of_seven_eighths_lt
      a b i
  simp
  norm_num

theorem flux_apply_eq_zero_of_eventuallyEq_const
    {U : HomotopyAmbient m → Target m}
    {z : HomotopyAmbient m} (y : Target m)
    (hU : U =ᶠ[𝓝 z] fun _ => y)
    (i : Fin (m + 2)) :
    flux U z i = 0 := by
  have hderiv :
      fderiv ℝ U z =
        fderiv ℝ (fun _ : HomotopyAmbient m => y) z :=
    hU.fderiv_eq
  rw [flux, pulledVolume, hderiv]
  have hzero :
      (fun j : Fin (m + 1) =>
        fderiv ℝ (fun _ : HomotopyAmbient m => y) z
          (i.removeNth (coordinateBasis m) j)) = 0 := by
    funext j
    simp
  rw [show
      (SphereDegreeForm.volumeForm m (U z)).compContinuousLinearMap
          (fderiv ℝ (fun _ : HomotopyAmbient m => y) z)
          (i.removeNth (coordinateBasis m)) =
        SphereDegreeForm.volumeForm m (U z)
          (fun j =>
            fderiv ℝ (fun _ : HomotopyAmbient m => y) z
              (i.removeNth (coordinateBasis m) j)) by
      rfl,
    hzero, ContinuousAlternatingMap.map_zero, mul_zero]

/-- Insert a zero time derivative before the spatial derivative vector. -/
def spatialEmbedding :
    CubeAmbient m →L[ℝ] HomotopyAmbient m :=
  (0 : CubeAmbient m →L[ℝ] ℝ).finCons
    (ContinuousLinearMap.id ℝ (CubeAmbient m))

@[simp]
theorem spatialEmbedding_apply (v : CubeAmbient m) :
    spatialEmbedding v = Fin.cons 0 v :=
  rfl

theorem hasFDerivAt_cons_const (c : ℝ) (v : CubeAmbient m) :
    HasFDerivAt (fun w : CubeAmbient m => Fin.cons c w)
      spatialEmbedding v :=
  (hasFDerivAt_const (x := v) (c := c)).finCons
    (hasFDerivAt_id v)

/-- Flux through the time face is exactly the pulled-back volume density of
the corresponding endpoint slice. -/
theorem flux_zero_eq_mapDensity_of_slice
    {U : HomotopyAmbient m → Target m}
    {F : CubeAmbient m → Target m}
    (c : ℝ) (v : CubeAmbient m)
    (hU : DifferentiableAt ℝ U (Fin.cons c v))
    (_hF : DifferentiableAt ℝ F v)
    (hslice : ∀ w, U (Fin.cons c w) = F w) :
    flux U (Fin.cons c v) 0 = mapDensity F v := by
  have hfun :
      U ∘ (fun w : CubeAmbient m => Fin.cons c w) = F := by
    funext w
    exact hslice w
  have hcomp :=
    fderiv_comp (x := v) hU
      (hasFDerivAt_cons_const c v).differentiableAt
  have hinsert :
      fderiv ℝ (fun w : CubeAmbient m => Fin.cons c w) v =
        spatialEmbedding :=
    (hasFDerivAt_cons_const c v).fderiv
  rw [hfun, hinsert] at hcomp
  unfold flux pulledVolume mapDensity mapPulledVolume
  simp only [Fin.val_zero, pow_zero, one_mul,
    ContinuousAlternatingMap.compContinuousLinearMap_apply]
  rw [hslice v, hcomp]
  congr 1
  funext i
  apply congrArg (fderiv ℝ U (Fin.cons c v))
  change
    Fin.removeNth 0 (coordinateBasis m) i =
      Fin.cons 0 (Pi.single i 1)
  funext j
  cases j using Fin.cases with
  | zero =>
      change
        (Pi.single i.succ (1 : ℝ) : Fin (m + 2) → ℝ) 0 = 0
      rw [Pi.single_eq_of_ne (Fin.succ_ne_zero i).symm]
  | succ j =>
      change
        (Pi.single i.succ (1 : ℝ) : Fin (m + 2) → ℝ) j.succ =
          (Pi.single i (1 : ℝ) : Fin (m + 1) → ℝ) j
      by_cases hij : i = j
      · subst j
        rw [Pi.single_eq_same, Pi.single_eq_same]
      · have hsucc : i.succ ≠ j.succ :=
          fun h => hij (by
            apply Fin.ext
            simpa using congrArg Fin.val h)
        rw [Pi.single_eq_of_ne (Ne.symm hsucc),
          Pi.single_eq_of_ne (Ne.symm hij)]

/-- Controlled smooth representatives of uniformly close cubical loops have
the same integral degree. -/
theorem degree_eq_of_close
    {p q : GenLoop (Fin (m + 1)) (UnitSphere m)
      (SphereGenerator.canonicalBasepoint m)}
    (a : Approximation p) (b : Approximation q)
    (hpq : Close p q) :
    degree a = degree b := by
  unfold degree
  refine mapDegree_eq_of_homotopy
    (normalized a) (normalized b) (normalizedHomotopy a b)
    ?_ ?_ ?_ ?_ ?_ ?_
  · intro z hz
    exact contDiffAt_normalizedHomotopy a b hpq hz
  · intro z hz
    exact eventually_norm_normalizedHomotopy_eq_one a b hpq hz
  · intro v
    apply flux_zero_eq_mapDensity_of_slice
    · exact
        (contDiffAt_normalizedHomotopy_of_ne a b <| by
          simpa [rawHomotopy] using
            b.toApproximation.raw_ne_zero v).differentiableAt
          (by norm_num)
    · exact
        (contDiff_normalized b).differentiable
          (by simp) |>.differentiableAt
    · exact normalizedHomotopy_cons_one a b
  · intro v
    apply flux_zero_eq_mapDensity_of_slice
    · exact
        (contDiffAt_normalizedHomotopy_of_ne a b <| by
          simpa [rawHomotopy] using
            a.toApproximation.raw_ne_zero v).differentiableAt
          (by norm_num)
    · exact
        (contDiff_normalized a).differentiable
          (by simp) |>.differentiableAt
    · exact normalizedHomotopy_cons_zero a b
  · intro i v
    exact flux_apply_eq_zero_of_eventuallyEq_const
      (SphereGenerator.canonicalBasepoint m : Target m)
      (eventually_normalizedHomotopy_eq_basepoint_insertNth_one
        a b i v) i.succ
  · intro i v
    exact flux_apply_eq_zero_of_eventuallyEq_const
      (SphereGenerator.canonicalBasepoint m : Target m)
      (eventually_normalizedHomotopy_eq_basepoint_insertNth_zero
        a b i v) i.succ

/-- The integral is independent of which controlled smooth approximation of
a fixed generalized loop is chosen. -/
theorem degree_eq_of_same_loop
    {p : GenLoop (Fin (m + 1)) (UnitSphere m)
      (SphereGenerator.canonicalBasepoint m)}
    (a b : Approximation p) :
    degree a = degree b :=
  degree_eq_of_close a b fun t => by
    rw [dist_self]
    norm_num

end Submission.SphereDegreeClose
