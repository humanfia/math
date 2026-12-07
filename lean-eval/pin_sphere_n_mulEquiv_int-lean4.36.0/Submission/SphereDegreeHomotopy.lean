import Submission.SphereDegreeStokes

open scoped ContDiff Topology

noncomputable section

namespace Submission.SphereDegreeHomotopy

open Filter MeasureTheory Set
open Submission.SphereDegreeIntegral
open Submission.SphereDegreeStokes
open Submission.SphereRegularApprox

variable {m : ℕ}

/-- The coordinate divergence of the flux associated to a sphere homotopy. -/
def divergence
    (U : HomotopyAmbient m → Target m)
    (z : HomotopyAmbient m) : ℝ :=
  ∑ i, fderiv ℝ (flux U) z (coordinateBasis m i) i

theorem divergence_eq_zero
    {U : HomotopyAmbient m → Target m}
    {z : HomotopyAmbient m}
    (hU : ContDiffAt ℝ 2 U z)
    (hnorm : (fun y => ‖U y‖) =ᶠ[𝓝 z] fun _ => 1) :
    divergence U z = 0 := by
  rw [divergence, divergence_flux_eq_extDeriv hU,
    extDeriv_pulledVolume_eq_zero hU hnorm]
  rfl

/-- Stokes' theorem in the face-by-face form needed below.  Coordinate zero
is time; all other boundary fluxes vanish because the maps are fixed on
the cubical collar. -/
theorem mapDegree_eq_of_homotopy
    (F G : CubeAmbient m → Target m)
    (U : HomotopyAmbient m → Target m)
    (hU : ∀ z ∈ Icc (0 : HomotopyAmbient m) 1,
      ContDiffAt ℝ 2 U z)
    (hnorm : ∀ z ∈ Icc (0 : HomotopyAmbient m) 1,
      (fun y => ‖U y‖) =ᶠ[𝓝 z] fun _ => 1)
    (hfront0 : ∀ v : CubeAmbient m,
      flux U (Fin.cons 1 v) 0 =
        mapDensity G v)
    (hback0 : ∀ v : CubeAmbient m,
      flux U (Fin.cons 0 v) 0 =
        mapDensity F v)
    (hfrontSucc : ∀ (i : Fin (m + 1)) (v : CubeAmbient m),
      flux U (i.succ.insertNth 1 v) i.succ = 0)
    (hbackSucc : ∀ (i : Fin (m + 1)) (v : CubeAmbient m),
      flux U (i.succ.insertNth 0 v) i.succ = 0) :
    mapDegree F = mapDegree G := by
  have hcontinuous :
      ContinuousOn (flux U) (Icc (0 : HomotopyAmbient m) 1) := by
    intro z hz
    exact (differentiableAt_flux (hU z hz)).continuousAt.continuousWithinAt
  have hderiv :
      ∀ z ∈
          (Set.pi univ fun _ : Fin (m + 2) => Ioo (0 : ℝ) 1) \ (∅ : Set _),
        HasFDerivAt (flux U) (fderiv ℝ (flux U) z) z := by
    intro z hz
    have hzCube : z ∈ Icc (0 : HomotopyAmbient m) 1 := by
      constructor
      · intro i
        exact (hz.1 i (mem_univ i)).1.le
      · intro i
        exact (hz.1 i (mem_univ i)).2.le
    exact (differentiableAt_flux (hU z hzCube)).hasFDerivAt
  have hintegrable :
      IntegrableOn (divergence U)
        (Icc (0 : HomotopyAmbient m) 1) := by
    refine integrableOn_zero.congr_fun ?_ measurableSet_Icc
    intro z hz
    exact (divergence_eq_zero (hU z hz) (hnorm z hz)).symm
  have hstokes :=
    integral_divergence_of_hasFDerivAt_off_countable
      (a := (0 : HomotopyAmbient m)) (b := 1)
      (by simp) (flux U) (fun z => fderiv ℝ (flux U) z)
      (∅ : Set (HomotopyAmbient m)) countable_empty
      hcontinuous hderiv hintegrable
  have hleft :
      (∫ z in Icc (0 : HomotopyAmbient m) 1, divergence U z) = 0 := by
    calc
      (∫ z in Icc (0 : HomotopyAmbient m) 1, divergence U z) =
          ∫ _z in Icc (0 : HomotopyAmbient m) 1, (0 : ℝ) :=
        setIntegral_congr_fun measurableSet_Icc fun z hz =>
          divergence_eq_zero (hU z hz) (hnorm z hz)
      _ = 0 := by simp
  change
    (∫ z in Icc (0 : HomotopyAmbient m) 1, divergence U z) = _ at hstokes
  rw [hleft] at hstokes
  simp only [Pi.one_apply, Pi.zero_apply] at hstokes
  have hboundary :
      (∑ i : Fin (m + 2),
          ((∫ v in
              Icc ((0 : HomotopyAmbient m) ∘ i.succAbove)
                ((1 : HomotopyAmbient m) ∘ i.succAbove),
              flux U (i.insertNth 1 v) i) -
            ∫ v in
              Icc ((0 : HomotopyAmbient m) ∘ i.succAbove)
                ((1 : HomotopyAmbient m) ∘ i.succAbove),
              flux U (i.insertNth 0 v) i)) =
        mapDegree G - mapDegree F := by
    rw [Fin.sum_univ_succ]
    simp only [Function.comp_def, Pi.zero_apply, Pi.one_apply,
      Fin.insertNth_zero, hfront0, hback0, hfrontSucc, hbackSucc,
      integral_zero, sub_self, Finset.sum_const_zero, add_zero]
    rw [show Icc (fun _ : Fin (m + 1) => (0 : ℝ))
      (fun _ => 1) = unitCube m by rfl]
    rfl
  rw [hboundary] at hstokes
  linarith

end Submission.SphereDegreeHomotopy
