import Mathlib
import Submission.PolarHadamardExtension
import Submission.FramedMorseCriticalSpatialRank
import Submission.FramedMorseDefiniteRescaledFrame

/-!
# The rescaled normal row at an installed definite Morse event

At the critical center the spatial derivative loses exactly one output
direction.  We choose the canonical cokernel vector supplied by
`FramedMorseCriticalSpatialRank`, keep that output vector fixed, and pull it
back by the adjoint spatial derivative along the installed surface parameter.
The resulting map `criticalDefiniteNormalMap` vanishes at the Morse origin and
is smooth there.  Its polar first quotient therefore has the continuous
Hadamard extension supplied by `PolarHadamardExtension`.
-/

noncomputable section

open Set Function Filter
open scoped RealInnerProductSpace ContDiff Topology

namespace Submission

set_option autoImplicit false

variable {n : ℕ}
variable {C : FramedLevelCobordism n} {ι : Type*} [Fintype ι]
variable {B : FiniteIFTSurfaceCover C ι}
variable {G : GenericFiniteIFTSurfaceAtlas B.toSurfaceChartFamily}

local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "E₁" => EuclideanSpace ℝ (Fin (n + 1))
local notation "E'" => EuclideanSpace ℝ (Fin (n + 2))
local notation "F" => EuclideanSpace ℝ (Fin n)

namespace ExactFiniteMorseJetInstallation

/-! ## The actual critical center and its missing output direction -/

/-- Taking adjoints of the spatial operators as a continuous linear map. -/
def spatialAdjointCLM :
    (E₁ →L[ℝ] F) →L[ℝ] (F →L[ℝ] E₁) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => ContinuousLinearMap.adjoint A
      map_add' := fun A B => map_add ContinuousLinearMap.adjoint A B
      map_smul' := fun c A => by
        rw [RingHom.id_apply, map_smulₛₗ, starRingEnd_apply, star_trivial] }

@[simp] theorem spatialAdjointCLM_apply (A : E₁ →L[ℝ] F) :
    spatialAdjointCLM A = ContinuousLinearMap.adjoint A := rfl

/-- The installed surface parameter sends its Morse origin to the actual
critical center in the pulled-back cobordism. -/
@[simp] theorem criticalSurfaceParam_zero
    (R : ExactFiniteMorseJetInstallation G)
    (p : Σ _ : ι, E₂) (hp : p ∈ G.criticalPoints) :
    R.criticalSurfaceParam p hp 0 = R.criticalCenter p := by
  rw [criticalSurfaceParam, criticalCenter,
    (G.localMorseNormalForm p hp).param_zero, add_zero]

/-- The actual installed center is time-critical. -/
theorem criticalCenter_mem_timeCritical
    (R : ExactFiniteMorseJetInstallation G)
    (p : Σ _ : ι, E₂) (hp : p ∈ G.criticalPoints) :
    R.criticalCenter p ∈
      timeCritical (R.amplitude.toVerticalAmplitude.pullback C).G := by
  have hzero : ‖(0 : E₂)‖ < (R.criticalModelShrink p hp).radius := by
    simpa using (R.criticalModelShrink p hp).radius_pos
  have hcritical := (R.critical_model p hp 0 hzero).mpr rfl
  rw [← R.criticalSurfaceParam_zero p hp]
  exact hcritical

/-- A fixed nonzero vector in the one-dimensional missing output-normal line
at the actual installed center. -/
def criticalDefiniteCokernelVector
    (R : ExactFiniteMorseJetInstallation G)
    (p : Σ _ : ι, E₂) (hp : p ∈ G.criticalPoints) : F :=
  criticalOutputCokernelVector
    (R.amplitude.toVerticalAmplitude.pullback C)
    (R.criticalCenter p) (R.criticalCenter_mem_timeCritical p hp)

theorem criticalDefiniteCokernelVector_ne_zero
    (R : ExactFiniteMorseJetInstallation G)
    (p : Σ _ : ι, E₂) (hp : p ∈ G.criticalPoints) :
    R.criticalDefiniteCokernelVector p hp ≠ 0 := by
  exact criticalOutputCokernelVector_ne_zero
    (R.amplitude.toVerticalAmplitude.pullback C)
    (R.criticalCenter p) (R.criticalCenter_mem_timeCritical p hp)

theorem criticalDefiniteCokernelVector_mem_orthogonal
    (R : ExactFiniteMorseJetInstallation G)
    (p : Σ _ : ι, E₂) (hp : p ∈ G.criticalPoints) :
    R.criticalDefiniteCokernelVector p hp ∈
      (LinearMap.range
        ((spatialDeriv (R.amplitude.toVerticalAmplitude.pullback C).G
          (R.criticalCenter p)).toLinearMap))ᗮ := by
  exact criticalOutputCokernelVector_mem
    (R.amplitude.toVerticalAmplitude.pullback C)
    (R.criticalCenter p) (R.criticalCenter_mem_timeCritical p hp)

/-! ## The vanishing normal map -/

/-- Pull the fixed missing output vector back by the adjoint spatial
derivative along the actual installed critical surface. -/
def criticalDefiniteNormalMap
    (R : ExactFiniteMorseJetInstallation G)
    (p : Σ _ : ι, E₂) (hp : p ∈ G.criticalPoints)
    (u : E₂) : E₁ :=
  ContinuousLinearMap.adjoint
      (spatialDeriv (R.amplitude.toVerticalAmplitude.pullback C).G
        (R.criticalSurfaceParam p hp u))
    (R.criticalDefiniteCokernelVector p hp)

@[simp] theorem criticalDefiniteNormalMap_zero
    (R : ExactFiniteMorseJetInstallation G)
    (p : Σ _ : ι, E₂) (hp : p ∈ G.criticalPoints) :
    R.criticalDefiniteNormalMap p hp 0 = 0 := by
  rw [criticalDefiniteNormalMap, R.criticalSurfaceParam_zero p hp]
  exact adjoint_spatialDeriv_criticalOutputCokernelVector
    (R.amplitude.toVerticalAmplitude.pullback C)
    (R.criticalCenter p) (R.criticalCenter_mem_timeCritical p hp)

/-- The pulled-back normal map is smooth at the Morse origin. -/
theorem criticalDefiniteNormalMap_contDiffAt_zero
    (R : ExactFiniteMorseJetInstallation G)
    (p : Σ _ : ι, E₂) (hp : p ∈ G.criticalPoints) :
    ContDiffAt ℝ ∞ (R.criticalDefiniteNormalMap p hp) 0 := by
  let C' := R.amplitude.toVerticalAmplitude.pullback C
  have hspatial : ContDiff ℝ ∞ (spatialDeriv C'.G) := by
    change ContDiff ℝ ∞
      (fun z => (fderiv ℝ C'.G z).comp spaceInclL)
    exact ContDiff.clm_comp (contDiff_fderivCLM C'.smooth) contDiff_const
  have hadjoint : ContDiff ℝ ∞
      (fun z => ContinuousLinearMap.adjoint (spatialDeriv C'.G z)) := by
    simpa [Function.comp_def] using
      (spatialAdjointCLM (n := n)).contDiff.comp hspatial
  have happly : ContDiff ℝ ∞
      (fun z => ContinuousLinearMap.adjoint (spatialDeriv C'.G z)
        (R.criticalDefiniteCokernelVector p hp)) :=
    hadjoint.clm_apply contDiff_const
  exact happly.contDiffAt.comp 0
    (R.criticalSurfaceParam_contDiffAt_zero p hp)

theorem criticalDefiniteNormalMap_differentiableAt_zero
    (R : ExactFiniteMorseJetInstallation G)
    (p : Σ _ : ι, E₂) (hp : p ∈ G.criticalPoints) :
    DifferentiableAt ℝ (R.criticalDefiniteNormalMap p hp) 0 :=
  (R.criticalDefiniteNormalMap_contDiffAt_zero p hp).differentiableAt (by simp)

/-! ## The continuously filled polar normal row -/

/-- The derivative which fills the normal row at polar radius zero. -/
def criticalDefiniteNormalLinearization
    (R : ExactFiniteMorseJetInstallation G)
    (p : Σ _ : ι, E₂) (hp : p ∈ G.criticalPoints) : E₂ →L[ℝ] E₁ :=
  fderiv ℝ (R.criticalDefiniteNormalMap p hp) 0

theorem hasFDerivAt_criticalDefiniteNormalMap_zero
    (R : ExactFiniteMorseJetInstallation G)
    (p : Σ _ : ι, E₂) (hp : p ∈ G.criticalPoints) :
    HasFDerivAt (R.criticalDefiniteNormalMap p hp)
      (R.criticalDefiniteNormalLinearization p hp) 0 :=
  (R.criticalDefiniteNormalMap_differentiableAt_zero p hp).hasFDerivAt

/-- The actual rescaled normal row.  At nonzero radius this is `a⁻¹` times
the pulled-back normal map; at radius zero it is filled by its derivative. -/
def criticalDefiniteNormalRow
    (R : ExactFiniteMorseJetInstallation G)
    (p : Σ _ : ι, E₂) (hp : p ∈ G.criticalPoints)
    (a theta : ℝ) : E₁ :=
  polarFirstQuotient
    (R.criticalDefiniteNormalMap p hp)
    (R.criticalDefiniteNormalLinearization p hp)
    (fun theta => definiteCircleParam 1 theta) (a, theta)

@[simp] theorem criticalDefiniteNormalRow_zero
    (R : ExactFiniteMorseJetInstallation G)
    (p : Σ _ : ι, E₂) (hp : p ∈ G.criticalPoints) (theta : ℝ) :
    R.criticalDefiniteNormalRow p hp 0 theta =
      R.criticalDefiniteNormalLinearization p hp
        (definiteCircleParam 1 theta) := by
  simp [criticalDefiniteNormalRow, polarFirstQuotient]

theorem criticalDefiniteNormalRow_eq_inv_smul
    (R : ExactFiniteMorseJetInstallation G)
    (p : Σ _ : ι, E₂) (hp : p ∈ G.criticalPoints)
    {a theta : ℝ} (ha : a ≠ 0) :
    R.criticalDefiniteNormalRow p hp a theta =
      a⁻¹ • R.criticalDefiniteNormalMap p hp
        (definiteCircleParam a theta) := by
  rw [criticalDefiniteNormalRow, polarFirstQuotient, ite_eq_right ha]
  change a⁻¹ • R.criticalDefiniteNormalMap p hp
      (a • definiteCircleParam 1 theta) = _
  rw [← definiteCircleParam_eq_smul_unit a theta]

/-- The rescaled actual normal row extends jointly continuously through every
point of the radius-zero angular circle. -/
theorem continuousAt_criticalDefiniteNormalRow_zero
    (R : ExactFiniteMorseJetInstallation G)
    (p : Σ _ : ι, E₂) (hp : p ∈ G.criticalPoints) (theta₀ : ℝ) :
    ContinuousAt (fun q : ℝ × ℝ =>
      R.criticalDefiniteNormalRow p hp q.1 q.2) (0, theta₀) := by
  have hdirection : ContinuousAt
      (fun theta : ℝ => definiteCircleParam 1 theta) theta₀ := by
    apply Continuous.continuousAt
    unfold definiteCircleParam pairToMorseParam
    fun_prop
  simpa [criticalDefiniteNormalRow] using
    (continuousAt_polarFirstQuotient
      (R.criticalDefiniteNormalMap p hp)
      (R.criticalDefiniteNormalLinearization p hp)
      (fun theta : ℝ => definiteCircleParam 1 theta) theta₀
      (R.hasFDerivAt_criticalDefiniteNormalMap_zero p hp)
      (R.criticalDefiniteNormalMap_zero p hp) hdirection)

end ExactFiniteMorseJetInstallation

end Submission
