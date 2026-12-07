import Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations.CovariantLength

open Set Filter Bundle CovariantDerivative
open scoped Topology Manifold ContDiff

set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations

open Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound
  (partialChartField contMDiffOn_partialChartField partialChart_mfderiv_inverse partialChartField_apply)

open Submission.Obl.constant_curvature_sphere

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

variable (φ : PartialDiffeomorph 𝓘(ℝ, ℝ × ℝ) I (ℝ × ℝ) M ∞)

noncomputable def partialChartCoordinates (Y : (x : M) → TangentSpace I x) (x : M) : ℝ × ℝ :=
  mfderiv I 𝓘(ℝ, ℝ × ℝ) φ.symm x (Y x)

set_option backward.isDefEq.respectTransparency false in
theorem contMDiffOn_partialChartCoordinates
    {Y : (x : M) → TangentSpace I x}
    (hY : ContMDiffOn I I.tangent ∞ (fun x => TotalSpace.mk' E x (Y x)) φ.target) :
    ContMDiffOn I 𝓘(ℝ, ℝ × ℝ) ∞ (partialChartCoordinates φ Y) φ.target := by
  have ht := φ.contMDiffOn_invFun.contMDiffOn_tangentMapWithin
    (m := (∞ : WithTop ℕ∞)) (by simp) φ.open_target.uniqueMDiffOn
  have hc := ht.comp hY (fun x hx => hx)
  have hs := (contMDiff_snd_tangentBundle_modelSpace (ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ)).comp_contMDiffOn hc
  apply hs.congr
  intro x hx
  simp only [Function.comp_apply, tangentMapWithin, partialChartCoordinates]
  exact congrArg (fun A : TangentSpace I x →L[ℝ] (ℝ × ℝ) => A (Y x))
    (mfderivWithin_eq_mfderiv (φ.open_target.uniqueMDiffOn x hx)
      ((φ.symm.isLocalDiffeomorphAt _ _ _ hx).mdifferentiableAt (by simp))).symm

lemma partialChartCoordinates_partialChartField {p : ℝ × ℝ}
    (hp : p ∈ φ.source) (v : ℝ × ℝ) :
    partialChartCoordinates φ (partialChartField φ v) (φ p) = v := by
  unfold partialChartCoordinates
  rw [partialChartField_apply φ hp]
  exact DFunLike.congr_fun (partialChart_mfderiv_inverse φ hp) v

lemma partialChart_mfderiv_inverse_apply {p : ℝ × ℝ}
    (hp : p ∈ φ.source) (v : TangentSpace I (φ p)) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) I φ p (mfderiv I 𝓘(ℝ, ℝ × ℝ) φ.symm (φ p) v) = v := by
  have hi := (φ.isLocalDiffeomorphAt _ _ _ hp).isInvertible_mfderiv (by simp)
  obtain ⟨a, rfl⟩ := hi.bijective.2 v
  exact congrArg (mfderiv 𝓘(ℝ, ℝ × ℝ) I φ p)
    (DFunLike.congr_fun (partialChart_mfderiv_inverse φ hp) a)

variable (cov : CovariantDerivative I E (TangentSpace I : M → Type _))

noncomputable def partialChartChristoffel (p : ℝ × ℝ) :
    (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  let L := mfderiv 𝓘(ℝ, ℝ × ℝ) I φ p
  let R := mfderiv I 𝓘(ℝ, ℝ × ℝ) φ.symm (φ p)
  let A := R.comp ((cov (partialChartField φ (1, 0)) (φ p)).comp L)
  let B := R.comp ((cov (partialChartField φ (0, 1)) (φ p)).comp L)
  ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight A +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight B).flip

lemma partialChartChristoffel_apply (p v w : ℝ × ℝ) :
    partialChartChristoffel φ cov p v w =
      mfderiv I 𝓘(ℝ, ℝ × ℝ) φ.symm (φ p) (chartConnectionTerm cov φ p v w) := by
  let R : TangentSpace I (φ p) →L[ℝ] (ℝ × ℝ) :=
    mfderiv I 𝓘(ℝ, ℝ × ℝ) φ.symm (φ p)
  change w.1 • R (cov (partialChartField φ (1, 0)) (φ p)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I φ p v)) +
    w.2 • R (cov (partialChartField φ (0, 1)) (φ p)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I φ p v)) = R _
  simp only [chartConnectionTerm, map_add, map_smul]

lemma partialChartChristoffel_eq_coordinates {p : ℝ × ℝ}
    (hp : p ∈ φ.source) (v w : ℝ × ℝ) :
    partialChartChristoffel φ cov p v w = partialChartCoordinates φ
      (fun x => cov (partialChartField φ w) x (partialChartField φ v x)) (φ p) := by
  rw [partialChartChristoffel_apply]
  let R : TangentSpace I (φ p) →L[ℝ] (ℝ × ℝ) :=
    mfderiv I 𝓘(ℝ, ℝ × ℝ) φ.symm (φ p)
  exact congrArg R ((cov_partialChartField cov φ hp v w).symm.trans
    (congrArg (cov (partialChartField φ w) (φ p)) (partialChartField_apply φ hp v).symm))

lemma partialChartChristoffel_pushforward {p : ℝ × ℝ}
    (hp : p ∈ φ.source) (v w : ℝ × ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) I φ p (partialChartChristoffel φ cov p v w) =
      chartConnectionTerm cov φ p v w := by
  rw [partialChartChristoffel_apply, partialChart_mfderiv_inverse_apply φ hp]

lemma partialChartChristoffel_symm (htor : cov.torsion = 0)
    {p : ℝ × ℝ} (hp : p ∈ φ.source) (v w : ℝ × ℝ) :
    partialChartChristoffel φ cov p v w = partialChartChristoffel φ cov p w v := by
  simp only [partialChartChristoffel_apply]
  exact congrArg (mfderiv I 𝓘(ℝ, ℝ × ℝ) φ.symm (φ p))
    (chartConnectionTerm_symm cov φ htor hp v w)

variable [ContMDiffCovariantDerivative cov ∞]

theorem contDiffOn_partialChartChristoffel :
    ContDiffOn ℝ ∞ (partialChartChristoffel φ cov) φ.source := by
  intro p hp
  apply ContMDiffWithinAt.contDiffWithinAt
  apply ContMDiffAt.contMDiffWithinAt
  apply contMDiffAt_clm_of_apply
  intro v
  apply contMDiffAt_clm_of_apply
  intro w
  have hc := contMDiffOn_partialChartCoordinates φ
    (Submission.Obl.constant_curvature_sphere.contMDiffOn_cov_apply cov φ.open_target
      (contMDiffOn_partialChartField φ v) (contMDiffOn_partialChartField φ w))
  have h := (hc.comp φ.contMDiffOn_toFun (fun _ h => φ.map_source h)).contMDiffAt
    (φ.open_source.mem_nhds hp)
  apply h.congr_of_eventuallyEq
  filter_upwards [φ.open_source.mem_nhds hp] with q hq
  exact partialChartChristoffel_eq_coordinates φ cov hq v w

variable [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

theorem partialChartChristoffel_compatible
    (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible cov)
    {p : ℝ × ℝ} (hp : p ∈ φ.source) (v a b : ℝ × ℝ) :
    fderiv ℝ (diskMetricForm (I := I) RiemannianBundle.g φ) p v a b =
      diskMetricForm (I := I) RiemannianBundle.g φ p (partialChartChristoffel φ cov p v a) b +
      diskMetricForm (I := I) RiemannianBundle.g φ p a (partialChartChristoffel φ cov p v b) := by
  rw [fderiv_diskMetricForm_apply φ hp, fderiv_partialChartGram φ cov hmet hp,
    cov_partialChartField cov φ hp, cov_partialChartField cov φ hp,
    diskMetricForm_apply, diskMetricForm_apply]
  change inner ℝ (chartConnectionTerm cov φ p v a)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I φ p b) +
      inner ℝ (mfderiv 𝓘(ℝ, ℝ × ℝ) I φ p a) (chartConnectionTerm cov φ p v b) =
    inner ℝ (mfderiv 𝓘(ℝ, ℝ × ℝ) I φ p (partialChartChristoffel φ cov p v a))
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I φ p b) +
      inner ℝ (mfderiv 𝓘(ℝ, ℝ × ℝ) I φ p a)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I φ p (partialChartChristoffel φ cov p v b))
  rw [partialChartChristoffel_pushforward φ cov hp, partialChartChristoffel_pushforward φ cov hp]

end Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations


