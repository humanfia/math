-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/UnitCylinderLength.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/LocalDiffeomorphPartial.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/SpatialNeckMetricControl.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/SpatialNeckCurveLength.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/SpatialNeckExitLength.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.UnitCylinderMetric
import Submission.DG.Geometry.Comparison.DistanceHessianLocal
import Submission.DG.Geometry.Exponential.MinimizingGeodesic
import Submission.DG.Geometry.Metric.Pullback.PartialDiffeomorph.OpenSubtype
import Submission.DG.Topology.Manifold.OpenSubtype
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.SpatialNeck
import Submission.DG.Geometry.Metric.Convergence.Metric.UniformEquivalence
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.SpatialNeckTopology

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/UnitCylinderLength.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Manifold MeasureTheory Set
open scoped Manifold ContDiff _root_.Topology ENNReal

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

private local instance cylinderLengthSphereDimension :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace


theorem unitCylinder_axial_speed_le (q : SpatialNeckCylinder)
    (v : TangentSpace SpatialNeckCylinderModel q) :
    |v.2| ≤ Real.sqrt (unitCylinderMetric.inner q v v) := by
  have hround : 0 ≤ (Geometry.roundMetric (E := EuclideanSpace ℝ (Fin 3))
      (n := 2)).inner q.1 v.1 v.1 :=
    Geometry.Riemannian.Exponential.gInner_self_nonneg
      (Geometry.roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)) q.1 v.1
  calc
    |v.2| = Real.sqrt (v.2 ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt (unitCylinderMetric.inner q v v) := by
      apply Real.sqrt_le_sqrt
      change v.2 ^ 2 ≤ (Geometry.roundMetric (E := EuclideanSpace ℝ (Fin 3))
        (n := 2)).inner q.1 v.1 v.1 + v.2 * v.2
      nlinarith

theorem unitCylinder_axial_length_lower {γ : ℝ → SpatialNeckCylinder} {a b : ℝ}
    (hab : a ≤ b) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) SpatialNeckCylinderModel 1 γ (Icc a b)) :
    ENNReal.ofReal |(γ b).2 - (γ a).2| ≤
      metricPathELength (I := SpatialNeckCylinderModel) unitCylinderMetric γ a b := by
  have hc : ContDiffOn ℝ 1 (Prod.snd ∘ γ) (Icc a b) :=
    (contMDiff_snd.comp_contMDiffOn hγ).contDiffOn
  have hlower := enorm_sub_le_lintegral_deriv_of_contDiffOn_Icc hc hab
  rw [← ofReal_norm, Real.norm_eq_abs, ← restrict_Ioo_eq_restrict_Icc] at hlower
  apply hlower.trans
  rw [metricPathELength_eq]
  refine setLIntegral_mono' measurableSet_Ioo fun t ht => ?_
  have hγd := (hγ.contMDiffAt (Icc_mem_nhds ht.1 ht.2)).mdifferentiableAt
    (by norm_num : (1 : WithTop ℕ∞) ≠ 0)
  have hder : deriv (Prod.snd ∘ γ) t =
      (mfderiv 𝓘(ℝ, ℝ) SpatialNeckCylinderModel γ t 1).2 := by
    have hm : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Prod.snd ∘ γ) t 1 =
        (mfderiv 𝓘(ℝ, ℝ) SpatialNeckCylinderModel γ t 1).2 := by
      rw [mfderiv_comp_apply t mdifferentiableAt_snd hγd, mfderiv_snd]
      rfl
    rw [mfderiv_eq_fderiv] at hm
    exact hm
  rw [← ofReal_norm, Real.norm_eq_abs, hder]
  exact ENNReal.ofReal_le_ofReal (unitCylinder_axial_speed_le (γ t) _)

theorem unitCylinder_metricPathELength_restrict_open
    (U : TopologicalSpace.Opens SpatialNeckCylinder) {γ : ℝ → U} {a b : ℝ}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) SpatialNeckCylinderModel 1 γ (Icc a b)) :
    metricPathELength (I := SpatialNeckCylinderModel) (unitCylinderMetric.restrictOpen U) γ a b =
      metricPathELength (I := SpatialNeckCylinderModel) unitCylinderMetric
        ((Subtype.val : U → SpatialNeckCylinder) ∘ γ) a b := by
  rw [metricPathELength_eq, metricPathELength_eq]
  refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  have hγd := (hγ.contMDiffAt (Icc_mem_nhds ht.1 ht.2)).mdifferentiableAt
    (by decide : (1 : WithTop ℕ∞) ≠ 0)
  have hvald := (contMDiff_subtype_val (I := SpatialNeckCylinderModel) (U := U)
    (n := ∞)).mdifferentiableAt (x := γ t) (by decide)
  have hcomp := mfderiv_comp_apply t hvald hγd (1 : ℝ)
  have hid := mfderiv_subtype_val_apply (I := SpatialNeckCylinderModel) U (γ t)
    (mfderiv 𝓘(ℝ, ℝ) SpatialNeckCylinderModel γ t 1)
  have hd := hcomp.trans hid
  have hi := congrArg₂
    (fun V Z : EuclideanSpace ℝ (Fin 2) × ℝ => unitCylinderMetric.inner (γ t).val V Z) hd hd
  have hr := SmoothRiemannianMetric.restrictOpen_inner unitCylinderMetric U (γ t)
    (mfderiv 𝓘(ℝ, ℝ) SpatialNeckCylinderModel γ t 1)
    (mfderiv 𝓘(ℝ, ℝ) SpatialNeckCylinderModel γ t 1)
  exact congrArg (fun z : ℝ => ENNReal.ofReal (Real.sqrt z)) (hr.trans hi.symm)

theorem unitCylinder_axial_length_lower_on_open
    (U : TopologicalSpace.Opens SpatialNeckCylinder) {γ : ℝ → U} {a b : ℝ}
    (hab : a ≤ b) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) SpatialNeckCylinderModel 1 γ (Icc a b)) :
    ENNReal.ofReal |(γ b).val.2 - (γ a).val.2| ≤
      metricPathELength (I := SpatialNeckCylinderModel) (unitCylinderMetric.restrictOpen U)
        γ a b := by
  have hval : ContMDiff SpatialNeckCylinderModel SpatialNeckCylinderModel ∞
      (Subtype.val : U → SpatialNeckCylinder) := contMDiff_subtype_val
  have hcomp := (hval.of_le (by decide : (1 : WithTop ℕ∞) ≤
    (∞ : WithTop ℕ∞))).comp_contMDiffOn hγ
  have hlower := unitCylinder_axial_length_lower hab hcomp
  exact hlower.trans_eq (unitCylinder_metricPathELength_restrict_open U hγ).symm

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/UnitCylinderLength.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/LocalDiffeomorphPartial.lean ======
section


set_option autoImplicit false

noncomputable section

open Filter Manifold Set Topology
open scoped ContDiff Manifold _root_.Topology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H G : Type*} [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [Nonempty M]
  [TopologicalSpace N] [ChartedSpace G N]

def partialDiffeomorphOfInjectiveLocalDiffeomorph (f : M → N)
    (hf : IsLocalDiffeomorph I J ∞ f) (hinj : Function.Injective f) :
    PartialDiffeomorph I J M N ∞ := by
  let hopen := hf.isLocalHomeomorph.isOpenEmbedding_of_injective hinj
  let e := hopen.toOpenPartialHomeomorph f
  refine {
    toPartialEquiv := e.toPartialEquiv
    open_source := e.open_source
    open_target := e.open_target
    contMDiffOn_toFun := hf.contMDiff.contMDiffOn
    contMDiffOn_invFun := ?_ }
  change ContMDiffOn J I ∞ e.symm e.target
  intro y hy
  have hyrange : y ∈ range f := by
    simpa only [e, IsOpenEmbedding.toOpenPartialHomeomorph_target] using hy
  obtain ⟨x, rfl⟩ := hyrange
  obtain ⟨Ψ, hx, hagree⟩ := hf x
  have htarget : f x ∈ Ψ.target := by
    rw [hagree hx]
    exact Ψ.toPartialEquiv.map_source hx
  have heq : (e.symm : N → M) =ᶠ[nhds (f x)] (Ψ.symm : N → M) := by
    filter_upwards [Ψ.open_target.mem_nhds htarget] with q hq
    have hright : f (Ψ.symm q) = q :=
      (hagree (Ψ.toPartialEquiv.map_target hq)).trans (Ψ.toPartialEquiv.right_inv hq)
    have hqrange : q ∈ range f := ⟨Ψ.symm q, hright⟩
    apply hinj
    exact (hopen.toOpenPartialHomeomorph_right_inv f hqrange).trans hright.symm
  have hInv := Ψ.contMDiffOn_invFun.contMDiffAt (Ψ.open_target.mem_nhds htarget)
  exact (hInv.congr_of_eventuallyEq heq).contMDiffWithinAt


@[simp] theorem partialDiffeomorphOfInjectiveLocalDiffeomorph_apply (f : M → N)
    (hf : IsLocalDiffeomorph I J ∞ f) (hinj : Function.Injective f) (x : M) :
    partialDiffeomorphOfInjectiveLocalDiffeomorph f hf hinj x = f x := rfl


@[simp] theorem partialDiffeomorphOfInjectiveLocalDiffeomorph_source (f : M → N)
    (hf : IsLocalDiffeomorph I J ∞ f) (hinj : Function.Injective f) :
    (partialDiffeomorphOfInjectiveLocalDiffeomorph f hf hinj).source = univ := rfl


@[simp] theorem partialDiffeomorphOfInjectiveLocalDiffeomorph_target (f : M → N)
    (hf : IsLocalDiffeomorph I J ∞ f) (hinj : Function.Injective f) :
    (partialDiffeomorphOfInjectiveLocalDiffeomorph f hf hinj).target = range f := by
  exact (hf.isLocalHomeomorph.isOpenEmbedding_of_injective hinj).toOpenPartialHomeomorph_target f

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/LocalDiffeomorphPartial.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/SpatialNeckMetricControl.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open Bundle Manifold Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff _root_.Topology

def spatialNeckControlEpsilon : ℝ := (100 * (1 + Real.pi))⁻¹

theorem spatialNeckControlEpsilon_pos : 0 < spatialNeckControlEpsilon := by
  dsimp only [spatialNeckControlEpsilon]
  positivity


theorem spatialNeckControlEpsilon_inverse_gap {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (hsmall : epsilon ≤ spatialNeckControlEpsilon) :
    5 * Real.pi + 12 * Real.pi < epsilon⁻¹ := by
  have hden : 0 < 100 * (1 + Real.pi) := by positivity
  have hprod : epsilon * (100 * (1 + Real.pi)) ≤ 1 := by
    apply (le_div_iff₀ hden).mp
    simpa only [spatialNeckControlEpsilon, inv_eq_one_div] using hsmall
  rw [inv_eq_one_div]
  apply (lt_div_iff₀ hepsilon).mpr
  nlinarith [mul_pos hepsilon Real.pi_pos]

private theorem spatialNeckControlEpsilon_le : spatialNeckControlEpsilon ≤ 23 / 144 := by
  have hden : 0 < 100 * (1 + Real.pi) := by positivity
  rw [spatialNeckControlEpsilon, inv_eq_one_div, div_le_iff₀ hden]
  nlinarith [Real.pi_pos]

universe u uE uH

private local instance spatialNeckControlSphereDimension :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type u} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [SigmaCompactSpace N]

private local instance spatialNeckControlC1 : IsManifold I 1 N :=
  IsManifold.of_le (I := I) (M := N) (n := ∞) (by decide)

theorem SpatialNeckWitness.normalized_inner_bilipschitz
    {h : SmoothRiemannianMetric I N} {yStar : SpatialNeckSphere}
    {p : N} {epsilon : ℝ} (W : SpatialNeckWitness h yStar p epsilon)
    (hsmall : epsilon ≤ spatialNeckControlEpsilon)
    (x : spatialNeckBuffer epsilon) (hx : x ∈ spatialNeckClosedCore epsilon)
    (v : TangentSpace SpatialNeckCylinderModel x) :
    let gRef := unitCylinderMetric.restrictOpen (spatialNeckBuffer epsilon)
    (11 / 12 : ℝ) ^ 2 * gRef.inner x v v ≤
        ((spatialNeckScale h p) ^ 2)⁻¹ * h.inner (W.embedding x)
          (mfderiv SpatialNeckCylinderModel I W.embedding x v)
          (mfderiv SpatialNeckCylinderModel I W.embedding x v) ∧
      ((spatialNeckScale h p) ^ 2)⁻¹ * h.inner (W.embedding x)
          (mfderiv SpatialNeckCylinderModel I W.embedding x v)
          (mfderiv SpatialNeckCylinderModel I W.embedding x v) ≤
        (13 / 12 : ℝ) ^ 2 * gRef.inner x v v := by
  let gRef := unitCylinderMetric.restrictOpen (spatialNeckBuffer epsilon)
  have href : 0 ≤ gRef.inner x v v := by
    by_cases hv : v = 0
    · simp [hv]
    · exact (gRef.pos x v hv).le
  have hnorm : metricDerivNorm (I := SpatialNeckCylinderModel) 0
      W.normalizedMetric gRef gRef x ≤ 23 / 144 :=
    (W.metricDerivNorm_lt 0 (Nat.zero_le _) x hx).le.trans
      (hsmall.trans spatialNeckControlEpsilon_le)
  have herror := metricDifference_abs_le W.normalizedMetric gRef gRef x v v
  rw [mul_assoc, ← sq, Real.sq_sqrt href] at herror
  have hbound := herror.trans (mul_le_mul_of_nonneg_right hnorm href)
  obtain ⟨hlower, hupper⟩ := abs_le.mp hbound
  rw [W.normalized_inner] at hlower hupper
  change (11 / 12 : ℝ) ^ 2 * gRef.inner x v v ≤ _ ∧
    _ ≤ (13 / 12 : ℝ) ^ 2 * gRef.inner x v v
  constructor <;> nlinarith

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/SpatialNeckMetricControl.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/SpatialNeckCurveLength.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Manifold MeasureTheory Set
open scoped Manifold ContDiff _root_.Topology ENNReal

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

private local instance neckLengthSphereDimension :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [SigmaCompactSpace N]

private local instance neckLengthC1 : IsManifold I 1 N :=
  IsManifold.of_le (n := ∞) (by decide)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

namespace SpatialNeckWitness

variable {h : SmoothRiemannianMetric I N} {yStar : SpatialNeckSphere}
  {p : N} {epsilon : ℝ} (W : SpatialNeckWitness h yStar p epsilon)

private theorem neck_speed_bilipschitz (hsmall : epsilon ≤ spatialNeckControlEpsilon)
    (x : spatialNeckBuffer epsilon) (hx : x ∈ spatialNeckClosedCore epsilon)
    (v : TangentSpace SpatialNeckCylinderModel x) :
    let gRef := unitCylinderMetric.restrictOpen (spatialNeckBuffer epsilon)
    (11 / 12 * spatialNeckScale h p) * Real.sqrt (gRef.inner x v v) ≤
        Real.sqrt (h.inner (W.embedding x)
          (mfderiv SpatialNeckCylinderModel I W.embedding x v)
          (mfderiv SpatialNeckCylinderModel I W.embedding x v)) ∧
      Real.sqrt (h.inner (W.embedding x)
          (mfderiv SpatialNeckCylinderModel I W.embedding x v)
          (mfderiv SpatialNeckCylinderModel I W.embedding x v)) ≤
        (13 / 12 * spatialNeckScale h p) * Real.sqrt (gRef.inner x v v) := by
  let a := spatialNeckScale h p
  let q := (unitCylinderMetric.restrictOpen (spatialNeckBuffer epsilon)).inner x v v
  let Q := h.inner (W.embedding x)
    (mfderiv SpatialNeckCylinderModel I W.embedding x v)
    (mfderiv SpatialNeckCylinderModel I W.embedding x v)
  have ha : 0 < a := spatialNeckScale_pos h p W.scalar_pos
  have ha2 : 0 < a ^ 2 := sq_pos_of_pos ha
  have hi := W.normalized_inner_bilipschitz hsmall x hx v
  change (11 / 12 : ℝ) ^ 2 * q ≤ (a ^ 2)⁻¹ * Q ∧
    (a ^ 2)⁻¹ * Q ≤ (13 / 12 : ℝ) ^ 2 * q at hi
  have hlower : (11 / 12 * a) ^ 2 * q ≤ Q := by
    calc
      _ = a ^ 2 * ((11 / 12 : ℝ) ^ 2 * q) := by ring
      _ ≤ a ^ 2 * ((a ^ 2)⁻¹ * Q) := mul_le_mul_of_nonneg_left hi.1 ha2.le
      _ = Q := by rw [← mul_assoc, mul_inv_cancel₀ ha2.ne', one_mul]
  have hupper : Q ≤ (13 / 12 * a) ^ 2 * q := by
    calc
      Q = a ^ 2 * ((a ^ 2)⁻¹ * Q) := by
        rw [← mul_assoc, mul_inv_cancel₀ ha2.ne', one_mul]
      _ ≤ a ^ 2 * ((13 / 12 : ℝ) ^ 2 * q) := mul_le_mul_of_nonneg_left hi.2 ha2.le
      _ = _ := by ring
  change (11 / 12 * a) * Real.sqrt q ≤ Real.sqrt Q ∧
    Real.sqrt Q ≤ (13 / 12 * a) * Real.sqrt q
  constructor
  · calc
      _ = Real.sqrt ((11 / 12 * a) ^ 2 * q) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
      _ ≤ _ := Real.sqrt_le_sqrt hlower
  · calc
      _ ≤ Real.sqrt ((13 / 12 * a) ^ 2 * q) := Real.sqrt_le_sqrt hupper
      _ = _ := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

theorem pathELength_bilipschitz (hsmall : epsilon ≤ spatialNeckControlEpsilon)
    {γ : ℝ → spatialNeckBuffer epsilon} {a b : ℝ}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) SpatialNeckCylinderModel 1 γ (Icc a b))
    (hcore : ∀ t ∈ Icc a b, γ t ∈ spatialNeckClosedCore epsilon) :
    let gRef := unitCylinderMetric.restrictOpen (spatialNeckBuffer epsilon)
    ENNReal.ofReal (11 / 12 * spatialNeckScale h p) *
        metricPathELength (I := SpatialNeckCylinderModel) gRef γ a b ≤
      metricPathELength (I := I) h ((W.embedding : spatialNeckBuffer epsilon → N) ∘ γ) a b ∧
      metricPathELength (I := I) h ((W.embedding : spatialNeckBuffer epsilon → N) ∘ γ) a b ≤
        ENNReal.ofReal (13 / 12 * spatialNeckScale h p) *
          metricPathELength (I := SpatialNeckCylinderModel) gRef γ a b := by
  have hscale := spatialNeckScale_pos h p W.scalar_pos
  have hspeed (t : ℝ) (ht : t ∈ Ioo a b) :=
    W.neck_speed_bilipschitz hsmall (γ t) (hcore t ⟨ht.1.le, ht.2.le⟩)
      (mfderiv 𝓘(ℝ, ℝ) SpatialNeckCylinderModel γ t 1)
  have hder (t : ℝ) (ht : t ∈ Ioo a b) :
      mfderiv 𝓘(ℝ, ℝ) I ((W.embedding : spatialNeckBuffer epsilon → N) ∘ γ) t 1 =
        mfderiv SpatialNeckCylinderModel I W.embedding (γ t)
          (mfderiv 𝓘(ℝ, ℝ) SpatialNeckCylinderModel γ t 1) := by
    have hγd := (hγ.contMDiffAt (Icc_mem_nhds ht.1 ht.2)).mdifferentiableAt
      (by norm_num : (1 : WithTop ℕ∞) ≠ 0)
    exact mfderiv_comp_apply t
      (W.smooth_embedding.contMDiff.mdifferentiable (by simp) (γ t)) hγd 1
  constructor
  · rw [metricPathELength_eq, metricPathELength_eq, ← lintegral_const_mul' _ _
      ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_Ioo fun t ht => ?_
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 11 / 12 * spatialNeckScale h p), hder t ht]
    exact ENNReal.ofReal_le_ofReal (hspeed t ht).1
  · rw [metricPathELength_eq, metricPathELength_eq, ← lintegral_const_mul' _ _
      ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_Ioo fun t ht => ?_
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 13 / 12 * spatialNeckScale h p), hder t ht]
    exact ENNReal.ofReal_le_ofReal (hspeed t ht).2

theorem axial_displacement_le_pathELength (hsmall : epsilon ≤ spatialNeckControlEpsilon)
    {γ : ℝ → spatialNeckBuffer epsilon} {a b : ℝ} (hab : a ≤ b)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) SpatialNeckCylinderModel 1 γ (Icc a b))
    (hcore : ∀ t ∈ Icc a b, γ t ∈ spatialNeckClosedCore epsilon) :
    ENNReal.ofReal (11 / 12 * spatialNeckScale h p * |(γ b).val.2 - (γ a).val.2|) ≤
      metricPathELength (I := I) h ((W.embedding : spatialNeckBuffer epsilon → N) ∘ γ) a b := by
  have hscale := spatialNeckScale_pos h p W.scalar_pos
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 11 / 12 * spatialNeckScale h p)]
  exact (mul_le_mul_of_nonneg_left
    (unitCylinder_axial_length_lower_on_open (spatialNeckBuffer epsilon) hab hγ)
    (zero_le : 0 ≤ ENNReal.ofReal (11 / 12 * spatialNeckScale h p))).trans
      (W.pathELength_bilipschitz hsmall hγ hcore).1

end SpatialNeckWitness

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/SpatialNeckCurveLength.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/SpatialNeckExitLength.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold MeasureTheory Set Topology
open scoped Manifold ContDiff _root_.Topology ENNReal

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

private theorem exists_first_exit_of_leaves
    {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsClosed K)
    {γ : ℝ → X} (hγ : ContinuousOn γ (Icc 0 1))
    (h0 : γ 0 ∈ interior K) (hleave : ∃ u ∈ Icc (0 : ℝ) 1, γ u ∉ K) :
    ∃ t : ℝ, t ∈ Ioc 0 1 ∧ (∀ s ∈ Icc 0 t, γ s ∈ K) ∧ γ t ∈ frontier K := by
  let T := Icc (0 : ℝ) 1
  let _ : CompactSpace T := isCompact_iff_compactSpace.mp isCompact_Icc
  let γT : T → X := fun t => γ t
  let B : Set T := γT ⁻¹' (interior K)ᶜ
  have hγT : Continuous γT := hγ.domRestrict
  have hBclosed : IsClosed B := isOpen_interior.isClosed_compl.preimage hγT
  obtain ⟨u, hu, huleave⟩ := hleave
  have hBne : B.Nonempty := ⟨⟨u, hu⟩, fun h => huleave (interior_subset h)⟩
  obtain ⟨t, htB, htmin⟩ :=
    hBclosed.isCompact.exists_isMinOn hBne continuous_subtype_val.continuousOn
  have htNot : γ (t : ℝ) ∉ interior K := htB
  have htne : (t : ℝ) ≠ 0 := by
    intro ht
    apply htNot
    simpa only [ht] using h0
  have htpos : (0 : ℝ) < t := lt_of_le_of_ne t.property.1 (Ne.symm htne)
  have hbefore : ∀ s ∈ Ico (0 : ℝ) t, γ s ∈ interior K := by
    intro s hs
    by_contra hsNot
    let sT : T := ⟨s, hs.1, hs.2.le.trans t.property.2⟩
    have hsB : sT ∈ B := hsNot
    exact (not_le_of_gt hs.2) (htmin hsB)
  have htClosure : (t : ℝ) ∈ closure (Ico (0 : ℝ) t) := by
    rw [closure_Ico (Ne.symm htne)]
    exact ⟨htpos.le, le_rfl⟩
  have hcont : ContinuousWithinAt γ (Ico (0 : ℝ) t) t :=
    (hγ t t.property).mono (fun s hs => ⟨hs.1, hs.2.le.trans t.property.2⟩)
  have htK : γ t ∈ K := by
    have hclosure := hcont.mem_closure htClosure
      (fun s hs => interior_subset (hbefore s hs))
    simpa only [hK.closure_eq] using hclosure
  refine ⟨t, ⟨htpos, t.property.2⟩, ?_, ?_⟩
  · intro s hs
    by_cases hst : s = t
    · simpa only [hst] using htK
    · exact interior_subset (hbefore s ⟨hs.1, lt_of_le_of_ne hs.2 hst⟩)
  · rw [frontier, hK.closure_eq]
    exact ⟨htK, htNot⟩

private local instance neckExitSphereDimension :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [SigmaCompactSpace N]

private local instance neckExitC1 : IsManifold I 1 N :=
  IsManifold.of_le (n := ∞) (by decide)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

namespace SpatialNeckWitness

variable {h : SmoothRiemannianMetric I N} {yStar : SpatialNeckSphere}
  {p : N} {epsilon : ℝ} (W : SpatialNeckWitness h yStar p epsilon)

theorem length_gt_of_leaves_core (hsmall : epsilon ≤ spatialNeckControlEpsilon)
    (x0 : spatialNeckBuffer epsilon) (hx0 : |x0.val.2| ≤ 5 * Real.pi)
    {γ : ℝ → N} (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc 0 1))
    (hstart : γ 0 = W.embedding x0)
    (hleave : ∃ u ∈ Icc (0 : ℝ) 1, γ u ∉ W.core) :
    ENNReal.ofReal (11 * Real.pi * spatialNeckScale h p) <
      metricPathELength (I := I) h γ 0 1 := by
  let _ : Nonempty (spatialNeckBuffer epsilon) := ⟨x0⟩
  have hdim : Module.finrank ℝ ((EuclideanSpace ℝ (Fin 2)) × ℝ) =
      Module.finrank ℝ E := by simpa [Module.finrank_prod] using W.dimension_three.symm
  have hlocal : IsLocalDiffeomorph SpatialNeckCylinderModel I ∞ W.embedding := fun x =>
    immersionAt_isLocalDiffeomorphAt_of_finrank_eq hdim
      (W.smooth_embedding.isImmersion.isImmersionAt x)
  let F := partialDiffeomorphOfInjectiveLocalDiffeomorph W.embedding hlocal
    W.smooth_embedding.isEmbedding.injective
  have hFsource : F.source = univ := partialDiffeomorphOfInjectiveLocalDiffeomorph_source _ _ _
  have hFtarget : F.target = W.image :=
    partialDiffeomorphOfInjectiveLocalDiffeomorph_target _ _ _
  have hleft (x : spatialNeckBuffer epsilon) : F.symm (W.embedding x) = x := by
    change F.symm (F x) = x
    exact F.toPartialEquiv.left_inv (by rw [hFsource]; trivial)
  have hKc : IsCompact W.core :=
    (spatialNeckClosedCore_isCompact epsilon).image W.embedding.continuous
  have hKtarget : W.core ⊆ F.target := by
    rw [hFtarget]
    rintro z ⟨x, _hx, rfl⟩
    exact ⟨x, rfl⟩
  let V : Set (spatialNeckBuffer epsilon) :=
    {x | -epsilon⁻¹ < x.val.2 ∧ x.val.2 < epsilon⁻¹}
  have hVopen : IsOpen V :=
    (isOpen_lt continuous_const (continuous_snd.comp continuous_subtype_val)).inter
      (isOpen_lt (continuous_snd.comp continuous_subtype_val) continuous_const)
  have hVcore : V ⊆ spatialNeckClosedCore epsilon := fun _ hx => ⟨hx.1.le, hx.2.le⟩
  have hVint : W.embedding '' V ⊆ interior W.core :=
    interior_maximal (image_mono hVcore) (W.embedding_isOpenEmbedding.isOpenMap V hVopen)
  have hgap := spatialNeckControlEpsilon_inverse_gap W.epsilon_pos hsmall
  have hx0V : x0 ∈ V := by
    have hx := abs_le.mp hx0
    change -epsilon⁻¹ < x0.val.2 ∧ x0.val.2 < epsilon⁻¹
    constructor <;> linarith [Real.pi_pos]
  have h0 : γ 0 ∈ interior W.core := by
    rw [hstart]
    exact hVint ⟨x0, hx0V, rfl⟩
  obtain ⟨t, ht, hstay, hfront⟩ :=
    exists_first_exit_of_leaves hKc.isClosed hγ.continuousOn h0 hleave
  have hfrontNot : γ t ∉ interior W.core := hfront.2
  let β : ℝ → spatialNeckBuffer epsilon := (F.symm : N → spatialNeckBuffer epsilon) ∘ γ
  have hβcore : ∀ s ∈ Icc (0 : ℝ) t, β s ∈ spatialNeckClosedCore epsilon := by
    intro s hs
    obtain ⟨x, hx, hxeq⟩ := hstay s hs
    change F.symm (γ s) ∈ spatialNeckClosedCore epsilon
    rw [← hxeq, hleft]
    exact hx
  have hβ : ContMDiffOn 𝓘(ℝ, ℝ) SpatialNeckCylinderModel 1 β (Icc 0 t) :=
    (F.contMDiffOn_invFun.of_le (by simp)).comp
      (hγ.mono (Icc_subset_Icc le_rfl ht.2)) (fun s hs => hKtarget (hstay s hs))
  have hβ0 : β 0 = x0 := by
    change F.symm (γ 0) = x0
    rw [hstart, hleft]
  have hright (s : ℝ) (hs : s ∈ Icc (0 : ℝ) t) : W.embedding (β s) = γ s :=
    F.toPartialEquiv.right_inv (hKtarget (hstay s hs))
  have hβtNot : β t ∉ V := by
    intro htV
    apply hfrontNot
    exact hVint ⟨β t, htV, hright t ⟨ht.1.le, le_rfl⟩⟩
  have habsExit : |(β t).val.2| = epsilon⁻¹ := by
    have hbounds := hβcore t ⟨ht.1.le, le_rfl⟩
    apply le_antisymm (abs_le.mpr hbounds)
    apply le_of_not_gt
    intro habs
    exact hβtNot (abs_lt.mp habs)
  have hdelta : 12 * Real.pi < |(β t).val.2 - x0.val.2| := by
    have hvar := abs_sub_abs_le_abs_sub (β t).val.2 x0.val.2
    rw [habsExit] at hvar
    linarith
  have hlengthEq : metricPathELength (I := I) h
      ((W.embedding : spatialNeckBuffer epsilon → N) ∘ β) 0 t =
      metricPathELength (I := I) h γ 0 t := by
    let _ : RiemannianBundle (fun z : N => TangentSpace I z) := ⟨h.toRiemannianMetric⟩
    change Manifold.pathELength I _ 0 t = Manifold.pathELength I _ 0 t
    exact Manifold.pathELength_congr hright
  have hlower := W.axial_displacement_le_pathELength hsmall ht.1.le hβ hβcore
  rw [hlengthEq, hβ0] at hlower
  have hscale := spatialNeckScale_pos h p W.scalar_pos
  have hstrict : 11 * Real.pi * spatialNeckScale h p <
      11 / 12 * spatialNeckScale h p * |(β t).val.2 - x0.val.2| := by
    have hmul := mul_lt_mul_of_pos_left hdelta
      (by positivity : 0 < 11 / 12 * spatialNeckScale h p)
    nlinarith
  have hENN := (ENNReal.ofReal_lt_ofReal_iff (lt_trans (by positivity) hstrict)).mpr hstrict
  exact (hENN.trans_le hlower).trans_le (metricPathELength_mono h γ le_rfl ht.2)

theorem short_curve_stays_core (hsmall : epsilon ≤ spatialNeckControlEpsilon)
    (x0 : spatialNeckBuffer epsilon) (hx0 : |x0.val.2| ≤ 5 * Real.pi)
    {γ : ℝ → N} (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc 0 1))
    (hstart : γ 0 = W.embedding x0)
    (hlen : metricPathELength (I := I) h γ 0 1 ≤
      ENNReal.ofReal (11 * Real.pi * spatialNeckScale h p)) :
    ∀ u ∈ Icc (0 : ℝ) 1, γ u ∈ W.core := by
  intro u hu
  by_contra hnot
  exact not_lt_of_ge hlen
    (W.length_gt_of_leaves_core hsmall x0 hx0 hγ hstart ⟨u, hu, hnot⟩)

end SpatialNeckWitness

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/SpatialNeckExitLength.lean ======
