import Submission.KlainCenteredBodies
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.Normed.Lp.PiLp

open LeanEval.ConvexGeometry
open scoped ENNReal RealInnerProductSpace

namespace Submission

noncomputable section

structure CenteredSublinearSupport (n : ℕ) where
  toFun : StrongDual ℝ (E n) → ℝ
  neg' : ∀ functional, toFun (-functional) = toFun functional
  add_le' : ∀ first second,
    toFun (first + second) ≤ toFun first + toFun second
  smul_nonnegative' : ∀ (scalar : ℝ), 0 ≤ scalar → ∀ functional,
    toFun (scalar • functional) = scalar * toFun functional
  bound : ℝ
  bound_nonnegative : 0 ≤ bound
  le_bound_mul_norm : ∀ functional,
    toFun functional ≤ bound * ‖functional‖

namespace CenteredSublinearSupport

instance {n : ℕ} : CoeFun (CenteredSublinearSupport n)
    (fun _ => StrongDual ℝ (E n) → ℝ) :=
  ⟨CenteredSublinearSupport.toFun⟩

theorem map_zero {n : ℕ} (support : CenteredSublinearSupport n) :
    support 0 = 0 := by
  have hhomogeneous := support.smul_nonnegative' 2 (by positivity) (0 : StrongDual ℝ (E n))
  simp only [smul_zero] at hhomogeneous
  linarith

theorem nonnegative {n : ℕ} (support : CenteredSublinearSupport n)
    (functional : StrongDual ℝ (E n)) :
    0 ≤ support functional := by
  have hadd := support.add_le' functional (-functional)
  rw [add_neg_cancel, support.map_zero, support.neg'] at hadd
  linarith

def carrier {n : ℕ} (support : CenteredSublinearSupport n) : Set (E n) :=
  {point | ∀ functional : StrongDual ℝ (E n),
    functional point ≤ support functional}

theorem carrier_nonempty {n : ℕ} (support : CenteredSublinearSupport n) :
    support.carrier.Nonempty := by
  refine ⟨0, ?_⟩
  intro functional
  rw [functional.map_zero]
  exact support.nonnegative functional

theorem carrier_convex {n : ℕ} (support : CenteredSublinearSupport n) :
    Convex ℝ support.carrier := by
  apply convex_iff_forall_pos.mpr
  intro first hfirst second hsecond firstWeight secondWeight
    hfirstWeight hsecondWeight hweights functional
  rw [map_add, map_smul, map_smul]
  calc
    firstWeight * functional first + secondWeight * functional second ≤
        firstWeight * support functional + secondWeight * support functional := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left (hfirst functional) hfirstWeight.le)
        (mul_le_mul_of_nonneg_left (hsecond functional) hsecondWeight.le)
    _ = support functional := by rw [← add_mul, hweights, one_mul]

theorem carrier_closed {n : ℕ} (support : CenteredSublinearSupport n) :
    IsClosed support.carrier := by
  change IsClosed {point : E n | ∀ functional : StrongDual ℝ (E n),
    functional point ≤ support functional}
  rw [show {point : E n | ∀ functional : StrongDual ℝ (E n),
      functional point ≤ support functional} =
      ⋂ functional : StrongDual ℝ (E n),
        {point : E n | functional point ≤ support functional} by
    ext point
    simp]
  apply isClosed_iInter
  intro functional
  exact isClosed_le functional.continuous continuous_const

theorem mem_carrier_norm_le {n : ℕ} (support : CenteredSublinearSupport n)
    {point : E n} (hpoint : point ∈ support.carrier) :
    ‖point‖ ≤ support.bound := by
  have hsupport := hpoint (InnerProductSpace.toDual ℝ (E n) point)
  have hbound := support.le_bound_mul_norm
    (InnerProductSpace.toDual ℝ (E n) point)
  have hnormDual : ‖InnerProductSpace.toDual ℝ (E n) point‖ = ‖point‖ :=
    (InnerProductSpace.toDual ℝ (E n)).norm_map point
  have hsquare : ‖point‖ ^ 2 ≤ support.bound * ‖point‖ := by
    rw [InnerProductSpace.toDual_apply_apply,
      real_inner_self_eq_norm_sq] at hsupport
    rw [hnormDual] at hbound
    exact hsupport.trans hbound
  nlinarith [norm_nonneg point, support.bound_nonnegative]

theorem carrier_bounded {n : ℕ} (support : CenteredSublinearSupport n) :
    Bornology.IsBounded support.carrier := by
  apply Metric.isBounded_iff.mpr
  refine ⟨2 * support.bound, ?_⟩
  intro first hfirst second hsecond
  rw [dist_eq_norm]
  calc
    ‖first - second‖ ≤ ‖first‖ + ‖second‖ := norm_sub_le first second
    _ ≤ support.bound + support.bound := add_le_add
      (support.mem_carrier_norm_le hfirst)
      (support.mem_carrier_norm_le hsecond)
    _ = 2 * support.bound := by ring

theorem carrier_compact {n : ℕ} (support : CenteredSublinearSupport n) :
    IsCompact support.carrier :=
  Metric.isCompact_of_isClosed_isBounded support.carrier_closed support.carrier_bounded

noncomputable def body {n : ℕ} (support : CenteredSublinearSupport n) :
    ConvexBody (E n) where
  carrier := support.carrier
  convex' := support.carrier_convex
  isCompact' := support.carrier_compact
  nonempty' := support.carrier_nonempty

@[simp] theorem coe_body {n : ℕ} (support : CenteredSublinearSupport n) :
    (support.body : Set (E n)) = support.carrier :=
  rfl

theorem exists_linear_extension_saturating {n : ℕ}
    (support : CenteredSublinearSupport n)
    (functional : StrongDual ℝ (E n)) (hfunctional : functional ≠ 0) :
    ∃ extension : StrongDual ℝ (E n) →ₗ[ℝ] ℝ,
      extension functional = support functional ∧
        ∀ other : StrongDual ℝ (E n), extension other ≤ support other := by
  let partialMap : StrongDual ℝ (E n) →ₗ.[ℝ] ℝ :=
    LinearPMap.mkSpanSingleton (σ := RingHom.id ℝ)
      functional (support functional) hfunctional
  have hpartial : ∀ point : partialMap.domain,
      partialMap point ≤ support point := by
    intro point
    have hdomain : point.1 ∈ ℝ ∙ functional := by
      simpa only [partialMap, LinearPMap.domain_mkSpanSingleton] using point.2
    obtain ⟨scalar, hscalar⟩ := Submodule.mem_span_singleton.mp hdomain
    have hpoint : point.1 = scalar • functional := hscalar.symm
    have hscalarMem : scalar • functional ∈ partialMap.domain := by
      rw [← hpoint]
      exact point.2
    have hpointEq : point = ⟨scalar • functional, hscalarMem⟩ :=
      Subtype.ext hpoint
    have hpartialValue : partialMap point = scalar * support functional := by
      rw [hpointEq]
      have hfunctionalMem : functional ∈ partialMap.domain := by
        simpa only [partialMap, LinearPMap.domain_mkSpanSingleton] using
          Submodule.mem_span_singleton_self functional
      let base : partialMap.domain := ⟨functional, hfunctionalMem⟩
      have hscaled : (⟨scalar • functional, hscalarMem⟩ : partialMap.domain) =
          scalar • base := rfl
      rw [hscaled, LinearPMap.map_smul]
      change scalar * partialMap base = scalar * support functional
      congr 1
      simpa only [partialMap, base] using
        LinearPMap.mkSpanSingleton_apply ℝ ℝ hfunctional (support functional)
    rw [hpartialValue, hpoint]
    rcases le_total 0 scalar with hscalarNonnegative | hscalarNonpositive
    · rw [support.smul_nonnegative' scalar hscalarNonnegative]
    · have hnegativeNonnegative : 0 ≤ -scalar := neg_nonneg.mpr hscalarNonpositive
      rw [show scalar • functional = (-scalar) • (-functional) by
        simp only [smul_neg, neg_smul, neg_neg]]
      rw [support.smul_nonnegative' (-scalar) hnegativeNonnegative,
        support.neg']
      exact mul_le_mul_of_nonneg_right (le_neg_self_iff.mpr hscalarNonpositive)
        (support.nonnegative functional)
  obtain ⟨extension, hextension, hle⟩ := exists_extension_of_le_sublinear
    partialMap support.toFun
    (fun scalar hscalar functional =>
      support.smul_nonnegative' scalar hscalar.le functional)
    support.add_le' hpartial
  refine ⟨extension, ?_, hle⟩
  have hmem : functional ∈ partialMap.domain := by
    rw [show functional = (1 : ℝ) • functional by simp]
    exact Submodule.smul_mem _ 1 (Submodule.mem_span_singleton_self functional)
  calc
    extension functional = partialMap ⟨functional, hmem⟩ :=
      hextension ⟨functional, hmem⟩
    _ = support functional := by
      exact LinearPMap.mkSpanSingleton_apply ℝ ℝ hfunctional (support functional)

theorem exists_saturating_point {n : ℕ}
    (support : CenteredSublinearSupport n)
    (functional : StrongDual ℝ (E n)) :
    ∃ point ∈ support.carrier, functional point = support functional := by
  by_cases hfunctional : functional = 0
  · subst functional
    refine ⟨0, ?_, ?_⟩
    · intro other
      rw [other.map_zero]
      exact support.nonnegative other
    · change 0 = support 0
      exact support.map_zero.symm
  · obtain ⟨extension, hextension, hle⟩ :=
      support.exists_linear_extension_saturating functional hfunctional
    let pulledBack : E n →ₗ[ℝ] ℝ :=
      extension.comp (InnerProductSpace.toDual ℝ (E n)).toLinearMap
    let continuousPulledBack : StrongDual ℝ (E n) :=
      ⟨pulledBack, pulledBack.continuous_of_finiteDimensional⟩
    let point : E n :=
      (InnerProductSpace.toDual ℝ (E n)).symm continuousPulledBack
    have hevaluation : ∀ other : StrongDual ℝ (E n),
        other point = extension other := by
      intro other
      let preimage := (InnerProductSpace.toDual ℝ (E n)).symm other
      calc
        other point = ⟪preimage, point⟫ := by
          simpa only [preimage] using
            (InnerProductSpace.toDual_symm_apply
              (x := point) (y := other)).symm
        _ = ⟪point, preimage⟫ := real_inner_comm _ _
        _ = continuousPulledBack preimage := by
          rw [← InnerProductSpace.toDual_apply_apply]
          simp only [point, LinearIsometryEquiv.apply_symm_apply]
        _ = extension other := by
          change extension ((InnerProductSpace.toDual ℝ (E n)) preimage) =
            extension other
          dsimp only [preimage]
          rw [LinearIsometryEquiv.apply_symm_apply]
    refine ⟨point, ?_, ?_⟩
    · intro other
      rw [hevaluation]
      exact hle other
    · rw [hevaluation, hextension]

theorem dualSupport_body {n : ℕ} (support : CenteredSublinearSupport n)
    (functional : StrongDual ℝ (E n)) :
    convexBodyDualSupport support.body functional = support functional := by
  apply le_antisymm
  · have hpoint : convexBodySupportPoint support.body functional ∈ support.carrier := by
      change convexBodySupportPoint support.body functional ∈
        (support.body : Set (E n))
      exact convexBodySupportPoint_mem support.body functional
    exact hpoint functional
  · obtain ⟨point, hpoint, heq⟩ := support.exists_saturating_point functional
    rw [← heq]
    exact le_convexBodyDualSupport support.body functional hpoint

theorem negBody_body {n : ℕ} (support : CenteredSublinearSupport n) :
    negBody support.body = support.body := by
  apply convexBody_eq_of_dualSupport_eq
  intro functional
  rw [convexBodyDualSupport_negBody, support.dualSupport_body,
    support.dualSupport_body, support.neg']

noncomputable def normPullback {n : ℕ} {F : Type*}
    [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    (evaluation : StrongDual ℝ (E n) →L[ℝ] F) :
    CenteredSublinearSupport n where
  toFun functional := ‖evaluation functional‖
  neg' functional := by simp
  add_le' first second := by
    rw [map_add]
    exact norm_add_le _ _
  smul_nonnegative' scalar hscalar functional := by
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hscalar]
  bound := ‖evaluation‖
  bound_nonnegative := norm_nonneg evaluation
  le_bound_mul_norm := evaluation.le_opNorm

@[simp] theorem normPullback_apply {n : ℕ} {F : Type*}
    [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    (evaluation : StrongDual ℝ (E n) →L[ℝ] F)
    (functional : StrongDual ℝ (E n)) :
    normPullback evaluation functional = ‖evaluation functional‖ :=
  rfl

theorem dualSupport_normPullback_body {n : ℕ} {F : Type*}
    [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    (evaluation : StrongDual ℝ (E n) →L[ℝ] F)
    (functional : StrongDual ℝ (E n)) :
    convexBodyDualSupport (normPullback evaluation).body functional =
      ‖evaluation functional‖ := by
  rw [(normPullback evaluation).dualSupport_body]
  rfl

end CenteredSublinearSupport

noncomputable def finiteLpExponent (index : ℕ) : ℝ≥0∞ :=
  (2 * (index + 1) : ℕ)

instance finiteLpExponent.fact (index : ℕ) :
    Fact (1 ≤ finiteLpExponent index) := by
  constructor
  unfold finiteLpExponent
  exact_mod_cast (show 1 ≤ 2 * (index + 1) by omega)

noncomputable def finiteLpEvaluation {n : ℕ} (vertices : Finset (E n))
    (index : ℕ) :
    StrongDual ℝ (E n) →L[ℝ]
      PiLp (finiteLpExponent index) (fun _ : vertices => ℝ) := by
  let linear : StrongDual ℝ (E n) →ₗ[ℝ]
      PiLp (finiteLpExponent index) (fun _ : vertices => ℝ) :=
    { toFun := fun functional =>
        WithLp.toLp (finiteLpExponent index)
          (fun vertex => functional vertex.1)
      map_add' := by
        intro first second
        apply PiLp.ext
        intro vertex
        simp
      map_smul' := by
        intro scalar functional
        apply PiLp.ext
        intro vertex
        simp }
  exact ⟨linear, linear.continuous_of_finiteDimensional⟩

@[simp] theorem finiteLpEvaluation_apply {n : ℕ} (vertices : Finset (E n))
    (index : ℕ) (functional : StrongDual ℝ (E n)) (vertex : vertices) :
    finiteLpEvaluation vertices index functional vertex = functional vertex.1 :=
  rfl

noncomputable def finiteLpBody {n : ℕ} (vertices : Finset (E n))
    (index : ℕ) : ConvexBody (E n) :=
  (CenteredSublinearSupport.normPullback
    (finiteLpEvaluation vertices index)).body

theorem convexBodyDualSupport_finiteLpBody {n : ℕ}
    (vertices : Finset (E n)) (index : ℕ)
    (functional : StrongDual ℝ (E n)) :
    convexBodyDualSupport (finiteLpBody vertices index) functional =
      ‖finiteLpEvaluation vertices index functional‖ :=
  CenteredSublinearSupport.dualSupport_normPullback_body _ _

theorem negBody_finiteLpBody {n : ℕ} (vertices : Finset (E n))
    (index : ℕ) :
    negBody (finiteLpBody vertices index) = finiteLpBody vertices index :=
  (CenteredSublinearSupport.normPullback
    (finiteLpEvaluation vertices index)).negBody_body

end

end Submission
