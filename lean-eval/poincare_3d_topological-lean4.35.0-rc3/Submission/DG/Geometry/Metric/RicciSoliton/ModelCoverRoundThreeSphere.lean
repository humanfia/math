-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Metric/RicciSoliton/ModelQuotient.lean, DifferentialGeometry/Geometry/Metric/RicciSoliton/ModelCoverQuotient.lean, DifferentialGeometry/Topology/Covering/FiniteDeckGroup.lean, DifferentialGeometry/Geometry/Metric/Sphere/DeckGroup.lean, DifferentialGeometry/Geometry/Metric/RicciSoliton/ModelCoverRoundThreeSphere.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Metric.Quotient
import Submission.DG.Geometry.Metric.RicciSoliton.ModelCover
import Submission.DG.Topology.Covering.QuotientDiffeomorph
import Submission.DG.Topology.Covering.DeckGroup
import Submission.DG.Geometry.Metric.Sphere.Isometry.Representation
import Submission.DG.Topology.Covering.DeckDiffeomorph
import Submission.DG.Geometry.Metric.RicciSoliton.Models

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Metric/RicciSoliton/ModelQuotient.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M]
  [LocallyCompactSpace M]
variable {G : Type*} [Group G] [MulAction G M]
  [ProperlyDiscontinuousSMul G M] [ContinuousConstSMul G M]
  [IsCancelSMul G M] [ContMDiffConstSMul I ∞ G M]

private noncomputable def solitonModelQuotientPotentialFn
    (Fpot : C^∞⟮I, M; Real⟯)
    (hpotential : ∀ gamma : G, ∀ x : M, Fpot (gamma • x) = Fpot x) :
    MulAction.orbitRel.Quotient G M → Real :=
  Quotient.lift Fpot fun x y hxy => by
    obtain ⟨gamma, rfl⟩ := hxy
    exact hpotential gamma y

noncomputable def solitonModelQuotientMetric
    (h : SmoothRiemannianMetric I M)
    (hmetric : ∀ gamma : G,
      Diffeomorph.pullbackMetric h
        (MulAction.smulDiffeomorph (n := ∞) I gamma) = h) :
    SmoothRiemannianMetric I (MulAction.orbitRel.Quotient G M) :=
  descendedMetric h (Quotient.mk'' : M → MulAction.orbitRel.Quotient G M)
    (MulAction.isLocalDiffeomorph_quotientMk_of_properlyDiscontinuousSMul
      (n := ∞) I)
    isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul.surjective
    (metricFiberCompatible_quotientMk_of_invariant h hmetric)

noncomputable def solitonModelQuotientPotential
    (Fpot : C^∞⟮I, M; Real⟯)
    (hpotential : ∀ gamma : G, ∀ x : M, Fpot (gamma • x) = Fpot x) :
    C^∞⟮I, MulAction.orbitRel.Quotient G M; Real⟯ :=
  ⟨solitonModelQuotientPotentialFn Fpot hpotential,
    (MulAction.isLocalDiffeomorph_quotientMk_of_properlyDiscontinuousSMul
      (n := ∞) I).contMDiff_of_comp_of_surjective
        isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul.surjective
        (by
          have heq : solitonModelQuotientPotentialFn Fpot hpotential ∘
              (Quotient.mk'' : M → MulAction.orbitRel.Quotient G M) = Fpot := by
            funext x
            rfl
          rw [heq]
          exact Fpot.contMDiff)⟩

omit [I.Boundaryless] [SigmaCompactSpace M] in
theorem localPullMetric_solitonModelQuotientMetric
    (h : SmoothRiemannianMetric I M)
    (hmetric : ∀ gamma : G,
      Diffeomorph.pullbackMetric h
        (MulAction.smulDiffeomorph (n := ∞) I gamma) = h) :
    localPullMetric (solitonModelQuotientMetric h hmetric)
        (Quotient.mk'' : M → MulAction.orbitRel.Quotient G M)
        (MulAction.isLocalDiffeomorph_quotientMk_of_properlyDiscontinuousSMul
          (n := ∞) I) = h :=
  localPullMetric_descendedMetric h
    (Quotient.mk'' : M → MulAction.orbitRel.Quotient G M)
    (MulAction.isLocalDiffeomorph_quotientMk_of_properlyDiscontinuousSMul
      (n := ∞) I)
    isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul.surjective
    (metricFiberCompatible_quotientMk_of_invariant h hmetric)

omit [FiniteDimensional Real E] [I.Boundaryless] [SigmaCompactSpace M] in
theorem solitonModelQuotientPotential_apply
    (Fpot : C^∞⟮I, M; Real⟯)
    (hpotential : ∀ gamma : G, ∀ x : M, Fpot (gamma • x) = Fpot x)
    (x : M) :
    solitonModelQuotientPotential Fpot hpotential (Quotient.mk'' x) = Fpot x :=
  rfl

omit [I.Boundaryless] in
theorem solitonModelQuotientMetric_complete
    (h : SmoothRiemannianMetric I M)
    (hcomplete : RiemannianMetricComplete (I := I) h)
    (hmetric : ∀ gamma : G,
      Diffeomorph.pullbackMetric h
        (MulAction.smulDiffeomorph (n := ∞) I gamma) = h) :
    RiemannianMetricComplete (I := I)
      (solitonModelQuotientMetric h hmetric) :=
  RiemannianMetricComplete.of_coveringMap_localPullMetric h
    (solitonModelQuotientMetric h hmetric)
    (MulAction.isLocalDiffeomorph_quotientMk_of_properlyDiscontinuousSMul
      (n := ∞) I)
    isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul.isCoveringMap
    isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul.surjective
    (localPullMetric_solitonModelQuotientMetric h hmetric) hcomplete

theorem normalizedGradientRicciSoliton_solitonModelQuotient
    {h : SmoothRiemannianMetric I M} {Fpot : C^∞⟮I, M; Real⟯}
    (hsol : normalizedGradientRicciSoliton (I := I) h Fpot)
    (hmetric : ∀ gamma : G,
      Diffeomorph.pullbackMetric h
        (MulAction.smulDiffeomorph (n := ∞) I gamma) = h)
    (hpotential : ∀ gamma : G, ∀ x : M, Fpot (gamma • x) = Fpot x) :
    normalizedGradientRicciSoliton (I := I)
      (solitonModelQuotientMetric h hmetric)
      (solitonModelQuotientPotential Fpot hpotential) :=
  normalizedGradientRicciSoliton_of_surjective_localPullMetric hsol
    (solitonModelQuotientMetric_complete h hsol.1 hmetric)
    (MulAction.isLocalDiffeomorph_quotientMk_of_properlyDiscontinuousSMul
      (n := ∞) I)
    isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul.surjective
    (localPullMetric_solitonModelQuotientMetric h hmetric)
    (fun x => (solitonModelQuotientPotential_apply Fpot hpotential x).symm)

theorem solitonModelCovering_quotient_of_invariant
    {h : SmoothRiemannianMetric I M} {Fpot : C^∞⟮I, M; Real⟯}
    (hsol : normalizedGradientRicciSoliton (I := I) h Fpot)
    (hmetric : ∀ gamma : G,
      Diffeomorph.pullbackMetric h
        (MulAction.smulDiffeomorph (n := ∞) I gamma) = h)
    (hpotential : ∀ gamma : G, ∀ x : M, Fpot (gamma • x) = Fpot x) :
    solitonModelCovering h Fpot
      (solitonModelQuotientMetric h hmetric)
      (solitonModelQuotientPotential Fpot hpotential)
      (Quotient.mk'' : M → MulAction.orbitRel.Quotient G M) := by
  refine ⟨hsol,
    normalizedGradientRicciSoliton_solitonModelQuotient hsol hmetric hpotential,
    MulAction.isLocalDiffeomorph_quotientMk_of_properlyDiscontinuousSMul I,
    isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul.surjective,
    isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul.isCoveringMap,
    ?_, ?_⟩
  · intro x v w
    have hpull := congrArg
      (fun k : SmoothRiemannianMetric I M => k.inner x v w)
      (localPullMetric_solitonModelQuotientMetric h hmetric)
    rw [localPullMetric_inner] at hpull
    exact hpull.symm
  · intro x
    exact (solitonModelQuotientPotential_apply Fpot hpotential x).symm

theorem solitonModelCovering_quotient_target_unique
    {h : SmoothRiemannianMetric I M} {Fpot : C^∞⟮I, M; Real⟯}
    {g : SmoothRiemannianMetric I (MulAction.orbitRel.Quotient G M)}
    {f : C^∞⟮I, MulAction.orbitRel.Quotient G M; Real⟯}
    (hpi : solitonModelCovering h Fpot g f
      (Quotient.mk'' : M → MulAction.orbitRel.Quotient G M))
    (hmetric : ∀ gamma : G,
      Diffeomorph.pullbackMetric h
        (MulAction.smulDiffeomorph (n := ∞) I gamma) = h)
    (hpotential : ∀ gamma : G, ∀ x : M, Fpot (gamma • x) = Fpot x) :
    g = solitonModelQuotientMetric h hmetric ∧
      f = solitonModelQuotientPotential Fpot hpotential := by
  constructor
  · apply localPullMetric_injective_of_surjective
      (Quotient.mk'' : M → MulAction.orbitRel.Quotient G M)
      (MulAction.isLocalDiffeomorph_quotientMk_of_properlyDiscontinuousSMul I)
      isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul.surjective
    exact (solitonModelCovering_metric_eq_localPull hpi).symm.trans
      (localPullMetric_solitonModelQuotientMetric h hmetric).symm
  · apply ContMDiffMap.ext
    intro y
    obtain ⟨x, rfl⟩ :=
      isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul.surjective y
    exact (solitonModelCovering_potential hpi x).symm.trans
      (solitonModelQuotientPotential_apply Fpot hpotential x).symm

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/RicciSoliton/ModelQuotient.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/RicciSoliton/ModelCoverQuotient.lean ======
section


set_option autoImplicit false
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
  {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners Real E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M] [LocallyCompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace Real F]
  [FiniteDimensional Real F]
  {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners Real F H'} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold J ∞ N] [SigmaCompactSpace N] [T2Space N]
  {G : Type*} [Group G] [MulAction G M]
  [ProperlyDiscontinuousSMul G M] [ContinuousConstSMul G M]
  [IsCancelSMul G M] [ContMDiffConstSMul I ∞ G M]

omit [LocallyCompactSpace M] [ProperlyDiscontinuousSMul G M]
  [ContinuousConstSMul G M] [IsCancelSMul G M] in
theorem solitonModelCovering_smul_metric
    {h : SmoothRiemannianMetric I M} {Fpot : C^∞⟮I, M; Real⟯}
    {g : SmoothRiemannianMetric J N} {f : C^∞⟮J, N; Real⟯} {p : M → N}
    (hπ : solitonModelCovering h Fpot g f p)
    (hp : IsQuotientCoveringMap p G) (gamma : G) :
    Diffeomorph.pullbackMetric h (MulAction.smulDiffeomorph (n := ∞) I gamma) = h := by
  exact (solitonModelCovering_deck_preserves hπ
    (MulAction.smulDiffeomorph (n := ∞) I gamma) (fun x =>
      hp.apply_eq_iff_mem_orbit.mpr ⟨gamma, rfl⟩)).1

omit [LocallyCompactSpace M] [ProperlyDiscontinuousSMul G M]
  [ContinuousConstSMul G M] [IsCancelSMul G M] [ContMDiffConstSMul I ∞ G M] in
theorem solitonModelCovering_smul_potential
    {h : SmoothRiemannianMetric I M} {Fpot : C^∞⟮I, M; Real⟯}
    {g : SmoothRiemannianMetric J N} {f : C^∞⟮J, N; Real⟯} {p : M → N}
    (hπ : solitonModelCovering h Fpot g f p)
    (hp : IsQuotientCoveringMap p G) (gamma : G) (x : M) :
    Fpot (gamma • x) = Fpot x := by
  rw [solitonModelCovering_potential hπ, solitonModelCovering_potential hπ]
  exact congrArg f (hp.apply_eq_iff_mem_orbit.mpr ⟨gamma, rfl⟩)

theorem solitonModelCovering_quotient_metric
    {h : SmoothRiemannianMetric I M} {Fpot : C^∞⟮I, M; Real⟯}
    {g : SmoothRiemannianMetric J N} {f : C^∞⟮J, N; Real⟯} {p : M → N}
    (hπ : solitonModelCovering h Fpot g f p)
    (hp : IsQuotientCoveringMap p G) :
    Diffeomorph.pullbackMetricCross g
        (hp.orbitRelQuotientDiffeomorph (solitonModelCovering_isLocalDiffeomorph hπ)) =
      solitonModelQuotientMetric h (solitonModelCovering_smul_metric hπ hp) := by
  let q : M → MulAction.orbitRel.Quotient G M := Quotient.mk''
  let e := hp.orbitRelQuotientDiffeomorph (solitonModelCovering_isLocalDiffeomorph hπ)
  have hq := MulAction.isLocalDiffeomorph_quotientMk_of_properlyDiscontinuousSMul
    (n := ∞) (G := G) (M := M) I
  apply localPullMetric_injective_of_surjective q hq Quotient.mk_surjective
  rw [localPullMetric_solitonModelQuotientMetric]
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  have hcomp : (e : MulAction.orbitRel.Quotient G M → N) ∘ q = p := by
    funext y
    exact hp.orbitRelQuotientDiffeomorph_apply _ y
  have hderiv : mfderiv I J e (q x) ∘L mfderiv I I q x = mfderiv I J p x := by
    have hd := mfderiv_comp x
      (e.contMDiff.mdifferentiableAt (by simp)) (hq.contMDiff.mdifferentiableAt (by simp))
    rw [hcomp] at hd
    exact hd.symm
  rw [localPullMetric_inner, Diffeomorph.pullbackMetricCross_inner]
  change g.inner (e (q x)) (mfderiv I J e (q x) (mfderiv I I q x v))
    (mfderiv I J e (q x) (mfderiv I I q x w)) = h.inner x v w
  have hv := congrArg (fun L => L v) hderiv
  have hw := congrArg (fun L => L w) hderiv
  simp only [ContinuousLinearMap.comp_apply] at hv hw
  rw [hv, hw, show e (q x) = p x from congrFun hcomp x]
  exact (solitonModelCovering_metric hπ x v w).symm

theorem solitonModelCovering_quotient_potential
    {h : SmoothRiemannianMetric I M} {Fpot : C^∞⟮I, M; Real⟯}
    {g : SmoothRiemannianMetric J N} {f : C^∞⟮J, N; Real⟯} {p : M → N}
    (hπ : solitonModelCovering h Fpot g f p)
    (hp : IsQuotientCoveringMap p G) :
    f.comp (hp.orbitRelQuotientDiffeomorph
        (solitonModelCovering_isLocalDiffeomorph hπ)).toContMDiffMap =
      solitonModelQuotientPotential Fpot (solitonModelCovering_smul_potential hπ hp) := by
  apply ContMDiffMap.ext
  intro y
  induction y using Quotient.inductionOn with
  | _ x =>
    change f (hp.orbitRelQuotientDiffeomorph _ (Quotient.mk'' x)) = _
    rw [hp.orbitRelQuotientDiffeomorph_apply, solitonModelQuotientPotential_apply]
    exact (solitonModelCovering_potential hπ x).symm

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/RicciSoliton/ModelCoverQuotient.lean ======

-- ====== begin DifferentialGeometry/Topology/Covering/FiniteDeckGroup.lean ======
section


set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]

private theorem finite_coveringDeckGroup_of_nonempty
    [CompactSpace E] [PreconnectedSpace E] [Nonempty E] [T1Space X]
    {p : E → X} (hp : IsCoveringMap p) : Finite (coveringDeckGroup p) := by
  let x : E := Classical.ofNonempty
  let _ : DiscreteTopology (p ⁻¹' {p x}) := (hp (p x)).discreteTopology_fiber
  let _ : CompactSpace (p ⁻¹' {p x}) :=
    isCompact_iff_compactSpace.mp (isClosed_singleton.preimage hp.continuous).isCompact
  let _ : Finite (p ⁻¹' {p x}) := finite_of_compact_of_discrete
  let f : coveringDeckGroup p → p ⁻¹' {p x} := fun gamma =>
    ⟨gamma • x, coveringDeckGroup_map gamma x⟩
  apply Finite.of_injective f
  intro gamma delta h
  have hpoint : gamma • x = delta • x := congrArg Subtype.val h
  apply Subtype.ext
  apply Equiv.ext
  have heq := hp.eq_of_comp_eq gamma.property.1 delta.property.1
    (by
      funext y
      exact (coveringDeckGroup_map gamma y).trans (coveringDeckGroup_map delta y).symm)
    x hpoint
  exact congrFun heq

theorem finite_coveringDeckGroup_of_compactSpace
    [CompactSpace E] [PreconnectedSpace E] [T1Space X]
    {p : E → X} (hp : IsCoveringMap p) : Finite (coveringDeckGroup p) := by
  cases isEmpty_or_nonempty E with
  | inl h =>
    let _ := h
    infer_instance
  | inr h =>
    let _ := h
    exact finite_coveringDeckGroup_of_nonempty hp

end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Topology/Covering/FiniteDeckGroup.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/Sphere/DeckGroup.lean ======
section


set_option autoImplicit false
noncomputable section

open Bundle Manifold Metric Module
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry

private theorem tangent_cast_equiv_inner
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g : SmoothRiemannianMetric I M)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {z z' : M} (h : z = z') (D : V ≃L[ℝ] TangentSpace I z) (v w : V) :
    g.inner z (D v) (D w) = g.inner z' ((h ▸ D) v) ((h ▸ D) w) := by
  cases h
  rfl

private theorem tangent_cast_equiv_apply
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {z z' : M} (h : z = z') (D : V ≃L[ℝ] TangentSpace I z) (v : V) :
    D v = (h ▸ D) v := by
  cases h
  rfl

variable {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
  [FiniteDimensional ℝ A] {n : ℕ} [Fact (finrank ℝ A = n + 1)]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M]

omit [SigmaCompactSpace M] in
theorem exists_coveringDeckGroup_apply_eq_of_roundMetric
    (hn : 0 < n) {p : sphere (0 : A) 1 → M}
    (g : SmoothRiemannianMetric I M)
    (hp : IsLocalDiffeomorph (𝓡 n) I ∞ p)
    (hmetric : ∀ x (v w : TangentSpace (𝓡 n) x),
      (roundMetric (E := A) (n := n)).inner x v w =
        g.inner (p x) (mfderiv (𝓡 n) I p x v) (mfderiv (𝓡 n) I p x w))
    {x y : sphere (0 : A) 1} (hxy : p x = p y) :
    ∃ gamma : coveringDeckGroup p, gamma • x = y := by
  let _ : NeZero n := ⟨Nat.ne_of_gt hn⟩
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hfr : 1 < finrank ℝ A := by
    rw [show finrank ℝ A = n + 1 from Fact.out]
    omega
  let _ : PreconnectedSpace (sphere (0 : A) 1) :=
    Subtype.preconnectedSpace (isPreconnected_sphere
      (Module.one_lt_rank_of_one_lt_finrank hfr) 0 1)
  let D (z : sphere (0 : A) 1) := hp.mfderivToContinuousLinearEquiv (by simp) z
  let Dy : TangentSpace (𝓡 n) y ≃L[ℝ] TangentSpace I (p x) := hxy.symm ▸ D y
  let L : TangentSpace (𝓡 n) x ≃L[ℝ] TangentSpace (𝓡 n) y :=
    (D x).trans Dy.symm
  have hL : ∀ v w,
      (roundMetric (E := A) (n := n)).inner y (L v) (L w) =
        (roundMetric (E := A) (n := n)).inner x v w := by
    intro v w
    rw [hmetric y, hmetric x]
    have hv : Dy (L v) = D x v := Dy.apply_symm_apply _
    have hw : Dy (L w) = D x w := Dy.apply_symm_apply _
    have heval : g.inner (p y) (D y (L v)) (D y (L w)) =
        g.inner (p x) (Dy (L v)) (Dy (L w)) := by
      exact tangent_cast_equiv_inner g hxy.symm (D y) (L v) (L w)
    change g.inner (p y) (D y (L v)) (D y (L w)) = _
    rw [heval, hv, hw]
    rfl
  obtain ⟨e, he, hde⟩ := ambient_iso_of_tan x y L hL
  let phi := sphereDiffeo (n := n) e
  have hphi : phi x = y := Subtype.ext he
  have hcomp : p ∘ phi = p := by
    apply Riemannian.localIso_rigid (roundMetric (E := A) (n := n)) g
      (isLocalDiffeomorph_comp hp phi.isLocalDiffeomorph) hp (p := x)
    · intro z v w
      rw [mfderiv_comp_apply z (hp.contMDiff.mdifferentiableAt (by simp))
        (phi.contMDiff.mdifferentiableAt (by simp)),
        mfderiv_comp_apply z (hp.contMDiff.mdifferentiableAt (by simp))
        (phi.contMDiff.mdifferentiableAt (by simp))]
      change (roundMetric (E := A) (n := n)).inner z v w =
        g.inner (p (phi z))
          (mfderiv (𝓡 n) I p (phi z) (mfderiv (𝓡 n) (𝓡 n) phi z v))
          (mfderiv (𝓡 n) I p (phi z) (mfderiv (𝓡 n) (𝓡 n) phi z w))
      rw [← hmetric]
      exact (roundInner_sphereDiffeo e z v w).symm
    · exact hmetric
    · exact (congrArg p hphi).trans hxy.symm
    · ext v
      rw [mfderiv_comp_apply x (hp.contMDiff.mdifferentiableAt (by simp))
        (phi.contMDiff.mdifferentiableAt (by simp)), hphi]
      change mfderiv (𝓡 n) I p y
        (mfderiv (𝓡 n) (𝓡 n) (sphereDiffeo (n := n) e) x v) =
          mfderiv (𝓡 n) I p x v
      rw [hde]
      have hd : Dy (L v) = D x v := Dy.apply_symm_apply _
      have hraw : D y (L v) = Dy (L v) := by
        exact tangent_cast_equiv_apply hxy.symm (D y) (L v)
      exact hraw.trans hd
  exact ⟨⟨phi.toEquiv, phi.contMDiff.continuous,
    phi.symm.contMDiff.continuous, congrFun hcomp⟩, hphi⟩

omit [SigmaCompactSpace M] in
theorem isQuotientCoveringMap_coveringDeckGroup_of_roundMetric
    (hn : 0 < n) {p : sphere (0 : A) 1 → M}
    (g : SmoothRiemannianMetric I M)
    (hp : IsLocalDiffeomorph (𝓡 n) I ∞ p) (hsurj : Function.Surjective p)
    (hmetric : ∀ x (v w : TangentSpace (𝓡 n) x),
      (roundMetric (E := A) (n := n)).inner x v w =
        g.inner (p x) (mfderiv (𝓡 n) I p x v) (mfderiv (𝓡 n) I p x w)) :
    IsQuotientCoveringMap p (coveringDeckGroup p) := by
  have hfr : 1 < finrank ℝ A := by
    rw [show finrank ℝ A = n + 1 from Fact.out]
    omega
  let _ : PreconnectedSpace (sphere (0 : A) 1) :=
    Subtype.preconnectedSpace (isPreconnected_sphere
      (Module.one_lt_rank_of_one_lt_finrank hfr) 0 1)
  exact isQuotientCoveringMap_coveringDeckGroup_of_fiber_transitive
    (isLocalHomeomorph_iff_isCoveringMap.mp hp.isLocalHomeomorph) hsurj
    (fun hxy => exists_coveringDeckGroup_apply_eq_of_roundMetric hn g hp hmetric hxy.symm)

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/Sphere/DeckGroup.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/RicciSoliton/ModelCoverRoundThreeSphere.lean ======
section


set_option autoImplicit false
noncomputable section
open Bundle Manifold Metric Module
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M]

private instance euclideanFourFinrankFact :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩

theorem solitonModelCovering_roundThreeSphere_isQuotientCoveringMap
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    {p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    (hπ : solitonModelCovering roundThreeSphereShrinkerMetric
      roundThreeSphereShrinkerPotential g f p) :
    IsQuotientCoveringMap p (coveringDeckGroup p) := by
  apply isQuotientCoveringMap_coveringDeckGroup_of_roundMetric (n := 3) (by decide)
    (scaleMetric (1 / 4) (by norm_num) g)
    (solitonModelCovering_isLocalDiffeomorph hπ) (solitonModelCovering_surjective hπ)
  intro x v w
  have hmetric := solitonModelCovering_metric hπ x v w
  simp only [roundThreeSphereShrinkerMetric, roundSphereShrinkerMetric,
    scaleMetric_inner, roundSphereShrinkerRadius_three] at hmetric ⊢
  linarith

theorem solitonModelCovering_roundThreeSphere_potential
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    {p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    (hπ : solitonModelCovering roundThreeSphereShrinkerMetric
      roundThreeSphereShrinkerPotential g f p) :
    ∀ x : M, f x = (3 / 2 : ℝ) := by
  intro x
  obtain ⟨y, rfl⟩ := solitonModelCovering_surjective hπ x
  rw [← solitonModelCovering_potential hπ]
  exact roundThreeSphereShrinkerPotential_apply y


theorem solitonModelCovering_roundThreeSphere_finite_deckGroup
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    {p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    (hπ : solitonModelCovering roundThreeSphereShrinkerMetric
      roundThreeSphereShrinkerPotential g f p) :
    Finite (coveringDeckGroup p) := by
  let _ : PreconnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    Subtype.preconnectedSpace (isPreconnected_sphere
      (Module.one_lt_rank_of_one_lt_finrank (by norm_num)) 0 1)
  exact finite_coveringDeckGroup_of_compactSpace (solitonModelCovering_isCoveringMap hπ)


theorem solitonModelCovering_roundThreeSphere_quotient
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    {p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    (hπ : solitonModelCovering roundThreeSphereShrinkerMetric
      roundThreeSphereShrinkerPotential g f p) :
    let hp := solitonModelCovering_roundThreeSphere_isQuotientCoveringMap hπ
    let _ := hp.isCancelSMul
    let _ := solitonModelCovering_roundThreeSphere_finite_deckGroup hπ
    let _ : ContMDiffConstSMul (𝓡 3) ∞ (coveringDeckGroup p)
        (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
      ⟨coveringDeckGroup_contMDiff (solitonModelCovering_isLocalDiffeomorph hπ)⟩
    ∃ e : MulAction.orbitRel.Quotient (coveringDeckGroup p)
        (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ≃ₘ⟮𝓡 3, I⟯ M,
      (∀ x, e (Quotient.mk'' x) = p x) ∧
      (∀ x, e.symm (p x) = Quotient.mk'' x) ∧
      Diffeomorph.pullbackMetricCross g e =
        solitonModelQuotientMetric roundThreeSphereShrinkerMetric
          (solitonModelCovering_smul_metric hπ hp) ∧
      f.comp e.toContMDiffMap =
        solitonModelQuotientPotential roundThreeSphereShrinkerPotential
          (solitonModelCovering_smul_potential hπ hp) ∧
      (∀ x : M, f x = (3 / 2 : ℝ)) := by
  dsimp only
  let hp := solitonModelCovering_roundThreeSphere_isQuotientCoveringMap hπ
  let _ := hp.isCancelSMul
  let _ := solitonModelCovering_roundThreeSphere_finite_deckGroup hπ
  let _ : ContMDiffConstSMul (𝓡 3) ∞ (coveringDeckGroup p)
      (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    ⟨coveringDeckGroup_contMDiff (solitonModelCovering_isLocalDiffeomorph hπ)⟩
  exact ⟨hp.orbitRelQuotientDiffeomorph (solitonModelCovering_isLocalDiffeomorph hπ),
    hp.orbitRelQuotientDiffeomorph_apply _, hp.orbitRelQuotientDiffeomorph_symm_apply _,
    solitonModelCovering_quotient_metric hπ hp, solitonModelCovering_quotient_potential hπ hp,
    solitonModelCovering_roundThreeSphere_potential hπ⟩


theorem solitonModelCovering_roundThreeSphere_of_quotient_isometry
    {G : Type*} [Group G] [Finite G]
    [MulAction G (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)]
    [IsCancelSMul G (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)]
    [ContinuousConstSMul G (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)]
    [ContMDiffConstSMul (𝓡 3) ∞ G (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)]
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hsol : normalizedGradientRicciSoliton g f)
    (hmetric : ∀ gamma : G, Diffeomorph.pullbackMetric roundThreeSphereShrinkerMetric
      (MulAction.smulDiffeomorph (n := ∞) (𝓡 3) gamma) = roundThreeSphereShrinkerMetric)
    (e : MulAction.orbitRel.Quotient G
      (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ≃ₘ⟮𝓡 3, I⟯ M)
    (he : Diffeomorph.pullbackMetricCross g e =
      solitonModelQuotientMetric roundThreeSphereShrinkerMetric hmetric)
    (hf : ∀ x : M, f x = (3 / 2 : ℝ)) :
    solitonModelCovering roundThreeSphereShrinkerMetric
      roundThreeSphereShrinkerPotential g f
      (e ∘ (Quotient.mk'' : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 →
        MulAction.orbitRel.Quotient G (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) := by
  let q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 →
      MulAction.orbitRel.Quotient G (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := Quotient.mk''
  let hq := MulAction.isLocalDiffeomorph_quotientMk_of_properlyDiscontinuousSMul
    (n := ∞) (G := G) (M := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (𝓡 3)
  refine ⟨normalizedGradientRicciSoliton_roundThreeSphere, hsol,
    isLocalDiffeomorph_comp e.isLocalDiffeomorph hq,
    e.surjective.comp Quotient.mk_surjective,
    isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul.isCoveringMap.homeomorph_comp
      e.toHomeomorph, ?_, ?_⟩
  · intro x v w
    have hid := congrArg (fun k : SmoothRiemannianMetric (𝓡 3)
        (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) => k.inner x v w)
      (localPullMetric_solitonModelQuotientMetric roundThreeSphereShrinkerMetric hmetric)
    rw [← he, localPullMetric_inner, Diffeomorph.pullbackMetricCross_inner] at hid
    rw [mfderiv_comp_apply x (e.contMDiff.mdifferentiableAt (by simp))
      (hq.contMDiff.mdifferentiableAt (by simp)),
      mfderiv_comp_apply x (e.contMDiff.mdifferentiableAt (by simp))
      (hq.contMDiff.mdifferentiableAt (by simp))]
    exact hid.symm
  · intro x
    rw [hf]
    exact roundThreeSphereShrinkerPotential_apply x


theorem exists_solitonModelCovering_roundThreeSphere_iff
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hsol : normalizedGradientRicciSoliton g f) :
    (∃ p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M,
      solitonModelCovering roundThreeSphereShrinkerMetric
        roundThreeSphereShrinkerPotential g f p) ↔
    ∃ G : Subgroup (Equiv.Perm (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
      ∃ (_ : Finite G)
        (_ : IsCancelSMul G (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
        (_ : ContinuousConstSMul G (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
        (_ : ContMDiffConstSMul (𝓡 3) ∞ G (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
      ∃ hmetric : ∀ gamma : G, Diffeomorph.pullbackMetric roundThreeSphereShrinkerMetric
          (MulAction.smulDiffeomorph (n := ∞) (𝓡 3) gamma) = roundThreeSphereShrinkerMetric,
      ∃ e : MulAction.orbitRel.Quotient G
          (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ≃ₘ⟮𝓡 3, I⟯ M,
        Diffeomorph.pullbackMetricCross g e =
          solitonModelQuotientMetric roundThreeSphereShrinkerMetric hmetric ∧
        (∀ x : M, f x = (3 / 2 : ℝ)) := by
  constructor
  · rintro ⟨p, hp⟩
    let hquot := solitonModelCovering_roundThreeSphere_isQuotientCoveringMap hp
    let _ := hquot.isCancelSMul
    let _ := solitonModelCovering_roundThreeSphere_finite_deckGroup hp
    let _ : ContMDiffConstSMul (𝓡 3) ∞ (coveringDeckGroup p)
        (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
      ⟨coveringDeckGroup_contMDiff (solitonModelCovering_isLocalDiffeomorph hp)⟩
    exact ⟨coveringDeckGroup p, inferInstance, inferInstance, inferInstance, inferInstance,
      solitonModelCovering_smul_metric hp hquot,
      hquot.orbitRelQuotientDiffeomorph (solitonModelCovering_isLocalDiffeomorph hp),
      solitonModelCovering_quotient_metric hp hquot,
      solitonModelCovering_roundThreeSphere_potential hp⟩
  · rintro ⟨G, hfinite, hfree, hcont, hsmooth, hmetric, e, he, hf⟩
    let _ := hfinite
    let _ := hfree
    let _ := hcont
    let _ := hsmooth
    exact ⟨_, solitonModelCovering_roundThreeSphere_of_quotient_isometry hsol hmetric e he hf⟩

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/RicciSoliton/ModelCoverRoundThreeSphere.lean ======
