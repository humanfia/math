-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/StaticCapQuotientReparametrization.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/StaticCapWitnessReparametrization.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/PresentedStaticCapReparametrization.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.Homeomorph.Quotient
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.StaticCapWitnessProducer
import Submission.DG.Topology.Manifold.SmoothEmbeddingDiffeomorph
import Submission.DG.Topology.Handle.Manifold
import Submission.DG.Topology.Manifold.ClosedBallLinearIsometry
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.CappingReparametrization
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.GeometricCutoff

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/StaticCapQuotientReparametrization.lean ======
section


set_option autoImplicit false
noncomputable section

open Set Function

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

variable (δ : ℝ) (ζ a : Sphere 2 ≃ₜ Sphere 2) (B : ThreeBall ≃ₜ ThreeBall)
  (hboundary : ∀ y, B (sphereToThreeBall y) = sphereToThreeBall (a y))

include hboundary in
private theorem staticCapGluingRel_reparametrize_iff
    (x y : neckRetainedCollar δ ⊕ ThreeBall) :
    staticCapGluingRel δ (a.trans ζ) x y ↔
      staticCapGluingRel δ ζ
        (Homeomorph.sumCongr (Homeomorph.refl (neckRetainedCollar δ)) B x)
        (Homeomorph.sumCongr (Homeomorph.refl (neckRetainedCollar δ)) B y) := by
  let e := Homeomorph.sumCongr (Homeomorph.refl (neckRetainedCollar δ)) B
  constructor
  · rintro ⟨z, hz, rfl, rfl⟩
    refine ⟨a z, hz, ?_, rfl⟩
    exact congrArg Sum.inr (hboundary z)
  · rintro ⟨z, hz, hx, hy⟩
    refine ⟨a.symm z, hz, ?_, ?_⟩
    · apply e.injective
      change e x = Sum.inr (B (sphereToThreeBall (a.symm z)))
      rw [hboundary, a.apply_symm_apply]
      exact hx
    · apply e.injective
      change e y = Sum.inl (⟨(ζ (a (a.symm z)), 0), le_rfl, hz⟩ : neckRetainedCollar δ)
      rw [a.apply_symm_apply]
      exact hy

def staticCapQuotientReparametrization :
    StaticCapQuotient δ (a.trans ζ) ≃ₜ StaticCapQuotient δ ζ :=
  (quotientEqvGenHomeomorph (staticCapGluingRel δ (a.trans ζ))).symm.trans
    ((Homeomorph.Quot.congr (Homeomorph.sumCongr (Homeomorph.refl (neckRetainedCollar δ)) B)
      (staticCapGluingRel_reparametrize_iff δ ζ a B hboundary)).trans
      (quotientEqvGenHomeomorph (staticCapGluingRel δ ζ)))

@[simp] theorem staticCapQuotientReparametrization_retained (x : neckRetainedCollar δ) :
    staticCapQuotientReparametrization δ ζ a B hboundary (Quotient.mk _ (Sum.inl x)) =
      Quotient.mk _ (Sum.inl x) := rfl

@[simp] theorem staticCapQuotientReparametrization_cap (x : ThreeBall) :
    staticCapQuotientReparametrization δ ζ a B hboundary (Quotient.mk _ (Sum.inr x)) =
      Quotient.mk _ (Sum.inr (B x)) := rfl

@[simp] theorem staticCapQuotientReparametrization_symm_retained (x : neckRetainedCollar δ) :
    (staticCapQuotientReparametrization δ ζ a B hboundary).symm (Quotient.mk _ (Sum.inl x)) =
      Quotient.mk _ (Sum.inl x) := rfl

@[simp] theorem staticCapQuotientReparametrization_symm_cap (x : ThreeBall) :
    (staticCapQuotientReparametrization δ ζ a B hboundary).symm (Quotient.mk _ (Sum.inr x)) =
      Quotient.mk _ (Sum.inr (B.symm x)) := rfl

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/StaticCapQuotientReparametrization.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/StaticCapWitnessReparametrization.lean ======
section


section

set_option autoImplicit false
noncomputable section

open Set Function Manifold
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Topology.Handle
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.StaticCapWitness

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeModel ∞ M]
  {g : SmoothRiemannianMetric ThreeModel M} {δ : ℝ} {k : ℕ}
  {neck : NormalizedNeck g δ k} {fixed : StaticCapScaffold} {D : ℝ} {m : ℕ} {ε : ℝ}
  (S : StaticCapWitness neck fixed D m ε)
  (B : letI := S.ballCharts; ThreeBall ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ ThreeBall)
  (a : Sphere 2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ Sphere 2)
  (hboundary : ∀ y, B (sphereToThreeBall y) = sphereToThreeBall (a y))

def reparametrizeCap : StaticCapWitness neck fixed D m ε := by
  letI := S.ballCharts
  letI := S.ballSmooth
  letI := S.retainedCharts
  letI := S.retainedSmooth
  letI := S.modelCoreCharts
  letI := S.modelCoreSmooth
  letI := S.quotientCharts
  letI := S.quotientSmooth
  let e := staticCapQuotientReparametrization δ S.attaching.toHomeomorph a.toHomeomorph
    B.toHomeomorph hboundary
  let newCharts : ChartedSpace ThreeSpace (StaticCapQuotient δ (a.trans S.attaching).toHomeomorph) :=
    chartedSpaceOfHomeomorph e
  letI := newCharts
  let eD : StaticCapQuotient δ (a.trans S.attaching).toHomeomorph ≃ₘ⟮ThreeModel, ThreeModel⟯
      StaticCapQuotient δ S.attaching.toHomeomorph :=
    { toEquiv := e.toEquiv
      contMDiff_toFun := contMDiff_homeomorph_of_chartedSpaceOfHomeomorph e ThreeModel ∞
      contMDiff_invFun := contMDiff_homeomorph_symm_of_chartedSpaceOfHomeomorph e ThreeModel ∞ }
  have hRange : range (S.cap ∘ B) = range S.cap := B.surjective.range_comp S.cap
  refine { S with
    attaching := a.trans S.attaching
    quotientCharts := newCharts
    quotientSmooth := isManifoldOfHomeomorph ThreeModel e
    quotientPresentation := eD.trans S.quotientPresentation
    cap := S.cap.comp ⟨B, B.continuous⟩
    cap_smooth := isSmoothEmbedding_diffeomorph_precomp S.cap S.cap_smooth B
    retained_quotient := ?_
    cap_quotient := ?_
    cover := ?_
    overlap := ?_
    boundary_eq := ?_
    tip_interior := ?_
    capChart_range := ?_ }
  · intro x
    change S.retained x = S.quotientPresentation (e (Quotient.mk _ (Sum.inl x)))
    exact S.retained_quotient x
  · intro x
    change S.cap (B x) = S.quotientPresentation (e (Quotient.mk _ (Sum.inr x)))
    exact S.cap_quotient (B x)
  · change range S.retained ∪ range (S.cap ∘ B) = univ
    rw [hRange]
    exact S.cover
  · change range S.retained ∩ range (S.cap ∘ B) = range (S.cap ∘ B ∘ sphereToThreeBall)
    rw [hRange]
    have heq : S.cap ∘ B ∘ sphereToThreeBall = (S.cap ∘ sphereToThreeBall) ∘ a := by
      funext y
      exact congrArg S.cap (hboundary y)
    rw [heq]
    erw [a.surjective.range_comp (S.cap ∘ sphereToThreeBall)]
    exact S.overlap
  · intro y
    change S.cap (B (sphereToThreeBall y)) =
      S.retained ⟨(S.attaching (a y), 0), le_rfl, inv_pos.mpr neck.delta_pos⟩
    rw [hboundary]
    exact S.boundary_eq (a y)
  · obtain ⟨x, hx, hxt⟩ := S.tip_interior
    refine ⟨B.symm x, ?_, ?_⟩
    · have hle : ‖(B.symm x : ThreeSpace)‖ ≤ 1 := mem_closedBall_zero_iff.mp (B.symm x).property
      by_contra! hn
      have heq : ‖(B.symm x : ThreeSpace)‖ = 1 := le_antisymm hle hn
      let y : Sphere 2 := ⟨B.symm x, mem_sphere_zero_iff_norm.mpr heq⟩
      have hy : sphereToThreeBall y = B.symm x := Subtype.ext rfl
      have hb := hboundary y
      rw [hy, B.apply_symm_apply] at hb
      have hnorm : ‖(x : ThreeSpace)‖ = 1 := by
        rw [hb]
        exact mem_sphere_zero_iff_norm.mp (a y).property
      exact (ne_of_lt hx) hnorm
    · change S.cap (B (B.symm x)) = S.tip
      rw [B.apply_symm_apply]
      exact hxt
  · change range S.capChart = range (S.cap ∘ B)
    rw [hRange]
    exact S.capChart_range

@[simp] theorem reparametrizeCap_cap (x : ThreeBall) :
    (S.reparametrizeCap B a hboundary).cap x = S.cap (B x) := rfl

@[simp] theorem reparametrizeCap_retained :
    (S.reparametrizeCap B a hboundary).retained = S.retained := rfl

@[simp] theorem reparametrizeCap_attaching (y : Sphere 2) :
    (S.reparametrizeCap B a hboundary).attaching y = S.attaching (a y) := rfl

@[simp] theorem reparametrizeCap_metric :
    (S.reparametrizeCap B a hboundary).metric = S.metric := rfl

@[simp] theorem reparametrizeCap_window :
    (S.reparametrizeCap B a hboundary).window = S.window := rfl

@[simp] theorem reparametrizeCap_capChart :
    (S.reparametrizeCap B a hboundary).capChart = S.capChart := rfl

@[simp] theorem reparametrizeCap_collapse :
    (S.reparametrizeCap B a hboundary).collapse = S.collapse := rfl

theorem range_cap_reparametrizeCap :
    range (S.reparametrizeCap B a hboundary).cap = range S.cap :=
  B.surjective.range_comp S.cap

theorem reparametrizeCap_cap_metric (x : ThreeBall) :
    letI := S.ballCharts
    ∀ v w : TangentSpace (𝓡∂ 3) x,
      (S.reparametrizeCap B a hboundary).metric.inner ((S.reparametrizeCap B a hboundary).cap x)
        (mfderiv (𝓡∂ 3) ThreeModel (S.reparametrizeCap B a hboundary).cap x v)
        (mfderiv (𝓡∂ 3) ThreeModel (S.reparametrizeCap B a hboundary).cap x w) =
      S.metric.inner (S.cap (B x))
        (mfderiv (𝓡∂ 3) ThreeModel S.cap (B x) (mfderiv (𝓡∂ 3) (𝓡∂ 3) B x v))
        (mfderiv (𝓡∂ 3) ThreeModel S.cap (B x) (mfderiv (𝓡∂ 3) (𝓡∂ 3) B x w)) := by
  let := S.ballCharts
  intro v w
  change S.metric.inner (S.cap (B x))
    (mfderiv (𝓡∂ 3) ThreeModel (S.cap ∘ B) x v)
    (mfderiv (𝓡∂ 3) ThreeModel (S.cap ∘ B) x w) = _
  rw [mfderiv_comp x (S.cap_smooth.contMDiff.mdifferentiableAt (by simp))
    (B.contMDiff.mdifferentiableAt (by simp))]
  rfl

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.StaticCapWitness

end

end

section

set_option autoImplicit false
noncomputable section

open Set Function Manifold
open DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.StaticCapWitness

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeModel ∞ M]
  {g : SmoothRiemannianMetric ThreeModel M} {δ : ℝ} {k : ℕ}
  {neck : NormalizedNeck g δ k} {fixed : StaticCapScaffold} {D : ℝ} {m : ℕ} {ε : ℝ}
  (S : StaticCapWitness neck fixed D m ε)
  (A : ThreeSpace ≃ₗᵢ[ℝ] ThreeSpace)
  (a : Sphere 2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ Sphere 2)
  (ha : ∀ y : Sphere 2, (a y : ThreeSpace) = A y)

def capLinearIsometryDiffeomorph :
    letI := S.ballCharts
    ThreeBall ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ ThreeBall :=
  letI := S.ballCharts
  closedBallLinearIsometryDiffeomorph (𝓡∂ 3) 1 S.ball_induced.isImmersion A

@[simp] theorem capLinearIsometryDiffeomorph_apply (x : ThreeBall) :
    (S.capLinearIsometryDiffeomorph A x : ThreeSpace) = A x := rfl

include ha in
theorem capLinearIsometryDiffeomorph_boundary (y : Sphere 2) :
    S.capLinearIsometryDiffeomorph A (sphereToThreeBall y) = sphereToThreeBall (a y) :=
  Subtype.ext (ha y).symm

def reparametrizeCapOfLinearIsometry : StaticCapWitness neck fixed D m ε :=
  S.reparametrizeCap (S.capLinearIsometryDiffeomorph A) a
    (S.capLinearIsometryDiffeomorph_boundary A a ha)

@[simp] theorem reparametrizeCapOfLinearIsometry_cap (x : ThreeBall) :
    (S.reparametrizeCapOfLinearIsometry A a ha).cap x =
      S.cap (S.capLinearIsometryDiffeomorph A x) := rfl

@[simp] theorem reparametrizeCapOfLinearIsometry_metric :
    (S.reparametrizeCapOfLinearIsometry A a ha).metric = S.metric := rfl

@[simp] theorem reparametrizeCapOfLinearIsometry_retained :
    (S.reparametrizeCapOfLinearIsometry A a ha).retained = S.retained := rfl

@[simp] theorem reparametrizeCapOfLinearIsometry_attaching (y : Sphere 2) :
    (S.reparametrizeCapOfLinearIsometry A a ha).attaching y = S.attaching (a y) := rfl

theorem reparametrizeCapOfLinearIsometry_cap_eq_of_coe_eq
    (B : ThreeBall → ThreeBall) (hB : ∀ x : ThreeBall, (B x : ThreeSpace) = A x) (x : ThreeBall) :
    (S.reparametrizeCapOfLinearIsometry A a ha).cap x = S.cap (B x) := by
  change S.cap (S.capLinearIsometryDiffeomorph A x) = S.cap (B x)
  exact congrArg S.cap (Subtype.ext (hB x).symm)

theorem range_cap_reparametrizeCapOfLinearIsometry :
    range (S.reparametrizeCapOfLinearIsometry A a ha).cap = range S.cap :=
  S.range_cap_reparametrizeCap (S.capLinearIsometryDiffeomorph A) a
    (S.capLinearIsometryDiffeomorph_boundary A a ha)

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.StaticCapWitness

end

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/StaticCapWitnessReparametrization.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/PresentedStaticCapReparametrization.lean ======
section


set_option autoImplicit false
noncomputable section

open Set Function Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

namespace MetricCutCapEvent

variable {P Q : OrientedThreeStage.{u}} {t₀ t₁ : ℝ}
  (E : MetricCutCapEvent P Q t₀ t₁)
  {fixed : StaticCapScaffold} {D : ℝ} {m : ℕ} {η δ : ℝ} {order : ℕ}
  {neck : NormalizedNeck E.terminal.metric δ order}
  (b : E.RetainedBoundaryIndex)
  (S : StaticCapWitness neck fixed D m η)
  (K : Capping E.transition.trace.tubes E.capped.Carrier)
  (B : E.transition.trace.tubes.Boundary → ThreeBall ≃ₜ ThreeBall)
  (a : E.transition.trace.tubes.Boundary → Sphere 2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ Sphere 2)
  (hboundary : ∀ c y, B c (sphereToThreeBall y) = sphereToThreeBall (a c y))
  (hK : E.transition.trace.capping =
    K.reparametrizeCaps B (fun c => (a c).toHomeomorph) hboundary)
  (A : ThreeSpace ≃ₗᵢ[ℝ] ThreeSpace)
  (hB : ∀ x : ThreeBall, (B b.1 x : ThreeSpace) = A x)
  (inclusion : C(S.Output, Q.Carrier))
  (hinc : IsSmoothEmbedding ThreeModel ThreeModel ∞ inclusion)
  (hmetric : ∀ x V W, S.metric.inner x V W =
    E.outputMetric.inner (inclusion x)
      (mfderiv ThreeModel ThreeModel inclusion x V)
      (mfderiv ThreeModel ThreeModel inclusion x W))
  (hattach : (S.attaching : Sphere 2 → Sphere 2) = K.attaching b.1)
  (hcap : ∀ x : ThreeBall, E.transition.trace.presentation (K.cap b.1 x) =
    Sum.inl (inclusion (S.cap x)))
  (point : neckRetainedCollar δ → E.transition.trace.tubes.core)
  (hpoint : ∀ x (hx : x.1 ∈ neckBuffer δ), (point x).1 = (neck.chart ⟨x.1, hx⟩).1)
  (hretained : ∀ x, E.transition.trace.presentation (K.coreInclusion (point x)) =
    Sum.inl (inclusion (S.retained x)))

include hB hboundary in
private theorem sphere_reparametrization_coe (y : Sphere 2) : (a b.1 y : ThreeSpace) = A y := by
  have h := congrArg (fun x : ThreeBall => (x : ThreeSpace)) (hboundary b.1 y)
  rw [hB] at h
  exact h.symm

def PresentedStaticCap.ofReparametrizedCapping : PresentedStaticCap E fixed D m η b := by
  let ha := sphere_reparametrization_coe E b B a hboundary A hB
  let S' := S.reparametrizeCapOfLinearIsometry A (a b.1) ha
  refine
    { delta := δ
      order := order
      neck := neck
      witness := S'
      inclusion := inclusion
      inclusion_smooth := hinc
      inclusion_metric := hmetric
      cap_eq := ?_
      attaching_eq := ?_
      retainedPoint := fun x => ⟨point x, ?_⟩
      retained_point_eq := hpoint
      retained_eq := ?_ }
  · intro x
    rw [hK]
    change E.transition.trace.presentation (K.cap b.1 (B b.1 x)) =
      Sum.inl (inclusion (S'.cap x))
    rw [S.reparametrizeCapOfLinearIsometry_cap_eq_of_coe_eq A (a b.1) ha (B b.1) hB]
    exact hcap (B b.1 x)
  · funext y
    rw [hK]
    change S.attaching (a b.1 y) = K.attaching b.1 (a b.1 y)
    exact congrFun hattach (a b.1 y)
  · change ∃ q, E.transition.trace.presentation
      (E.transition.trace.capping.coreInclusion (point x)) = Sum.inl q
    refine ⟨inclusion (S.retained x), ?_⟩
    rw [hK]
    exact hretained x
  · intro x
    change E.transition.trace.presentation
        (E.transition.trace.capping.coreInclusion (point x)) =
      Sum.inl (inclusion (S.retained x))
    rw [hK]
    exact hretained x

@[simp] theorem PresentedStaticCap.ofReparametrizedCapping_cap (x : ThreeBall) :
    (PresentedStaticCap.ofReparametrizedCapping E b S K B a hboundary hK A hB inclusion hinc hmetric hattach hcap point hpoint hretained).witness.cap x = S.cap (B b.1 x) := by
  exact S.reparametrizeCapOfLinearIsometry_cap_eq_of_coe_eq A (a b.1)
    (sphere_reparametrization_coe E b B a hboundary A hB) (B b.1) hB x

@[simp] theorem PresentedStaticCap.ofReparametrizedCapping_metric :
    (PresentedStaticCap.ofReparametrizedCapping E b S K B a hboundary hK A hB inclusion hinc hmetric hattach hcap point hpoint hretained).witness.metric = S.metric := rfl

@[simp] theorem PresentedStaticCap.ofReparametrizedCapping_inclusion :
    (PresentedStaticCap.ofReparametrizedCapping E b S K B a hboundary hK A hB inclusion hinc hmetric hattach hcap point hpoint hretained).inclusion = inclusion := rfl

@[simp] theorem PresentedStaticCap.ofReparametrizedCapping_retained_point (x : neckRetainedCollar δ) :
    ((PresentedStaticCap.ofReparametrizedCapping E b S K B a hboundary hK A hB inclusion hinc hmetric hattach hcap point hpoint hretained).retainedPoint x).val = point x := rfl

end MetricCutCapEvent

variable (H : ObservedHistory.{u}) (i : Fin H.eventCount)
  {fixed : StaticCapScaffold} {D : ℝ} {m : ℕ} {η δ : ℝ} {order : ℕ}
  {neck : NormalizedNeck (H.event i).terminal.metric δ order}
  (b : (H.event i).RetainedBoundaryIndex)
  (S : StaticCapWitness neck fixed D m η)
  (K : Capping (H.event i).transition.trace.tubes (H.event i).capped.Carrier)
  (B : (H.event i).transition.trace.tubes.Boundary → ThreeBall ≃ₜ ThreeBall)
  (a : (H.event i).transition.trace.tubes.Boundary → Sphere 2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ Sphere 2)
  (hboundary : ∀ c y, B c (sphereToThreeBall y) = sphereToThreeBall (a c y))
  (hK : (H.event i).transition.trace.capping =
    K.reparametrizeCaps B (fun c => (a c).toHomeomorph) hboundary)
  (A : ThreeSpace ≃ₗᵢ[ℝ] ThreeSpace)
  (hB : ∀ x : ThreeBall, (B b.1 x : ThreeSpace) = A x)
  (inclusion : C(S.Output, (H.stage i.succ).Carrier))
  (hinc : IsSmoothEmbedding ThreeModel ThreeModel ∞ inclusion)
  (hmetric : ∀ x V W, S.metric.inner x V W =
    (H.event i).outputMetric.inner (inclusion x)
      (mfderiv ThreeModel ThreeModel inclusion x V)
      (mfderiv ThreeModel ThreeModel inclusion x W))
  (hattach : (S.attaching : Sphere 2 → Sphere 2) = K.attaching b.1)
  (hcap : ∀ x : ThreeBall, (H.event i).transition.trace.presentation (K.cap b.1 x) =
    Sum.inl (inclusion (S.cap x)))
  (point : neckRetainedCollar δ → (H.event i).transition.trace.tubes.core)
  (hpoint : ∀ x (hx : x.1 ∈ neckBuffer δ), (point x).1 = (neck.chart ⟨x.1, hx⟩).1)
  (hretained : ∀ x, (H.event i).transition.trace.presentation (K.coreInclusion (point x)) =
    Sum.inl (inclusion (S.retained x)))


def PresentedStaticCap.ofReparametrizedCapping : PresentedStaticCap H i fixed D m η b :=
  MetricCutCapEvent.PresentedStaticCap.ofReparametrizedCapping (H.event i) b S K B a hboundary hK A hB inclusion hinc hmetric hattach hcap point hpoint hretained

@[simp] theorem PresentedStaticCap.ofReparametrizedCapping_cap (x : ThreeBall) :
    (PresentedStaticCap.ofReparametrizedCapping H i b S K B a hboundary hK A hB inclusion hinc hmetric hattach hcap point hpoint hretained).witness.cap x = S.cap (B b.1 x) := by
  exact MetricCutCapEvent.PresentedStaticCap.ofReparametrizedCapping_cap (H.event i) b S K B a hboundary hK A hB inclusion hinc hmetric hattach hcap point hpoint hretained x

@[simp] theorem PresentedStaticCap.ofReparametrizedCapping_metric :
    (PresentedStaticCap.ofReparametrizedCapping H i b S K B a hboundary hK A hB inclusion hinc hmetric hattach hcap point hpoint hretained).witness.metric = S.metric := rfl

@[simp] theorem PresentedStaticCap.ofReparametrizedCapping_inclusion :
    (PresentedStaticCap.ofReparametrizedCapping H i b S K B a hboundary hK A hB inclusion hinc hmetric hattach hcap point hpoint hretained).inclusion = inclusion := rfl

@[simp] theorem PresentedStaticCap.ofReparametrizedCapping_retained_point (x : neckRetainedCollar δ) :
    ((PresentedStaticCap.ofReparametrizedCapping H i b S K B a hboundary hK A hB inclusion hinc hmetric hattach hcap point hpoint hretained).retainedPoint x).val = point x := rfl

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/PresentedStaticCapReparametrization.lean ======
