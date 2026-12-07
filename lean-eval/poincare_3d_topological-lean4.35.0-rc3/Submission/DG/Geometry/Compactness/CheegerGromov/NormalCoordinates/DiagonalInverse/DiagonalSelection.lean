-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Compactness/CheegerGromov/NormalCoordinates/Metric/Subsequence.lean, DifferentialGeometry/Geometry/Compactness/CheegerGromov/NormalCoordinates/Metric/Convergence.lean, DifferentialGeometry/Geometry/Compactness/CheegerGromov/NormalCoordinates/DiagonalInverse/DiagonalSelection.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Calculus.Compactness.BilinearForm
import Submission.DG.Analysis.Calculus.MapConvergence.SmoothInverseOn
import Submission.DG.Geometry.Compactness.CheegerGromov.NormalCoordinates.Metric.Bounds
import Submission.DG.Geometry.Compactness.CheegerGromov.Gluing.MetricCompactness.Assumptions
import Submission.DG.Analysis.Calculus.MapConvergence.Composition
import Submission.DG.Geometry.Compactness.CheegerGromov.CenterOfMass.Construction.Branch
import Submission.DG.Geometry.Compactness.CheegerGromov.NormalCoordinates.ChartFamily
import Submission.DG.Geometry.Compactness.CheegerGromov.NormalCoordinates.DiagonalInverse.Convergence

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/NormalCoordinates/Metric/Subsequence.lean ======
section

open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry
namespace CheegerGromovCompactness

open Filter Topology

section HCGNormalCoord

open Bundle
open scoped Manifold ContDiff Bundle
open DifferentialGeometry.Geometry.Riemannian

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E]
variable [NormedSpace Real E] [FiniteDimensional Real E]
variable [NeZero (Module.finrank Real E)] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]

omit [NeZero (Module.finrank ℝ E)] in
theorem exists_normal_coord_metric_limit_subsequence
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (input : NormalCoordMetricBounds (I := I) X)
    (c : ∀ k : ℕ, (X.obj k).M)
    {U : Set E} (hU : IsOpen U)
    (hdom : ∀ k, U ⊆ Metric.ball (0 : E) (input.radius k (c k)))
    (hsub : ∀ k,
      letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
      letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
      letI : T2Space (TangentBundle I (X.obj k).M) := (X.obj k).t2TangentBundle
      U ⊆ Metric.ball (0 : E) (expMapC2Radius (I := I) (X.obj k).metric (c k))) :
    ∃ (φ : ℕ → ℕ) (gInf : E → (E →L[ℝ] E →L[ℝ] ℝ)),
      StrictMono φ ∧ ContDiffOn ℝ (⊤ : ℕ∞) gInf U ∧
        MapCInfConvergenceOnCompacts U
          (fun k => normalCoordMetric (I := I) (X.obj (φ k)) (c (φ k))) gInf ∧
        ∀ z ∈ U, ∀ v : E,
          (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ gInf z v v ∧ gInf z v v ≤ 2 * ‖v‖ ^ 2 :=
  exists_smooth_bilinear_form_limit_subsequence_on hU
    (fun k => normalCoordMetric (I := I) (X.obj k) (c k))
    (normal_coord_metric_cont_diff_on_of_subset_exp_ball (I := I) c hsub)
    (fun r _K _hKcpt hKU =>
      ⟨input.metricC r, fun k z hz => input.metric_deriv k r (c k) z (hdom k (hKU hz))⟩)
    (1 / 2) 2
    (fun k z hz v => input.metric_equiv k (c k) z (hdom k hz) v)

omit [NeZero (Module.finrank ℝ E)] in
theorem exists_finite_normal_coord_metric_limit_subsequence
    {ι : Type*} [Fintype ι]
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (input : NormalCoordMetricBounds (I := I) X)
    (c : ι → ∀ k : Nat, (X.obj k).M)
    {U : Set E} (hU : IsOpen U)
    (hdom : ∀ k i, U ⊆ Metric.ball (0 : E) (input.radius k (c i k)))
    (hsub : ∀ k i,
      letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
      letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
      letI : T2Space (TangentBundle I (X.obj k).M) :=
        (X.obj k).t2TangentBundle
      U ⊆ Metric.ball (0 : E)
        (expMapC2Radius (I := I) (X.obj k).metric (c i k))) :
    ∃ (phi : Nat → Nat)
        (gInf : E → (ι → (E →L[Real] E →L[Real] Real))),
      StrictMono phi ∧
      ContDiffOn Real (∞ : WithTop ℕ∞) gInf U ∧
      MapCInfConvergenceOnCompacts U
        (fun k z i ↦ normalCoordMetric (I := I) (X.obj (phi k))
          (c i (phi k)) z) gInf ∧
      ∀ z ∈ U, ∀ i v,
        (1 / 2 : Real) * ‖v‖ ^ 2 ≤ gInf z i v v ∧
          gInf z i v v ≤ 2 * ‖v‖ ^ 2 := by
  classical
  let gLocal : Nat → E → (ι → (E →L[Real] E →L[Real] Real)) :=
    fun k z i ↦ normalCoordMetric (I := I) (X.obj k) (c i k) z
  have hsmooth_comp : ∀ k i, ContDiffOn Real (∞ : WithTop ℕ∞)
      (fun z ↦ gLocal k z i) U := by
    intro k i
    exact normal_coord_metric_cont_diff_on_of_subset_exp_ball
      (I := I) (fun n ↦ c i n) (fun n ↦ hsub n i) k
  have hsmooth : ∀ k, ContDiffOn Real (∞ : WithTop ℕ∞) (gLocal k) U :=
    fun k ↦ contDiffOn_pi.mpr (hsmooth_comp k)
  have hbdd_comp : ∀ i,
      iteratedFDerivBoundsOnCompactsWithin U (fun k z ↦ gLocal k z i) := by
    intro i r K hK hKU
    exact ⟨input.metricC r, fun k z hz ↦
      input.metric_deriv k r (c i k) z (hdom k i (hKU hz))⟩
  have hbdd : iteratedFDerivBoundsOnCompactsWithin U gLocal :=
    iteratedFDerivBoundsOnCompactsWithin.pi hU hsmooth_comp hbdd_comp
  obtain ⟨phi, gInf, hphi, hginf, hconv⟩ :=
    exists_cInf_subseq_on hU gLocal hsmooth hbdd
  refine ⟨phi, gInf, hphi, hginf, hconv, ?_⟩
  intro z hz i v
  have htendAll : Tendsto (fun k ↦ gLocal (phi k) z) atTop (nhds (gInf z)) :=
    tendsto_of_cInf hconv hz
  have htend : Tendsto (fun k ↦ gLocal (phi k) z i) atTop
      (nhds (gInf z i)) := (tendsto_pi_nhds.mp htendAll) i
  have heval : Continuous
      (fun A : E →L[Real] E →L[Real] Real ↦ A v v) := by
    fun_prop
  have htendv : Tendsto (fun k ↦ gLocal (phi k) z i v v) atTop
      (nhds (gInf z i v v)) := (heval.tendsto _).comp htend
  exact ⟨
    ge_of_tendsto htendv (Filter.Eventually.of_forall fun k ↦
      (input.metric_equiv (phi k) (c i (phi k)) z
        (hdom (phi k) i hz) v).1),
    le_of_tendsto htendv (Filter.Eventually.of_forall fun k ↦
      (input.metric_equiv (phi k) (c i (phi k)) z
        (hdom (phi k) i hz) v).2)⟩

end HCGNormalCoord

end CheegerGromovCompactness
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/NormalCoordinates/Metric/Subsequence.lean ======

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/NormalCoordinates/Metric/Convergence.lean ======
section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

set_option autoImplicit false

noncomputable section

open Filter Set Topology
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry
namespace CheegerGromovCompactness

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]

namespace MetricCompactnessAssumptions

theorem exists_live_metric
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (inp : MetricCompactnessAssumptions (I := I) X)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData inp.decay inp.D P) (r : Real) :
    let R := 2 * inp.decay.lambda inp.D 0 * (inp.pack.A r : Real)
    ∃ (psi : Nat → Nat)
        (gInf : E →
          (LiveSlot L inp.pack r → (E →L[Real] E →L[Real] Real))),
      StrictMono psi ∧
      (∀ k (alpha : LiveSlot L inp.pack r),
        inp.decay.dist (L.φ (psi k))
          (seqCenterD inp.decay P L (psi k) (alpha.1 : Nat))
          (X.obj (L.φ (psi k))).basepoint ≤ R) ∧
      ContDiffOn Real (∞ : WithTop ℕ∞) gInf
        (Metric.ball 0 (inp.normalRadius.phaseRadius R)) ∧
      MapCInfConvergenceOnCompacts
        (Metric.ball 0 (inp.normalRadius.phaseRadius R))
        (fun k z alpha ↦ normalCoordMetric (I := I)
          (X.obj (L.φ (psi k)))
          (seqCenterD inp.decay P L (psi k) (alpha.1 : Nat)) z)
        gInf ∧
      (∀ k, ContDiffOn Real (∞ : WithTop ℕ∞)
        (fun z (alpha : LiveSlot L inp.pack r) ↦ normalCoordMetric (I := I)
          (X.obj (L.φ (psi k)))
          (seqCenterD inp.decay P L (psi k) (alpha.1 : Nat)) z)
        (Metric.ball 0 (inp.normalRadius.phaseRadius R))) ∧
      ∀ z ∈ Metric.ball (0 : E) (inp.normalRadius.phaseRadius R),
        ∀ alpha v,
          (1 / 2 : Real) * ‖v‖ ^ 2 ≤ gInf z alpha v v ∧
            gInf z alpha v v ≤ 2 * ‖v‖ ^ 2 := by
  classical
  let R : Real := 2 * inp.decay.lambda inp.D 0 * (inp.pack.A r : Real)
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (liveCenters_cage inp.decay inp.divisor_pos P inp.realizes L inp.pack r)
  let shift : Nat → Nat := fun k ↦ k + N
  have hshift : StrictMono shift := by
    intro a b hab
    exact Nat.add_lt_add_right hab N
  let index : Nat → Nat := fun k ↦ L.φ (shift k)
  let X' : PointedRiemannianSeq.{u, uE, uH} (I := I) := X.subseq index
  let input' : NormalCoordMetricBounds (I := I) X' :=
    inp.normalBounds.subseq index
  let c : LiveSlot L inp.pack r → ∀ k : Nat, (X'.obj k).M :=
    fun alpha k ↦ seqCenterD inp.decay P L (shift k) (alpha.1 : Nat)
  have hcenter : ∀ k alpha,
      inp.decay.dist (index k) (c alpha k) (X'.obj k).basepoint ≤ R := by
    intro k alpha
    exact hN (shift k) (by simp only [shift]; omega) alpha
  have hdom : ∀ k alpha,
      Metric.ball (0 : E) (inp.normalRadius.phaseRadius R) ⊆
        Metric.ball 0 (input'.radius k (c alpha k)) := by
    intro k alpha
    with_unfolding_all
      exact inp.normalRadius.phaseRadius_metric (hcenter k alpha)
  have hsub : ∀ k alpha,
      letI : TopologicalSpace (X'.obj k).M := (X'.obj k).topology
      letI : ChartedSpace H (X'.obj k).M := (X'.obj k).charted
      letI : IsManifold I ∞ (X'.obj k).M := (X'.obj k).smooth
      letI : T2Space (TangentBundle I (X'.obj k).M) :=
        (X'.obj k).t2TangentBundle
      Metric.ball (0 : E) (inp.normalRadius.phaseRadius R) ⊆
        Metric.ball 0
        (Geometry.Riemannian.expMapC2Radius
            (I := I) (X'.obj k).metric (c alpha k)) := by
    intro k alpha
    let : TopologicalSpace (X'.obj k).M := (X'.obj k).topology
    let : ChartedSpace H (X'.obj k).M := (X'.obj k).charted
    let : IsManifold I ∞ (X'.obj k).M := (X'.obj k).smooth
    let : T2Space (TangentBundle I (X'.obj k).M) :=
      (X'.obj k).t2TangentBundle
    have hquarter := inp.normalRadius.phaseRadius_exp (hcenter k alpha)
    have hquarter' : Metric.ball (0 : E) (inp.normalRadius.phaseRadius R) ⊆
        Metric.ball 0 (Geometry.Riemannian.expMapC2Radius
          (I := I) (X'.obj k).metric (c alpha k) / 4) := by
      simpa only [X', PointedRiemannianSeq.subseq] using hquarter
    exact hquarter'.trans (Metric.ball_subset_ball (by
      nlinarith [Geometry.Riemannian.expMapC2Radius_pos
        (I := I) (X'.obj k).metric (c alpha k)]))
  obtain ⟨phi, gInf, hphi, hgInf, hconv, hequiv⟩ :=
    exists_finite_normal_coord_metric_limit_subsequence (I := I) input' c Metric.isOpen_ball hdom hsub
  let psi : Nat → Nat := fun k ↦ shift (phi k)
  have hpsi : StrictMono psi := hshift.comp hphi
  refine ⟨psi, gInf, hpsi, ?_, hgInf, ?_, ?_, hequiv⟩
  · intro k alpha
    simpa only [psi, c, index, X', PointedRiemannianSeq.subseq] using
      hcenter (phi k) alpha
  · simpa only [psi, X', input', index, c, PointedRiemannianSeq.subseq] using hconv
  · intro k
    refine contDiffOn_pi.mpr fun alpha ↦ ?_
    simpa only [psi, X', input', index, c, PointedRiemannianSeq.subseq] using
      (normal_coord_metric_cont_diff_on_exp_ball
        (I := I) (X'.obj (phi k)) (c alpha (phi k))).mono (hsub (phi k) alpha)

theorem exists_slot_metric
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (inp : MetricCompactnessAssumptions (I := I) X)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData inp.decay inp.D P) (r : Real) :
    ∃ (psi : Nat → Nat)
        (gInf : LiveSlot L inp.pack r →
          E → (E →L[Real] E →L[Real] Real)),
      StrictMono psi ∧
      (∀ n (alpha : LiveSlot L inp.pack r),
        inp.decay.dist (L.φ (psi n))
          (seqCenterD inp.decay P L (psi n) (alpha.1 : Nat))
          (X.obj (L.φ (psi n))).basepoint ≤
            L.rInf (alpha.1 : Nat) + 1) ∧
      ∀ alpha : LiveSlot L inp.pack r,
        let Ralpha := L.rInf (alpha.1 : Nat) + 1
        let Ualpha := Metric.ball (0 : E)
          (inp.normalRadius.phaseRadius Ralpha)
        ContDiffOn Real (∞ : WithTop ℕ∞) (gInf alpha) Ualpha ∧
        MapCInfConvergenceOnCompacts Ualpha
          (fun n => normalCoordMetric (I := I)
            (X.obj (L.φ (psi n)))
            (seqCenterD inp.decay P L (psi n) (alpha.1 : Nat)))
          (gInf alpha) ∧
        ∀ z ∈ Ualpha, ∀ v : E,
          (1 / 2 : Real) * ‖v‖ ^ 2 ≤ gInf alpha z v v ∧
            gInf alpha z v v ≤ 2 * ‖v‖ ^ 2 := by
  classical
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (liveCenters_rInf inp.decay P inp.realizes L inp.pack r)
  let shift : Nat → Nat := fun n => n + N
  have hshift : StrictMono shift := by
    intro a b hab
    exact Nat.add_lt_add_right hab N
  let U : LiveSlot L inp.pack r → Set E := fun alpha =>
    Metric.ball 0
      (inp.normalRadius.phaseRadius (L.rInf (alpha.1 : Nat) + 1))
  let Φ : LiveSlot L inp.pack r → Nat → E →
      (E →L[Real] E →L[Real] Real) := fun alpha n z =>
    normalCoordMetric (I := I) (X.obj (L.φ (shift n)))
      (seqCenterD inp.decay P L (shift n) (alpha.1 : Nat)) z
  let Q : LiveSlot L inp.pack r →
      (E → (E →L[Real] E →L[Real] Real)) → Prop := fun alpha g =>
    ContDiffOn Real (∞ : WithTop ℕ∞) g (U alpha) ∧
      ∀ z ∈ U alpha, ∀ v : E,
        (1 / 2 : Real) * ‖v‖ ^ 2 ≤ g z v v ∧
          g z v v ≤ 2 * ‖v‖ ^ 2
  have hstep : ∀ alpha (τ : Nat → Nat), StrictMono τ →
      ∃ (σ : Nat → Nat) (g : E → (E →L[Real] E →L[Real] Real)),
        StrictMono σ ∧
        MapCInfConvergenceOnCompacts (U alpha)
          (fun n => Φ alpha (τ (σ n))) g ∧ Q alpha g := by
    intro alpha τ hτ
    let index : Nat → Nat := fun n => L.φ (shift (τ n))
    let X' : PointedRiemannianSeq.{u, uE, uH} (I := I) := X.subseq index
    let input' : NormalCoordMetricBounds (I := I) X' :=
      inp.normalBounds.subseq index
    let c : ∀ n : Nat, (X'.obj n).M := fun n =>
      seqCenterD inp.decay P L (shift (τ n)) (alpha.1 : Nat)
    have hcenter : ∀ n,
        inp.decay.dist (index n) (c n) (X'.obj n).basepoint ≤
          L.rInf (alpha.1 : Nat) + 1 := by
      intro n
      have hn : N ≤ shift (τ n) := by simp only [shift]; omega
      exact (hN (shift (τ n)) hn alpha).le
    have hdom : ∀ n, U alpha ⊆
        Metric.ball (0 : E) (input'.radius n (c n)) := by
      intro n
      with_unfolding_all
        exact inp.normalRadius.phaseRadius_metric (hcenter n)
    have hsub : ∀ n,
        letI : TopologicalSpace (X'.obj n).M := (X'.obj n).topology
        letI : ChartedSpace H (X'.obj n).M := (X'.obj n).charted
        letI : IsManifold I ∞ (X'.obj n).M := (X'.obj n).smooth
        letI : T2Space (TangentBundle I (X'.obj n).M) :=
          (X'.obj n).t2TangentBundle
        U alpha ⊆ Metric.ball (0 : E)
          (Geometry.Riemannian.expMapC2Radius
            (I := I) (X'.obj n).metric (c n)) := by
      intro n
      let : TopologicalSpace (X'.obj n).M := (X'.obj n).topology
      let : ChartedSpace H (X'.obj n).M := (X'.obj n).charted
      let : IsManifold I ∞ (X'.obj n).M := (X'.obj n).smooth
      let : T2Space (TangentBundle I (X'.obj n).M) :=
        (X'.obj n).t2TangentBundle
      have hquarter := inp.normalRadius.phaseRadius_exp (hcenter n)
      have hquarter' : U alpha ⊆ Metric.ball (0 : E)
          (Geometry.Riemannian.expMapC2Radius
            (I := I) (X'.obj n).metric (c n) / 4) := by
        simpa only [U, X', index, c, PointedRiemannianSeq.subseq] using hquarter
      exact hquarter'.trans (Metric.ball_subset_ball (by
        nlinarith [Geometry.Riemannian.expMapC2Radius_pos
          (I := I) (X'.obj n).metric (c n)]))
    obtain ⟨σ, g, hσ, hg, hconv, hequiv⟩ :=
      exists_normal_coord_metric_limit_subsequence (I := I) input' c Metric.isOpen_ball hdom hsub
    refine ⟨σ, g, hσ, ?_, ?_, hequiv⟩
    · simpa only [Φ, X', input', index, c, PointedRiemannianSeq.subseq] using hconv
    · simpa only [Q] using hg
  obtain ⟨psi0, hpsi0, hall⟩ :=
    exists_cInf_finite U Φ Q hstep
  choose gInf hconv hQ using hall
  let psi : Nat → Nat := shift ∘ psi0
  refine ⟨psi, gInf, hshift.comp hpsi0, ?_, ?_⟩
  · intro n alpha
    have hn : N ≤ shift (psi0 n) := by simp only [shift]; omega
    simpa only [psi, Function.comp_apply] using
      (hN (shift (psi0 n)) hn alpha).le
  intro alpha
  have hconvAlpha := hconv alpha
  have hQAlpha := hQ alpha
  dsimp only [Q] at hQAlpha
  refine ⟨?_, ?_, ?_⟩
  · simpa only [U] using hQAlpha.1
  · simpa only [U, Φ, psi, Function.comp_apply] using hconvAlpha
  · simpa only [U] using hQAlpha.2

end MetricCompactnessAssumptions
end CheegerGromovCompactness
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/NormalCoordinates/Metric/Convergence.lean ======

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/NormalCoordinates/DiagonalInverse/DiagonalSelection.lean ======
section


set_option autoImplicit false

noncomputable section

open Filter Set
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry
namespace CheegerGromovCompactness

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]

namespace MetricCompactnessAssumptions

theorem exists_live_diag
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (inp : MetricCompactnessAssumptions (I := I) X)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData inp.decay inp.D P) (r : Real)
    (hcomplete : SeqMetricComplete (I := I) X)
    (hconn : ∀ k,
      letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      ConnectedSpace (X.obj k).M) :
    let R := 2 * inp.decay.lambda inp.D 0 * (inp.pack.A r : Real)
    ∃ (psi : Nat → Nat)
        (gInf : E →
          (LiveSlot L inp.pack r → (E →L[Real] E →L[Real] Real)))
        (qStage qInf : LiveSlot L inp.pack r → NNReal)
        (deltaStage deltaInf : LiveSlot L inp.pack r → Real)
        (e : LiveSlot L inp.pack r →
          Nat → OpenPartialHomeomorph (E × E) (E × E))
        (eInf : LiveSlot L inp.pack r →
          OpenPartialHomeomorph (E × E) (E × E)),
      StrictMono psi ∧
      (∀ k (alpha : LiveSlot L inp.pack r),
        inp.decay.dist (L.φ (psi k))
          (seqCenterD inp.decay P L (psi k) (alpha.1 : Nat))
          (X.obj (L.φ (psi k))).basepoint ≤ R) ∧
      ContDiffOn Real (∞ : WithTop ℕ∞) gInf
        (Metric.ball 0 (inp.normalRadius.phaseRadius R)) ∧
      MapCInfConvergenceOnCompacts
        (Metric.ball 0 (inp.normalRadius.phaseRadius R))
        (fun k z alpha ↦ normalCoordMetric (I := I)
          (X.obj (L.φ (psi k)))
          (seqCenterD inp.decay P L (psi k) (alpha.1 : Nat)) z)
        gInf ∧
      (∀ k, ContDiffOn Real (∞ : WithTop ℕ∞)
        (fun z (alpha : LiveSlot L inp.pack r) ↦ normalCoordMetric (I := I)
          (X.obj (L.φ (psi k)))
          (seqCenterD inp.decay P L (psi k) (alpha.1 : Nat)) z)
        (Metric.ball 0 (inp.normalRadius.phaseRadius R))) ∧
      (∀ z ∈ Metric.ball (0 : E) (inp.normalRadius.phaseRadius R),
        ∀ alpha v,
          (1 / 2 : Real) * ‖v‖ ^ 2 ≤ gInf z alpha v v ∧
            gInf z alpha v v ≤ 2 * ‖v‖ ^ 2) ∧
      let index : Nat → Nat := fun k ↦ L.φ (psi k)
      let Xpsi : PointedRiemannianSeq.{u, uE, uH} (I := I) := X.subseq index
      let c : LiveSlot L inp.pack r → ∀ k : Nat, (Xpsi.obj k).M :=
        fun alpha k ↦ seqCenterD inp.decay P L (psi k) (alpha.1 : Nat)
      ∀ alpha,
        HasDiagPairConvergence (I := I) (hcomplete.subseq index)
          (PointedRiemannianSeq.connected_subseq hconn index)
          (c alpha) (qStage alpha) (qInf alpha)
          (deltaStage alpha) (deltaInf alpha) (e alpha) (eInf alpha) := by
  classical
  dsimp only
  have hmetricData := inp.exists_live_metric P L r
  rcases hmetricData with
    ⟨psi, gInf, hpsi, hcenter, hgInf, hconv, hstage, hequiv⟩
  let index : Nat → Nat := fun k ↦ L.φ (psi k)
  let Xpsi : PointedRiemannianSeq.{u, uE, uH} (I := I) := X.subseq index
  let c : LiveSlot L inp.pack r → ∀ k : Nat, (Xpsi.obj k).M :=
    fun alpha k ↦ seqCenterD inp.decay P L (psi k) (alpha.1 : Nat)
  have hpair : ∀ alpha,
      ∃ (qStage qInf : NNReal) (deltaStage deltaInf : Real)
          (e : Nat → OpenPartialHomeomorph (E × E) (E × E))
          (eInf : OpenPartialHomeomorph (E × E) (E × E)),
        HasDiagPairConvergence (I := I) (hcomplete.subseq index)
          (PointedRiemannianSeq.connected_subseq hconn index)
          (c alpha) qStage qInf deltaStage deltaInf e eInf := by
    intro alpha
    have hc : ∀ k,
        (inp.decay.subseq index).dist k (c alpha k)
          (Xpsi.obj k).basepoint ≤
            2 * inp.decay.lambda inp.D 0 * (inp.pack.A r : Real) := by
      intro k
      simpa only [index, Xpsi, c, InjectivityRadiusDecay.subseq,
        PointedRiemannianSeq.subseq] using hcenter k alpha
    have hgInfAlpha : ContDiffOn Real (∞ : WithTop ℕ∞)
        (fun z ↦ gInf z alpha)
        (Metric.ball 0 (inp.normalRadius.phaseRadius
          (2 * inp.decay.lambda inp.D 0 * (inp.pack.A r : Real)))) :=
      contDiffOn_pi.mp hgInf alpha
    have hgInfAlphaLo : ∀ z ∈ Metric.ball (0 : E)
        (inp.normalRadius.phaseRadius
          (2 * inp.decay.lambda inp.D 0 * (inp.pack.A r : Real))),
        ∀ v : E, (1 / 2 : Real) * ‖v‖ ^ 2 ≤ gInf z alpha v v :=
      fun z hz v ↦ (hequiv z hz alpha v).1
    have hgInfAlphaConvergence : MapCInfConvergenceOnCompacts
        (Metric.ball 0 (inp.normalRadius.phaseRadius
          (2 * inp.decay.lambda inp.D 0 * (inp.pack.A r : Real))))
        (fun k ↦ normalCoordMetric (I := I) (Xpsi.obj k) (c alpha k))
        (fun z ↦ gInf z alpha) := by
      simpa only [index, Xpsi, c, PointedRiemannianSeq.subseq] using
        (mapCInf_apply Metric.isOpen_ball hconv hstage hgInf alpha)
    simpa only [MetricCompactnessAssumptions.subseq, NormalRadiusProfile.subseq,
        InjectivityRadiusDecay.subseq, NormalCoordMetricBounds.subseq,
        NormalRadiusProfile.phaseRadius] using
      (inp.normalRadius.subseq index).exists_diagPair_convergence
        (hcomplete.subseq index)
        (PointedRiemannianSeq.connected_subseq hconn index)
        (2 * inp.decay.lambda inp.D 0 * (inp.pack.A r : Real)) (c alpha) hc
        hgInfAlpha hgInfAlphaLo hgInfAlphaConvergence
  choose qStage qInf deltaStage deltaInf e eInf hpair using hpair
  refine ⟨psi, gInf, qStage, qInf, deltaStage, deltaInf, e, eInf,
    hpsi, hcenter, hgInf, hconv, hstage, hequiv, ?_⟩
  simpa only [index, Xpsi, c] using hpair

theorem exists_slot_diag
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (inp : MetricCompactnessAssumptions (I := I) X)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData inp.decay inp.D P) (r : Real)
    (hcomplete : SeqMetricComplete (I := I) X)
    (hconn : ∀ k,
      letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      ConnectedSpace (X.obj k).M)
    (q : LiveSlot L inp.pack r → NNReal)
    (hq : ∀ alpha, 0 < q alpha)
    (hqWide : ∀ alpha,
      6 * (q alpha : Real) < inp.normalRadius.phaseRadius
        (L.rInf (alpha.1 : Nat) + 1))
    (hqAcc : ∀ alpha,
      3 * inp.normalBounds.metricC 1 * (2 * (q alpha : Real)) ^ 2 ≤
        (2 / 3 : Real) * (q alpha : Real))
    (herr : ∀ alpha,
      PhaseFlow.phaseErr (normalPhaseK inp.normalBounds (2 * q alpha)) <
        ‖((PhaseFlow.freeDiagCLE (E := E)).symm :
          (E × E) →L[Real] (E × E))‖₊⁻¹)
    (hinvErr : ∀ alpha,
      ‖((PhaseFlow.freeDiagCLE (E := E)).symm :
          (E × E) →L[Real] (E × E))‖₊ *
          (‖((PhaseFlow.freeDiagCLE (E := E)).symm :
              (E × E) →L[Real] (E × E))‖₊⁻¹ -
            PhaseFlow.phaseErr
              (normalPhaseK inp.normalBounds (2 * q alpha)))⁻¹ *
          PhaseFlow.phaseErr
            (normalPhaseK inp.normalBounds (2 * q alpha)) < 1 / 24) :
    ∃ (psi : Nat → Nat)
        (gInf : LiveSlot L inp.pack r →
          E → (E →L[Real] E →L[Real] Real))
        (deltaStage deltaInf : LiveSlot L inp.pack r → Real)
        (e : LiveSlot L inp.pack r →
          Nat → OpenPartialHomeomorph (E × E) (E × E))
        (eInf : LiveSlot L inp.pack r →
          OpenPartialHomeomorph (E × E) (E × E)),
      StrictMono psi ∧
      (∀ n (alpha : LiveSlot L inp.pack r),
        inp.decay.dist (L.φ (psi n))
          (seqCenterD inp.decay P L (psi n) (alpha.1 : Nat))
          (X.obj (L.φ (psi n))).basepoint ≤
            L.rInf (alpha.1 : Nat) + 1) ∧
      (∀ alpha : LiveSlot L inp.pack r,
        let Ralpha := L.rInf (alpha.1 : Nat) + 1
        let Ualpha := Metric.ball (0 : E)
          (inp.normalRadius.phaseRadius Ralpha)
        ContDiffOn Real (∞ : WithTop ℕ∞) (gInf alpha) Ualpha ∧
        MapCInfConvergenceOnCompacts Ualpha
          (fun n => normalCoordMetric (I := I)
            (X.obj (L.φ (psi n)))
            (seqCenterD inp.decay P L (psi n) (alpha.1 : Nat)))
          (gInf alpha) ∧
        ∀ z ∈ Ualpha, ∀ v : E,
          (1 / 2 : Real) * ‖v‖ ^ 2 ≤ gInf alpha z v v ∧
            gInf alpha z v v ≤ 2 * ‖v‖ ^ 2) ∧
      let index : Nat → Nat := fun n => L.φ (psi n)
      let Xpsi : PointedRiemannianSeq.{u, uE, uH} (I := I) := X.subseq index
      let c : LiveSlot L inp.pack r → ∀ n : Nat, (Xpsi.obj n).M :=
        fun alpha n => seqCenterD inp.decay P L (psi n) (alpha.1 : Nat)
      ∀ alpha,
        HasDiagPairConvergence (I := I) (hcomplete.subseq index)
          (PointedRiemannianSeq.connected_subseq hconn index)
          (c alpha) (q alpha) (q alpha / 2)
          (deltaStage alpha) (deltaInf alpha) (e alpha) (eInf alpha) ∧
        ∀ n, NormalDiagFence (I := I) (Xpsi.obj n) (c alpha n)
          (q alpha) (e alpha n) := by
  classical
  have hmetricData := inp.exists_slot_metric P L r
  rcases hmetricData with ⟨psi, gInf, hpsi, hcenter, hmetric⟩
  let index : Nat → Nat := fun n => L.φ (psi n)
  let Xpsi : PointedRiemannianSeq.{u, uE, uH} (I := I) := X.subseq index
  let c : LiveSlot L inp.pack r → ∀ n : Nat, (Xpsi.obj n).M :=
    fun alpha n => seqCenterD inp.decay P L (psi n) (alpha.1 : Nat)
  have hpair : ∀ alpha,
      ∃ (deltaStage deltaInf : Real)
          (e : Nat → OpenPartialHomeomorph (E × E) (E × E))
          (eInf : OpenPartialHomeomorph (E × E) (E × E)),
        HasDiagPairConvergence (I := I) (hcomplete.subseq index)
          (PointedRiemannianSeq.connected_subseq hconn index)
          (c alpha) (q alpha) (q alpha / 2)
          deltaStage deltaInf e eInf ∧
        ∀ n, NormalDiagFence (I := I) (Xpsi.obj n) (c alpha n)
          (q alpha) (e n) := by
    intro alpha
    let Ralpha : Real := L.rInf (alpha.1 : Nat) + 1
    have hc : ∀ n,
        (inp.decay.subseq index).dist n (c alpha n)
          (Xpsi.obj n).basepoint ≤ Ralpha := by
      intro n
      simpa only [Ralpha, index, Xpsi, c, InjectivityRadiusDecay.subseq,
        PointedRiemannianSeq.subseq] using hcenter n alpha
    have hm := hmetric alpha
    dsimp only at hm
    have hgInfLo : ∀ z ∈ Metric.ball (0 : E)
        (inp.normalRadius.phaseRadius Ralpha), ∀ v : E,
          (1 / 2 : Real) * ‖v‖ ^ 2 ≤ gInf alpha z v v :=
      fun z hz v => (hm.2.2 z hz v).1
    have hgConvergence : MapCInfConvergenceOnCompacts
        (Metric.ball (0 : E) (inp.normalRadius.phaseRadius Ralpha))
        (fun n => normalCoordMetric (I := I) (Xpsi.obj n) (c alpha n))
        (gInf alpha) := by
      simpa only [Ralpha, index, Xpsi, c, PointedRiemannianSeq.subseq] using hm.2.1
    simpa only [Ralpha, NormalRadiusProfile.subseq,
        InjectivityRadiusDecay.subseq, NormalCoordMetricBounds.subseq,
        NormalRadiusProfile.phaseRadius] using
      (inp.normalRadius.subseq index).exists_diagPair_at
        (hcomplete.subseq index)
        (PointedRiemannianSeq.connected_subseq hconn index)
        Ralpha (c alpha) hc (q alpha) (hq alpha) (hqWide alpha)
        (hqAcc alpha) (herr alpha) (hinvErr alpha)
        hm.1 hgInfLo hgConvergence
  choose deltaStage deltaInf e eInf hpair using hpair
  exact ⟨psi, gInf, deltaStage, deltaInf, e, eInf,
    hpsi, hcenter, hmetric, hpair⟩

theorem exists_diagonal_subsequence_of_eventually
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (inp : MetricCompactnessAssumptions (I := I) X)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData inp.decay inp.D P) (r : Real)
    (hcomplete : SeqMetricComplete (I := I) X)
    (hconn : ∀ k,
      letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      ConnectedSpace (X.obj k).M)
    (aMin : Real)
    (q : LiveSlot L inp.pack r → NNReal)
    (δ : LiveSlot L inp.pack r → Real)
    (hq : ∀ alpha, 0 < q alpha)
    (hδ : ∀ alpha, 0 < δ alpha)
    (hqWide : ∀ alpha,
      6 * (q alpha : Real) < inp.normalRadius.phaseRadius
        (L.rInf (alpha.1 : Nat) + 1))
    (hqAcc : ∀ alpha,
      3 * inp.normalBounds.metricC 1 * (2 * (q alpha : Real)) ^ 2 ≤
        (2 / 3 : Real) * (q alpha : Real))
    (herr : ∀ alpha,
      PhaseFlow.phaseErr (normalPhaseK inp.normalBounds (2 * q alpha)) <
        ‖((PhaseFlow.freeDiagCLE (E := E)).symm :
          (E × E) →L[Real] (E × E))‖₊⁻¹)
    (hinvErr : ∀ alpha,
      ‖((PhaseFlow.freeDiagCLE (E := E)).symm :
          (E × E) →L[Real] (E × E))‖₊ *
          (‖((PhaseFlow.freeDiagCLE (E := E)).symm :
              (E × E) →L[Real] (E × E))‖₊⁻¹ -
            PhaseFlow.phaseErr
              (normalPhaseK inp.normalBounds (2 * q alpha)))⁻¹ *
          PhaseFlow.phaseErr
            (normalPhaseK inp.normalBounds (2 * q alpha)) < 1 / 24)
    (hbranch : Filter.Eventually
      (fun n ↦ HasControlledLiveNormalBranches (I := I) P L inp.pack r n
        hcomplete hconn aMin q δ) Filter.atTop)
    (Q : Nat → Prop) (hQ : Filter.Eventually Q Filter.atTop) :
    ∃ (psi : Nat → Nat) (hpsi : StrictMono psi)
        (gInf : LiveSlot L inp.pack r →
          E → (E →L[Real] E →L[Real] Real))
        (deltaInf : LiveSlot L inp.pack r → Real)
        (e : LiveSlot L inp.pack r →
          Nat → OpenPartialHomeomorph (E × E) (E × E))
        (eInf : LiveSlot L inp.pack r →
          OpenPartialHomeomorph (E × E) (E × E)),
      (∀ n (alpha : LiveSlot L inp.pack r),
        inp.decay.dist (L.φ (psi n))
          (seqCenterD inp.decay P L (psi n) (alpha.1 : Nat))
          (X.obj (L.φ (psi n))).basepoint ≤
            L.rInf (alpha.1 : Nat) + 1) ∧
      (∀ n, Q (psi n)) ∧
      (∀ alpha : LiveSlot L inp.pack r,
        let Ralpha := L.rInf (alpha.1 : Nat) + 1
        let Ualpha := Metric.ball (0 : E)
          (inp.normalRadius.phaseRadius Ralpha)
        ContDiffOn Real (∞ : WithTop ℕ∞) (gInf alpha) Ualpha ∧
        MapCInfConvergenceOnCompacts Ualpha
          (fun n ↦ normalCoordMetric (I := I)
            (X.obj (L.φ (psi n)))
            (seqCenterD inp.decay P L (psi n) (alpha.1 : Nat)))
          (gInf alpha) ∧
        ∀ z ∈ Ualpha, ∀ v : E,
          (1 / 2 : Real) * ‖v‖ ^ 2 ≤ gInf alpha z v v ∧
            gInf alpha z v v ≤ 2 * ‖v‖ ^ 2) ∧
      let Lpsi := L.subseq hpsi
      (∀ n, HasControlledLiveNormalBranches (I := I) P Lpsi inp.pack r n
        hcomplete hconn aMin q δ) ∧
      let index : Nat → Nat := fun n ↦ L.φ (psi n)
      let Xpsi : PointedRiemannianSeq.{u, uE, uH} (I := I) := X.subseq index
      let c : LiveSlot L inp.pack r → ∀ n : Nat, (Xpsi.obj n).M :=
        fun alpha n ↦ seqCenterD inp.decay P Lpsi n (alpha.1 : Nat)
      ∀ alpha,
        HasDiagPairConvergence (I := I) (hcomplete.subseq index)
          (PointedRiemannianSeq.connected_subseq hconn index)
          (c alpha) (q alpha) (q alpha / 2)
          (δ alpha) (deltaInf alpha) (e alpha) (eInf alpha)
          (chart := c2RadiusNormalChartFamily (I := I) Xpsi) ∧
        ∀ n, NormalDiagFence (I := I) (Xpsi.obj n)
          (c alpha n) (q alpha) (e alpha n)
          (c := c2RadiusNormalBallChart (I := I) (Xpsi.obj n) (c alpha n)) := by
  classical
  obtain ⟨psi0, gInf, deltaStage, deltaInf, e0, eInf,
      hpsi0, hcenter0, hmetric0, hpair0⟩ :=
    inp.exists_slot_diag P L r hcomplete hconn q hq hqWide hqAcc herr hinvErr
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hpsi0.tendsto_atTop.eventually (hbranch.and hQ))
  let shift : Nat → Nat := fun n ↦ n + N
  have hshift : StrictMono shift := by
    intro a b hab
    dsimp only [shift]
    omega
  let psi : Nat → Nat := psi0 ∘ shift
  have hpsi : StrictMono psi := hpsi0.comp hshift
  let Lpsi := L.subseq hpsi
  have hbranchAll : ∀ n,
      HasControlledLiveNormalBranches (I := I) P Lpsi inp.pack r n
        hcomplete hconn aMin q δ := by
    intro n
    have hn := (hN (shift n) (by simp only [shift]; omega)).1
    with_unfolding_all
      change HasControlledLiveNormalBranches (I := I) P L inp.pack r (psi n)
        hcomplete hconn aMin q δ
    simpa only [psi, Function.comp_apply] using hn
  have hQAll : ∀ n, Q (psi n) := by
    intro n
    exact (hN (shift n) (by simp only [shift]; omega)).2
  have hselected : ∀ (alpha : LiveSlot L inp.pack r) n,
      ∃ e : OpenPartialHomeomorph (E × E) (E × E),
        IsNormalDiag (I := I) (X.obj (L.φ (psi n)))
          (hcomplete.complete (L.φ (psi n))) (hconn (L.φ (psi n)))
          (seqCenterD inp.decay P Lpsi n (alpha.1 : Nat))
          (q alpha) (δ alpha) e
          (c := c2RadiusNormalBallChart (I := I) (X.obj (L.φ (psi n)))
            (seqCenterD inp.decay P Lpsi n (alpha.1 : Nat))) ∧
        NormalDiagFence (I := I) (X.obj (L.φ (psi n)))
          (seqCenterD inp.decay P Lpsi n (alpha.1 : Nat)) (q alpha) e
          (c := c2RadiusNormalBallChart (I := I) (X.obj (L.φ (psi n)))
            (seqCenterD inp.decay P Lpsi n (alpha.1 : Nat))) := by
    intro alpha n
    have hfull := hbranchAll n alpha
    dsimp only [HasControlledNormalBranch] at hfull
    rcases hfull with ⟨_hq, e, he, hf, _⟩
    exact ⟨e, he, hf⟩
  choose e hnormal hfence using hselected
  have hcenter : ∀ n (alpha : LiveSlot L inp.pack r),
      inp.decay.dist (L.φ (psi n))
        (seqCenterD inp.decay P L (psi n) (alpha.1 : Nat))
        (X.obj (L.φ (psi n))).basepoint ≤
          L.rInf (alpha.1 : Nat) + 1 := by
    intro n alpha
    exact hcenter0 (shift n) alpha
  have hmetric : ∀ alpha : LiveSlot L inp.pack r,
      let Ralpha := L.rInf (alpha.1 : Nat) + 1
      let Ualpha := Metric.ball (0 : E)
        (inp.normalRadius.phaseRadius Ralpha)
      ContDiffOn Real (∞ : WithTop ℕ∞) (gInf alpha) Ualpha ∧
      MapCInfConvergenceOnCompacts Ualpha
        (fun n ↦ normalCoordMetric (I := I)
          (X.obj (L.φ (psi n)))
          (seqCenterD inp.decay P L (psi n) (alpha.1 : Nat)))
        (gInf alpha) ∧
      ∀ z ∈ Ualpha, ∀ v : E,
        (1 / 2 : Real) * ‖v‖ ^ 2 ≤ gInf alpha z v v ∧
          gInf alpha z v v ≤ 2 * ‖v‖ ^ 2 := by
    intro alpha
    obtain ⟨hcd, hconv, hequiv⟩ := hmetric0 alpha
    exact ⟨hcd, hconv.comp_tendsto_atTop hshift.tendsto_atTop, hequiv⟩
  let index0 : Nat → Nat := fun n ↦ L.φ (psi0 n)
  let X0 : PointedRiemannianSeq.{u, uE, uH} (I := I) := X.subseq index0
  let c0 : LiveSlot L inp.pack r → ∀ n : Nat, (X0.obj n).M :=
    fun alpha n ↦ seqCenterD inp.decay P L (psi0 n) (alpha.1 : Nat)
  have hpair : ∀ alpha,
      let index : Nat → Nat := fun n ↦ L.φ (psi n)
      let Xpsi : PointedRiemannianSeq.{u, uE, uH} (I := I) := X.subseq index
      let c : ∀ n : Nat, (Xpsi.obj n).M :=
        fun n ↦ seqCenterD inp.decay P Lpsi n (alpha.1 : Nat)
      HasDiagPairConvergence (I := I) (hcomplete.subseq index)
        (PointedRiemannianSeq.connected_subseq hconn index)
        c (q alpha) (q alpha / 2) (δ alpha) (deltaInf alpha)
        (e alpha) (eInf alpha)
        (chart := c2RadiusNormalChartFamily (I := I) Xpsi) := by
    intro alpha
    have hcan := (hpair0 alpha).1.subseq shift hshift.tendsto_atTop
    have hcanFence : ∀ n,
        NormalDiagFence (I := I) ((X0.subseq shift).obj n)
          (c0 alpha (shift n)) (q alpha) (e0 alpha (shift n))
          (c := c2RadiusNormalBallChart (I := I) ((X0.subseq shift).obj n)
            (c0 alpha (shift n))) := by
      intro n
      exact (hpair0 alpha).2 (shift n)
    have hsel := hcan.congr_stage hcanFence (hδ alpha)
      (hnormal alpha) (hfence alpha)
    convert hsel using 1
    with_unfolding_all
      rfl
  refine ⟨psi, hpsi, gInf, deltaInf, e, eInf,
    hcenter, hQAll, hmetric, hbranchAll, ?_⟩
  dsimp only
  intro alpha
  exact ⟨hpair alpha, hfence alpha⟩

end MetricCompactnessAssumptions
end CheegerGromovCompactness
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/NormalCoordinates/DiagonalInverse/DiagonalSelection.lean ======
