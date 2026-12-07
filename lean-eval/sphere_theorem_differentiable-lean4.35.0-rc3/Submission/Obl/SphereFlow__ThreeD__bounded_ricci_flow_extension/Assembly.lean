import Submission.Obl.SphereFlow__ThreeD__bounded_ricci_flow_extension.FullCurvature
import Submission.Obl.SphereFlow__Ricci__bounded_curvature_metric_comparison
import Submission.Obl.SphereFlow__Ricci__metric_endpoint_of_jet_bounds
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow
import Submission.Obl.SphereFlow__Ricci__glue_classical_restart

/-!
# Continuation from coordinate jet bounds and restart gluing

The accepted metric comparison (o078) and endpoint construction (o080), with short-time
existence (o037), reduce continuation under a full curvature bound to two statements: the
coordinate jet bounds of o079 and the restart gluing of o081. Both enter
`extension_of_jets_and_glue` as explicit hypotheses `hjet` and `hglue`, in the form of their
frozen statements. o081 is accepted, so `extension_of_jets` discharges `hglue`.
-/

namespace Submission.Obl.SphereFlow__ThreeD__bounded_ricci_flow_extension

open Bundle
open scoped Manifold ContDiff
open Submission.Obl.SphereFlow__Ricci__maximalize_classical_flow (Flow)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]

variable (I M) in
/-- Joint smoothness of a metric family on `S × M`, as in the frozen statements. -/
def SmoothOn (h : ℝ → RiemannianMetric (TangentSpace I : M → Type _)) (S : Set ℝ) : Prop :=
  ContMDiffOn (ModelWithCorners.prod (modelWithCornersSelf ℝ ℝ) I)
    (ModelWithCorners.prod I (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) (⊤ : ℕ∞)
    (fun p : ℝ × M => @Bundle.TotalSpace.mk' M
      (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (E →L[ℝ] E →L[ℝ] ℝ) p.2
      ((h p.1).inner p.2)) (Set.prod S Set.univ)

variable (I M) in
/-- The coordinate jet bounds of the frozen statement o079, for one flow. -/
def JetBounds (T : ℝ) (g : ℝ → RiemannianMetric (TangentSpace I : M → Type _)) : Prop :=
  ∀ X Y : (x : M) → TangentSpace I x,
    ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞)
      (fun x : M => Bundle.TotalSpace.mk' E x (X x)) →
    ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞)
      (fun x : M => Bundle.TotalSpace.mk' E x (Y x)) →
    ∀ x : M, ∀ s : Set E, IsCompact s → s ⊆ (extChartAt I x).target → ∀ k : ℕ, ∃ B : ℝ,
      ∀ t ∈ Set.Ico (T / 2) T, ∀ y ∈ s,
        ‖iteratedFDeriv ℝ k (fun p : ℝ × E => (g p.1).inner ((extChartAt I x).symm p.2)
          (X ((extChartAt I x).symm p.2)) (Y ((extChartAt I x).symm p.2))) (t, y)‖ ≤ B

lemma flow_dom_eq (T : ℝ) : {t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < (T : WithTop ℝ)} = Set.Ico 0 T := by
  ext t
  simp [WithTop.coe_lt_coe]

lemma flow_smoothOn {T : ℝ} {g : ℝ → RiemannianMetric (TangentSpace I : M → Type _)}
    {c : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)}
    {R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E} (hF : Flow I M T g c R) :
    SmoothOn I M g (Set.Ico 0 T) := by
  have h := hF.1
  rw [flow_dom_eq T] at h
  exact h

variable [ModelWithCorners.Boundaryless I] [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- Continuation under a full curvature bound, given the coordinate jet bounds (o079) and the
restart gluing (o081) as hypotheses. -/
lemma extension_of_jets_and_glue
    (hjet : ∀ (T : ℝ), 0 < T → ∀ (g : ℝ → RiemannianMetric (TangentSpace I : M → Type _))
      (c : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _))
      (R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E), Flow I M T g c R → ∀ C : ℝ, 0 ≤ C →
      (∀ t ∈ Set.Ico (0 : ℝ) T, ∀ x : M, ∀ a b d e : TangentSpace I x,
        |(g t).inner x (R t x a b d) e| ≤ C * Real.sqrt ((g t).inner x a a) *
          Real.sqrt ((g t).inner x b b) * Real.sqrt ((g t).inner x d d) *
          Real.sqrt ((g t).inner x e e)) → ∀ A : ℝ, 1 ≤ A →
      (∀ t ∈ Set.Ico (0 : ℝ) T, ∀ x : M, ∀ v : TangentSpace I x,
        A⁻¹ * (g 0).inner x v v ≤ (g t).inner x v v ∧ (g t).inner x v v ≤ A * (g 0).inner x v v) →
      JetBounds I M T g)
    (hglue : ∀ (T : ℝ), 0 < T → ∀ (g : ℝ → RiemannianMetric (TangentSpace I : M → Type _))
      (c : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _))
      (R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E), Flow I M T g c R →
      ∀ h : ℝ → RiemannianMetric (TangentSpace I : M → Type _),
      (∀ t ∈ Set.Ico (0 : ℝ) T, h t = g t) → SmoothOn I M h (Set.Icc 0 T) →
      ∀ τ : ℝ, 0 < τ → ∀ (gp : ℝ → RiemannianMetric (TangentSpace I : M → Type _))
      (cp : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _))
      (Rp : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E), gp 0 = h T → Flow I M τ gp cp Rp →
      ∃ U : ℝ, T < U ∧ ∃ (g' : ℝ → RiemannianMetric (TangentSpace I : M → Type _))
        (c' : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _))
        (R' : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E),
        Flow I M U g' c' R' ∧ ∀ t ∈ Set.Ico (0 : ℝ) T, g' t = g t)
    {T : ℝ} (hT : 0 < T) {g : ℝ → RiemannianMetric (TangentSpace I : M → Type _)}
    {c : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)}
    {R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E} (hF : Flow I M T g c R)
    {C : ℝ} (hC : 0 ≤ C)
    (hfull : ∀ t ∈ Set.Ico (0 : ℝ) T, ∀ x : M, ∀ a b d e : TangentSpace I x,
      |(g t).inner x (R t x a b d) e| ≤ C * Real.sqrt ((g t).inner x a a) *
        Real.sqrt ((g t).inner x b b) * Real.sqrt ((g t).inner x d d) *
        Real.sqrt ((g t).inner x e e)) :
    ∃ (T' : ℝ) (g' : ℝ → RiemannianMetric (TangentSpace I : M → Type _))
      (c' : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _))
      (R' : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E),
      T < T' ∧ Flow I M T' g' c' R' ∧ ∀ t ∈ Set.Ico 0 T, g' t = g t := by
  obtain ⟨A, hA, hcomp⟩ :=
    Submission.SphereFlow.Ricci.bounded_curvature_metric_comparison T hT g c R hF C hC hfull
  have hjets := hjet T hT g c R hF C hC hfull A hA hcomp
  obtain ⟨h, hhg, hsm, hTsm⟩ :=
    Submission.SphereFlow.Ricci.metric_endpoint_of_jet_bounds T hT g (flow_smoothOn hF) A hA
      hcomp hjets
  obtain ⟨τ, gp, cp, Rp, hτ, hgp0, hFp⟩ :=
    Submission.SphereFlow.Ricci.short_time_classical_flow (h T) hTsm
  obtain ⟨U, hTU, g', c', R', hF', hg'⟩ :=
    hglue T hT g c R hF h hhg hsm τ hτ gp cp Rp hgp0 hFp
  exact ⟨U, g', c', R', hTU, hF', hg'⟩

/-- Continuation under a full curvature bound, given the coordinate jet bounds (o079) as a
hypothesis; the restart gluing is the accepted o081. -/
lemma extension_of_jets
    (hjet : ∀ (T : ℝ), 0 < T → ∀ (g : ℝ → RiemannianMetric (TangentSpace I : M → Type _))
      (c : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _))
      (R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E), Flow I M T g c R → ∀ C : ℝ, 0 ≤ C →
      (∀ t ∈ Set.Ico (0 : ℝ) T, ∀ x : M, ∀ a b d e : TangentSpace I x,
        |(g t).inner x (R t x a b d) e| ≤ C * Real.sqrt ((g t).inner x a a) *
          Real.sqrt ((g t).inner x b b) * Real.sqrt ((g t).inner x d d) *
          Real.sqrt ((g t).inner x e e)) → ∀ A : ℝ, 1 ≤ A →
      (∀ t ∈ Set.Ico (0 : ℝ) T, ∀ x : M, ∀ v : TangentSpace I x,
        A⁻¹ * (g 0).inner x v v ≤ (g t).inner x v v ∧ (g t).inner x v v ≤ A * (g 0).inner x v v) →
      JetBounds I M T g)
    {T : ℝ} (hT : 0 < T) {g : ℝ → RiemannianMetric (TangentSpace I : M → Type _)}
    {c : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)}
    {R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E} (hF : Flow I M T g c R)
    {C : ℝ} (hC : 0 ≤ C)
    (hfull : ∀ t ∈ Set.Ico (0 : ℝ) T, ∀ x : M, ∀ a b d e : TangentSpace I x,
      |(g t).inner x (R t x a b d) e| ≤ C * Real.sqrt ((g t).inner x a a) *
        Real.sqrt ((g t).inner x b b) * Real.sqrt ((g t).inner x d d) *
        Real.sqrt ((g t).inner x e e)) :
    ∃ (T' : ℝ) (g' : ℝ → RiemannianMetric (TangentSpace I : M → Type _))
      (c' : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _))
      (R' : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E),
      T < T' ∧ Flow I M T' g' c' R' ∧ ∀ t ∈ Set.Ico 0 T, g' t = g t :=
  extension_of_jets_and_glue hjet
    (fun T hT g c R hF h hh hs τ hτ gp cp Rp hp hFp =>
      Submission.SphereFlow.Ricci.glue_classical_restart T hT g c R hF h hh hs τ hτ gp cp Rp hp
        hFp)
    hT hF hC hfull

end Submission.Obl.SphereFlow__ThreeD__bounded_ricci_flow_extension
