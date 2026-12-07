import Submission.Obl.SphereFlow__ConformalDecay__curvature_lower_decay.Trajectory
import Submission.Obl.SphereFlow__SurfaceParabolic__maximal_lifetime

open Set Filter Topology Bundle
open scoped Manifold ContDiff

namespace Submission.Obl.SphereFlow__ConformalDecay__curvature_lower_decay

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [I.Boundaryless]
    [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- The prescribed one-sided derivative estimate. -/
def OneSidedDecay (A r : ℝ) (T : WithTop ℝ) (w : ℝ → M → ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → (t : WithTop ℝ) < T → ∀ x d,
    HasDerivAt (fun s => w s x) d t → -(A * Real.exp (-(r * t))) ≤ d

/-- The full class of trajectories in the decay question. -/
def AdmissibleTrajectory (g₀ : RiemannianMetric (TangentSpace I : M → Type _))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (k A r : ℝ) (T : WithTop ℝ) (w : ℝ → M → ℝ) : Prop :=
  SmoothTrajectory g₀ cov k T w ∧ OneSidedDecay A r T w

/-- Smoothness up to time zero and the one-sided estimate both pass through
local time agreement. -/
theorem admissible_of_local
    (g₀ : RiemannianMetric (TangentSpace I : M → Type _))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (k A r : ℝ) (T : WithTop ℝ) (w : ℝ → M → ℝ) (hT : 0 < T)
    (h : ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < T →
      ∃ (S : WithTop ℝ) (v : ℝ → M → ℝ), AdmissibleTrajectory g₀ cov k A r S v ∧
        (t : WithTop ℝ) < S ∧ ∀ s : ℝ, 0 ≤ s → (s : WithTop ℝ) < S → w s = v s) :
    AdmissibleTrajectory g₀ cov k A r T w := by
  have hopen := Submission.Obl.SphereFlow__Ricci__maximalize_classical_flow.isOpen_coe_lt
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · apply contMDiffOn_of_locally_contMDiffOn
    rintro ⟨t, x⟩ ⟨ht, htT⟩
    obtain ⟨S, v, hv, htS, heq⟩ := h t ht htT
    refine ⟨{p : ℝ × M | (p.1 : WithTop ℝ) < S},
      (hopen S).preimage continuous_fst, htS, ?_⟩
    refine (hv.1.smooth.mono ?_).congr ?_
    · rintro ⟨s, y⟩ ⟨hs, hsS⟩
      exact ⟨hs.1, hsS⟩
    · rintro ⟨s, y⟩ ⟨hs, hsS⟩
      exact congrFun (heq s hs.1 hsS) y
  · obtain ⟨S, v, hv, h0S, heq⟩ := h 0 le_rfl (by simpa using hT)
    intro x
    exact (congrFun (heq 0 le_rfl h0S) x).trans (hv.1.initial x)
  · intro t ht htT X Y hX hY x hXX hYY hXY
    obtain ⟨S, v, hv, htS, heq⟩ := h t ht.le htT
    have htime : (fun s : ℝ => w s x) =ᶠ[𝓝 t] (fun s : ℝ => v s x) := by
      filter_upwards [Ioi_mem_nhds ht, (hopen S).mem_nhds htS] with s hs hsS
      exact congrFun (heq s hs.le hsS) x
    have hd := (hv.1.evolution t ht htS X Y hX hY x hXX hYY hXY).congr_of_eventuallyEq htime
    simpa only [heq t ht.le htS] using hd
  · intro t ht htT x d hd
    obtain ⟨S, v, hv, htS, heq⟩ := h t ht.le htT
    have htime : (fun s : ℝ => v s x) =ᶠ[𝓝 t] (fun s : ℝ => w s x) := by
      filter_upwards [Ioi_mem_nhds ht, (hopen S).mem_nhds htS] with s hs hsS
      exact (congrFun (heq s hs.le hsS) x).symm
    exact hv.2 t ht htS x d (hd.congr_of_eventuallyEq htime)

/-- The accepted overlap theorem applies to trajectories smooth at the initial
slice. -/
theorem SmoothTrajectory.unique
    {g₀ : RiemannianMetric (TangentSpace I : M → Type _)}
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)} {k : ℝ}
    (hdim : Module.finrank ℝ E = 2)
    (hg : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g₀.inner x)))
    (hcov : cov.ContMDiffCovariantDerivative ∞) (htor : cov.torsion = 0)
    (hmet : @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
      (RiemannianBundle.mk g₀) cov)
    {T₁ T₂ : WithTop ℝ} {w₁ w₂ : ℝ → M → ℝ} (hT₁ : 0 < T₁) (hT₂ : 0 < T₂)
    (hw₁ : SmoothTrajectory g₀ cov k T₁ w₁) (hw₂ : SmoothTrajectory g₀ cov k T₂ w₂)
    {t : ℝ} (ht : 0 ≤ t) (ht₁ : (t : WithTop ℝ) < T₁) (ht₂ : (t : WithTop ℝ) < T₂) (x : M) :
    w₁ t x = w₂ t x := by
  exact Submission.SphereFlow.SurfaceParabolic.unique_on_overlap g₀ hdim hg cov hcov htor hmet k
    (fun _ => 0) T₁ T₂ w₁ w₂ hT₁ hT₂
    ⟨hw₁.smooth.continuousOn, hw₁.smooth.mono (fun p hp => ⟨hp.1.le, hp.2⟩), hw₁.initial, hw₁.evolution⟩
    ⟨hw₂.smooth.continuousOn, hw₂.smooth.mono (fun p hp => ⟨hp.1.le, hp.2⟩), hw₂.initial, hw₂.evolution⟩
    t ht ht₁ ht₂ x

/-- It suffices to establish exponential decay for each global trajectory.
Maximality of the admissible class supplies common constants for every lifetime. -/
theorem uniform_decay_of_global_decay
    (g₀ : RiemannianMetric (TangentSpace I : M → Type _)) (hdim : Module.finrank ℝ E = 2)
    (hg : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g₀.inner x)))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcov : cov.ContMDiffCovariantDerivative ∞) (htor : cov.torsion = 0)
    (hmet : @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
      (RiemannianBundle.mk g₀) cov)
    (k A r : ℝ) (hk : 0 ≤ k) (hK : PositiveInitialCurvature g₀ cov)
    (hglobal : ∀ w : ℝ → M → ℝ, AdmissibleTrajectory g₀ cov k A r ⊤ w →
      ∃ B q : ℝ, 0 < q ∧ ∀ t : ℝ, 0 < t → ∀ x d,
        HasDerivAt (fun s => w s x) d t → d ≤ B * Real.exp (-(q * t))) :
    ∃ B q : ℝ, 0 < q ∧ ∀ T : WithTop ℝ, 0 < T → ∀ w : ℝ → M → ℝ,
      AdmissibleTrajectory g₀ cov k A r T w → ∀ t : ℝ, 0 < t → (t : WithTop ℝ) < T → ∀ x d,
        HasDerivAt (fun s => w s x) d t → d ≤ B * Real.exp (-(q * t)) := by
  classical
  by_cases hex : ∃ (T : WithTop ℝ) (w : ℝ → M → ℝ), 0 < T ∧ AdmissibleTrajectory g₀ cov k A r T w
  · obtain ⟨T₀, w₀, hT₀, hw₀, hmax⟩ :=
      Submission.Obl.SphereFlow__SurfaceParabolic__maximal_lifetime.maximal_of_local
        (AdmissibleTrajectory g₀ cov k A r) (admissible_of_local g₀ cov k A r) hex
        (fun T₁ T₂ w₁ w₂ hT₁ hT₂ hw₁ hw₂ t ht ht₁ ht₂ x =>
          SmoothTrajectory.unique hdim hg hcov htor hmet hT₁ hT₂ hw₁.1 hw₂.1 ht ht₁ ht₂ x)
    induction T₀ using WithTop.recTopCoe with
    | top =>
      obtain ⟨B, q, hq, hB⟩ := hglobal w₀ hw₀
      refine ⟨B, q, hq, ?_⟩
      intro T hT w hw t ht htT x d hd
      have hopen := Submission.Obl.SphereFlow__Ricci__maximalize_classical_flow.isOpen_coe_lt
      have heq : (fun s : ℝ => w₀ s x) =ᶠ[𝓝 t] (fun s : ℝ => w s x) := by
        filter_upwards [Ioi_mem_nhds ht, (hopen T).mem_nhds htT] with s hs hsT
        exact SmoothTrajectory.unique hdim hg hcov htor hmet hT₀ hT hw₀.1 hw.1 hs.le
          (WithTop.coe_lt_top _) hsT x
      exact hB t ht x d (hd.congr_of_eventuallyEq heq)
    | coe H₀ =>
      refine ⟨k * Real.exp H₀, 1, zero_lt_one, ?_⟩
      intro T hT w hw t ht htT x d hd
      have hTH : T ≤ (H₀ : WithTop ℝ) := le_of_not_gt (fun h => hmax T w h hw)
      simpa only [one_mul] using hw.1.bounded_horizon_decay hdim hK hk hTH zero_le_one ht htT x hd
  · exact ⟨0, 1, zero_lt_one, fun T hT w hw => (hex ⟨T, w, hT, hw⟩).elim⟩

end Submission.Obl.SphereFlow__ConformalDecay__curvature_lower_decay
