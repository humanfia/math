import Submission.Obl.SphereFlow__pic2_rounding.StaticSchur
import Submission.Obl.SphereFlow__pic2_rounding.SchurAssembly

/-! Discharge the static Schur core required by the normalization assembly. -/

open Bundle Set
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__pic2_rounding

open Submission.Obl.SphereFlow__quarter_pinched_pic2
open Submission.Obl.SphereFlow__ScalarEvolution__contracted_bianchi

set_option linter.style.haveILetI false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]

/-- Explicit sectional and gradient bounds for a fixed weakly smooth metric.
The Hessian input is exactly the frozen six-field expression. -/
theorem static_schur_estimate (hn : 3 ≤ Module.finrank ℝ E)
    {ε C : ℝ} (hε : 0 ≤ ε) (hC : 0 ≤ C)
    (g : RiemannianMetric (TangentSpace I : M → Type _))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hsm : ∀ X Y : (x : M) → TangentSpace I x, SmoothField X → SmoothField Y →
      ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => g.inner x (X x) (Y x)))
    (htor : cov.torsion = 0)
    (hmet : @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
      (RiemannianBundle.mk g) cov)
    (hHess : SixFieldBound I M g cov C)
    (hnear : ∀ x : M, ∃ a : ℝ, 0 ≤ a ∧ ∀ X Y : (x : M) → TangentSpace I x,
      SmoothField X → SmoothField Y → g.inner x (X x) (X x) = 1 →
      g.inner x (Y x) (Y x) = 1 → g.inner x (X x) (Y x) = 0 →
      |g.inner x (LeanEval.Geometry.SphereTheorem.curv cov X Y Y x) (X x) - a| ≤ ε) :
    ∃ q : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ q ∧
      (∀ X Y : (x : M) → TangentSpace I x, SmoothField X → SmoothField Y → ∀ x,
        g.inner x (X x) (X x) = 1 → g.inner x (Y x) (Y x) = 1 →
        g.inner x (X x) (Y x) = 0 →
        |g.inner x (LeanEval.Geometry.SphereTheorem.curv cov X Y Y x) (X x) - q x| ≤ 2 * ε) ∧
      (∀ (x : M) (v : TangentSpace I x), g.inner x v v = 1 →
        |mvfderiv I q x v| ≤ 140 * Real.sqrt (ε * C)) := by
  have hmetric := Submission.SphereFlow.metric_regularity g hsm
  letI := RiemannianBundle.mk g
  letI : IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _) :=
    ⟨g.inner, hmetric, fun _ _ _ => rfl⟩
  letI : cov.ContMDiffCovariantDerivative ∞ :=
    Submission.SphereFlow.connection_regularity g hmetric cov htor hmet
  have hrm (U V W Z : Fields I M) (x : M) :
      rm cov U V W Z x =
        g.inner x (LeanEval.Geometry.SphereTheorem.curv cov U V W x) (Z x) := by
    rw [rm_apply, curvatureForm_apply, curvature_eq cov htor]
    rfl
  have hnear' : ∀ x : M, ∃ q : ℝ, ∀ U V : Fields I M,
      ‖U x‖ = 1 → ‖V x‖ = 1 → inner ℝ (U x) (V x) = 0 →
      |rm cov U V V U x - q| ≤ ε := by
    intro x
    obtain ⟨q, _, hq⟩ := hnear x
    refine ⟨q, fun U V hU hV hUV => ?_⟩
    rw [hrm]
    apply hq U V U.contMDiff V.contMDiff
    · change inner ℝ (U x) (U x) = 1
      rw [real_inner_self_eq_norm_sq, hU, one_pow]
    · change inner ℝ (V x) (V x) = 1
      rw [real_inner_self_eq_norm_sq, hV, one_pow]
    · exact hUV
  have hHess' : ∀ X : Fin 6 → Fields I M, ∀ x, UnitFields X x →
      |staticRawDDR cov (X 0) (X 1) (X 2) (X 3) (X 4) (X 5) x| ≤ C := by
    intro X x hX
    have hu (i : Fin 6) : g.inner x (X i x) (X i x) = 1 := by
      change inner ℝ (X i x) (X i x) = 1
      rw [real_inner_self_eq_norm_sq, hX i, one_pow]
    exact hHess (X 0) (X 1) (X 2) (X 3) (X 4) (X 5)
      (X 0).contMDiff (X 1).contMDiff (X 2).contMDiff (X 3).contMDiff
      (X 4).contMDiff (X 5).contMDiff x (hu 0) (hu 1) (hu 2) (hu 3) (hu 4) (hu 5)
  obtain ⟨q, hq, htrace⟩ := exists_static_normalized_scalar (by omega) g cov hsm htor hmet
  let κ : Scalars I M := ⟨q, hq⟩
  have htrace' (e : Fin (Module.finrank ℝ E) → Fields I M) (x : M)
      (he : ∀ i j, inner ℝ (e i x) (e j x) = if i = j then 1 else 0) :
      (Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) - 1) * κ x =
        ∑ i, ∑ j, rm cov (e i) (e j) (e j) (e i) x := by
    simp only [hrm]
    exact htrace (fun i => e i) (fun i => (e i).contMDiff) x he
  refine ⟨q, hq, ?_, ?_⟩
  · intro U V hU hV x hu hv huv
    let U' : Fields I M := ⟨U, hU⟩
    let V' : Fields I M := ⟨V, hV⟩
    have hu' : ‖U' x‖ = 1 := by
      have h : inner ℝ (U' x) (U' x) = 1 := hu
      rw [real_inner_self_eq_norm_sq] at h
      nlinarith [norm_nonneg (U' x)]
    have hv' : ‖V' x‖ = 1 := by
      have h : inner ℝ (V' x) (V' x) = 1 := hv
      rw [real_inner_self_eq_norm_sq] at h
      nlinarith [norm_nonneg (V' x)]
    obtain ⟨a, ha⟩ := hnear' x
    have h := sectional_near_normalized_scalar cov (by omega) x hε a (κ x)
      (fun e he => htrace' e x he) ha U' V' hu' hv' huv
    rw [hrm] at h
    exact h
  · intro x v hv
    have hv' : ‖v‖ = 1 := by
      have h : inner ℝ v v = 1 := hv
      rw [real_inner_self_eq_norm_sq] at h
      nlinarith [norm_nonneg v]
    exact (static_schur_gradient_bound cov hn htor hmet hε hC hnear' hHess'
      κ htrace' x v hv')

/-- The explicit static estimate implies the qualitative Schur core. -/
theorem static_schur_core (hn : 3 ≤ Module.finrank ℝ E) (C : ℝ) (hC : 0 < C) :
    SchurCore I M C := by
  intro η hη
  let ε := min (η / 2) ((η / 140) ^ 2 / C)
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  have hεvalue : 2 * ε ≤ η := by
    have h := min_le_left (η / 2) ((η / 140) ^ 2 / C)
    dsimp [ε]
    linarith
  have hεgradient : 140 * Real.sqrt (ε * C) ≤ η := by
    have hprod : ε * C ≤ (η / 140) ^ 2 :=
      (le_div_iff₀ hC).mp (min_le_right _ _)
    have h := Real.sqrt_le_sqrt hprod
    rw [Real.sqrt_sq (by positivity : 0 ≤ η / 140)] at h
    linarith
  refine ⟨ε, hε, ?_⟩
  intro g cov hsm htor hmet _hK hHess hnear
  obtain ⟨q, hq, hval, hgrad⟩ :=
    static_schur_estimate hn hε.le hC.le g cov hsm htor hmet hHess hnear
  refine ⟨q, hq, ?_, ?_⟩
  · intro X Y hX hY x hXX hYY hXY
    exact (hval X Y hX hY x hXX hYY hXY).trans hεvalue
  · intro x v hv
    exact (hgrad x v hv).trans hεgradient

/-- The complete frozen normalization body follows from the static estimate. -/
theorem static_quantitative_schur_normalization [ConnectedSpace M] : O120Body I M := by
  intro hn
  exact (o120Body_of_core (fun C hC => static_schur_core hn C hC)) hn

end Submission.Obl.SphereFlow__pic2_rounding
