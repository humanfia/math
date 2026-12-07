import Submission.Obl.SphereFlow__NearRound__round_metric_of_precompact_family.MetricLimit
import Submission.Obl.SphereFlow__NearRound__round_metric_of_precompact_family.Extraction

/-!
# A round metric from a precompact family

Restrict the family to integer times, extract a subsequence along which the metrics converge
pointwise (`exists_pointwise_subsequence`), upgrade to local uniform convergence of all chart
jets (`jets_of_pointwise`), and identify the limit with `round_metric_of_limits`: the uniform
equivalence with `g 0` keeps the limit positive definite and the sectional defects
`C * exp (-μ t)` tend to zero.
-/

open Bundle Set Filter Topology
open scoped Manifold ContDiff

namespace Submission.Obl.SphereFlow__NearRound__round_metric_of_precompact_family

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]

theorem round_metric_of_family
    (g : ℝ → RiemannianMetric (TangentSpace I : M → Type _))
    (D : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)) (κ C μ : ℝ)
    (hC : 0 < C) (hμ : 0 < μ)
    (hsmooth : ∀ X Y : (x : M) → TangentSpace I x, SmoothField X → SmoothField Y →
      ContMDiffOn ((modelWithCornersSelf ℝ ℝ).prod I) (modelWithCornersSelf ℝ ℝ) ∞
        (fun p : ℝ × M => (g p.1).inner p.2 (X p.2) (Y p.2)) (Ici (0 : ℝ) ×ˢ univ))
    (hconn : ∀ t ∈ Ici (0 : ℝ), CovariantDerivative.ContMDiffCovariantDerivative (D t) ∞ ∧
      (D t).torsion = 0 ∧ Compatible (g t) (D t))
    (hequiv : ∃ L : ℝ, 1 ≤ L ∧ ∀ t ∈ Ici (0 : ℝ), ∀ x : M, ∀ v : TangentSpace I x,
      L⁻¹ * (g 0).inner x v v ≤ (g t).inner x v v ∧ (g t).inner x v v ≤ L * (g 0).inner x v v)
    (hjet : ∀ X Y : (x : M) → TangentSpace I x, SmoothField X → SmoothField Y →
      ∀ x₀ : M, ∃ U ∈ 𝓝 x₀, ∀ k : ℕ, ∃ B : ℝ, ∀ t ∈ Ici (0 : ℝ), ∀ y ∈ U,
        ‖iteratedFDeriv ℝ k (fun z : E => (g t).inner ((extChartAt I x₀).symm z)
          (X ((extChartAt I x₀).symm z)) (Y ((extChartAt I x₀).symm z)))
          (extChartAt I x₀ y)‖ ≤ B)
    (hsec : ∀ t ∈ Ici (0 : ℝ), SectionalCloseTo (g t) (D t) κ (C * Real.exp (-μ * t))) :
    ∃ (g' : RiemannianMetric (TangentSpace I : M → Type _))
      (c' : CovariantDerivative I E (TangentSpace I : M → Type _)),
      SmoothMetric g' ∧ c'.torsion = 0 ∧ Compatible g' c' ∧
      ∀ X Y : (x : M) → TangentSpace I x, SmoothField X → SmoothField Y →
        ∀ x, g'.inner x (X x) (X x) = 1 → g'.inner x (Y x) (Y x) = 1 →
          g'.inner x (X x) (Y x) = 0 →
            g'.inner x (LeanEval.Geometry.SphereTheorem.curv c' X Y Y x) (X x) = κ := by
  obtain ⟨L, hL1, hL⟩ := hequiv
  have hnn : ∀ j : ℕ, ((j : ℕ) : ℝ) ∈ Ici (0 : ℝ) := fun j => mem_Ici.mpr (Nat.cast_nonneg j)
  let G : ℕ → RiemannianMetric (TangentSpace I : M → Type _) := fun j => g (j : ℝ)
  have hG : ∀ j, SmoothMetric (G j) := by
    intro j X Y hX hY
    have hm : ContMDiff I ((modelWithCornersSelf ℝ ℝ).prod I) ∞ (fun x : M => ((j : ℝ), x)) :=
      contMDiff_const.prodMk contMDiff_id
    exact (hsmooth X Y hX hY).comp_contMDiff hm (fun x => ⟨hnn j, mem_univ x⟩)
  have hGb : JetBounded G := by
    intro X Y hX hY x₀
    obtain ⟨U, hU, hB⟩ := hjet X Y hX hY x₀
    refine ⟨U, hU, fun k => ?_⟩
    obtain ⟨B, hB⟩ := hB k
    exact ⟨B, fun j y hy => hB j (hnn j) y hy⟩
  obtain ⟨σ, hσ, B, hB⟩ := exists_pointwise_subsequence G hG hGb
  let gs : ℕ → RiemannianMetric (TangentSpace I : M → Type _) := fun j => G (σ j)
  let cs : ℕ → CovariantDerivative I E (TangentSpace I : M → Type _) := fun j => D (σ j : ℝ)
  let η : ℕ → ℝ := fun j => C * Real.exp (-μ * (σ j : ℝ))
  have hη : ∀ j, 0 ≤ η j := fun j => (mul_pos hC (Real.exp_pos _)).le
  have hηlim : Tendsto η atTop (𝓝 0) := by
    have h1 : Tendsto (fun j => ((σ j : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hσ.tendsto_atTop
    have h2 : Tendsto (fun j => -μ * ((σ j : ℕ) : ℝ)) atTop atBot :=
      h1.const_mul_atTop_of_neg (neg_lt_zero.mpr hμ)
    have h3 := (Real.tendsto_exp_atBot.comp h2).const_mul C
    simpa only [η, Function.comp_def, mul_zero] using h3
  have hgs : ∀ j, SmoothMetric (gs j) := fun j => hG (σ j)
  have hgsb : JetBounded gs := by
    intro X Y hX hY x₀
    obtain ⟨U, hU, hb⟩ := hGb X Y hX hY x₀
    refine ⟨U, hU, fun k => ?_⟩
    obtain ⟨Bk, hBk⟩ := hb k
    exact ⟨Bk, fun j y hy => hBk (σ j) y hy⟩
  have hjets := jets_of_pointwise gs hgs hgsb B hB
  have hlow : ∀ j x (v : TangentSpace I x), L⁻¹ * (g 0).inner x v v ≤ (gs j).inner x v v :=
    fun j x v => (hL _ (hnn (σ j)) x v).1
  obtain ⟨g₀, c₀, hs, ht, hm, hc⟩ := round_metric_of_limits (g 0) gs cs L hL1 hlow B hB hgs
    (fun j => (hconn _ (hnn (σ j))).2.1) (fun j => (hconn _ (hnn (σ j))).2.2) κ η hη hηlim
    (fun j => hsec _ (hnn (σ j))) hjets
  exact ⟨g₀, c₀, hs, ht, hm, hc⟩

end Submission.Obl.SphereFlow__NearRound__round_metric_of_precompact_family
