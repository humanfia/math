import Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds.PositiveCurvatureDecay

open Bundle Set Filter
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
  {g : ℝ → RiemannianMetric (TangentSpace I : M → Type _)}
  {D : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)}
  {R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E} {ρ : ℝ → ℝ}
  {n : ℕ} (b : Module.Basis (Fin n) ℝ E)
  (hF : NormalizedFlow g D R ρ) (hρ : ContDiffOn ℝ ∞ ρ (Ioi 0))

include hF hρ

/-- Exponential sectional rounding supplies uniform covariant curvature bounds
and exponential decay of every positive covariant derivative. -/
theorem curvature_estimates_of_exponential_rounding {κ C μ ρlim : ℝ}
    (hC : 0 ≤ C) (hμ : 0 < μ)
    (hρb : ∀ t ≥ 0, |ρ t-ρlim| ≤ C*Real.exp (-μ*t))
    (hsec : ∀ t ≥ 0, ∀ X Y : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (T% X) → ContMDiff I I.tangent ∞ (T% Y) →
      ∀ x : M, (g t).inner x (X x) (X x) = 1 → (g t).inner x (Y x) (Y x) = 1 →
        (g t).inner x (X x) (Y x) = 0 →
        |(g t).inner x (LeanEval.Geometry.SphereTheorem.curv (D t) X Y Y x) (X x)-κ| ≤
          C*Real.exp (-μ*t)) :
    (∀ m : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ t ≥ 0, ∀ x,
      curvatureEnergy b (g := g) (D := D) (R := R) m t x ≤ B) ∧
    (∀ m : ℕ, ∃ B δ : ℝ, 0 ≤ B ∧ 0 < δ ∧ ∀ t ≥ 0, ∀ x,
      curvatureEnergy b (g := g) (D := D) (R := R) (m+1) t x ≤ B*Real.exp (-δ*t)) := by
  have heb (t : ℝ) (ht : 0 ≤ t) : C*Real.exp (-μ*t) ≤ C := by
    have he : Real.exp (-μ*t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left he hC
  have hr (t : ℝ) (ht : 0 < t) : |ρ t| ≤ C+|ρlim| := by
    have hd := (hρb t ht.le).trans (heb t ht.le)
    have ha := abs_add_le (ρ t-ρlim) ρlim
    rw [sub_add_cancel] at ha
    linarith
  have hb₀ (t : ℝ) (ht : 0 ≤ t) (x : M) :
      curvatureEnergy b (g := g) (D := D) (R := R) 0 t x ≤ (n : ℝ)^4*(8*C+2*|κ|)^2 :=
    (curvature_energy_base_bounds b hF (κ := κ) ht hC
      (fun X Y hX hY y hXX hYY hXY =>
        (hsec t ht X Y hX hY y hXX hYY hXY).trans (heb t ht)) x).2
  have hu := uniform_curvature_energy_bounds b hF hρ (add_nonneg hC (abs_nonneg ρlim))
    (by positivity : 0 ≤ (n : ℝ)^4*(8*C+2*|κ|)^2) hr hb₀
  refine ⟨hu,?_⟩
  apply positive_curvature_energy_decay b hF hρ hu κ
    (B := (n : ℝ)^4*(8*C)^2) (δ := 2*μ) (by positivity) (by positivity)
  intro t ht x
  have hd := (curvature_energy_base_bounds b hF ht
    (mul_nonneg hC (Real.exp_pos _).le) (hsec t ht) x).1
  have hexp : Real.exp (-(2*μ)*t) = (Real.exp (-μ*t))^2 := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  rw [hexp]
  convert hd using 1 <;> ring

end Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds
