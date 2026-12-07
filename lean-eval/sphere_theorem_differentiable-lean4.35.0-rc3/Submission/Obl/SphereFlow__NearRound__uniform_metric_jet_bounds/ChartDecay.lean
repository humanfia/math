import Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds.ChartBounds
import Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds.NormalizedJetBootstrap
import Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds.ChartFactors

open Bundle Set Filter
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds

open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime
open Submission.Obl.SphereFlow__Ricci__bounded_curvature_coordinate_jets.Shi
open LocAlg

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M]
  {g : ℝ → RiemannianMetric (TangentSpace I : M → Type _)}
  {D : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)}
  {R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E} {ρ : ℝ → ℝ}
  {n : ℕ} (b : Module.Basis (Fin n) ℝ E) (hF : NormalizedFlow g D R ρ)
  (hρ : ContDiffOn ℝ ∞ ρ (Ioi 0))

/-- Intrinsic exponential decay becomes componentwise exponential decay in any
fixed coordinate frame whose metric lengths are bounded. -/
theorem chart_curvature_decaying (x : M) {K : Set E} {G : ℝ} (hG : 0 ≤ G)
    (hGb : ∀ t ≥ 0, ∀ z ∈ K, ∀ i, gco b g x i i (t,z) ≤ G)
    (m : ℕ) {B δ : ℝ} (hB : 0 ≤ B) (hδ : 0 < δ)
    (hE : ∀ t ≥ 0, ∀ y,
      curvatureEnergy b (g := g) (D := D) (R := R) m t y ≤ B*Real.exp (-δ*t))
    (J : Fin (m+4) → Fin n) :
    (normalizedChartData b hF hρ x).N m J ∈ cylinderDecaying (extChartAt I x).target K := by
  refine ⟨Real.sqrt (B*G^(m+4)),δ/2,Real.sqrt_nonneg _,half_pos hδ,?_⟩
  intro p hp
  rw [show ((normalizedChartData b hF hρ x).N m J).1 p =
      tensorTimeChart b (curvatureJet (g := g) (D := D) (R := R) m) x J p from
    congrFun (chartN_val b hF hρ x m J) p]
  let y := (extChartAt I x).symm p.1.2
  let A := nativeTensorField (I := I) (curvatureJet (g := g) (D := D) (R := R) m p.1.1) y
  let v := fun i => frameMap I x y (b (J i))
  have hs := tensor_evaluation_sq_le_of_bounds
    (by simpa using Module.finrank_eq_card_basis b) b (bil (E := E) ((g p.1.1).inner y))
    (fun v w => (g p.1.1).symm y v w) (fun v hv => (g p.1.1).pos y v hv)
    (m+4) A v (mul_nonneg hB (Real.exp_pos _).le)
    (hE p.1.1 (show 0 < p.1.1 from p.2.1).le y)
    (fun i => hGb p.1.1 (show 0 < p.1.1 from p.2.1).le p.1.2 hp (J i))
  have he : (Real.sqrt (B*G^(m+4))*Real.exp (-(δ/2)*p.1.1))^2 =
      B*Real.exp (-δ*p.1.1)*G^(m+4) := by
    rw [mul_pow,Real.sq_sqrt (mul_nonneg hB (pow_nonneg hG _)),pow_two,← Real.exp_add]
    have hexp : -(δ/2)*p.1.1 + -(δ/2)*p.1.1 = -δ*p.1.1 := by ring
    rw [hexp]
    ring
  apply abs_le_of_sq_le_sq
  · rw [he]
    exact hs
  · positivity

/-- Uniform metric equivalence and positive curvature derivative decay imply
bounded metric coefficients with arbitrarily many spatial derivatives. -/
theorem chart_metric_jets_bounded (hn : 0 < n) (x : M) {K : Set E}
    (hK : IsCompact K) (hKU : K ⊆ (extChartAt I x).target)
    {L : ℝ} (hL : 1 ≤ L)
    (hc : ∀ t ≥ 0, ∀ y : M, ∀ v : TangentSpace I y,
      L⁻¹*(g 0).inner y v v ≤ (g t).inner y v v ∧
      (g t).inner y v v ≤ L*(g 0).inner y v v)
    (hE : ∀ m : ℕ, ∃ B δ : ℝ, 0 ≤ B ∧ 0 < δ ∧ ∀ t ≥ 0, ∀ y,
      curvatureEnergy b (g := g) (D := D) (R := R) (m+1) t y ≤ B*Real.exp (-δ*t)) :
    ∀ k i j, (normalizedChartData b hF hρ x).g i j ∈
      boundedJetAlg (normalizedChartData b hF hρ x).d (cylinderBounded (extChartAt I x).target K) k := by
  obtain ⟨B,hB,hb⟩ := chart_metric_coefficient_bounds b hF hn x hK hKU hL hc
  let p : chartDomain I x := ⟨(1,extChartAt I x x),by norm_num,mem_extChartAt_target x⟩
  obtain ⟨q,r,hqr,hq,hqt,_⟩ := chart_normalizing_factor b hF hρ x p
  apply normalized_metric_jet_bootstrap (normalizedChartData b hF hρ x) q r hqr hq hqt
    (cylinderBounded (extChartAt I x).target K) (cylinderDecaying (extChartAt I x).target K)
  · intro f hf g hg
    exact cylinder_bounded_mul_decaying _ _ f g hf hg
  · exact cylinder_time_integration (isOpen_target x) hK hKU
  · exact chart_inverse_bounded b hF hρ x (fun t ht z hz i j => (hb t ht z hz i j).2)
  · intro m J
    obtain ⟨C,δ,hC,hδ,hcE⟩ := hE m
    exact chart_curvature_decaying b hF hρ x hB.le
      (fun t ht z hz i => (le_abs_self _).trans (hb t ht z hz i i).1) (m+1) hC hδ hcE J
  · exact chart_metric_bounded b hF hρ x (fun t ht z hz i j => (hb t ht z hz i j).1)

end Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds
