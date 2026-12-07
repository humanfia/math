import Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds.InverseMetricBounds
import Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds.CurvatureChart
import Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds.LocalTimeIntegration

open Bundle Set Filter
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds

open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime
open Submission.Obl.SphereFlow__Ricci__bounded_curvature_coordinate_jets.Shi
open LocAlg

lemma compact_finite_bound {X ι : Type*} [TopologicalSpace X] [Fintype ι]
    {K : Set X} (hK : IsCompact K) (f : ι → X → ℝ)
    (hf : ∀ i, ContinuousOn (f i) K) :
    ∃ B : ℝ, 0 < B ∧ ∀ i x, x ∈ K → |f i x| ≤ B := by
  classical
  have h : ∀ i, ∃ C, ∀ x ∈ K, |f i x| ≤ C := by
    intro i
    obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn (hf i)
    exact ⟨C,fun x hx => by simpa only [Real.norm_eq_abs] using hC x hx⟩
  choose C hC using h
  refine ⟨1+∑ i, |C i|,by positivity,fun i x hx => ?_⟩
  have hs := Finset.single_le_sum (fun j _ => abs_nonneg (C j)) (Finset.mem_univ i)
  exact (hC i x hx).trans ((le_abs_self _).trans (by linarith))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M]
  {g : ℝ → RiemannianMetric (TangentSpace I : M → Type _)}
  {D : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)}
  {R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E} {ρ : ℝ → ℝ}
  {n : ℕ} (b : Module.Basis (Fin n) ℝ E) (hF : NormalizedFlow g D R ρ)

include hF in
/-- Metric equivalence controls metric and inverse metric coefficients on a
compact subset of a fixed chart, uniformly for all nonnegative times. -/
theorem chart_metric_coefficient_bounds (hn : 0 < n) (x : M) {K : Set E}
    (hK : IsCompact K) (hKU : K ⊆ (extChartAt I x).target)
    {L : ℝ} (hL : 1 ≤ L)
    (hc : ∀ t ≥ 0, ∀ y : M, ∀ v : TangentSpace I y,
      L⁻¹*(g 0).inner y v v ≤ (g t).inner y v v ∧
      (g t).inner y v v ≤ L*(g 0).inner y v v) :
    ∃ B : ℝ, 0 < B ∧ ∀ t ≥ 0, ∀ z ∈ K, ∀ i j,
      |gco b g x i j (t,z)| ≤ B ∧ |invMat (gco b g x) i j (t,z)| ≤ B := by
  classical
  have hLc : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hg0 (i j : Fin n) : ContinuousOn (fun z => gco b g x i j (0,z)) K :=
    (gco_contDiffOn b g hF.sm x i j).continuousOn.comp
      (continuousOn_const.prodMk continuousOn_id) (fun z hz => ⟨by norm_num,hKU hz⟩)
  have hp0 (i j : Fin n) : ContinuousOn (fun z => invMat (gco b g x) i j (0,z)) K :=
    (invMat_contDiffOn (gco_contDiffOn b g hF.sm x) (det_ne_zero_dom b g x) i j).continuousOn.comp
      (continuousOn_const.prodMk continuousOn_id) (fun z hz => ⟨by norm_num,hKU hz⟩)
  obtain ⟨G,hG,hGb⟩ := compact_finite_bound hK (fun i z => gco b g x i i (0,z)) (fun i => hg0 i i)
  obtain ⟨P,hP,hPb⟩ := compact_finite_bound hK (fun i z => invMat (gco b g x) i i (0,z)) (fun i => hp0 i i)
  refine ⟨1+max (L*G) ((n:ℝ)*P/L⁻¹),by positivity,?_⟩
  intro t ht z hz i j
  have hg (a : Fin n) : gco b g x a a (t,z) ≤ L*G :=
    (hc t ht ((extChartAt I x).symm z) (frameMap I x _ (b a))).2.trans
      (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hGb a z hz)) hLc.le)
  have hbij : |gco b g x i j (t,z)| ≤ L*G := by
    have hh := cvt_abs_inner_le (g t) ((extChartAt I x).symm z)
      (frameMap I x _ (b i)) (frameMap I x _ (b j))
    change |gco b g x i j (t,z)| ≤
      (gco b g x i i (t,z)+gco b g x j j (t,z))/2 at hh
    linarith [hg i,hg j]
  refine ⟨hbij.trans (by linarith [le_max_left (L*G) ((n:ℝ)*P/L⁻¹)]),?_⟩
  let q := (extChartAt I x).symm z
  have hq : q ∈ (chartAt H x).source := mem_source_of_mem_target (hKU hz)
  have hpos (s : ℝ) (v : E) (hv : v ≠ 0) : 0 < bil (chartMetricForm (g s) x z) v v := by
    apply (g s).pos q
    rw [← frameEquiv_apply (I := I) x q hq]
    simpa only [map_zero] using (frameEquiv (I := I) x q hq).injective.ne hv
  have hi := inverse_gram_entries_le_of_comparison
    (by simpa using Module.finrank_eq_card_basis b) hn b
    (bil (chartMetricForm (g t) x z)) (bil (chartMetricForm (g 0) x z))
    (fun v w => (g t).symm q _ _) (hpos t)
    (fun v w => (g 0).symm q _ _) (hpos 0) (inv_pos.mpr hLc) hP
    (fun v => (hc t ht q (frameMap I x q v)).1)
    (fun a => (le_abs_self _).trans (hPb a z hz)) i j
  exact hi.trans (by linarith [le_max_right (L*G) ((n:ℝ)*P/L⁻¹)])

variable (hρ : ContDiffOn ℝ ∞ ρ (Ioi 0))

lemma chart_metric_bounded (x : M) {K : Set E} {B : ℝ}
    (hB : ∀ t ≥ 0, ∀ z ∈ K, ∀ i j, |gco b g x i j (t,z)| ≤ B) (i j : Fin n) :
    (normalizedChartData b hF hρ x).g i j ∈ cylinderBounded (extChartAt I x).target K := by
  refine ⟨B,fun p hp => ?_⟩
  exact hB p.1.1 (show 0 < p.1.1 from p.2.1).le p.1.2 hp i j

lemma chart_inverse_bounded (x : M) {K : Set E} {B : ℝ}
    (hB : ∀ t ≥ 0, ∀ z ∈ K, ∀ i j, |invMat (gco b g x) i j (t,z)| ≤ B) (i j : Fin n) :
    (normalizedChartData b hF hρ x).P i j ∈ cylinderBounded (extChartAt I x).target K := by
  refine ⟨B,fun p hp => ?_⟩
  exact hB p.1.1 (show 0 < p.1.1 from p.2.1).le p.1.2 hp i j

end Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds
