import Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds.ChartDecay
import Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds.SpatialJets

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
  (X Y : (x : M) → TangentSpace I x)
  (hX : ContMDiff I I.tangent ∞ (T% X)) (hY : ContMDiff I I.tangent ∞ (T% Y))

include b hF hX hY in
lemma chart_pairing_contDiffOn (x : M) {t : ℝ} (ht : 0 ≤ t) :
    ContDiffOn ℝ ∞ (fun z : E => (g t).inner ((extChartAt I x).symm z)
      (X ((extChartAt I x).symm z)) (Y ((extChartAt I x).symm z))) (extChartAt I x).target := by
  have hg (i j : Fin n) : ContDiffOn ℝ ∞ (fun z => gco b g x i j (t,z)) (extChartAt I x).target :=
    (gco_contDiffOn b g hF.sm x i j).comp (contDiffOn_const.prodMk contDiffOn_id)
      (fun z hz => ⟨ht,hz⟩)
  have hs := ContDiffOn.sum (s := Finset.univ) (fun i _ =>
    ContDiffOn.sum (s := Finset.univ) (fun j _ => (hg i j).mul
      ((cvt_repr_contDiffOn b x X hX i).mul (cvt_repr_contDiffOn b x Y hY j))))
  exact hs.congr (fun z hz => cvt_pairing_eq b x X Y t hz)

include hF hρ hX hY

/-- Convert metric coefficient jets into the exact coordinate norms of
pairings with fixed smooth fields, including the initial time. -/
theorem chart_pairing_jets_bounded (hn : 0 < n) (x : M) {K : Set E}
    (hK : IsCompact K) (hKU : K ⊆ (extChartAt I x).target)
    {L : ℝ} (hL : 1 ≤ L)
    (hc : ∀ t ≥ 0, ∀ y : M, ∀ v : TangentSpace I y,
      L⁻¹*(g 0).inner y v v ≤ (g t).inner y v v ∧
      (g t).inner y v v ≤ L*(g 0).inner y v v)
    (hE : ∀ m : ℕ, ∃ B δ : ℝ, 0 ≤ B ∧ 0 < δ ∧ ∀ t ≥ 0, ∀ y,
      curvatureEnergy b (g := g) (D := D) (R := R) (m+1) t y ≤ B*Real.exp (-δ*t))
    (k : ℕ) :
    ∃ B : ℝ, ∀ t ≥ 0, ∀ z ∈ K,
      ‖iteratedFDeriv ℝ k (fun w : E => (g t).inner ((extChartAt I x).symm w)
        (X ((extChartAt I x).symm w)) (Y ((extChartAt I x).symm w))) z‖ ≤ B := by
  classical
  let U := (extChartAt I x).target
  let A := normalizedChartData b hF hρ x
  let W : Fin n → Fin n → smoothAlg (chartDomain I x) := fun i j =>
    cylinderStatic ((cvt_repr_contDiffOn b x X hX i).mul (cvt_repr_contDiffOn b x Y hY j))
  let F : smoothAlg (chartDomain I x) := ∑ i, ∑ j, A.g i j * W i j
  have hG := chart_metric_jets_bounded b hF hρ hn x hK hKU hL hc hE
  have hW (i j : Fin n) : W i j ∈ boundedJetAlg A.d (cylinderBounded U K) k :=
    cylinderStatic_jets (isOpen_target x) hK hKU b _ k
  have hFk : F ∈ boundedJetAlg A.d (cylinderBounded U K) k :=
    Subalgebra.sum_mem _ (fun i _ => Subalgebra.sum_mem _ (fun j _ => mul_mem (hG k i j) (hW i j)))
  have hFeq (p : ℝ × E) (hp : p ∈ chartDomain I x) :
      extU (chartDomain I x) F.1 p = (g p.1).inner ((extChartAt I x).symm p.2)
        (X ((extChartAt I x).symm p.2)) (Y ((extChartAt I x).symm p.2)) := by
    rw [cvt_extU_mem _ hp,cvt_pairing_eq b x X Y p.1 hp.2]
    simp only [F,AddSubmonoidClass.coe_finsetSum,Finset.sum_apply,Subalgebra.coe_mul,Pi.mul_apply]
    rfl
  obtain ⟨B,hB⟩ := cylinder_spatial_jets_bound b (isOpen_target x) hKU F k hFk
  have hB' (t : ℝ) (ht : 0 < t) (z : E) (hz : z ∈ K) :
      ‖iteratedFDeriv ℝ k (fun w : E => (g t).inner ((extChartAt I x).symm w)
        (X ((extChartAt I x).symm w)) (Y ((extChartAt I x).symm w))) z‖ ≤ B := by
    have he : (fun w : E => (g t).inner ((extChartAt I x).symm w)
        (X ((extChartAt I x).symm w)) (Y ((extChartAt I x).symm w))) =ᶠ[𝓝 z]
        (fun w => extU (chartDomain I x) F.1 (t,w)) := by
      filter_upwards [(isOpen_target x).mem_nhds (hKU hz)] with w hw
      exact (hFeq (t,w) ⟨ht,hw⟩).symm
    rw [(he.iteratedFDeriv ℝ k).eq_of_nhds]
    exact hB t ht z hz
  have h0 := chart_pairing_contDiffOn b hF X Y hX hY x (t := 0) le_rfl
  obtain ⟨B0,hB0⟩ := hK.exists_bound_of_continuousOn
    ((ContinuousOn.continuousOn_iteratedFDeriv (k := k) h0 (isOpen_target x) (by simp)).mono hKU)
  refine ⟨max B B0,fun t ht z hz => ?_⟩
  rcases eq_or_lt_of_le ht with h | h
  · subst t
    exact (hB0 z hz).trans (le_max_right _ _)
  · exact (hB' t h z hz).trans (le_max_left _ _)

/-- A single neighborhood works for every derivative order. -/
theorem local_metric_jets_bounded (hn : 0 < n)
    {L : ℝ} (hL : 1 ≤ L)
    (hc : ∀ t ≥ 0, ∀ y : M, ∀ v : TangentSpace I y,
      L⁻¹*(g 0).inner y v v ≤ (g t).inner y v v ∧
      (g t).inner y v v ≤ L*(g 0).inner y v v)
    (hE : ∀ m : ℕ, ∃ B δ : ℝ, 0 ≤ B ∧ 0 < δ ∧ ∀ t ≥ 0, ∀ y,
      curvatureEnergy b (g := g) (D := D) (R := R) (m+1) t y ≤ B*Real.exp (-δ*t))
    (x : M) :
    ∃ U ∈ nhds x, ∀ k : ℕ, ∃ B : ℝ, ∀ t ≥ 0, ∀ y ∈ U,
      ‖iteratedFDeriv ℝ k (fun z : E => (g t).inner ((extChartAt I x).symm z)
        (X ((extChartAt I x).symm z)) (Y ((extChartAt I x).symm z))) (extChartAt I x y)‖ ≤ B := by
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp ((isOpen_target (I := I) x).mem_nhds (mem_extChartAt_target x))
  let K := Metric.closedBall (extChartAt I x x) (ε/2)
  have hK : IsCompact K := isCompact_closedBall _ _
  have hKU : K ⊆ (extChartAt I x).target := by
    intro z hz
    apply hball
    exact (Metric.mem_closedBall.mp hz).trans_lt (half_lt_self hε)
  refine ⟨(extChartAt I x) ⁻¹' Metric.ball (extChartAt I x x) (ε/2),
    (continuousAt_extChartAt x).preimage_mem_nhds (Metric.ball_mem_nhds _ (half_pos hε)),fun k => ?_⟩
  obtain ⟨B,hB⟩ := chart_pairing_jets_bounded b hF hρ X Y hX hY hn x hK hKU hL hc hE k
  exact ⟨B,fun t ht y hy => hB t ht (extChartAt I x y) (Metric.ball_subset_closedBall hy)⟩

end Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds
