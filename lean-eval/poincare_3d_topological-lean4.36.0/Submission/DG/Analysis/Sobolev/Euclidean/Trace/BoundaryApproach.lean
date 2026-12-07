-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/MetricSpace/BoundaryExtension.lean, DifferentialGeometry/Analysis/Sobolev/Euclidean/Trace/BoundaryApproach.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Topology.UniformSpace.UniformEmbedding
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Submission.DG.External.CanonicalTopology.Topology.LoopSpace.SpanningDisk
import Mathlib.MeasureTheory.Measure.Restrict
import Submission.DG.Analysis.Sobolev.Euclidean.Trace.Crosscut
import Submission.DG.Analysis.Integration.Integral.IsometricDerivative
import Submission.DG.Analysis.Complex.CircleRotation

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/MetricSpace/BoundaryExtension.lean ======
section


noncomputable section

open Set Metric
open scoped Topology

theorem UniformContinuousOn.exists_continuous_extension_of_boundary_approach
    {X Y : Type*} [PseudoMetricSpace X] [MetricSpace Y] [CompleteSpace Y]
    {s t : Set X} (hst : s ⊆ t) (hts : t ⊆ closure s)
    {v η : X → Y} (hv : UniformContinuousOn v s)
    (happroach : ∀ p ∈ t, p ∉ s → ∀ ε > 0, ∀ R > 0,
      ∃ z ∈ s, dist z p < R ∧ dist (v z) (η p) < ε) :
    ∃ q : C(t, Y), UniformContinuous q ∧
      (∀ z : s, q (Set.inclusion hst z) = v z) ∧
      (∀ (p : X) (hp : p ∈ t), p ∉ s → q ⟨p, hp⟩ = η p) ∧
      ∀ K : Set Y, IsClosed K → MapsTo v s K → range q ⊆ K := by
  let i : s → t := Set.inclusion hst
  have hi : Isometry i := fun _ _ => rfl
  have hdense : DenseRange i := (denseRange_inclusion_iff hst).mpr hts
  have hv' : UniformContinuous (fun z : s => v z) := hv.restrict
  let q₀ := (hi.isUniformInducing.isDenseInducing hdense).extend (fun z : s => v z)
  have hq₀ : UniformContinuous q₀ :=
    uniformContinuous_uniformly_extend hi.isUniformInducing hdense hv'
  have heq (z : s) : q₀ (i z) = v z :=
    uniformly_extend_of_ind hi.isUniformInducing hdense hv' z
  let q : C(t, Y) := ⟨q₀, hq₀.continuous⟩
  refine ⟨q, hq₀, heq, ?_, ?_⟩
  · intro p hp hps
    apply eq_of_forall_dist_le
    intro ε hε
    obtain ⟨δ, hδ, hqδ⟩ := (Metric.uniformContinuous_iff.mp hq₀) (ε / 2) (half_pos hε)
    obtain ⟨z, hz, hzp, hvz⟩ := happroach p hp hps (ε / 2) (half_pos hε) δ hδ
    have hdist : dist (q₀ (⟨p, hp⟩ : t)) (q₀ (i ⟨z, hz⟩)) < ε / 2 :=
      hqδ (by change dist p z < δ; rwa [dist_comm])
    rw [heq] at hdist
    change dist (q ⟨p, hp⟩) (v z) < ε / 2 at hdist
    exact (dist_triangle (q ⟨p, hp⟩) (v z) (η p)).trans
      ((add_lt_add hdist hvz).trans_eq (add_halves ε)).le
  · intro K hK hvK y hy
    obtain ⟨z, rfl⟩ := hy
    refine hdense.induction_on (p := fun x : t => q x ∈ K) z
      (hK.preimage q.continuous) ?_
    intro x
    change q₀ (i x) ∈ K
    rw [heq]
    exact hvK x.property

namespace DifferentialGeometry.Topology

variable {F : Type*} [NormedAddCommGroup F] [CompleteSpace F]

theorem exists_continuous_disk_extension_of_uniformContinuousOn_of_boundary_approach
    {v η : ℂ → F} (hv : UniformContinuousOn v (ball (0 : ℂ) 1))
    (happroach : ∀ p ∈ sphere (0 : ℂ) 1, ∀ ε > 0, ∀ R > 0,
      ∃ z ∈ ball (0 : ℂ) 1, dist z p < R ∧ ‖v z - η p‖ < ε) :
    ∃ q : C(closedDisk, F), UniformContinuous q ∧
      (∀ z (hz : z ∈ ball (0 : ℂ) 1), q ⟨z, ball_subset_closedBall hz⟩ = v z) ∧
      (∀ p (hp : p ∈ sphere (0 : ℂ) 1), q ⟨p, sphere_subset_closedBall hp⟩ = η p) ∧
      ∀ K : Set F, IsClosed K → MapsTo v (ball (0 : ℂ) 1) K → range q ⊆ K := by
  have hdense : closedBall (0 : ℂ) 1 ⊆ closure (ball (0 : ℂ) 1) := by
    rw [closure_ball (0 : ℂ) one_ne_zero]
  have hboundary : ∀ p ∈ closedBall (0 : ℂ) 1, p ∉ ball (0 : ℂ) 1 →
      ∀ ε > 0, ∀ R > 0, ∃ z ∈ ball (0 : ℂ) 1,
        dist z p < R ∧ dist (v z) (η p) < ε := by
    intro p hp hpn ε hε R hR
    have hps : p ∈ sphere (0 : ℂ) 1 := by
      rw [mem_sphere]
      exact le_antisymm hp (not_lt.mp hpn)
    simpa only [dist_eq_norm] using happroach p hps ε hε R hR
  obtain ⟨q, hq, hi, hb, hK⟩ :=
    hv.exists_continuous_extension_of_boundary_approach ball_subset_closedBall hdense hboundary
  refine ⟨q, hq, (fun z hz => hi ⟨z, hz⟩), ?_, hK⟩
  intro p hp
  apply hb p (sphere_subset_closedBall hp)
  intro hpin
  have heq : dist p (0 : ℂ) = 1 := hp
  exact (ne_of_lt hpin) heq

end DifferentialGeometry.Topology

end
end
-- ====== end DifferentialGeometry/Topology/MetricSpace/BoundaryExtension.lean ======

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Euclidean/Trace/BoundaryApproach.lean ======
section


noncomputable section

open Set Filter MeasureTheory
open scoped Topology NNReal

namespace DifferentialGeometry.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem exists_boundary_approach_neg_one
    (f : ℕ → ℂ → E) (v η : ℂ → E) (K : ℕ → ℝ≥0)
    (hf : ∀ n, LipschitzWith (K n) (f n))
    (hv : ContinuousOn v (Metric.ball (0 : ℂ) 1))
    (hae : ∀ᵐ z ∂volume.restrict (Metric.ball (0 : ℂ) 1),
      Tendsto (fun n => f n z) atTop (𝓝 (v z)))
    (hboundary : ∀ z : ℂ, ‖z‖ = 1 → Tendsto (fun n => f n z) atTop (𝓝 (η z)))
    (hη : ContinuousWithinAt η (Metric.sphere (0 : ℂ) 1) (-1))
    {B : ℝ} (henergy : ∀ n,
      (∫ z in Metric.closedBall (0 : ℂ) 1, ‖fderiv ℝ (f n) z‖ ^ 2) ≤ B)
    {ε R : ℝ} (hε : 0 < ε) (hR : 0 < R) :
    ∃ z ∈ Metric.ball (0 : ℂ) 1, dist z (-1) < R ∧ dist (v z) (η (-1)) < ε := by
  obtain ⟨S, hS, r, hr, ρ, hρ, _, _, β, _, hβv, _, _, hclose⟩ :=
    exists_small_boundary_crosscut_tendsto_uniformly f v η K hf hv hae hboundary hη
      henergy hR hε
  have hρ0 : 0 < ρ := hr.1.trans hρ.1
  have hρ2 : ρ < 2 := hρ.2.trans (hS.2.trans_le (min_le_right R 2))
  have ha0 : 0 < Real.arccos (ρ / 2) := Real.arccos_pos.mpr (by linarith)
  have hθ : (0 : ℝ) ∈ Ioo (-Real.arccos (ρ / 2)) (Real.arccos (ρ / 2)) :=
    ⟨neg_lt_zero.mpr ha0, ha0⟩
  refine ⟨circleMap (-1) ρ 0, Complex.circleMap_neg_one_mem_ball ρ hρ0 hθ, ?_, ?_⟩
  · rw [dist_eq_norm, circleMap_sub_center, norm_circleMap_zero, abs_of_pos hρ0]
    exact hρ.2.trans (hS.2.trans_le (min_le_left R 2))
  · have h := hclose ⟨0, Ioo_subset_Icc_self hθ⟩
    rw [hβv 0 hθ] at h
    simpa only [dist_eq_norm] using h

theorem exists_interior_boundary_approach_of_lipschitz_sequence_energy_bound
    (f : ℕ → ℂ → E) (v η : ℂ → E) (K : ℕ → ℝ≥0)
    (hf : ∀ n, LipschitzWith (K n) (f n))
    (hv : ContinuousOn v (Metric.ball (0 : ℂ) 1))
    (hae : ∀ᵐ z ∂volume.restrict (Metric.ball (0 : ℂ) 1),
      Tendsto (fun n => f n z) atTop (𝓝 (v z)))
    (hboundary : ∀ z : ℂ, ‖z‖ = 1 → Tendsto (fun n => f n z) atTop (𝓝 (η z)))
    (hη : ContinuousOn η (Metric.sphere (0 : ℂ) 1))
    {B : ℝ} (henergy : ∀ n,
      (∫ z in Metric.closedBall (0 : ℂ) 1, ‖fderiv ℝ (f n) z‖ ^ 2) ≤ B) :
    ∀ p ∈ Metric.sphere (0 : ℂ) 1, ∀ ε > 0, ∀ R > 0,
      ∃ z ∈ Metric.ball (0 : ℂ) 1, dist z p < R ∧ dist (v z) (η p) < ε := by
  intro p hp ε hε R hR
  let c : Circle := ⟨-p, by
    change -p ∈ Metric.sphere (0 : ℂ) 1
    simpa only [Metric.mem_sphere, dist_zero_right, norm_neg] using hp⟩
  let e : ℂ ≃ₗᵢ[ℝ] ℂ := rotation c
  have he : e (-1) = p := by
    change (-p) * (-1) = p
    ring
  have hmap : MapsTo e (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) := by
    intro z hz
    simpa only [Metric.mem_ball, dist_zero_right, e.norm_map] using hz
  have hmaps : MapsTo e (Metric.sphere (0 : ℂ) 1) (Metric.sphere (0 : ℂ) 1) := by
    intro z hz
    simpa only [Metric.mem_sphere, dist_zero_right, e.norm_map] using hz
  have hfn (n : ℕ) : LipschitzWith (K n) (f n ∘ e) := by
    simpa only [mul_one] using (hf n).comp e.isometry.lipschitzWith
  have hv' : ContinuousOn (v ∘ e) (Metric.ball (0 : ℂ) 1) :=
    hv.comp e.continuous.continuousOn hmap
  have hq : MeasureTheory.QuasiMeasurePreserving e
      (volume.restrict (Metric.ball (0 : ℂ) 1))
      (volume.restrict (Metric.ball (0 : ℂ) 1)) :=
    e.measurePreserving.quasiMeasurePreserving.restrict hmap
  have hae' : ∀ᵐ z ∂volume.restrict (Metric.ball (0 : ℂ) 1),
      Tendsto (fun n => (f n ∘ e) z) atTop (𝓝 ((v ∘ e) z)) := hq.ae hae
  have hboundary' (z : ℂ) (hz : ‖z‖ = 1) :
      Tendsto (fun n => (f n ∘ e) z) atTop (𝓝 ((η ∘ e) z)) :=
    hboundary (e z) (by simpa only [e.norm_map] using hz)
  have hη' : ContinuousWithinAt (η ∘ e) (Metric.sphere (0 : ℂ) 1) (-1) :=
    (hη.comp e.continuous.continuousOn hmaps) (-1) (by simp)
  have henergy' (n : ℕ) :
      (∫ z in Metric.closedBall (0 : ℂ) 1, ‖fderiv ℝ (f n ∘ e) z‖ ^ 2) ≤ B := by
    rw [e.integral_norm_fderiv_sq_comp_closedBall]
    exact henergy n
  obtain ⟨z, hz, hzp, hvz⟩ := exists_boundary_approach_neg_one
    (fun n => f n ∘ e) (v ∘ e) (η ∘ e) K hfn hv' hae' hboundary' hη' henergy' hε hR
  refine ⟨e z, hmap hz, ?_, ?_⟩
  · rw [← he, e.isometry.dist_eq]
    exact hzp
  · simpa only [Function.comp_apply, he] using hvz

theorem exists_continuous_disk_extension_of_lipschitz_sequence_energy_bound
    (f : ℕ → ℂ → E) (v η : ℂ → E) (K : ℕ → ℝ≥0)
    (hf : ∀ n, LipschitzWith (K n) (f n))
    (hv : UniformContinuousOn v (Metric.ball (0 : ℂ) 1))
    (hae : ∀ᵐ z ∂volume.restrict (Metric.ball (0 : ℂ) 1),
      Tendsto (fun n => f n z) atTop (𝓝 (v z)))
    (hboundary : ∀ z : ℂ, ‖z‖ = 1 → Tendsto (fun n => f n z) atTop (𝓝 (η z)))
    (hη : ContinuousOn η (Metric.sphere (0 : ℂ) 1))
    {B : ℝ} (henergy : ∀ n,
      (∫ z in Metric.closedBall (0 : ℂ) 1, ‖fderiv ℝ (f n) z‖ ^ 2) ≤ B) :
    ∃ q : C(Topology.closedDisk, E), UniformContinuous q ∧
      (∀ z (hz : z ∈ Metric.ball (0 : ℂ) 1), q ⟨z, Metric.ball_subset_closedBall hz⟩ = v z) ∧
      (∀ p (hp : p ∈ Metric.sphere (0 : ℂ) 1),
        q ⟨p, Metric.sphere_subset_closedBall hp⟩ = η p) ∧
      ∀ S : Set E, IsClosed S → MapsTo v (Metric.ball (0 : ℂ) 1) S → range q ⊆ S := by
  apply Topology.exists_continuous_disk_extension_of_uniformContinuousOn_of_boundary_approach hv
  intro p hp ε hε R hR
  simpa only [dist_eq_norm] using
    exists_interior_boundary_approach_of_lipschitz_sequence_energy_bound
      f v η K hf hv.continuousOn hae hboundary hη henergy p hp ε hε R hR

end DifferentialGeometry.Analysis

end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Euclidean/Trace/BoundaryApproach.lean ======
