-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/LoopSpace/WeaklyMonotone/Closure.lean, DifferentialGeometry/Topology/LoopSpace/WeaklyMonotone/Oscillation.lean, DifferentialGeometry/Analysis/Sobolev/Euclidean/Trace/BoundaryCompactness.lean, DifferentialGeometry/Geometry/MinimalSurface/Plateau/Boundary/Compactness.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.UniformSpace.CompactConvergence
import Submission.DG.Topology.LoopSpace.WeaklyMonotone
import Submission.DG.Topology.LoopSpace.HomeomorphismLift
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.Sequences
import Submission.DG.Analysis.Sobolev.Euclidean.Trace.Crosscut
import Submission.DG.Analysis.Complex.CircleArc
import Submission.DG.Analysis.Integration.Integral.IsometricDerivative
import Submission.DG.Analysis.Complex.CircleRotation
import Submission.DG.Topology.LoopSpace.CircleMetric
import Submission.DG.Topology.Manifold.Embedding.CompactNeighborhood
import Submission.DG.Geometry.MinimalSurface.Plateau.MorreyDisk
import Submission.DG.Geometry.MinimalSurface.Plateau.Energy.Composition
import Submission.DG.Geometry.MinimalSurface.Plateau.Energy.MinimizingSequence
import Submission.DG.Geometry.Metric.NeighborhoodRetraction

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/LoopSpace/WeaklyMonotone/Closure.lean ======
section


noncomputable section

open Set Filter Function ContinuousMap
open scoped Topology
open DifferentialGeometry.Topology

private theorem signed_monotone_periodic_of_tendsto
    {A : Type*} {l : Filter A} [l.NeBot] {f : A → ℝ → ℝ} {g : ℝ → ℝ}
    (hf : ∀ᶠ a in l,
      (Monotone (f a) ∧ ∀ t, f a (t + 1) = f a t + 1) ∨
      (Antitone (f a) ∧ ∀ t, f a (t + 1) = f a t - 1))
    (hlim : ∀ t, Tendsto (fun a => f a t) l (𝓝 (g t))) :
    (Monotone g ∧ ∀ t, g (t + 1) = g t + 1) ∨
      (Antitone g ∧ ∀ t, g (t + 1) = g t - 1) := by
  have hi : IsClosed {f : ℝ → ℝ | Monotone f ∧ ∀ t, f (t + 1) = f t + 1} := by
    have hp : IsClosed {f : ℝ → ℝ | ∀ t, f (t + 1) = f t + 1} := by
      simp only [ofPred_forall]
      exact isClosed_iInter fun t =>
        isClosed_eq (continuous_apply (t + 1)) ((continuous_apply t).add continuous_const)
    exact isClosed_monotone.inter hp
  have hd : IsClosed {f : ℝ → ℝ | Antitone f ∧ ∀ t, f (t + 1) = f t - 1} := by
    have hp : IsClosed {f : ℝ → ℝ | ∀ t, f (t + 1) = f t - 1} := by
      simp only [ofPred_forall]
      exact isClosed_iInter fun t =>
        isClosed_eq (continuous_apply (t + 1)) ((continuous_apply t).sub continuous_const)
    exact isClosed_antitone.inter hp
  exact (hi.union hd).mem_of_tendsto (tendsto_pi_nhds.mpr hlim) hf

namespace AddCircle

private theorem abs_lt_of_norm_coe_lt
    {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {p ε : ℝ} (hp : p ≠ 0) (hε : ε ≤ |p| / 2)
    {f : X → ℝ} (hf : Continuous f) (x₀ : X)
    (h₀ : |f x₀| < ε) (h : ∀ x, ‖(f x : AddCircle p)‖ < ε) :
    ∀ x, |f x| < ε := by
  intro x
  by_contra hx
  obtain ⟨y, hy⟩ := intermediate_value_univ x₀ x hf.abs
    ⟨h₀.le, le_of_not_gt hx⟩
  have heq : ‖(f y : AddCircle p)‖ = |f y| :=
    (norm_coe_eq_abs_iff p hp).2 (hy.trans_le hε)
  exact (h y).ne (heq.trans hy)

private theorem dist_lt_of_dist_coe_lt
    {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {p ε : ℝ} (hp : p ≠ 0) (hε : ε ≤ |p| / 2)
    {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g) (x₀ : X)
    (h₀ : dist (f x₀) (g x₀) < ε)
    (h : ∀ x, dist (f x : AddCircle p) (g x : AddCircle p) < ε) :
    ∀ x, dist (f x) (g x) < ε := by
  simpa only [Real.dist_eq, Pi.sub_apply] using abs_lt_of_norm_coe_lt hp hε (hf.sub hg) x₀
    (by simpa only [Real.dist_eq, Pi.sub_apply] using h₀)
    (fun x => by simpa only [dist_eq_norm, ← coe_sub, Pi.sub_apply] using h x)

end AddCircle

namespace DifferentialGeometry.Geometry

private theorem exists_continuous_circle_lift (σ : C(loopCircle, loopCircle)) :
    ∃ ψ : C(ℝ, ℝ), ∀ t, (ψ t : loopCircle) = σ (t : loopCircle) := by
  let p : ℝ → loopCircle := fun t => (t : loopCircle)
  have hcov : IsCoveringMap p := AddCircle.isCoveringMap_coe (1 : ℝ)
  obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective (σ 0)
  let f : C(ℝ, loopCircle) := ⟨σ ∘ p, σ.continuous.comp hcov.continuous⟩
  obtain ⟨ψ, ⟨_, hψ⟩, _⟩ := hcov.existsUnique_continuousMap_lifts f 0 a (by
    change (a : loopCircle) = σ (0 : loopCircle)
    exact ha)
  exact ⟨ψ, fun t => congrFun hψ t⟩

private theorem IsWeaklyMonotoneOnce.of_forall_of_tendsto
    {A : Type*} {l : Filter A} [l.NeBot]
    {σ : A → C(loopCircle, loopCircle)} {τ : C(loopCircle, loopCircle)}
    (hσ : ∀ a, IsWeaklyMonotoneOnce (σ a)) (hlim : Tendsto σ l (𝓝 τ)) :
    IsWeaklyMonotoneOnce τ := by
  classical
  obtain ⟨ψ, hψ⟩ := exists_continuous_circle_lift τ
  choose f hfc hfl hfs using hσ
  let k := fun a => round (f a 0 - ψ 0)
  let F := fun a t => f a t - (k a : ℝ)
  have hFcont (a : A) : Continuous (F a) := (hfc a).sub continuous_const
  have hFlift (a : A) (t : ℝ) : (F a t : loopCircle) = σ a (t : loopCircle) := by
    have hk : ((k a : ℝ) : loopCircle) = 0 :=
      (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨k a, by simp⟩
    dsimp only [F]
    rw [AddCircle.coe_sub, hk, sub_zero, hfl]
  have hFnorm (a : A) : dist (F a 0) (ψ 0) = dist (σ a 0) (τ 0) := by
    have hf0 : (f a 0 : loopCircle) = σ a 0 := by simpa using hfl a 0
    have hψ0 : (ψ 0 : loopCircle) = τ 0 := by simpa using hψ 0
    rw [Real.dist_eq, dist_eq_norm, ← hf0, ← hψ0, ← AddCircle.coe_sub]
    simp only [AddCircle.norm_eq, inv_one, one_mul, mul_one]
    congr 1
    dsimp only [F, k]
    ring
  have hFsign (a : A) :
      (Monotone (F a) ∧ ∀ t, F a (t + 1) = F a t + 1) ∨
      (Antitone (F a) ∧ ∀ t, F a (t + 1) = F a t - 1) := by
    rcases hfs a with ⟨hm, hp⟩ | ⟨hm, hp⟩
    · left
      exact ⟨fun x y hxy => sub_le_sub_right (hm hxy) _, fun t => by dsimp only [F]; rw [hp]; ring⟩
    · right
      exact ⟨fun x y hxy => sub_le_sub_right (hm hxy) _, fun t => by dsimp only [F]; rw [hp]; ring⟩
  have hfun := ContinuousMap.tendsto_iff_tendstoUniformly.mp hlim
  have hFconverges : ∀ t, Tendsto (fun a => F a t) l (𝓝 (ψ t)) := by
    intro t
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    let δ := min ε (1 / 2 : ℝ)
    have hδ : 0 < δ := lt_min hε (by norm_num)
    have hevent := (Metric.tendstoUniformly_iff.mp hfun) δ hδ
    filter_upwards [hevent] with a ha
    have ha' : ∀ x : ℝ, dist (F a x : loopCircle) (ψ x : loopCircle) < δ := by
      intro x
      rw [hFlift, hψ, dist_comm]
      exact ha (x : loopCircle)
    have ha₀ : dist (F a 0) (ψ 0) < δ := by
      rw [hFnorm, dist_comm]
      exact ha 0
    exact (AddCircle.dist_lt_of_dist_coe_lt (by norm_num : (1 : ℝ) ≠ 0)
      (by simpa only [abs_one] using (min_le_right ε (1 / 2 : ℝ)))
      (hFcont a) ψ.continuous 0 ha₀ ha' t).trans_le (min_le_left ε (1 / 2 : ℝ))
  exact ⟨ψ, ψ.continuous, hψ,
    signed_monotone_periodic_of_tendsto (Eventually.of_forall hFsign) hFconverges⟩


theorem isClosed_isWeaklyMonotoneOnce :
    IsClosed {σ : C(loopCircle, loopCircle) | IsWeaklyMonotoneOnce σ} := by
  apply IsSeqClosed.isClosed
  intro σ τ hσ hlim
  exact IsWeaklyMonotoneOnce.of_forall_of_tendsto hσ hlim

theorem IsWeaklyMonotoneOnce.of_tendsto
    {A : Type*} {l : Filter A} [l.NeBot]
    {σ : A → C(loopCircle, loopCircle)} {τ : C(loopCircle, loopCircle)}
    (hσ : ∀ᶠ a in l, IsWeaklyMonotoneOnce (σ a)) (hlim : Tendsto σ l (𝓝 τ)) :
    IsWeaklyMonotoneOnce τ :=
  isClosed_isWeaklyMonotoneOnce.mem_of_tendsto hlim hσ

end DifferentialGeometry.Geometry

end
end
-- ====== end DifferentialGeometry/Topology/LoopSpace/WeaklyMonotone/Closure.lean ======

-- ====== begin DifferentialGeometry/Topology/LoopSpace/WeaklyMonotone/Oscillation.lean ======
section


noncomputable section

open Set

namespace AddCircle

theorem norm_coe_eq_of_nonneg_of_add_norm_lt {p x : ℝ} (hx : 0 ≤ x)
    (hxp : x + ‖(x : AddCircle p)‖ < p) : ‖(x : AddCircle p)‖ = x := by
  have hp : 0 < p := lt_of_le_of_lt (add_nonneg hx (norm_nonneg _)) hxp
  by_cases hhalf : x ≤ p / 2
  · have he := (norm_coe_eq_abs_iff p hp.ne').mpr (by
      rw [abs_of_nonneg hx, abs_of_pos hp]
      exact hhalf)
    simpa only [abs_of_nonneg hx] using he
  · have hxp' : x < p := lt_of_le_of_lt (le_add_of_nonneg_right (norm_nonneg _)) hxp
    have hsmall : |x - p| ≤ |p| / 2 := by
      rw [abs_of_pos hp, abs_of_nonpos (sub_nonpos.mpr hxp'.le)]
      linarith
    have he := (norm_coe_eq_abs_iff p hp.ne').mpr hsmall
    have hcoe : ((x - p : ℝ) : AddCircle p) = (x : AddCircle p) := by simp
    rw [hcoe, abs_of_nonpos (sub_nonpos.mpr hxp'.le)] at he
    linarith

theorem dist_coe_eq_sub_of_le_of_sub_add_dist_lt {p a b : ℝ} (hab : a ≤ b)
    (hgap : b - a + dist (b : AddCircle p) (a : AddCircle p) < p) :
    dist (b : AddCircle p) (a : AddCircle p) = b - a := by
  rw [dist_eq_norm, ← coe_sub] at hgap ⊢
  exact norm_coe_eq_of_nonneg_of_add_norm_lt (sub_nonneg.mpr hab) hgap

theorem dist_coe_le_dist_coe_of_monotone {p : ℝ} {f : ℝ → ℝ} (hf : Monotone f)
    {a b s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (hgap : f b - f a + dist (f b : AddCircle p) (f a : AddCircle p) < p) :
    dist (f s : AddCircle p) (f t : AddCircle p) ≤
      dist (f b : AddCircle p) (f a : AddCircle p) := by
  have hab : a ≤ b := hs.1.trans hs.2
  have he := dist_coe_eq_sub_of_le_of_sub_add_dist_lt (hf hab) hgap
  rw [he, dist_eq_norm, ← coe_sub]
  calc
    ‖((f s - f t : ℝ) : AddCircle p)‖ ≤ ‖f s - f t‖ :=
      QuotientAddGroup.norm_mk_le_norm
    _ ≤ f b - f a := by
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [hf hs.1, hf hs.2, hf ht.1, hf ht.2]

end AddCircle

end

noncomputable section

open Set

namespace DifferentialGeometry.Topology

theorem exists_pos_dist_comp_lt_of_map_thirds
    {M : Type*} [PseudoMetricSpace M] (γ : C(AddCircle (1 : ℝ), M))
    (hγ : _root_.Topology.IsEmbedding γ) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ f : CircleDeg1Lift,
      f (1 / 3) = f 0 + 1 / 3 → f (2 / 3) = f 0 + 2 / 3 →
      ∀ a b : ℝ, b - a ≤ 1 / 3 →
      dist (γ (f b : AddCircle (1 : ℝ))) (γ (f a : AddCircle (1 : ℝ))) < η →
      ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
        dist (γ (f s : AddCircle (1 : ℝ))) (γ (f t : AddCircle (1 : ℝ))) < ε := by
  have huγ : UniformContinuous γ := CompactSpace.uniformContinuous_of_continuous γ.continuous
  obtain ⟨δ, hδ, hδmap⟩ := Metric.uniformContinuous_iff.mp huγ ε hε
  let δ' := min δ (1 / 3 : ℝ)
  have hδ' : 0 < δ' := lt_min hδ (by norm_num)
  let : CompactSpace (range γ) := isCompact_iff_compactSpace.mp (isCompact_range γ.continuous)
  have hinv : UniformContinuous hγ.toHomeomorph.symm :=
    CompactSpace.uniformContinuous_of_continuous hγ.toHomeomorph.symm.continuous
  obtain ⟨η, hη, hηmap⟩ := Metric.uniformContinuous_iff.mp hinv δ' hδ'
  refine ⟨η, hη, ?_⟩
  intro f hf₁ hf₂ a b hab hclose s hs t ht
  have hcircle : dist (f b : AddCircle (1 : ℝ)) (f a : AddCircle (1 : ℝ)) < δ' := by
    have h := hηmap
      (a := ⟨γ (f b : AddCircle (1 : ℝ)), mem_range_self _⟩)
      (b := ⟨γ (f a : AddCircle (1 : ℝ)), mem_range_self _⟩) hclose
    change dist (hγ.toHomeomorph.symm (hγ.toHomeomorph (f b : AddCircle (1 : ℝ))))
      (hγ.toHomeomorph.symm (hγ.toHomeomorph (f a : AddCircle (1 : ℝ)))) < δ' at h
    simpa only [hγ.toHomeomorph.symm_apply_apply] using h
  have hgap : f b - f a + dist (f b : AddCircle (1 : ℝ)) (f a : AddCircle (1 : ℝ)) < 1 := by
    have hg := f.sub_le_two_thirds_of_map_thirds hf₁ hf₂ hab
    have hc := hcircle.trans_le (min_le_right δ (1 / 3 : ℝ))
    linarith
  apply hδmap
  exact (AddCircle.dist_coe_le_dist_coe_of_monotone f.monotone hs ht hgap).trans_lt
    (hcircle.trans_le (min_le_left δ (1 / 3 : ℝ)))

end DifferentialGeometry.Topology

end

noncomputable section

open Set

namespace DifferentialGeometry.Geometry

open DifferentialGeometry.Topology

theorem exists_pos_dist_comp_lt_of_three_fixed_points
    {M : Type*} [PseudoMetricSpace M] (γ : C(loopCircle, M))
    (hγ : _root_.Topology.IsEmbedding γ) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ σ : C(loopCircle, loopCircle), IsWeaklyMonotoneOnce σ →
      σ 0 = 0 → σ ((1 / 3 : ℝ) : loopCircle) = ((1 / 3 : ℝ) : loopCircle) →
      σ ((2 / 3 : ℝ) : loopCircle) = ((2 / 3 : ℝ) : loopCircle) →
      ∀ a b : ℝ, b - a ≤ 1 / 3 →
      dist (γ (σ (b : loopCircle))) (γ (σ (a : loopCircle))) < η →
      ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
        dist (γ (σ (s : loopCircle))) (γ (σ (t : loopCircle))) < ε := by
  obtain ⟨η, hη, hbound⟩ := exists_pos_dist_comp_lt_of_map_thirds γ hγ hε
  refine ⟨η, hη, ?_⟩
  intro σ hσ h0 h1 h2 a b hab hclose s hs t ht
  obtain ⟨ψ, _, hl, hm, hp, hψ0, hψ1, hψ2⟩ :=
    hσ.exists_monotone_lift_of_three_fixed_points
      (a := 1 / 3) (b := 2 / 3) (by norm_num) (by norm_num) (by norm_num) h0 h1 h2
  let f : CircleDeg1Lift := ⟨⟨ψ, hm⟩, hp⟩
  have hf₁ : f (1 / 3) = f 0 + 1 / 3 := by change ψ _ = ψ _ + _; rw [hψ0, hψ1]; ring
  have hf₂ : f (2 / 3) = f 0 + 2 / 3 := by change ψ _ = ψ _ + _; rw [hψ0, hψ2]; ring
  have hclose' : dist (γ (f b : loopCircle)) (γ (f a : loopCircle)) < η := by
    change dist (γ (ψ b : loopCircle)) (γ (ψ a : loopCircle)) < η
    simpa only [hl] using hclose
  have h := hbound f hf₁ hf₂ a b hab hclose' s hs t ht
  change dist (γ (ψ s : loopCircle)) (γ (ψ t : loopCircle)) < ε at h
  simpa only [hl] using h

end DifferentialGeometry.Geometry

end
end
-- ====== end DifferentialGeometry/Topology/LoopSpace/WeaklyMonotone/Oscillation.lean ======

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Euclidean/Trace/BoundaryCompactness.lean ======
section


noncomputable section

open Set MeasureTheory
open scoped NNReal
open DifferentialGeometry.Topology DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry

private theorem exists_pos_boundary_oscillation_lt_of_energy_bound_at
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (γ : C(loopCircle, E)) (hγ : _root_.Topology.IsEmbedding γ)
    {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (f : ℂ → E) (K : ℝ≥0), LipschitzWith K f →
      (∫ z in Metric.closedBall (0 : ℂ) 1, ‖fderiv ℝ f z‖ ^ 2) ≤ B →
      ∀ σ : C(loopCircle, loopCircle), IsWeaklyMonotoneOnce σ →
      σ 0 = 0 → σ ((1 / 3 : ℝ) : loopCircle) = ((1 / 3 : ℝ) : loopCircle) →
      σ ((2 / 3 : ℝ) : loopCircle) = ((2 / 3 : ℝ) : loopCircle) →
      (∀ t : ℝ, f (circleMap 0 1 (2 * Real.pi * t)) = γ (σ (t : loopCircle))) →
      ∀ (t₀ s : ℝ), s ∈ Icc (t₀ - δ) (t₀ + δ) →
      ∀ (t : ℝ), t ∈ Icc (t₀ - δ) (t₀ + δ) →
        dist (γ (σ (s : loopCircle))) (γ (σ (t : loopCircle))) < ε := by
  obtain ⟨η, hη, hηbound⟩ := exists_pos_dist_comp_lt_of_three_fixed_points γ hγ hε
  obtain ⟨r, hr, hrbound⟩ := exists_radius_circle_arc_oscillation_lt_of_energy_bound
    (E := E) (R := 1 / 2) (by norm_num) hB hη
  refine ⟨r / (2 * Real.pi), div_pos hr.1 (by positivity), ?_⟩
  intro f K hf henergy σ hσ h0 h1 h2 htrace t₀ s hs t ht
  let d : ℝ := t₀ - 1 / 2
  let e : ℂ ≃ₗᵢ[ℝ] ℂ := rotation (Circle.exp (2 * Real.pi * d))
  let F : ℂ → E := f ∘ e
  have hF : LipschitzWith K F := by
    simpa only [mul_one] using hf.comp e.isometry.lipschitzWith
  have hFenergy : (∫ z in Metric.closedBall (0 : ℂ) 1, ‖fderiv ℝ F z‖ ^ 2) ≤ B := by
    rw [e.integral_norm_fderiv_sq_comp_closedBall f 1]
    exact henergy
  have hFtrace (v : ℝ) : F (circleMap 0 1 (2 * Real.pi * v)) =
      γ (σ ((d + v : ℝ) : loopCircle)) := by
    dsimp only [F, Function.comp_apply, e]
    rw [rotation_exp_circleMap]
    convert htrace (d + v) using 1
    congr 2
    ring
  have hfi : IntegrableOn (fun z : ℂ => ‖fderiv ℝ F z‖ ^ 2)
      (Metric.closedBall (0 : ℂ) 1) := by
    apply (integrableOn_const (C := (K : ℝ) ^ 2)
      (isCompact_closedBall (0 : ℂ) 1).measure_ne_top).mono'
      ((measurable_fderiv ℝ F).norm.pow_const 2).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact (sq_le_sq₀ (norm_nonneg _) K.coe_nonneg).2 (norm_fderiv_le_of_lipschitz ℝ hF)
  have henergy' : (∫ z in Metric.closedBall (-1 : ℂ) (1 / 2) ∩
      Metric.closedBall (0 : ℂ) 1, ‖fderiv ℝ F z‖ ^ 2) ≤ B := by
    apply le_trans _ hFenergy
    exact setIntegral_mono_set hfi (Filter.Eventually.of_forall fun z => sq_nonneg _)
      (Filter.Eventually.of_forall fun z hz => hz.2)
  obtain ⟨ρ, hρ, hosc⟩ := hrbound (Metric.closedBall (0 : ℂ) 1)
    measurableSet_closedBall (-1) F K hF henergy'
  have hρ0 : 0 < ρ := hr.1.trans hρ.1
  have hρ1 : ρ < 1 := hρ.2.trans (by norm_num)
  let a := Real.arccos (ρ / 2)
  have ha0 : 0 ≤ a := Real.arccos_nonneg _
  have hapi : a ≤ Real.pi := Real.arccos_le_pi _
  have hcl := hosc (-a) ⟨by linarith, by linarith [Real.pi_pos]⟩
    a ⟨by linarith [Real.pi_pos], hapi⟩ (by linarith)
    (fun θ hθ => Complex.circleMap_neg_one_mem_closedBall ρ hρ0.le (by linarith) hθ)
  have hab : (d + (1 - a / Real.pi)) - (d + a / Real.pi) ≤ 1 / 3 := by
    have h := Real.one_sub_two_mul_arccos_div_pi_lt_one_third hρ1
    calc
      (d + (1 - a / Real.pi)) - (d + a / Real.pi) = 1 - 2 * Real.arccos (ρ / 2) / Real.pi := by
        dsimp only [a]
        ring
      _ ≤ 1 / 3 := h.le
  have hend : dist (γ (σ (((d + (1 - a / Real.pi) : ℝ)) : loopCircle)))
      (γ (σ ((d + a / Real.pi : ℝ) : loopCircle))) < η := by
    rw [← hFtrace, ← hFtrace, dist_eq_norm]
    have he1 := circleMap_neg_one_neg_arccos (by linarith : -2 ≤ ρ) (by linarith : ρ ≤ 2)
    have he2 := circleMap_neg_one_arccos (by linarith : -2 ≤ ρ) (by linarith : ρ ≤ 2)
    change ‖F (circleMap (-1) ρ (-Real.arccos (ρ / 2))) -
      F (circleMap (-1) ρ (Real.arccos (ρ / 2)))‖ < η at hcl
    rw [he1, he2] at hcl
    convert hcl using 2
    refine congrArg₂ _ ?_ ?_ <;> dsimp only [a] <;> field_simp
  have hsin : s ∈ Icc (d + a / Real.pi) (d + (1 - a / Real.pi)) := by
    have hs' : s - d ∈ Icc (1 / 2 - r / (2 * Real.pi)) (1 / 2 + r / (2 * Real.pi)) := by
      constructor <;> dsimp only [d] <;> linarith [hs.1, hs.2]
    have h := Real.Icc_subset_arccos_div_pi hρ.1.le hρ0.le (by linarith) hs'
    constructor <;> dsimp only [a] <;> linarith [h.1, h.2]
  have htin : t ∈ Icc (d + a / Real.pi) (d + (1 - a / Real.pi)) := by
    have ht' : t - d ∈ Icc (1 / 2 - r / (2 * Real.pi)) (1 / 2 + r / (2 * Real.pi)) := by
      constructor <;> dsimp only [d] <;> linarith [ht.1, ht.2]
    have h := Real.Icc_subset_arccos_div_pi hρ.1.le hρ0.le (by linarith) ht'
    constructor <;> dsimp only [a] <;> linarith [h.1, h.2]
  exact hηbound σ hσ h0 h1 h2 (d + a / Real.pi) (d + (1 - a / Real.pi)) hab hend s
    hsin t htin


theorem exists_pos_boundary_oscillation_lt_of_energy_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (γ : C(loopCircle, E)) (hγ : _root_.Topology.IsEmbedding γ)
    {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (f : ℂ → E) (K : ℝ≥0), LipschitzWith K f →
      (∫ z in Metric.closedBall (0 : ℂ) 1, ‖fderiv ℝ f z‖ ^ 2) ≤ B →
      ∀ σ : C(loopCircle, loopCircle), IsWeaklyMonotoneOnce σ →
      σ 0 = 0 → σ ((1 / 3 : ℝ) : loopCircle) = ((1 / 3 : ℝ) : loopCircle) →
      σ ((2 / 3 : ℝ) : loopCircle) = ((2 / 3 : ℝ) : loopCircle) →
      (∀ t : ℝ, f (circleMap 0 1 (2 * Real.pi * t)) = γ (σ (t : loopCircle))) →
      ∀ x y : loopCircle, dist x y < δ → dist (γ (σ x)) (γ (σ y)) < ε := by
  obtain ⟨δ, hδ, hbound⟩ := exists_pos_boundary_oscillation_lt_of_energy_bound_at γ hγ hB hε
  refine ⟨δ, hδ, ?_⟩
  intro f K hf henergy σ hσ h0 h1 h2 htrace x y hxy
  obtain ⟨v, hv⟩ := QuotientAddGroup.mk_surjective y
  have hnorm : ‖x - y‖ < δ := by simpa only [dist_eq_norm] using hxy
  obtain ⟨z, hz, hznorm⟩ := QuotientAddGroup.norm_lt_iff.mp hnorm
  have hzabs : |z| < δ := by simpa only [Real.norm_eq_abs] using hznorm
  have hzv : ((v + z : ℝ) : loopCircle) = x := by
    rw [AddCircle.coe_add, hv, hz]
    abel
  have h := hbound f K hf henergy σ hσ h0 h1 h2 htrace v (v + z)
    (by constructor <;> linarith [(abs_lt.mp hzabs).1, (abs_lt.mp hzabs).2]) v
    (by constructor <;> linarith)
  simpa only [hzv, hv] using h

theorem uniform_equicontinuous_boundary_trace_of_energy_bound
    {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (γ : C(loopCircle, E)) (hγ : _root_.Topology.IsEmbedding γ)
    {B : ℝ} (hB : 0 ≤ B) (f : ι → ℂ → E) (K : ι → ℝ≥0)
    (hf : ∀ i, LipschitzWith (K i) (f i))
    (henergy : ∀ i, (∫ z in Metric.closedBall (0 : ℂ) 1, ‖fderiv ℝ (f i) z‖ ^ 2) ≤ B)
    (σ : ι → C(loopCircle, loopCircle)) (hσ : ∀ i, IsWeaklyMonotoneOnce (σ i))
    (h0 : ∀ i, σ i 0 = 0)
    (h1 : ∀ i, σ i ((1 / 3 : ℝ) : loopCircle) = ((1 / 3 : ℝ) : loopCircle))
    (h2 : ∀ i, σ i ((2 / 3 : ℝ) : loopCircle) = ((2 / 3 : ℝ) : loopCircle))
    (htrace : ∀ i (t : ℝ), f i (circleMap 0 1 (2 * Real.pi * t)) = γ (σ i (t : loopCircle))) :
    UniformEquicontinuous (fun i x => γ (σ i x)) := by
  apply Metric.uniformEquicontinuous_iff.mpr
  intro ε hε
  obtain ⟨δ, hδ, hbound⟩ := exists_pos_boundary_oscillation_lt_of_energy_bound γ hγ hB hε
  exact ⟨δ, hδ, fun x y hxy i =>
    hbound (f i) (K i) (hf i) (henergy i) (σ i) (hσ i) (h0 i) (h1 i) (h2 i) (htrace i) x y hxy⟩


theorem uniform_equicontinuous_circle_restriction_of_normalized_trace_energy_bound
    {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (γ : C(loopCircle, E)) (hγ : _root_.Topology.IsEmbedding γ)
    {B : ℝ} (hB : 0 ≤ B) (f : ι → ℂ → E) (K : ι → ℝ≥0)
    (hf : ∀ i, LipschitzWith (K i) (f i))
    (henergy : ∀ i, (∫ z in Metric.closedBall (0 : ℂ) 1, ‖fderiv ℝ (f i) z‖ ^ 2) ≤ B)
    (σ : ι → C(loopCircle, loopCircle)) (hσ : ∀ i, IsWeaklyMonotoneOnce (σ i))
    (h0 : ∀ i, σ i 0 = 0)
    (h1 : ∀ i, σ i ((1 / 3 : ℝ) : loopCircle) = ((1 / 3 : ℝ) : loopCircle))
    (h2 : ∀ i, σ i ((2 / 3 : ℝ) : loopCircle) = ((2 / 3 : ℝ) : loopCircle))
    (htrace : ∀ i (t : ℝ), f i (circleMap 0 1 (2 * Real.pi * t)) = γ (σ i (t : loopCircle))) :
    UniformEquicontinuous (fun i (z : Circle) => f i z) := by
  have hbdry := uniform_equicontinuous_boundary_trace_of_energy_bound γ hγ hB f K hf henergy
    σ hσ h0 h1 h2 htrace
  have hident (i : ι) (x : loopCircle) : f i (AddCircle.toCircle x : ℂ) = γ (σ i x) := by
    obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective x
    simpa only [AddCircle.toCircle_apply_mk, Circle.coe_exp, div_one, circleMap_zero,
      Complex.ofReal_one, one_mul] using htrace i v
  let e := AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero
  have hinv (z : Circle) : AddCircle.toCircle (e.symm z) = z := by
    rw [← AddCircle.homeomorphCircle_apply one_ne_zero]
    exact e.apply_symm_apply z
  apply Metric.uniformEquicontinuous_iff.mpr
  intro ε hε
  obtain ⟨δ, hδ, hbound⟩ := Metric.uniformEquicontinuous_iff.mp hbdry ε hε
  refine ⟨δ, hδ, ?_⟩
  intro x y hxy i
  have hdist : dist (e.symm x) (e.symm y) < δ :=
    (show dist (e.symm x) (e.symm y) ≤ dist x y by
      simpa only [NNReal.coe_one, one_mul] using circle_parameter_lipschitz.dist_le_mul x y).trans_lt hxy
  have h := hbound (e.symm x) (e.symm y) hdist i
  rw [← hident, ← hident, hinv, hinv] at h
  exact h

end DifferentialGeometry.Geometry

end

noncomputable section

open Set Filter MeasureTheory ContinuousMap
open scoped Topology NNReal BoundedContinuousFunction
open DifferentialGeometry.Topology

namespace DifferentialGeometry.Geometry

private theorem uniform_equicontinuous_of_comp_embedding
    {ι M : Type*} [PseudoMetricSpace M] (γ : C(loopCircle, M))
    (hγ : _root_.Topology.IsEmbedding γ) (σ : ι → C(loopCircle, loopCircle))
    (h : UniformEquicontinuous (fun i x => γ (σ i x))) :
    UniformEquicontinuous (fun i x => σ i x) := by
  let : CompactSpace (range γ) := isCompact_iff_compactSpace.mp (isCompact_range γ.continuous)
  have hinv := CompactSpace.uniformContinuous_of_continuous hγ.toHomeomorph.symm.continuous
  apply Metric.uniformEquicontinuous_iff.mpr
  intro ε hε
  obtain ⟨η, hη, hηbound⟩ := Metric.uniformContinuous_iff.mp hinv ε hε
  obtain ⟨δ, hδ, hδbound⟩ := Metric.uniformEquicontinuous_iff.mp h η hη
  refine ⟨δ, hδ, fun x y hxy i => ?_⟩
  have hdist : dist (hγ.toHomeomorph (σ i x)) (hγ.toHomeomorph (σ i y)) < η :=
    hδbound x y hxy i
  simpa only [Homeomorph.symm_apply_apply] using hηbound hdist

private theorem exists_subseq_tendsto_of_equicontinuous_circle
    (σ : ℕ → C(loopCircle, loopCircle))
    (hσ : Equicontinuous (fun n x => σ n x)) :
    ∃ (τ : C(loopCircle, loopCircle)) (φ : ℕ → ℕ),
      StrictMono φ ∧ Tendsto (σ ∘ φ) atTop (𝓝 τ) := by
  classical
  let F : ℕ → loopCircle →ᵇ loopCircle := fun n => BoundedContinuousFunction.mkOfCompact (σ n)
  have hF : Equicontinuous ((↑) : range F → loopCircle → loopCircle) := by
    have heq : ((↑) : range F → loopCircle → loopCircle) =
        (fun n x => σ n x) ∘ (fun v : range F => Classical.choose v.property) := by
      funext v x
      exact congrArg (fun f : loopCircle →ᵇ loopCircle => f x)
        (Classical.choose_spec v.property).symm
    rw [heq]
    exact hσ.comp _
  have hc : IsCompact (closure (range F)) :=
    BoundedContinuousFunction.arzela_ascoli univ isCompact_univ (range F)
      (fun _ _ _ => mem_univ _) hF
  obtain ⟨τ, _, φ, hφ, hlim⟩ := hc.tendsto_subseq (fun n => subset_closure (mem_range_self n))
  refine ⟨τ.toContinuousMap, φ, hφ, ?_⟩
  exact ((isometryEquivBoundedOfCompact loopCircle loopCircle).symm.continuous.tendsto τ).comp hlim

theorem exists_subseq_tendsto_normalized_boundary_of_energy_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (γ : C(loopCircle, E)) (hγ : _root_.Topology.IsEmbedding γ)
    {B : ℝ} (f : ℕ → ℂ → E) (K : ℕ → ℝ≥0)
    (hf : ∀ n, LipschitzWith (K n) (f n))
    (henergy : ∀ n, (∫ z in Metric.closedBall (0 : ℂ) 1, ‖fderiv ℝ (f n) z‖ ^ 2) ≤ B)
    (σ : ℕ → C(loopCircle, loopCircle)) (hσ : ∀ n, IsWeaklyMonotoneOnce (σ n))
    (h0 : ∀ n, σ n 0 = 0)
    (h1 : ∀ n, σ n ((1 / 3 : ℝ) : loopCircle) = ((1 / 3 : ℝ) : loopCircle))
    (h2 : ∀ n, σ n ((2 / 3 : ℝ) : loopCircle) = ((2 / 3 : ℝ) : loopCircle))
    (htrace : ∀ n (t : ℝ), f n (circleMap 0 1 (2 * Real.pi * t)) = γ (σ n (t : loopCircle))) :
    ∃ (τ : C(loopCircle, loopCircle)) (φ : ℕ → ℕ),
      StrictMono φ ∧ IsWeaklyMonotoneOnce τ ∧
      τ 0 = 0 ∧ τ ((1 / 3 : ℝ) : loopCircle) = ((1 / 3 : ℝ) : loopCircle) ∧
      τ ((2 / 3 : ℝ) : loopCircle) = ((2 / 3 : ℝ) : loopCircle) ∧
      Tendsto (σ ∘ φ) atTop (𝓝 τ) ∧
      TendstoUniformly (fun n (t : loopCircle) =>
        f (φ n) (AddCircle.toCircle t : ℂ)) (fun t => γ (τ t)) atTop := by
  have hB : 0 ≤ B := (integral_nonneg fun z => sq_nonneg ‖fderiv ℝ (f 0) z‖).trans (henergy 0)
  have he := uniform_equicontinuous_boundary_trace_of_energy_bound γ hγ hB f K hf henergy
    σ hσ h0 h1 h2 htrace
  obtain ⟨τ, φ, hφ, hlim⟩ := exists_subseq_tendsto_of_equicontinuous_circle σ
    (uniform_equicontinuous_of_comp_embedding γ hγ σ he).equicontinuous
  have hfixed (t : loopCircle) (ht : ∀ n, σ n t = t) : τ t = t := by
    have hl := ((continuous_eval_const t).tendsto τ).comp hlim
    have heq : (fun n => (σ ∘ φ) n t) = fun _ : ℕ => t := by
      funext n
      exact ht (φ n)
    change Tendsto (fun n => (σ ∘ φ) n t) atTop (𝓝 (τ t)) at hl
    rw [heq] at hl
    exact tendsto_nhds_unique hl tendsto_const_nhds
  refine ⟨τ, φ, hφ, IsWeaklyMonotoneOnce.of_tendsto
    (Eventually.of_forall fun n => hσ (φ n)) hlim,
    hfixed 0 h0, hfixed _ h1, hfixed _ h2, hlim, ?_⟩
  have htraceLim : Tendsto (fun n => γ.comp (σ (φ n))) atTop (𝓝 (γ.comp τ)) :=
    ((continuous_postcomp γ).tendsto τ).comp hlim
  have huniform := ContinuousMap.tendsto_iff_tendstoUniformly.mp htraceLim
  have heq : (fun n (t : loopCircle) => f (φ n) (AddCircle.toCircle t : ℂ)) =
      fun n t => γ (σ (φ n) t) := by
    funext n t
    obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective t
    simpa only [AddCircle.toCircle_apply_mk, Circle.coe_exp, div_one, circleMap_zero,
      Complex.ofReal_one, one_mul] using htrace (φ n) v
  rw [heq]
  exact huniform

end DifferentialGeometry.Geometry

end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Euclidean/Trace/BoundaryCompactness.lean ======

-- ====== begin DifferentialGeometry/Geometry/MinimalSurface/Plateau/Boundary/Compactness.lean ======
section


noncomputable section

open Set Filter Function ContinuousMap
open scoped Topology
open DifferentialGeometry.Topology

namespace DifferentialGeometry.Geometry

private theorem DiskWeakJordanTrace.of_forall_of_tendsto
    {M A : Type*} [TopologicalSpace M] [T2Space M]
    {γ : freeLoop M} (hγ : Topology.IsEmbedding γ)
    {l : Filter A} [l.NeBot] {u : A → C(closedDisk, M)} {v : C(closedDisk, M)}
    (hu : ∀ a, DiskWeakJordanTrace γ (u a)) (hlim : Tendsto u l (𝓝 v)) :
    DiskWeakJordanTrace γ v := by
  classical
  choose σ hσ htrace using hu
  have htraceLim : Tendsto (fun a => diskTrace (u a)) l (𝓝 (diskTrace v)) :=
    (continuous_precomp diskBoundary).tendsto _ |>.comp hlim
  have hrange (t : loopCircle) : diskTrace v t ∈ range γ := by
    apply (isCompact_range γ.continuous).isClosed.mem_of_tendsto
      ((continuous_eval_const t).tendsto _ |>.comp htraceLim)
    exact Eventually.of_forall fun a =>
      ⟨σ a t, (congrArg (fun f : freeLoop M => f t) (htrace a)).symm⟩
  let τ : C(loopCircle, loopCircle) :=
    ⟨fun t => hγ.toHomeomorph.symm ⟨diskTrace v t, hrange t⟩,
      hγ.toHomeomorph.symm.continuous.comp ((diskTrace v).continuous.subtype_mk _)⟩
  have hτ : diskTrace v = γ.comp τ := by
    ext t
    exact congrArg Subtype.val (hγ.toHomeomorph.apply_symm_apply
      ⟨diskTrace v t, hrange t⟩) |>.symm
  have hσlim : Tendsto σ l (𝓝 τ) := by
    apply (isEmbedding_postcomp γ hγ).isInducing.tendsto_nhds_iff.mpr
    simpa only [Function.comp_def, ← htrace, ← hτ] using htraceLim
  exact ⟨τ, IsWeaklyMonotoneOnce.of_tendsto (Eventually.of_forall hσ) hσlim, hτ⟩

theorem isClosed_diskWeakJordanTrace
    {M : Type*} [TopologicalSpace M] [T2Space M]
    {γ : freeLoop M} (hγ : Topology.IsEmbedding γ) :
    IsClosed {u : C(closedDisk, M) | DiskWeakJordanTrace γ u} := by
  apply isClosed_iff_forall_filter.mpr
  intro u l hl hset hlim
  let S := {u : C(closedDisk, M) | DiskWeakJordanTrace γ u}
  let : l.NeBot := hl
  let : (comap ((↑) : S → C(closedDisk, M)) l).NeBot :=
    comap_coe_neBot_of_le_principal hset
  apply DiskWeakJordanTrace.of_forall_of_tendsto (l := comap ((↑) : S → C(closedDisk, M)) l)
    hγ (fun v : S => v.property)
  exact (tendsto_id.mono_right hlim).comp tendsto_comap

theorem DiskWeakJordanTrace.of_tendsto
    {M A : Type*} [TopologicalSpace M] [T2Space M]
    {γ : freeLoop M} (hγ : Topology.IsEmbedding γ)
    {l : Filter A} [l.NeBot] {u : A → C(closedDisk, M)} {v : C(closedDisk, M)}
    (hu : ∀ᶠ a in l, DiskWeakJordanTrace γ (u a)) (hlim : Tendsto u l (𝓝 v)) :
    DiskWeakJordanTrace γ v :=
  (isClosed_diskWeakJordanTrace hγ).mem_of_tendsto hlim hu

end DifferentialGeometry.Geometry

end

noncomputable section

open Manifold MeasureTheory Set ContinuousMap Filter
open DifferentialGeometry.Topology
open scoped Manifold ContDiff NNReal ENNReal Topology

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T3Space M]

theorem exists_subseq_tendsto_diskTrace_of_normalized_energy_bound
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (γ : freeLoop M) (hγ : _root_.Topology.IsEmbedding γ)
    (u : ℕ → C(closedDisk, M))
    (hLip : ∀ n, ∃ K : ℝ≥0, ∀ x y,
      riemannianEDistOf g (u n x) (u n y) ≤ (K : ℝ≥0∞) * edist x y)
    {B : ℝ} (henergy : ∀ n, riemannianDiskEnergy g (u n) ≤ B)
    (σ : ℕ → C(loopCircle, loopCircle)) (hσ : ∀ n, IsWeaklyMonotoneOnce (σ n))
    (htrace : ∀ n, diskTrace (u n) = γ.comp (σ n))
    (h0 : ∀ n, σ n 0 = 0)
    (h1 : ∀ n, σ n ((1 / 3 : ℝ) : loopCircle) = ((1 / 3 : ℝ) : loopCircle))
    (h2 : ∀ n, σ n ((2 / 3 : ℝ) : loopCircle) = ((2 / 3 : ℝ) : loopCircle)) :
    ∃ (τ : C(loopCircle, loopCircle)) (φ : ℕ → ℕ),
      StrictMono φ ∧ IsWeaklyMonotoneOnce τ ∧
      τ 0 = 0 ∧ τ ((1 / 3 : ℝ) : loopCircle) = ((1 / 3 : ℝ) : loopCircle) ∧
      τ ((2 / 3 : ℝ) : loopCircle) = ((2 / 3 : ℝ) : loopCircle) ∧
      Tendsto (σ ∘ φ) atTop (𝓝 τ) ∧
      Tendsto (fun n => diskTrace (u (φ n))) atTop (𝓝 (γ.comp τ)) := by
  obtain ⟨d, Φ, hΦ, hΦc, hΦγ⟩ :=
    exists_contMDiff_compactly_supported_euclidean_embedding_comp (I := 𝓘(ℝ, E)) γ hγ
  obtain ⟨C, _, hC⟩ := exists_integral_norm_fderiv_comp_diskExtension_sq_le_of_hasCompactSupport
    g (hΦ.of_le (by simp)) hΦc
  choose K hK using hLip
  let f : ℕ → ℂ → EuclideanSpace ℝ (Fin d) := fun n => Φ ∘ diskExtension (u n)
  let Γ : C(loopCircle, EuclideanSpace ℝ (Fin d)) := ⟨Φ ∘ γ, hΦ.continuous.comp γ.continuous⟩
  have hf (n : ℕ) : LipschitzWith (C * K n) (f n) := (hC (u n) (K n) (hK n)).1
  have hbound (n : ℕ) :
      (∫ z in Metric.closedBall (0 : ℂ) 1, ‖fderiv ℝ (f n) z‖ ^ 2) ≤
        4 * (C : ℝ) ^ 2 * B := by
    exact ((hC (u n) (K n) (hK n)).2.2).trans
      (mul_le_mul_of_nonneg_left (henergy n) (by positivity))
  have hboundary (n : ℕ) (t : ℝ) :
      f n (circleMap 0 1 (2 * Real.pi * t)) = Γ (σ n (t : loopCircle)) := by
    have he : circleMap 0 1 (2 * Real.pi * t) =
        (diskBoundary (t : loopCircle) : ℂ) := by
      rw [diskBoundary_coe]
      simp [circleMap]
    change Φ (diskExtension (u n) (circleMap 0 1 (2 * Real.pi * t))) =
      Φ (γ (σ n (t : loopCircle)))
    rw [he, diskExtension_coe]
    exact congrArg Φ (congrArg (fun v : freeLoop M => v (t : loopCircle)) (htrace n))
  obtain ⟨τ, φ, hφ, hτ, ht0, ht1, ht2, hlim, _⟩ :=
    exists_subseq_tendsto_normalized_boundary_of_energy_bound Γ
      hΦγ f (fun n => C * K n) hf hbound
      σ hσ h0 h1 h2 hboundary
  refine ⟨τ, φ, hφ, hτ, ht0, ht1, ht2, hlim, ?_⟩
  have hlim' := ((continuous_postcomp γ).tendsto τ).comp hlim
  change Tendsto (fun n => γ.comp (σ (φ n))) atTop (𝓝 (γ.comp τ)) at hlim'
  simpa only [htrace] using hlim'

end DifferentialGeometry.Geometry

end
end
-- ====== end DifferentialGeometry/Geometry/MinimalSurface/Plateau/Boundary/Compactness.lean ======
