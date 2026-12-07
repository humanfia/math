-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Calculus/MapConvergence/FiniteInverse.lean, DifferentialGeometry/Geometry/Compactness/CheegerGromov/NormalCoordinates/Transition/FiniteLimits.lean, DifferentialGeometry/Geometry/Exponential/Intrinsic/Framed/ClosedBallImage.lean, DifferentialGeometry/Topology/EMetricSpace/UniformImageCover.lean, DifferentialGeometry/Geometry/Compactness/CheegerGromov/NormalCoordinates/FiniteBallCover.lean, DifferentialGeometry/Geometry/Compactness/CheegerGromov/NormalCoordinates/BufferedChartCover.lean, DifferentialGeometry/Geometry/Compactness/CheegerGromov/NormalCoordinates/Metric/PointedLimits.lean, DifferentialGeometry/Geometry/Compactness/CheegerGromov/NormalCoordinates/Metric/TransitionCompatibility.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Calculus.MapConvergence.Composition
import Submission.DG.Analysis.Calculus.MapConvergence.SmoothInverseOn
import Submission.DG.Geometry.Compactness.CheegerGromov.BoundedGeometry.NormalCoordinates.TransitionBounds
import Submission.DG.Geometry.Exponential.NormalBall.Chart
import Submission.DG.Geometry.Compactness.CheegerGromov.NormalCoordinates.Transition.IntrinsicOverlap
import Submission.DG.Geometry.Exponential.Intrinsic.Framed.Coordinates
import Submission.DG.Geometry.Exponential.MinimizingGeodesic
import Mathlib.Topology.EMetricSpace.Lipschitz
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic
import Submission.DG.Geometry.Compactness.CheegerGromov.NormalCoordinates.Metric.IntrinsicLipschitz
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.LocalInjectivityRadiusDecay
import Submission.DG.Geometry.Compactness.CheegerGromov.NormalCoordinates.Metric.LocalJetBounds
import Submission.DG.Geometry.Exponential.Intrinsic.Framed.BallChartMetric
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.LocalConjugateRadius
import Submission.DG.Geometry.Compactness.CheegerGromov.NormalCoordinates.Metric.CenteredJetBounds
import Submission.DG.Geometry.Compactness.CheegerGromov.NormalCoordinates.Metric.FiniteLimits
import Submission.DG.Analysis.Calculus.MapConvergence.LimitIdentities

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Calculus/MapConvergence/FiniteInverse.lean ======
section


section

set_option autoImplicit false
noncomputable section
namespace DifferentialGeometry
namespace CheegerGromovCompactness
open Filter Topology

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem exists_finite_smooth_inverse_limit_subsequence_on
    {ι : Type*} [Finite ι]
    (U : ι → Set E) (V : ι → Set F)
    (Φ : ι → ℕ → E → F) (Ψ : ι → ℕ → F → E)
    (hU : ∀ i, IsOpen (U i)) (hV : ∀ i, IsOpen (V i))
    (hΦ : ∀ i k, ContDiffOn ℝ (⊤ : ℕ∞) (Φ i k) (U i))
    (hΨ : ∀ i k, ContDiffOn ℝ (⊤ : ℕ∞) (Ψ i k) (V i))
    (hbΦ : ∀ i, iteratedFDerivBoundsOnCompactsWithin (U i) (Φ i))
    (hbΨ : ∀ i, iteratedFDerivBoundsOnCompactsWithin (V i) (Ψ i))
    (hLeft : ∀ i k, ∀ x ∈ U i, Ψ i k (Φ i k x) = x)
    (hRight : ∀ i k, ∀ y ∈ V i, Φ i k (Ψ i k y) = y) :
    ∃ (φ : ℕ → ℕ) (Φinf : ι → E → F) (Ψinf : ι → F → E),
      StrictMono φ ∧
      (∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (Φinf i) (U i) ∧
        ContDiffOn ℝ (⊤ : ℕ∞) (Ψinf i) (V i) ∧
        MapCInfConvergenceOnCompacts (U i) (fun k => Φ i (φ k)) (Φinf i) ∧
        MapCInfConvergenceOnCompacts (V i) (fun k => Ψ i (φ k)) (Ψinf i) ∧
        (∀ x ∈ U i, Φinf i x ∈ V i → Ψinf i (Φinf i x) = x) ∧
        (∀ y ∈ V i, Ψinf i y ∈ U i → Φinf i (Ψinf i y) = y)) := by
  classical
  let QΦ : (i : ι) → (E → F) → Prop :=
    fun i f => ContDiffOn ℝ (⊤ : ℕ∞) f (U i)
  have hstepΦ : ∀ i (τ : ℕ → ℕ), StrictMono τ →
      ∃ (σ : ℕ → ℕ) (f : E → F), StrictMono σ ∧
        MapCInfConvergenceOnCompacts (U i)
          (fun n => Φ i (τ (σ n))) f ∧ QΦ i f := by
    intro i τ _
    obtain ⟨σ, f, hσ, hf, hconv⟩ :=
      exists_c_inf_convergent_subsequence_on (hU i) (fun n => Φ i (τ n))
        (fun n => hΦ i (τ n)) ((hbΦ i).comp_subseq τ)
    exact ⟨σ, f, hσ, hconv, hf⟩
  obtain ⟨φ, hφ, hΦall⟩ := exists_cInf_finite U Φ QΦ hstepΦ
  let Φinf : ι → E → F := fun i => Classical.choose (hΦall i)
  have hΦspec (i : ι) :
      MapCInfConvergenceOnCompacts (U i) (fun k => Φ i (φ k)) (Φinf i) ∧
      QΦ i (Φinf i) := Classical.choose_spec (hΦall i)
  let QΨ : (i : ι) → (F → E) → Prop :=
    fun i f => ContDiffOn ℝ (⊤ : ℕ∞) f (V i)
  have hstepΨ : ∀ i (τ : ℕ → ℕ), StrictMono τ →
      ∃ (σ : ℕ → ℕ) (f : F → E), StrictMono σ ∧
        MapCInfConvergenceOnCompacts (V i)
          (fun n => Ψ i (φ (τ (σ n)))) f ∧ QΨ i f := by
    intro i τ _
    obtain ⟨σ, f, hσ, hf, hconv⟩ :=
      exists_c_inf_convergent_subsequence_on (hV i)
        (fun n => Ψ i (φ (τ n)))
        (fun n => hΨ i (φ (τ n)))
        ((hbΨ i).comp_subseq (φ ∘ τ))
    exact ⟨σ, f, hσ, hconv, hf⟩
  obtain ⟨ρ, hρ, hΨall⟩ := exists_cInf_finite V (fun i n => Ψ i (φ n)) QΨ hstepΨ
  let ψ : ℕ → ℕ := φ ∘ ρ
  let Ψinf : ι → F → E := fun i => Classical.choose (hΨall i)
  have hΨspec (i : ι) :
      MapCInfConvergenceOnCompacts (V i) (fun k => Ψ i (φ (ρ k))) (Ψinf i) ∧
      QΨ i (Ψinf i) := Classical.choose_spec (hΨall i)
  refine ⟨ψ, Φinf, Ψinf, hφ.comp hρ, ?_⟩
  intro i
  have hFconv : MapCInfConvergenceOnCompacts (U i)
      (fun k => Φ i (ψ k)) (Φinf i) := by
    simpa only [ψ, Function.comp_apply] using (hΦspec i).1.comp_subseq hρ
  have hRconv : MapCInfConvergenceOnCompacts (V i)
      (fun k => Ψ i (ψ k)) (Ψinf i) := by
    simpa only [ψ, Function.comp_apply] using (hΨspec i).1
  refine ⟨(hΦspec i).2, (hΨspec i).2, hFconv, hRconv, ?_, ?_⟩
  · intro x hx hxV
    exact comp_eq_id_of_mapCInfConvergenceOnCompacts_on (hV i) hRconv
      (hΨspec i).2.continuousOn hFconv (fun k x' hx' => hLeft i (ψ k) x' hx') hx hxV
  · intro y hy hyU
    exact comp_eq_id_of_mapCInfConvergenceOnCompacts_on (hU i) hFconv
      (hΦspec i).2.continuousOn hRconv (fun k y' hy' => hRight i (ψ k) y' hy') hy hyU

end CheegerGromovCompactness
end DifferentialGeometry

end

end
end
-- ====== end DifferentialGeometry/Analysis/Calculus/MapConvergence/FiniteInverse.lean ======

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/NormalCoordinates/Transition/FiniteLimits.lean ======
section


section

set_option autoImplicit false

namespace DifferentialGeometry.CheegerGromovCompactness.MetricIsometry

open Filter Topology
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]

theorem isom_bounds_on_of_eventually_bounded
    [FiniteDimensional Real E]
    (B C : Nat → E → E →L[Real] E →L[Real] Real)
    (Phi : Nat → E → E) (U V : Set E)
    (hU : IsOpen U) (hV : IsOpen V)
    (hVnorm : ∃ Z : Real, ∀ y ∈ V, ‖y‖ ≤ Z)
    (hBsm : ∀ k, ContDiffOn Real (⊤ : ℕ∞) (B k) U)
    (hCsm : ∀ k, ContDiffOn Real (⊤ : ℕ∞) (C k) V)
    (hPhi : ∀ k, ContDiffOn Real (⊤ : ℕ∞) (Phi k) U)
    (hmap : ∀ k, Set.MapsTo (Phi k) U V)
    (hiso : ∀ k, ∀ x ∈ U, ∀ u v : E,
      B k x u v = C k (Phi k x)
        (fderiv Real (Phi k) x u) (fderiv Real (Phi k) x v))
    (hCsymm : ∀ k, ∀ y ∈ V, ∀ a b : E, C k y a b = C k y b a)
    (hBequiv : ∀ k, ∀ x ∈ U, ∀ q : E,
      (1 / 2 : Real) * ‖q‖ ^ 2 ≤ B k x q q ∧
        B k x q q ≤ 2 * ‖q‖ ^ 2)
    (hCequiv : ∀ k, ∀ y ∈ V, ∀ q : E,
      (1 / 2 : Real) * ‖q‖ ^ 2 ≤ C k y q q ∧
        C k y q q ≤ 2 * ‖q‖ ^ 2)
    (CB CC : Nat → Real)
    (hCB : ∀ i, 0 ≤ CB i) (hCC : ∀ i, 0 ≤ CC i)
    (hDB : ∀ i, ∀ᶠ k in atTop, ∀ x ∈ U,
      ‖iteratedFDeriv Real i (B k) x‖ ≤ CB i)
    (hDC : ∀ i, ∀ᶠ k in atTop, ∀ y ∈ V,
      ‖iteratedFDeriv Real i (C k) y‖ ≤ CC i) :
    iteratedFDerivBoundsOnCompactsWithin U Phi := by
  intro r K hK hKU
  rcases r with _ | r
  · obtain ⟨Z, hZ⟩ := hVnorm
    exact ⟨Z, fun k x hx => by
      rw [norm_iteratedFDeriv_zero]
      exact hZ (Phi k x) (hmap k (hKU hx))⟩
  · have htail : ∀ᶠ k in atTop, ∀ i : Fin (Nat.succ r + 1),
        (∀ x ∈ U, ‖iteratedFDeriv Real (i : Nat) (B k) x‖ ≤ CB i) ∧
          (∀ y ∈ V, ‖iteratedFDeriv Real (i : Nat) (C k) y‖ ≤ CC i) :=
      Filter.eventually_all.mpr fun i => (hDB i).and (hDC i)
    obtain ⟨n, hn⟩ := Filter.eventually_atTop.mp htail
    let D : Real := 1 + (Finset.range (Nat.succ r + 1)).sum (fun i => CB i + CC i)
    have hD1 : 1 ≤ D := by
      have hsum : 0 ≤ (Finset.range (Nat.succ r + 1)).sum (fun i => CB i + CC i) :=
        Finset.sum_nonneg fun i _ => add_nonneg (hCB i) (hCC i)
      dsimp only [D]
      linarith
    have hCB_D : ∀ i, i ≤ Nat.succ r → CB i ≤ D := by
      intro i hi
      have himem : i ∈ Finset.range (Nat.succ r + 1) := Finset.mem_range.mpr (by omega)
      have hterm : CB i + CC i ≤
          (Finset.range (Nat.succ r + 1)).sum (fun j => CB j + CC j) :=
        Finset.single_le_sum (fun j _ => add_nonneg (hCB j) (hCC j)) himem
      dsimp only [D]
      linarith [hCC i]
    have hCC_D : ∀ i, i ≤ Nat.succ r → CC i ≤ D := by
      intro i hi
      have himem : i ∈ Finset.range (Nat.succ r + 1) := Finset.mem_range.mpr (by omega)
      have hterm : CB i + CC i ≤
          (Finset.range (Nat.succ r + 1)).sum (fun j => CB j + CC j) :=
        Finset.single_le_sum (fun j _ => add_nonneg (hCB j) (hCC j)) himem
      dsimp only [D]
      linarith [hCB i]
    obtain ⟨Mtail, hMtail⟩ : ∃ Mt : Real, ∀ k, n ≤ k → ∀ x ∈ K,
        ‖iteratedFDeriv Real (Nat.succ r) (Phi k) x‖ ≤ Mt :=
      ⟨_, fun k hk x hx =>
        isom_deriv_on (B k) (C k) (Phi k) U V hU hV (hBsm k) (hCsm k) (hPhi k)
          (hmap k) (hiso k) (hCsymm k) (hBequiv k) (hCequiv k)
          (Nat.succ_le_succ (Nat.zero_le r)) (D := D)
          (fun i _ hir y hy =>
            ((hn k hk ⟨i, by omega⟩).1 y hy).trans
              ((hCB_D i hir).trans (le_self_pow₀ hD1 (by omega))))
          (fun i _ hir y hy =>
            ((hn k hk ⟨i, by omega⟩).2 y hy).trans
              ((hCC_D i hir).trans (le_self_pow₀ hD1 (by omega))))
          (hKU hx)⟩
    have hfin : ∀ k : Nat, ∃ Mₖ : Real, ∀ x ∈ K,
        ‖iteratedFDeriv Real (Nat.succ r) (Phi k) x‖ ≤ Mₖ := fun k => by
      obtain ⟨Mₖ, hMₖ⟩ := hK.exists_bound_of_continuousOn
        (((hPhi k).continuousOn_iteratedFDerivWithin (by exact_mod_cast le_top)
          hU.uniqueDiffOn).mono hKU)
      exact ⟨Mₖ, fun x hx => by
        rw [← iteratedFDerivWithin_of_isOpen (Nat.succ r) hU (hKU hx)]
        exact hMₖ x hx⟩
    choose Mₖ hMₖ using hfin
    let S : Finset Real := (Finset.range (n + 1)).image Mₖ
    have hSne : S.Nonempty :=
      ⟨Mₖ 0, Finset.mem_image.mpr
        ⟨0, Finset.mem_range.mpr (Nat.succ_pos _), rfl⟩⟩
    refine ⟨max Mtail (S.max' hSne), fun k x hx => ?_⟩
    rcases lt_or_ge k (n + 1) with hk | hk
    · have hm : Mₖ k ∈ S := Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩
      exact (hMₖ k x hx).trans
        ((Finset.le_max' S (Mₖ k) hm).trans (le_max_right _ _))
    · exact (hMtail k (Nat.le_of_succ_le hk) x hx).trans (le_max_left _ _)


end DifferentialGeometry.CheegerGromovCompactness.MetricIsometry


end

section

set_option autoImplicit false

namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates.NormalBallChart

open Filter Topology
open scoped ContDiff Manifold
open CheegerGromovCompactness

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners Real E H}
  [I.Boundaryless]
variable {M : Nat → Type u} [∀ k, TopologicalSpace (M k)] [∀ k, ChartedSpace H (M k)]
  [∀ k, IsManifold I ∞ (M k)] [∀ k, T2Space (TangentBundle I (M k))]

omit [I.Boundaryless] [∀ k, T2Space (TangentBundle I (M k))] in
theorem transition_bounds_on_of_eventually_bounded
    (g : ∀ k, SmoothRiemannianMetric I (M k))
    (x y : ∀ k, M k) (c : ∀ k, NormalBallChart (I := I) (x k))
    (d : ∀ k, NormalBallChart (I := I) (y k))
    (U V : Set E) (hU : IsOpen U) (hV : IsOpen V)
    (hVrad : ∀ k, V ⊆ Metric.ball (0 : E) (d k).radius)
    (hovl : ∀ k, (c k).OverlapOn (d k) U)
    (hmap : ∀ k, Set.MapsTo ((c k).transition (d k)) U V)
    (hcequiv : ∀ k z, z ∈ U → ∀ v : E,
      (1 / 2 : Real) * ‖v‖ ^ 2 ≤ (c k).metric (g k) z v v ∧
        (c k).metric (g k) z v v ≤ 2 * ‖v‖ ^ 2)
    (hdequiv : ∀ k z, z ∈ V → ∀ v : E,
      (1 / 2 : Real) * ‖v‖ ^ 2 ≤ (d k).metric (g k) z v v ∧
        (d k).metric (g k) z v v ≤ 2 * ‖v‖ ^ 2)
    (C D : Nat → Real) (hC : ∀ p, 0 ≤ C p) (hD : ∀ p, 0 ≤ D p)
    (hcjets : ∀ p, ∀ᶠ k in atTop, ∀ z ∈ U,
      ‖iteratedFDeriv Real p ((c k).metric (g k)) z‖ ≤ C p)
    (hdjets : ∀ p, ∀ᶠ k in atTop, ∀ z ∈ V,
      ‖iteratedFDeriv Real p ((d k).metric (g k)) z‖ ≤ D p) :
    iteratedFDerivBoundsOnCompactsWithin U (fun k => (c k).transition (d k)) := by
  have hVnorm : ∃ Z : Real, ∀ z ∈ V, ‖z‖ ≤ Z := by
    refine ⟨(d 0).radius, ?_⟩
    intro z hz
    simpa only [dist_zero_right] using (Metric.mem_ball.mp ((hVrad 0) hz)).le
  apply MetricIsometry.isom_bounds_on_of_eventually_bounded
    (fun k => (c k).metric (g k)) (fun k => (d k).metric (g k))
    (fun k => (c k).transition (d k)) U V hU hV hVnorm
  · intro k
    exact (c k).metric_cont_diff_on (g k) hU
      ((c k).smooth_to.mono fun z hz => (hovl k z hz).1)
  · intro k
    exact (d k).metric_cont_diff_on (g k) hV ((d k).smooth_to.mono (hVrad k))
  · exact fun k => (c k).transition_smooth (d k) (hovl k)
  · exact hmap
  · exact fun k z hz u v => ((c k).transition_isom (g k) (d k) (hovl k) hz u v).symm
  · intro k z hz u v
    rw [(d k).metric_apply, (d k).metric_apply]
    exact (g k).symm _ _ _
  · exact hcequiv
  · exact hdequiv
  · exact hC
  · exact hD
  · exact hcjets
  · exact hdjets

omit [I.Boundaryless] [∀ k, T2Space (TangentBundle I (M k))] in
theorem exists_transition_limit_subsequence_of_eventually_bounded
    (g : ∀ k, SmoothRiemannianMetric I (M k))
    (x y : ∀ k, M k) (c : ∀ k, NormalBallChart (I := I) (x k))
    (d : ∀ k, NormalBallChart (I := I) (y k))
    (U V Ua Va : Set E) (hU : IsOpen U) (hV : IsOpen V)
    (hUa : IsOpen Ua) (hVa : IsOpen Va)
    (hUUa : U ⊆ Ua) (hVVa : V ⊆ Va)
    (hUarad : ∀ k, Ua ⊆ Metric.ball (0 : E) (c k).radius)
    (hVarad : ∀ k, Va ⊆ Metric.ball (0 : E) (d k).radius)
    (hovl : ∀ k, (c k).OverlapOn (d k) U)
    (hovlrev : ∀ k, (d k).OverlapOn (c k) V)
    (hmap : ∀ k, Set.MapsTo ((c k).transition (d k)) U Va)
    (hmaprev : ∀ k, Set.MapsTo ((d k).transition (c k)) V Ua)
    (hcequiv : ∀ k z, z ∈ Ua → ∀ v : E,
      (1 / 2 : Real) * ‖v‖ ^ 2 ≤ (c k).metric (g k) z v v ∧
        (c k).metric (g k) z v v ≤ 2 * ‖v‖ ^ 2)
    (hdequiv : ∀ k z, z ∈ Va → ∀ v : E,
      (1 / 2 : Real) * ‖v‖ ^ 2 ≤ (d k).metric (g k) z v v ∧
        (d k).metric (g k) z v v ≤ 2 * ‖v‖ ^ 2)
    (C D : Nat → Real) (hC : ∀ p, 0 ≤ C p) (hD : ∀ p, 0 ≤ D p)
    (hcjets : ∀ p, ∀ᶠ k in atTop, ∀ z ∈ Ua,
      ‖iteratedFDeriv Real p ((c k).metric (g k)) z‖ ≤ C p)
    (hdjets : ∀ p, ∀ᶠ k in atTop, ∀ z ∈ Va,
      ‖iteratedFDeriv Real p ((d k).metric (g k)) z‖ ≤ D p) :
    ∃ (phi : Nat → Nat) (Jinf Jbarinf : E → E), StrictMono phi ∧
      ContDiffOn Real (⊤ : ℕ∞) Jinf U ∧ ContDiffOn Real (⊤ : ℕ∞) Jbarinf V ∧
      MapCInfConvergenceOnCompacts U (fun k => (c (phi k)).transition (d (phi k))) Jinf ∧
      MapCInfConvergenceOnCompacts V (fun k => (d (phi k)).transition (c (phi k))) Jbarinf ∧
      (∀ z ∈ U, Jinf z ∈ V → Jbarinf (Jinf z) = z) ∧
      (∀ z ∈ V, Jbarinf z ∈ U → Jinf (Jbarinf z) = z) := by
  apply exists_smooth_inverse_limit_subsequence_on hU hV
    (fun k => (c k).transition (d k)) (fun k => (d k).transition (c k))
    (fun k => (c k).transition_smooth (d k) (hovl k))
    (fun k => (d k).transition_smooth (c k) (hovlrev k))
  · apply transition_bounds_on_of_eventually_bounded g x y c d U Va hU hVa
      hVarad hovl hmap
      (fun k z hz v => hcequiv k z (hUUa hz) v) hdequiv C D hC hD
    · intro p
      filter_upwards [hcjets p] with k hk
      exact fun z hz => hk z (hUUa hz)
    · exact hdjets
  · apply transition_bounds_on_of_eventually_bounded g y x d c V Ua hV hUa
      hUarad hovlrev hmaprev
      (fun k z hz v => hdequiv k z (hVVa hz) v) hcequiv D C hD hC
    · intro p
      filter_upwards [hdjets p] with k hk
      exact fun z hz => hk z (hVVa hz)
    · exact hcjets
  · exact fun k z hz => (c k).transition_cancel (d k) (hovl k) hz
  · exact fun k z hz => (d k).transition_cancel (c k) (hovlrev k) hz

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates.NormalBallChart


end

section

set_option autoImplicit false

namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates.NormalBallChart

open Filter Topology
open scoped ContDiff Manifold
open CheegerGromovCompactness

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners Real E H}
variable {M : Nat → Type u} [∀ k, TopologicalSpace (M k)] [∀ k, ChartedSpace H (M k)]
  [∀ k, IsManifold I ∞ (M k)]

theorem exists_finite_transition_limit_subsequence_of_eventually_bounded
    {ι : Type*} [Finite ι]
    (g : ∀ k, SmoothRiemannianMetric I (M k))
    (x y : ι → ∀ k, M k)
    (c : ∀ i k, NormalBallChart (I := I) (x i k))
    (d : ∀ i k, NormalBallChart (I := I) (y i k))
    (U V Ua Va : ι → Set E)
    (hU : ∀ i, IsOpen (U i)) (hV : ∀ i, IsOpen (V i))
    (hUa : ∀ i, IsOpen (Ua i)) (hVa : ∀ i, IsOpen (Va i))
    (hUUa : ∀ i, U i ⊆ Ua i) (hVVa : ∀ i, V i ⊆ Va i)
    (hUarad : ∀ i k, Ua i ⊆ Metric.ball (0 : E) (c i k).radius)
    (hVarad : ∀ i k, Va i ⊆ Metric.ball (0 : E) (d i k).radius)
    (hovl : ∀ i k, (c i k).OverlapOn (d i k) (U i))
    (hovlrev : ∀ i k, (d i k).OverlapOn (c i k) (V i))
    (hmap : ∀ i k, Set.MapsTo ((c i k).transition (d i k)) (U i) (Va i))
    (hmaprev : ∀ i k, Set.MapsTo ((d i k).transition (c i k)) (V i) (Ua i))
    (hcequiv : ∀ i k z, z ∈ Ua i → ∀ v : E,
      (1 / 2 : Real) * ‖v‖ ^ 2 ≤ (c i k).metric (g k) z v v ∧
        (c i k).metric (g k) z v v ≤ 2 * ‖v‖ ^ 2)
    (hdequiv : ∀ i k z, z ∈ Va i → ∀ v : E,
      (1 / 2 : Real) * ‖v‖ ^ 2 ≤ (d i k).metric (g k) z v v ∧
        (d i k).metric (g k) z v v ≤ 2 * ‖v‖ ^ 2)
    (C D : ι → Nat → Real)
    (hC : ∀ i p, 0 ≤ C i p) (hD : ∀ i p, 0 ≤ D i p)
    (hcjets : ∀ i p, ∀ᶠ k in atTop, ∀ z ∈ Ua i,
      ‖iteratedFDeriv Real p ((c i k).metric (g k)) z‖ ≤ C i p)
    (hdjets : ∀ i p, ∀ᶠ k in atTop, ∀ z ∈ Va i,
      ‖iteratedFDeriv Real p ((d i k).metric (g k)) z‖ ≤ D i p) :
    ∃ (phi : Nat → Nat) (Jinf Jbarinf : ι → E → E), StrictMono phi ∧
      ∀ i, ContDiffOn Real (⊤ : ℕ∞) (Jinf i) (U i) ∧
        ContDiffOn Real (⊤ : ℕ∞) (Jbarinf i) (V i) ∧
        MapCInfConvergenceOnCompacts (U i)
          (fun k => (c i (phi k)).transition (d i (phi k))) (Jinf i) ∧
        MapCInfConvergenceOnCompacts (V i)
          (fun k => (d i (phi k)).transition (c i (phi k))) (Jbarinf i) ∧
        (∀ z ∈ U i, Jinf i z ∈ V i → Jbarinf i (Jinf i z) = z) ∧
        (∀ z ∈ V i, Jbarinf i z ∈ U i → Jinf i (Jbarinf i z) = z) := by
  apply exists_finite_smooth_inverse_limit_subsequence_on U V
    (fun i k => (c i k).transition (d i k))
    (fun i k => (d i k).transition (c i k)) hU hV
    (fun i k => (c i k).transition_smooth (d i k) (hovl i k))
    (fun i k => (d i k).transition_smooth (c i k) (hovlrev i k))
  · intro i
    apply transition_bounds_on_of_eventually_bounded g (x i) (y i) (c i) (d i)
      (U i) (Va i) (hU i) (hVa i) (hVarad i) (hovl i) (hmap i)
      (fun k z hz v => hcequiv i k z (hUUa i hz) v) (hdequiv i)
      (C i) (D i) (hC i) (hD i)
    · intro p
      filter_upwards [hcjets i p] with k hk
      exact fun z hz => hk z (hUUa i hz)
    · exact hdjets i
  · intro i
    apply transition_bounds_on_of_eventually_bounded g (y i) (x i) (d i) (c i)
      (V i) (Ua i) (hV i) (hUa i) (hUarad i) (hovlrev i) (hmaprev i)
      (fun k z hz v => hdequiv i k z (hVVa i hz) v) (hcequiv i)
      (D i) (C i) (hD i) (hC i)
    · intro p
      filter_upwards [hdjets i p] with k hk
      exact fun z hz => hk z (hVVa i hz)
    · exact hcjets i
  · exact fun i k z hz => (c i k).transition_cancel (d i k) (hovl i k) hz
  · exact fun i k z hz => (d i k).transition_cancel (c i k) (hovlrev i k) hz

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates.NormalBallChart


end

section

set_option autoImplicit false

noncomputable section

open Bundle Filter
open scoped Bundle Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E]
  [InnerProductSpace Real E] [FiniteDimensional Real E]
  [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Nat → Type u}
  [∀ k, TopologicalSpace (M k)] [∀ k, ChartedSpace H (M k)]
  [∀ k, IsManifold I ∞ (M k)] [∀ k, T2Space (M k)]
  [∀ k, SigmaCompactSpace (M k)]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [∀ k, PseudoEMetricSpace (M k)]
  [∀ k, RiemannianBundle (fun x : M k => TangentSpace I x)]
  [∀ k, IsRiemannianManifold I (M k)] [∀ k, CompleteSpace (M k)]
  [∀ k, IsContinuousRiemannianBundle E (fun x : M k => TangentSpace I x)]

theorem IntrinsicBallChart.exists_finite_transition_limit_subsequence
    {ι : Type*} [Finite ι]
    (g : ∀ k, SmoothRiemannianMetric I (M k))
    (hEnorm : ∀ k (x : M k) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt ((g k).inner x v v)))
    (x : ι → ∀ k, M k) {ρ : Real} (hρ : 0 < ρ)
    (c : ∀ i k, IntrinsicBallChart (I := I) (g k) (hEnorm k) (x i k) ρ)
    (hequiv : ∀ i k z, z ∈ Metric.ball (0 : E) ρ → ∀ v : E,
      (1 / 2 : Real) * ‖v‖ ^ 2 ≤
          ((c i k).toNormalBallChart (g k) (hEnorm k) (x i k) hρ).metric (g k) z v v ∧
        ((c i k).toNormalBallChart (g k) (hEnorm k) (x i k) hρ).metric (g k) z v v ≤
          2 * ‖v‖ ^ 2)
    (C : ι → Nat → Real) (hC : ∀ i p, 0 ≤ C i p)
    (hjets : ∀ i p, ∀ᶠ k in atTop, ∀ z ∈ Metric.ball (0 : E) ρ,
      ‖iteratedFDeriv Real p
        (((c i k).toNormalBallChart (g k) (hEnorm k) (x i k) hρ).metric (g k)) z‖ ≤
          C i p) :
    ∃ phi : Nat → Nat, StrictMono phi ∧ ∃ near : ι → ι → Bool,
      (∀ k i j,
        (near i j = true → edist (x i (phi k)) (x j (phi k)) < ENNReal.ofReal (ρ / 4)) ∧
        (near i j = false → ENNReal.ofReal (ρ / 4) ≤ edist (x i (phi k)) (x j (phi k)))) ∧
      (∀ k i j, near i j = false →
        Disjoint ((c i (phi k)).hom '' Metric.ball (0 : E) (ρ / 10))
          ((c j (phi k)).hom '' Metric.ball (0 : E) (ρ / 10))) ∧
      ∃ Jinf Jbarinf : {a : ι × ι // near a.1 a.2 = true} → E → E,
        ∀ a, ContDiffOn Real (⊤ : ℕ∞) (Jinf a) (Metric.ball (0 : E) (ρ / 2)) ∧
          ContDiffOn Real (⊤ : ℕ∞) (Jbarinf a) (Metric.ball (0 : E) (ρ / 2)) ∧
          CheegerGromovCompactness.MapCInfConvergenceOnCompacts
            (Metric.ball (0 : E) (ρ / 2))
            (fun k =>
              ((c a.1.1 (phi k)).toNormalBallChart
                (g (phi k)) (hEnorm (phi k)) (x a.1.1 (phi k)) hρ).transition
              ((c a.1.2 (phi k)).toNormalBallChart
                (g (phi k)) (hEnorm (phi k)) (x a.1.2 (phi k)) hρ)) (Jinf a) ∧
          CheegerGromovCompactness.MapCInfConvergenceOnCompacts
            (Metric.ball (0 : E) (ρ / 2))
            (fun k =>
              ((c a.1.2 (phi k)).toNormalBallChart
                (g (phi k)) (hEnorm (phi k)) (x a.1.2 (phi k)) hρ).transition
              ((c a.1.1 (phi k)).toNormalBallChart
                (g (phi k)) (hEnorm (phi k)) (x a.1.1 (phi k)) hρ)) (Jbarinf a) ∧
          (∀ z ∈ Metric.ball (0 : E) (ρ / 2),
            Jinf a z ∈ Metric.ball (0 : E) (ρ / 2) → Jbarinf a (Jinf a z) = z) ∧
          (∀ z ∈ Metric.ball (0 : E) (ρ / 2),
            Jbarinf a z ∈ Metric.ball (0 : E) (ρ / 2) → Jinf a (Jbarinf a z) = z) := by
  classical
  obtain ⟨phi0, hphi0, near, hnear⟩ :=
    EMetric.exists_subseq_eventually_edist_lt_or_ge x (ENNReal.ofReal (ρ / 4))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hnear
  let τ : Nat → Nat := fun k => phi0 (N + k)
  have hτ : StrictMono τ := hphi0.comp (fun _ _ h => Nat.add_lt_add_left h N)
  have hclass : ∀ k i j,
      (near i j = true → edist (x i (τ k)) (x j (τ k)) < ENNReal.ofReal (ρ / 4)) ∧
      (near i j = false → ENNReal.ofReal (ρ / 4) ≤ edist (x i (τ k)) (x j (τ k))) :=
    fun k => hN (N + k) (Nat.le_add_right N k)
  let nc : ∀ i k, NormalBallChart (I := I) (x i (τ k)) := fun i k =>
    (c i (τ k)).toNormalBallChart (g (τ k)) (hEnorm (τ k)) (x i (τ k)) hρ
  let P := {a : ι × ι // near a.1 a.2 = true}
  have hhalf : ρ / 2 ≤ ρ := by linarith
  have hbuffer : 3 * ρ / 4 ≤ ρ := by linarith
  have hsub : ρ / 2 ≤ 3 * ρ / 4 := by linarith
  have hnonneg : 0 ≤ ρ / 2 := le_of_lt (div_pos hρ (by norm_num : (0:ℝ) < 2))
  have hsum : ENNReal.ofReal (ρ / 4) + ENNReal.ofReal (ρ / 2) =
      ENNReal.ofReal (3 * ρ / 4) := by
    rw [← ENNReal.ofReal_add (by positivity : 0 ≤ ρ / 4) hnonneg]
    congr 1
    ring
  have hmargin : ∀ a : P, ∀ k,
      edist (x a.1.1 (τ k)) (x a.1.2 (τ k)) + ENNReal.ofReal (ρ / 2) ≤
        ENNReal.ofReal (3 * ρ / 4) := by
    intro a k
    rw [← hsum]
    simpa only [add_comm] using add_le_add_right ((hclass k a.1.1 a.1.2).1 a.2).le (ENNReal.ofReal (ρ / 2))
  have hmarginrev : ∀ a : P, ∀ k,
      edist (x a.1.2 (τ k)) (x a.1.1 (τ k)) + ENNReal.ofReal (ρ / 2) ≤
        ENNReal.ofReal (3 * ρ / 4) := by
    intro a k
    rw [edist_comm]
    exact hmargin a k
  have hovl : ∀ a : P, ∀ k,
      (nc a.1.1 k).OverlapOn (nc a.1.2 k) (Metric.ball (0 : E) (ρ / 2)) := by
    intro a k
    exact (c a.1.1 (τ k)).overlap_on_ball_of_edist_add_le
      (g (τ k)) (hEnorm (τ k)) (x a.1.1 (τ k)) (x a.1.2 (τ k))
      (c a.1.2 (τ k)) hρ hρ hhalf
      ((hmargin a k).trans (ENNReal.ofReal_le_ofReal hbuffer))
  have hovlrev : ∀ a : P, ∀ k,
      (nc a.1.2 k).OverlapOn (nc a.1.1 k) (Metric.ball (0 : E) (ρ / 2)) := by
    intro a k
    exact (c a.1.2 (τ k)).overlap_on_ball_of_edist_add_le
      (g (τ k)) (hEnorm (τ k)) (x a.1.2 (τ k)) (x a.1.1 (τ k))
      (c a.1.1 (τ k)) hρ hρ hhalf
      ((hmarginrev a k).trans (ENNReal.ofReal_le_ofReal hbuffer))
  have hmap : ∀ a : P, ∀ k, Set.MapsTo ((nc a.1.1 k).transition (nc a.1.2 k))
      (Metric.ball (0 : E) (ρ / 2)) (Metric.ball (0 : E) (3 * ρ / 4)) := by
    intro a k
    exact (c a.1.1 (τ k)).transition_maps_to_ball_of_edist_add_le
      (g (τ k)) (hEnorm (τ k)) (x a.1.1 (τ k)) (x a.1.2 (τ k))
      (c a.1.2 (τ k)) hρ hρ hhalf hbuffer (hmargin a k)
  have hmaprev : ∀ a : P, ∀ k, Set.MapsTo ((nc a.1.2 k).transition (nc a.1.1 k))
      (Metric.ball (0 : E) (ρ / 2)) (Metric.ball (0 : E) (3 * ρ / 4)) := by
    intro a k
    exact (c a.1.2 (τ k)).transition_maps_to_ball_of_edist_add_le
      (g (τ k)) (hEnorm (τ k)) (x a.1.2 (τ k)) (x a.1.1 (τ k))
      (c a.1.1 (τ k)) hρ hρ hhalf hbuffer (hmarginrev a k)
  have hjetτ : ∀ i p, ∀ᶠ k in atTop, ∀ z ∈ Metric.ball (0 : E) (3 * ρ / 4),
      ‖iteratedFDeriv Real p ((nc i k).metric (g (τ k))) z‖ ≤ C i p := by
    intro i p
    filter_upwards [hτ.tendsto_atTop.eventually (hjets i p)] with k hk
    exact fun z hz => hk z (Metric.ball_subset_ball hbuffer hz)
  obtain ⟨psi, Jinf, Jbarinf, hpsi, hlim⟩ :=
    NormalBallChart.exists_finite_transition_limit_subsequence_of_eventually_bounded
      (fun k => g (τ k)) (fun a : P => fun k => x a.1.1 (τ k))
      (fun a : P => fun k => x a.1.2 (τ k))
      (fun a : P => nc a.1.1) (fun a : P => nc a.1.2)
      (fun _ => Metric.ball (0 : E) (ρ / 2)) (fun _ => Metric.ball (0 : E) (ρ / 2))
      (fun _ => Metric.ball (0 : E) (3 * ρ / 4))
      (fun _ => Metric.ball (0 : E) (3 * ρ / 4))
      (fun _ => Metric.isOpen_ball) (fun _ => Metric.isOpen_ball)
      (fun _ => Metric.isOpen_ball) (fun _ => Metric.isOpen_ball)
      (fun _ => Metric.ball_subset_ball hsub) (fun _ => Metric.ball_subset_ball hsub)
      (fun _ _ => Metric.ball_subset_ball hbuffer)
      (fun _ _ => Metric.ball_subset_ball hbuffer) hovl hovlrev hmap hmaprev
      (fun a k z hz v => hequiv a.1.1 (τ k) z (Metric.ball_subset_ball hbuffer hz) v)
      (fun a k z hz v => hequiv a.1.2 (τ k) z (Metric.ball_subset_ball hbuffer hz) v)
      (fun a => C a.1.1) (fun a => C a.1.2) (fun a => hC a.1.1) (fun a => hC a.1.2)
      (fun a => hjetτ a.1.1) (fun a => hjetτ a.1.2)
  refine ⟨τ ∘ psi, hτ.comp hpsi, near, fun k => hclass (psi k), ?_, Jinf, Jbarinf, hlim⟩
  intro k i j hij
  apply (c i (τ (psi k))).disjoint_image_ball_of_add_le_edist
    (g (τ (psi k))) (hEnorm (τ (psi k))) (x i (τ (psi k))) (x j (τ (psi k)))
    (c j (τ (psi k))) (by linarith) (by linarith)
  apply le_trans _ ((hclass (psi k) i j).2 hij)
  have h10 : 0 ≤ ρ / 10 := le_of_lt (div_pos hρ (by norm_num : (0:ℝ) < 10))
  rw [← ENNReal.ofReal_add h10 h10]
  apply ENNReal.ofReal_le_ofReal
  linarith

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

end

end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/NormalCoordinates/Transition/FiniteLimits.lean ======

-- ====== begin DifferentialGeometry/Geometry/Exponential/Intrinsic/Framed/ClosedBallImage.lean ======
section


section

set_option autoImplicit false
noncomputable section
open Bundle Set Manifold
open DifferentialGeometry.Geometry.Riemannian.Exponential
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E] [CompleteSpace E] [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace
variable [PseudoEMetricSpace M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M] [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
variable (g : SmoothRiemannianMetric I M)
variable (hEnorm : forall x : M, forall v : TangentSpace I x, ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))

omit [CompleteSpace E] [ConnectedSpace M] in
theorem intrinsicFramedExp_image_closedBall (p : M) {R : Real} (hR : 0 ≤ R) :
    intrinsicFramedExp (I := I) g hEnorm p '' Metric.closedBall (0 : E) R =
      {q : M | riemannianEDist I p q ≤ ENNReal.ofReal R} := by
  ext q
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hdist := intrinsicGeodesic_riemannianEDist_le (I := I) g hEnorm p
      (normalFrame (I := I) g p z) (s := (0 : Real)) (t := (1 : Real)) zero_le_one
    have hzR : ‖z‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using hz
    rw [intrinsicGeodesic_zero (I := I) g hEnorm p (normalFrame (I := I) g p z),
      ← expMapIntrinsic_def (I := I) g hEnorm p (normalFrame (I := I) g p z)] at hdist
    have hrad : riemannianEDist I p (intrinsicFramedExp (I := I) g hEnorm p z) ≤
        ENNReal.ofReal ‖z‖ := by
      simpa only [intrinsicGeodesic_zero, ← expMapIntrinsic_def,
        intrinsicFrame_apply, normalFrame_sqrt, sub_zero, mul_one] using hdist
    exact hrad.trans (ENNReal.ofReal_le_ofReal hzR)
  · intro hq
    have hfin : riemannianEDist I p q ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt hq ENNReal.ofReal_lt_top)
    obtain ⟨v, hvexp, hvnorm⟩ :=
      hopf_rinow_expMapIntrinsic_surjective_minimizing_of_ne_top (I := I) g hEnorm p q hfin
    refine ⟨(normalFrame (I := I) g p).symm v, ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right,
        ← normalFrame_sqrt (I := I) g p ((normalFrame (I := I) g p).symm v),
        ContinuousLinearEquiv.apply_symm_apply, hvnorm]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hq).trans_eq (ENNReal.toReal_ofReal hR)
    · rw [intrinsicFrame_apply, ContinuousLinearEquiv.apply_symm_apply]
      exact hvexp
end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

end

end
end
-- ====== end DifferentialGeometry/Geometry/Exponential/Intrinsic/Framed/ClosedBallImage.lean ======

-- ====== begin DifferentialGeometry/Topology/EMetricSpace/UniformImageCover.lean ======
section


section

set_option autoImplicit false

open Set
open scoped ENNReal NNReal

namespace EMetric

universe u v w

theorem TotallyBounded.exists_uniform_finite_image_cover
    {α : Type u} [PseudoEMetricSpace α] {S : Set α} (hS : TotallyBounded S)
    {ι : Type v} {β : ι → Type w} [∀ i, PseudoEMetricSpace (β i)]
    (f : ∀ i, α → β i) (C : ℝ≥0) (hf : ∀ i, LipschitzOnWith C (f i) S)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ (N : Nat) (c : Fin N → α), (∀ j, c j ∈ S) ∧
      ∀ i, f i '' S ⊆ ⋃ j, Metric.eball (f i (c j)) ε := by
  classical
  let D : ℝ≥0 := C + 1
  have hDpos : (0 : ℝ≥0∞) < D := by exact_mod_cast (show (0 : ℝ≥0) < D by positivity)
  have hδpos : 0 < ε / (D : ℝ≥0∞) := ENNReal.div_pos hε.ne' ENNReal.coe_ne_top
  obtain ⟨T, hTS, hTfin, hTc⟩ := EMetric.totallyBounded_iff'.mp hS (ε / D) hδpos
  let : Fintype T := hTfin.fintype
  let e : T ≃ Fin (Fintype.card T) := Fintype.equivFin T
  let c : Fin (Fintype.card T) → α := fun j => (e.symm j).1
  refine ⟨Fintype.card T, c, fun j => hTS (e.symm j).2, ?_⟩
  intro i y hy
  obtain ⟨x, hx, rfl⟩ := hy
  have hxT := hTc hx
  rcases mem_iUnion₂.mp hxT with ⟨z, hz, hxz⟩
  refine mem_iUnion.mpr ⟨e ⟨z, hz⟩, ?_⟩
  have hcz : c (e ⟨z, hz⟩) = z := by simp [c]
  rw [hcz, Metric.mem_eball]
  calc
    edist (f i x) (f i z) ≤ (C : ℝ≥0∞) * edist x z := hf i hx (hTS hz)
    _ ≤ (D : ℝ≥0∞) * edist x z := mul_le_mul (by exact_mod_cast (show C ≤ D by simp [D])) le_rfl zero_le zero_le
    _ < (D : ℝ≥0∞) * (ε / D) :=
      ENNReal.mul_lt_mul_right hDpos.ne' ENNReal.coe_ne_top (Metric.mem_eball.mp hxz)
    _ = ε := ENNReal.mul_div_cancel hDpos.ne' ENNReal.coe_ne_top

end EMetric


end
end
-- ====== end DifferentialGeometry/Topology/EMetricSpace/UniformImageCover.lean ======

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/NormalCoordinates/FiniteBallCover.lean ======
section


section

set_option autoImplicit false
noncomputable section
open Bundle Set Manifold Filter
open scoped Manifold ContDiff ENNReal NNReal
namespace DifferentialGeometry.CheegerGromovCompactness
open Geometry.Riemannian Geometry.Riemannian.NormalCoordinates
open Geometry.Riemannian.VolumeComparison
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace
universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H} [I.Boundaryless]

theorem exists_eventually_finite_ball_cover_of_local_curvature
    (X : PointedRiemannianSeq.{u, uE, uH} (I := I))
    (hcomplete : SeqMetricComplete (I := I) X)
    {r R K : ℝ} (hr : 0 ≤ r) (hrR : r < R) (hK : 0 ≤ K)
    (hcurv : ∀ᶠ i in atTop,
      HasLocalCurvDerivBound (I := I) (X.obj i) (X.obj i).basepoint R 0 K)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ᶠ i in atTop,
      letI : TopologicalSpace (X.obj i).M := (X.obj i).topology
      letI : ChartedSpace H (X.obj i).M := (X.obj i).charted
      letI : IsManifold I ∞ (X.obj i).M := (X.obj i).smooth
      ∃ c : Fin N → (X.obj i).M,
        (∀ j, riemannianEDistOf (I := I) (X.obj i).metric (X.obj i).basepoint (c j) ≤
          ENNReal.ofReal r) ∧
        ∀ y : (X.obj i).M,
          riemannianEDistOf (I := I) (X.obj i).metric (X.obj i).basepoint y ≤
            ENNReal.ofReal r →
          ∃ j, riemannianEDistOf (I := I) (X.obj i).metric y (c j) < ε := by
  classical
  let J := {i : ℕ | HasLocalCurvDerivBound (I := I) (X.obj i) (X.obj i).basepoint R 0 K}
  let (i : J) : TopologicalSpace (X.obj i.1).M := (X.obj i.1).topology
  let (i : J) : ChartedSpace H (X.obj i.1).M := (X.obj i.1).charted
  let (i : J) : IsManifold I ∞ (X.obj i.1).M := (X.obj i.1).smooth
  let (i : J) : IsManifold I 1 (X.obj i.1).M :=
    IsManifold.of_le (I := I) (M := (X.obj i.1).M) (n := ∞) (by decide)
  let (i : J) : SigmaCompactSpace (X.obj i.1).M := (X.obj i.1).sigmaCompact
  let (i : J) : T2Space (X.obj i.1).M := (X.obj i.1).t2
  let (i : J) : T2Space (TangentBundle I (X.obj i.1).M) := (X.obj i.1).t2TangentBundle
  let (i : J) : RiemannianBundle (fun y : (X.obj i.1).M => TangentSpace I y) :=
    (X.obj i.1).riemBundle (I := I)
  let (i : J) : (y : (X.obj i.1).M) → InnerProductSpace ℝ (TangentSpace I y) :=
    (X.obj i.1).riemInner (I := I)
  let (i : J) : IsContinuousRiemannianBundle E (fun y : (X.obj i.1).M => TangentSpace I y) :=
    (X.obj i.1).riemBundle_cont (I := I)
  let (i : J) : EMetricSpace (X.obj i.1).M := (X.obj i.1).emetricSpace (I := I)
  let (i : J) : IsRiemannianManifold I (X.obj i.1).M := ⟨fun _ _ => rfl⟩
  let (i : J) : CompleteSpace (X.obj i.1).M :=
    MetricComplete.complete (I := I) (X.obj i.1) (hcomplete.complete i.1)
  let hEnorm (i : J) : ∀ (y : (X.obj i.1).M) (v : TangentSpace I y),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt ((X.obj i.1).metric.inner y v v)) := by
    intro y v
    with_unfolding_all
      exact tensor0SBundle_enorm_eq_riemannianBundle_enorm
        (I := I) (X.obj i.1).metric y v
  let f (i : J) : E → (X.obj i.1).M :=
    intrinsicFramedExp (I := I) (X.obj i.1).metric (hEnorm i) (X.obj i.1).basepoint
  let A : ℝ := Real.sqrt (Module.finrank ℝ E : ℝ) * K * r ^ 2
  let B : ℝ := 1 + gronwallBound 0 (max A 1) A 1
  let C : ℝ≥0 := ⟨max B 1, le_trans zero_le_one (le_max_right _ _)⟩
  have hf : ∀ i : J, LipschitzOnWith C (f i) (Metric.closedBall (0 : E) r) := by
    intro i
    apply lipschitzOnWith_intrinsicFramedExp_of_metric_bound (X.obj i.1).metric (hEnorm i)
      (X.obj i.1).basepoint
    intro z hz v
    have hRm : ∀ y : (X.obj i.1).M,
        riemannianEDist I (X.obj i.1).basepoint y < ENNReal.ofReal R →
        Real.sqrt (Tensor0SBundle.normSq0S (I := I) (X.obj i.1).metric y 4
          (Geometry.Curvature.metricRm04At (I := I) (X.obj i.1).metric y)) ≤ K := by
      intro y hy
      apply (normSq0S_metricRm04At_le_curvDerivNorm (I := I) (X.obj i.1).metric y).trans
      apply i.2 y
      rw [PointedRiemannianManifold.riemannianEDistOf_eq_edist (I := I) (X.obj i.1)]
      simpa only [IsRiemannianManifold.out (I := I)] using hy.le
    exact (intrinsicFrameMetric_sqrt_le_of_local_curvature (X.obj i.1).metric (hEnorm i)
      (X.obj i.1).basepoint hr hrR hK hRm
      (by simpa only [Metric.mem_closedBall, dist_zero_right] using hz) v).trans
      (mul_le_mul_of_nonneg_right (le_max_left B 1) (norm_nonneg v))
  obtain ⟨N, d, hd, hcover⟩ := EMetric.TotallyBounded.exists_uniform_finite_image_cover
    (isCompact_closedBall (0 : E) r).totallyBounded f C hf hε
  have himage (i : J) : f i '' Metric.closedBall (0 : E) r =
      {y : (X.obj i.1).M | riemannianEDistOf (I := I) (X.obj i.1).metric
        (X.obj i.1).basepoint y ≤ ENNReal.ofReal r} := by
    rw [show f i = intrinsicFramedExp (I := I) (X.obj i.1).metric (hEnorm i)
      (X.obj i.1).basepoint from rfl]
    rw [intrinsicFramedExp_image_closedBall (I := I) (X.obj i.1).metric (hEnorm i)
      (X.obj i.1).basepoint hr]
    ext y
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq,
      PointedRiemannianManifold.riemannianEDistOf_eq_edist (I := I) (X.obj i.1),
      IsRiemannianManifold.out (I := I)]
  refine ⟨N, hcurv.mono fun i hi => ?_⟩
  let j : J := ⟨i, hi⟩
  let : TopologicalSpace (X.obj i).M := (X.obj i).topology
  let : ChartedSpace H (X.obj i).M := (X.obj i).charted
  let : IsManifold I ∞ (X.obj i).M := (X.obj i).smooth
  let : SigmaCompactSpace (X.obj i).M := (X.obj i).sigmaCompact
  let : T2Space (X.obj i).M := (X.obj i).t2
  let : EMetricSpace (X.obj i).M := (X.obj i).emetricSpace (I := I)
  refine ⟨fun a => f j (d a), ?_, ?_⟩
  · intro a
    have hm : f j (d a) ∈ f j '' Metric.closedBall (0 : E) r := ⟨d a, hd a, rfl⟩
    rw [himage j] at hm
    exact hm
  · intro y hy
    have hyimage : y ∈ f j '' Metric.closedBall (0 : E) r := by rw [himage j]; exact hy
    obtain ⟨a, ha⟩ := Set.mem_iUnion.mp (hcover j hyimage)
    refine ⟨a, ?_⟩
    rw [PointedRiemannianManifold.riemannianEDistOf_eq_edist (I := I) (X.obj i)]
    exact Metric.mem_eball.mp ha
end DifferentialGeometry.CheegerGromovCompactness

end

end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/NormalCoordinates/FiniteBallCover.lean ======

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/NormalCoordinates/BufferedChartCover.lean ======
section


section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry
namespace CheegerGromovCompactness

open Bundle Set Manifold Metric Filter
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Curvature

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H} [I.Boundaryless]

theorem exists_uniform_intrinsicBallChart_on_buffered_ball_of_curvature_injectivity
    (X : PointedRiemannianSeq.{u, uE, uH} (I := I))
    (hcomplete : SeqMetricComplete (I := I) X)
    {R r K η : ℝ} (hr : 0 ≤ r) (hrR : r < R) (hK : 0 ≤ K) (hη : 0 < η)
    (hcurv : ∀ᶠ i in atTop,
      HasLocalCurvDerivBound (I := I) (X.obj i) (X.obj i).basepoint R 0 K)
    (hinj : ∀ᶠ i in atTop,
      letI : TopologicalSpace (X.obj i).M := (X.obj i).topology
      letI : ChartedSpace H (X.obj i).M := (X.obj i).charted
      letI : IsManifold I ∞ (X.obj i).M := (X.obj i).smooth
      ∀ x : (X.obj i).M,
        riemannianEDistOf (I := I) (X.obj i).metric (X.obj i).basepoint x ≤
          ENNReal.ofReal r → HasInjRadiusAt (I := I) (X.obj i) x η) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ R - r ∧
      ∀ᶠ i in atTop,
        letI : TopologicalSpace (X.obj i).M := (X.obj i).topology
        letI : ChartedSpace H (X.obj i).M := (X.obj i).charted
        letI : IsManifold I ∞ (X.obj i).M := (X.obj i).smooth
        letI : IsManifold I 1 (X.obj i).M :=
          IsManifold.of_le (I := I) (M := (X.obj i).M) (n := ∞) (by decide)
        letI : SigmaCompactSpace (X.obj i).M := (X.obj i).sigmaCompact
        letI : T2Space (X.obj i).M := (X.obj i).t2
        letI : T2Space (TangentBundle I (X.obj i).M) := (X.obj i).t2TangentBundle
        letI : RiemannianBundle (fun y : (X.obj i).M => TangentSpace I y) :=
          (X.obj i).riemBundle (I := I)
        letI : (y : (X.obj i).M) → InnerProductSpace ℝ (TangentSpace I y) :=
          (X.obj i).riemInner (I := I)
        letI : IsContinuousRiemannianBundle E
            (fun y : (X.obj i).M => TangentSpace I y) :=
          (X.obj i).riemBundle_cont (I := I)
        letI : EMetricSpace (X.obj i).M := (X.obj i).emetricSpace (I := I)
        letI : IsRiemannianManifold I (X.obj i).M := ⟨fun _ _ => rfl⟩
        letI : CompleteSpace (X.obj i).M :=
          MetricComplete.complete (I := I) (X.obj i) (hcomplete.complete i)
        let hEnorm : ∀ (y : (X.obj i).M) (v : TangentSpace I y),
            ‖v‖ₑ = ENNReal.ofReal (Real.sqrt ((X.obj i).metric.inner y v v)) := by
          intro y v
          with_unfolding_all
            exact tensor0SBundle_enorm_eq_riemannianBundle_enorm
              (I := I) (X.obj i).metric y v
        ∀ x : (X.obj i).M,
          riemannianEDistOf (I := I) (X.obj i).metric (X.obj i).basepoint x ≤
            ENNReal.ofReal r →
          Nonempty (IntrinsicBallChart (I := I) (X.obj i).metric hEnorm x ρ) ∧
          (∀ z ∈ Metric.ball (0 : E) ρ, ∀ v : E,
            (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤
                intrinsicFrameMetric (I := I) (X.obj i).metric hEnorm x z v v ∧
              intrinsicFrameMetric (I := I) (X.obj i).metric hEnorm x z v v ≤
                2 * ‖v‖ ^ 2) := by
  classical
  have hbuffer : 0 < R - r := sub_pos.mpr hrR
  obtain ⟨rCtrl, hrCtrl, hrCtrlLe, herror⟩ :=
    exists_uniform_local_jacobi_scale (Module.finrank ℝ E) (R := R - r) (K := K) hbuffer hK
  let ρ : ℝ := min rCtrl η / 2
  have hρmin : 0 < min rCtrl η := lt_min hrCtrl hη
  have hρ : 0 < ρ := by
    dsimp only [ρ]
    linarith
  have hρ_lt : ρ < η := by
    dsimp only [ρ]
    have h1 : min rCtrl η ≤ η := min_le_right _ _
    linarith
  have hρ_le : ρ ≤ rCtrl := by
    dsimp only [ρ]
    have h1 : min rCtrl η ≤ rCtrl := min_le_left _ _
    linarith
  have hρ_le_buffer : ρ ≤ R - r := hρ_le.trans hrCtrlLe
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hcurv
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hinj
  refine ⟨ρ, hρ, hρ_le_buffer, Filter.eventually_atTop.mpr ⟨max N₀ N₁, fun i hi => ?_⟩⟩
  let : TopologicalSpace (X.obj i).M := (X.obj i).topology
  let : ChartedSpace H (X.obj i).M := (X.obj i).charted
  let : IsManifold I ∞ (X.obj i).M := (X.obj i).smooth
  let : IsManifold I 1 (X.obj i).M :=
    IsManifold.of_le (I := I) (M := (X.obj i).M) (n := ∞) (by decide)
  let : SigmaCompactSpace (X.obj i).M := (X.obj i).sigmaCompact
  let : T2Space (X.obj i).M := (X.obj i).t2
  let : T2Space (TangentBundle I (X.obj i).M) := (X.obj i).t2TangentBundle
  let : RiemannianBundle (fun y : (X.obj i).M => TangentSpace I y) :=
    (X.obj i).riemBundle (I := I)
  let : (y : (X.obj i).M) → InnerProductSpace ℝ (TangentSpace I y) :=
    (X.obj i).riemInner (I := I)
  let : IsContinuousRiemannianBundle E
      (fun y : (X.obj i).M => TangentSpace I y) :=
    (X.obj i).riemBundle_cont (I := I)
  let : EMetricSpace (X.obj i).M := (X.obj i).emetricSpace (I := I)
  let : IsRiemannianManifold I (X.obj i).M := ⟨fun _ _ => rfl⟩
  let : CompleteSpace (X.obj i).M :=
    MetricComplete.complete (I := I) (X.obj i) (hcomplete.complete i)
  intro hEnorm x hx
  have hx' : edist (X.obj i).basepoint x ≤ ENNReal.ofReal r := by
    rw [PointedRiemannianManifold.riemannianEDistOf_eq_edist (I := I) (X.obj i)] at hx
    exact hx
  have hRmBall : ∀ y : (X.obj i).M,
      riemannianEDist I x y < ENNReal.ofReal (R - r) →
      Real.sqrt (Tensor0SBundle.normSq0S (I := I) (X.obj i).metric y 4
        (metricRm04At (I := I) (M := (X.obj i).M) (X.obj i).metric y)) ≤ K := by
    intro y hy
    have hyE : edist x y < ENNReal.ofReal (R - r) := by
      rw [← IsRiemannianManifold.out (I := I)] at hy
      exact hy
    have hbase : riemannianEDistOf (I := I) (X.obj i).metric (X.obj i).basepoint y ≤
        ENNReal.ofReal R := by
      rw [PointedRiemannianManifold.riemannianEDistOf_eq_edist (I := I) (X.obj i)]
      calc edist (X.obj i).basepoint y
          ≤ edist (X.obj i).basepoint x + edist x y := edist_triangle _ _ _
        _ ≤ ENNReal.ofReal r + ENNReal.ofReal (R - r) := add_le_add hx' hyE.le
        _ = ENNReal.ofReal R := by
            rw [← ENNReal.ofReal_add hr hbuffer.le]
            congr 1
            ring
    exact (normSq0S_metricRm04At_le_curvDerivNorm (I := I) (X.obj i).metric y).trans
      (hN₀ i (le_trans (le_max_left _ _) hi) y hbase)
  have hmetric : ∀ z ∈ Metric.ball (0 : E) rCtrl, ∀ v : E,
      (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤
          intrinsicFrameMetric (I := I) (X.obj i).metric hEnorm x z v v ∧
        intrinsicFrameMetric (I := I) (X.obj i).metric hEnorm x z v v ≤
          2 * ‖v‖ ^ 2 := by
    intro z hz v
    have hzr : ‖z‖ < rCtrl := by
      simpa only [Metric.mem_ball, dist_zero_right] using hz
    exact intrinsicFrameMetric_bounds_of_local_curvature (I := I) (X.obj i).metric
      hEnorm x hK hRmBall (hzr.trans_le hrCtrlLe)
      (herror ‖z‖ (norm_nonneg _) hzr.le) v
  have hlocal : IsLocalDiffeomorphOn (modelWithCornersSelf ℝ E) I ∞
      (intrinsicFramedExp (I := I) (X.obj i).metric hEnorm x)
      (Metric.ball (0 : E) rCtrl) :=
    intrinsicFrame_localOn_of_local_curvature (I := I) (X.obj i).metric hEnorm x
      hK hrCtrlLe hRmBall (fun t ht htr => herror t ht htr)
  have hlocρ : IsLocalDiffeomorphOn (modelWithCornersSelf ℝ E) I ∞
      (intrinsicFramedExp (I := I) (X.obj i).metric hEnorm x)
      (Metric.ball (0 : E) ρ) :=
    fun z => hlocal ⟨z.1, Metric.ball_subset_ball hρ_le z.2⟩
  have hinjρ : Set.InjOn (intrinsicFramedExp (I := I) (X.obj i).metric hEnorm x)
      (Metric.ball (0 : E) ρ) :=
    (hN₁ i (le_trans (le_max_right _ _) hi) x
      hx).injOn_ball
      (hcomplete.complete i) hρ_lt
  exact ⟨⟨Classical.choice (exists_intrinsic_ball_chart (I := I) (X.obj i).metric
      hEnorm x hlocρ hinjρ)⟩,
    fun z hz v => hmetric z (Metric.ball_subset_ball hρ_le hz) v⟩

end CheegerGromovCompactness
end DifferentialGeometry

end


end

section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry
namespace CheegerGromovCompactness

open Bundle Set Manifold Metric Filter
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Curvature

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H} [I.Boundaryless]

theorem exists_eventually_finite_pointed_intrinsicBallChart_cover_of_curvature_injectivity
    (X : PointedRiemannianSeq.{u, uE, uH} (I := I))
    (hcomplete : SeqMetricComplete (I := I) X)
    {R r K η : ℝ} (hr : 0 ≤ r) (hrR : r < R) (hK : 0 ≤ K) (hη : 0 < η)
    (hcurv : ∀ᶠ i in atTop,
      HasLocalCurvDerivBound (I := I) (X.obj i) (X.obj i).basepoint R 0 K)
    (hinj : ∀ᶠ i in atTop,
      letI : TopologicalSpace (X.obj i).M := (X.obj i).topology
      letI : ChartedSpace H (X.obj i).M := (X.obj i).charted
      letI : IsManifold I ∞ (X.obj i).M := (X.obj i).smooth
      ∀ x : (X.obj i).M,
        riemannianEDistOf (I := I) (X.obj i).metric (X.obj i).basepoint x ≤
          ENNReal.ofReal r → HasInjRadiusAt (I := I) (X.obj i) x η) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ R - r ∧ ∀ a : ℝ, 0 < a → a ≤ ρ → ∃ N : ℕ,
      ∀ᶠ i in atTop,
        letI : TopologicalSpace (X.obj i).M := (X.obj i).topology
        letI : ChartedSpace H (X.obj i).M := (X.obj i).charted
        letI : IsManifold I ∞ (X.obj i).M := (X.obj i).smooth
        letI : IsManifold I 1 (X.obj i).M :=
          IsManifold.of_le (I := I) (M := (X.obj i).M) (n := ∞) (by decide)
        letI : SigmaCompactSpace (X.obj i).M := (X.obj i).sigmaCompact
        letI : T2Space (X.obj i).M := (X.obj i).t2
        letI : T2Space (TangentBundle I (X.obj i).M) := (X.obj i).t2TangentBundle
        letI : RiemannianBundle (fun y : (X.obj i).M => TangentSpace I y) :=
          (X.obj i).riemBundle (I := I)
        letI : (y : (X.obj i).M) → InnerProductSpace ℝ (TangentSpace I y) :=
          (X.obj i).riemInner (I := I)
        letI : IsContinuousRiemannianBundle E
            (fun y : (X.obj i).M => TangentSpace I y) :=
          (X.obj i).riemBundle_cont (I := I)
        letI : EMetricSpace (X.obj i).M := (X.obj i).emetricSpace (I := I)
        letI : IsRiemannianManifold I (X.obj i).M := ⟨fun _ _ => rfl⟩
        letI : CompleteSpace (X.obj i).M :=
          MetricComplete.complete (I := I) (X.obj i) (hcomplete.complete i)
        let hEnorm : ∀ (y : (X.obj i).M) (v : TangentSpace I y),
            ‖v‖ₑ = ENNReal.ofReal (Real.sqrt ((X.obj i).metric.inner y v v)) := by
          intro y v
          with_unfolding_all
            exact tensor0SBundle_enorm_eq_riemannianBundle_enorm
              (I := I) (X.obj i).metric y v
        ∃ (c : Fin (N + 1) → (X.obj i).M)
          (charts : ∀ j, IntrinsicBallChart (I := I) (X.obj i).metric hEnorm (c j) ρ),
          c 0 = (X.obj i).basepoint ∧
          (∀ j, riemannianEDistOf (I := I) (X.obj i).metric
            (X.obj i).basepoint (c j) ≤ ENNReal.ofReal r) ∧
          (∀ j, ∀ z ∈ Metric.ball (0 : E) ρ, ∀ v : E,
            (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤
                intrinsicFrameMetric (I := I) (X.obj i).metric hEnorm (c j) z v v ∧
              intrinsicFrameMetric (I := I) (X.obj i).metric hEnorm (c j) z v v ≤
                2 * ‖v‖ ^ 2) ∧
          ∀ y : (X.obj i).M,
            riemannianEDistOf (I := I) (X.obj i).metric (X.obj i).basepoint y ≤
              ENNReal.ofReal r →
            ∃ j, y ∈ (charts j).hom '' Metric.ball (0 : E) a := by
  classical
  obtain ⟨ρ, hρ, hρR, hcharts⟩ :=
    exists_uniform_intrinsicBallChart_on_buffered_ball_of_curvature_injectivity
      X hcomplete hr hrR hK hη hcurv hinj
  refine ⟨ρ, hρ, hρR, ?_⟩
  intro a ha haρ
  obtain ⟨N, hcenters⟩ := exists_eventually_finite_ball_cover_of_local_curvature
    X hcomplete hr hrR hK hcurv (ENNReal.ofReal_pos.mpr ha)
  refine ⟨N, ?_⟩
  filter_upwards [hcharts, hcenters] with i hcharti hcentersi
  let : TopologicalSpace (X.obj i).M := (X.obj i).topology
  let : ChartedSpace H (X.obj i).M := (X.obj i).charted
  let : IsManifold I ∞ (X.obj i).M := (X.obj i).smooth
  let : IsManifold I 1 (X.obj i).M :=
    IsManifold.of_le (I := I) (M := (X.obj i).M) (n := ∞) (by decide)
  let : SigmaCompactSpace (X.obj i).M := (X.obj i).sigmaCompact
  let : T2Space (X.obj i).M := (X.obj i).t2
  let : T2Space (TangentBundle I (X.obj i).M) := (X.obj i).t2TangentBundle
  let : RiemannianBundle (fun y : (X.obj i).M => TangentSpace I y) :=
    (X.obj i).riemBundle (I := I)
  let : (y : (X.obj i).M) → InnerProductSpace ℝ (TangentSpace I y) :=
    (X.obj i).riemInner (I := I)
  let : IsContinuousRiemannianBundle E
      (fun y : (X.obj i).M => TangentSpace I y) :=
    (X.obj i).riemBundle_cont (I := I)
  let : EMetricSpace (X.obj i).M := (X.obj i).emetricSpace (I := I)
  let : IsRiemannianManifold I (X.obj i).M := ⟨fun _ _ => rfl⟩
  let : CompleteSpace (X.obj i).M :=
    MetricComplete.complete (I := I) (X.obj i) (hcomplete.complete i)
  intro hEnorm
  obtain ⟨c, hc, hcover⟩ := hcentersi
  let c' : Fin (N + 1) → (X.obj i).M := Fin.cases (X.obj i).basepoint c
  have hc' : ∀ j, riemannianEDistOf (I := I) (X.obj i).metric
      (X.obj i).basepoint (c' j) ≤ ENNReal.ofReal r := by
    intro j
    refine Fin.cases ?_ (fun j => hc j) j
    simp only [c', Fin.cases_zero, riemannianEDistOf_self]
    exact bot_le
  have hchart : ∀ j, Nonempty (IntrinsicBallChart (I := I) (X.obj i).metric hEnorm (c' j) ρ) :=
    fun j => (hcharti (c' j) (hc' j)).1
  let charts : ∀ j, IntrinsicBallChart (I := I) (X.obj i).metric hEnorm (c' j) ρ :=
    fun j => Classical.choice (hchart j)
  refine ⟨c', charts, rfl, hc', fun j => (hcharti (c' j) (hc' j)).2, ?_⟩
  intro y hy
  obtain ⟨j, hj⟩ := hcover y hy
  have hdist : riemannianEDist I (c' j.succ) y < ENNReal.ofReal a := by
    rw [PointedRiemannianManifold.riemannianEDistOf_eq_edist (I := I) (X.obj i)] at hj
    rw [← IsRiemannianManifold.out (I := I), edist_comm]
    exact hj
  have hdistρ : riemannianEDist I (c' j.succ) y < ENNReal.ofReal ρ :=
    hdist.trans_le (ENNReal.ofReal_le_ofReal haρ)
  obtain ⟨hmem, hnorm⟩ := (charts j.succ).mem_target_and_norm_symm (I := I)
    (X.obj i).metric hEnorm (c' j.succ) hdistρ
  refine ⟨j.succ, (charts j.succ).hom.symm y, ?_, (charts j.succ).hom.right_inv hmem⟩
  rw [Metric.mem_ball, dist_zero_right, hnorm]
  exact (ENNReal.lt_ofReal_iff_toReal_lt
    (ne_of_lt (hdist.trans ENNReal.ofReal_lt_top))).mp hdist

end CheegerGromovCompactness
end DifferentialGeometry

end

end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/NormalCoordinates/BufferedChartCover.lean ======

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/NormalCoordinates/Metric/PointedLimits.lean ======
section


section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.CheegerGromovCompactness

open Bundle Set Filter
open scoped Manifold ContDiff Topology
open Geometry.Riemannian Geometry.Riemannian.NormalCoordinates

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

theorem exists_finite_pointed_covering_intrinsicBallChart_metric_limit_subsequence
    (X : PointedRiemannianSeq.{u, uE, uH} (I := I))
    (hcomplete : SeqMetricComplete (I := I) X)
    (hconn : ∀ k, ConnectedSpace (X.obj k).M)
    {R r η : ℝ} (hr : 0 ≤ r) (hrR : r < R) (hη : 0 < η)
    (hjets : ∀ p : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ k in atTop, HasLocalCurvDerivBound (I := I)
        (X.obj k) (X.obj k).basepoint R p C)
    (hinj : ∀ᶠ k in atTop, ∀ x : (X.obj k).M,
      riemannianEDistOf (I := I) (X.obj k).metric (X.obj k).basepoint x ≤
        ENNReal.ofReal r → HasInjRadiusAt (I := I) (X.obj k) x η) :
    letI : ∀ k, RiemannianBundle (fun x : (X.obj k).M => TangentSpace I x) :=
      fun k => (X.obj k).riemBundle (I := I)
    letI : ∀ k, (x : (X.obj k).M) → InnerProductSpace ℝ (TangentSpace I x) :=
      fun k => (X.obj k).riemInner (I := I)
    letI : ∀ k, IsContinuousRiemannianBundle E
        (fun x : (X.obj k).M => TangentSpace I x) :=
      fun k => (X.obj k).riemBundle_cont (I := I)
    letI : ∀ k, EMetricSpace (X.obj k).M := fun k => (X.obj k).emetricSpace (I := I)
    letI : ∀ k, IsRiemannianManifold I (X.obj k).M := fun _ => ⟨fun _ _ => rfl⟩
    letI : ∀ k, CompleteSpace (X.obj k).M :=
      fun k => MetricComplete.complete (I := I) (X.obj k) (hcomplete.complete k)
    let hEnorm : ∀ k (x : (X.obj k).M) (v : TangentSpace I x),
        ‖v‖ₑ = ENNReal.ofReal (Real.sqrt ((X.obj k).metric.inner x v v)) := by
      intro k x v
      with_unfolding_all
        exact tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := I) (X.obj k).metric x v
    ∃ (ρ : ℝ), 0 < ρ ∧ ρ ≤ R - r ∧ ∃ N : ℕ,
      ∃ phi : ℕ → ℕ, StrictMono phi ∧
        ∃ (c : Fin (N + 1) → ∀ k, (X.obj (phi k)).M)
          (charts : ∀ i k, IntrinsicBallChart (I := I) (X.obj (phi k)).metric
            (hEnorm (phi k)) (c i k) ρ)
          (gInf : Fin (N + 1) → E → E →L[ℝ] E →L[ℝ] ℝ),
          (∀ k, c 0 k = (X.obj (phi k)).basepoint) ∧
          (∀ i k, riemannianEDistOf (I := I) (X.obj (phi k)).metric
            (X.obj (phi k)).basepoint (c i k) ≤ ENNReal.ofReal r) ∧
          (∀ k, ∀ y : (X.obj (phi k)).M,
            riemannianEDistOf (I := I) (X.obj (phi k)).metric
              (X.obj (phi k)).basepoint y ≤ ENNReal.ofReal r →
            ∃ i, y ∈ (charts i k).hom '' Metric.ball (0 : E) (ρ / 10)) ∧
          (∀ i k, ∀ z ∈ Metric.ball (0 : E) ρ, ∀ v : E,
            (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ intrinsicFrameMetric (I := I)
                (X.obj (phi k)).metric (hEnorm (phi k)) (c i k) z v v ∧
              intrinsicFrameMetric (I := I) (X.obj (phi k)).metric
                (hEnorm (phi k)) (c i k) z v v ≤ 2 * ‖v‖ ^ 2) ∧
          (∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (gInf i) (Metric.ball 0 ρ) ∧
            MapCInfConvergenceOnCompacts (Metric.ball 0 ρ)
              (fun k => intrinsicFrameMetric (I := I) (X.obj (phi k)).metric
                (hEnorm (phi k)) (c i k)) (gInf i) ∧
            (∀ z ∈ Metric.ball 0 ρ, ∀ v w, gInf i z v w = gInf i z w v) ∧
            (∀ z ∈ Metric.ball 0 ρ, ∀ v,
              (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ gInf i z v v ∧
                gInf i z v v ≤ 2 * ‖v‖ ^ 2)) := by
  classical
  let : ∀ k, RiemannianBundle (fun x : (X.obj k).M => TangentSpace I x) :=
    fun k => (X.obj k).riemBundle (I := I)
  let : ∀ k, (x : (X.obj k).M) → InnerProductSpace ℝ (TangentSpace I x) :=
    fun k => (X.obj k).riemInner (I := I)
  let : ∀ k, IsContinuousRiemannianBundle E
      (fun x : (X.obj k).M => TangentSpace I x) :=
    fun k => (X.obj k).riemBundle_cont (I := I)
  let : ∀ k, EMetricSpace (X.obj k).M := fun k => (X.obj k).emetricSpace (I := I)
  let : ∀ k, IsRiemannianManifold I (X.obj k).M := fun _ => ⟨fun _ _ => rfl⟩
  let : ∀ k, CompleteSpace (X.obj k).M :=
    fun k => MetricComplete.complete (I := I) (X.obj k) (hcomplete.complete k)
  intro hEnorm
  obtain ⟨K, hK, hKbound⟩ := hjets 0
  obtain ⟨ρ, hρ, hρR, hcovering⟩ :=
    exists_eventually_finite_pointed_intrinsicBallChart_cover_of_curvature_injectivity
      X hcomplete hr hrR hK hη hKbound hinj
  obtain ⟨N, hcover⟩ := hcovering (ρ / 10) (by positivity) (by linarith)
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp hcover
  let τ : ℕ → ℕ := fun k => n₀ + k
  have hτ : StrictMono τ := fun _ _ h => Nat.add_lt_add_left h n₀
  have hdata : ∀ k, ∃ (c : Fin (N + 1) → (X.obj (τ k)).M)
      (charts : ∀ i, IntrinsicBallChart (I := I) (X.obj (τ k)).metric
        (hEnorm (τ k)) (c i) ρ),
      c 0 = (X.obj (τ k)).basepoint ∧
      (∀ i, riemannianEDistOf (I := I) (X.obj (τ k)).metric
        (X.obj (τ k)).basepoint (c i) ≤ ENNReal.ofReal r) ∧
      (∀ i, ∀ z ∈ Metric.ball (0 : E) ρ, ∀ v : E,
        (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ intrinsicFrameMetric (I := I)
            (X.obj (τ k)).metric (hEnorm (τ k)) (c i) z v v ∧
          intrinsicFrameMetric (I := I) (X.obj (τ k)).metric
            (hEnorm (τ k)) (c i) z v v ≤ 2 * ‖v‖ ^ 2) ∧
      ∀ y : (X.obj (τ k)).M,
        riemannianEDistOf (I := I) (X.obj (τ k)).metric
          (X.obj (τ k)).basepoint y ≤ ENNReal.ofReal r →
        ∃ i, y ∈ (charts i).hom '' Metric.ball (0 : E) (ρ / 10) := by
    intro k
    exact hn₀ (τ k) (Nat.le_add_right n₀ k)
  choose c charts hbase hc hell hsourcecover using hdata
  have hcompleteτ : SeqMetricComplete (I := I) (X.subseq τ) :=
    ⟨fun k => hcomplete.complete (τ k)⟩
  have hjetsτ : ∀ p : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ k in atTop, HasLocalCurvDerivBound (I := I)
        ((X.subseq τ).obj k) ((X.subseq τ).obj k).basepoint R p C := by
    intro p
    obtain ⟨C, hC, hb⟩ := hjets p
    exact ⟨C, hC, hb.filter_mono hτ.tendsto_atTop⟩
  obtain ⟨ψ, hψ, gInf, hlim⟩ :=
    exists_finite_intrinsicBallChart_metric_limit_subsequence_of_curvature_bounds
      (X.subseq τ) hcompleteτ (fun k => hconn (τ k)) hr hrR hρ hρR hjetsτ
      (fun i k => c k i) (fun i k => hc k i) (fun i k => charts k i)
      (fun i => Eventually.of_forall fun k => hell k i)
  refine ⟨ρ, hρ, hρR, N, τ ∘ ψ, hτ.comp hψ,
    (fun i k => c (ψ k) i), (fun i k => charts (ψ k) i), gInf,
    (fun k => hbase (ψ k)),
    (fun i k => hc (ψ k) i), (fun k => hsourcecover (ψ k)),
    (fun i k => hell (ψ k) i), hlim⟩

end DifferentialGeometry.CheegerGromovCompactness

end

end

section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.CheegerGromovCompactness

open Bundle Set Filter
open scoped Manifold ContDiff Topology
open Geometry.Riemannian Geometry.Riemannian.NormalCoordinates

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

theorem exists_finite_pointed_covering_intrinsicBallChart_metric_transition_limit_subsequence
    (X : PointedRiemannianSeq.{u, uE, uH} (I := I))
    (hcomplete : SeqMetricComplete (I := I) X)
    (hconn : ∀ k, ConnectedSpace (X.obj k).M)
    {R r η : ℝ} (hr : 0 ≤ r) (hrR : r < R) (hη : 0 < η)
    (hjets : ∀ p : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ k in atTop, HasLocalCurvDerivBound (I := I)
        (X.obj k) (X.obj k).basepoint R p C)
    (hinj : ∀ᶠ k in atTop, ∀ x : (X.obj k).M,
      riemannianEDistOf (I := I) (X.obj k).metric (X.obj k).basepoint x ≤
        ENNReal.ofReal r → HasInjRadiusAt (I := I) (X.obj k) x η) :
    letI : ∀ k, RiemannianBundle (fun x : (X.obj k).M => TangentSpace I x) :=
      fun k => (X.obj k).riemBundle (I := I)
    letI : ∀ k, (x : (X.obj k).M) → InnerProductSpace ℝ (TangentSpace I x) :=
      fun k => (X.obj k).riemInner (I := I)
    letI : ∀ k, IsContinuousRiemannianBundle E
        (fun x : (X.obj k).M => TangentSpace I x) :=
      fun k => (X.obj k).riemBundle_cont (I := I)
    letI : ∀ k, EMetricSpace (X.obj k).M := fun k => (X.obj k).emetricSpace (I := I)
    letI : ∀ k, IsRiemannianManifold I (X.obj k).M := fun _ => ⟨fun _ _ => rfl⟩
    letI : ∀ k, CompleteSpace (X.obj k).M :=
      fun k => MetricComplete.complete (I := I) (X.obj k) (hcomplete.complete k)
    let hEnorm : ∀ k (x : (X.obj k).M) (v : TangentSpace I x),
        ‖v‖ₑ = ENNReal.ofReal (Real.sqrt ((X.obj k).metric.inner x v v)) := by
      intro k x v
      with_unfolding_all
        exact tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := I) (X.obj k).metric x v
    ∃ (ρ : ℝ) (hρ : 0 < ρ), ρ ≤ R - r ∧ ∃ N : ℕ,
      ∃ phi : ℕ → ℕ, StrictMono phi ∧
        ∃ (c : Fin (N + 1) → ∀ k, (X.obj (phi k)).M)
          (charts : ∀ i k, IntrinsicBallChart (I := I) (X.obj (phi k)).metric
            (hEnorm (phi k)) (c i k) ρ)
          (gInf : Fin (N + 1) → E → E →L[ℝ] E →L[ℝ] ℝ),
          (∀ k, c 0 k = (X.obj (phi k)).basepoint) ∧
          (∀ i k, riemannianEDistOf (I := I) (X.obj (phi k)).metric
            (X.obj (phi k)).basepoint (c i k) ≤ ENNReal.ofReal r) ∧
          (∀ k, ∀ y : (X.obj (phi k)).M,
            riemannianEDistOf (I := I) (X.obj (phi k)).metric
              (X.obj (phi k)).basepoint y ≤ ENNReal.ofReal r →
            ∃ i, y ∈ (charts i k).hom '' Metric.ball (0 : E) (ρ / 10)) ∧
          (∀ i k, ∀ z ∈ Metric.ball (0 : E) ρ, ∀ v : E,
            (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ intrinsicFrameMetric (I := I)
                (X.obj (phi k)).metric (hEnorm (phi k)) (c i k) z v v ∧
              intrinsicFrameMetric (I := I) (X.obj (phi k)).metric
                (hEnorm (phi k)) (c i k) z v v ≤ 2 * ‖v‖ ^ 2) ∧
          (∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (gInf i) (Metric.ball 0 ρ) ∧
            MapCInfConvergenceOnCompacts (Metric.ball 0 ρ)
              (fun k => intrinsicFrameMetric (I := I) (X.obj (phi k)).metric
                (hEnorm (phi k)) (c i k)) (gInf i) ∧
            (∀ z ∈ Metric.ball 0 ρ, ∀ v w, gInf i z v w = gInf i z w v) ∧
            (∀ z ∈ Metric.ball 0 ρ, ∀ v,
              (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ gInf i z v v ∧
                gInf i z v v ≤ 2 * ‖v‖ ^ 2)) ∧
          ∃ near : Fin (N + 1) → Fin (N + 1) → Bool,
            (∀ k i j,
              (near i j = true →
                riemannianEDistOf (I := I) (X.obj (phi k)).metric (c i k) (c j k) <
                  ENNReal.ofReal (ρ / 4)) ∧
              (near i j = false → ENNReal.ofReal (ρ / 4) ≤
                riemannianEDistOf (I := I) (X.obj (phi k)).metric (c i k) (c j k))) ∧
            (∀ k i j, near i j = false →
              Disjoint ((charts i k).hom '' Metric.ball (0 : E) (ρ / 10))
                ((charts j k).hom '' Metric.ball (0 : E) (ρ / 10))) ∧
            ∃ Jinf Jbarinf : {a : Fin (N + 1) × Fin (N + 1) // near a.1 a.2 = true} → E → E,
              ∀ a, ContDiffOn ℝ (⊤ : ℕ∞) (Jinf a) (Metric.ball (0 : E) (ρ / 2)) ∧
                ContDiffOn ℝ (⊤ : ℕ∞) (Jbarinf a) (Metric.ball (0 : E) (ρ / 2)) ∧
                MapCInfConvergenceOnCompacts (Metric.ball (0 : E) (ρ / 2))
                  (fun k => ((charts a.1.1 k).toNormalBallChart
                    (X.obj (phi k)).metric (hEnorm (phi k)) (c a.1.1 k) hρ).transition
                    ((charts a.1.2 k).toNormalBallChart
                      (X.obj (phi k)).metric (hEnorm (phi k)) (c a.1.2 k) hρ)) (Jinf a) ∧
                MapCInfConvergenceOnCompacts (Metric.ball (0 : E) (ρ / 2))
                  (fun k => ((charts a.1.2 k).toNormalBallChart
                    (X.obj (phi k)).metric (hEnorm (phi k)) (c a.1.2 k) hρ).transition
                    ((charts a.1.1 k).toNormalBallChart
                      (X.obj (phi k)).metric (hEnorm (phi k)) (c a.1.1 k) hρ)) (Jbarinf a) ∧
                (∀ z ∈ Metric.ball (0 : E) (ρ / 2),
                  Jinf a z ∈ Metric.ball (0 : E) (ρ / 2) → Jbarinf a (Jinf a z) = z) ∧
                (∀ z ∈ Metric.ball (0 : E) (ρ / 2),
                  Jbarinf a z ∈ Metric.ball (0 : E) (ρ / 2) → Jinf a (Jbarinf a z) = z) := by
  classical
  let : ∀ k, RiemannianBundle (fun x : (X.obj k).M => TangentSpace I x) :=
    fun k => (X.obj k).riemBundle (I := I)
  let : ∀ k, (x : (X.obj k).M) → InnerProductSpace ℝ (TangentSpace I x) :=
    fun k => (X.obj k).riemInner (I := I)
  let : ∀ k, IsContinuousRiemannianBundle E
      (fun x : (X.obj k).M => TangentSpace I x) :=
    fun k => (X.obj k).riemBundle_cont (I := I)
  let : ∀ k, EMetricSpace (X.obj k).M := fun k => (X.obj k).emetricSpace (I := I)
  let : ∀ k, IsRiemannianManifold I (X.obj k).M := fun _ => ⟨fun _ _ => rfl⟩
  let : ∀ k, CompleteSpace (X.obj k).M :=
    fun k => MetricComplete.complete (I := I) (X.obj k) (hcomplete.complete k)
  intro hEnorm
  obtain ⟨ρ, hρ, hρR, N, phi, hphi, c, charts, gInf, hbase, hc, hcover, hell, hmetric⟩ :=
    exists_finite_pointed_covering_intrinsicBallChart_metric_limit_subsequence
      X hcomplete hconn hr hrR hη hjets hinj
  have hbound : ∀ p : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ k in atTop, ∀ x : (X.obj k).M,
        riemannianEDistOf (I := I) (X.obj k).metric (X.obj k).basepoint x ≤
          ENNReal.ofReal r → ∀ z : E, ‖z‖ ≤ ρ →
            ‖iteratedFDeriv ℝ p
              (intrinsicFrameMetric (I := I) (X.obj k).metric (hEnorm k) x) z‖ ≤ C := by
    intro p
    exact exists_eventually_intrinsicFrameMetric_iteratedFDeriv_norm_le_on_ball
      X hcomplete hconn hr hrR hρR hjets p
  choose C hC hCb using hbound
  have hequiv : ∀ i k z, z ∈ Metric.ball (0 : E) ρ → ∀ v : E,
      (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤
          ((charts i k).toNormalBallChart (X.obj (phi k)).metric (hEnorm (phi k))
            (c i k) hρ).metric (X.obj (phi k)).metric z v v ∧
        ((charts i k).toNormalBallChart (X.obj (phi k)).metric (hEnorm (phi k))
          (c i k) hρ).metric (X.obj (phi k)).metric z v v ≤ 2 * ‖v‖ ^ 2 := by
    intro i k z hz v
    rw [(charts i k).metric_eq_intrinsicFrameMetric (I := I)
      (X.obj (phi k)).metric (hEnorm (phi k)) (c i k) hρ hz]
    exact hell i k z hz v
  have hchartjets : ∀ i p, ∀ᶠ k in atTop, ∀ z ∈ Metric.ball (0 : E) ρ,
      ‖iteratedFDeriv ℝ p
        (((charts i k).toNormalBallChart (X.obj (phi k)).metric (hEnorm (phi k))
          (c i k) hρ).metric (X.obj (phi k)).metric) z‖ ≤ C p := by
    intro i p
    filter_upwards [(hCb p).filter_mono hphi.tendsto_atTop] with k hk
    exact (charts i k).metricDerivBound_of_intrinsicFrameMetric (I := I)
      (X.obj (phi k)).metric (hEnorm (phi k)) (c i k) hρ p
      (fun z hz => hk (c i k) (hc i k) z
        (le_of_lt (by simpa only [Metric.mem_ball, dist_zero_right] using hz)))
  obtain ⟨ψ, hψ, near, hnear, hfar, Jinf, Jbarinf, htrans⟩ :=
    IntrinsicBallChart.exists_finite_transition_limit_subsequence
      (fun k => (X.obj (phi k)).metric) (fun k => hEnorm (phi k)) c hρ charts
      hequiv (fun _ p => C p) (fun _ p => hC p) hchartjets
  refine ⟨ρ, hρ, hρR, N, phi ∘ ψ, hphi.comp hψ,
    (fun i k => c i (ψ k)), (fun i k => charts i (ψ k)), gInf,
    (fun k => hbase (ψ k)),
    (fun i k => hc i (ψ k)), (fun k => hcover (ψ k)),
    (fun i k => hell i (ψ k)), ?_, near, ?_, hfar, Jinf, Jbarinf, htrans⟩
  · intro i
    obtain ⟨hs, hconv, hsymm, hb⟩ := hmetric i
    exact ⟨hs, hconv.comp_subseq hψ, hsymm, hb⟩
  · intro k i j
    simpa only [Function.comp_apply, PointedRiemannianManifold.riemannianEDistOf_eq_edist (I := I)
      (X.obj (phi (ψ k)))] using hnear k i j

end DifferentialGeometry.CheegerGromovCompactness

end

end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/NormalCoordinates/Metric/PointedLimits.lean ======

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/NormalCoordinates/Metric/TransitionCompatibility.lean ======
section


section

namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates.NormalBallChart

open Filter Topology
open scoped Manifold ContDiff
open CheegerGromovCompactness

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners Real E H}
variable {M : ℕ → Type u} [∀ k, TopologicalSpace (M k)] [∀ k, ChartedSpace H (M k)]
  [∀ k, IsManifold I ∞ (M k)]

theorem metric_limit_eq_pullbackForm
    (g : ∀ k, SmoothRiemannianMetric I (M k))
    {p q : ∀ k, M k}
    (c : ∀ k, NormalBallChart (I := I) (p k))
    (d : ∀ k, NormalBallChart (I := I) (q k))
    {U V : Set E} (hU : IsOpen U) (hV : IsOpen V)
    {gc gd : E → E →L[Real] E →L[Real] Real} {J : E → E}
    (hc : MapCInfConvergenceOnCompacts U (fun k => (c k).metric (g k)) gc)
    (hd : MapCInfConvergenceOnCompacts V (fun k => (d k).metric (g k)) gd)
    (hJ : MapCInfConvergenceOnCompacts U (fun k => (c k).transition (d k)) J)
    (hJsmooth : ContDiffOn Real ∞ J U) (hgd : ContinuousOn gd V)
    (hovl : ∀ k, (c k).OverlapOn (d k) U)
    {z : E} (hz : z ∈ U) (hJz : J z ∈ V) :
    gc z = pullbackForm (gd (J z), fderiv Real J z) := by
  apply eq_pullbackForm_of_mapCInfConvergenceOnCompacts hU hV hc hd hJ
    (fun k => (c k).transition_smooth (d k) (hovl k)) hJsmooth hgd ?_ hz hJz
  exact Eventually.of_forall fun k z hz _ u v =>
    ((c k).transition_isom (g k) (d k) (hovl k) hz u v).symm

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates.NormalBallChart


end

section

set_option autoImplicit false

noncomputable section

open Bundle Filter Set
open scoped Bundle Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E]
  [InnerProductSpace Real E] [FiniteDimensional Real E]
  [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Nat → Type u}
  [∀ k, TopologicalSpace (M k)] [∀ k, ChartedSpace H (M k)]
  [∀ k, IsManifold I ∞ (M k)] [∀ k, T2Space (M k)]
  [∀ k, SigmaCompactSpace (M k)] [∀ k, T2Space (TangentBundle I (M k))]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [∀ k, PseudoEMetricSpace (M k)]
  [∀ k, RiemannianBundle (fun x : M k => TangentSpace I x)]
  [∀ k, IsRiemannianManifold I (M k)] [∀ k, CompleteSpace (M k)]
  [∀ k, IsContinuousRiemannianBundle E (fun x : M k => TangentSpace I x)]

theorem IntrinsicBallChart.metric_limit_eq_pullbackForm_of_near_centers
    (g : ∀ k, SmoothRiemannianMetric I (M k))
    (hEnorm : ∀ k (x : M k) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt ((g k).inner x v v)))
    (p q : ∀ k, M k) {ρ : ℝ} (hρ : 0 < ρ)
    (c : ∀ k, IntrinsicBallChart (I := I) (g k) (hEnorm k) (p k) ρ)
    (d : ∀ k, IntrinsicBallChart (I := I) (g k) (hEnorm k) (q k) ρ)
    (hnear : ∀ k, edist (p k) (q k) < ENNReal.ofReal (ρ / 4))
    {gc gd : E → E →L[ℝ] E →L[ℝ] ℝ} {J : E → E}
    (hc : CheegerGromovCompactness.MapCInfConvergenceOnCompacts (Metric.ball 0 ρ)
      (fun k => intrinsicFrameMetric (I := I) (g k) (hEnorm k) (p k)) gc)
    (hd : CheegerGromovCompactness.MapCInfConvergenceOnCompacts (Metric.ball 0 ρ)
      (fun k => intrinsicFrameMetric (I := I) (g k) (hEnorm k) (q k)) gd)
    (hJ : CheegerGromovCompactness.MapCInfConvergenceOnCompacts (Metric.ball 0 (ρ / 2))
      (fun k => ((c k).toNormalBallChart (g k) (hEnorm k) (p k) hρ).transition
        ((d k).toNormalBallChart (g k) (hEnorm k) (q k) hρ)) J)
    (hJsmooth : ContDiffOn ℝ ∞ J (Metric.ball 0 (ρ / 2)))
    (hgd : ContinuousOn gd (Metric.ball 0 ρ))
    {z : E} (hz : z ∈ Metric.ball 0 (ρ / 2)) (hJz : J z ∈ Metric.ball 0 ρ) :
    gc z = CheegerGromovCompactness.pullbackForm (gd (J z), fderiv ℝ J z) := by
  let cn : ∀ k, NormalBallChart (I := I) (p k) :=
    fun k => (c k).toNormalBallChart (g k) (hEnorm k) (p k) hρ
  let dn : ∀ k, NormalBallChart (I := I) (q k) :=
    fun k => (d k).toNormalBallChart (g k) (hEnorm k) (q k) hρ
  have hhalf : ρ / 2 ≤ ρ := by linarith
  have hc' : CheegerGromovCompactness.MapCInfConvergenceOnCompacts
      (Metric.ball 0 (ρ / 2)) (fun k => (cn k).metric (g k)) gc := by
    have hcr : CheegerGromovCompactness.MapCInfConvergenceOnCompacts
        (Metric.ball 0 (ρ / 2))
        (fun k => intrinsicFrameMetric (I := I) (g k) (hEnorm k) (p k)) gc :=
      fun A hA hsub => hc A hA (hsub.trans (Metric.ball_subset_ball hhalf))
    apply hcr.congr Metric.isOpen_ball _ (fun _ _ => rfl)
    intro k x hx
    exact ((c k).metric_eq_intrinsicFrameMetric (g k) (hEnorm k) (p k) hρ
      (Metric.ball_subset_ball hhalf hx))
  have hd' : CheegerGromovCompactness.MapCInfConvergenceOnCompacts
      (Metric.ball 0 ρ) (fun k => (dn k).metric (g k)) gd := by
    apply hd.congr Metric.isOpen_ball _ (fun _ _ => rfl)
    intro k x hx
    exact ((d k).metric_eq_intrinsicFrameMetric (g k) (hEnorm k) (q k) hρ hx)
  have hovl : ∀ k, (cn k).OverlapOn (dn k) (Metric.ball 0 (ρ / 2)) := by
    intro k
    apply (c k).overlap_on_ball_of_edist_add_le (g k) (hEnorm k) (p k) (q k)
      (d k) hρ hρ hhalf
    calc
      edist (p k) (q k) + ENNReal.ofReal (ρ / 2) ≤
          ENNReal.ofReal (ρ / 4) + ENNReal.ofReal (ρ / 2) :=
        add_le_add (hnear k).le le_rfl
      _ = ENNReal.ofReal (ρ / 4 + ρ / 2) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity)]
      _ ≤ ENNReal.ofReal ρ := ENNReal.ofReal_le_ofReal (by linarith)
  exact NormalBallChart.metric_limit_eq_pullbackForm g cn dn Metric.isOpen_ball
    Metric.isOpen_ball hc' hd' hJ hJsmooth hgd hovl hz hJz

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

end

end

section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.CheegerGromovCompactness

open Bundle Set Filter
open scoped Manifold ContDiff Topology
open Geometry.Riemannian Geometry.Riemannian.NormalCoordinates

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

theorem exists_finite_pointed_covering_intrinsicBallChart_buffered_compatible_metric_transition_limits
    (X : PointedRiemannianSeq.{u, uE, uH} (I := I))
    (hcomplete : SeqMetricComplete (I := I) X)
    (hconn : ∀ k, ConnectedSpace (X.obj k).M)
    {R r η : ℝ} (hr : 0 ≤ r) (hrR : r < R) (hη : 0 < η)
    (hjets : ∀ p : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ k in atTop, HasLocalCurvDerivBound (I := I)
        (X.obj k) (X.obj k).basepoint R p C)
    (hinj : ∀ᶠ k in atTop, ∀ x : (X.obj k).M,
      riemannianEDistOf (I := I) (X.obj k).metric (X.obj k).basepoint x ≤
        ENNReal.ofReal r → HasInjRadiusAt (I := I) (X.obj k) x η) :
    letI : ∀ k, RiemannianBundle (fun x : (X.obj k).M => TangentSpace I x) :=
      fun k => (X.obj k).riemBundle (I := I)
    letI : ∀ k, (x : (X.obj k).M) → InnerProductSpace ℝ (TangentSpace I x) :=
      fun k => (X.obj k).riemInner (I := I)
    letI : ∀ k, IsContinuousRiemannianBundle E
        (fun x : (X.obj k).M => TangentSpace I x) :=
      fun k => (X.obj k).riemBundle_cont (I := I)
    letI : ∀ k, EMetricSpace (X.obj k).M := fun k => (X.obj k).emetricSpace (I := I)
    letI : ∀ k, IsRiemannianManifold I (X.obj k).M := fun _ => ⟨fun _ _ => rfl⟩
    letI : ∀ k, CompleteSpace (X.obj k).M :=
      fun k => MetricComplete.complete (I := I) (X.obj k) (hcomplete.complete k)
    let hEnorm : ∀ k (x : (X.obj k).M) (v : TangentSpace I x),
        ‖v‖ₑ = ENNReal.ofReal (Real.sqrt ((X.obj k).metric.inner x v v)) := by
      intro k x v
      with_unfolding_all
        exact tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := I) (X.obj k).metric x v
    ∃ (ρ : ℝ) (hρ : 0 < ρ), ρ ≤ R - r ∧ ∃ N : ℕ,
      ∃ phi : ℕ → ℕ, StrictMono phi ∧
        ∃ (c : Fin (N + 1) → ∀ k, (X.obj (phi k)).M)
          (charts : ∀ i k, IntrinsicBallChart (I := I) (X.obj (phi k)).metric
            (hEnorm (phi k)) (c i k) ρ)
          (gInf : Fin (N + 1) → E → E →L[ℝ] E →L[ℝ] ℝ),
          (∀ k, c 0 k = (X.obj (phi k)).basepoint) ∧
          (∀ i k, riemannianEDistOf (I := I) (X.obj (phi k)).metric
            (X.obj (phi k)).basepoint (c i k) ≤ ENNReal.ofReal r) ∧
          (∀ k, ∀ y : (X.obj (phi k)).M,
            riemannianEDistOf (I := I) (X.obj (phi k)).metric
              (X.obj (phi k)).basepoint y ≤ ENNReal.ofReal r →
            ∃ i, y ∈ (charts i k).hom '' Metric.ball (0 : E) (ρ / 10)) ∧
          (∀ i k, ∀ z ∈ Metric.ball (0 : E) ρ, ∀ v : E,
            (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ intrinsicFrameMetric (I := I)
                (X.obj (phi k)).metric (hEnorm (phi k)) (c i k) z v v ∧
              intrinsicFrameMetric (I := I) (X.obj (phi k)).metric
                (hEnorm (phi k)) (c i k) z v v ≤ 2 * ‖v‖ ^ 2) ∧
          (∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (gInf i) (Metric.ball 0 ρ) ∧
            MapCInfConvergenceOnCompacts (Metric.ball 0 ρ)
              (fun k => intrinsicFrameMetric (I := I) (X.obj (phi k)).metric
                (hEnorm (phi k)) (c i k)) (gInf i) ∧
            (∀ z ∈ Metric.ball 0 ρ, ∀ v w, gInf i z v w = gInf i z w v) ∧
            (∀ z ∈ Metric.ball 0 ρ, ∀ v,
              (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ gInf i z v v ∧
                gInf i z v v ≤ 2 * ‖v‖ ^ 2)) ∧
          ∃ near : Fin (N + 1) → Fin (N + 1) → Bool,
            (∀ k i j,
              (near i j = true →
                riemannianEDistOf (I := I) (X.obj (phi k)).metric (c i k) (c j k) <
                  ENNReal.ofReal (ρ / 4)) ∧
              (near i j = false → ENNReal.ofReal (ρ / 4) ≤
                riemannianEDistOf (I := I) (X.obj (phi k)).metric (c i k) (c j k))) ∧
            (∀ k i j, near i j = false →
              Disjoint ((charts i k).hom '' Metric.ball (0 : E) (ρ / 10))
                ((charts j k).hom '' Metric.ball (0 : E) (ρ / 10))) ∧
            ∃ Jinf Jbarinf : {a : Fin (N + 1) × Fin (N + 1) // near a.1 a.2 = true} → E → E,
              ∀ a, ContDiffOn ℝ (⊤ : ℕ∞) (Jinf a) (Metric.ball (0 : E) (ρ / 2)) ∧
                ContDiffOn ℝ (⊤ : ℕ∞) (Jbarinf a) (Metric.ball (0 : E) (ρ / 2)) ∧
                MapCInfConvergenceOnCompacts (Metric.ball (0 : E) (ρ / 2))
                  (fun k => ((charts a.1.1 k).toNormalBallChart
                    (X.obj (phi k)).metric (hEnorm (phi k)) (c a.1.1 k) hρ).transition
                    ((charts a.1.2 k).toNormalBallChart
                      (X.obj (phi k)).metric (hEnorm (phi k)) (c a.1.2 k) hρ)) (Jinf a) ∧
                MapCInfConvergenceOnCompacts (Metric.ball (0 : E) (ρ / 2))
                  (fun k => ((charts a.1.2 k).toNormalBallChart
                    (X.obj (phi k)).metric (hEnorm (phi k)) (c a.1.2 k) hρ).transition
                    ((charts a.1.1 k).toNormalBallChart
                      (X.obj (phi k)).metric (hEnorm (phi k)) (c a.1.1 k) hρ)) (Jbarinf a) ∧
                (∀ z ∈ Metric.ball (0 : E) (ρ / 2),
                  Jinf a z ∈ Metric.ball (0 : E) (ρ / 2) → Jbarinf a (Jinf a z) = z) ∧
                (∀ z ∈ Metric.ball (0 : E) (ρ / 2),
                  Jbarinf a z ∈ Metric.ball (0 : E) (ρ / 2) → Jinf a (Jbarinf a z) = z) ∧
                (∀ z ∈ Metric.ball (0 : E) (ρ / 2),
                  Jinf a z ∈ Metric.ball (0 : E) ρ →
                    gInf a.1.1 z = pullbackForm
                      (gInf a.1.2 (Jinf a z), fderiv ℝ (Jinf a) z)) := by
  classical
  let : ∀ k, RiemannianBundle (fun x : (X.obj k).M => TangentSpace I x) :=
    fun k => (X.obj k).riemBundle (I := I)
  let : ∀ k, (x : (X.obj k).M) → InnerProductSpace ℝ (TangentSpace I x) :=
    fun k => (X.obj k).riemInner (I := I)
  let : ∀ k, IsContinuousRiemannianBundle E
      (fun x : (X.obj k).M => TangentSpace I x) :=
    fun k => (X.obj k).riemBundle_cont (I := I)
  let : ∀ k, EMetricSpace (X.obj k).M := fun k => (X.obj k).emetricSpace (I := I)
  let : ∀ k, IsRiemannianManifold I (X.obj k).M := fun _ => ⟨fun _ _ => rfl⟩
  let : ∀ k, CompleteSpace (X.obj k).M :=
    fun k => MetricComplete.complete (I := I) (X.obj k) (hcomplete.complete k)
  intro hEnorm
  obtain ⟨ρ, hρ, hρR, N, phi, hphi, c, charts, gInf, hbase, hc, hcover, hell, hmetric,
    near, hnear, hfar, Jinf, Jbarinf, htrans⟩ :=
    exists_finite_pointed_covering_intrinsicBallChart_metric_transition_limit_subsequence
      X hcomplete hconn hr hrR hη hjets hinj
  refine ⟨ρ, hρ, hρR, N, phi, hphi, c, charts, gInf, hbase, hc, hcover, hell, hmetric,
    near, hnear, hfar, Jinf, Jbarinf, ?_⟩
  intro a
  obtain ⟨hJs, hJbars, hJconv, hJbarconv, hinv, hbarinv⟩ := htrans a
  refine ⟨hJs, hJbars, hJconv, hJbarconv, hinv, hbarinv, ?_⟩
  intro z hz hJz
  have hneari : ∀ k, edist (c a.1.1 k) (c a.1.2 k) < ENNReal.ofReal (ρ / 4) := by
    intro k
    simpa only [PointedRiemannianManifold.riemannianEDistOf_eq_edist (I := I)
      (X.obj (phi k))] using (hnear k a.1.1 a.1.2).1 a.2
  exact IntrinsicBallChart.metric_limit_eq_pullbackForm_of_near_centers
    (fun k => (X.obj (phi k)).metric) (fun k => hEnorm (phi k))
    (c a.1.1) (c a.1.2) hρ (charts a.1.1) (charts a.1.2) hneari
    (hmetric a.1.1).2.1 (hmetric a.1.2).2.1 hJconv hJs
    (hmetric a.1.2).1.continuousOn
    hz hJz

end DifferentialGeometry.CheegerGromovCompactness

end

end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/NormalCoordinates/Metric/TransitionCompatibility.lean ======
