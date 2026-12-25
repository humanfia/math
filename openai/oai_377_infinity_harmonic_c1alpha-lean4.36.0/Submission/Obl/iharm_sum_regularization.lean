import Mathlib
import ChallengeDeps
import Submission.Obl.iharm_sum_regularization.Approximation
import Submission.Obl.iharm_sum_regularization.StrictContact
set_option linter.unusedVariables false

/-!
# `Submission.iharm_sum_regularization`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.iharm_sum_regularization`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/iharm_sum_regularization/`
belong to this obligation.
-/

theorem Submission.iharm_sum_regularization : ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (N : ℕ) (U : Fin N → Set V) (g : Fin N → V → ℝ) (ξ : Fin N → (V →L[ℝ] ℝ) → V) (Ψ : (Fin N → V) → ℝ) (zh : Fin N → V), (∀ j, IsOpen (U j)) → (∀ j, ContinuousOn (g j) (U j)) → (∀ j, ∀ x ∈ U j, ∀ φ : V → ℝ, ContDiffAt ℝ 2 φ x → φ x = (g j) x → (∀ᶠ y in nhds x, (g j) y ≤ φ y) → 0 ≤ fderiv ℝ (fderiv ℝ φ) x ((ξ j) (fderiv ℝ φ x)) ((ξ j) (fderiv ℝ φ x))) → (∀ j, zh j ∈ U j) → ContDiffAt ℝ 2 Ψ zh → (∀ᶠ y in nhds zh, Finset.univ.sum (fun j => g j (y j)) - Ψ y ≤ Finset.univ.sum (fun j => g j (zh j)) - Ψ zh) → ∃ (W : ℕ → Fin N → Set V) (f : ℕ → Fin N → V → ℝ) (Φ : ℕ → (Fin N → V) → ℝ) (z : ℕ → Fin N → V), (∀ j, Filter.Tendsto (fun k => fderiv ℝ (fun y => (Φ k) (Function.update (z k) j y)) ((z k) j)) Filter.atTop (nhds (fderiv ℝ (fun y => Ψ (Function.update zh j y)) (zh j)))) ∧ Filter.Tendsto (fun k => fderiv ℝ (fderiv ℝ (Φ k)) (z k)) Filter.atTop (nhds (fderiv ℝ (fderiv ℝ Ψ) zh)) ∧ ∀ k, (∀ j, IsOpen (W k j)) ∧ (∀ j, ContinuousOn (f k j) (W k j)) ∧ (∀ j, ∃ Q : V →L[ℝ] V →L[ℝ] ℝ, ConvexOn ℝ (W k j) (fun y => f k j y + Q y y)) ∧ (∀ j, ∀ x ∈ W k j, ∀ φ : V → ℝ, ContDiffAt ℝ 2 φ x → φ x = (f k j) x → (∀ᶠ y in nhds x, (f k j) y ≤ φ y) → 0 ≤ fderiv ℝ (fderiv ℝ φ) x ((ξ j) (fderiv ℝ φ x)) ((ξ j) (fderiv ℝ φ x))) ∧ (∀ j, z k j ∈ W k j) ∧ ContDiffAt ℝ 2 (Φ k) (z k) ∧ (∀ᶠ y in nhds (z k), Finset.univ.sum (fun j => (f k) j (y j)) - (Φ k) y ≤ Finset.univ.sum (fun j => (f k) j ((z k) j)) - (Φ k) (z k)) := by
  classical
  intro V _ _ _ N U g ξ Ψ zh hU hg hsub hzh hΨ hmax
  obtain ⟨R, hR, hRU⟩ :=
    Submission.Obl.iharm_sum_regularization.exists_common_closedBall hU hzh
  have hF := fun j => Submission.Obl.iharm_sum_regularization.local_sup_regularization
    (U j) (g j) (ξ j) (zh j) R hR (hRU j) (hg j) (hsub j)
  choose F hFc hFq hFsub hFlim using hF
  let G : ℕ → (Fin N → V) → ℝ := fun n y => ∑ j, F j n (y j)
  let g₀ : (Fin N → V) → ℝ := fun y => ∑ j, g j (y j)
  have hhalf : 0 < R / 2 := half_pos hR
  have hcoord : ∀ y ∈ Metric.closedBall zh (R / 2), ∀ j,
      y j ∈ Metric.closedBall (zh j) (R / 2) := by
    intro y hy j
    exact Metric.mem_closedBall.mpr
      ((dist_pi_le_iff hhalf.le).mp (Metric.mem_closedBall.mp hy) j)
  have hGc : ∀ n, ContinuousOn (G n) (Metric.closedBall zh (R / 2)) := by
    intro n
    exact (continuous_finsetSum _ fun j _ => (hFc j n).comp (continuous_apply j)).continuousOn
  have hg₀ : ContinuousOn g₀ (Metric.closedBall zh (R / 2)) := by
    apply continuousOn_finsetSum
    intro j hj
    apply (hg j).comp (continuous_apply j).continuousOn
    intro y hy
    exact hRU j (Metric.closedBall_subset_closedBall (by linarith) (hcoord y hy j))
  have hGlim : TendstoUniformlyOn G g₀ Filter.atTop (Metric.closedBall zh (R / 2)) :=
    Submission.Obl.iharm_sum_regularization.sum_tendstoUniformlyOn hcoord hFlim
  obtain ⟨n, Φ, z, hn, hzlim, hcontacts, hD, hDD⟩ :=
    Submission.Obl.iharm_sum_regularization.local_contacts_of_uniform_limit
      hhalf hGc hg₀ hGlim hΨ hmax
  have hpartial := Submission.Obl.iharm_sum_regularization.partial_jet_limit
    (Filter.Eventually.of_forall fun k => (hcontacts k).2.1.differentiableAt (by norm_num))
    (hΨ.differentiableAt (by norm_num)) hD
  refine ⟨(fun _ j => Metric.ball (zh j) (R / 2)),
    (fun k j => F j (n k)), (fun _ => Φ), z, hpartial, hDD, ?_⟩
  intro k
  refine ⟨(fun j => Metric.isOpen_ball), (fun j => (hFc j (n k)).continuousOn),
    ?_, (fun j => hFsub j (n k)), ?_, (hcontacts k).2.1, (hcontacts k).2.2⟩
  · intro j
    obtain ⟨Q, hQ⟩ := hFq j (n k)
    exact ⟨Q, hQ.subset (Set.subset_univ _) (convex_ball _ _)⟩
  · intro j
    exact Metric.mem_ball.mpr ((dist_pi_lt_iff hhalf).mp
      (Metric.mem_ball.mp (hcontacts k).1) j)
