import Submission.Port.RealIrreducible
import Submission.Obl.attachment_periodic_access_height.RayTrapping
/-! Backward trapping for two curves exchanged by a half-step of an antiholomorphic return. -/

open Set Metric Filter Topology

open Submission.Obl.attachment_periodic_access_height

namespace Submission.Obl.localized_attachment_simple_root

theorem exchanged_curves_trapped {X : Type*} [PseudoMetricSpace X]
    {g : X → X} {γ δ : ℝ → X} {p : X} {r s S : ℝ}
    (hγ : Continuous γ) (hδ : Continuous δ)
    (hγstep : ∀ t, g (γ t) = δ (t + 1 / 2))
    (hδstep : ∀ t, g (δ t) = γ (t + 1 / 2))
    (hboundary : ∀ w : X, dist w p = r → r < dist (g w) p)
    (htop : ∀ t ∈ Icc S (S + 1), dist (γ t) p < r ∧ dist (δ t) p < r)
    (hs : s ≤ S) : dist (γ s) p < r ∧ dist (δ s) p < r := by
  let F : X × X → X × X := fun q => (g q.2, g q.1)
  let Γ : ℝ → X × X := fun t => (γ (t / 2), δ (t / 2))
  have hb : ∀ w : X × X, dist w (p, p) = r → r < dist (F w) (p, p) := by
    intro w hw
    simp only [Prod.dist_eq] at hw
    rcases le_total (dist w.1 p) (dist w.2 p) with h | h
    · have hw2 : dist w.2 p = r := by simpa only [max_eq_right h] using hw
      exact (hboundary w.2 hw2).trans_le (le_max_left _ _)
    · have hw1 : dist w.1 p = r := by simpa only [max_eq_left h] using hw
      exact (hboundary w.1 hw1).trans_le (le_max_right _ _)
  have hstep : ∀ t, F (Γ t) = Γ (t + 1) := by
    intro t
    dsimp [F, Γ]
    rw [hγstep, hδstep]
    congr 2 <;> ring
  have hc : Continuous Γ := (hγ.comp (continuous_id.div_const 2)).prodMk
    (hδ.comp (continuous_id.div_const 2))
  have hh := periodic_curve_trapped (f := F) (γ := Γ) (p := (p, p))
    (r := r) (s := 2 * s) (S := 2 * S) hc.continuousOn (fun t _ => hstep t) hb
    (fun t ht => show dist (Γ t) (p, p) < r from by
      have ht' : t / 2 ∈ Icc S (S + 1) := by constructor <;> linarith [ht.1, ht.2]
      exact max_lt (htop _ ht').1 (htop _ ht').2) (by linarith)
  simpa only [Γ, mul_div_cancel_left₀ s (by norm_num : (2 : ℝ) ≠ 0),
    Prod.dist_eq, max_lt_iff] using hh

theorem sphere_expansion_stable {A : Type*} [TopologicalSpace A]
    {g : A → ℂ → ℂ} {p : ℂ} {r : ℝ}
    (hcont : Continuous (fun v : A × ℂ => g v.1 v.2))
    (a₀ : A) (hboundary : ∀ w : ℂ, dist w p = r → r < dist (g a₀ w) p) :
    ∀ᶠ b in 𝓝 a₀, ∀ w : ℂ, dist w p = r → r < dist (g b w) p := by
  have hnear := (isCompact_sphere p r).eventually_forall_of_forall_eventually
    (P := fun b w => r < dist (g b w) p) (fun w hw =>
      ((hcont.continuousAt (x := (a₀, w))).dist continuousAt_const)
        (lt_mem_nhds (hboundary w (by simpa only [mem_sphere] using hw))))
  filter_upwards [hnear] with b hb w hw
  exact hb w (by simpa only [mem_sphere] using hw)

/-- A large trapping disk remains useful at a parabolic point: its two exchanged
landing rays stay inside the disk for every sufficiently close parameter in the family. -/
theorem exchanged_curves_tail_stable {A : Type*} [TopologicalSpace A]
    {E : Set A} {g : A → ℂ → ℂ} {γ δ : A → ℝ → ℂ}
    {a : A} {p z : ℂ} {r : ℝ}
    (hg : Continuous (fun v : A × ℂ => g v.1 v.2))
    (hγ : ∀ b ∈ E, Continuous (γ b)) (hδ : ∀ b ∈ E, Continuous (δ b))
    (hjγ : ∀ t, ContinuousAt (fun v : A × ℝ => γ v.1 v.2) (a, t))
    (hjδ : ∀ t, ContinuousAt (fun v : A × ℝ => δ v.1 v.2) (a, t))
    (hsγ : ∀ b ∈ E, ∀ t, g b (γ b t) = δ b (t + 1 / 2))
    (hsδ : ∀ b ∈ E, ∀ t, g b (δ b t) = γ b (t + 1 / 2))
    (hboundary : ∀ w : ℂ, dist w p = r → r < dist (g a w) p)
    (hlγ : Tendsto (γ a) atBot (𝓝 z)) (hlδ : Tendsto (δ a) atBot (𝓝 z))
    (hz : dist z p < r) :
    ∃ S : ℝ, ∀ᶠ b in 𝓝 a, b ∈ E → ∀ s ≤ S,
      dist (γ b s) p < r ∧ dist (δ b s) p < r := by
  have hN : ball p r ∈ 𝓝 z := isOpen_ball.mem_nhds hz
  obtain ⟨T, hT⟩ := eventually_atBot.mp ((hlγ.eventually hN).and (hlδ.eventually hN))
  let S := T - 1
  have htopγ : ∀ᶠ b in 𝓝 a, ∀ t ∈ Icc S (S + 1), dist (γ b t) p < r := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t ht
    have htT : t ≤ T := by dsimp [S] at ht; linarith [ht.2]
    exact ((hjγ t).dist continuousAt_const) (gt_mem_nhds (hT t htT).1)
  have htopδ : ∀ᶠ b in 𝓝 a, ∀ t ∈ Icc S (S + 1), dist (δ b t) p < r := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t ht
    have htT : t ≤ T := by dsimp [S] at ht; linarith [ht.2]
    exact ((hjδ t).dist continuousAt_const) (gt_mem_nhds (hT t htT).2)
  refine ⟨S, ?_⟩
  filter_upwards [sphere_expansion_stable hg a hboundary, htopγ, htopδ] with b hb hbtγ hbtδ hbE s hs
  exact exchanged_curves_trapped (hγ b hbE) (hδ b hbE) (hsγ b hbE) (hsδ b hbE) hb
    (fun t ht => ⟨hbtγ t ht, hbtδ t ht⟩) hs

end Submission.Obl.localized_attachment_simple_root
