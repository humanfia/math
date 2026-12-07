import Submission.Port.RealIrreducible
import Mathlib

/-!
# Backward trapping of periodic curves

A sphere that the map sends strictly outside itself traps a continuous curve
backwards as soon as one full fundamental segment is inside. The curve need
only be defined down to a finite cutoff, so this applies to rays above a
parameter-dependent critical Green level.
-/

open Set Metric

namespace Submission.Obl.attachment_periodic_access_height

/-- Backward trapping on a finite interval. -/
theorem periodic_curve_trapped {X : Type*} [PseudoMetricSpace X]
    {f : X → X} {γ : ℝ → X} {p : X} {r s S : ℝ}
    (hcont : ContinuousOn γ (Icc s (S + 1)))
    (hstep : ∀ t ∈ Icc s S, f (γ t) = γ (t + 1))
    (hboundary : ∀ w : X, dist w p = r → r < dist (f w) p)
    (htop : ∀ t ∈ Icc S (S + 1), dist (γ t) p < r)
    (hs : s ≤ S) : dist (γ s) p < r := by
  have hbands : ∀ n : ℕ, ∀ t : ℝ, s ≤ t → S - n ≤ t → t ≤ S + 1 →
      dist (γ t) p < r := by
    intro n
    induction n with
    | zero =>
      intro t hst ht htu
      exact htop t ⟨by simpa using ht, htu⟩
    | succ n ih =>
      intro t hst ht htu
      by_cases hn : S - n ≤ t
      · exact ih t hst hn htu
      have htn : t ≤ S - n := le_of_not_ge hn
      have hSn : S - (n : ℝ) ≤ S + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hval : dist (γ (S - n)) p < r := ih _ (hst.trans htn) le_rfl hSn
      by_contra hbad
      have hge : r ≤ dist (γ t) p := le_of_not_gt hbad
      have hc : ContinuousOn (fun u => dist (γ u) p) (Icc t (S - n)) :=
        continuous_dist.comp_continuousOn
          ((hcont.mono (Icc_subset_Icc hst hSn)).prodMk continuousOn_const)
      obtain ⟨u, hu, he⟩ := intermediate_value_Icc' htn hc ⟨hval.le, hge⟩
      have hus : s ≤ u := hst.trans hu.1
      have huS : u ≤ S := hu.2.trans (sub_le_self _ (Nat.cast_nonneg _))
      have hn1 : S - (n : ℝ) ≤ u + 1 := by
        push_cast at ht
        linarith [hu.1]
      have hnext : dist (γ (u + 1)) p < r :=
        ih (u + 1) (by linarith) hn1 (by linarith)
      have hout := hboundary (γ u) he
      rw [hstep u ⟨hus, huS⟩] at hout
      exact (not_lt_of_ge hnext.le) hout
  obtain ⟨n, hn⟩ := exists_nat_ge (S - s)
  exact hbands n s le_rfl (by linarith) (by linarith)

end Submission.Obl.attachment_periodic_access_height

namespace Submission.Obl.attachment_periodic_access_height

open Filter Topology

/-- A repelling fixed point has arbitrarily small spheres mapped strictly
outside themselves, and the same sphere works for nearby maps in a continuous
family. No differentiability in the parameter is required. -/
theorem repelling_sphere_family {A : Type*} [TopologicalSpace A]
    {F : A → ℂ → ℂ} {a : A} {p μ : ℂ}
    (hF : Continuous (fun q : A × ℂ => F q.1 q.2))
    (hfix : F a p = p) (hderiv : HasDerivAt (F a) μ p) (hμ : 1 < ‖μ‖)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r < ε ∧
      ∀ᶠ b in 𝓝 a, ∀ w : ℂ, dist w p = r → r < dist (F b w) p := by
  let d : ℝ := (‖μ‖ - 1) / 2
  have hd : 0 < d := by dsimp [d]; linarith
  have hsmall := hderiv.isLittleO.def hd
  obtain ⟨δ, hδ, hδsmall⟩ := Metric.mem_nhds_iff.mp hsmall
  obtain ⟨r, hr, hrlt⟩ := exists_between (lt_min hε hδ)
  refine ⟨r, hr, hrlt.trans_le (min_le_left _ _), ?_⟩
  have hsphere : ∀ w ∈ sphere p r, r < dist (F a w) p := by
    intro w hw
    have hwr : ‖w - p‖ = r := by simpa [dist_eq_norm] using hw
    have hwδ : w ∈ ball p δ := by
      rw [mem_ball, dist_eq_norm, hwr]
      exact hrlt.trans_le (min_le_right _ _)
    have hbound := hδsmall hwδ
    simp only [hfix, smul_eq_mul] at hbound
    have hh := norm_sub_norm_le ((w - p) * μ) (F a w - p)
    rw [norm_mul, hwr, show ‖(w - p) * μ - (F a w - p)‖ =
      ‖F a w - p - (w - p) * μ‖ from norm_sub_rev _ _] at hh
    rw [dist_eq_norm]
    dsimp [d] at hbound
    nlinarith
  have hnear := (isCompact_sphere p r).eventually_forall_of_forall_eventually
    (P := fun b w => r < dist (F b w) p) (fun w hw =>
      ((hF.continuousAt (x := (a, w))).dist continuousAt_const)
        (lt_mem_nhds (hsphere w hw)))
  filter_upwards [hnear] with b hb w hw
  exact hb w (by simpa only [mem_sphere] using hw)

/-- Stability of a landing ray at a repelling fixed point, including for
nearby rays truncated at a varying lower cutoff. -/
theorem repelling_curve_tail_stable {A : Type*} [TopologicalSpace A]
    {F : A → ℂ → ℂ} {γ : A → ℝ → ℂ} {D : A → Set ℝ}
    {a : A} {p μ : ℂ}
    (hF : Continuous (fun q : A × ℂ => F q.1 q.2))
    (hfix : F a p = p) (hderiv : HasDerivAt (F a) μ p) (hμ : 1 < ‖μ‖)
    (hD : ∀ b, ∀ s ∈ D b, ∀ t, s ≤ t → t ∈ D b)
    (hcont : ∀ b, ContinuousOn (γ b) (D b))
    (hjoint : ∀ s, ContinuousAt (fun q : A × ℝ => γ q.1 q.2) (a, s))
    (hstep : ∀ b, ∀ s ∈ D b, F b (γ b s) = γ b (s + 1))
    (hland : Tendsto (γ a) atBot (𝓝 p)) :
    ∀ ε : ℝ, 0 < ε → ∃ S : ℝ,
      ∀ᶠ b in 𝓝 a, ∀ s ∈ D b, s ≤ S → dist (γ b s) p < ε := by
  intro ε hε
  obtain ⟨r, hr, hrε, hboundary⟩ := repelling_sphere_family hF hfix hderiv hμ hε
  obtain ⟨T, hT⟩ := eventually_atBot.mp (hland (ball_mem_nhds p hr))
  let S : ℝ := T - 1
  have htop : ∀ᶠ b in 𝓝 a, ∀ t ∈ Icc S (S + 1), dist (γ b t) p < r := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t ht
    have htT : t ≤ T := by dsimp [S] at ht; linarith [ht.2]
    exact ((hjoint t).dist continuousAt_const)
      (gt_mem_nhds (hT t htT))
  refine ⟨S, ?_⟩
  filter_upwards [hboundary, htop] with b hb hbt s hs hsS
  apply lt_trans _ hrε
  apply periodic_curve_trapped (p := p) (f := F b) (S := S)
  · exact (hcont b).mono (fun t ht => hD b s hs t ht.1)
  · exact fun t ht => hstep b t (hD b s hs t ht.1)
  · exact hb
  · exact hbt
  · exact hsS

/-- Joint landing along parameter/time filters approaching a repelling
landing point. This permits the cutoff itself to approach minus infinity. -/
theorem tendsto_of_curve_tail_stable {A I : Type*} [TopologicalSpace A]
    {γ : A → ℝ → ℂ} {D : A → Set ℝ} {a : A} {p : ℂ}
    (hstable : ∀ ε : ℝ, 0 < ε → ∃ S : ℝ,
      ∀ᶠ b in 𝓝 a, ∀ s ∈ D b, s ≤ S → dist (γ b s) p < ε)
    {l : Filter I} {b : I → A} {t : I → ℝ}
    (hb : Tendsto b l (𝓝 a)) (ht : Tendsto t l atBot)
    (hD : ∀ᶠ i in l, t i ∈ D (b i)) :
    Tendsto (fun i => γ (b i) (t i)) l (𝓝 p) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨S, hS⟩ := hstable ε hε
  filter_upwards [hb hS, ht (Iic_mem_atBot S), hD] with i hi hit hiD
  exact hi (t i) hiD hit

end Submission.Obl.attachment_periodic_access_height
