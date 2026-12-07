import Submission.Port.RealIrreducible
import Submission.Obl.exterior_parametrization_saturation_bound.ExternalRadiality
import Submission.Obl.exterior_parametrization_saturation_bound.Green

open Set Filter Topology Function Metric

namespace Submission.Obl.exterior_parametrization_saturation_bound

/-- In an exterior coordinate, one zero of the transported escape rate
forces a bound on the holomorphic function throughout the larger exterior.
Root rotations give entire zero circles; the maximum principle fills the
annuli between successive forward circles. -/
theorem exterior_bound_of_escapeRate_zero {g : ℂ → ℂ} {c : ℂ} {d : ℕ} {D R : ℝ}
    (hd : 2 ≤ d) (hD : D ≠ 0) (hR : 1 ≤ R)
    (hg : DifferentiableOn ℂ g {w : ℂ | R < ‖w‖})
    (hq : ∀ w : ℂ, R < ‖w‖ →
      escapeRate c (g (w ^ d)) = D * escapeRate c (g w))
    {w : ℂ} (hw : R < ‖w‖) (hzero : escapeRate c (g w) = 0) :
    ∀ v : ℂ, ‖w‖ ≤ ‖v‖ → ‖g v‖ ≤ 1 + ‖c‖ := by
  have hc : ContinuousOn (fun v => escapeRate c (g v)) {v : ℂ | R < ‖v‖} :=
    (continuous_escapeRate c).comp_continuousOn hg.continuousOn
  have hbd (v : ℂ) (hz : escapeRate c (g v) = 0) : ‖g v‖ ≤ 1 + ‖c‖ := by
    simpa only [hz, zero_add, Real.exp_log (by positivity : 0 < 1 + ‖c‖)] using
      norm_le_exp_escapeRate c (g v)
  have hw1 : 1 < ‖w‖ := hR.trans_lt hw
  have hlow (v : ℂ) (hv : ‖v‖ = ‖w‖) : ‖g v‖ ≤ 1 + ‖c‖ := by
    apply hbd
    rw [exterior_scaling_eq_of_norm_eq hd hD hR hc hq hw hv, hzero]
  have hhigh (n : ℕ) (v : ℂ) (hv : ‖v‖ = ‖w‖ ^ (d ^ n)) : ‖g v‖ ≤ 1 + ‖c‖ := by
    have hwp : R < ‖w ^ (d ^ n)‖ := by
      rw [norm_pow]
      exact hw.trans_le (le_self_pow₀ hw1.le (by positivity))
    apply hbd
    rw [exterior_scaling_eq_of_norm_eq hd hD hR hc hq hwp (by simpa only [norm_pow] using hv)]
    rw [exterior_scaling_iterate (q := fun x => escapeRate c (g x))
      (by omega : 1 ≤ d) hR hq hw, hzero, mul_zero]
  intro v hv
  have hlim : Tendsto (fun n : ℕ => ‖w‖ ^ (d ^ n)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hw1).comp
      (tendsto_pow_atTop_atTop_of_one_lt (by omega : 1 < d))
  obtain ⟨n, hn⟩ := (hlim.eventually (eventually_ge_atTop ‖v‖)).exists
  let A : Set ℂ := {x : ℂ | ‖w‖ ≤ ‖x‖} ∩ {x : ℂ | ‖x‖ ≤ ‖w‖ ^ (d ^ n)}
  have hAc : IsClosed A := (isClosed_le continuous_const continuous_norm).inter
    (isClosed_le continuous_norm continuous_const)
  have hAb : Bornology.IsBounded A := (isBounded_closedBall (x := (0 : ℂ))
    (r := ‖w‖ ^ (d ^ n))).subset (fun _ hx => mem_closedBall_zero_iff.mpr hx.2)
  have hgA : DiffContOnCl ℂ g A := by
    apply DifferentiableOn.diffContOnCl
    rw [hAc.closure_eq]
    exact hg.mono (fun x hx => hw.trans_le hx.1)
  apply Complex.norm_le_of_forall_mem_frontier_norm_le hAb hgA ?_ (subset_closure ⟨hv, hn⟩)
  intro x hx
  rcases frontier_inter_subset _ _ hx with hx | hx
  · exact hlow x (frontier_le_subset_eq continuous_const continuous_norm hx.1).symm
  · exact hhigh n x (frontier_le_subset_eq continuous_norm continuous_const hx.2)

/-- An entire function which is bounded off a compact set is constant. -/
theorem entire_eq_const_of_eventually_bounded {p : ℂ → ℂ}
    (hp : Differentiable ℂ p) {M : ℝ}
    (hbound : ∀ᶠ w in cocompact ℂ, ‖p w‖ ≤ M) : ∀ w, p w = p 0 := by
  obtain ⟨K, hK, hKb⟩ := mem_cocompact.mp hbound
  have himg : Bornology.IsBounded (p '' Kᶜ) := isBounded_iff_forall_norm_le.mpr
    ⟨M, by rintro _ ⟨w, hw, rfl⟩; exact hKb hw⟩
  have hrange : Bornology.IsBounded (range p) :=
    ((hK.image hp.continuous).isBounded.union himg).subset (by
      rintro _ ⟨w, rfl⟩
      by_cases hw : w ∈ K
      · exact Or.inl ⟨w, hw, rfl⟩
      · exact Or.inr ⟨w, hw, rfl⟩)
  exact fun w => hp.apply_eq_apply_of_bounded hrange w 0

/-- A nonconstant entire parametrization has strictly positive transported
escape rate throughout an invariant exterior chart. Otherwise the previous
annulus estimate would bound the entire parametrization at infinity. -/
theorem escapeRate_pos_in_exterior_chart {p b g : ℂ → ℂ} {c : ℂ}
    {d : ℕ} {D R : ℝ} (hd : 2 ≤ d) (hD : D ≠ 0) (hR : 1 ≤ R)
    (hp : Differentiable ℂ p) (hne : ∃ w, p w ≠ p 0)
    (hg : DifferentiableOn ℂ g {w : ℂ | R < ‖w‖})
    (hb : Tendsto (fun w => ‖b w‖) (cocompact ℂ) atTop)
    (heq : ∀ᶠ w in cocompact ℂ, g (b w) = p w)
    (hq : ∀ w : ℂ, R < ‖w‖ →
      escapeRate c (g (w ^ d)) = D * escapeRate c (g w)) :
    ∀ w : ℂ, R < ‖w‖ → 0 < escapeRate c (g w) := by
  intro w hw
  by_contra hn
  have hz : escapeRate c (g w) = 0 :=
    le_antisymm (not_lt.mp hn) (escapeRate_nonneg _ _)
  have hbound := exterior_bound_of_escapeRate_zero hd hD hR hg hq hw hz
  have hall : ∀ v, p v = p 0 := entire_eq_const_of_eventually_bounded hp (M := 1 + ‖c‖) (by
    filter_upwards [hb.eventually (eventually_ge_atTop ‖w‖), heq] with v hv he
    rw [← he]
    exact hbound _ hv)
  obtain ⟨v, hv⟩ := hne
  exact hv (hall v)

end Submission.Obl.exterior_parametrization_saturation_bound
