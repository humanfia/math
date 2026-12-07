import Submission.Port.RealIrreducible
import Submission.Obl.parabolic_characteristic_component_attachment.MovingInverse
import Submission.Obl.parabolic_characteristic_component_attachment.InverseBranches

/-!
# Derivative contraction of deep inverse branches

Cauchy's estimate converts uniform shrinking to derivative contraction. In
particular, return iterates expand uniformly at preimages in the closed basin
whose terminal point lies in a fixed disk avoiding the postcritical set and
the attracting limit.
-/

open Set Filter Topology Metric Function
open LeanEval.ComplexAnalysis

namespace Submission.Obl.parabolic_characteristic_component_attachment

open parabolic_characteristic_component_properties

/-- Deep inverse branches have arbitrarily small derivatives on compact
sets when a marked value in another compact set lies in the closed basin. -/
theorem return_inverse_deriv_shrinking (c z b : ℂ) {U V K L : Set ℂ}
    (hU : U = connectedComponentIn (interior (basin (returnMap c) z)) b)
    (hUb : Bornology.IsBounded U)
    (hVo : IsOpen V) (hVc : IsPreconnected V) (hVb : Bornology.IsBounded V)
    (hK : IsCompact K) (hKV : K ⊆ V)
    (hL : IsCompact L) (hLV : L ⊆ V) (hzL : z ∉ L)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ f : ℂ → ℂ,
      DifferentiableOn ℂ f V →
      (∀ w ∈ V, (returnMap c)^[n] (f w) = w) →
      (∃ a ∈ L, f a ∈ closure U) →
      ∀ w ∈ K, ‖deriv f w‖ < ε := by
  obtain ⟨δ, hδ, hδV⟩ := hK.exists_cthickening_subset_open hVo hKV
  have hδK : IsCompact (cthickening δ K) :=
    isCompact_of_isClosed_isBounded isClosed_cthickening hK.isBounded.cthickening
  obtain ⟨N, hN⟩ := return_inverse_diam_shrinking_moving_mark c z b hU hUb
    hVo hVc hVb hδK hδV hL hLV hzL (mul_pos (half_pos hε) hδ)
  refine ⟨N, fun n hn f hfd hfi hmark w hw => ?_⟩
  have hball : closedBall w δ ⊆ cthickening δ K := closedBall_subset_cthickening hw δ
  have hwδ : w ∈ cthickening δ K := self_subset_cthickening K hw
  have hsmall : ∀ v ∈ closedBall w δ, ‖f v - f w‖ ≤ (ε / 2) * δ := by
    intro v hv
    simpa only [dist_eq_norm] using (hN n hn f hfd hfi hmark v (hball hv) w hwδ).le
  have hbound := normalized_fatou_coordinates_five.norm_deriv_le_of_closedBall hδ
    (f := fun v => f v - f w)
    (fun v hv => ((hfd v (hδV (hball hv))).differentiableAt
      (hVo.mem_nhds (hδV (hball hv)))).sub_const (f w)) hsmall
  have hle : ‖deriv f w‖ ≤ ε / 2 := by
    simpa only [deriv_sub_const, mul_div_cancel_right₀ _ hδ.ne'] using hbound
  exact hle.trans_lt (half_lt_self hε)

/-- Return derivatives grow uniformly when their terminal values lie in a
compact part of a simply connected domain of regular values. -/
theorem return_deriv_expands_over_compact (c z b : ℂ) {U V K : Set ℂ}
    (hU : U = connectedComponentIn (interior (basin (returnMap c) z)) b)
    (hUb : Bornology.IsBounded U)
    (hVo : IsOpen V) (hVs : IsSimplyConnected V) (hVb : Bornology.IsBounded V)
    (havoid : ∀ m : ℕ, 0 < m → (Tantibar c)^[m] 0 ∉ V)
    (hK : IsCompact K) (hKV : K ⊆ V) (hzK : z ∉ K)
    {R : ℝ} (hR : 0 < R) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ x ∈ closure U,
      (returnMap c)^[n] x ∈ K → R < ‖deriv ((returnMap c)^[n]) x‖ := by
  obtain ⟨N, hN⟩ := return_inverse_deriv_shrinking c z b hU hUb hVo
    hVs.isPathConnected.isConnected.isPreconnected hVb hK hKV hK hKV hzK
    (inv_pos.mpr hR)
  refine ⟨N, fun n hn x hx hKx => ?_⟩
  let a := (returnMap c)^[n] x
  obtain ⟨g, hgd, -, hgi, hga⟩ := return_inverse_branch c n hVo hVs havoid (hKV hKx) rfl
  have hsmall : ‖deriv g a‖ < R⁻¹ :=
    hN n hn g hgd hgi ⟨a, hKx, hga.symm ▸ hx⟩ a hKx
  have hcomp := ((differentiable_returnMap c).iterate n (g a)).hasDerivAt.comp a
    ((hgd a (hKV hKx)).differentiableAt (hVo.mem_nhds (hKV hKx))).hasDerivAt
  have heq : ((returnMap c)^[n] ∘ g) =ᶠ[𝓝 a] id :=
    (hVo.eventually_mem (hKV hKx)).mono (fun w hw => hgi w hw)
  have hprod : deriv ((returnMap c)^[n]) x * deriv g a = 1 := by
    have hh := hcomp.deriv
    rw [heq.deriv_eq, deriv_id, hga] at hh
    exact hh.symm
  have hnorm := congrArg norm hprod
  rw [norm_mul, norm_one] at hnorm
  have hsmall' : ‖deriv g a‖ * R < 1 :=
    (lt_div_iff₀ hR).mp (by simpa only [one_div] using hsmall)
  apply lt_of_not_ge
  intro hle
  have hle' := mul_le_mul_of_nonneg_right hle (norm_nonneg (deriv g a))
  nlinarith

/-- A compact set outside a closed set containing the critical orbit and the
attracting limit admits a single expansion bound, without any connectivity
assumption on that compact set. -/
theorem return_deriv_expands_off_closed_critical_set (c z b : ℂ) {U K P : Set ℂ}
    (hU : U = connectedComponentIn (interior (basin (returnMap c) z)) b)
    (hUb : Bornology.IsBounded U) (hP : IsClosed P) (hzP : z ∈ P)
    (hcrit : ∀ m : ℕ, 0 < m → (Tantibar c)^[m] 0 ∈ P)
    (hK : IsCompact K) (hKP : Disjoint K P) {R : ℝ} (hR : 0 < R) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ x ∈ closure U,
      (returnMap c)^[n] x ∈ K → R < ‖deriv ((returnMap c)^[n]) x‖ := by
  let Q : Set ℂ → Prop := fun L => ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ x ∈ closure U,
    (returnMap c)^[n] x ∈ L → R < ‖deriv ((returnMap c)^[n]) x‖
  change Q K
  refine hK.induction_on (p := Q) ?_ ?_ ?_ ?_
  · exact ⟨0, fun _ _ _ _ hx => hx.elim⟩
  · intro S T hST hT
    obtain ⟨N, hN⟩ := hT
    exact ⟨N, fun n hn x hx hSx => hN n hn x hx (hST hSx)⟩
  · intro S T hS hT
    obtain ⟨M, hM⟩ := hS
    obtain ⟨N, hN⟩ := hT
    refine ⟨max M N, fun n hn x hx hSTx => ?_⟩
    rcases hSTx with hSx | hTx
    · exact hM n ((le_max_left _ _).trans hn) x hx hSx
    · exact hN n ((le_max_right _ _).trans hn) x hx hTx
  · intro a ha
    have haP : a ∉ P := disjoint_left.mp hKP ha
    obtain ⟨ρ, hρ, hρP⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
      (hP.isOpen_compl.mem_nhds haP)
    have hVs : IsSimplyConnected (ball a ρ) := by
      let : ContractibleSpace (ball a ρ) :=
        (convex_ball a ρ).contractibleSpace ⟨a, mem_ball_self hρ⟩
      exact (inferInstance : SimplyConnectedSpace (ball a ρ))
    have hLV : closedBall a (ρ / 2) ⊆ ball a ρ :=
      closedBall_subset_ball (half_lt_self hρ)
    have havoid : ∀ m : ℕ, 0 < m → (Tantibar c)^[m] 0 ∉ ball a ρ := by
      intro m hm hmb
      exact hρP (ball_subset_closedBall hmb) (hcrit m hm)
    have hzL : z ∉ closedBall a (ρ / 2) := by
      intro hz
      exact hρP (ball_subset_closedBall (hLV hz)) hzP
    refine ⟨closedBall a (ρ / 2),
      mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds a (half_pos hρ)), ?_⟩
    exact return_deriv_expands_over_compact c z b hU hUb isOpen_ball hVs isBounded_ball
      havoid (isCompact_closedBall _ _) hLV hzL hR

end Submission.Obl.parabolic_characteristic_component_attachment
