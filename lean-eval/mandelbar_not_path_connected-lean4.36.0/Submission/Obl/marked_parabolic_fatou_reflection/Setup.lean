import Submission.Port.RealIrreducible
import Submission.Obl.marked_parabolic_fatou_reflection.Germ

open Complex Filter Topology Set Metric Polynomial
open scoped ComplexConjugate
open LeanEval.ComplexAnalysis

namespace Submission.Obl.marked_parabolic_fatou_reflection

open normalized_fatou_coordinates_five

theorem eventually_add_ne_zero (s : ℂ) : ∀ᶠ u in cocompact ℂ, u + s ≠ 0 :=
  (add_const_cocompact s).eventually (isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact

/-- Transport a local commuting involution to the normalized coordinate at infinity. -/
theorem normalized_reflection {a z s e : ℂ} {R1 C : ℝ} {T h : ℂ → ℂ}
    (ha : a ≠ 0) (hh : AnalyticAt ℂ h z) (hhz : h z = conj z) (hd : deriv h z ≠ 0)
    (hF : FatouHyp (fun u => coord a z s (T (uncoord a z s u))) e R1 C)
    (hc : ∀ᶠ w in 𝓝 z, conj (h (T w)) = T (conj (h w)))
    (hi : ∀ᶠ w in 𝓝 z, conj (h (conj (h w))) = w) :
    let G := fun u => coord a z s (T (uncoord a z s u))
    let B := fun u => coord a z s (conj (h (uncoord a z s u)))
    Tendsto (fun u => B u - conj u) (cocompact ℂ) (𝓝 0) ∧
      (∀ᶠ u in cocompact ℂ, B (G u) = G (B u)) ∧
      (∀ᶠ u in cocompact ℂ, B (B u) = u) := by
  dsimp only
  let G := fun u => coord a z s (T (uncoord a z s u))
  let B := fun u => coord a z s (conj (h (uncoord a z s u)))
  obtain ⟨A, b, hA, hB⟩ := reflected_germ_asymptote (s := s) ha hh hhz hd
  have hG := odd_return_asymptote hF
  have hGt : Tendsto G (cocompact ℂ) (cocompact ℂ) := by
    apply cocompact_of_affine_reflection (A := 1) one_ne_zero
    simpa only [one_mul] using hG
  have hBt : Tendsto B (cocompact ℂ) (cocompact ℂ) := cocompact_of_affine_reflection hA hB
  have hTne : ∀ᶠ u in cocompact ℂ, T (uncoord a z s u) ≠ z := by
    filter_upwards [hGt.eventually (eventually_add_ne_zero s)] with u hu he
    apply hu
    simp only [G, coord, he, kap_self, zero_sub, neg_add_cancel]
  have hBne : ∀ᶠ u in cocompact ℂ, conj (h (uncoord a z s u)) ≠ z := by
    filter_upwards [hBt.eventually (eventually_add_ne_zero s)] with u hu he
    apply hu
    simp only [B, coord, he, kap_self, zero_sub, neg_add_cancel]
  have hcomm : ∀ᶠ u in cocompact ℂ, B (G u) = G (B u) := by
    filter_upwards [hTne, hBne, (uncoord_tendsto (s := s) ha).eventually hc] with u hu hv hw
    simp only [B, G, uncoord_coord ha hu, uncoord_coord ha hv, hw]
  have hinv : ∀ᶠ u in cocompact ℂ, B (B u) = u := by
    filter_upwards [hBne, (uncoord_tendsto (s := s) ha).eventually hi, eventually_add_ne_zero s] with u hu hv hw
    simp only [B, uncoord_coord ha hu, hv, coord_uncoord ha hw]
  exact ⟨(reflection_asymptotic_identity hA hG hB hcomm hinv).2.2, hcomm, hinv⟩

/-- The simple parabolic odd return admits a normalized infinity coordinate satisfying
all hypotheses of the accepted Fatou-coordinate construction. -/
theorem exists_normalized_infinity {c z : ℂ}
    (hz : (Tantibar c)^[5] z = z)
    (hd1 : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0) :
    ∃ a s e : ℂ, ∃ R1 C : ℝ, a ≠ 0 ∧
      FatouHyp (fun u => coord a z s ((Tantibar c)^[5] (uncoord a z s u))) e R1 C := by
  obtain ⟨Q, hQ⟩ := exists_Q c
  have hQz : Q.eval z = conj z := by
    simpa only [conj_conj] using congrArg conj ((hQ z).symm.trans hz)
  let a : ℂ := deriv (deriv ((Tantibar c)^[10])) z / 2
  have ha : a ≠ 0 := div_ne_zero hd2 (by norm_num)
  have hlin : Q.derivative.eval z * conj (Q.derivative.eval z) = 1 := by
    rw [← deriv_iterate_ten hQ hQz, hd1]
  have hquad : a = conj (Q.derivative.derivative.eval z / 2) * Q.derivative.eval z ^ 2 +
      conj (Q.derivative.eval z) * (Q.derivative.derivative.eval z / 2) := by
    dsimp only [a]
    rw [deriv_deriv_iterate_ten hQ hQz]
    simp only [map_div₀, map_ofNat]
    ring
  obtain ⟨K, hK, htaylor⟩ := taylor_bound Q z
  rw [hQz] at htaylor
  obtain ⟨R0, C0, hR0, hC0, happrox⟩ := G0_approx hlin hquad ha hK htaylor
  let G0 : ℂ → ℂ := fun u => kap a z (conj (Q.eval (kapInv a z u)))
  have hgdiff : ∀ u : ℂ, R0 < ‖u‖ → DifferentiableAt ℂ (fun v => conj (G0 v)) u := by
    intro u hu
    apply G0_diff ha
    · intro he
      simp only [he, norm_zero] at hu
      linarith
    · exact (happrox u hu.le).1
  have hk := k_re hlin hquad ha
  obtain ⟨R1, C, hR1, hF⟩ := fatouHyp_shift hk hR0 hC0 (fun u hu => (happrox u hu).2) hgdiff
  let k : ℂ := a * conj (Q.derivative.derivative.eval z / 2) / conj a ^ 2
  let e : ℂ := k ^ 2 - a * conj ((taylor z Q).coeff 3) / conj a ^ 3
  refine ⟨a, (k.im / 2 : ℝ) * I, e, R1, C, ha, ?_⟩
  simpa only [coord, uncoord, G0, hQ, k, e] using hF

end Submission.Obl.marked_parabolic_fatou_reflection
