import Submission.Obl.br3_asymmetric_energy_small_sum.Iteration
import Submission.Obl.br3_asymmetric_energy_small_sum.Popular
import Submission.Obl.br3_asymmetric_energy_small_sum.Levels
import Submission.Obl.br3_asymmetric_energy_small_sum.Transfer

namespace Submission.Obl.br3_asymmetric_energy_small_sum

open Finset
open scoped Pointwise BigOperators

/-- The proved dyadic lift used by the bounded growth iteration. -/
theorem dyadic_lift : DyadicLift := by
  classical
  intro X B hX hB K hK1 l hl0 hBl hE
  have hK : 0 < K := by linarith
  have hEin : K⁻¹ * X.card * (B.card : ℝ)^2 ≤ (X.addEnergy B : ℝ) := by
    apply (mul_le_mul_iff_left₀ hK).mp
    calc
      _ = (X.card : ℝ)*(B.card : ℝ)^2 := by field_simp
      _ ≤ (X.addEnergy B : ℝ)*K := by nlinarith only [hE]
  obtain ⟨C, P, hCB, hC, hBC, _, hP, hrel, hEC⟩ :=
    hereditary_popular_selection X B hX hB hK hEin
  have hK' : 0 < 32*K^3 := by positivity
  have hEC' : (X.card : ℝ)*(C.card : ℝ)^2 ≤
      (32*K^3)*(X.addEnergy C : ℝ) := by
    have hh := mul_le_mul_of_nonneg_left hEC hK'.le
    simpa only [← mul_assoc, mul_inv_cancel₀ hK'.ne', one_mul] using hh
  have hCl : C.card < 2^l := (card_le_card hCB).trans_lt hBl
  obtain ⟨ρ, S, hS, hSsub, hρ, hrep, hmass, hES⟩ :=
    level_step X C hX hC hK' l hCl hEC'
  have hρr : (0 : ℝ) < ρ := by exact_mod_cast hρ
  let a : ℝ := 64*(l : ℝ)*K^3
  have ha : 0 < a := by dsimp [a]; positivity
  have hmass' : (C.card : ℝ)^2 ≤ a*(ρ : ℝ)*S.card := by
    dsimp [a]
    nlinarith [hmass]
  have hgraph : (ρ : ℝ)*S.card ≤
      (((C.product C).filter (fun p => p.1+p.2 ∈ S)).card : ℝ) := by
    calc
      _ = ∑ _s ∈ S, (ρ : ℝ) := by simp [mul_comm]
      _ ≤ ∑ s ∈ S, (C.addConvolution C s : ℝ) := by
        apply sum_le_sum
        intro s hs
        exact_mod_cast hrep s hs
      _ = _ := by
        exact_mod_cast sum_card_fiberwise_eq_card_filter (C ×ˢ C) S
          (fun p : ℤ × ℤ => p.1+p.2)
  refine ⟨C, P, S, hCB, hC, hS, hBC, hP, hrel, ?_, ?_, ?_, ?_⟩
  · simpa only [Finset.add_def, Finset.product_eq_sprod] using hSsub
  · exact hmass'.trans (by simpa only [a, mul_assoc, Finset.product_eq_sprod] using mul_le_mul_of_nonneg_left hgraph ha.le)
  · nlinarith [hES]
  · intro V hVS hV
    obtain ⟨t, _, U, hUC, hU, hVU, hmem, _⟩ :=
      lift_popular_sum_subset C V hC hV hρr (fun z hz => by exact_mod_cast hrep z (hVS hz))
    refine ⟨U, hUC, hU, t, ?_, ?_⟩
    · intro z hz
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hz
      simpa only [add_comm] using hmem u hu
    · have hcpos : (0 : ℝ) < C.card := by exact_mod_cast hC.card_pos
      apply (mul_le_mul_iff_left₀ hcpos).mp
      calc
        _ = (C.card : ℝ)^2*V.card := by ring
        _ ≤ (a*(ρ : ℝ)*S.card)*V.card := by gcongr
        _ = (a*S.card)*((ρ : ℝ)*V.card) := by ring
        _ ≤ (a*S.card)*((C.card : ℝ)*U.card) := by gcongr
        _ = _ := by dsimp [a]; ring

end Submission.Obl.br3_asymmetric_energy_small_sum
