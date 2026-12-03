/- Adapted from this LOT tree, o083 session x0307, commit 82e536d,
   Submission/Obl/br3_intermediate_packet_decomposition/DecayInterface.lean. Original attributions are retained below. -/
import Submission.Obl.br3_mixed_packet_decay_and_tails.Interface
import Submission.Obl.br3_mixed_packet_decay_and_tails.MixedDecay

open MeasureTheory Set Metric
open scoped ContDiff RealInnerProductSpace

namespace Submission.Obl.br3_mixed_packet_decay_and_tails.DecayInterface

open MixedPhase RescaledPairing

theorem natural_scale_facts {lam s : ℝ} (hlam : 2 ≤ lam)
    (hs : s = lam ^ (-(1 : ℝ) / 2)) : 0 < s ∧ s ≤ 1 ∧ lam * s ^ 2 = 1 := by
  have hlam0 : 0 < lam := by linarith
  have hs0 : 0 < s := by rw [hs]; exact Real.rpow_pos_of_pos hlam0 _
  have hs1 : s ≤ 1 := by
    rw [hs]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  refine ⟨hs0, hs1, ?_⟩
  have hsq : s ^ 2 = lam⁻¹ := by
    rw [hs, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hlam0.le]
    norm_num [Real.rpow_neg_one]
  rw [hsq, mul_inv_cancel₀ hlam0.ne']

theorem test_modAtom_eq_entry (Φ : ℝ → E2 → E2 → ℝ) (lam c s rho : ℝ)
    (W Y V X ξ : E2) (ψ w : E2 → ℂ) :
    test Φ lam c rho W Y ψ (modAtom Φ lam s V X ξ w) =
      entry Φ lam (1 / 2) c s rho V X W Y ξ w ψ := by
  unfold test
  have hfun : (fun v => Complex.exp (Complex.I * ((lam * Φ c Y v : ℝ) : ℂ)) *
      ψ (rho⁻¹ • (v - W)) * modAtom Φ lam s V X ξ w v) =
      fun v => ((s⁻¹ : ℝ) : ℂ) * integrand Φ lam (1 / 2) c s rho V X W Y ξ w ψ v := by
    funext v
    unfold modAtom integrand
    ring
  rw [hfun, integral_const_mul]
  unfold entry
  push_cast
  ring

theorem entry_zero_of_velocity_far (Φ : ℝ → E2 → E2 → ℝ) (lam cr c : ℝ)
    {s rho R r₀ : ℝ} (hs : 0 < s) (hrho : 0 < rho)
    (V X W Y ξ : E2) (η ψ : E2 → ℂ)
    (hη : ∀ z, η z ≠ 0 → ‖z‖ ≤ r₀) (hψ : ∀ z, ψ z ≠ 0 → ‖z‖ ≤ R)
    (hfar : r₀ * s + R * rho < ‖V - W‖) :
    entry Φ lam cr c s rho V X W Y ξ η ψ = 0 := by
  have hzero : ∀ v, integrand Φ lam cr c s rho V X W Y ξ η ψ v = 0 := by
    intro v
    by_cases hηv : η (s⁻¹ • (v - V)) = 0
    · simp [integrand, hηv]
    by_cases hψv : ψ (rho⁻¹ • (v - W)) = 0
    · simp [integrand, hψv]
    have hη' := hη _ hηv
    have hψ' := hψ _ hψv
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le), inv_mul_le_iff₀ hs] at hη'
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hrho.le), inv_mul_le_iff₀ hrho] at hψ'
    have ht : ‖V - W‖ ≤ ‖v - V‖ + ‖v - W‖ := by
      calc
        _ = ‖(V - v) + (v - W)‖ := by congr 1; abel
        _ ≤ ‖V - v‖ + ‖v - W‖ := norm_add_le _ _
        _ = _ := by rw [norm_sub_rev V v]
    exfalso
    nlinarith
  simp [entry, hzero]

theorem modAtom_zero (Φ : ℝ → E2 → E2 → ℝ) (lam s : ℝ)
    (V X : E2) (η : E2 → ℂ) : modAtom Φ lam s V X 0 η = atom Φ lam s V X η := by
  funext v
  simp [modAtom, atom]

theorem test_atom_eq_entry (Φ : ℝ → E2 → E2 → ℝ) (lam c s rho : ℝ)
    (W Y V X : E2) (ψ η : E2 → ℂ) :
    test Φ lam c rho W Y ψ (atom Φ lam s V X η) =
      entry Φ lam (1 / 2) c s rho V X W Y 0 η ψ := by
  have h := test_modAtom_eq_entry Φ lam c s rho W Y V X 0 ψ η
  simpa only [modAtom_zero] using h

/-- The mixed-decay interface used by the finite frame construction. -/
theorem mixed_decay : MixedDecay := by
  intro a₀ A R D r₀ M B m ha₀ hA hR
  let S := |D| + 2 * R + |r₀|
  have hS : 0 ≤ S := by dsimp [S]; positivity
  obtain ⟨C, hC0, hC⟩ := MixedDecay.exists_modulated_entry_decay R S |r₀|
    (by linarith) hS (abs_nonneg _) (fun k => A ^ (k + 1) * (k.factorial : ℝ) ^ 3) B M m
  refine ⟨C, hC0, ?_⟩
  intro lam hlam a₁ σ ζ Φ hσ hPhase s hs c rho hc hsrho hrho1 W Y V X ξ ψ w
    hW hY hX hψ hw
  obtain ⟨hΦ, hζ, hsym, hell, hgev, hgrad⟩ := hPhase
  obtain ⟨hs0, hs1, hscale⟩ := natural_scale_facts hlam hs
  have hrho0 : 0 < rho := hs0.trans_le hsrho
  have hw' : ∀ z, w z ≠ 0 → ‖z‖ ≤ |r₀| := fun z hz =>
    (hw.2.1 z hz).trans (le_abs_self _)
  rw [test_modAtom_eq_entry]
  by_cases hV : ‖V‖ ≤ S
  · have hX' : ‖X‖ ≤ S := by
      apply hX.trans
      dsimp [S]
      linarith [le_abs_self D, abs_nonneg r₀]
    exact hC ζ Φ hζ hgev hgrad (1 / 2) (by constructor <;> norm_num) c hc
      lam s rho (by linarith) hs0 hs1 hscale hsrho V X W Y ξ w ψ
      hV hX' hY hw.1 hψ.1 hw' hw.2.2 hψ.2.2
  · have hfar : |r₀| * s + R * rho < ‖V - W‖ := by
      have ht : ‖V‖ ≤ ‖V - W‖ + ‖W‖ := by
        calc
          _ = ‖(V - W) + W‖ := by rw [sub_add_cancel]
          _ ≤ _ := norm_add_le _ _
      have hrad : |r₀| * s ≤ |r₀| := mul_le_of_le_one_right (abs_nonneg _) hs1
      have hrad' : R * rho ≤ R := mul_le_of_le_one_right (by linarith) hrho1
      dsimp [S] at hV
      linarith [abs_nonneg D]
    rw [entry_zero_of_velocity_far Φ lam (1 / 2) c hs0 hrho0 V X W Y ξ w ψ
      hw' hψ.2.1 hfar, norm_zero]
    positivity

end Submission.Obl.br3_mixed_packet_decay_and_tails.DecayInterface
