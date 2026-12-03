/- Adapted from this LOT tree, o068, session x0258, commit 7c29a9b,
   Submission/Obl/br3_reference_modulation_exterior_square_tail/MixedGradient.lean. -/
import Submission.Obl.br3_restricted_root_packet_bounds.PhaseDerivatives
import Submission.Obl.br3_restricted_root_packet_bounds.GramDecay.GramPhase
import Submission.Obl.br3_reference_modulation_exterior_square_tail.ParameterIntegral

/-!
# The endpoint gradient relative to the reference phase

The uncontrolled field ζ(v,0) cancels. A compact parameter integral of the
spatial derivative bounds every velocity derivative on a fixed ball, even
when the endpoint and reference times differ.
-/

namespace Submission.Obl.br3_reference_modulation_exterior_square_tail.MixedGradient

open MeasureTheory Set Finset
open scoped ContDiff BigOperators

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 800000

abbrev E2 := EuclideanSpace ℝ (Fin 2)

open Submission.Obl.br3_restricted_root_packet_bounds
open GramDecay.GramPhase

noncomputable def field (ζ : E2 → E2 → E2) (c : ℝ) (Y v : E2) : E2 :=
  ζ v (Y - c • v) - ζ v (-(1 / 2 : ℝ) • v)

noncomputable def bridge (c : ℝ) (Y : E2) (q : E2 × ℝ) : E2 × E2 :=
  (q.1, q.2 • Y - (1 / 2 + q.2 * (c - 1 / 2)) • q.1)

noncomputable def displacement (c : ℝ) (Y v : E2) : E2 := Y + (1 / 2 - c) • v

noncomputable def integrand (ζ : E2 → E2 → E2) (c : ℝ) (Y : E2)
    (q : E2 × ℝ) : E2 := pDeriv ζ (bridge c Y q) (displacement c Y q.1)

theorem contDiff_field {ζ : E2 → E2 → E2}
    (hζ : ContDiff ℝ ∞ (Function.uncurry ζ)) (c : ℝ) (Y : E2) :
    ContDiff ℝ ∞ (field ζ c Y) := by
  unfold field
  exact (hζ.comp (contDiff_id.prodMk (contDiff_const.sub (contDiff_id.const_smul c)))).sub
    (hζ.comp (contDiff_id.prodMk (contDiff_id.const_smul (-(1 / 2 : ℝ)))))

theorem contDiff_integrand {ζ : E2 → E2 → E2}
    (hζ : ContDiff ℝ ∞ (Function.uncurry ζ)) (c : ℝ) (Y : E2) :
    ContDiff ℝ ∞ (integrand ζ c Y) := by
  unfold integrand bridge displacement
  have hp : ContDiff ℝ ∞ (fun q : E2 × ℝ =>
      (q.1, q.2 • Y - (1 / 2 + q.2 * (c - 1 / 2)) • q.1)) :=
    contDiff_fst.prodMk ((contDiff_snd.smul contDiff_const).sub
      ((contDiff_const.add (contDiff_snd.mul contDiff_const)).smul contDiff_fst))
  exact ((contDiff_pDeriv hζ).comp hp).clm_apply
    (contDiff_const.add (contDiff_fst.const_smul (1 / 2 - c)))

theorem field_eq_integral {ζ : E2 → E2 → E2}
    (hζ : ContDiff ℝ ∞ (Function.uncurry ζ)) (c : ℝ) (Y v : E2) :
    field ζ c Y v = ∫ t in (0 : ℝ)..1, integrand ζ c Y (v, t) := by
  have h := zeta_sub_eq_integral_spatialDerivative ζ hζ v
    (Y - c • v) (-(1 / 2 : ℝ) • v)
  change _ = _ at h
  rw [field, h]
  apply intervalIntegral.integral_congr
  intro t _
  have hw : Y - c • v - (-(1 / 2 : ℝ) • v) = displacement c Y v := by
    dsimp [displacement]
    module
  rw [hw]
  have hp : -(1 / 2 : ℝ) • v + t • displacement c Y v =
      t • Y - (1 / 2 + t * (c - 1 / 2)) • v := by
    dsimp [displacement]
    module
  change fderiv ℝ (ζ v) _ (displacement c Y v) = fderiv ℝ (ζ v) _ (displacement c Y v)
  rw [hp]
  rfl

/-- Every derivative of an affine displacement is bounded on a fixed ball. -/
theorem norm_displacement_jet {c R T : ℝ} (hc : c ∈ Icc (0 : ℝ) 1)
    (hR : 0 ≤ R) (hT : 0 ≤ T) {Y v : E2} (hY : ‖Y‖ ≤ R) (hv : ‖v‖ ≤ T) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (displacement c Y) v‖ ≤ R + T + 1 := by
  have ha : |1 / 2 - c| ≤ 1 := abs_le.mpr ⟨by linarith [hc.2], by linarith [hc.1]⟩
  cases n with
  | zero =>
    rw [norm_iteratedFDeriv_zero]
    calc
      _ ≤ ‖Y‖ + ‖(1 / 2 - c) • v‖ := norm_add_le _ _
      _ ≤ R + T := by
        rw [norm_smul, Real.norm_eq_abs]
        nlinarith [norm_nonneg v]
      _ ≤ _ := by linarith
  | succ n =>
    have hd : fderiv ℝ (displacement c Y) =
        fun _ => (1 / 2 - c) • ContinuousLinearMap.id ℝ E2 := by
      funext w
      exact (((hasFDerivAt_id w).const_smul (1 / 2 - c)).const_add Y).fderiv
    rw [← norm_iteratedFDeriv_fderiv, hd]
    cases n with
    | zero =>
      rw [norm_iteratedFDeriv_zero]
      calc
        _ ≤ |1 / 2 - c| * 1 := by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_id_le) (abs_nonneg _)
        _ ≤ _ := by linarith
    | succ n => simp [iteratedFDeriv_succ_const, hR, hT, add_nonneg]

/-- The spatial bridge remains an affine contraction at each parameter. -/
theorem norm_bridge_jet {ζ : E2 → E2 → E2}
    (hζ : ContDiff ℝ ∞ (Function.uncurry ζ)) {B : ℕ → ℝ}
    (hB : ∀ n q, ‖iteratedFDeriv ℝ n (pDeriv ζ) q‖ ≤ B n)
    {c t : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (Y v : E2) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun w => pDeriv ζ (bridge c Y (w, t))) v‖ ≤ B n := by
  have ha : (1 / 2 + t * (c - 1 / 2)) ∈ Icc (0 : ℝ) 1 := by
    constructor <;> nlinarith [hc.1, hc.2, ht.1, ht.2,
      mul_nonneg ht.1 hc.1, mul_nonneg ht.1 (sub_nonneg.mpr hc.2)]
  have heq : (fun w => pDeriv ζ (bridge c Y (w, t))) =
      fun w => pDeriv ζ ((0, t • Y) + pathLin (1 / 2 + t * (c - 1 / 2)) 1 w) := by
    funext w
    congr 1
    simp [bridge, pathLin]
    module
  rw [heq]
  exact norm_iteratedFDeriv_comp_affine_le (pDeriv ζ) (contDiff_pDeriv hζ) _
    (by simpa using norm_pathLin_le ha (by norm_num : (0 : ℝ) ≤ 1)) _ B hB n v

/-- Mixed-time gradient differences have uniform jets on a fixed ball. -/
theorem norm_field_jet {ζ : E2 → E2 → E2}
    (hζ : ContDiff ℝ ∞ (Function.uncurry ζ)) {B : ℕ → ℝ}
    (hB : ∀ n q, ‖iteratedFDeriv ℝ n (pDeriv ζ) q‖ ≤ B n)
    {c R T : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) (hR : 0 ≤ R) (hT : 0 ≤ T)
    {Y v : E2} (hY : ‖Y‖ ≤ R) (hv : ‖v‖ ≤ T) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (field ζ c Y) v‖ ≤
      ∑ i ∈ range (n + 1), (n.choose i : ℝ) * B i * (R + T + 1) := by
  have heq : field ζ c Y = fun v => ∫ t in (0 : ℝ)..1, integrand ζ c Y (v, t) :=
    funext (field_eq_integral hζ c Y)
  rw [heq]
  apply norm_iteratedFDeriv_intervalIntegral_le_at n _ (contDiff_integrand hζ c Y) v
  intro t ht
  have hm : ContDiff ℝ ∞ (fun w => pDeriv ζ (bridge c Y (w, t))) := by
    change ContDiff ℝ ∞ (fun w : E2 => pDeriv ζ
      (w, t • Y - (1 / 2 + t * (c - 1 / 2)) • w))
    exact (contDiff_pDeriv hζ).comp
      (contDiff_id.prodMk (contDiff_const.sub (contDiff_id.const_smul _)))
  have hw : ContDiff ℝ ∞ (displacement c Y) := contDiff_const.add (contDiff_id.const_smul _)
  have hb0 (i : ℕ) : 0 ≤ B i := (norm_nonneg _).trans (hB i 0)
  have hb := norm_iteratedFDeriv_clm_apply hm hw v (n := n) (by simp)
  apply hb.trans
  apply sum_le_sum
  intro i _
  exact mul_le_mul
    (mul_le_mul_of_nonneg_left (norm_bridge_jet hζ hB hc ht Y v i) (by positivity))
    (norm_displacement_jet hc hR hT hY hv (n - i)) (norm_nonneg _)
    (mul_nonneg (by positivity) (hb0 i))

/-- Affine rescaling supplies one scale factor for every derivative.
Only the derivative at the image point needs to be bounded. -/
theorem norm_comp_rescaling {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (F : E2 → G) (hF : ContDiff ℝ ∞ F) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (V z : E2) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun w => F (V + ρ • w)) z‖ ≤
      ‖iteratedFDeriv ℝ n F (V + ρ • z)‖ * ρ ^ n := by
  let L : E2 →L[ℝ] E2 := ρ • ContinuousLinearMap.id ℝ E2
  have hL : ‖L‖ ≤ ρ := by
    dsimp [L]
    rw [norm_smul, Real.norm_of_nonneg hρ]
    calc
      _ ≤ ρ * 1 := mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le hρ
      _ = _ := mul_one _
  have ht : ContDiff ℝ ∞ (fun q : E2 => F (V + q)) := hF.comp (contDiff_const.add contDiff_id)
  have heq : (fun w => F (V + ρ • w)) = (fun q => F (V + q)) ∘ L := rfl
  rw [heq, L.iteratedFDeriv_comp_right ht z (by simp)]
  calc
    _ ≤ ‖iteratedFDeriv ℝ n (fun q => F (V + q)) (L z)‖ * ∏ _ : Fin n, ‖L‖ :=
      ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ ≤ ‖iteratedFDeriv ℝ n (fun q => F (V + q)) (L z)‖ * ρ ^ n := by
      simp only [prod_const, card_univ, Fintype.card_fin]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hL n) (norm_nonneg _)
    _ = _ := by rw [iteratedFDeriv_comp_add_left]; rfl

end Submission.Obl.br3_reference_modulation_exterior_square_tail.MixedGradient
