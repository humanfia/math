-- Adapted from this LOT tree, o016, session x0179, commit f1f3ffc00ce9,
-- Submission/Obl/br3_measurable_oscillatory_of_ren_wang/GeneralJets/PlaneFourier.lean. Namespace and imports adapted.
import Submission.Obl.br3_moving_strip_cell_coherence_of_normal_l2.Sampling.PlaneFourier
import Submission.Obl.br3_moving_strip_cell_coherence_of_normal_l2.Sampling.StripWindows

open Set MeasureTheory Finset
open scoped BigOperators ContDiff ComplexConjugate

namespace Submission.Obl.br3_moving_strip_cell_coherence_of_normal_l2.Sampling

theorem exists_uniform_moved_site_comparison (A : ℕ → ℝ) (K R D : ℝ)
    (hK : 0 ≤ K) (M : ℕ → ℝ) :
    ∃ L : ℝ, 0 < L ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ (ζ : ModePlane → ModePlane → ModePlane) (Φ : ℝ → ModePlane → ModePlane → ℝ)
        (lam c ρ : ℝ) (V V₀ X x : ModePlane) (ψ : ModePlane → ℂ),
      ContDiff ℝ ∞ (fun q : ModePlane × ModePlane => ζ q.1 q.2) →
      (∀ j q, ‖iteratedFDeriv ℝ j (fun r : ModePlane × ModePlane => fderiv ℝ (ζ r.1) r.2) q‖ ≤
        A j) →
      (∀ c ∈ Icc (0 : ℝ) 1, ∀ x v, HasGradientAt (Φ c x) (ζ v (x - c • v)) v) →
      0 ≤ lam → c ∈ Icc (0 : ℝ) 1 → 0 < ρ → ρ ≤ 1 → lam * ρ * ‖X - x‖ ≤ K →
      ‖V - V₀‖ ≤ D * ρ → ContDiff ℝ ∞ ψ → (∀ z, ψ z ≠ 0 → ‖z‖ ≤ R) →
      (∀ j z, ‖iteratedFDeriv ℝ j ψ z‖ ≤ M j) →
      ∀ f : ModePlane → ℂ, Measurable f → MemLp f 2 volume →
      ‖∫ v, Complex.exp (Complex.I * ((lam * Φ c X v : ℝ) : ℂ)) *
        ψ (ρ⁻¹ • (v - V₀)) * f v‖ ^ 2 ≤
        C * ∑' n : Fin 2 → ℤ, fourierWeight n * ‖∫ v,
          Complex.exp (Complex.I * ((lam * Φ c x v : ℝ) : ℂ)) *
            planeMode V (L * ρ) n v * f v‖ ^ 2 := by
  obtain ⟨B, hB⟩ := exists_uniform_strip_site_window_bounds A K R D hK M
  obtain ⟨L, hL, E, hE⟩ := exists_uniform_plane_window_pullback (R + D) B
  obtain ⟨C, hC, hcomp⟩ := exists_uniform_physical_mode_comparison E
  refine ⟨L, hL, C, hC, ?_⟩
  intro ζ Φ lam c ρ V V₀ X x ψ hζ hζJ hgrad hlam hc hρ hρ1 hnear hV hψ hψS hψJ f hfm hf
  let u : ModePlane := ρ⁻¹ • (V - V₀)
  have hu : ‖u‖ ≤ D := by
    dsimp only [u]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ.le)]
    calc
      _ ≤ ρ⁻¹ * (D * ρ) := mul_le_mul_of_nonneg_left hV (inv_nonneg.mpr hρ.le)
      _ = D := by field_simp
  let w : ModePlane → ℂ := fun z => Complex.exp (Complex.I *
    (Submission.Obl.br3_restricted_root_packet_bounds.GramDecay.Pair.pairPhase Φ lam c ρ V X x z : ℂ)) * ψ (z + u)
  have hw := hB ζ Φ lam c ρ V X x u ψ hζ hζJ hgrad hlam hc hρ.le hρ1 hnear hu hψ hψS hψJ
  let a : (Fin 2 → ℝ) → ℂ := fun z => conj (w (L • WithLp.toLp 2 z))
  have ha := hE w hw.1 hw.2.1 hw.2.2
  let F : ModePlane → ℂ := fun v => Complex.exp (Complex.I * ((lam * Φ c x v : ℝ) : ℂ)) * f v
  have hFmeas : Measurable F := by
    have hp := Submission.Obl.br3_restricted_root_packet_bounds.GramDecay.Packet.continuous_phase hc hgrad x
    exact ((measurable_const.mul (measurable_const.mul hp.measurable).complex_ofReal).cexp).mul hfm
  have hF : MemLp F 2 volume := hf.congr_norm hFmeas.aestronglyMeasurable <|
    Filter.Eventually.of_forall fun v => by simp only [F, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
  have hb := hcomp V (L * ρ) (mul_pos hL hρ) a ha.1 ha.2.1 ha.2.2 F hFmeas hF
  have hcoords (v : ModePlane) :
      L • WithLp.toLp 2 (boxPlaneCoords V (L * ρ) v) = ρ⁻¹ • (v - V) := by
    dsimp only [boxPlaneCoords]
    rw [← WithLp.toLp_smul, WithLp.toLp_ofLp, smul_smul]
    congr 1
    field_simp <;> rfl
  have hpair (v : ModePlane) : conj (a (boxPlaneCoords V (L * ρ) v)) * F v =
      Complex.exp (Complex.I * ((lam * Φ c X v : ℝ) : ℂ)) * ψ (ρ⁻¹ • (v - V₀)) * f v := by
    dsimp only [a]
    rw [Complex.conj_conj, hcoords]
    have hpoint : V + ρ • (ρ⁻¹ • (v - V)) = v := by
      rw [smul_smul, mul_inv_cancel₀ hρ.ne', one_smul]
      abel
    have hshift : ρ⁻¹ • (v - V) + u = ρ⁻¹ • (v - V₀) := by
      dsimp only [u]
      rw [← smul_add]
      congr 1
      abel
    dsimp only [w, F, Submission.Obl.br3_restricted_root_packet_bounds.GramDecay.Pair.pairPhase]
    rw [hpoint, hshift]
    calc
      _ = (Complex.exp (Complex.I * ((lam * (Φ c X v - Φ c x v) : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((lam * Φ c x v : ℝ) : ℂ))) * ψ (ρ⁻¹ • (v - V₀)) * f v := by ring
      _ = _ := by
        rw [← Complex.exp_add]
        congr 3
        push_cast
        ring
  simp_rw [hpair] at hb
  apply hb.trans_eq
  congr 1
  apply tsum_congr
  intro n
  congr 3
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun v => by dsimp only [F]; ring

end Submission.Obl.br3_moving_strip_cell_coherence_of_normal_l2.Sampling
