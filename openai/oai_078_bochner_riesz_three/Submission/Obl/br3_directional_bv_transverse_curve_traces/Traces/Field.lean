import Submission.Obl.br3_directional_bv_transverse_curve_traces.Traces.Transfer
import Submission.Obl.br3_directional_bv_transverse_curve_traces.Traces.Cover
import Submission.Obl.br3_directional_bv_transverse_curve_traces.Traces.Patch
import Submission.Obl.br3_directional_bv_transverse_curve_traces.Traces.Parallelogram

/-!
# One-sided traces of characteristic-BV fields along a Lipschitz curve

Written by session x0380 (o104 branch x0380) for o126.
-/

noncomputable section

namespace Submission.Obl.br3_directional_bv_transverse_curve_traces.Traces

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal

/-- In characteristic coordinates, the parallelogram deviation of the straightened field is the
side deviation of `f`. -/
private theorem field_paraDev_char {f F : ℝ × ℝ → ℝ} {c : ℝ}
    (hF : ∀ p, F p = f (p.1 - c * p.2, p.2)) (b₀ u₀ d σ T : ℝ) :
    paraDev F (b₀ + c * u₀) u₀ (d + c) 1 σ 0 T = sideDev f b₀ u₀ (-d) σ T := by
  funext r
  unfold paraDev sideDev
  congr 1
  apply intervalIntegral.integral_congr
  intro η _
  apply intervalIntegral.integral_congr
  intro ξ _
  simp only [hF]
  congr 4 <;> ring

/-- In swapped coordinates, the parallelogram deviation of the swapped field is the side
deviation of `f`. -/
private theorem field_paraDev_horiz {f F : ℝ × ℝ → ℝ} (hF : ∀ p, F p = f (p.2, p.1))
    (b₀ u₀ d σ T : ℝ) :
    paraDev F u₀ b₀ 1 d 0 σ T = sideDev f b₀ u₀ (-d) σ T := by
  funext r
  unfold paraDev sideDev
  congr 1
  apply intervalIntegral.integral_congr
  intro η _
  apply intervalIntegral.integral_congr
  intro ξ _
  simp only [hF]
  congr 4 <;> ring

/-- Fields of bounded variation along `(-c, 1)` have both one-sided traces at almost every
curve point where the curve is transverse to `(-c, 1)`. -/
theorem ae_sideTraces_char {f : ℝ × ℝ → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ q, |f q| ≤ C)
    {c : ℝ}
    (hBV : ∀ Q : Set (ℝ × ℝ), IsCompact Q → Q ⊆ {q | q.2 ∈ Ioo (0:ℝ) 1} → ∃ M : ℝ,
      ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ 1 φ → tsupport φ ⊆ Q → (∀ q, |φ q| ≤ 1) →
        |∫ q, f q * (fderiv ℝ φ q) (-c, 1)| ≤ M)
    {b : ℝ → ℝ} {K : ℝ≥0} (hb : LipschitzWith K b) :
    ∀ᵐ u₀ ∂(volume.restrict (Ioo (0:ℝ) 1)), DifferentiableAt ℝ b u₀ → c ≠ -deriv b u₀ →
      ∃ y₁ y₂, HasSideTrace f (b u₀) u₀ (-deriv b u₀) (-1) y₁ ∧
        HasSideTrace f (b u₀) u₀ (-deriv b u₀) 1 y₂ := by
  set F : ℝ × ℝ → ℝ := fun p => f (p.1 - c * p.2, p.2)
  have hFm : Measurable F := hf.comp (by fun_prop)
  have hFC : ∀ p, |F p| ≤ C := fun p => hC _
  set Ω : Set (ℝ × ℝ) := {p | p.2 ∈ Ioo (0:ℝ) 1}
  have hΩ : IsOpen Ω := isOpen_Ioo.preimage continuous_snd
  have hRect : ∀ t₁ t₂ τ₁ τ₂ : ℝ, t₁ < t₂ → τ₁ < τ₂ → Icc t₁ t₂ ×ˢ Icc τ₁ τ₂ ⊆ Ω →
      ∃ M, RectBound F t₁ t₂ τ₁ τ₂ M := by
    intro t₁ t₂ τ₁ τ₂ ht hτ hsub
    have h1 : (t₁, τ₁) ∈ Ω := hsub ⟨⟨le_rfl, ht.le⟩, ⟨le_rfl, hτ.le⟩⟩
    have h2 : (t₁, τ₂) ∈ Ω := hsub ⟨⟨le_rfl, ht.le⟩, ⟨hτ.le, le_rfl⟩⟩
    exact rectBound_char hf hC hBV h1.1 h2.2
  set Q : (ℝ → ℝ) → ℝ → Prop := fun H t => (t, H t) ∈ Ω → ∃ T₁ T₂,
      Tendsto (cylDevUp F H t T₁) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (cylDevDown F H t T₂) (𝓝[>] 0) (𝓝 0)
  have hQ : ∀ H : ℝ → ℝ, (∃ K' : ℝ≥0, LipschitzWith K' H) → ∀ᵐ t, Q H t := by
    rintro H ⟨K', hK'⟩
    exact ae_cylinder_traces_of_open hFm hFC hΩ hRect hK'.continuous
  have hg : LipschitzWith (K + ‖c‖₊) (fun u => b u + c * u) := hb.add (lipschitzWith_smul c)
  have hloc := ae_exists_local_inverse hg Q hQ
  filter_upwards [ae_restrict_of_ae hloc, ae_restrict_mem measurableSet_Ioo]
    with u₀ hu₀ hmem hd hc
  have hgd : HasDerivAt (fun u => b u + c * u) (deriv b u₀ + c) u₀ :=
    (hd.hasDerivAt.add ((hasDerivAt_id' u₀).const_mul c)).congr_deriv (by ring)
  have hne : deriv b u₀ + c ≠ 0 := by
    intro h
    apply hc
    linarith
  rw [hgd.deriv] at hu₀
  obtain ⟨H, ⟨KH, hHlip⟩, hHu, hHd, hHQ⟩ := hu₀ hgd.differentiableAt hne
  have hHm : Measurable H := hHlip.continuous.measurable
  have hmemΩ : (b u₀ + c * u₀, H (b u₀ + c * u₀)) ∈ Ω := by
    rw [hHu]
    exact hmem
  obtain ⟨T₁, T₂, hup, hdown⟩ := hHQ hmemΩ
  have ha₂ : (1:ℝ) = (deriv b u₀ + c)⁻¹ * (deriv b u₀ + c) := (inv_mul_cancel₀ hne).symm
  have key : ∀ σ T, Tendsto (paraDev F (b u₀ + c * u₀) (H (b u₀ + c * u₀)) (deriv b u₀ + c) 1
      σ 0 T) (𝓝[>] 0) (𝓝 0) → HasSideTrace f (b u₀) u₀ (-deriv b u₀) σ T := by
    intro σ T h
    rw [hHu, field_paraDev_char (fun p => rfl)] at h
    exact h
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · have hl : (deriv b u₀ + c)⁻¹ < 0 := inv_lt_zero.2 hneg
    refine ⟨T₂, T₁, key _ _ ?_, key _ _ ?_⟩
    · exact para_of_cylDown hFm hFC hHm hHd hne ha₂ (by linarith) hdown
    · exact para_of_cylUp hFm hFC hHm hHd hne ha₂ (by linarith) hup
  · have hl : 0 < (deriv b u₀ + c)⁻¹ := inv_pos.2 hpos
    refine ⟨T₁, T₂, key _ _ ?_, key _ _ ?_⟩
    · exact para_of_cylUp hFm hFC hHm hHd hne ha₂ (by linarith) hup
    · exact para_of_cylDown hFm hFC hHm hHd hne ha₂ (by linarith) hdown

/-- Fields of bounded variation along `(1, 0)` have both one-sided traces at almost every
curve point. -/
theorem ae_sideTraces_horiz {f : ℝ × ℝ → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ q, |f q| ≤ C)
    (hBV : ∀ Q : Set (ℝ × ℝ), IsCompact Q → Q ⊆ {q | q.2 ∈ Ioo (0:ℝ) 1} → ∃ M : ℝ,
      ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ 1 φ → tsupport φ ⊆ Q → (∀ q, |φ q| ≤ 1) →
        |∫ q, f q * (fderiv ℝ φ q) (1, 0)| ≤ M)
    {b : ℝ → ℝ} {K : ℝ≥0} (hb : LipschitzWith K b) :
    ∀ᵐ u₀ ∂(volume.restrict (Ioo (0:ℝ) 1)), DifferentiableAt ℝ b u₀ →
      ∃ y₁ y₂, HasSideTrace f (b u₀) u₀ (-deriv b u₀) (-1) y₁ ∧
        HasSideTrace f (b u₀) u₀ (-deriv b u₀) 1 y₂ := by
  set F : ℝ × ℝ → ℝ := fun p => f (p.2, p.1)
  have hFm : Measurable F := hf.comp (by fun_prop)
  have hFC : ∀ p, |F p| ≤ C := fun p => hC _
  set Ω : Set (ℝ × ℝ) := {p | p.1 ∈ Ioo (0:ℝ) 1}
  have hΩ : IsOpen Ω := isOpen_Ioo.preimage continuous_fst
  have hRect : ∀ t₁ t₂ τ₁ τ₂ : ℝ, t₁ < t₂ → τ₁ < τ₂ → Icc t₁ t₂ ×ˢ Icc τ₁ τ₂ ⊆ Ω →
      ∃ M, RectBound F t₁ t₂ τ₁ τ₂ M := by
    intro t₁ t₂ τ₁ τ₂ ht hτ hsub
    have h1 : (t₁, τ₁) ∈ Ω := hsub ⟨⟨le_rfl, ht.le⟩, ⟨le_rfl, hτ.le⟩⟩
    have h2 : (t₂, τ₁) ∈ Ω := hsub ⟨⟨ht.le, le_rfl⟩, ⟨le_rfl, hτ.le⟩⟩
    exact rectBound_horiz hf hC hBV h1.1 h2.2
  have hcyl := ae_cylinder_traces_of_open hFm hFC hΩ hRect hb.continuous
  filter_upwards [ae_restrict_of_ae hcyl, ae_restrict_mem measurableSet_Ioo] with u₀ hu₀ hmem hd
  obtain ⟨T₁, T₂, hup, hdown⟩ := hu₀ hmem
  have hbm : Measurable b := hb.continuous.measurable
  have hbd : HasDerivAt b (deriv b u₀) u₀ := hd.hasDerivAt
  have ha₂ : deriv b u₀ = deriv b u₀ * 1 := (mul_one _).symm
  have key : ∀ σ T, Tendsto (paraDev F u₀ (b u₀) 1 (deriv b u₀) 0 σ T) (𝓝[>] 0) (𝓝 0) →
      HasSideTrace f (b u₀) u₀ (-deriv b u₀) σ T := by
    intro σ T h
    rw [field_paraDev_horiz (fun p => rfl)] at h
    exact h
  refine ⟨T₂, T₁, key _ _ ?_, key _ _ ?_⟩
  · exact para_of_cylDown hFm hFC hbm hbd one_ne_zero ha₂ (b₁ := 0) (b₂ := -1)
      (by linarith) hdown
  · exact para_of_cylUp hFm hFC hbm hbd one_ne_zero ha₂ (b₁ := 0) (b₂ := 1)
      (by linarith) hup

end Submission.Obl.br3_directional_bv_transverse_curve_traces.Traces
