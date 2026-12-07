import Submission.Obl.k4_contact_affine_residual_candidate_transfer.NormalizedCaps

namespace Submission.Obl.k4_contact_affine_residual_candidate_transfer

open Set MeasureTheory Filter MvPolynomial Matrix
open Submission.Lib.K4ContactNormalization (affineBase)
open Submission.Lib.K4AffineMeshCaps (baseMesh)
open Submission.Obl.k4_critical_switching_state_preparation

noncomputable section

/-- A fine affine fit gives base caps with the fine scalar factor still
present. In a child box this factor cancels its mass floor before slope
calibration. The original velocity numerator is preserved as well. -/
theorem normalized_affine_predictor_base_caps {α : Type} [MeasurableSpace α]
    (D : Data α) (p : Parameters D) (h1 : D.Basic) (h2 : D.Caps)
    {B A R s₀ : ℝ} (hB : 0 ≤ B) (hA : 0 ≤ A) (hR : 1 < R) (hs₀ : 0 ≤ s₀) :
    ∀ᶠ k in atTop, ∀ (τ : Measure (α × ℝ)), τ ≤ D.μ k →
      ENNReal.ofReal (D.N k ^ (-B)) ≤ τ univ → ∀ L : Fin 4 → ℝ,
      ∀ (M : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ), M.det ≠ 0 →
      (∀ i, ∑ j, |M i j| ≤ D.N k ^ A) →
      ∀ W J : ℝ, 0 < W → 0 ≤ J → |M.det|⁻¹ * D.N k ^ (-D.d * s₀) ≤ J * W →
      ∀ r s v : ℝ, R⁻¹ ≤ r → r ≤ R → 0 ≤ s → s ≤ R → R⁻¹ ≤ v → v ≤ R →
      ∀ H : ℝ, 0 ≤ H → H * D.N k ^ (-(s₀ + s)) ≤ 1 / 4 →
      (∀ᵐ x ∂τ, |eval (D.x k x.1 x.2) (affineBase L) - (D.x k x.1 x.2) 3| ≤
        H * D.N k ^ (-(s₀ + s))) →
      let code := fun x : α × ℝ => baseMesh (D.N k ^ (-r))
        (Submission.Lib.K4AffineMeshCaps.affineBase M b (D.x k x.1 x.2 ∘ Fin.castSucc))
      let C := (2 * H + 5) *
        (27 * (6 * D.K k + 5) * D.K k * J * D.N k ^ (-3 * r - D.d * s))
      (∀ q : Fin 3 → ℤ, (ENNReal.ofReal W⁻¹ • τ) {x | code x = q} ≤ ENNReal.ofReal C) ∧
      (∀ (q : Fin 3 → ℤ) (v₀ : ℤ),
        (ENNReal.ofReal W⁻¹ • τ) {x | code x = q ∧ ⌊D.b k x.1 3 / D.N k ^ (-v)⌋ = v₀} ≤
          ENNReal.ofReal C * D.π k {w : ℝ | ⌊w / D.N k ^ (-v)⌋ = v₀}) := by
  filter_upwards [normalized_affine_residual_mesh_caps D p h1 h2 hB hA hR hs₀] with k hk
  intro τ hτ hmass L M b hM hsize W J hW hJ href r s v hrl hru hs hsu hvl hvu H hH hsmall hfit
  dsimp only
  have hN : 0 < D.N k := lt_of_lt_of_le (by norm_num) (p.scale k)
  let σ := ENNReal.ofReal W⁻¹ • τ
  let a := D.N k ^ (-(s₀ + s))
  have ha : 0 < a := Real.rpow_pos_of_pos hN _
  let code := fun x : α × ℝ => baseMesh (D.N k ^ (-r))
    (Submission.Lib.K4AffineMeshCaps.affineBase M b (D.x k x.1 x.2 ∘ Fin.castSucc))
  let scalar := fun x : α × ℝ =>
    ((D.x k x.1 x.2) 3 - eval (D.x k x.1 x.2) (affineBase L)) / a
  let vel := fun x : α × ℝ => ⌊D.b k x.1 3 / D.N k ^ (-v)⌋
  let C₀ := 27 * (6 * D.K k + 5) * D.K k * J * D.N k ^ (-3 * r - D.d * s)
  have hquarter : ∀ᵐ x ∂τ,
      |eval (D.x k x.1 x.2) (affineBase L) - (D.x k x.1 x.2) 3| ≤ 1 / 4 :=
    hfit.mono (fun _ hx => hx.trans hsmall)
  have hcap :
      (∀ (q : Fin 3 → ℤ) (j : ℤ), σ {x | code x = q ∧ ⌊scalar x⌋ = j} ≤ ENNReal.ofReal C₀) ∧
      (∀ (q : Fin 3 → ℤ) (j v₀ : ℤ),
        σ {x | code x = q ∧ ⌊scalar x⌋ = j ∧ vel x = v₀} ≤
          ENNReal.ofReal C₀ * D.π k {w : ℝ | ⌊w / D.N k ^ (-v)⌋ = v₀}) :=
    hk τ hτ hmass L hquarter M b hM hsize W J hW hJ href r s v hrl hru hs hsu hvl hvu
  have hbound : ∀ᵐ x ∂σ, |scalar x| ≤ H := by
    filter_upwards [Measure.ae_smul_measure hfit (ENNReal.ofReal W⁻¹)] with x hx
    change |((D.x k x.1 x.2) 3 - eval (D.x k x.1 x.2) (affineBase L)) / a| ≤ H
    rw [abs_div, abs_of_pos ha, div_le_iff₀ ha]
    simpa only [abs_sub_comm] using hx
  have hcoef : 0 ≤ 2 * H + 5 := by linarith
  constructor
  · intro q
    have hh := original_base_cap_from_native_unit_bins σ code scalar hH (ENNReal.ofReal C₀)
      hcap.1 hbound q
    rw [← ENNReal.ofReal_mul hcoef] at hh
    exact hh
  · intro q v₀
    let Γ := D.π k {w : ℝ | ⌊w / D.N k ^ (-v)⌋ = v₀}
    have htag (j : ℤ) : σ {x | (code x, vel x) = (q, v₀) ∧ ⌊scalar x⌋ = j} ≤
        ENNReal.ofReal C₀ * Γ := by
      apply (measure_mono (show {x | (code x, vel x) = (q, v₀) ∧ ⌊scalar x⌋ = j} ⊆
        {x | code x = q ∧ ⌊scalar x⌋ = j ∧ vel x = v₀} from ?_)).trans (hcap.2 q j v₀)
      intro x hx
      exact ⟨congrArg Prod.fst hx.1, hx.2, congrArg Prod.snd hx.1⟩
    have hh := original_event_interval_cap σ (fun x => (code x, vel x)) scalar (q, v₀)
      (a := 1) (L := H) (by norm_num) hH (ENNReal.ofReal C₀ * Γ)
      (fun j => by simpa only [div_one] using htag j)
      {x | code x = q ∧ vel x = v₀} 0 (by
        filter_upwards [hbound] with x hx
        intro hxE
        exact ⟨Prod.ext hxE.1 hxE.2, by simpa only [sub_zero, mul_one] using hx⟩)
    rw [← mul_assoc, ← ENNReal.ofReal_mul hcoef] at hh
    exact hh

end

end Submission.Obl.k4_contact_affine_residual_candidate_transfer
