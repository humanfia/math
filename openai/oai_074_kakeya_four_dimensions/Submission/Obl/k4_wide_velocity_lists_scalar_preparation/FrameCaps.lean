import Submission.Obl.k4_wide_velocity_lists_scalar_preparation.FrameData
import Submission.Obl.k4_wide_velocity_lists_scalar_preparation.ScalarCaps
import Submission.Obl.k4_wide_velocity_lists_scalar_preparation.NativeCaps
import Submission.Obl.k4_wide_velocity_lists_scalar_preparation.OriginalSupport
import Submission.Obl.k4_wide_velocity_lists_scalar_preparation.Parents

set_option maxHeartbeats 1000000

namespace Submission.Obl.k4_wide_velocity_lists_scalar_preparation

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace Data.ListFrame

variable {α : Type} [MeasurableSpace α] {cfg : Data α} {k : ℕ} {r v m ε : ℝ}
    (f : ListFrame cfg k r v m ε)

/-- The original full parent reference dominates a strictly positive explicit
weight. This weight, rather than any retained entry mass, pays for the caps. -/
theorem explicit_original_domination (h : Valid cfg) (a : ParentGeometry cfg k r) :
    ENNReal.ofReal
      ((cfg.N k ^ (-r)) ^ cfg.d * f.q ^ 3 * cfg.N k ^ (-cfg.ℓ * r) / cfg.K k) •
      f.law.map (fun p => (p.1, f.t₀ + f.q * p.2)) ≤ cfg.μ k := by
  have hprior := a.prior_lower f.parent
  rw [← f.q_eq] at hprior
  have hweight : ENNReal.ofReal
      ((cfg.N k ^ (-r)) ^ cfg.d * f.q ^ 3 * cfg.N k ^ (-cfg.ℓ * r) / cfg.K k) ≤
      ENNReal.ofReal f.q * cfg.ν k (cfg.A k r f.parent) := by
    rw [show (cfg.N k ^ (-r)) ^ cfg.d * f.q ^ 3 * cfg.N k ^ (-cfg.ℓ * r) / cfg.K k =
      f.q * ((cfg.N k ^ (-r)) ^ cfg.d * f.q ^ 2 * cfg.N k ^ (-cfg.ℓ * r) / cfg.K k) by ring,
      ENNReal.ofReal_mul f.q_pos.le]
    exact mul_le_mul' le_rfl hprior
  apply le_trans _ (f.original_domination.trans (h.basic k).2.2.2.2.1)
  intro E
  simpa only [Measure.smul_apply, smul_eq_mul] using mul_le_mul' hweight
    (le_refl ((f.law.map (fun p => (p.1, f.t₀ + f.q * p.2))) E))

/-- Uniform original base bounds transfer to every incoming normalized frame. -/
theorem normalized_base_bound_ae (h : Valid cfg) (a : ParentGeometry cfg k r) :
    ∀ᵐ p ∂f.law, ∀ e : Fin 3,
      |normalizedPoint cfg k f.t₀ f.q p e| ≤ 2 * cfg.K k := by
  have hN : 0 < cfg.N k := by linarith [h.scale k]
  have hK : 0 < cfg.K k := by linarith [h.loss_lower k]
  have hW : 0 < (cfg.N k ^ (-r)) ^ cfg.d * f.q ^ 3 *
      cfg.N k ^ (-cfg.ℓ * r) / cfg.K k := by
    have hq := f.q_pos
    positivity
  have hf : Measurable (fun p : α × ℝ => (p.1, f.t₀ + f.q * p.2)) := by fun_prop
  have hh := ae_of_scaled_map_domination f.law (cfg.μ k) _ hf hW
    (f.explicit_original_domination h a) (h.base_bound_ae k)
  filter_upwards [hh] with p hp
  simpa only [normalizedPoint_eq] using hp

/-- Integrating one scalar residual cell against a fine original joint cap.
The external factor may be an original velocity palette atom. -/
theorem original_scalar_cell_cap
    (h : Valid cfg) (a : ParentGeometry cfg k r)
    {ξ δ Δ L : ℝ} (hξ : 0 < ξ) (hδ : 0 < δ) (hΔ : 0 < Δ)
    (hδ1 : δ ≤ 1) (hξg : ξ ≤ cfg.N k ^ (-cfg.ℓ * r))
    (hL : 0 ≤ L)
    (hδcell : δ ≤ f.q * ξ)
    (hδtrans : δ ≤ 2 * cfg.K k * f.q * cfg.N k ^ (-cfg.ℓ * r))
    (hmcell : L * δ ≤ f.q * ξ)
    (hmtrans : L * δ ≤ 2 * cfg.K k * f.q * cfg.N k ^ (-cfg.ℓ * r))
    (hv₁ : |f.zv| ≤ L)
    (hv₂ : |cfg.c k r f.parent 3 + cfg.c k r f.parent 4 * f.zv| ≤ L)
    (hbg : 216 * cfg.N k ^ (m / 10) * (2 * cfg.K k) ^ 2 * δ ≤ Δ)
    (condition : α × ℝ → Prop) (hcond : MeasurableSet {p | condition p})
    (weight : ℝ≥0∞)
    (hcap : ∀ (q : Fin 3 → ℤ) (j : ℤ),
      cfg.μ k {p | (fun i : Fin 3 =>
        ⌊(![p.2, cfg.x k p.1 p.2 1, cfg.x k p.1 p.2 2] : Fin 3 → ℝ) i / δ⌋) = q ∧
        ⌊cfg.x k p.1 p.2 3 / Δ⌋ = j ∧ condition p} ≤
          ENNReal.ofReal (cfg.K k * δ ^ 3 * Δ ^ cfg.d) * weight)
    (β : Fin 2 → ℤ) (j : ℤ) :
    f.law {p | scalarCell (f.coeff p.1) p.2 ξ = β ∧
      ⌊scalarX (f.coeff p.1) p.2 / Δ⌋ = j ∧
      condition (p.1, f.t₀ + f.q * p.2)} ≤
      ENNReal.ofReal (8400 * cfg.K k ^ 3 *
        ((cfg.N k ^ (-r)) ^ cfg.d)⁻¹ * ξ ^ 2 * Δ ^ cfg.d) * weight := by
  let A := (cfg.N k ^ (-r)) ^ cfg.d
  let g := cfg.N k ^ (-cfg.ℓ * r)
  let W := A * f.q ^ 3 * g / cfg.K k
  let τ : α × ℝ → α × ℝ := fun p => (p.1, f.t₀ + f.q * p.2)
  let point : α × ℝ → Fin 3 → ℝ := normalizedPoint cfg k f.t₀ f.q
  let signal : α × ℝ → ℝ := fun p => cfg.x k p.1 (f.t₀ + f.q * p.2) 3
  let background : (Fin 3 → ℝ) → ℝ := fun x => MvPolynomial.eval x f.background
  let target : Set (α × ℝ) := {p | scalarCell (f.coeff p.1) p.2 ξ = β ∧
      ⌊scalarX (f.coeff p.1) p.2 / Δ⌋ = j ∧ condition (τ p)}
  let support : Set (α × ℝ) := {p | p.1 ∈ f.good ∧ p.2 ∈ Icc (0 : ℝ) 1 ∧
      ∀ e : Fin 3, |point p e| ≤ 2 * cfg.K k}
  let E := target ∩ support
  have hN : 0 < cfg.N k := by linarith [h.scale k]
  have hK : 0 < cfg.K k := by linarith [h.loss_lower k]
  have hq := f.q_pos
  have hA : 0 < A := Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hN _) _
  have hg : 0 < g := Real.rpow_pos_of_pos hN _
  have hW : 0 < W := by dsimp [W]; positivity
  have hτ : Measurable τ := by dsimp [τ]; fun_prop
  have hb := (h.basic k).1
  have hpoint : Measurable (fun p : α × ℝ =>
      (![p.2, cfg.x k p.1 p.2 1, cfg.x k p.1 p.2 2] : Fin 3 → ℝ)) := by
    apply Measurable.of_eval
    intro i
    fin_cases i
    · change Measurable (fun p : α × ℝ => p.2)
      fun_prop
    · change Measurable (fun p : α × ℝ => cfg.b k p.1 0 + p.2 * cfg.b k p.1 3)
      fun_prop
    · change Measurable (fun p : α × ℝ => cfg.b k p.1 1 + p.2 * cfg.b k p.1 4)
      fun_prop
  have hsignal : Measurable (fun p : α × ℝ => cfg.x k p.1 p.2 3) := by
    change Measurable (fun p : α × ℝ => cfg.b k p.1 2 + p.2 * cfg.b k p.1 5)
    fun_prop
  have hC : 0 ≤ cfg.K k * Δ ^ cfg.d := by positivity
  have hfine := fine_cell_cap_of_scaled_map_domination f.law (cfg.μ k) τ hτ
    _ hpoint _ hsignal condition hcond hW hC hδ
    (f.explicit_original_domination h a) weight
    (by intro q j; simpa only [mul_assoc, mul_left_comm, mul_comm] using hcap q j)
  have ht : ∀ᵐ p ∂f.law, p.2 ∈ Icc (0 : ℝ) 1 := by
    have hh : ∀ᵐ p ∂f.law, p ∈ (univ : Set α) ×ˢ Icc (0 : ℝ) 1 :=
      ae_iff.mpr f.time_support
    exact hh.mono (fun p hp => hp.2)
  have hsupp : ∀ᵐ p ∂f.law, p ∈ support := by
    filter_upwards [f.good_ae, ht, f.normalized_base_bound_ae h a] with p hp ht hb
    exact ⟨hp, ht, hb⟩
  have heq : f.law target = f.law E :=
    (measure_inter_conull (ae_iff.mp hsupp)).symm
  change f.law target ≤ _
  rw [heq]
  have hbound := normalized_residual_cell_cap (C := cfg.K k * Δ ^ cfg.d / W)
    f.law point signal f.coeff background
    (fun p => condition (τ p)) E hq hg hξ hδ hΔ hK.le hL (by positivity) hξg
    (cfg.c k r f.parent) (a.coefficient_bound f.parent 4)
    hδcell hδtrans hmcell hmtrans hv₁ hv₂ β j
    (by intro p hp; rfl)
    (by intro p hp; exact f.scalarY_eq p.1 hp.2.1 p.2)
    (by intro p hp; simpa only [point, background, signal, normalizedPoint_eq] using
      f.scalarX_eq p.1 hp.2.1 p.2)
    (by
      intro p hp
      simpa only [point, normalizedPoint, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, g, f.q_eq] using
        a.transverse f.parent p.1 (a.fitted_subset f.parent (f.good_subset hp.2.1))
          _ (f.unit_time_mem p.2 hp.2.2.1))
    (by intro p hp; exact hp.1.1)
    (by intro p hp; exact hp.1.2.1)
    (by intro p hp; exact hp.1.2.2)
    (by
      intro p hp y hy
      have hbvar := quadratic_background_variation f.background f.background_degree
        f.background_coeff_bound (by linarith [h.loss_lower k]) hδ.le hδ1 (point p) y
        hp.2.2.2 (fun i => by simpa only [abs_sub_comm] using hy i)
      have hvar : |background (point p) - background y| ≤
          216 * cfg.N k ^ (m / 10) * (2 * cfg.K k) ^ 2 * δ := by
        simpa only [background, abs_sub_comm] using hbvar
      exact hvar.trans hbg)
    weight (by intro q j; exact hfine q j)
  apply hbound.trans
  apply mul_le_mul' _ le_rfl
  apply ENNReal.ofReal_le_ofReal
  apply le_of_eq
  dsimp [W]
  field_simp [hA.ne', hq.ne', hg.ne', hK.ne']
  ring

end Data.ListFrame

end

end Submission.Obl.k4_wide_velocity_lists_scalar_preparation
