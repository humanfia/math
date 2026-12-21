import Mathlib
import Submission.Lib.K4ProjectedGroups.GroupCaps
import Submission.Lib.K4ProjectedGroups.LineSignal

/-!
# Group caps from the frozen joint caps

The frozen base cell code is `cellCode` of `basePt`, and the frozen native signal is `sig`.
With them, the joint cap of the frozen model (native signal `h = true`) gives
the cap of a projected group in a scalar cell and a native signal bin:
`μ ≤ 6 (2M+8) (2M+6) K σ² χ g N^(-d s') π(velocity bin)`, the velocity bin of width
`χ = N^(-v)` being the group's.

Adapted from: here:o200 (session x0701, Submission/Obl/k4_finite_projected_horizontal_candidates/FrozenGroupCap.lean).
-/

namespace Submission.Lib.K4ProjectedGroups

open MeasureTheory Set
open scoped Classical ENNReal

noncomputable section

variable {α : Type} [MeasurableSpace α]

/-- The frozen base cell code of an incidence is `cellCode` of `basePt`. -/
theorem frozen_cell_eq_cellCode (b : Fin 6 → ℝ) (t Nk r : ℝ) :
    (fun e => ⌊(![t, (point b t) 1, (point b t) 2] : Fin 3 → ℝ) e / (Nk ^ (-r))⌋) =
      cellCode (Nk ^ (-r)) (basePt b t) := by
  funext e
  fin_cases e <;> rfl

/-- The group cap in a scalar cell and a native signal bin, from the joint cap of the
frozen model (native signal, cell side `N^(-r')`, signal width `N^(-s')`, velocity width
`χ = N^(-v)`), stated for one sample: `μ`, `b`, `P`, `π` are `μ k`, `b k`, `P k`, `π k`. -/
theorem frozen_group_cap (μ : Measure (α × ℝ)) (b : α → Fin 6 → ℝ)
    (P : MvPolynomial (Fin 4) ℝ) (π : Measure ℝ) {Nk Kk d r' s' v g σ M : ℝ}
    (hN : 0 < Nk) (hg : 0 < g) (hσ : 0 < σ) (hM : 0 ≤ M) (hK : 0 ≤ Kk)
    (hcap : ∀ (q : Fin 3 → ℤ) (a v₀ : ℤ), μ {p |
      (fun e => ⌊(![p.2, (point (b p.1) p.2) 1, (point (b p.1) p.2) 2] : Fin 3 → ℝ) e /
        (Nk ^ (-r'))⌋) = q ∧
      ⌊MvPolynomial.eval (point (b p.1) p.2) P / (Nk ^ (-s'))⌋ = a ∧
      ⌊b p.1 3 / (Nk ^ (-v))⌋ = v₀} ≤
        ENNReal.ofReal (Kk * Nk ^ (-3 * r' - d * s')) * π {w : ℝ | ⌊w / (Nk ^ (-v))⌋ = v₀})
    (hsupp : μ (univ ×ˢ Icc (0 : ℝ) 1)ᶜ = 0)
    (key : Fin 4 → ℤ) (hσh : Nk ^ (-r') ≤ σ) (hχh : Nk ^ (-r') ≤ Nk ^ (-v))
    (hσgh : Nk ^ (-r') ≤ σ * g)
    (hv : |(key 0 : ℝ) * Nk ^ (-v)| ≤ M) (hy : |(key 3 : ℝ) * g| ≤ M)
    (q : Fin 2 → ℤ) (a : ℤ) :
    μ {p | InGroup (Nk ^ (-v)) g key (b p.1) ∧ ⌊p.2 / σ⌋ = q 0 ∧
        ⌊groupY g key (b p.1) p.2 / σ⌋ = q 1 ∧
        ⌊sig P (b p.1) p.2 / Nk ^ (-s')⌋ = a} ≤
      ENNReal.ofReal (6 * (2 * M + 8) * (2 * M + 6) * Kk *
        (σ ^ 2 * Nk ^ (-v) * g) * Nk ^ (-d * s')) *
        π {w : ℝ | ⌊w / (Nk ^ (-v))⌋ = key 0} := by
  have hh : 0 < Nk ^ (-r') := Real.rpow_pos_of_pos hN _
  have hχ : 0 < Nk ^ (-v) := Real.rpow_pos_of_pos hN _
  have hcap' : ∀ q' : Fin 3 → ℤ, μ {p | cellCode (Nk ^ (-r')) (basePt (b p.1) p.2) = q' ∧
      ⌊sig P (b p.1) p.2 / Nk ^ (-s')⌋ = a ∧ ⌊b p.1 3 / Nk ^ (-v)⌋ = key 0} ≤
      ENNReal.ofReal (Kk * Nk ^ (-3 * r' - d * s')) *
        π {w : ℝ | ⌊w / (Nk ^ (-v))⌋ = key 0} := by
    intro q'
    have := hcap q' a (key 0)
    simpa only [frozen_cell_eq_cellCode, sig] using this
  have h1 := group_cap μ b (fun p => sig P (b p.1) p.2) hχ hg hσ hh key a
    _ hcap' hsupp q
  have h2 := groupCellCount_le hh hM hσh hχh hσgh key hv hy
  refine h1.trans ?_
  rw [← mul_assoc]
  gcongr
  rw [← ENNReal.ofReal_mul (by
    unfold groupCellCount
    have : 0 ≤ σ / Nk ^ (-r') := div_nonneg hσ.le hh.le
    have : 0 ≤ (2 * Nk ^ (-v) + |(key 0 : ℝ) * Nk ^ (-v)| * Nk ^ (-r')) / Nk ^ (-r') :=
      div_nonneg (by positivity) hh.le
    have : 0 ≤ (σ * g + |(key 3 : ℝ) * g| * Nk ^ (-r')) / Nk ^ (-r') :=
      div_nonneg (by positivity) hh.le
    positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hpow : Nk ^ (-3 * r' - d * s') = (Nk ^ (-r')) ^ 3 * Nk ^ (-d * s') := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le, ← Real.rpow_add hN]
    congr 1
    push_cast
    ring
  rw [hpow]
  have hKN : 0 ≤ Kk * ((Nk ^ (-r')) ^ 3 * Nk ^ (-d * s')) := by positivity
  calc groupCellCount (Nk ^ (-v)) g σ (Nk ^ (-r')) key * (Kk * ((Nk ^ (-r')) ^ 3 * Nk ^ (-d * s')))
      ≤ 6 * (2 * M + 8) * (2 * M + 6) * (σ * Nk ^ (-v) * (σ * g)) / (Nk ^ (-r')) ^ 3 *
          (Kk * ((Nk ^ (-r')) ^ 3 * Nk ^ (-d * s'))) :=
        mul_le_mul_of_nonneg_right h2 hKN
    _ = 6 * (2 * M + 8) * (2 * M + 6) * Kk * (σ ^ 2 * Nk ^ (-v) * g) * Nk ^ (-d * s') := by
        field_simp

end

end Submission.Lib.K4ProjectedGroups
