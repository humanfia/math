import Submission.Obl.br3_smooth_transverse_slice_estimate.Algebra
import Submission.Obl.br3_smooth_transverse_slice_estimate.Localization

namespace Submission.Obl.br3_smooth_transverse_slice_estimate

open MeasureTheory Set
open Submission.Lib.BR3CharacteristicTools

/-- The ambient off-diagonal Hessian mass density. -/
noncomputable def mixedMass {n : ℕ} (u : (Fin (n + 1) → ℝ) → ℝ)
    (z : Fin (n + 1) → ℝ) : ℝ :=
  offDiagonalMass (fun α β => mixedDerivative u α β z)

theorem mixedMass_continuous {n : ℕ} {u : (Fin (n + 1) → ℝ) → ℝ}
    (hu : ContDiff ℝ 2 u) : Continuous (mixedMass u) := by
  unfold mixedMass offDiagonalMass
  apply continuous_finsetSum
  intro α _
  apply continuous_finsetSum
  intro β _
  by_cases hαβ : α = β
  · simp only [hαβ, ite_true]
    exact continuous_const
  · simp only [hαβ, ite_false]
    exact (((contDiff_coordinateDerivative hu α).continuous_fderiv (by norm_num)).clm_apply
      continuous_const).abs

theorem mixedMass_nonneg {n : ℕ} (u : (Fin (n + 1) → ℝ) → ℝ)
    (z : Fin (n + 1) → ℝ) : 0 ≤ mixedMass u z := by
  unfold mixedMass offDiagonalMass
  apply Finset.sum_nonneg
  intro α _
  apply Finset.sum_nonneg
  intro β _
  split_ifs <;> positivity

/-- Uniform mass control on one parallel plane, from signs on the cutoff support. -/
theorem smooth_mixed_mass_bound {n : ℕ} (c : Fin n → ℝ) (C δ ν D : ℝ)
    {Q : Set (ℝ × ℝ)} (hQ : IsCompact Q) (χ : (ℝ × ℝ) → ℝ)
    (hc : ∀ i, c i ≤ C) (hδ : 0 ≤ δ)
    (hsep : ∀ i j, i ≠ j → δ ≤ |c j - c i|)
    (hν : 0 < ν) (hνhalf : ν ≤ 1 / 2) (hνδ : ν ≤ δ ^ 2 / 2)
    (hD : 0 ≤ D) (hχ : ContDiff ℝ 1 χ) (hcompact : HasCompactSupport χ)
    (hχpos : ∀ x, 0 ≤ χ x) (hχone : ∀ x ∈ Q, χ x = 1)
    {u : (Fin (n + 1) → ℝ) → ℝ} (hu : ContDiff ℝ 2 u)
    (η : Fin (n + 1) → ℝ)
    (hbound : ∀ α q, q ∈ tsupport χ →
      |coordinateDerivative u α (planeMap c q + η)| ≤ D)
    (hsign : ∀ α β q, q ∈ tsupport χ → α ≠ β →
      mixedDerivative u α β (planeMap c q + η) ≤ 0) :
    (∫ q in Q, mixedMass u (planeMap c q + η)) ≤
      (D * ∑ i : Fin n, (1 + C - c i) * ∫ q, |fderiv ℝ χ q (-c i, 1)|) / ν := by
  let g : Fin n → (ℝ × ℝ) → ℝ :=
    fun i q => coordinateDerivative u i.castSucc (planeMap c q + η)
  have hg (i : Fin n) : ContDiff ℝ 1 (g i) :=
    (contDiff_coordinateDerivative hu i.castSucc).comp
      ((planeMap c).contDiff.add contDiff_const)
  have hmass := localized_flux_mass_bound hQ χ
    (fun q => mixedMass u (planeMap c q + η)) g
    (fun i => 1 + C - c i) (fun i => (-c i, 1)) D ν
    hχ hg hcompact hD hν.le hχpos (fun i => by linarith [hc i]) hχone
    (fun i q hq => hbound i.castSucc q hq)
    ((mixedMass_continuous hu).comp ((planeMap c).continuous.add continuous_const))
    (fun q => mixedMass_nonneg u _) (fun q hq => ?_)
  · apply (le_div_iff₀ hν).mpr
    rw [mul_comm]
    exact hmass
  · dsimp [g]
    simp_rw [parallelPlane_characteristic_fderiv hu]
    exact offDiagonalMass_flux_le c C δ ν _
      (fun α β => mixedDerivative_symmetric hu α β _) hc hδ hsep
      (fun α β hαβ => hsign α β q hq hαβ) hνhalf hνδ

end Submission.Obl.br3_smooth_transverse_slice_estimate
