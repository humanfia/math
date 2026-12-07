import Submission.Obl.br3_selected_profile_affine_block_laws.AnalyticAffineCapacity
import Submission.Obl.br3_selected_profile_affine_block_laws.BlockInterface

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open MeasureTheory Filter Set
open scoped Topology
open AnalyticCertificate Submission.Lib.BR3CharacteristicTools

/-- Capacities are bounded by the number of original clocks in the group. -/
theorem AnalyticCertificate.ClockSetting.capacity_le_groupSize {m : ℝ}
    (σ : ClockSetting m) (i : Fin σ.n) :
    σ.d i.castSucc ≤ ∑ j : Fin 4, if σ.ι j = i then (1 : ℝ) else 0 := by
  classical
  have hw : (∑ j : Fin 4, if σ.ι j = i then σ.ω j else 0) = 1 := by
    simpa only [Finset.sum_filter] using σ.weight_sum i
  calc
    σ.d i.castSucc = (∑ j : Fin 4, if σ.ι j = i then σ.ω j else 0) * σ.d i.castSucc := by rw [hw, one_mul]
    _ = ∑ j : Fin 4, if σ.ι j = i then σ.ω j * σ.d i.castSucc else 0 := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      split_ifs <;> simp
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro j _
      by_cases h : σ.ι j = i
      · simpa only [h, ite_true] using σ.weight_cap j
      · simp only [h, ite_false, le_refl]

/-- All selected profile fields except the affine block families. The root
level is absorbed into the profile, so its frozen value will be zero. -/
structure ProfileData (γ β m : ℝ) where
  σ : ClockSetting m
  K : NNReal
  f : (Fin (σ.n + 1) → ℝ) → ℝ
  b : ℝ → ℝ
  S : ℝ → ℝ
  lip_f : LipschitzWith K f
  lip_b : LipschitzWith K b
  lip_S : LipschitzWith K S
  inc : ∀ z j t, z ∈ σ.domain → 0 ≤ t → z + t • Pi.single j 1 ∈ σ.domain →
    0 ≤ f (z + t • Pi.single j 1) - f z ∧
      f (z + t • Pi.single j 1) - f z ≤ σ.d j * t
  mix : ∀ z j k (t s : ℝ), j ≠ k → 0 ≤ t → 0 ≤ s → z ∈ σ.domain →
    z + t • Pi.single j 1 ∈ σ.domain → z + s • Pi.single k 1 ∈ σ.domain →
    z + t • Pi.single j 1 + s • Pi.single k 1 ∈ σ.domain →
    f (z + t • Pi.single j 1 + s • Pi.single k 1) - f (z + t • Pi.single j 1) -
      f (z + s • Pi.single k 1) + f z ≤ 0
  b_range : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ b u ∧ b u + (1 + m) * u ≤ 1 + m
  derivative : ∀ᵐ u ∂volume.restrict (Ioo (0 : ℝ) 1),
    0 ≤ -deriv b u ∧ -deriv b u ≤ 1 + m ∧ 0 < deriv S u ∧ deriv S u ≤ 1
  obstacle : ∀ q ∈ strip, 0 ≤ q.1 → q.1 + (1 + m) * q.2 ≤ 1 + m →
    2 * q.1 + (1 - γ) * m * q.2 + 2 * S q.2 - β * q.2 ≤ f (σ.plane q)
  contact : ∀ u ∈ Ioo (0 : ℝ) 1,
    f (σ.plane (b u, u)) = 2 * b u + (1 - γ) * m * u + 2 * S u - β * u
  xgain : ∀ u ∈ Ioo (0 : ℝ) 1, ∃ μ : ℝ, 0 < μ ∧ ∀ t : ℝ, 0 ≤ t → t ≤ μ →
    γ * t ≤ f (σ.plane (b u, u) + t • Pi.single (σ.ι 0).castSucc 1) - f (σ.plane (b u, u))

namespace ProfileData

variable {γ β m : ℝ} (P : ProfileData γ β m)

/-- Every inward affine tuple has the grouped coordinate capacities. -/
theorem affine_capacity {q : ℝ × ℝ} (hq : q ∈ strip)
    {A : Fin P.σ.n → ℝ} {D : ℝ} (H : IsBlowup P.σ P.f (P.σ.plane q) A D) :
    ∀ i, 0 ≤ A i ∧ A i ≤ ∑ j : Fin 4, if P.σ.ι j = i then (1 : ℝ) else 0 := by
  obtain ⟨h, hh, hlim, haff⟩ := H
  have hcap := frozen_affine_capacity P.σ.c P.σ.mono P.σ.E P.σ.E_lt P.σ.d P.f
    P.inc q hq h hh hlim A D
    (by simpa only [planeMap_eq_snoc, ClockSetting.plane, ClockSetting.cone, depthCone] using haff)
  intro i
  exact ⟨(hcap.1 i).1, (hcap.1 i).2.trans (P.σ.capacity_le_groupSize i)⟩

/-- The remaining finite extraction property of the concrete selected profile. -/
def HasAffineBlocks : Prop :=
  ∃ σ : ℝ, 0 < σ ∧ σ ≤ 1 ∧
    ∀ᵐ q ∂volume.restrict strip, 0 < q.1 → q.1 + (1 + m) * q.2 < 1 + m →
      ∀ (A : Fin P.σ.n → ℝ) (D : ℝ), IsBlowup P.σ P.f (P.σ.plane q) A D →
        AffineBlockLaws P.σ.n P.σ.ι A (deriv P.S q.2) σ

end ProfileData

end Submission.Obl.br3_selected_profile_affine_block_laws
