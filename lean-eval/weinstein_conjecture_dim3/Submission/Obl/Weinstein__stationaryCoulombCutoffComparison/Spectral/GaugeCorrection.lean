-- Adapted from this LOT tree, o060/x0158 at 0829e7d, GaugeCorrection.lean.
import Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.ReducibleGaugeIndex

/-! # Corrections transported on the smooth variation space -/

noncomputable section
namespace Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.TrialGauge

open Module GaugeInertia MorseIndex
open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Transport an endomorphism by the unitary action on variations. -/
def transport (e : V ≃ₗᵢ[ℝ] V) (F : End ℝ V) : End ℝ V :=
  e.toLinearEquiv.toLinearMap.comp (F.comp e.symm.toLinearEquiv.toLinearMap)

theorem transport_apply (e : V ≃ₗᵢ[ℝ] V) (F : End ℝ V) (v : V) :
    transport e F (e v) = e (F v) := by
  change e (F (e.symm (e v))) = _
  rw [e.symm_apply_apply]

theorem transport_symmetric (e : V ≃ₗᵢ[ℝ] V) {F : End ℝ V} (hF : F.IsSymmetric) :
    (transport e F).IsSymmetric := by
  intro x y
  obtain ⟨v,rfl⟩ := e.surjective x
  obtain ⟨w,rfl⟩ := e.surjective y
  rw [transport_apply,transport_apply,e.inner_map_map,e.inner_map_map,hF]

theorem transport_bound (e : V ≃ₗᵢ[ℝ] V) {F : End ℝ V} {μ : ℝ}
    (bound : ∀ v, ‖F v‖ ≤ μ*‖v‖) (x : V) : ‖transport e F x‖ ≤ μ*‖x‖ := by
  obtain ⟨v,rfl⟩ := e.surjective x
  rw [transport_apply,e.norm_map,e.norm_map]
  exact bound v

theorem transport_nonnegative (e : V ≃ₗᵢ[ℝ] V) {P : End ℝ V}
    (positive : ∀ v, 0 ≤ ⟪P v,v⟫) (x : V) : 0 ≤ ⟪transport e P x,x⟫ := by
  obtain ⟨v,rfl⟩ := e.surjective x
  rw [transport_apply,e.inner_map_map]
  exact positive v

theorem compression_antitone (T : Submodule ℝ V) [FiniteDimensional ℝ T] (A B : End ℝ V)
    (ha : A.IsSymmetric) (hb : B.IsSymmetric) (le : ∀ v : T, ⟪A v,(v:V)⟫ ≤ ⟪B v,(v:V)⟫) :
    below (compression B T) 0 ≤ below (compression A T) 0 := by
  rw [compression_count B T hb,compression_count A T ha]
  apply Int.ofNat_le.mpr
  obtain ⟨N,rank,negative⟩ := exists_finrank_eq_sigNeg_and_negDef ((energy B).restrict T)
  rw [← rank]
  apply le_sigNeg_of_negDef
  intro v hv
  have neg := negative v hv
  change 0 < -⟪B (v.val:V),(v.val:V)⟫ at neg
  change 0 < -⟪A (v.val:V),(v.val:V)⟫
  exact neg.trans_le (neg_le_neg (le v.val))

end Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.TrialGauge
