-- Adapted from: here:o004
-- Source: branch x0111 (continued by x1206), commit dd08984c26f8d54b3518f64ffcbfa870ed2a13da,
-- Submission/Obl/hs304_local_exclusion/WeakProjectorTransfer.lean.
-- Only namespace, own-module imports and anonymous local-instance names are changed.
-- Local instances have explicit names to avoid collisions on combined imports.
-- Earlier source credits are retained.
import Submission.Obl.hs304_concrete_character_measures.Evaluated.WeakProjectorLifting

set_option autoImplicit false

/-! Nilpotent transfer of corrected projectors without exactness of the evaluations. -/

namespace Submission.Obl.hs304_concrete_character_measures.Evaluated.Algebra

noncomputable section

/-- A ring map with nil kernel reflects nilpotence. -/
theorem nilpotent_of_map_nilpotent_of_nilpotent_ker {R S : Type*} [Ring R] [Ring S]
    (φ : R →+* S) (hn : ∀ x : R, φ x = 0 → IsNilpotent x) (x : R)
    (hx : IsNilpotent (φ x)) : IsNilpotent x := by
  obtain ⟨n, h⟩ := hx
  exact (hn (x^n) (by rw [map_pow, h])).of_pow

/-- Correctors still agree up to nilpotence after an arbitrary ring map, provided
the original evaluated projectors agree. No commutation of the evaluations is needed. -/
theorem orthogonalizedProjector_transfer_difference_isNilpotent
    {R S T U : Type*} [Ring R] [StarRing R] [Ring S] [Ring T] [StarRing T] [Ring U]
    (φ : R →+* S) (hnφ : ∀ x : R, φ x = 0 → IsNilpotent x)
    (ψ : T →+* U) (hnψ : ∀ x : T, ψ x = 0 → IsNilpotent x)
    (η : R →+* T) (e : R) (f : T) (he : e * e = e) (hf : f * f = f)
    (hse : φ (star e) = φ e) (hsf : ψ (star f) = ψ f)
    (hη : ψ (η e) = ψ f) :
    IsNilpotent (η (orthogonalizedProjector e) - orthogonalizedProjector f) := by
  have hqe := map_orthogonalizedProjector φ e he
    (projectorMetric_isUnit_of_nilpotent_ker φ hnφ e hse) hse
  have hqf := map_orthogonalizedProjector ψ f hf
    (projectorMetric_isUnit_of_nilpotent_ker ψ hnψ f hsf) hsf
  have hsrc : IsNilpotent (orthogonalizedProjector e - e) :=
    hnφ _ (by rw [map_sub, hqe, sub_self])
  apply nilpotent_of_map_nilpotent_of_nilpotent_ker ψ hnψ
  have h : ψ (η (orthogonalizedProjector e) - orthogonalizedProjector f) =
      (ψ.comp η) (orthogonalizedProjector e - e) := by
    simp only [map_sub, RingHom.comp_apply, hqf, hη]
  rw [h]
  exact hsrc.map (ψ.comp η)

end
end Submission.Obl.hs304_concrete_character_measures.Evaluated.Algebra
