import Mathlib

namespace Submission.Obl.k4_adapted_affine_cube_cover

open Set

/-- Only finitely many integer coordinate cells meet a compact set. -/
theorem finite_floor_indices {X ι : Type*} [TopologicalSpace X] [Fintype ι]
    (f : X → ι → ℝ) (hf : Continuous f) {K : Set X} (hK : IsCompact K) :
    ((fun x i => ⌊f x i⌋) '' K).Finite := by
  obtain ⟨R, hR⟩ := (hK.image hf).isBounded.exists_norm_le
  have hfinite : (Set.univ.pi fun _ : ι => Icc (⌊-R⌋ : ℤ) ⌊R⌋).Finite :=
    Set.Finite.pi (fun _ => Set.finite_Icc _ _)
  apply hfinite.subset
  rintro _ ⟨x, hx, rfl⟩
  apply mem_univ_pi.mpr
  intro i
  have hxi0 : |f x i| ≤ ‖f x‖ := by
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm (f x) i
  have hxi : |f x i| ≤ R := hxi0.trans (hR _ ⟨x, hx, rfl⟩)
  exact ⟨Int.floor_mono (abs_le.mp hxi).1, Int.floor_mono (abs_le.mp hxi).2⟩

end Submission.Obl.k4_adapted_affine_cube_cover
