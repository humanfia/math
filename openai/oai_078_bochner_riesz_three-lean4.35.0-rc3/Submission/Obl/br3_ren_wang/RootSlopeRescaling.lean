import Submission.Obl.br3_ren_wang.AngularBudgetSelection

set_option autoImplicit false

namespace Submission.Obl.br3_ren_wang.AngularBudgetSelection

/-- Root-supported slopes are unchanged by shortening and renormalizing
the original prefix clock. This uses actual certificates near zero. -/
theorem rootSlopes_rescaling {g : ℝ → ℝ} {L : ℝ}
    (hL : 0 < L) (hL1 : L ≤ 1) :
    rootSlopes (fun t => g (L * t) / L) = rootSlopes g := by
  ext α
  constructor
  · rintro ⟨R, hR, hR1, hroot⟩
    have hLR : 0 < L * R := mul_pos hL hR
    have hLR1 : L * R ≤ 1 :=
      (by nlinarith only [mul_le_mul_of_nonneg_left hR1 hL.le, hL1])
    refine ⟨L * R, hLR, hLR1, ?_⟩
    intro t ht
    have htR : t / L ∈ Set.Icc (0 : ℝ) R :=
      ⟨div_nonneg ht.1 hL.le, (div_le_iff₀ hL).mpr (by nlinarith only [ht.2])⟩
    have hh := (le_div_iff₀ hL).mp (hroot (t / L) htR)
    simpa only [mul_assoc, mul_div_cancel₀ _ hL.ne', div_mul_cancel₀ _ hL.ne'] using hh
  · rintro ⟨R, hR, hR1, hroot⟩
    let S := min R L / L
    have hS : 0 < S := div_pos (lt_min hR hL) hL
    have hS1 : S ≤ 1 := (div_le_one hL).mpr (min_le_right _ _)
    refine ⟨S, hS, hS1, ?_⟩
    intro t ht
    have htR : L * t ∈ Set.Icc (0 : ℝ) R := by
      refine ⟨mul_nonneg hL.le ht.1, ?_⟩
      have hh := (le_div_iff₀ hL).mp ht.2
      have hm := min_le_left R L
      nlinarith only [hh, hm]
    have hh := hroot (L * t) htR
    apply (le_div_iff₀ hL).mpr
    nlinarith only [hh]

end Submission.Obl.br3_ren_wang.AngularBudgetSelection
