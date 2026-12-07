import Submission.Obl.k4_profile_adapted_degree_reduction.OriginalSafeCores
import Submission.Obl.k4_finite_affine_parent_sources.SourceSet

/-! Pointwise original ancestry and reference positivity for the preclass
construction. Original endpoint times have zero product measure. -/

namespace Submission.Obl.k4_profile_adapted_degree_reduction.OriginalPreclassFacts

open MeasureTheory Set Metric
open scoped ENNReal
open Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

noncomputable section
set_option autoImplicit false

variable {W m Mp Dp : ℕ} {p : OriginalPath W} {N L κ₁ δ₀ σp : ℝ}
    {ω : Fin W → ℝ} {ν : Fin W → Measure Trajectory}
    {E : Fin W → Set Incidence} {B : Fin W → ℝ} {f : ℝ → ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 N L ω ν E B f κ₁ m s δ₀ Mp Dp σp)

include hp in
theorem reference_ne_zero (hN : 0 < N) (b : Fin p.C) (hω : 0 < ω (p.world b)) :
    originalReference p ω ν b ≠ 0 := by
  have hκ : 0 < p.κ := zero_lt_one.trans_le hp.one_le_slack
  have hpos : 0 < N ^ (-f (p.r (p.lev b)))*|(p.frame b).det|/
      ((2 : ℝ)^p.T (p.lev b)*p.κ) := by
    exact div_pos (mul_pos (Real.rpow_pos_of_pos hN _) (abs_pos.mpr (hp.chart b).1))
      (mul_pos (by positivity) hκ)
  have hsub : p.counted b ⊆ p.packet b := fun z hz =>
    ⟨(hp.counted_support b z hz).2.1,(hp.counted_support b z hz).2.2.1⟩
  have hpacket : 0 < ((ν (p.world b)).prod volume) (p.packet b) :=
    (ENNReal.ofReal_pos.mpr hpos).trans_le ((hp.saturation b).1.trans (measure_mono hsub))
  exact (ENNReal.mul_pos_iff.mpr ⟨ENNReal.ofReal_pos.mpr hω,hpacket⟩).ne'

include hp in
theorem whole_parent_of_point (old b : Fin p.C) (hi : p.lev old ≤ p.lev b)
    (hw : p.world b=p.world old) (z : Incidence) (hzb : z ∈ p.counted b)
    (hzo : z ∈ p.counted old) (hend : z.2 ∉ p.blockEnds) :
    p.assigned b ⊆ p.assigned old ∧ p.counted b ⊆ p.counted old := by
  have hs := hp.counted_support old z hzo
  have hlo : z.2 ≠ (p.bin old : ℝ)/(2 : ℝ)^p.T (p.lev old) := by
    intro heq
    apply hend
    apply mem_iUnion.mpr
    exact ⟨old,heq ▸ mem_insert _ _⟩
  have hhi : z.2 ≠ ((p.bin old : ℝ)+1)/(2 : ℝ)^p.T (p.lev old) := by
    intro heq
    apply hend
    apply mem_iUnion.mpr
    exact ⟨old,heq ▸ mem_insert_of_mem _ rfl⟩
  have htime := hs.2.2.1
  have hanc := hp.ancestor_eq_of_interior hi hw hzb hs.2.1
    ⟨lt_of_le_of_ne htime.1 (Ne.symm hlo),lt_of_le_of_ne htime.2 hhi⟩
  have hA := hp.ancestor_assignment_subset b (p.lev old) hi
  have hF := (hp.ancestor b (p.lev old) hi).2.2
  rw [hanc] at hA hF
  exact ⟨hA,hF⟩

end
end Submission.Obl.k4_profile_adapted_degree_reduction.OriginalPreclassFacts
