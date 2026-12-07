import Mathlib

open Set Filter Topology
open scoped ContDiff

namespace Submission.Obl.SphereFlow__StationaryLimit__smooth_subsequence

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Uniform limits of all jets form a Taylor field on an open set. -/
lemma taylorField_of_uniform_jet_limits {s : Set E} (hs : IsOpen s)
    (f : ℕ → E → F) (hf : ∀ j x, x ∈ s → ContDiffAt ℝ ∞ (f j) x)
    (p : E → FormalMultilinearSeries ℝ E F)
    (hp : ∀ m, TendstoUniformlyOn (fun j => iteratedFDeriv ℝ m (f j)) (fun x => p x m)
      atTop s) :
    HasFTaylorSeriesUpToOn ∞ (fun x => (p x 0).curry0) p s := by
  constructor
  · intros; rfl
  · intro m hm x hx
    have hc := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m+1) => E) F).isometry.uniformContinuous.comp_tendstoUniformlyOn (hp (m+1))
    exact (hasFDerivAt_of_tendstoUniformlyOn hs hc
      (fun j y hy => (hf j y hy).differentiableAt_iteratedFDeriv (m := m) (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top m)) |>.hasFDerivAt)
      (fun y hy => (hp m).tendsto_at hy) hx).hasFDerivWithinAt
  · intro m hm
    exact (hp m).continuousOn (Filter.Eventually.of_forall fun j y hy =>
      ((hf j y hy).differentiableAt_iteratedFDeriv (m := m) (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top m))).continuousAt.continuousWithinAt).frequently

lemma smooth_of_uniform_jet_limits {s : Set E} (hs : IsOpen s)
    (f : ℕ → E → F) (hf : ∀ j x, x ∈ s → ContDiffAt ℝ ∞ (f j) x)
    (p : E → FormalMultilinearSeries ℝ E F)
    (hp : ∀ m, TendstoUniformlyOn (fun j => iteratedFDeriv ℝ m (f j)) (fun x => p x m)
      atTop s) :
    ContDiffOn ℝ ∞ (fun x => (p x 0).curry0) s ∧
      ∀ m, TendstoUniformlyOn (fun j => iteratedFDeriv ℝ m (f j))
        (iteratedFDeriv ℝ m (fun x => (p x 0).curry0)) atTop s := by
  have ht := taylorField_of_uniform_jet_limits hs f hf p hp
  refine ⟨ht.contDiffOn, fun m => (hp m).congr_right ?_⟩
  intro x hx
  exact (ht.eq_iteratedFDerivWithin_of_uniqueDiffOn
    (WithTop.coe_le_coe.mpr le_top) hs.uniqueDiffOn hx).trans
      (iteratedFDerivWithin_of_isOpen m hs hx)

end Submission.Obl.SphereFlow__StationaryLimit__smooth_subsequence
