import Submission.Lib.K4RepresentativeAssembly.BinAssembly

namespace Submission.Obl.k4_critical_derivative_evaluation_lists

open MeasureTheory Set Finset
open scoped Classical
open Submission.Lib.K4RepresentativeAssembly

noncomputable section

/-- A later true-label observer only needs lists for its compatible old keys.
No restriction or normalization of the current measure occurs in this step. -/
theorem derivative_lists_from_compatible_keys
    {Ω ι O Q : Type*} [MeasurableSpace Ω] [DecidableEq Q]
    (σ : Measure Ω) (D : Set Ω) (hD : ∀ᵐ e ∂σ, e ∈ D)
    (occurs : ι → Ω → Prop) (observation : ι → Ω → O)
    (key : Ω → Q) (value : Ω → ℤ)
    (F : Finset Q) (hF : ∀ e ∈ D, key e ∈ F)
    (oldLists : Q → Finset ℤ) (K L : ℝ) (hL : 0 ≤ L)
    (hlist : ∀ q, ((oldLists q).card : ℝ) ≤ L)
    (hcount : ∀ i o,
      ((F.filter (fun q => ∃ e ∈ D, occurs i e ∧ observation i e = o ∧ key e = q)).card : ℝ) ≤ K)
    (hmem : ∀ᵐ e ∂σ, value e ∈ oldLists (key e)) :
    ∃ lists : ι → O → Finset ℤ,
      (∀ i o, ((lists i o).card : ℝ) ≤ K * L) ∧
      ∀ i, ∀ᵐ e ∂σ, occurs i e → value e ∈ lists i (observation i e) := by
  classical
  let compatible : ι → O → Finset Q := fun i o =>
    F.filter (fun q => ∃ e ∈ D, occurs i e ∧ observation i e = o ∧ key e = q)
  let lists : ι → O → Finset ℤ := fun i o => composedList (compatible i o) oldLists
  refine ⟨lists, ?_, ?_⟩
  · intro i o
    exact (card_composedList_le (compatible i o) oldLists (fun q _ => hlist q)).trans
      (mul_le_mul_of_nonneg_right (hcount i o) hL)
  · intro i
    filter_upwards [hD, hmem] with e he hmem hoccurs
    exact mem_composedList (Finset.mem_filter.mpr ⟨hF e he, e, he, hoccurs, rfl, rfl⟩) hmem

end
end Submission.Obl.k4_critical_derivative_evaluation_lists
