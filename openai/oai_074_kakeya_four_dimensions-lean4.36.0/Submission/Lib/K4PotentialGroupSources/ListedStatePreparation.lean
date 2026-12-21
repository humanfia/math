/- Original composition of the accepted original-law share, exceptional-set,
   and countable-state retention bounds; developed on here:o267 by x0945. -/
import Submission.Lib.K4PotentialStripAtlas.OriginalSharePruning
import Submission.Lib.K4PotentialStripAtlas.OriginalFamilyOverlap
import Submission.Lib.K4PotentialStripAtlas.OriginalStateRetention

namespace Submission.Lib.K4PotentialGroupSources

open Set MeasureTheory Submission.Lib.K4PotentialStripAtlas Submission.Lib.K4AngularCharge
open scoped BigOperators ENNReal

noncomputable section

def preparedSource {Ω O Z ι : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [Nonempty Ω] [MeasurableSpace O] {W : ℕ}
    (μ : Fin W → Measure Ω) [∀ w, IsFiniteMeasure (μ w)]
    (obs : Fin W → Ω → O) (world : ι → Fin W) (F : ι → Set Ω)
    (bad : Fin W → Set Ω) (cell : ι → Ω → Z) (θ η : ENNReal) (i : ι) : Set Ω :=
  originalRetainedStateSource (μ (world i)) (F i)
    (originalShareSource μ obs world F θ i \ bad (world i)) (cell i) η

/-- Source preparation uses one original law throughout. Terminal lists
pay for the share and exceptional cuts; countable state retention pays
only its fraction of the original source mass. -/
theorem listed_state_source_preparation {Ω O Z ι : Type*}
    [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    [MeasurableSpace O] [MeasurableEq O]
    [MeasurableSpace Z] [MeasurableSingletonClass Z] [Countable Z]
    [Fintype ι] {W : ℕ}
    (μ : Fin W → Measure Ω) [∀ w, IsFiniteMeasure (μ w)] (weight : Fin W → ENNReal)
    (obs : Fin W → Ω → O) (hobs : ∀ w, Measurable (obs w))
    (world : ι → Fin W) (F : ι → Set Ω) (hF : ∀ i, MeasurableSet (F i))
    (lst : Fin W → O → Finset ι)
    (hknown : ∀ i x, x ∈ F i → i ∈ lst (world i) (obs (world i) x))
    (K : ℕ) (hK : ∀ w o, (lst w o).card ≤ K)
    (bad : Fin W → Set Ω) (hbad : ∀ w, MeasurableSet (bad w))
    (cell : ι → Ω → Z) (hcell : ∀ i, Measurable (cell i)) (θ η : ENNReal) :
    let V := preparedSource μ obs world F bad cell θ η
    (∀ i, MeasurableSet (V i) ∧ V i ⊆ F i ∧
      ∀ x ∈ V i,
        θ ≤ labelShare (μ (world i)) (obs (world i)) (F i) x ∧
        x ∉ bad (world i) ∧
        μ (world i) (F i ∩ cell i ⁻¹' {cell i x}) ≠ 0 ∧
        η * μ (world i) (F i ∩ cell i ⁻¹' {cell i x}) ≤
          μ (world i) (V i ∩ cell i ⁻¹' {cell i x})) ∧
    (∑ i, weight (world i) * μ (world i) (F i)) ≤
      (∑ i, weight (world i) * μ (world i) (V i)) +
      (K : ENNReal) * θ * ∑ w, weight w * μ w univ +
      (K : ENNReal) * ∑ w, weight w * μ w (bad w) +
      η * ∑ i, weight (world i) * μ (world i) (F i) := by
  classical
  dsimp only
  let S := originalShareSource μ obs world F θ
  let U (i : ι) := S i \ bad (world i)
  let V := preparedSource μ obs world F bad cell θ η
  obtain ⟨hS, hshare⟩ := original_share_pruning μ weight obs hobs world F hF
    lst hknown K hK θ
  have hU (i : ι) : MeasurableSet (U i) := (hS i).diff (hbad (world i))
  have hUF (i : ι) : U i ⊆ F i := fun _ hx => hx.1.1
  have hretain (i : ι) := original_state_source_retention (μ (world i)) (F i) (U i)
    (hF i) (hU i) (hUF i) (cell i) (hcell i) η
  have hremove (i : ι) : μ (world i) (S i) ≤
      μ (world i) (U i) + μ (world i) (F i ∩ bad (world i)) := by
    apply (measure_mono ?_).trans (measure_union_le _ _)
    intro x hx
    by_cases hb : x ∈ bad (world i)
    · exact Or.inr ⟨hx.1, hb⟩
    · exact Or.inl ⟨hx, hb⟩
  have hbadSum := original_family_overlap μ weight obs world F hF lst hknown K hK bad hbad
  have hremoveSum : (∑ i, weight (world i) * μ (world i) (S i)) ≤
      (∑ i, weight (world i) * μ (world i) (U i)) +
        (K : ENNReal) * ∑ w, weight w * μ w (bad w) := by
    calc
      _ ≤ ∑ i, weight (world i) *
          (μ (world i) (U i) + μ (world i) (F i ∩ bad (world i))) :=
        Finset.sum_le_sum fun i _ => mul_le_mul' le_rfl (hremove i)
      _ = (∑ i, weight (world i) * μ (world i) (U i)) +
          ∑ i, weight (world i) * μ (world i) (F i ∩ bad (world i)) := by
        simp only [mul_add, Finset.sum_add_distrib]
      _ ≤ _ := add_le_add le_rfl hbadSum
  have hretainSum : (∑ i, weight (world i) * μ (world i) (U i)) ≤
      (∑ i, weight (world i) * μ (world i) (V i)) +
        η * ∑ i, weight (world i) * μ (world i) (F i) := by
    calc
      _ ≤ ∑ i, weight (world i) * (μ (world i) (V i) + η * μ (world i) (F i)) :=
        Finset.sum_le_sum fun i _ => mul_le_mul' le_rfl (hretain i).2.2.1
      _ = _ := by simp only [mul_add, Finset.sum_add_distrib, mul_left_comm, Finset.mul_sum]
  refine ⟨?_, ?_⟩
  · intro i
    refine ⟨(hretain i).1, ((hretain i).2.1).trans (hUF i), ?_⟩
    intro x hx
    have hxU := (hretain i).2.1 hx
    exact ⟨hxU.1.2, hxU.2, (hretain i).2.2.2 x hx⟩
  · calc
      _ ≤ (∑ i, weight (world i) * μ (world i) (S i)) +
          (K : ENNReal) * θ * ∑ w, weight w * μ w univ := hshare
      _ ≤ ((∑ i, weight (world i) * μ (world i) (U i)) +
          (K : ENNReal) * ∑ w, weight w * μ w (bad w)) +
          (K : ENNReal) * θ * ∑ w, weight w * μ w univ :=
        add_le_add hremoveSum le_rfl
      _ ≤ (((∑ i, weight (world i) * μ (world i) (V i)) +
          η * ∑ i, weight (world i) * μ (world i) (F i)) +
          (K : ENNReal) * ∑ w, weight w * μ w (bad w)) +
          (K : ENNReal) * θ * ∑ w, weight w * μ w univ :=
        add_le_add (add_le_add hretainSum le_rfl) le_rfl
      _ = _ := by ac_rfl

end
end Submission.Lib.K4PotentialGroupSources
