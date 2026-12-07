import Submission.Obl.br3_abc_uniform_bad_relations.Grid
import Submission.Obl.br3_abc_uniform_bad_relations.Scales
import Submission.Obl.br3_rw_regularize.Scales

namespace Submission.Obl.br3_regular_common_graph_convolution

open Finset

/-- After the separation scale, every occupied cell is a singleton. Thus terminal
block regularity already gives regularity at every finer scale. -/
theorem all_scales_regular_of_block (r n : ℕ) (X : Finset ℝ)
    (hreg : Submission.Obl.br3_abc_uniform_bad_relations.BlockRegular r n X)
    (hinj : Set.InjOn (Submission.Obl.br3_abc_uniform_bad_relations.scalarGrid r n)
      (X : Set ℝ)) :
    ∀ k : ℕ, ∀ x ∈ X, ∀ y ∈ X,
      (X.filter (fun z => ⌊(2 : ℝ)^(r*k)*z⌋ = ⌊(2 : ℝ)^(r*k)*x⌋)).card =
      (X.filter (fun z => ⌊(2 : ℝ)^(r*k)*z⌋ = ⌊(2 : ℝ)^(r*k)*y⌋)).card := by
  classical
  intro k x hx y hy
  by_cases hk : k ≤ n
  · exact hreg k hk x hx y hy
  · have hsingle (u : ℝ) (hu : u ∈ X) :
        X.filter (fun z => ⌊(2 : ℝ)^(r*k)*z⌋ = ⌊(2 : ℝ)^(r*k)*u⌋) = {u} := by
      ext z
      constructor
      · intro hz
        obtain ⟨hz,hzeq⟩ := mem_filter.mp hz
        exact mem_singleton.mpr (hinj hz hu
          (Submission.Obl.br3_abc_uniform_bad_relations.scalarGrid_nesting r n k
            (by omega) z u hzeq))
      · intro hz
        rw [mem_singleton.mp hz]
        exact mem_filter.mpr ⟨hu,rfl⟩
    simp only [hsingle x hx,hsingle y hy,card_singleton]

/-- Accepted scalar extraction, with block length uniform above a threshold and
regularity stated at all natural levels. -/
theorem uniform_regular_extraction (α : ℝ) (hα : 0 < α) :
    ∃ R : ℕ, ∀ r : ℕ, 0 < r → R ≤ r → ∃ D : ℝ, 0 < D ∧
      ∀ δ : ℝ, 0 < δ → δ < D → ∀ U : Finset ℝ, U.Nonempty →
      (∀ x ∈ U, ∀ y ∈ U, x ≠ y → δ ≤ |x-y|) →
      ∃ X : Finset ℝ, X ⊆ U ∧ X.Nonempty ∧
        (∀ k : ℕ, ∀ x ∈ X, ∀ y ∈ X,
          (X.filter (fun z => ⌊(2 : ℝ)^(r*k)*z⌋ = ⌊(2 : ℝ)^(r*k)*x⌋)).card =
          (X.filter (fun z => ⌊(2 : ℝ)^(r*k)*z⌋ = ⌊(2 : ℝ)^(r*k)*y⌋)).card) ∧
        δ^α*U.card ≤ (X.card : ℝ) := by
  classical
  obtain ⟨R,hR⟩ := Submission.Obl.br3_abc_uniform_bad_relations.exists_block_threshold
    (α/2) (by positivity)
  refine ⟨R,?_⟩
  intro r hr hRr
  refine ⟨min 1 (1/(4*(2 : ℝ)^r)),lt_min one_pos (by positivity),?_⟩
  intro δ hδ hδD U hU hsep
  have hδ1 : δ < 1 := lt_of_lt_of_le hδD (min_le_left _ _)
  have hδr : δ < 1/(4*(2 : ℝ)^r) := lt_of_lt_of_le hδD (min_le_right _ _)
  obtain ⟨n,hn,hlo,hhi⟩ := Submission.Obl.br3_rw_regularize.exists_block_scale r hr δ hδ (by linarith)
  have hloss := Submission.Obl.br3_abc_uniform_bad_relations.block_loss_at_resolution
    hα hδ hδ1 r n (hR r hRr) hδr hlo hhi
  obtain ⟨X,hXU,hXne,hreg,hcard⟩ :=
    Submission.Obl.br3_abc_uniform_bad_relations.scalar_regular_extraction r n hδ
      (Real.rpow_nonneg hδ.le α) hlo hloss U hU hsep
  refine ⟨X,hXU,hXne,all_scales_regular_of_block r n X hreg ?_,hcard⟩
  exact Submission.Obl.br3_abc_uniform_bad_relations.scalarGrid_injective r n hδ hlo X
    (fun x hx y hy hne => hsep x (hXU hx) y (hXU hy) hne)

end Submission.Obl.br3_regular_common_graph_convolution
