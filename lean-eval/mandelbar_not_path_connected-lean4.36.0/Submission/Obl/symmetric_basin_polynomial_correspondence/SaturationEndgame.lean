import Submission.Port.RealIrreducible
import Submission.Obl.symmetric_basin_polynomial_correspondence.EscapeEndgame

namespace Submission.Obl.symmetric_basin_polynomial_correspondence

open Set Filter Topology Function
open LeanEval.ComplexAnalysis
open scoped ComplexConjugate
open Submission.Obl.basin_graph_saturation_local_equations
open Submission.Obl.root_parabolic_basin_boettcher (Escapes)

variable {c z : ℂ} {U : Set ℂ} {E : OpenPartialHomeomorph ℂ ℂ}

/-- A bound on the saturation of the full source graph forces escape preservation
for a conjugate involution, without a collar hypothesis. -/
theorem preserves_escapes_of_saturation_bound
    (hEt : E.target = conj '' E.source)
    (hEi : ∀ w ∈ E.source, conj (E (conj (E w))) = w)
    (hbound : ∀ r : ℝ, ∃ s : ℝ, ∀ x y : ℂ,
      (x, y) ∈ saturation ((Tantibar c)^[10]) ((Tantibar (conj c))^[10])
        (fun w => E w) E.source → ‖x‖ ≤ r → ‖y‖ ≤ s) :
    ∀ w ∈ E.source, Escapes c w → Escapes (conj c) (E w) := by
  let C := saturation ((Tantibar c)^[10]) ((Tantibar (conj c))^[10])
    (fun w => E w) E.source
  have hT : MapsTo (Prod.map ((Tantibar c)^[10]) ((Tantibar (conj c))^[10])) C C :=
    mapsTo_saturation (continuous_tantibar_iterate c 10)
      (continuous_tantibar_iterate (conj c) 10)
  have hgraphC : ∀ w ∈ E.source, (w, E w) ∈ C :=
    fun w hw => graph_mem_saturation _ _ (fun w => E w) hw
  have hRmem : ∀ w ∈ E.source, conj (E w) ∈ E.source := by
    intro w hw
    have hy := E.map_source hw
    rw [hEt] at hy
    obtain ⟨u, hu, heu⟩ := hy
    rw [← heu, Complex.conj_conj]
    exact hu
  intro w hw hwe
  by_contra hn
  have hRn : ¬ Escapes c (conj (E w)) := fun he =>
    hn (escapes_conjParam_iff.mpr he)
  have hEn := not_escapes_snd_of_mem hT hbound (hgraphC _ (hRmem w hw)) hRn
  have hback : Escapes (conj c) (E (conj (E w))) :=
    escapes_conjParam_iff.mpr (by rw [hEi w hw]; exact hwe)
  exact hEn hback

/-- The saturation bound on the whole source is sufficient for the frozen witnesses. -/
theorem BasinConjugacy.witnesses_of_saturation_bound (h : BasinConjugacy c z U E)
    (hbound : ∀ r : ℝ, ∃ s : ℝ, ∀ x y : ℂ,
      (x, y) ∈ saturation ((Tantibar c)^[10]) ((Tantibar (conj c))^[10])
        (fun w => E w) E.source → ‖x‖ ≤ r → ‖y‖ ≤ s) :
    ∃ P Q₁ Q₂ : Polynomial ℂ, 0 < Q₁.natDegree ∧ Q₁.natDegree = Q₂.natDegree ∧
      (∀ w : ℂ, (Tantibar c)^[10] (Q₁.eval w) = Q₁.eval (P.eval w)) ∧
      (∀ w : ℂ, (Tantibar (conj c))^[10] (Q₂.eval w) = Q₂.eval (P.eval w)) := by
  obtain ⟨hclU, hSc, hEt, hEa, hEsa, hEU, hEz, hEi, hEc⟩ := h.conjugacy_props
  obtain ⟨⟨bF, hbF⟩, -⟩ := exists_isBoettcher_pair h.injective h.converges
  exact h.witnesses_of_preserves_escapes hbF E.open_source
    (hclU (frontier_subset_closure h.basin_props.2.2.2.2.1)) Subset.rfl
    (preserves_escapes_of_saturation_bound hEt hEi hbound)

end Submission.Obl.symmetric_basin_polynomial_correspondence
