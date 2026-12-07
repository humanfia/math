import Submission.Port.RealIrreducible
import Mathlib
import Submission.Obl.parabolic_characteristic_component_properties.ComponentCover

open Set Filter Topology Function Metric

namespace Submission.Obl.parabolic_basin_covering_of_jordan

/-- Continue a polynomial inverse over a convex domain containing no critical values. -/
lemma polynomial_inverse_on_convex {p : Polynomial ℂ} {D : Set ℂ} {a b : ℂ}
    (hDo : IsOpen D) (hDc : Convex ℝ D) (ha : a ∈ D) (hb : p.eval b = a)
    (hcrit : ∀ w : ℂ, p.eval w ∈ D → p.derivative.eval w ≠ 0) :
    ∃ g : ℂ → ℂ, g a = b ∧ DifferentiableOn ℂ g D ∧
      ∀ w ∈ D, p.eval (g w) = w := by
  classical
  let : ContractibleSpace D := hDc.contractibleSpace ⟨a, ha⟩
  let : LocallyPathConnectedSpace D := hDo.isOpenEmbedding_subtypeVal.locallyPathConnectedSpace
  let i : C(D, ℂ) := ⟨Subtype.val, continuous_subtype_val⟩
  have hr : ∀ w : D, i w ∈ (p.eval '' {w | p.derivative.eval w = 0})ᶜ := by
    intro w
    rintro ⟨v, hv, hvw⟩
    change p.eval v = (w : ℂ) at hvw
    apply hcrit v (by rw [hvw]; exact w.property)
    exact hv
  obtain ⟨l, ⟨hla, hle⟩, _⟩ := p.isCoveringMapOn_eval.existsUnique_continuousMap_lifts
    i (a₀ := ⟨a, ha⟩) (e₀ := b) hb hr
  let g : ℂ → ℂ := fun w => if hw : w ∈ D then l ⟨w, hw⟩ else b
  have hg (w : ℂ) (hw : w ∈ D) : g w = l ⟨w, hw⟩ := dite_eq_left hw
  have hgc : ContinuousOn g D := by
    rw [continuousOn_iff_continuous_domRestrict]
    convert l.continuous using 1
    ext w
    exact hg w w.property
  have hge : ∀ w ∈ D, p.eval (g w) = w := by
    intro w hw
    rw [hg w hw]
    exact congrFun hle ⟨w, hw⟩
  refine ⟨g, by rw [hg a ha]; exact hla, ?_, hge⟩
  apply parabolic_characteristic_component_properties.differentiableOn_lift hDo hgc
    differentiableOn_id p.differentiable hge
  intro w hw
  rw [Polynomial.deriv]
  exact hcrit _ (by rw [hge w hw]; exact hw)

end Submission.Obl.parabolic_basin_covering_of_jordan
