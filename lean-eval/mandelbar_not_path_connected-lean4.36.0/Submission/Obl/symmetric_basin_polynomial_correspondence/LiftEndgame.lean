import Submission.Port.RealIrreducible
import Submission.Obl.symmetric_basin_polynomial_correspondence.SaturationEndgame
import Submission.Obl.polynomial_semiconjugacy_exterior_chart
import Submission.Obl.exterior_parametrization_saturation_bound

namespace Submission.Obl.symmetric_basin_polynomial_correspondence

open Set Filter Topology Function
open LeanEval.ComplexAnalysis
open scoped ComplexConjugate
open Submission.Obl.basin_graph_saturation_local_equations
open Submission.Obl.root_parabolic_basin_boettcher (Escapes)

variable {c z : ℂ} {U : Set ℂ} {E : OpenPartialHomeomorph ℂ ℂ}

/-- A common entire lift with polynomial dynamics gives the witnesses without any
polynomial-like collar assumption. The exterior chart bounds the saturation, and the
involution converts preservation of nonescaping points into preservation of escaping ones. -/
theorem BasinConjugacy.witnesses_of_entire_polynomial_lift (h : BasinConjugacy c z U E)
    (H : Polynomial ℂ) (hH : 2 ≤ H.natDegree) (p q : ℂ → ℂ)
    (hp : Differentiable ℂ p) (hq : Differentiable ℂ q)
    (hpne : ∃ t : ℂ, p t ≠ p 0)
    (hpH : ∀ t : ℂ, p (H.eval t) = (Tantibar c)^[10] (p t))
    (hqH : ∀ t : ℂ, q (H.eval t) = (Tantibar (conj c))^[10] (q t))
    (hgraph : ∀ w ∈ E.source, ∃ t : ℂ, p t = w ∧ q t = E w) :
    ∃ P Q₁ Q₂ : Polynomial ℂ, 0 < Q₁.natDegree ∧ Q₁.natDegree = Q₂.natDegree ∧
      (∀ w : ℂ, (Tantibar c)^[10] (Q₁.eval w) = Q₁.eval (P.eval w)) ∧
      (∀ w : ℂ, (Tantibar (conj c))^[10] (Q₂.eval w) = Q₂.eval (P.eval w)) := by
  obtain ⟨d, R, b, g, hd, hR, hg, hb, hbg, hpow⟩ :=
    Submission.polynomial_semiconjugacy_exterior_chart c H hH p hp hpH
  obtain ⟨hcU, hUo, hUc, hUb, hzU, hUmap⟩ := h.basin_props
  have hbound := Submission.exterior_parametrization_saturation_bound c U E.source
    hUo ⟨c, hcU⟩ hUb hUmap p q H.eval (fun w => E w) b g hp hpne hq.continuous
    hpH hqH hgraph d hd R hR hg hb hbg hpow
  exact h.witnesses_of_saturation_bound hbound

end Submission.Obl.symmetric_basin_polynomial_correspondence
