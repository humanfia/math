import Submission.Port.RealIrreducible
import Submission.Obl.basin_graph_saturation_local_equations
import Submission.Obl.symmetric_basin_polynomial_correspondence.Endgame

/-!
A local comparison of the two escape-rate functions suffices for the polynomial witnesses.
The accepted access and continuation lemmas supply an entire extension of the conjugacy;
the inherited entire-extension endgame then gives degree-one projections.
-/

namespace Submission.Obl.symmetric_basin_polynomial_correspondence

open Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis
open scoped ComplexConjugate
open Submission.Obl.basin_graph_saturation_local_equations

/-- The hypotheses of the frozen correspondence theorem, bundled for the intermediate steps. -/
structure BasinConjugacy (c z : ℂ) (U : Set ℂ) (E : OpenPartialHomeomorph ℂ ℂ) : Prop where
  injective : Injective (fun n : ℕ => (Tantibar c)^[n] 0)
  period : (Tantibar c)^[5] z = z
  minimal : ∀ n : ℕ, 0 < n → n < 5 → (Tantibar c)^[n] z ≠ z
  multiplier : deriv ((Tantibar c)^[10]) z = 1
  simple : deriv (deriv ((Tantibar c)^[10])) z ≠ 0
  converges : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z)
  basin_def : U = connectedComponentIn (interior {w : ℂ |
    Tendsto (fun n : ℕ => (Tantibar c)^[10 * n] w) atTop (𝓝 z)}) c
  basin_props : c ∈ U ∧ IsOpen U ∧ IsConnected U ∧ Bornology.IsBounded U ∧ z ∈ frontier U ∧
    MapsTo ((Tantibar c)^[10]) U U
  conjugacy_props : closure U ⊆ E.source ∧ IsConnected E.source ∧ E.target = conj '' E.source ∧
    AnalyticOnNhd ℂ (fun w => E w) E.source ∧
    AnalyticOnNhd ℂ (fun w => E.symm w) E.target ∧ (fun w => E w) '' U = conj '' U ∧
    E z = conj z ∧ (∀ w ∈ E.source, conj (E (conj (E w))) = w) ∧
    ∀ w ∈ U, E ((Tantibar c)^[10] w) = (Tantibar (conj c))^[10] (E w)

variable {c z : ℂ} {U : Set ℂ} {E : OpenPartialHomeomorph ℂ ℂ}

/-- A Green-function comparison only near the parabolic point already yields an entire extension.
No polynomial-like collar or algebraic equation is an extra hypothesis of this reduction. -/
theorem BasinConjugacy.entire_extension_of_green_comparison (h : BasinConjugacy c z U E)
    {b : OpenPartialHomeomorph ℂ ℂ} (hb : IsBoettcher c b)
    {V : Set ℂ} (hVo : IsOpen V) (hzV : z ∈ V) (hVES : V ⊆ E.source)
    {A B : ℝ} (hA : 0 < A)
    (hratio : ∀ w ∈ V, A * green c b w ≤ green (conj c) (conjBoettcher b) (E w) ∧
      green (conj c) (conjBoettcher b) (E w) ≤ B * green c b w) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ EqOn (fun w => E w) f E.source := by
  obtain ⟨hcU, hUo, hUc, hUb, hzU, hUmap⟩ := h.basin_props
  obtain ⟨hclU, hSc, hEt, hEa, hEsa, hEU, hEz, hEi, hEc⟩ := h.conjugacy_props
  have hF : Differentiable ℂ ((Tantibar c)^[10]) := by
    simpa using
      Submission.Obl.parabolic_boundary_conjugacy_germs.differentiable_tantibar_ten_mul c 1
  have hG : Differentiable ℂ ((Tantibar (conj c))^[10]) := by
    simpa using
      Submission.Obl.parabolic_boundary_conjugacy_germs.differentiable_tantibar_ten_mul (conj c) 1
  have hU' : U = connectedComponentIn (interior
      (Submission.Obl.parabolic_characteristic_component_properties.basin
        (Submission.Obl.parabolic_characteristic_component_properties.returnMap c) z)) c := by
    simpa only [Submission.Obl.parabolic_characteristic_component_properties.basin_returnMap]
      using h.basin_def
  have hUK : U = connectedComponentIn
      (interior (Submission.Obl.parabolic_basin_jordan_boundary.filledJulia c)) c :=
    Submission.Obl.parabolic_basin_jordan_boundary.basin_component_eq_filledJulia_component
      hU' hcU
  have hUbas : ∀ w ∈ U, Tendsto (fun n : ℕ => ((Tantibar c)^[10])^[n] w) atTop (𝓝 z) := by
    intro w hw
    rw [h.basin_def] at hw
    have hw' := interior_subset (connectedComponentIn_subset _ _ hw)
    simpa only [← Function.iterate_mul, Set.mem_setOf_eq] using hw'
  have hzJ : z ∈ frontier (Submission.Obl.parabolic_basin_jordan_boundary.filledJulia c) :=
    Submission.Obl.parabolic_basin_jordan_boundary.frontier_basin_component_subset_frontier_filledJulia
      hU' hcU hzU
  obtain ⟨δ, hδ, hbox⟩ := box_formula h.injective h.period h.minimal h.multiplier h.simple
    h.converges h.basin_def h.basin_props hclU hEa hEsa hEU hEz hEi hEc hVo hzV hVES hb hA hratio
  obtain ⟨q, hq, r, hr, θ, hθ, hball, hEq⟩ := exists_good_disc h.injective h.period h.minimal
    h.multiplier h.simple h.converges (b' := conjBoettcher b) hb hF hzJ (E := fun w => E w)
    hVo hzV
    (fun ξ hξ => hb.angle_fixed h.injective h.period h.minimal h.multiplier h.simple h.converges
      (not_escapes_of_periodic h.period) hξ)
    (fun ε hε => box_covering h.injective h.period h.minimal h.multiplier h.simple h.converges hb hε)
    ⟨δ, hδ, fun ξ hξ => by
      obtain ⟨θ, hθ, hf⟩ := hbox ξ hξ
      exact ⟨θ, hθ, fun Z hZ hZδ => (hf Z hZ hZδ).2⟩⟩
  have hballS : ball q r ⊆ E.source := hball.trans hVES
  obtain ⟨f, hf, hEf⟩ := exists_entire_extension h.injective h.period h.minimal h.multiplier
    h.simple h.converges hUK hUbas hb hb.conjugate hθ hF hG hr
    (hEa.differentiableOn.mono hballS) hEq
    (fun N => dense_forward_images_of_frontier hb hF hq (half_pos hr) N) hq
  exact ⟨f, hf, eqOn_of_entire_of_eqOn_open hSc.isPreconnected hEa hf isOpen_ball hballS
    (mem_ball_self hr) hEf⟩

/-- The local Green comparison closes the exact polynomial-witness conclusion. -/
theorem BasinConjugacy.witnesses_of_green_comparison (h : BasinConjugacy c z U E)
    {b : OpenPartialHomeomorph ℂ ℂ} (hb : IsBoettcher c b)
    {V : Set ℂ} (hVo : IsOpen V) (hzV : z ∈ V) (hVES : V ⊆ E.source)
    {A B : ℝ} (hA : 0 < A)
    (hratio : ∀ w ∈ V, A * green c b w ≤ green (conj c) (conjBoettcher b) (E w) ∧
      green (conj c) (conjBoettcher b) (E w) ≤ B * green c b w) :
    ∃ P Q₁ Q₂ : Polynomial ℂ, 0 < Q₁.natDegree ∧ Q₁.natDegree = Q₂.natDegree ∧
      (∀ w : ℂ, (Tantibar c)^[10] (Q₁.eval w) = Q₁.eval (P.eval w)) ∧
      (∀ w : ℂ, (Tantibar (conj c))^[10] (Q₂.eval w) = Q₂.eval (P.eval w)) := by
  obtain ⟨f, hf, hEf⟩ := h.entire_extension_of_green_comparison hb hVo hzV hVES hA hratio
  obtain ⟨hcU, hUo, hUc, hUb, hzU, hUmap⟩ := h.basin_props
  obtain ⟨hclU, hSc, hEt, hEa, hEsa, hEU, hEz, hEi, hEc⟩ := h.conjugacy_props
  have hUS : U ⊆ E.source := subset_closure.trans hclU
  exact witnesses_of_entire_extension c U hUo ⟨c, hcU⟩ hUmap (fun w => E w) hEc hEU
    (fun w hw => hEi w (hUS hw)) f hf (fun w hw => (hEf (hUS hw)).symm)

end Submission.Obl.symmetric_basin_polynomial_correspondence
