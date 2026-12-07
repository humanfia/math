import Submission.Port.RealIrreducible
import Submission.Obl.parabolic_basin_jordan_boundary.InverseLimits
import Submission.Obl.parabolic_characteristic_component_properties.ComponentCover

open Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis

namespace Submission.Obl.parabolic_basin_jordan_boundary

lemma critical_evenPolynomial_value_mem_criticalTail {c w : ℂ} {n : ℕ}
    (hw : (evenPolynomial c n).derivative.eval w = 0) :
    (evenPolynomial c n).eval w ∈ criticalTail c := by
  have he : (fun w => (evenPolynomial c n).eval w) = (Tantibar c)^[2 * n] :=
    funext (eval_evenPolynomial c n)
  have hder : deriv ((Tantibar c)^[2 * n]) w = 0 := by
    rw [← he, Polynomial.deriv]
    exact hw
  obtain ⟨j, hj, hj0⟩ := critical_even_iterate_hits_zero hder
  have hjn : j + 1 ≤ 2 * n := by omega
  have hc : (Tantibar c)^[j + 1] w = c := by
    rw [Function.iterate_succ_apply', hj0]
    simp [Tantibar]
  refine ⟨2 * n - (j + 1), ?_⟩
  rw [eval_evenPolynomial]
  change (Tantibar c)^[2 * n - (j + 1)] c = (Tantibar c)^[2 * n] w
  calc
    _ = (Tantibar c)^[2 * n - (j + 1)] ((Tantibar c)^[j + 1] w) :=
      congrArg ((Tantibar c)^[2 * n - (j + 1)]) hc.symm
    _ = _ := by rw [← Function.iterate_add_apply, Nat.sub_add_cancel hjn]

/-- A polynomial has a holomorphic inverse on a ball avoiding its critical values,
with any prescribed preimage of a point of the disk as base point. -/
lemma polynomial_inverse_on_ball_at (p : Polynomial ℂ) {z w a : ℂ} {r : ℝ}
    (_hr : 0 < r) (hw : w ∈ ball z r) (ha : p.eval a = w)
    (hcrit : ∀ w : ℂ, p.eval w ∈ ball z r → p.derivative.eval w ≠ 0) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball z r) ∧ g w = a ∧
      (∀ w ∈ ball z r, p.eval (g w) = w) ∧ InjOn g (ball z r) := by
  classical
  let D := ball z r
  have hDo : IsOpen D := isOpen_ball
  have hz : w ∈ D := hw
  let : ContractibleSpace D := (convex_ball z r).contractibleSpace ⟨w, hz⟩
  let : LocallyPathConnectedSpace D := hDo.isOpenEmbedding_subtypeVal.locallyPathConnectedSpace
  have hcovOn : IsCoveringMapOn p.eval D := p.isCoveringMapOn_eval.mono (by
    intro w hw
    rintro ⟨v, hv, rfl⟩
    exact hcrit v hw hv)
  have hcov := hcovOn.isCoveringMap_restrictPreimage
  let zD : D := ⟨w, hz⟩
  let aA : p.eval ⁻¹' D := ⟨a, by change p.eval a ∈ D; rw [ha]; exact hz⟩
  have hbase : D.restrictPreimage p.eval aA = (ContinuousMap.id D) zD :=
    Subtype.ext ha
  obtain ⟨L, ⟨hLa, hLe⟩, _⟩ :=
    hcov.existsUnique_continuousMap_lifts (ContinuousMap.id D) zD aA hbase
  let g : ℂ → ℂ := fun w => if hw : w ∈ D then (L ⟨w, hw⟩ : ℂ) else 0
  have hge (w : ℂ) (hw : w ∈ D) : g w = (L ⟨w, hw⟩ : ℂ) := dite_eq_left hw
  have hgc : ContinuousOn g D := by
    rw [continuousOn_iff_continuous_domRestrict]
    convert continuous_subtype_val.comp L.continuous using 1
    ext w
    exact hge w w.property
  have hgi : ∀ w ∈ D, p.eval (g w) = w := by
    intro w hw
    rw [hge w hw]
    exact congrArg Subtype.val (congrFun hLe ⟨w, hw⟩)
  refine ⟨g, ?_, ?_, hgi, ?_⟩
  · apply parabolic_characteristic_component_properties.differentiableOn_lift hDo hgc
      differentiableOn_id (Polynomial.differentiable p) hgi
    intro w hw
    rw [Polynomial.deriv]
    exact hcrit (g w) (by rw [hgi w hw]; exact hw)
  · rw [hge w hz]
    exact congrArg Subtype.val hLa
  · intro x hx y hy hxy
    have hh := congrArg p.eval hxy
    rwa [hgi x hx, hgi y hy] at hh

/-- The centered version of `polynomial_inverse_on_ball_at`. -/
lemma polynomial_inverse_on_ball (p : Polynomial ℂ) {z a : ℂ} {r : ℝ}
    (hr : 0 < r) (ha : p.eval a = z)
    (hcrit : ∀ w : ℂ, p.eval w ∈ ball z r → p.derivative.eval w ≠ 0) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball z r) ∧ g z = a ∧
      (∀ w ∈ ball z r, p.eval (g w) = w) ∧ InjOn g (ball z r) :=
  polynomial_inverse_on_ball_at p hr (mem_ball_self hr) ha hcrit

lemma even_iterate_inverse_on_ball {c z a : ℂ} {r : ℝ} (n : ℕ)
    (hr : 0 < r) (ha : (Tantibar c)^[2 * n] a = z)
    (hball : Disjoint (ball z r) (criticalTail c)) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball z r) ∧ g z = a ∧
      (∀ w ∈ ball z r, (Tantibar c)^[2 * n] (g w) = w) ∧ InjOn g (ball z r) := by
  obtain ⟨g, hgd, hga, hgi, hgj⟩ := polynomial_inverse_on_ball (evenPolynomial c n) hr
    ((eval_evenPolynomial c n a).trans ha) (by
      intro w hw hcrit
      exact Set.disjoint_left.mp hball hw (critical_evenPolynomial_value_mem_criticalTail hcrit))
  refine ⟨g, hgd, hga, ?_, hgj⟩
  intro w hw
  simpa only [eval_evenPolynomial] using hgi w hw

end Submission.Obl.parabolic_basin_jordan_boundary
