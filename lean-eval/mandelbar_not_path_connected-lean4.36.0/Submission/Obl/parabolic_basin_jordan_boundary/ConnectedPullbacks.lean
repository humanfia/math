import Submission.Port.RealIrreducible
import Submission.Obl.parabolic_basin_jordan_boundary.UniformShrinking

open Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis

namespace Submission.Obl.parabolic_basin_jordan_boundary

/-- A connected lift stays on the inverse sheet determined by any one of its points. -/
lemma inverse_eq_on_preconnected (p : Polynomial ℂ) {D C : Set ℂ} {g : ℂ → ℂ} {a : ℂ}
    (hC : IsPreconnected C) (ha : a ∈ C)
    (hPC : MapsTo p.eval C D) (hg : ContinuousOn g D)
    (hinv : ∀ w ∈ D, p.eval (g w) = w) (hga : g (p.eval a) = a)
    (hcrit : ∀ w : ℂ, p.eval w ∈ D → p.derivative.eval w ≠ 0) :
    ∀ w ∈ C, g (p.eval w) = w := by
  let : PreconnectedSpace C := Subtype.preconnectedSpace hC
  have hcovOn : IsCoveringMapOn p.eval D := p.isCoveringMapOn_eval.mono (by
    intro w hw
    rintro ⟨v, hv, rfl⟩
    exact hcrit v hw hv)
  have hcov := hcovOn.isCoveringMap_restrictPreimage
  let G₁ : C → p.eval ⁻¹' D := fun w => ⟨g (p.eval w), by
    change p.eval (g (p.eval w)) ∈ D
    rw [hinv _ (hPC w.property)]
    exact hPC w.property⟩
  let G₂ : C → p.eval ⁻¹' D := fun w => ⟨w, hPC w.property⟩
  have hG₁ : Continuous G₁ := by
    apply Continuous.subtype_mk
    exact hg.comp_continuous (p.continuous.comp continuous_subtype_val)
      (fun w => hPC w.property)
  have hG₂ : Continuous G₂ := continuous_subtype_val.subtype_mk _
  have hcomp : D.restrictPreimage p.eval ∘ G₁ = D.restrictPreimage p.eval ∘ G₂ := by
    funext w
    exact Subtype.ext (hinv _ (hPC w.property))
  have hbase : G₁ ⟨a, ha⟩ = G₂ ⟨a, ha⟩ := Subtype.ext hga
  have he := hcov.eq_of_comp_eq hG₁ hG₂ hcomp ⟨a, ha⟩ hbase
  intro w hw
  exact congrArg Subtype.val (congrFun he ⟨w, hw⟩)

/-- Every connected subset of a deep pullback of a disc has small diameter,
provided the disc avoids the critical orbit and meets the escaping set. -/
lemma preconnected_pullbacks_uniformly_shrink {c w : ℂ} {r : ℝ}
    (hr : 0 < r) (hw : w ∈ frontier (filledJulia c))
    (hball : Disjoint (ball w r) (criticalTail c)) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ C : Set ℂ, IsPreconnected C →
      MapsTo ((Tantibar c)^[2 * n]) C (closedBall w (r / 2)) →
      ∀ x ∈ C, ∀ y ∈ C, dist x y < ε := by
  have houtside : (ball w r ∩ (filledJulia c)ᶜ).Nonempty := by
    have hwcl : w ∈ closure (filledJulia c)ᶜ := by rw [closure_compl]; exact hw.2
    obtain ⟨v, hv, hdist⟩ := Metric.mem_closure_iff.mp hwcl r hr
    exact ⟨v, by simpa only [mem_ball, dist_comm] using hdist, hv⟩
  have hED : closedBall w (r / 2) ⊆ ball w r := closedBall_subset_ball (half_lt_self hr)
  obtain ⟨N, hN⟩ := inverse_branches_uniformly_shrink isOpen_ball
    (convex_ball w r).isPreconnected isBounded_ball houtside (isCompact_closedBall _ _) hED hε
  refine ⟨N, fun n hn C hC hmap x hx y hy => ?_⟩
  let p := evenPolynomial c n
  have hcrit : ∀ v : ℂ, p.eval v ∈ ball w r → p.derivative.eval v ≠ 0 := by
    intro v hv hzero
    exact Set.disjoint_left.mp hball hv (critical_evenPolynomial_value_mem_criticalTail hzero)
  obtain ⟨g, hg, hga, hinv, -⟩ := polynomial_inverse_on_ball_at p hr
    (hED (hmap hx)) (eval_evenPolynomial c n x) hcrit
  have hPC : MapsTo p.eval C (ball w r) := by
    intro v hv
    simpa only [p, eval_evenPolynomial] using hED (hmap hv)
  have hbase : g (p.eval x) = x := by rw [eval_evenPolynomial]; exact hga
  have heq := inverse_eq_on_preconnected p hC hx hPC hg.continuousOn hinv hbase hcrit
  have hi : ∀ v ∈ ball w r, (Tantibar c)^[2 * n] (g v) = v := by
    intro v hv
    simpa only [p, eval_evenPolynomial] using hinv v hv
  have hsmall := hN n hn g hg hi _ (hmap hx) _ (hmap hy)
  have hex : g ((Tantibar c)^[2 * n] x) = x := by
    simpa only [p, eval_evenPolynomial] using heq x hx
  have hey : g ((Tantibar c)^[2 * n] y) = y := by
    simpa only [p, eval_evenPolynomial] using heq y hy
  simpa only [hex, hey] using hsmall

/-- A single size bound for the terminal image suffices uniformly over a compact
part of the Julia set disjoint from the closed critical orbit. -/
lemma small_preconnected_pullbacks_over_compact {c : ℂ} {E : Set ℂ}
    (hE : IsCompact E) (hEJ : E ⊆ frontier (filledJulia c))
    (hEP : Disjoint E (closure (criticalTail c))) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ,
      ∀ n ≥ N, ∀ C : Set ℂ, IsPreconnected C → ∀ a ∈ C,
        (Tantibar c)^[2 * n] a ∈ E →
        (∀ v ∈ C, dist ((Tantibar c)^[2 * n] v) ((Tantibar c)^[2 * n] a) ≤ δ) →
        ∀ x ∈ C, ∀ y ∈ C, dist x y < ε := by
  classical
  obtain ⟨r, hr, hthick⟩ := hE.exists_thickening_subset_open
    isClosed_closure.isOpen_compl (Set.disjoint_left.mp hEP)
  have hball (w : E) : Disjoint (ball (w : ℂ) r) (criticalTail c) := by
    apply Set.disjoint_left.mpr
    intro v hv hvP
    exact hthick (ball_subset_thickening w.property r hv) (subset_closure hvP)
  refine ⟨r / 4, by positivity, fun ε hε => ?_⟩
  choose N hN using fun w : E =>
    preconnected_pullbacks_uniformly_shrink hr (hEJ w.property) (hball w) hε
  have hcover : E ⊆ ⋃ w : E, ball (w : ℂ) (r / 4) := by
    intro w hw
    exact mem_iUnion.mpr ⟨⟨w, hw⟩, mem_ball_self (by positivity)⟩
  obtain ⟨s, hs⟩ := hE.elim_finite_subcover (fun w : E => ball (w : ℂ) (r / 4))
    (fun _ => isOpen_ball) hcover
  refine ⟨s.sup N, fun n hn C hC a ha haE hsmall x hx y hy => ?_⟩
  obtain ⟨w, hws, haw⟩ := mem_iUnion₂.mp (hs haE)
  apply hN w n ((Finset.le_sup hws).trans hn) C hC _ x hx y hy
  intro v hv
  apply mem_closedBall.mpr
  have hvd := hsmall v hv
  have had := mem_ball.mp haw
  exact (dist_triangle _ ((Tantibar c)^[2 * n] a) (w : ℂ)).trans (by linarith)

end Submission.Obl.parabolic_basin_jordan_boundary
