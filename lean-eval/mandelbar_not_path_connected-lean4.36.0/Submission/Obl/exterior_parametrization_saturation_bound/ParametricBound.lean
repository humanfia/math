import Submission.Port.RealIrreducible
import Submission.Obl.exterior_parametrization_saturation_bound.Bounds
import Submission.Obl.exterior_parametrization_saturation_bound.EntireProper

open Set Filter Topology Function

namespace Submission.Obl.exterior_parametrization_saturation_bound

/-- A proper first coordinate and continuous second coordinate give the
required uniform fibre bound on a parametrized curve. -/
theorem fiber_bound_of_proper_parametrization {p q : ℂ → ℂ}
    (hp : IsProperMap p) (hq : Continuous q) :
    ∀ r : ℝ, ∃ s : ℝ, ∀ t : ℂ, ‖p t‖ ≤ r → ‖q t‖ ≤ s := by
  intro r
  have hK : IsCompact (p ⁻¹' Metric.closedBall (0 : ℂ) r) :=
    hp.isCompact_preimage (isCompact_closedBall _ _)
  obtain ⟨s, hs⟩ := isBounded_iff_forall_norm_le.mp (hK.image hq).isBounded
  exact ⟨s, fun t ht => hs _ ⟨t, mem_closedBall_zero_iff.mpr ht, rfl⟩⟩

/-- A global semiconjugating parametrization with proper first projection
contains the entire closed forward saturation of an initial graph. -/
theorem saturation_bound_of_proper_parametrization {F G H p q e : ℂ → ℂ} {V : Set ℂ}
    (hp : IsProperMap p) (hq : Continuous q)
    (hpH : ∀ t : ℂ, p (H t) = F (p t))
    (hqH : ∀ t : ℂ, q (H t) = G (q t))
    (hgraph : ∀ w ∈ V, ∃ t : ℂ, p t = w ∧ q t = e w) :
    ∀ r : ℝ, ∃ s : ℝ, ∀ x y : ℂ,
      (x, y) ∈ closure (⋃ n : ℕ,
        (Prod.map F G)^[n] '' ((fun w => (w, e w)) '' V)) →
      ‖x‖ ≤ r → ‖y‖ ≤ s := by
  apply fiber_bound_saturation
  have hpIter : ∀ n : ℕ, ∀ t : ℂ, p (H^[n] t) = F^[n] (p t) := by
    intro n t
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply', hpH, ih, iterate_succ_apply']
  have hqIter : ∀ n : ℕ, ∀ t : ℂ, q (H^[n] t) = G^[n] (q t) := by
    intro n t
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply', hqH, ih, iterate_succ_apply']
  intro r
  obtain ⟨s, hs⟩ := fiber_bound_of_proper_parametrization hp hq r
  refine ⟨s, fun n w hw hnorm => ?_⟩
  obtain ⟨t, ht, hte⟩ := hgraph w hw
  rw [← hte, ← hqIter]
  exact hs _ (by simpa only [hpIter, ht] using hnorm)

/-- The monomial exterior coordinate supplies the properness needed in
the preceding criterion. All global continuation data are explicit here. -/
theorem saturation_bound_of_entire_parametrization_exterior
    {c : ℂ} {G H p q e b g : ℂ → ℂ} {V : Set ℂ}
    {d : ℕ} {R : ℝ} (hd : 2 ≤ d) (hR : 1 ≤ R)
    (hp : Differentiable ℂ p) (hne : ∃ w, p w ≠ p 0) (hq : Continuous q)
    (hpH : ∀ t : ℂ, p (H t) = (LeanEval.ComplexAnalysis.Tantibar c)^[10] (p t))
    (hqH : ∀ t : ℂ, q (H t) = G (q t))
    (hgraph : ∀ w ∈ V, ∃ t : ℂ, p t = w ∧ q t = e w)
    (hg : DifferentiableOn ℂ g {w : ℂ | R < ‖w‖})
    (hb : Tendsto (fun w => ‖b w‖) (cocompact ℂ) atTop)
    (heq : ∀ᶠ w in cocompact ℂ, g (b w) = p w)
    (hgpow : ∀ w : ℂ, R < ‖w‖ →
      g (w ^ d) = (LeanEval.ComplexAnalysis.Tantibar c)^[10] (g w))
    {a : ℂ} {ε : ℝ} (hε : 0 < ε)
    (hball : ∀ v : ℂ, ‖v - a‖ < ε → escapeRate c v = 0) :
    ∀ r : ℝ, ∃ s : ℝ, ∀ x y : ℂ,
      (x, y) ∈ closure (⋃ n : ℕ,
        (Prod.map ((LeanEval.ComplexAnalysis.Tantibar c)^[10]) G)^[n] ''
          ((fun w => (w, e w)) '' V)) →
      ‖x‖ ≤ r → ‖y‖ ≤ s := by
  have hproper : IsProperMap p := isProperMap_iff_tendsto_cocompact.mpr
    ⟨hp.continuous, entire_proper_of_exterior_chart hd
      (by norm_num : (2 : ℝ) ^ 10 ≠ 0) hR hp hne hg hb heq (fun w hw => by
        rw [hgpow w hw, escapeRate_iterate]) hε hball⟩
  exact saturation_bound_of_proper_parametrization hproper hq hpH hqH hgraph

end Submission.Obl.exterior_parametrization_saturation_bound
