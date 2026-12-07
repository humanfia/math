import Submission.Port.RealIrreducible
import Mathlib
import ChallengeDeps
import Submission.Seed.Mandelbar.SecondIterate
import Submission.Obl.symmetric_basin_petal_gluing
set_option linter.unusedVariables false

/-!
# `Submission.fatou_reflection_extension_rigidity`

Chart injectivity makes the petal reflection an involution commuting with the odd return.
The identity principle extends its involution and even-return conjugacy to the connected domain.
The accepted reflection constructor then packages the analytic extension and its reflected inverse.
-/

namespace Submission.Obl.fatou_reflection_extension_rigidity

open Set Filter Topology
open scoped ComplexConjugate
open LeanEval.ComplexAnalysis

/-- Reflection in an injective chart is an involution on the chart source. -/
theorem petal_involution (p : OpenPartialHomeomorph ℂ ℂ) (h : ℂ → ℂ)
    (hm : MapsTo (fun w => conj (h w)) p.source p.source)
    (he : ∀ w ∈ p.source, p (conj (h w)) = conj (p w))
    (w : ℂ) (hw : w ∈ p.source) : conj (h (conj (h w))) = w := by
  apply p.injOn (hm (hm hw)) hw
  rw [he _ (hm hw), he _ hw, Complex.conj_conj]

/-- Conjugation commutes with the normalized antiholomorphic half-translation. -/
theorem petal_commutes (p : OpenPartialHomeomorph ℂ ℂ) (h T : ℂ → ℂ)
    (hm : MapsTo (fun w => conj (h w)) p.source p.source)
    (he : ∀ w ∈ p.source, p (conj (h w)) = conj (p w))
    (hT : MapsTo T p.source p.source)
    (hpT : ∀ w ∈ p.source, p (T w) = conj (p w) + (1 / 2 : ℂ))
    (w : ℂ) (hw : w ∈ p.source) : conj (h (T w)) = T (conj (h w)) := by
  apply p.injOn (hm (hT hw)) (hT (hm hw))
  rw [he _ (hT hw), hpT _ hw, hpT _ (hm hw), he _ hw]
  simp only [map_add, map_div₀, map_one, map_ofNat, Complex.conj_conj]

/-- Complex conjugation intertwines every iterate at conjugate parameters. -/
theorem conj_iterate (c w : ℂ) (n : ℕ) :
    conj ((Tantibar c)^[n] w) = (Tantibar (conj c))^[n] (conj w) := by
  have hs : Function.Semiconj conj (Tantibar c) (Tantibar (conj c)) :=
    fun z => (Submission.Seed.Mandelbar.tantibar_conj c z).symm
  exact hs.iterate_right n w

/-- The tenth return is holomorphic, being the fifth iterate of the quartic second return. -/
theorem analyticAt_return (c w : ℂ) : AnalyticAt ℂ ((Tantibar c)^[10]) w := by
  rw [show 10 = 2 * 5 from rfl, Submission.Seed.Mandelbar.iterate_two_mul]
  exact ((Polynomial.differentiable (Submission.Seed.Mandelbar.secondIterate c)).iterate 5).analyticAt w

/-- The holomorphic reflection intertwines the tenth returns on the original petal. -/
theorem petal_return_conjugacy (c : ℂ) (p : OpenPartialHomeomorph ℂ ℂ) (h : ℂ → ℂ)
    (hm : MapsTo (fun w => conj (h w)) p.source p.source)
    (he : ∀ w ∈ p.source, p (conj (h w)) = conj (p w))
    (hT : MapsTo ((Tantibar c)^[5]) p.source p.source)
    (hpT : ∀ w ∈ p.source, p ((Tantibar c)^[5] w) = conj (p w) + (1 / 2 : ℂ))
    (w : ℂ) (hw : w ∈ p.source) :
    h ((Tantibar c)^[10] w) = (Tantibar (conj c))^[10] (h w) := by
  have hc := petal_commutes p h ((Tantibar c)^[5]) hm he hT hpT
  have hcomm : conj (h ((Tantibar c)^[10] w)) =
      (Tantibar c)^[10] (conj (h w)) := by
    rw [show 10 = 5 + 5 from rfl, Function.iterate_add_apply, Function.iterate_add_apply]
    rw [hc _ (hT hw), hc _ hw]
  have hh := congrArg conj hcomm
  simpa only [Complex.conj_conj, conj_iterate] using hh

/-- An identity on a nonempty open petal propagates throughout a connected analytic domain. -/
theorem eqOn_of_petal {U P : Set ℂ} {f g : ℂ → ℂ}
    (hU : IsConnected U) (hP : IsOpen P) (hPU : P ⊆ U) (hne : P.Nonempty)
    (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U) (he : EqOn f g P) :
    EqOn f g U := by
  obtain ⟨w, hw⟩ := hne
  apply hf.eqOn_of_preconnected_of_eventuallyEq hg hU.isPreconnected (hPU hw)
  filter_upwards [hP.mem_nhds hw] with v hv using he hv

end Submission.Obl.fatou_reflection_extension_rigidity

theorem Submission.fatou_reflection_extension_rigidity : ∀ (c : ℂ) (U : Set ℂ) (h : ℂ → ℂ) (p : OpenPartialHomeomorph ℂ ℂ), IsOpen U → IsConnected U → Set.MapsTo (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10) U U → p.source ⊆ U → Set.Nonempty p.source → Set.MapsTo (fun w : ℂ => starRingEnd ℂ (h w)) p.source p.source → (∀ w : ℂ, w ∈ p.source → p (starRingEnd ℂ (h w)) = starRingEnd ℂ (p w)) → Set.MapsTo (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 5) p.source p.source → (∀ w : ℂ, w ∈ p.source → p ((Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 5) w) = starRingEnd ℂ (p w) + (1 / 2 : ℂ)) → (∃ H : ℂ → ℂ, AnalyticOnNhd ℂ H U ∧ Set.MapsTo (fun w : ℂ => starRingEnd ℂ (H w)) U U ∧ Set.EqOn H h p.source) → ∃ b : OpenPartialHomeomorph ℂ ℂ, (b.source = U ∧ b.target = (starRingEnd ℂ) '' U ∧ AnalyticOnNhd ℂ (fun w : ℂ => b w) b.source ∧ AnalyticOnNhd ℂ (fun w : ℂ => b.symm w) b.target ∧ (∀ w : ℂ, w ∈ U → starRingEnd ℂ (b (starRingEnd ℂ (b w))) = w) ∧ (∀ w : ℂ, w ∈ U → b ((Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10) w) = Nat.iterate (LeanEval.ComplexAnalysis.Tantibar (starRingEnd ℂ c)) 10 (b w)) ∧ Set.EqOn (fun w : ℂ => b w) h p.source) := by
  intro c U h p hUo hUc hFU hPU hPne hm he hT hpT hH
  obtain ⟨H, hHa, hHm, hHe⟩ := hH
  have hmH : Set.MapsTo (fun w => starRingEnd ℂ (H w)) p.source p.source := by
    intro w hw
    change starRingEnd ℂ (H w) ∈ p.source
    rw [hHe hw]
    exact hm hw
  have heH : ∀ w ∈ p.source, p (starRingEnd ℂ (H w)) = starRingEnd ℂ (p w) := by
    intro w hw
    rw [hHe hw]
    exact he w hw
  have hInv : ∀ w ∈ U, starRingEnd ℂ (H (starRingEnd ℂ (H w))) = w := by
    refine Submission.Obl.fatou_reflection_extension_rigidity.eqOn_of_petal
      hUc p.open_source hPU hPne ?_ (analyticOnNhd_id (𝕜 := ℂ)) ?_
    · intro w hw
      exact (Submission.Obl.symmetric_basin_petal_gluing.analyticAt_conj_comp_conj'
        (hHa _ (hHm hw))).comp (hHa w hw)
    · exact Submission.Obl.fatou_reflection_extension_rigidity.petal_involution p H hmH heH
  have hConj : ∀ w ∈ U,
      H ((LeanEval.ComplexAnalysis.Tantibar c)^[10] w) =
        (LeanEval.ComplexAnalysis.Tantibar (starRingEnd ℂ c))^[10] (H w) := by
    apply Submission.Obl.fatou_reflection_extension_rigidity.eqOn_of_petal
      hUc p.open_source hPU hPne
    · intro w hw
      exact (hHa _ (hFU hw)).comp
        (Submission.Obl.fatou_reflection_extension_rigidity.analyticAt_return c w)
    · intro w hw
      exact (Submission.Obl.fatou_reflection_extension_rigidity.analyticAt_return
        (starRingEnd ℂ c) (H w)).comp (hHa w hw)
    · exact Submission.Obl.fatou_reflection_extension_rigidity.petal_return_conjugacy
        c p H hmH heH hT hpT
  refine ⟨Submission.Obl.symmetric_basin_petal_gluing.ofReflection H U hUo
    hHa.continuousOn (fun w hw => hHm hw) hInv, rfl, rfl, hHa, ?_, hInv, hConj, hHe⟩
  rintro _ ⟨w, hw, rfl⟩
  apply Submission.Obl.symmetric_basin_petal_gluing.analyticAt_conj_comp_conj'
  simpa only [Complex.conj_conj] using hHa w hw
