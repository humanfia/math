import Submission.Port.RealIrreducible
import Submission.Obl.basin_graph_saturation_local_equations.Projection
import Submission.Obl.basin_graph_saturation_local_equations.RegularImages

/-!
# Reduction of the local equations to an entire extension of the conjugacy

If the initial conjugacy agrees on a nonempty open set with an entire function, then that
function semiconjugates the two maps everywhere, the closed forward saturation is exactly its
graph (by density of the forward images of `V`), and `y - Ê x` is a nonvertical global equation.
So the frozen obligation reduces to the analytic continuation of `E` to the whole plane.
-/

namespace Submission.Obl.basin_graph_saturation_local_equations

open Set Filter Topology Function

/-- An entire semiconjugacy that agrees with `E` on `V` has the closed forward saturation of
`graph (E|V)` as its whole graph, as soon as the forward images of `V` are dense. -/
theorem saturation_eq_graph_of_semiconj {F G E Ê : ℂ → ℂ} {V : Set ℂ}
    (hÊ : Continuous Ê) (hEV : EqOn E Ê V) (hconj : Semiconj Ê F G)
    (hdense : Dense (⋃ n : ℕ, F^[n] '' V)) :
    saturation F G E V = {p | p.2 = Ê p.1} := by
  have hclosed : IsClosed {p : ℂ × ℂ | p.2 = Ê p.1} :=
    isClosed_eq continuous_snd (hÊ.comp continuous_fst)
  apply le_antisymm
  · apply closure_minimal _ hclosed
    intro p hp
    obtain ⟨n, hn⟩ := mem_iUnion.mp hp
    obtain ⟨q, ⟨w, hw, rfl⟩, rfl⟩ := hn
    show ((Prod.map F G)^[n] (w, E w)).2 = Ê ((Prod.map F G)^[n] (w, E w)).1
    rw [iterate_prod_map, hEV hw]
    exact ((hconj.iterate_right n) w).symm
  · intro p hp
    have hp' : p = (fun t => (t, Ê t)) p.1 := Prod.ext rfl hp
    have hcont : Continuous (fun t : ℂ => (t, Ê t)) := continuous_id.prodMk hÊ
    have hsub : (fun t : ℂ => (t, Ê t)) '' (⋃ n : ℕ, F^[n] '' V) ⊆
        ⋃ n : ℕ, (Prod.map F G)^[n] '' ((fun w => (w, E w)) '' V) := by
      rintro _ ⟨t, ht, rfl⟩
      obtain ⟨n, w, hw, rfl⟩ := mem_iUnion.mp ht
      refine mem_iUnion.mpr ⟨n, (w, E w), ⟨w, hw, rfl⟩, ?_⟩
      rw [iterate_prod_map, hEV hw]
      exact Prod.ext rfl ((hconj.iterate_right n) w).symm
    have hmem : (fun t : ℂ => (t, Ê t)) p.1 ∈
        closure ((fun t : ℂ => (t, Ê t)) '' (⋃ n : ℕ, F^[n] '' V)) :=
      image_closure_subset_closure_image hcont ⟨p.1, hdense p.1, rfl⟩
    rw [hp']
    exact closure_mono hsub hmem

/-- A closed set which is the graph of an entire function has nonvertical analytic local
equations at all of its points. -/
theorem local_equations_of_eq_graph {C : Set (ℂ × ℂ)} {Ê : ℂ → ℂ}
    (hÊ : Differentiable ℂ Ê) (hC : C = {p | p.2 = Ê p.1}) :
    ∀ p ∈ C, ∃ h : (ℂ × ℂ) → ℂ, AnalyticAt ℂ h p ∧
      (∀ᶠ q in 𝓝 p, q ∈ C ↔ h q = 0) ∧ ¬ ∀ᶠ y in 𝓝 p.2, h (p.1, y) = 0 := by
  intro p _
  refine ⟨fun q => q.2 - Ê q.1,
    analyticAt_snd.sub ((hÊ.analyticAt p.1).comp analyticAt_fst), ?_,
    graph_equation_nonvertical Ê p⟩
  refine Filter.Eventually.of_forall fun q => ?_
  rw [hC]
  exact sub_eq_zero.symm

/-- An entire function agreeing with `E` on a nonempty open subset of the connected domain of
analyticity of `E` agrees with `E` on the whole domain. -/
theorem eqOn_of_entire_of_eqOn_open {E Ê : ℂ → ℂ} {S W : Set ℂ}
    (hS : IsPreconnected S) (hEa : AnalyticOnNhd ℂ E S) (hÊ : Differentiable ℂ Ê)
    (hWo : IsOpen W) (hWS : W ⊆ S) {w₀ : ℂ} (hw₀ : w₀ ∈ W) (hEW : EqOn E Ê W) :
    EqOn E Ê S :=
  hEa.eqOn_of_preconnected_of_eventuallyEq (fun x _ => hÊ.analyticAt x) hS (hWS hw₀)
    (Filter.eventually_of_mem (hWo.mem_nhds hw₀) hEW)

/-- An entire function agreeing with a conjugacy on an invariant nonempty open set is an
entire semiconjugacy. -/
theorem semiconj_of_entire {F G E Ê : ℂ → ℂ} {W : Set ℂ}
    (hF : Differentiable ℂ F) (hG : Differentiable ℂ G) (hÊ : Differentiable ℂ Ê)
    (hWo : IsOpen W) {w₀ : ℂ} (hw₀ : w₀ ∈ W) (hWF : MapsTo F W W)
    (hEW : EqOn E Ê W) (hconj : ∀ w ∈ W, E (F w) = G (E w)) :
    Semiconj Ê F G := by
  have h1 : AnalyticOnNhd ℂ (fun w => Ê (F w)) univ :=
    fun x _ => (hÊ.comp hF).analyticAt x
  have h2 : AnalyticOnNhd ℂ (fun w => G (Ê w)) univ :=
    fun x _ => (hG.comp hÊ).analyticAt x
  have hev : (fun w => Ê (F w)) =ᶠ[𝓝 w₀] fun w => G (Ê w) := by
    filter_upwards [hWo.mem_nhds hw₀] with w hw
    rw [← hEW (hWF hw), ← hEW hw, hconj w hw]
  intro w
  exact h1.eqOn_of_preconnected_of_eventuallyEq h2 isPreconnected_univ (mem_univ w₀) hev
    (mem_univ w)

end Submission.Obl.basin_graph_saturation_local_equations
