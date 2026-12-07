import Submission.Port.RealIrreducible
import Submission.Obl.equator_fatou_free_points_accumulate.Dynamics
import Submission.Obl.equator_fatou_free_points_accumulate.Repelling
import Submission.Obl.parabolic_characteristic_component_properties
import Submission.Obl.continued_equator_contains_critical_tail.Reflection

open Set Filter Topology Function
open LeanEval.ComplexAnalysis
open Submission.Obl.parabolic_characteristic_component_properties

namespace Submission.Obl.equator_fatou_free_points_accumulate

/-- The accumulation statement reduces to disjoint Fatou closures and the
separation assertion of o070. No perfection, crossing-count, or local
connectivity assertion is needed in this reduction. -/
theorem equator_accumulation_of_disjoint_closures_and_separation
    {c z : ℂ} {Ψ : ℂ → ℂ} {R : ℝ}
    (h_inj : Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (hfix : (Tantibar c)^[5] z = z)
    (hper : ∀ n : ℕ, 0 < n → n < 5 → (Tantibar c)^[n] z ≠ z)
    (hd1 : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (hcrit : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z))
    (hΨ : DifferentiableOn ℂ Ψ {ξ : ℂ | ξ.re < -R})
    (hΨi : InjOn Ψ {ξ : ℂ | ξ.re < -R})
    (hΨlim : Tendsto Ψ (cocompact ℂ ⊓ 𝓟 {ξ : ℂ | ξ.re < -R}) (𝓝 z))
    (hfilled : ∀ x : ℝ, x < -R → Ψ (x : ℂ) ∈ filledSet c)
    (hdis : ∀ v ∈ interior (filledSet c), ∀ w ∈ interior (filledSet c),
      connectedComponentIn (interior (filledSet c)) v ≠
        connectedComponentIn (interior (filledSet c)) w →
      Disjoint (closure (connectedComponentIn (interior (filledSet c)) v))
        (closure (connectedComponentIn (interior (filledSet c)) w)))
    (hsep : ∀ C : Set ℂ, C ⊆ filledSet c → IsPreconnected C →
      (∃ w : ℂ, w ∈ C ∧ w ∈ connectedComponentIn (interior
        {w : ℂ | Tendsto (fun n : ℕ => (Tantibar c)^[10 * n] w) atTop (𝓝 z)}) c) →
      (∃ x : ℝ, x < -R ∧ Ψ (x : ℂ) ∈ C) → z ∈ C) :
    ∀ X : ℝ, ∃ b : ℝ, b < X ∧ ∃ᶠ x in 𝓝[≠] b,
      x < -R - 1 ∧ ∀ v ∈ interior (filledSet c),
        Ψ (x : ℂ) ∉ closure (connectedComponentIn (interior (filledSet c)) v) := by
  have hlim : Tendsto (fun x : ℝ => Ψ (x : ℂ)) atBot (𝓝 z) :=
    hΨlim.comp (Submission.Obl.continued_equator_contains_critical_tail.real_axis_atBot R)
  obtain ⟨U, hUeq, hcU, hUo, hUc, hUb, hzfr, hUF⟩ :=
    Submission.parabolic_characteristic_component_properties c z h_inj hfix hper hd1 hd2 hcrit
  have hBsubset : {w : ℂ | Tendsto (fun n : ℕ => (Tantibar c)^[10 * n] w) atTop (𝓝 z)} ⊆
      filledSet c := by
    rw [← basin_returnMap]
    exact basin_subset_filledSet c z
  have hUΩ : U ⊆ interior (filledSet c) := by
    rw [hUeq]
    exact (connectedComponentIn_subset _ _).trans (interior_mono hBsubset)
  have hcΩ : c ∈ interior (filledSet c) := hUΩ hcU
  let V := connectedComponentIn (interior (filledSet c)) c
  have hUV : U ⊆ V := hUc.isPreconnected.subset_connectedComponentIn hcU hUΩ
  have hzV : z ∈ closure V := (closure_mono hUV) (frontier_subset_closure hzfr)
  have hznot : z ∉ V := fun hz => parabolic_not_mem_interior_filledSet hfix hd1 hd2
    (connectedComponentIn_subset _ _ hz)
  have hcV : c ∈ V := mem_connectedComponentIn hcΩ
  have havoid : ∀ x < -R - 1, Ψ (x : ℂ) ∉ closure V := by
    intro x hx hcl
    have hxR : x < -R := by linarith
    have hconn : IsPreconnected (insert (Ψ (x : ℂ)) V) :=
      isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _)
        (insert_subset hcl subset_closure)
    have hsubset : insert (Ψ (x : ℂ)) V ⊆ filledSet c :=
      insert_subset (hfilled x hxR) ((connectedComponentIn_subset _ _).trans interior_subset)
    have hzC := hsep (insert (Ψ (x : ℂ)) V) hsubset hconn
      ⟨c, mem_insert_of_mem _ hcV, hUeq ▸ hcU⟩ ⟨x, hxR, mem_insert _ _⟩
    rcases hzC with h | h
    · exact repelling_ne_limit hΨ hΨi hlim (x : ℂ) (by simpa using hxR) h.symm
    · exact hznot h
  exact equator_accumulation_of_disjoint_closures_and_tail_exclusion hΨ hdis
    (excludes_component_tails_of_limit hcΩ hzV hlim hdis havoid)

end Submission.Obl.equator_fatou_free_points_accumulate
