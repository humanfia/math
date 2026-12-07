import Submission.Port.RealIrreducible
import Mathlib

open Set Topology Function

namespace Submission.Obl.parabolic_characteristic_component_properties

lemma isClosed_restrict_component {S V : Set ℂ} {a : ℂ}
    (ha : a ∈ S) (hV : V ⊆ S) :
    IsClosed ((Subtype.val : V → ℂ) ⁻¹' connectedComponentIn S a) := by
  have hc : IsClosed ((Subtype.val : S → ℂ) ⁻¹' connectedComponentIn S a) := by
    rw [connectedComponentIn_eq_image ha,
      Set.preimage_image_eq _ Subtype.val_injective]
    exact isClosed_connectedComponent
  exact hc.preimage (continuous_inclusion hV)

/-- A closed finite-fiber local homeomorphism restricts to a covering on an invariant component.
The backward-invariance hypothesis makes the component closed relative to its own preimage. -/
lemma covering_component {F : ℂ → ℂ} {S : Set ℂ} {a : ℂ}
    (hS : IsOpen S) (ha : a ∈ S) (hF : Continuous F) (hc : IsClosedMap F)
    (hfin : ∀ y : ℂ, (F ⁻¹' {y}).Finite)
    (hback : F ⁻¹' S ⊆ S)
    (hm : MapsTo F (connectedComponentIn S a) (connectedComponentIn S a))
    (hloc : IsLocalHomeomorphOn F (connectedComponentIn S a)) :
    IsCoveringMap (fun w : connectedComponentIn S a =>
      (⟨F w, hm w.property⟩ : connectedComponentIn S a)) := by
  let U := connectedComponentIn S a
  have ho : IsOpen U := hS.connectedComponentIn
  have hsub : U ⊆ F ⁻¹' U := hm
  have hclosed : IsClosed ((Subtype.val : (F ⁻¹' U) → ℂ) ⁻¹' U) :=
    isClosed_restrict_component ha fun w hw =>
      @hback w ((connectedComponentIn_subset S a) (show F w ∈ U from hw))
  have hi : IsClosedMap (inclusion hsub) :=
    (Topology.IsClosedEmbedding.inclusion hsub hclosed).isClosedMap
  let G : U → U := fun w => ⟨F w, hm w.property⟩
  have hGc : IsClosedMap G := (hc.restrictPreimage U).comp hi
  have hGcont : Continuous G := (hF.comp continuous_subtype_val).subtype_mk _
  have hGlocal : IsLocalHomeomorph G := by
    have hg : IsLocalHomeomorph (Subtype.val : U → ℂ) :=
      ho.isOpenEmbedding_subtypeVal.isLocalHomeomorph
    have hcomp : IsLocalHomeomorph ((Subtype.val : U → ℂ) ∘ G) := by
      apply isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.mpr
      exact hloc.comp hg.isLocalHomeomorphOn (fun w _ => w.property)
    exact hcomp.of_comp hg hGcont
  apply isCoveringMap_iff_isCoveringMapOn_univ.mpr
  apply hGc.isCoveringMapOn_of_isLocalHomeomorphOn
  · intro y _
    apply (hfin (y : ℂ)).of_injOn (f := fun w : U => (w : ℂ))
    · intro w hw
      exact congrArg Subtype.val hw
    · exact Subtype.val_injective.injOn
  · exact hGlocal.isLocalHomeomorphOn

/-- Holomorphicity of a continuous lift through a map with nonzero derivative. -/
lemma differentiableOn_lift {F g L : ℂ → ℂ} {V : Set ℂ}
    (hV : IsOpen V) (hL : ContinuousOn L V) (hg : DifferentiableOn ℂ g V)
    (hF : Differentiable ℂ F) (hEq : ∀ x ∈ V, F (L x) = g x)
    (hne : ∀ x ∈ V, deriv F (L x) ≠ 0) : DifferentiableOn ℂ L V := by
  intro x hx
  have hA := hF.analyticAt (L x)
  let I := hA.hasStrictDerivAt.localInverse _ _ _ (hne x hx)
  have hI : AnalyticAt ℂ I (g x) := by
    rw [← hEq x hx]
    exact hA.analyticAt_localInverse (hne x hx)
  have hLc : ContinuousAt L x := hL.continuousAt (hV.mem_nhds hx)
  have he : (fun y => I (g y)) =ᶠ[𝓝 x] L := by
    filter_upwards [hV.mem_nhds hx,
      hLc.eventually (hA.hasStrictDerivAt.eventually_left_inverse (hne x hx))] with y hy hleft
    rwa [hEq y hy] at hleft
  exact ((hI.differentiableAt.comp x (hg.differentiableAt (hV.mem_nhds hx))).congr_of_eventuallyEq
    he.symm).differentiableWithinAt

lemma polynomial_covering_component {p : Polynomial ℂ} {S : Set ℂ} {a : ℂ}
    (hS : IsOpen S) (ha : a ∈ S)
    (hback : p.eval ⁻¹' S ⊆ S)
    (hm : MapsTo p.eval (connectedComponentIn S a) (connectedComponentIn S a))
    (hcrit : ∀ w ∈ connectedComponentIn S a, p.derivative.eval w ≠ 0) :
    IsCoveringMap (fun w : connectedComponentIn S a =>
      (⟨p.eval w, hm w.property⟩ : connectedComponentIn S a)) := by
  refine covering_component hS ha p.continuous p.isClosedMap_eval ?_ hback hm ?_
  · intro y
    have hp : p ≠ Polynomial.C y := by
      intro he
      have h := hcrit a (mem_connectedComponentIn ha)
      simpa [he] using h
    simpa only [Polynomial.preimage_eval_singleton hp] using
      Polynomial.rootSet_finite (p - Polynomial.C y) ℂ
  · intro w hw
    exact ⟨_, ((p.hasStrictDerivAt w).hasStrictFDerivAt_equiv (hcrit w hw)).mem_toOpenPartialHomeomorph_source,
      by simp⟩

end Submission.Obl.parabolic_characteristic_component_properties
