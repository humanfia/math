import Mathlib
import Submission.Seed.OAI360.Alexandrov
import Submission.Obl.iharm_semiconvex_contact_jets.QuadraticExpansion

noncomputable section
open Set Filter MeasureTheory
open Submission.Seed.OAI360
open scoped Topology

namespace Submission.Obl.iharm_semiconvex_contact_jets

section Inner
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma hasQuadraticTaylor_of_seed {f : E → ℝ} {x p : E} {A : E →L[ℝ] E}
    (hf : HasQuadraticExpansion (fun h => f (x + h)) p A) :
    HasQuadraticTaylor f x (innerSL ℝ p) ((innerSL ℝ).comp A) := by
  intro ε hε
  obtain ⟨δ, hδ, hb⟩ := hf ε hε
  refine ⟨δ, hδ, fun h hh => ?_⟩
  simpa only [quadraticTaylor, add_zero, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply] using hb h hh

end Inner

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- Alexandrov expansions in an arbitrary finite-dimensional normed space,
with an arbitrary continuous bilinear semiconvexity correction. -/
lemma ae_hasQuadraticTaylor_semiconvex {f : V → ℝ} {U : Set V}
    (hU : IsOpen U) (Q : V →L[ℝ] V →L[ℝ] ℝ)
    (hc : ConvexOn ℝ U (fun y => f y + Q y y))
    (μ : Measure V) [μ.IsAddHaarMeasure] :
    ∀ᵐ x ∂μ, x ∈ U → ∃ (p : V →L[ℝ] ℝ) (A : V →L[ℝ] V →L[ℝ] ℝ),
      HasQuadraticTaylor f x p A := by
  let E := EuclideanSpace ℝ (Fin (Module.finrank ℝ V))
  let e : V ≃L[ℝ] E := ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm
  let F : E → ℝ := fun y => f (e.symm y) + Q (e.symm y) (e.symm y)
  have hopen : IsOpen (e.symm ⁻¹' U) := hU.preimage e.symm.continuous
  have hconv : ConvexOn ℝ (e.symm ⁻¹' U) F := hc.comp_linearMap e.symm.toLinearMap
  have hae := ConvexProximal.ae_quadraticExpansion_convex_open hopen hconv (μ.map e)
  have hback := ae_of_ae_map e.continuous.measurable.aemeasurable hae
  filter_upwards [hback] with x hx hxU
  obtain ⟨p, A, hsym, hquad⟩ := hx (by simpa using hxU)
  have hE := hasQuadraticTaylor_of_seed hquad
  have hV := hE.comp_linear e.toContinuousLinearMap
  have hplus : HasQuadraticTaylor (fun y => f y + Q y y) x
      ((innerSL ℝ p).comp e.toContinuousLinearMap)
      (((innerSL ℝ).comp A).bilinearComp e.toContinuousLinearMap e.toContinuousLinearMap) := by
    simpa only [F, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply] using hV
  have hminus := hplus.sub_bilinear Q
  have hr : ∃ (p : V →L[ℝ] ℝ) (A : V →L[ℝ] V →L[ℝ] ℝ),
      HasQuadraticTaylor (fun y => f y + Q y y - Q y y) x p A := ⟨_, _, hminus⟩
  simpa only [add_sub_cancel_right] using hr

end Submission.Obl.iharm_semiconvex_contact_jets
