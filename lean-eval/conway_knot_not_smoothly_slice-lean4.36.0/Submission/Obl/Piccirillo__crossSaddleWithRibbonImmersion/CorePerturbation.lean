-- Adapted from o046/x0235, commit e16d62d, Submission/Obl/Piccirillo__braidRibbonSurface/CorePerturbation.lean.
import Submission.Obl.Piccirillo__exciseMinimaOfMorseDisk.Projection
import Submission.Lib.RibbonSurface

namespace Submission.Obl.Piccirillo__crossSaddleWithRibbonImmersion

open LeanEval.KnotTheory MeasureTheory Function Set Filter
open Submission.Lib.RibbonSurface
open scoped Topology ContDiff

/-- Critical values of a map from the surface parameters and a core parameter
into space form a null set. The derivative is tested only on the specified set. -/
private theorem null_critical_values {g : Plane × ℝ → R3} {D : Set (Plane × ℝ)}
    (hg : ∀ p ∈ D, DifferentiableAt ℝ g p) :
    volume (g '' {p ∈ D | ¬ Bijective (fderiv ℝ g p)}) = 0 := by
  let e : R3 ≃L[ℝ] (Plane × ℝ) := ContinuousLinearEquiv.ofFinrankEq
    (by simp [Plane, Module.finrank_prod])
  let C := {p ∈ D | ¬ Bijective (fderiv ℝ g p)}
  change volume (g '' C) = 0
  rw [← image_preimage_eq C e.surjective, ← image_comp]
  apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
    (s := e ⁻¹' C) (f' := fun x => (fderiv ℝ g (e x)).comp e.toContinuousLinearMap)
    (fun x hx => ((hg _ hx.1).hasFDerivAt.comp x e.hasFDerivAt).hasFDerivWithinAt)
  intro x hx
  by_contra hdet
  let A := (fderiv ℝ g (e x)).comp e.toContinuousLinearMap
  have hi : Injective A := LinearMap.ker_eq_bot.mp
    (not_not.mp (mt LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hdet))
  apply hx.2
  exact (Bijective.of_comp_iff (fderiv ℝ g (e x)) e.bijective).mp
    ⟨hi, LinearMap.surjective_of_injective (f := A.toLinearMap) hi⟩

/-- Translate a band core by a space vector times a smooth cutoff. Wherever
the cutoff is nonzero the new core is transverse to the surface and avoids
a countable family of smooth curves, including previously marked double arcs.
The translation can be chosen in any set of positive measure. -/
theorem perturb_core_in {ι : Type*} [Countable ι]
    {f : Plane → R3} {c : ℝ → R3} {b : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : ContDiff ℝ ∞ c) (hb : ContDiff ℝ ∞ b)
    (avoid : ι → ℝ → R3) (ha : ∀ i, Differentiable ℝ (avoid i))
    {U : Set R3} (hU : volume U ≠ 0) :
    ∃ v ∈ U, let cv := fun t => c t + b t • v
      (∀ (x : Plane) (t : ℝ), b t ≠ 0 → f x = cv t →
        Bijective (fderiv ℝ (fun p : Plane × ℝ => f p.1 - cv p.2) (x,t))) ∧
      ∀ t, b t ≠ 0 → ∀ i, cv t ∉ range (avoid i) := by
  let g (p : Plane × ℝ) := (b p.2)⁻¹ • (f p.1 - c p.2)
  let D := {p : Plane × ℝ | b p.2 ≠ 0}
  have dg (p : Plane × ℝ) (hp : p ∈ D) : DifferentiableAt ℝ g p :=
    (((hb.comp contDiff_snd).differentiable (by decide) p).inv hp).smul
      (((hf.comp contDiff_fst).differentiable (by decide) p).sub
        ((hc.comp contDiff_snd).differentiable (by decide) p))
  let critical := g '' {p ∈ D | ¬ Bijective (fderiv ℝ g p)}
  have nullC : volume critical = 0 := null_critical_values dg
  let bad (i : ι) := (fun p : Plane => (b p.2)⁻¹ • (avoid i p.1 - c p.2)) ''
    {p : Plane | b p.2 ≠ 0}
  have nullB : volume (⋃ i, bad i) = 0 := by
    apply measure_iUnion_null
    intro i
    apply Submission.Obl.Piccirillo__exciseMinimaOfMorseDisk.null_planar_image
    intro p hp
    exact (((hb.comp contDiff_snd).differentiable (by decide) p).inv hp).smul
      (((ha i _).comp p differentiableAt_fst).sub
        ((hc.comp contDiff_snd).differentiable (by decide) p))
  have null : volume (critical ∪ ⋃ i, bad i) = 0 := measure_union_null nullC nullB
  obtain ⟨v, hv, good⟩ : ∃ v ∈ U, v ∉ critical ∪ ⋃ i, bad i := by
    apply not_subset.mp
    intro sub
    exact hU (measure_mono_null sub null)
  refine ⟨v, hv, ?_, ?_⟩
  · intro x t ht he
    have gv : g (x,t) = v := by simp [g, he, ht]
    have reg : Bijective (fderiv ℝ g (x,t)) := by
      by_contra hn
      exact good (Or.inl ⟨(x,t), ⟨ht,hn⟩, gv⟩)
    have eq : (fun p : Plane × ℝ => f p.1 - (c p.2 + b p.2 • v)) =ᶠ[𝓝 (x,t)]
        fun p => b p.2 • (g p - v) := by
      filter_upwards [(hb.continuous.comp continuous_snd).continuousAt.eventually_ne ht] with p hp
      change b p.2 ≠ 0 at hp
      rw [smul_sub, show b p.2 • g p = f p.1 - c p.2 from smul_inv_smul₀ hp _]
      abel
    have der := (((hb.comp contDiff_snd).differentiable (by decide) (x,t)).hasFDerivAt.smul
      ((dg (x,t) ht).hasFDerivAt.sub_const v)).fderiv
    rw [eq.fderiv_eq]
    change Bijective (fderiv ℝ ((b ∘ (Prod.snd : Plane × ℝ → ℝ)) • fun p : Plane × ℝ => g p - v) (x,t))
    rw [der]
    simpa only [Function.comp_apply, gv, sub_self, ContinuousLinearMap.smulRight_zero, add_zero] using
      (show Bijective ((b t) • fderiv ℝ g (x,t)) from
        ⟨fun _ _ e => reg.1 ((smul_right_injective _ ht) e),
         fun y => by
           obtain ⟨p, hp⟩ := reg.2 ((b t)⁻¹ • y)
           exact ⟨p, by simp [hp, ht]⟩⟩)
  · intro t ht i
    rintro ⟨s, hs⟩
    apply good (Or.inr (mem_iUnion.mpr ⟨i, (s,t), ht, ?_⟩))
    simp [hs, ht]

/-- Translate a band core by a space vector times a smooth cutoff. Wherever
the cutoff is nonzero the new core is transverse to the surface and avoids
a countable family of smooth curves, including previously marked double arcs.
The translation can be chosen in any neighborhood of zero. -/
theorem perturb_core {ι : Type*} [Countable ι]
    {f : Plane → R3} {c : ℝ → R3} {b : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : ContDiff ℝ ∞ c) (hb : ContDiff ℝ ∞ b)
    (avoid : ι → ℝ → R3) (ha : ∀ i, Differentiable ℝ (avoid i))
    {U : Set R3} (hU : U ∈ 𝓝 0) :
    ∃ v ∈ U, let cv := fun t => c t + b t • v
      (∀ (x : Plane) (t : ℝ), b t ≠ 0 → f x = cv t →
        Bijective (fderiv ℝ (fun p : Plane × ℝ => f p.1 - cv p.2) (x,t))) ∧
      ∀ t, b t ≠ 0 → ∀ i, cv t ∉ range (avoid i) :=
  perturb_core_in hf hc hb avoid ha ((Measure.measure_pos_of_mem_nhds volume hU).ne')

end Submission.Obl.Piccirillo__crossSaddleWithRibbonImmersion
