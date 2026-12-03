import Submission.Obl.hs304_as_padic_orbit_injective.StageAction

namespace Submission.Obl.hs304_as_padic_orbit_injective

open Set Topology

def IsCocycle {X : Type*} [TopologicalSpace X] (n : ℕ)
    (c : (Fin (n + 1) → X) → ℚ) : Prop :=
  ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
    ∀ v : Fin (n + 2) → X, (∀ i, v i ∈ U) → coboundary c v = 0

/-- The finite-group version of rational orbit injectivity. -/
def FiniteOrbitInjectivity : Prop :=
  ∀ (G X : Type) [AddGroup G] [Finite G] [TopologicalSpace X]
    [CompactSpace X] [TopologicalSpace.MetrizableSpace X] [AddAction G X]
    [ContinuousConstVAdd G X] (n : ℕ), 1 ≤ n →
    ∀ c : (Fin (n + 1) → Quotient (AddAction.orbitRel G X)) → ℚ,
      IsCocycle n c → LocallyExactAlong n (Quotient.mk'' : X → _) c →
        LocallyExactAlong n id c

theorem IsCocycle.comp {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {n : ℕ} {c : (Fin (n + 1) → Y) → ℚ} (hc : IsCocycle n c)
    (f : X → Y) (hf : Continuous f) : IsCocycle n (fun v => c (f ∘ v)) := by
  intro x
  obtain ⟨U, hU, hxU, hcU⟩ := hc (f x)
  refine ⟨f ⁻¹' U, hU.preimage hf, hxU, fun v hv => ?_⟩
  simpa only [coboundary, Function.comp_assoc] using hcU (f ∘ v) hv

theorem LocallyExactAlong.comp {X Y Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {n : ℕ} {g : Y → Z}
    {c : (Fin (n + 1) → Z) → ℚ} (hc : LocallyExactAlong n g c)
    (f : X → Y) (hf : Continuous f) : LocallyExactAlong n (g ∘ f) c := by
  obtain ⟨u, hu⟩ := hc
  refine ⟨fun v => u (f ∘ v), fun x => ?_⟩
  obtain ⟨U, hU, hxU, huU⟩ := hu (f x)
  refine ⟨f ⁻¹' U, hU.preimage hf, hxU, fun v hv => ?_⟩
  simpa only [coboundary, Function.comp_assoc] using huU (f ∘ v) hv

/-- The p-adic statement reduces to the finite-group statement by compact-cover
descent. This reduction uses no inverse limits or comparison of cohomology theories. -/
theorem of_finite_orbit_injectivity (hfin : FiniteOrbitInjectivity)
    (p : ℕ) [Fact p.Prime] (E : Type) [TopologicalSpace E] [CompactSpace E]
    [TopologicalSpace.MetrizableSpace E] [AddAction (PadicInt p) E]
    [ContinuousVAdd (PadicInt p) E] (n : ℕ) (hn : 1 ≤ n)
    (c : (Fin (n + 1) → Quotient (AddAction.orbitRel (PadicInt p) E)) → ℚ)
    (hc : IsCocycle n c) (he : LocallyExactAlong n (Quotient.mk'' : E → _) c) :
    LocallyExactAlong n id c := by
  obtain ⟨k, hk⟩ := locallyExact_at_some_stage p E n c he
  letI : TopologicalSpace.MetrizableSpace (Stage p k E) :=
    (Submission.Lib.HS304OrbitQuotient.compact_metrizable_addOrbitQuotient
      (stageSubgroup p k) E).2
  let W := Quotient (AddAction.orbitRel (ZMod (p ^ k)) (Stage p k E))
  let e : W ≃ₜ Quotient (AddAction.orbitRel (PadicInt p) E) :=
    stageOrbitHomeomorph p k E
  let c' : (Fin (n + 1) → W) → ℚ := fun v => c (e ∘ v)
  have hc' : IsCocycle n c' := hc.comp e e.continuous_toFun
  have he' : LocallyExactAlong n (Quotient.mk'' : Stage p k E → W) c' := hk
  obtain ⟨u, hu⟩ := hfin (ZMod (p ^ k)) (Stage p k E) n hn c' hc' he'
  refine ⟨fun v => u (e.symm ∘ v), fun y => ?_⟩
  obtain ⟨U, hU, hyU, huU⟩ := hu (e.symm y)
  refine ⟨e.symm ⁻¹' U, hU.preimage e.symm.continuous_toFun, hyU,
    fun v hv => ?_⟩
  have hval : c' (id ∘ (e.symm ∘ v)) = c (id ∘ v) := by
    simp only [c', Function.comp_def, id_eq, e.apply_symm_apply]
  simpa only [hval, coboundary, Function.comp_assoc] using huU (e.symm ∘ v) hv

end Submission.Obl.hs304_as_padic_orbit_injective
