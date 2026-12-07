import Submission.P2M.Context_6ec6a36c582c4ef49d449706b408497d
import Submission.Theorems.Thm_Geometry_Equichordal_mdifferentiable_isOpenMap_and_discrete_fibers
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Connected.CardComponents
import Mathlib.Analysis.Complex.Convex
                                                                                      
                                         
                                                
                                      

open Geometry.Equichordal Filter Set
open scoped Topology Manifold

theorem _root_.P2M_Sol_7287db3ddcfb4b779e06266a0ce5f251.solution {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ, ℂ) 1 M] [Nonempty M]
    (s : M → ℂ) (hs : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) s)
    (hs0 : ∀ x, s x ≠ 0)
    (hnonconst : ∀ x, ¬ ∀ᶠ y in 𝓝 x, s y = s x)
    (hproper : IsProperMap (fun x => (⟨s x, hs0 x⟩ : {z : ℂ // z ≠ 0}))) :
    range s = {0}ᶜ ∧ IsOpenMap s ∧
      (∀ z : ℂ, (s ⁻¹' {z}).Finite) ∧ Finite (ConnectedComponents M) := by
  let f : M → {z : ℂ // z ≠ 0} := fun x => ⟨s x, hs0 x⟩
  let e := unitsHomeomorphNeZero (G₀ := ℂ)
  let : PathConnectedSpace {z : ℂ // z ≠ 0} :=
    e.surjective.pathConnectedSpace e.continuous
  obtain ⟨hopen, hdisc⟩ := mdifferentiable_isOpenMap_and_discrete_fibers s hs hnonconst
  have hopenf : IsOpenMap f := hopen.codRestrict (s := {z : ℂ | z ≠ 0}) hs0
  have hsurj : Function.Surjective f := by
    apply range_eq_univ.mp
    exact (show IsClopen (range f) from
      ⟨hproper.isClosedMap.isClosed_range, hopenf.isOpen_range⟩).eq_univ (range_nonempty f)
  have heq (z : {z : ℂ // z ≠ 0}) : f ⁻¹' {z} = s ⁻¹' {z.val} := by
    ext x
    simp [f, Subtype.ext_iff]
  have hfin (z : {z : ℂ // z ≠ 0}) : (f ⁻¹' {z}).Finite := by
    have hc := hproper.isCompact_preimage (isCompact_singleton (x := z))
    rw [heq] at hc ⊢
    exact hc.finite (hdisc z)
  refine ⟨?_, hopen, ?_, ?_⟩
  · ext z
    simp only [mem_range, mem_compl_iff, mem_singleton_iff]
    constructor
    · rintro ⟨x, rfl⟩
      exact hs0 x
    · intro hz
      obtain ⟨x, hx⟩ := hsurj ⟨z, hz⟩
      exact ⟨x, congrArg Subtype.val hx⟩
  · intro z
    by_cases hz : z = 0
    · subst z
      have hempty : s ⁻¹' {0} = ∅ := by
        ext x
        simp [hs0 x]
      rw [hempty]
      exact finite_empty
    · simpa only [heq] using hfin ⟨z, hz⟩
  · exact hopenf.finite_connectedComponents_of_finite_preimage_singleton_of_connectedSpace
      hproper.isClosedMap (hfin ⟨1, one_ne_zero⟩)

