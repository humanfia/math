import Submission.P2M.Context_0324a449d25245c2ac4f3e62c2b3c47c
import Submission.Theorems.Thm_Geometry_Equichordal_cyclic_action_scaling_coordinate
import Submission.Theorems.Thm_Geometry_Equichordal_exists_unique_integer_rescaling_in_band
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Tactic
                                                                         
                                                                                
                                              
                     

open Geometry.Equichordal Set

theorem _root_.P2M_Sol_02b743e9fb68413f8fab0c040daae48f.solution {X : Type*} [TopologicalSpace X] [AddAction ℤ X]
    (r : X → ℝ) (hrpos : ∀ x, 0 < r x)
    (μ a : ℝ) (hμ0 : 0 < μ) (hμ1 : μ < 1) (ha : 0 < a)
    (hscale : ∀ x, r ((1 : ℤ) +ᵥ x) = μ * r x)
    (hband : IsCompact {x | a ≤ r x ∧ r x ≤ a / μ}) :
    (∀ x, ∃! n : ℤ, r (n +ᵥ x) ∈ Ico a (a / μ)) ∧
      CompactSpace (AddAction.orbitRel.Quotient ℤ X) := by
  have hsc := cyclic_action_scaling_coordinate r μ (ne_of_gt hμ0) hscale
  have hfund (x : X) : ∃! n : ℤ, r (n +ᵥ x) ∈ Ico a (a / μ) := by
    simpa only [hsc, mem_Ico] using
      exists_unique_integer_rescaling_in_band μ (r x) a hμ0 hμ1 (hrpos x) ha
  refine ⟨hfund, ?_⟩
  apply isCompact_univ_iff.mp
  letI : Setoid X := AddAction.orbitRel ℤ X
  have hcomp := hband.image (continuous_quotient_mk' :
    Continuous (Quotient.mk' : X → AddAction.orbitRel.Quotient ℤ X))
  have hsurj : (Quotient.mk' : X → AddAction.orbitRel.Quotient ℤ X) ''
      {x | a ≤ r x ∧ r x ≤ a / μ} = univ := by
    apply eq_univ_of_forall
    intro q
    obtain ⟨x, rfl⟩ := Quotient.mk'_surjective q
    obtain ⟨n, hn, _⟩ := hfund x
    refine ⟨n +ᵥ x, ⟨hn.1, hn.2.le⟩, ?_⟩
    exact AddAction.orbitRel.Quotient.quotient_vadd_eq
  rwa [hsurj] at hcomp

