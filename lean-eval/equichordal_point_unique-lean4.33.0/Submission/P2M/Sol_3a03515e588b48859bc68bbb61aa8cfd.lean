import Submission.P2M.Context_7e8de65264b2487989d597db5096705b
import Submission.Definitions.Def_Geometry_Equichordal_CircleArcCharts
import Submission.Theorems.Thm_Geometry_Equichordal_circle_arc_displacement_of_attracting_orbit
import Submission.Theorems.Thm_Geometry_Equichordal_circle_two_fixed_global_dynamics
                                                           
                                                                                    
                                                                         

open Geometry.Equichordal Topology Filter Metric Set

theorem _root_.P2M_Sol_3a03515e588b48859bc68bbb61aa8cfd.solution {C : Type} [TopologicalSpace C] [T2Space C]
    {p q : C} (A : CircleArcCharts p q) (T : C ≃ₜ C)
    (hfix : ∀ x, T x = x ↔ x = p ∨ x = q)
    (hinv : ∀ ε, MapsTo T (A.arc ε) (A.arc ε))
    (horbit : ∀ ε, ∃ x ∈ A.arc ε,
      Tendsto (fun n : ℕ ↦ (T^[n]) x) atTop (𝓝 p)) :
    (∀ x, x ≠ q → Tendsto (fun n : ℕ ↦ (T^[n]) x) atTop (𝓝 p)) ∧
    (∀ x, x ≠ p → Tendsto (fun n : ℕ ↦ (T.symm^[n]) x) atTop (𝓝 q)) := by
  let D : CircleTwoFixedData := {
    C := C
    topology := inferInstance
    circle_equiv := A.circle_equiv
    T := T
    p := p
    q := q
    ne := A.ne
    fixed_iff := hfix
    arc := A.arc
    arc_open := A.arc_open
    arc_partition := A.arc_partition
    arc_disjoint := A.arc_disjoint
    arc_invariant := hinv
    arcParam := A.param
    arcEquiv := A.arcEquiv
    arcParam_eq := A.param_eq
    displacement_to_p := fun ε ↦
      circle_arc_displacement_of_attracting_orbit A T hfix hinv ε (horbit ε)
    coordinate_zero_tends_p := fun ε ↦ by
      have h := (A.continuous_param ε).tendsto 0
      rw [A.param_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    coordinate_one_tends_q := fun ε ↦ by
      have h := (A.continuous_param ε).tendsto 1
      rw [A.param_one] at h
      exact h.mono_left nhdsWithin_le_nhds }
  exact circle_two_fixed_global_dynamics D

