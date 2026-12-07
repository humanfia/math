import Submission.P2M.Context_4033c30bddea47d4a95ecc6b164b9ff1
import Submission.Theorems.Thm_Geometry_Equichordal_circle_two_fixed_arc_dynamics
                                                                      

open Geometry.Equichordal
open Topology Filter Metric Set

theorem _root_.P2M_Sol_926cc154b3094ec09b84c2d5cf16fa0c.solution (D : CircleTwoFixedData) :
    (∀ x, x ≠ D.q → Tendsto (fun n : ℕ => (D.T^[n]) x) atTop (𝓝 D.p)) ∧
    (∀ x, x ≠ D.p → Tendsto (fun n : ℕ => (D.T.symm^[n]) x) atTop (𝓝 D.q)) := by
  let _ : T2Space D.C := (Classical.choice D.circle_equiv).symm.t2Space
  constructor
  · intro x hxq
    by_cases hxp : x = D.p
    · subst x
      have hp : D.T D.p = D.p := (D.fixed_iff D.p).2 (Or.inl rfl)
      apply Tendsto.congr' _ tendsto_const_nhds
      exact Eventually.of_forall fun n => (Function.iterate_fixed hp n).symm
    · have hxcomp : x ∈ ({D.p, D.q} : Set D.C)ᶜ := by simp [hxp, hxq]
      rw [D.arc_partition] at hxcomp
      rcases hxcomp with hx | hx
      · exact (circle_two_fixed_arc_dynamics D false x hx).1
      · exact (circle_two_fixed_arc_dynamics D true x hx).1
  · intro x hxp
    by_cases hxq : x = D.q
    · subst x
      have hq : D.T.symm D.q = D.q := by
        apply D.T.injective
        simp only [D.T.apply_symm_apply, (D.fixed_iff D.q).2 (Or.inr rfl)]
      apply Tendsto.congr' _ tendsto_const_nhds
      exact Eventually.of_forall fun n => (Function.iterate_fixed hq n).symm
    · have hxcomp : x ∈ ({D.p, D.q} : Set D.C)ᶜ := by simp [hxp, hxq]
      rw [D.arc_partition] at hxcomp
      rcases hxcomp with hx | hx
      · exact (circle_two_fixed_arc_dynamics D false x hx).2
      · exact (circle_two_fixed_arc_dynamics D true x hx).2


