import Submission.P2M.Context_18cf8959541c4e05bd7428c5d8a4ca2a
import Submission.Definitions.Def_Geometry_Equichordal_CircleArcCharts
                                                           

open Topology Filter Set
open Geometry.Equichordal

theorem _root_.P2M_Sol_a95da368167b4cda80ac15b6680dc8d5.solution {C : Type} [TopologicalSpace C]
    {p q : C} (A : CircleArcCharts p q) (ε : Bool) :
    Set.InjOn (A.param ε) (Icc (0 : ℝ) 1) := by
  have hinterior (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      A.param ε t ≠ p ∧ A.param ε t ≠ q := by
    have hm : A.param ε t ∈ A.arc ε := by
      rw [A.param_eq ε ⟨t, ht⟩]
      exact (A.arcEquiv ε ⟨t, ht⟩).property
    have hc : A.param ε t ∈ ({p, q} : Set C)ᶜ := by
      rw [A.arc_partition]
      cases ε with
      | false => exact Or.inl hm
      | true => exact Or.inr hm
    simpa using hc
  have hends (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      (A.param ε t = p ↔ t = 0) ∧ (A.param ε t = q ↔ t = 1) := by
    by_cases ht0 : t = 0
    · subst t
      simp [A.param_zero, A.ne]
    by_cases ht1 : t = 1
    · subst t
      simp [A.param_one, A.ne.symm]
    have hi := hinterior t
      ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_ne ht.2 ht1⟩
    simp [ht0, ht1, hi.1, hi.2]
  intro s hs t ht hst
  by_cases hs0 : s = 0
  · have ht0 := (hends t ht).1.mp (hst.symm.trans ((hends s hs).1.mpr hs0))
    exact hs0.trans ht0.symm
  by_cases hs1 : s = 1
  · have ht1 := (hends t ht).2.mp (hst.symm.trans ((hends s hs).2.mpr hs1))
    exact hs1.trans ht1.symm
  have ht0 : t ≠ 0 := by
    intro h
    exact hs0 ((hends s hs).1.mp (hst.trans ((hends t ht).1.mpr h)))
  have ht1 : t ≠ 1 := by
    intro h
    exact hs1 ((hends s hs).2.mp (hst.trans ((hends t ht).2.mpr h)))
  let s' : Ioo (0 : ℝ) 1 :=
    ⟨s, lt_of_le_of_ne hs.1 (Ne.symm hs0), lt_of_le_of_ne hs.2 hs1⟩
  let t' : Ioo (0 : ℝ) 1 :=
    ⟨t, lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_ne ht.2 ht1⟩
  have heq : A.arcEquiv ε s' = A.arcEquiv ε t' := by
    apply Subtype.ext
    change A.param ε s'.1 = A.param ε t'.1 at hst
    rwa [A.param_eq ε s', A.param_eq ε t'] at hst
  exact congrArg Subtype.val ((A.arcEquiv ε).injective heq)

