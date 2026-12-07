import Submission.P2M.Context_4ae2c6ce891548ebbb4016c7b1ad8120
import Submission.Definitions.Def_Geometry_Equichordal_CircleArcCharts
import Submission.Theorems.Thm_Geometry_Equichordal_interval_displacement_sign
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic
                                                           
                                                                   
                                     
                     

open Geometry.Equichordal Topology Filter Metric Set

theorem _root_.P2M_Sol_d4a77e42fd554356bcecfa716e49f00c.solution {C : Type} [TopologicalSpace C] [T2Space C]
    {p q : C} (A : CircleArcCharts p q) (T : C ≃ₜ C)
    (hfix : ∀ x, T x = x ↔ x = p ∨ x = q)
    (hinv : ∀ ε, MapsTo T (A.arc ε) (A.arc ε)) (ε : Bool)
    (horbit : ∃ x ∈ A.arc ε,
      Tendsto (fun n : ℕ ↦ (T^[n]) x) atTop (𝓝 p)) :
    ∀ (x : C) (hx : x ∈ A.arc ε),
      ((A.arcEquiv ε).symm ⟨T x, hinv ε hx⟩).1 <
        ((A.arcEquiv ε).symm ⟨x, hx⟩).1 := by
  have hcompl : A.arc ε ⊆ ({p, q} : Set C)ᶜ := by
    intro x hx
    rw [A.arc_partition]
    cases ε <;> simp_all
  let F : Ioo (0 : ℝ) 1 → Ioo (0 : ℝ) 1 := fun t ↦
    (A.arcEquiv ε).symm
      ⟨T (A.arcEquiv ε t).1, hinv ε (A.arcEquiv ε t).2⟩
  have hF : Continuous F := by
    apply (A.arcEquiv ε).symm.continuous.comp
    apply Continuous.subtype_mk
    exact T.continuous.comp
      (continuous_subtype_val.comp (A.arcEquiv ε).continuous)
  have happly : ∀ t, (A.arcEquiv ε (F t)).1 = T (A.arcEquiv ε t).1 := by
    intro t
    exact congrArg Subtype.val ((A.arcEquiv ε).apply_symm_apply _)
  have hfree : ∀ t, F t ≠ t := by
    intro t ht
    have hfixed : T (A.arcEquiv ε t).1 = (A.arcEquiv ε t).1 := by
      rw [← happly, ht]
    have hexcl := hcompl (A.arcEquiv ε t).2
    rcases (hfix _).mp hfixed with hp | hq
    · exact hexcl (by simp [hp])
    · exact hexcl (by simp [hq])
  have hleft : ∀ t, (F t).1 < t.1 := by
    rcases interval_displacement_sign F hF hfree with hleft | hright
    · exact hleft
    obtain ⟨x, hx, hlimit⟩ := horbit
    let t₀ := (A.arcEquiv ε).symm ⟨x, hx⟩
    have hconj : ∀ n : ℕ, (A.arcEquiv ε ((F^[n]) t₀)).1 = (T^[n]) x := by
      intro n
      induction n with
      | zero => exact congrArg Subtype.val ((A.arcEquiv ε).apply_symm_apply _)
      | succ n ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', happly, ih]
    have hge : ∀ n : ℕ, t₀.1 ≤ ((F^[n]) t₀).1 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
          rw [Function.iterate_succ_apply']
          exact ih.trans (hright _).le
    let S : Set C := A.param ε '' Icc t₀.1 1
    have hcompact : IsCompact S := isCompact_Icc.image (A.continuous_param ε)
    have hpS : p ∉ S := by
      rintro ⟨s, hs, heq⟩
      by_cases hsone : s = 1
      · subst s
        exact A.ne ((A.param_one ε).symm.trans heq).symm
      · have hslt : s < 1 := lt_of_le_of_ne hs.2 hsone
        let u : Ioo (0 : ℝ) 1 := ⟨s, t₀.2.1.trans_le hs.1, hslt⟩
        have heq' : (A.arcEquiv ε u).1 = p := (A.param_eq ε u).symm.trans heq
        have hexcl := hcompl (A.arcEquiv ε u).2
        exact hexcl (by simp [heq'])
    have havoid : ∀ᶠ n : ℕ in atTop, (T^[n]) x ∉ S :=
      hlimit.eventually (hcompact.isClosed.isOpen_compl.mem_nhds hpS)
    have hall : ∀ n : ℕ, (T^[n]) x ∈ S := by
      intro n
      let u : Ioo (0 : ℝ) 1 := (F^[n]) t₀
      exact ⟨u.1, ⟨hge n, u.2.2.le⟩, (A.param_eq ε u).trans (hconj n)⟩
    obtain ⟨n, hn⟩ := havoid.exists
    exact False.elim (hn (hall n))
  intro x hx
  simpa only [F, (A.arcEquiv ε).apply_symm_apply] using
    hleft ((A.arcEquiv ε).symm ⟨x, hx⟩)

