import Submission.P2M.Context_8076764aee9e4346a7d68d7f087a8b51
import Submission.Theorems.Thm_Geometry_Equichordal_cartesian_projective_ramified_continuation
import Submission.Theorems.Thm_Geometry_Equichordal_cartesian_projective_selected_branch_extension
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
                                                                                   
                                                                                       
                                       
                              

open Geometry.Equichordal Filter Topology

private lemma pullback_branch (b a : ℂ) (P V : ℂ → Fin 3 → ℂ)
    (hP : AnalyticAt ℂ P a) (hP0 : P a ≠ 0)
    (hV : AnalyticAt ℂ V a) (hV0 : V a ≠ 0)
    (hr : ∀ᶠ z in 𝓝 a, CartesianHomogeneousEquationsOn b (P z) (V z)) :
    ∃ Q : ℂ → Fin 3 → ℂ, AnalyticAt ℂ Q 0 ∧ Q 0 ≠ 0 ∧
      ∀ᶠ z in 𝓝 (0 : ℂ), P (a + z ^ 2) ≠ 0 ∧ Q z ≠ 0 ∧
        CartesianHomogeneousEquationsOn b (P (a + z ^ 2)) (Q z) := by
  have hparam : AnalyticAt ℂ (fun z : ℂ => a + z ^ 2) 0 := by fun_prop
  have ht : Tendsto (fun z : ℂ => a + z ^ 2) (𝓝 0) (𝓝 a) := by
    simpa using hparam.continuousAt.tendsto
  refine ⟨fun z => V (a + z ^ 2), ?_, by simpa using hV0, ?_⟩
  · exact (show AnalyticAt ℂ V (a + (0 : ℂ) ^ 2) by simpa using hV).comp
      (f := fun z : ℂ => a + z ^ 2) (x := 0) hparam
  · filter_upwards [ht.eventually hr,
      ht.eventually (hP.continuousAt.eventually_ne hP0),
      ht.eventually (hV.continuousAt.eventually_ne hV0)] with z hrz hpz hvz
    exact ⟨hpz, hvz, hrz⟩

theorem _root_.P2M_Sol_4d4eb9da1a73415cafb983f33eb4c904.solution (b a : ℂ) (P : ℂ → Fin 3 → ℂ)
    (hP : AnalyticAt ℂ P a) (hP0 : P a ≠ 0) :
    ∃ Q : ℂ → Fin 3 → ℂ, AnalyticAt ℂ Q 0 ∧ Q 0 ≠ 0 ∧
      ∀ᶠ z in 𝓝 (0 : ℂ), P (a + z ^ 2) ≠ 0 ∧ Q z ≠ 0 ∧
        CartesianHomogeneousEquationsOn b (P (a + z ^ 2)) (Q z) := by
  have hPj (j : Fin 3) : AnalyticAt ℂ (fun z => P z j) a :=
    (analyticAt_pi_iff.mp hP) j
  by_cases hZ : analyticOrderAt (fun z => P z 2) a = ⊤
  · apply pullback_branch b a P P hP hP0 hP hP0
    filter_upwards [analyticOrderAt_eq_top.mp hZ] with z hz
    constructor <;> simp [cartesianCircleForm, cartesianCrossForm, hz]
    ring
  · let H : ℂ → ℂ := fun z => (P z 0 - b * P z 2) ^ 2 + P z 1 ^ 2
    by_cases hD : analyticOrderAt H a = ⊤
    · by_cases hcenter : ∀ᶠ z in 𝓝 a, P z 0 = b * P z 2 ∧ P z 1 = 0
      · apply pullback_branch b a P (fun _ => ![1 - b, 0, 1]) hP hP0 analyticAt_const
          (by intro he; have hz : (1 : ℂ) = 0 := congrFun he 2; exact one_ne_zero hz)
        filter_upwards [hcenter] with z hz
        constructor <;> simp [cartesianCircleForm, cartesianCrossForm, hz.1, hz.2]
        ring
      · let W : ℂ → Fin 3 → ℂ := fun z => ![P z 0 - b * P z 2, P z 1, 0]
        have hW : AnalyticAt ℂ W a := by
          apply analyticAt_pi_iff.mpr
          intro i
          fin_cases i <;> dsimp [W] <;> fun_prop
        have hWne : ∀ᶠ z in 𝓝[≠] a, W z ≠ 0 := by
          apply hW.eventually_eq_zero_or_eventually_ne_zero.resolve_left
          intro he
          apply hcenter
          filter_upwards [he] with z hz
          exact ⟨sub_eq_zero.mp (congrFun hz 0), congrFun hz 1⟩
        have hWi : ∀ᶠ z in 𝓝[≠] a, ContinuousAt W z :=
          (hW.eventually_analyticAt.mono fun _ hz => hz.continuousAt).filter_mono nhdsWithin_le_nhds
        have hinf : ¬ ∀ᶠ z in 𝓝 a, P z 2 = 0 ∧ P z 0 ^ 2 + P z 1 ^ 2 = 0 := by
          intro he
          exact hZ (analyticOrderAt_eq_top.mpr (he.mono fun _ hz => hz.1))
        have hrel : ∀ᶠ z in 𝓝[≠] a, CartesianHomogeneousEquationsOn b (P z) (W z) := by
          filter_upwards [(analyticOrderAt_eq_top.mp hD).filter_mono nhdsWithin_le_nhds] with z hz
          constructor
          · dsimp [cartesianCircleForm, W]
            dsimp [H] at hz
            linear_combination P z 2 ^ 2 * hz
          · dsimp [cartesianCrossForm, W]
            ring
        obtain ⟨V, hV, hV0, hr, _, _⟩ :=
          cartesian_projective_selected_branch_extension b a P W hP hP0 hcenter hinf hWi hWne hrel
        exact pullback_branch b a P V hP hP0 hV hV0 (hr.mono fun _ hz => hz.2.2)
    · obtain ⟨Q, hQ, hQ0, hr, _⟩ :=
        cartesian_projective_ramified_continuation b a P hP hP0 hZ hD
      exact ⟨Q, hQ, hQ0, hr⟩

