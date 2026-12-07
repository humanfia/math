import Submission.P2M.Context_b920091c4d354dae931ef728ca8641b3
import Submission.Theorems.Thm_Geometry_Equichordal_cartesian_meromorphic_ramified_branches
import Submission.Theorems.Thm_Geometry_Equichordal_meromorphic_pair_exists_analytic_homogeneous_lift
import Submission.Definitions.Def_Geometry_Equichordal_SignedCone
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
                                                                                
                                                                                          
                                                      
                               
                                       

open Geometry.Equichordal Filter Topology

theorem _root_.P2M_Sol_87495c9b961a4e7886df1ee44f03fc87.solution (b a : ℂ) (P : ℂ → Fin 3 → ℂ)
    (hP : AnalyticAt ℂ P a) (hP0 : P a ≠ 0)
    (hZ : analyticOrderAt (fun z => P z 2) a ≠ ⊤)
    (hD : analyticOrderAt (fun z => (P z 0 - b * P z 2) ^ 2 + (P z 1) ^ 2) a ≠ ⊤) :
    ∃ V : ℂ → Fin 3 → ℂ, AnalyticAt ℂ V 0 ∧ V 0 ≠ 0 ∧
      (∀ᶠ z in 𝓝 0, P (a + z ^ 2) ≠ 0 ∧ V z ≠ 0 ∧
        CartesianHomogeneousEquationsOn b (P (a + z ^ 2)) (V z)) ∧
      ∀ᶠ z in 𝓝[≠] (0 : ℂ), P (a + z ^ 2) 2 ≠ 0 ∧ V z 2 ≠ 0 ∧
        CartesianAffineRelation b
          (P (a + z ^ 2) 0 / P (a + z ^ 2) 2,
            P (a + z ^ 2) 1 / P (a + z ^ 2) 2)
          (V z 0 / V z 2, V z 1 / V z 2) := by
  have hPj (j : Fin 3) : AnalyticAt ℂ (fun z => P z j) a :=
    (analyticAt_pi_iff.mp hP) j
  let D : ℂ → ℂ := fun z => (P z 0 - b * P z 2) ^ 2 + (P z 1) ^ 2
  have hDa : AnalyticAt ℂ D a := by dsimp [D]; fun_prop
  have hZe : ∀ᶠ z in 𝓝[≠] a, P z 2 ≠ 0 :=
    (hPj 2).eventually_eq_zero_or_eventually_ne_zero.resolve_left
      (fun he => hZ (analyticOrderAt_eq_top.mpr he))
  have hDe : ∀ᶠ z in 𝓝[≠] a, D z ≠ 0 :=
    hDa.eventually_eq_zero_or_eventually_ne_zero.resolve_left
      (fun he => hD (analyticOrderAt_eq_top.mpr he))
  let p : ℂ → ℂ × ℂ := fun z => (P z 0 / P z 2, P z 1 / P z 2)
  have hp1 : MeromorphicAt (fun z => (p z).1) a :=
    (hPj 0).meromorphicAt.div (hPj 2).meromorphicAt
  have hp2 : MeromorphicAt (fun z => (p z).2) a :=
    (hPj 1).meromorphicAt.div (hPj 2).meromorphicAt
  let f : ℂ → ℂ := fun z => affineDiscriminant b (p z)
  have hf : MeromorphicAt f a :=
    ((hp1.sub (.const b a)).pow 2).add (hp2.pow 2)
  have hfne : ∀ᶠ z in 𝓝[≠] a, f z ≠ 0 := by
    filter_upwards [hZe, hDe] with z hZz hDz
    intro he
    apply hDz
    dsimp [f, p, affineDiscriminant] at he
    dsimp [D]
    field_simp [hZz] at he
    linear_combination he
  have hfin : meromorphicOrderAt f a ≠ ⊤ :=
    (meromorphicOrderAt_ne_top_iff_eventually_ne_zero hf).mpr hfne
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hfin
  obtain ⟨r, q, _, _, _, hq1, hq2, hbranch⟩ :=
    cartesian_meromorphic_ramified_branches b a p m hp1 hp2 hm.symm
  obtain ⟨V, hV, hV0, hVne, hquot⟩ :=
    meromorphic_pair_exists_analytic_homogeneous_lift
      (fun z => (q z).1) (fun z => (q z).2) 0 hq1 hq2
  let K : ℂ → Fin 3 → ℂ := fun z => P (a + z ^ 2)
  have hparam : AnalyticAt ℂ (fun z : ℂ => a + z ^ 2) 0 := by fun_prop
  have hK : AnalyticAt ℂ K 0 :=
    (show AnalyticAt ℂ P (a + (0 : ℂ) ^ 2) by simpa using hP).comp
      (f := fun z : ℂ => a + z ^ 2) (x := 0) hparam
  have ht : Tendsto (fun z : ℂ => a + z ^ 2) (𝓝[≠] 0) (𝓝[≠] a) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · have hh : Tendsto (fun z : ℂ => a + z ^ 2) (𝓝 0) (𝓝 a) := by
        simpa using hparam.continuousAt.tendsto
      exact hh.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz
      simpa using (pow_ne_zero 2 hz : z ^ 2 ≠ 0)
  have hKne : ∀ᶠ z in 𝓝 (0 : ℂ), K z ≠ 0 :=
    hK.continuousAt.eventually_ne (by simpa [K] using hP0)
  have hKj (j : Fin 3) : AnalyticAt ℂ (fun z => K z j) 0 :=
    (analyticAt_pi_iff.mp hK) j
  have hVj (j : Fin 3) : AnalyticAt ℂ (fun z => V z j) 0 :=
    (analyticAt_pi_iff.mp hV) j
  have hcircle : AnalyticAt ℂ (fun z => cartesianCircleForm (K z) (V z)) 0 := by
    dsimp [cartesianCircleForm]
    fun_prop
  have hcross : AnalyticAt ℂ (fun z => cartesianCrossForm b (K z) (V z)) 0 := by
    dsimp [cartesianCrossForm]
    fun_prop
  have hrel : ∀ᶠ z in 𝓝[≠] (0 : ℂ), K z 2 ≠ 0 ∧ V z 2 ≠ 0 ∧
      CartesianAffineRelation b (K z 0 / K z 2, K z 1 / K z 2)
        (V z 0 / V z 2, V z 1 / V z 2) := by
    filter_upwards [hbranch, hquot, ht.eventually hZe] with z hz hqz hZz
    have heq : q z = (V z 0 / V z 2, V z 1 / V z 2) := Prod.ext hqz.2.1 hqz.2.2
    refine ⟨hZz, hqz.1, ?_⟩
    rw [← heq]
    exact (hz.2.2.2.2 (q z)).mpr (Or.inl rfl)
  have heq : ∀ᶠ z in 𝓝[≠] (0 : ℂ),
      cartesianCircleForm (K z) (V z) = 0 ∧
      cartesianCrossForm b (K z) (V z) = 0 := by
    filter_upwards [hrel] with z hz
    obtain ⟨hdenP, hdenV, hcir, hcr⟩ := hz
    dsimp at hcir hcr
    constructor
    · dsimp [cartesianCircleForm]
      field_simp [hdenP, hdenV] at hcir
      linear_combination hcir
    · dsimp [cartesianCrossForm]
      field_simp [hdenP, hdenV] at hcr
      linear_combination hcr
  have hcirfull : ∀ᶠ z in 𝓝 (0 : ℂ), cartesianCircleForm (K z) (V z) = 0 :=
    (hcircle.frequently_eq_iff_eventually_eq analyticAt_const).mp
      (heq.mono fun _ hz => hz.1).frequently
  have hcrfull : ∀ᶠ z in 𝓝 (0 : ℂ), cartesianCrossForm b (K z) (V z) = 0 :=
    (hcross.frequently_eq_iff_eventually_eq analyticAt_const).mp
      (heq.mono fun _ hz => hz.2).frequently
  refine ⟨V, hV, hV0, ?_, hrel⟩
  filter_upwards [hKne, hVne, hcirfull, hcrfull] with z hnez hnez' hcz hcrz
  exact ⟨hnez, hnez', hcz, hcrz⟩

