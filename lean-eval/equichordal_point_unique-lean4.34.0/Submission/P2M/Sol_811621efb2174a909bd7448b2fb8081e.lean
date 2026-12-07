import Submission.P2M.Context_9146277f71b84473b51e8d88a5159ad3
import Submission.Theorems.Thm_Geometry_Equichordal_cartesian_homogeneous_iff_affine
import Submission.Theorems.Thm_Geometry_Equichordal_cartesian_homogeneous_infinite_target_iff
import Submission.Theorems.Thm_Geometry_Equichordal_cartesian_homogeneous_infinite_pair_iff
import Submission.Theorems.Thm_Geometry_Equichordal_cartesian_homogeneous_finite_isotropic_fiber
import Submission.Theorems.Thm_Geometry_Equichordal_cartesian_homogeneous_scaling_iff
import Submission.Theorems.Thm_Geometry_Equichordal_cartesian_affine_punctured_continuous_branch_meromorphic
import Submission.Theorems.Thm_Geometry_Equichordal_meromorphic_pair_exists_analytic_homogeneous_lift
import Submission.Theorems.Thm_Geometry_Equichordal_analytic_homogeneous_lift_unique_unit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
                                                                         
                                                                                  
                                                                                
                                                                                     
                                                                          
                                                                                                 
                                                                                          
                                                                              
                               
                                       
                              

open Geometry.Equichordal Filter Topology

private lemma nonisotropic_finite_target (b : ℂ) (p q : Fin 3 → ℂ)
    (hp2 : p 2 ≠ 0) (hq : q ≠ 0)
    (hd : (p 0 - b * p 2) ^ 2 + p 1 ^ 2 ≠ 0)
    (hrel : CartesianHomogeneousEquationsOn b p q) : q 2 ≠ 0 := by
  intro hq2
  obtain ⟨s, _, _, hp1⟩ :=
    (cartesian_homogeneous_infinite_target_iff b p q hp2 hq hq2).mp hrel
  have hs : isotropicSign s ^ 2 = -1 := by
    cases s <;> simp [isotropicSign, Complex.I_sq]
  apply hd
  rw [hp1, mul_pow, hs]
  ring

private lemma nonisotropic_infinite_target (b : ℂ) (p q : Fin 3 → ℂ)
    (hp2 : p 2 = 0) (hd : p 0 ^ 2 + p 1 ^ 2 ≠ 0)
    (hrel : CartesianHomogeneousEquationsOn b p q) : q 2 = 0 := by
  have hc := hrel.1
  dsimp [cartesianCircleForm] at hc
  rw [hp2] at hc
  have he : (p 0 ^ 2 + p 1 ^ 2) * q 2 ^ 2 = 0 := by linear_combination hc
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp he).resolve_left hd)

private lemma scalar_from_affine_eq (p q : Fin 3 → ℂ)
    (hp2 : p 2 ≠ 0) (hq2 : q 2 ≠ 0)
    (hx : p 0 / p 2 = q 0 / q 2) (hy : p 1 / p 2 = q 1 / q 2) :
    p = (p 2 / q 2) • q := by
  have hx' := (div_eq_div_iff hp2 hq2).mp hx
  have hy' := (div_eq_div_iff hp2 hq2).mp hy
  funext i
  fin_cases i
  · change p 0 = p 2 / q 2 * q 0
    field_simp [hq2]
    linear_combination hx'
  · change p 1 = p 2 / q 2 * q 1
    field_simp [hq2]
    linear_combination hy'
  · simp [hq2]

private lemma generic_branch_lift (b a : ℂ) (P Q : ℂ → Fin 3 → ℂ)
    (hP : AnalyticAt ℂ P a)
    (hQ : ∀ᶠ z in 𝓝[≠] a, ContinuousAt Q z)
    (hQne : ∀ᶠ z in 𝓝[≠] a, Q z ≠ 0)
    (hrel : ∀ᶠ z in 𝓝[≠] a, CartesianHomogeneousEquationsOn b (P z) (Q z))
    (hZ : analyticOrderAt (fun z => P z 2) a ≠ ⊤)
    (hD : analyticOrderAt (fun z => (P z 0 - b * P z 2) ^ 2 + P z 1 ^ 2) a ≠ ⊤) :
    ∃ V : ℂ → Fin 3 → ℂ, AnalyticAt ℂ V a ∧ V a ≠ 0 ∧
      ∀ᶠ z in 𝓝[≠] a, ∃ c : ℂ, c ≠ 0 ∧ Q z = c • V z := by
  have hPj (j : Fin 3) : AnalyticAt ℂ (fun z => P z j) a :=
    (analyticAt_pi_iff.mp hP) j
  let H : ℂ → ℂ := fun z => (P z 0 - b * P z 2) ^ 2 + P z 1 ^ 2
  have hHa : AnalyticAt ℂ H a := by dsimp [H]; fun_prop
  have hZe : ∀ᶠ z in 𝓝[≠] a, P z 2 ≠ 0 :=
    (hPj 2).eventually_eq_zero_or_eventually_ne_zero.resolve_left
      (fun he => hZ (analyticOrderAt_eq_top.mpr he))
  have hDe : ∀ᶠ z in 𝓝[≠] a, H z ≠ 0 :=
    hHa.eventually_eq_zero_or_eventually_ne_zero.resolve_left
      (fun he => hD (analyticOrderAt_eq_top.mpr he))
  have hQ2 : ∀ᶠ z in 𝓝[≠] a, Q z 2 ≠ 0 := by
    filter_upwards [hZe, hDe, hQne, hrel] with z hz hd hqn hr
    exact nonisotropic_finite_target b (P z) (Q z) hz hqn hd hr
  let p : ℂ → ℂ × ℂ := fun z => (P z 0 / P z 2, P z 1 / P z 2)
  let q : ℂ → ℂ × ℂ := fun z => (Q z 0 / Q z 2, Q z 1 / Q z 2)
  have hp1 : MeromorphicAt (fun z => (p z).1) a :=
    (hPj 0).meromorphicAt.div (hPj 2).meromorphicAt
  have hp2 : MeromorphicAt (fun z => (p z).2) a :=
    (hPj 1).meromorphicAt.div (hPj 2).meromorphicAt
  have hqa : ∀ᶠ z in 𝓝[≠] a, ContinuousAt q z := by
    filter_upwards [hQ, hQ2] with z hQc hQz
    have hc (i : Fin 3) : ContinuousAt (fun t => Q t i) z :=
      (continuous_apply i).continuousAt.comp hQc
    exact ((hc 0).div (hc 2) hQz).prodMk ((hc 1).div (hc 2) hQz)
  have hraf : ∀ᶠ z in 𝓝[≠] a, CartesianAffineRelation b (p z) (q z) := by
    filter_upwards [hZe, hQ2, hrel] with z hz hqz hr
    exact (cartesian_homogeneous_iff_affine b (P z) (Q z) hz hqz).mp hr
  let f : ℂ → ℂ := fun z => affineDiscriminant b (p z)
  have hf : MeromorphicAt f a :=
    ((hp1.sub (.const b a)).pow 2).add (hp2.pow 2)
  have hfne : ∀ᶠ z in 𝓝[≠] a, f z ≠ 0 := by
    filter_upwards [hZe, hDe] with z hz hd
    intro he
    apply hd
    dsimp [f, p, affineDiscriminant] at he
    dsimp [H]
    field_simp [hz] at he
    linear_combination he
  have hfin : meromorphicOrderAt f a ≠ ⊤ :=
    (meromorphicOrderAt_ne_top_iff_eventually_ne_zero hf).mpr hfne
  obtain ⟨hq1, hq2, _, _⟩ :=
    cartesian_affine_punctured_continuous_branch_meromorphic b a p q hp1 hp2 hqa hraf hfin
  obtain ⟨V, hV, hV0, _, hquot⟩ :=
    meromorphic_pair_exists_analytic_homogeneous_lift
      (fun z => (q z).1) (fun z => (q z).2) a hq1 hq2
  refine ⟨V, hV, hV0, ?_⟩
  filter_upwards [hquot, hQ2] with z hz hQz
  exact ⟨Q z 2 / V z 2, div_ne_zero hQz hz.1,
    scalar_from_affine_eq (Q z) (V z) hQz hz.1 hz.2.1 hz.2.2⟩

private lemma projective_branch_lift (b a : ℂ) (P Q : ℂ → Fin 3 → ℂ)
    (hP : AnalyticAt ℂ P a) (hP0 : P a ≠ 0)
    (hcenter : ¬ ∀ᶠ z in 𝓝 a, P z 0 = b * P z 2 ∧ P z 1 = 0)
    (hinf : ¬ ∀ᶠ z in 𝓝 a, P z 2 = 0 ∧ P z 0 ^ 2 + P z 1 ^ 2 = 0)
    (hQ : ∀ᶠ z in 𝓝[≠] a, ContinuousAt Q z)
    (hQne : ∀ᶠ z in 𝓝[≠] a, Q z ≠ 0)
    (hrel : ∀ᶠ z in 𝓝[≠] a, CartesianHomogeneousEquationsOn b (P z) (Q z)) :
    ∃ V : ℂ → Fin 3 → ℂ, AnalyticAt ℂ V a ∧ V a ≠ 0 ∧
      ∀ᶠ z in 𝓝[≠] a, ∃ c : ℂ, c ≠ 0 ∧ Q z = c • V z := by
  have hPj (j : Fin 3) : AnalyticAt ℂ (fun z => P z j) a :=
    (analyticAt_pi_iff.mp hP) j
  have hPn : ∀ᶠ z in 𝓝 a, P z ≠ 0 := hP.continuousAt.eventually_ne hP0
  let H : ℂ → ℂ := fun z => (P z 0 - b * P z 2) ^ 2 + P z 1 ^ 2
  have hHa : AnalyticAt ℂ H a := by dsimp [H]; fun_prop
  by_cases hZ : analyticOrderAt (fun z => P z 2) a = ⊤
  · have hZe : ∀ᶠ z in 𝓝 a, P z 2 = 0 := analyticOrderAt_eq_top.mp hZ
    have hD : analyticOrderAt H a ≠ ⊤ := by
      intro hd
      apply hinf
      filter_upwards [hZe, analyticOrderAt_eq_top.mp hd] with z hz hh
      exact ⟨hz, by simpa [H, hz] using hh⟩
    have hDe : ∀ᶠ z in 𝓝[≠] a, H z ≠ 0 :=
      hHa.eventually_eq_zero_or_eventually_ne_zero.resolve_left
        (fun he => hD (analyticOrderAt_eq_top.mpr he))
    refine ⟨P, hP, hP0, ?_⟩
    filter_upwards [hZe.filter_mono nhdsWithin_le_nhds, hDe,
      hPn.filter_mono nhdsWithin_le_nhds, hQne, hrel] with z hz hd hpn hqn hr
    have hq2 : Q z 2 = 0 := nonisotropic_infinite_target b (P z) (Q z) hz
      (by simpa [H, hz] using hd) hr
    exact (cartesian_homogeneous_infinite_pair_iff b (P z) (Q z) hpn hqn hz hq2).mp hr
  · by_cases hD : analyticOrderAt H a = ⊤
    · let W : ℂ → Fin 3 → ℂ := fun z => ![P z 0 - b * P z 2, P z 1, 0]
      have hW : AnalyticAt ℂ W a := by
        apply analyticAt_pi_iff.mpr
        intro i
        fin_cases i <;> dsimp [W] <;> fun_prop
      have hWn : ¬ ∀ᶠ z in 𝓝 a, W z = 0 := by
        intro he
        apply hcenter
        filter_upwards [he] with z hz
        exact ⟨sub_eq_zero.mp (congrFun hz 0), congrFun hz 1⟩
      obtain ⟨n, V, hV, hV0, hfactor⟩ :=
        hW.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hWn
      have hVn : ∀ᶠ z in 𝓝 a, V z ≠ 0 := hV.continuousAt.eventually_ne hV0
      have hZe : ∀ᶠ z in 𝓝[≠] a, P z 2 ≠ 0 :=
        (hPj 2).eventually_eq_zero_or_eventually_ne_zero.resolve_left
          (fun he => hZ (analyticOrderAt_eq_top.mpr he))
      refine ⟨V, hV, hV0, ?_⟩
      filter_upwards [hZe, (analyticOrderAt_eq_top.mp hD).filter_mono nhdsWithin_le_nhds,
        hfactor.filter_mono nhdsWithin_le_nhds, hVn.filter_mono nhdsWithin_le_nhds,
        hQne, hrel, self_mem_nhdsWithin] with z hz hd hf hv hqn hr hza
      have hpow : (z - a) ^ n ≠ 0 := pow_ne_zero n (sub_ne_zero.mpr hza)
      have hWz : W z ≠ 0 := by rw [hf]; exact smul_ne_zero hpow hv
      have hcz : ¬ (P z 0 = b * P z 2 ∧ P z 1 = 0) := by
        rintro ⟨hx, hy⟩
        apply hWz
        simp [W, hx, hy]
      obtain ⟨c, hc, he⟩ :=
        (cartesian_homogeneous_finite_isotropic_fiber b (P z) (Q z) hz hqn hd hcz).mp hr
      refine ⟨c * (z - a) ^ n, mul_ne_zero hc hpow, ?_⟩
      change Q z = c • W z at he
      rw [he, hf, smul_smul]
    · exact generic_branch_lift b a P Q hP hQ hQne hrel hZ hD

theorem _root_.P2M_Sol_811621efb2174a909bd7448b2fb8081e.solution (b a : ℂ) (P Q : ℂ → Fin 3 → ℂ)
    (hP : AnalyticAt ℂ P a) (hP0 : P a ≠ 0)
    (hcenter : ¬ ∀ᶠ z in 𝓝 a, P z 0 = b * P z 2 ∧ P z 1 = 0)
    (hinf : ¬ ∀ᶠ z in 𝓝 a, P z 2 = 0 ∧ P z 0 ^ 2 + P z 1 ^ 2 = 0)
    (hQ : ∀ᶠ z in 𝓝[≠] a, ContinuousAt Q z)
    (hQne : ∀ᶠ z in 𝓝[≠] a, Q z ≠ 0)
    (hrel : ∀ᶠ z in 𝓝[≠] a, CartesianHomogeneousEquationsOn b (P z) (Q z)) :
    ∃ V : ℂ → Fin 3 → ℂ, AnalyticAt ℂ V a ∧ V a ≠ 0 ∧
      (∀ᶠ z in 𝓝 a, P z ≠ 0 ∧ V z ≠ 0 ∧
        CartesianHomogeneousEquationsOn b (P z) (V z)) ∧
      (∀ᶠ z in 𝓝[≠] a, ∃ c : ℂ, c ≠ 0 ∧ Q z = c • V z) ∧
      ∀ U : ℂ → Fin 3 → ℂ, AnalyticAt ℂ U a → U a ≠ 0 →
        (∀ᶠ z in 𝓝[≠] a, ∃ c : ℂ, c ≠ 0 ∧ Q z = c • U z) →
        ∃ g : ℂ → ℂ, AnalyticAt ℂ g a ∧ g a ≠ 0 ∧
          ∀ᶠ z in 𝓝 a, U z = g z • V z := by
  obtain ⟨V, hV, hV0, hQV⟩ := projective_branch_lift b a P Q hP hP0 hcenter hinf hQ hQne hrel
  have hPj (j : Fin 3) : AnalyticAt ℂ (fun z => P z j) a :=
    (analyticAt_pi_iff.mp hP) j
  have hVj (j : Fin 3) : AnalyticAt ℂ (fun z => V z j) a :=
    (analyticAt_pi_iff.mp hV) j
  have hrV : ∀ᶠ z in 𝓝[≠] a, CartesianHomogeneousEquationsOn b (P z) (V z) := by
    filter_upwards [hrel, hQV] with z hr hz
    obtain ⟨c, hc, he⟩ := hz
    exact (cartesian_homogeneous_scaling_iff b (P z) (V z) 1 c one_ne_zero hc).mp
      (by simpa only [one_smul, ← he] using hr)
  have hcircle : AnalyticAt ℂ (fun z => cartesianCircleForm (P z) (V z)) a := by
    dsimp [cartesianCircleForm]
    fun_prop
  have hcross : AnalyticAt ℂ (fun z => cartesianCrossForm b (P z) (V z)) a := by
    dsimp [cartesianCrossForm]
    fun_prop
  have hcfull : ∀ᶠ z in 𝓝 a, cartesianCircleForm (P z) (V z) = 0 :=
    (hcircle.frequently_eq_iff_eventually_eq analyticAt_const).mp
      (hrV.mono fun _ hz => hz.1).frequently
  have hxfull : ∀ᶠ z in 𝓝 a, cartesianCrossForm b (P z) (V z) = 0 :=
    (hcross.frequently_eq_iff_eventually_eq analyticAt_const).mp
      (hrV.mono fun _ hz => hz.2).frequently
  refine ⟨V, hV, hV0, ?_, hQV, ?_⟩
  · filter_upwards [hP.continuousAt.eventually_ne hP0,
      hV.continuousAt.eventually_ne hV0, hcfull, hxfull] with z hp hv hc hx
    exact ⟨hp, hv, hc, hx⟩
  · intro U hU hU0 hQU
    have hminors : ∀ᶠ z in 𝓝[≠] a, ∀ i j, V z i * U z j = V z j * U z i := by
      filter_upwards [hQV, hQU] with z hv hu
      obtain ⟨c, _, hc⟩ := hv
      obtain ⟨d, hd, he⟩ := hu
      have hscale := congrArg (fun w : Fin 3 → ℂ => d⁻¹ • w) (hc.symm.trans he)
      simp only [smul_smul, inv_mul_cancel₀ hd, one_smul] at hscale
      rw [← hscale]
      intro i j
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    obtain ⟨g, hg, hg0, he, _⟩ :=
      analytic_homogeneous_lift_unique_unit 3 V U a hV hU hV0 hU0 hminors
    exact ⟨g, hg, hg0, he⟩

