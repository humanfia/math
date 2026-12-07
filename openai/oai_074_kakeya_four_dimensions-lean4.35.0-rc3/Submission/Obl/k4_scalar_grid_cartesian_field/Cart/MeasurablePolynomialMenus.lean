-- Adapted from LOT tree oai_074 obligation o062 (k4_scalar_mesh_projection), session x0212,
-- branch x0212 at commit 82cea2e4, file Submission/Obl/k4_scalar_mesh_projection/MeasurablePolynomialMenus.lean;
-- only the namespace was renamed into o230's.
import Submission.Obl.k4_scalar_grid_cartesian_field.Cart.MeasurableMenuChoice
import Submission.Obl.k4_scalar_grid_cartesian_field.Cart.PolynomialRepresentativeMenus
import Submission.Obl.k4_scalar_grid_cartesian_field.Cart.BinnedFiberFits
import Submission.Obl.k4_scalar_grid_cartesian_field.Cart.LongWitnessCoefficients

namespace Submission.Obl.k4_scalar_grid_cartesian_field.Cart

open Set MeasureTheory

/-- Finite polynomial menus make all coefficient labels measurable.
The choices are made using fixed polynomial evaluation tests. -/
theorem exists_measurable_observed_polynomial_fit {Ω I ι : Type*}
    [MeasurableSpace Ω] [Fintype I] [Fintype ι]
    (A : Set Ω) (obs : Ω → I) (hobs : ∀ i, MeasurableSet {ω | obs ω = i})
    (time : Ω → ℝ) (htime : Measurable time) (G : ι → Ω → ℝ)
    (hG : ∀ c, Measurable (G c)) (L : I → Finset (ι → Polynomial ℝ)) (E : ℝ)
    (hcover : ∀ ω ∈ A, ∃ p ∈ L (obs ω), ∀ c, |G c ω - (p c).eval (time ω)| ≤ E) :
    ∃ p : ι → Ω → Polynomial ℝ,
      (∀ Q : (ι → Polynomial ℝ) → Prop, MeasurableSet {ω | Q (fun c => p c ω)}) ∧
      ∀ ω ∈ A, (fun c => p c ω) ∈ L (obs ω) ∧
        ∀ c, |G c ω - (p c ω).eval (time ω)| ≤ E := by
  classical
  let Q : (ι → Polynomial ℝ) → Ω → Prop :=
    fun p ω => ∀ c, |G c ω - (p c).eval (time ω)| ≤ E
  have hmQ (p : ι → Polynomial ℝ) : MeasurableSet {ω | Q p ω} := by
    change MeasurableSet {ω | ∀ c, |G c ω - (p c).eval (time ω)| ≤ E}
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun c => measurableSet_le
      (((hG c).sub ((p c).continuous.measurable.comp htime)).abs) measurable_const
  obtain ⟨f, hfm, hf⟩ := exists_measurable_observed_menu_choice obs hobs L Q hmQ A hcover
  exact ⟨fun c ω => f ω c, hfm, hf⟩

/-- Actual original long-time witnesses give finite representative
menus, followed by measurable polynomial choices. No measurable
choice of the incoming existential polynomial witnesses is assumed. -/
theorem exists_measurable_original_polynomial_fit_constant (D : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω I ι : Type*)
      [MeasurableSpace Ω] [Fintype I] [Fintype ι]
      (A : Set Ω) (obs : Ω → I),
      (∀ i, MeasurableSet {ω | obs ω = i}) →
      ∀ (time : Ω → ℝ), Measurable time →
      ∀ (G : ι → Ω → ℝ), (∀ c, Measurable (G c)) →
      ∀ (K ε B E : ℝ), 1 ≤ K → 0 < ε → 1 ≤ B →
      (∀ ω ∈ A, |time ω| ≤ B) →
      ∀ values : ι → I → ℝ → Finset ℤ,
      (∀ c i t, t ∈ Icc (0 : ℝ) 1 → ((values c i t).card : ℝ) ≤ K) →
      (∀ ω ∈ A, ∃ p : ι → Polynomial ℝ,
        (∀ c, (p c).natDegree ≤ D ∧ |G c ω - (p c).eval (time ω)| ≤ E) ∧
        ∀ c, ∃ T : Set ℝ, MeasurableSet T ∧ T ⊆ Icc (0 : ℝ) 1 ∧
          ENNReal.ofReal K⁻¹ ≤ volume T ∧
          ∀ t ∈ T, ∃ z ∈ values c (obs ω) t, |(p c).eval t - ε*(z : ℝ)| ≤ K*ε) →
      ∃ (L : I → Finset (ι → Polynomial ℝ)) (p : ι → Ω → Polynomial ℝ),
        (∀ i, ((L i).card : ℝ) ≤ (C*K^(3*(D+1)+(D+1)^2*D))^(Fintype.card ι)) ∧
        (∀ Q : (ι → Polynomial ℝ) → Prop, MeasurableSet {ω | Q (fun c => p c ω)}) ∧
        ∀ ω ∈ A, (fun c => p c ω) ∈ L (obs ω) ∧
          ∀ c, (p c ω).natDegree ≤ D ∧
            |G c ω - (p c ω).eval (time ω)| ≤ E + 2*((D : ℝ)+1)*ε*B^D ∧
            ∃ T : Set ℝ, MeasurableSet T ∧ T ⊆ Icc (0 : ℝ) 1 ∧
              ENNReal.ofReal K⁻¹ ≤ volume T ∧
              ∀ t ∈ T, ∃ z ∈ values c (obs ω) t, |(p c ω).eval t - ε*(z : ℝ)| ≤ K*ε := by
  classical
  obtain ⟨C, hC, hmenus⟩ := exists_joint_polynomial_representative_menus_constant D
  refine ⟨C, hC, ?_⟩
  intro Ω I ι _ _ _ A obs hobs time htime G hG K ε B E hK hε hB htimeBound values hvalues hqual
  obtain ⟨L, hLcard, hLwitness, hLcover⟩ := hmenus I ι K ε hK hε values hvalues
  have hc (ω : Ω) (hω : ω ∈ A) : ∃ q ∈ L (obs ω),
      ∀ c, |G c ω - (q c).eval (time ω)| ≤ E + 2*((D : ℝ)+1)*ε*B^D := by
    obtain ⟨p, hp, hwitness⟩ := hqual ω hω
    obtain ⟨q, hq, hcode⟩ := hLcover (obs ω) p (fun c => (hp c).1) hwitness
    refine ⟨q, hq, ?_⟩
    intro c
    have hd := polynomial_eval_difference_of_common_bins D (p c) (q c) (hp c).1
      (hLwitness (obs ω) q hq c).1 ε B hε hB (hcode c) (time ω) (htimeBound ω hω)
    exact (abs_sub_le (G c ω) ((p c).eval (time ω)) ((q c).eval (time ω))).trans
      (add_le_add (hp c).2 hd)
  obtain ⟨p, hpm, hpf⟩ := exists_measurable_observed_polynomial_fit A obs hobs
    time htime G hG L (E + 2*((D : ℝ)+1)*ε*B^D) hc
  refine ⟨L, p, hLcard, hpm, ?_⟩
  intro ω hω
  refine ⟨(hpf ω hω).1, ?_⟩
  intro c
  have hw := hLwitness (obs ω) (fun c => p c ω) (hpf ω hω).1 c
  exact ⟨hw.1, (hpf ω hω).2 c, hw.2⟩

/-- The representatives' own witness rows also give their uniform
coefficient budget from the bounded original field-value lists. -/
theorem exists_list_witness_coefficient_constant (D : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : Polynomial ℝ), p.natDegree ≤ D →
      ∀ (K ε V : ℝ), 1 ≤ K → 0 < ε → 0 ≤ V →
      ∀ (values : ℝ → Finset ℤ) (S : Set ℝ), MeasurableSet S →
      S ⊆ Icc (0 : ℝ) 1 → ENNReal.ofReal K⁻¹ ≤ volume S →
      (∀ t ∈ S, ∀ z ∈ values t, |ε*(z : ℝ)| ≤ V) →
      (∀ t ∈ S, ∃ z ∈ values t, |p.eval t-ε*(z : ℝ)| ≤ K*ε) →
      ∀ k : ℕ, |p.coeff k| ≤ C*(8*((D : ℝ)+1)*K)^D*(V+K*ε) := by
  obtain ⟨C, hC, hcoeff⟩ := exists_long_witness_coefficient_constant D
  refine ⟨C, hC, ?_⟩
  intro p hp K ε V hK hε hV values S _ hS hmass hvalues hfit
  have hKpos : 0 < K := lt_of_lt_of_le (by norm_num) hK
  have hbound (t : ℝ) (ht : t ∈ S) : |p.eval t| ≤ V+K*ε := by
    obtain ⟨z, hz, hclose⟩ := hfit t ht
    have htri := abs_add_le (p.eval t-ε*(z : ℝ)) (ε*(z : ℝ))
    rw [sub_add_cancel] at htri
    linarith [hvalues t ht z hz]
  have h := hcoeff p hp S (fun t => p.eval t) K⁻¹ (V+K*ε) 0
    (inv_pos.mpr hKpos) (inv_le_one_of_one_le₀ hK) (by positivity) le_rfl hS hmass hbound
    (by intro t _; simp)
  simpa only [div_inv_eq_mul, add_zero] using h

end Submission.Obl.k4_scalar_grid_cartesian_field.Cart
