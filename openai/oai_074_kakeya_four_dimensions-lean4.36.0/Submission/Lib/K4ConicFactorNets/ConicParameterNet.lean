/- Adapted from: here:o267
   Session x1028, commit 44cb49b0, Submission/Obl/k4_original_potential_reference_completion/ConicParameterNet.lean.
   General conic-factor library export; the proofs are our own. -/
import Submission.Lib.K4ConicFactorNets.ConicGraphNorming
import Submission.Lib.K4ConicFactorNets.ConicSliceSeparation

namespace Submission.Lib.K4ConicFactorNets.ConicFactors

noncomputable section

open MvPolynomial Polynomial Set

def conicCoefficientDistance {ι : Type*} (b c : ι → Polynomial ℝ) (i j : ι) : ℝ :=
  max (b i-b j).supNorm (c i-c j).supNorm

lemma conicCoefficientDistance_symm {ι : Type*} (b c : ι → Polynomial ℝ) (i j : ι) :
    conicCoefficientDistance b c i j = conicCoefficientDistance b c j i := by
  unfold conicCoefficientDistance
  rw [supNorm_sub_comm (b i) (b j),supNorm_sub_comm (c i) (c j)]

set_option maxRecDepth 4096 in
/-- A degree-sized GLOBAL net for approximately vanishing nonsingular
conic graphs. The explicit resultant and root-separation budgets have
only fixed powers; no common fine-velocity palette is an input. -/
theorem exists_conic_parameter_net_constant :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (q : ℕ) {ι : Type} [Fintype ι]
      (P : MvPolynomial (Fin 2) ℝ) (b c : ι → Polynomial ℝ) (g : ι → ℝ → ℝ)
      (Good : ι → Prop) (K V zeta E : ℝ),
      P.totalDegree ≤ q → 2 ≤ K → 1 ≤ V → K ≤ V → 0 ≤ zeta → 0 ≤ E →
      96*K^3/V ≤ zeta →
      C₀*(2*K)^140*(conicSliceCount q : ℝ)^16*zeta < (K⁻¹)^50 →
      (∀ i, Good i → (b i).natDegree ≤ 1 ∧ (c i).natDegree ≤ 2) →
      (∀ i, Good i → (b i).supNorm ≤ K ∧ (c i).supNorm ≤ K) →
      (∀ i, Good i → K⁻¹ ≤ |polynomialBinaryDisc (conicDiscriminant (b i) (c i))|) →
      (∀ i, Good i → ∀ x ∈ Icc (-1 : ℝ) 1, |g i x| ≤ K ∧
        (g i x)^2+(b i).eval x*g i x+(c i).eval x = 0) →
      (∀ i, Good i → ∀ x ∈ Icc (-1 : ℝ) 1, |MvPolynomial.eval ![x,g i x] P| ≤ E) →
      ∀ x y : ℝ, |x| ≤ 1 → |y| ≤ 1 →
      ((q : ℝ)+1)^2*E*(V*(1+V))^q*((conicSliceCount q : ℝ)*(1+conicSliceCount q))^q <
        |MvPolynomial.eval ![x,y] P| →
      ∃ S : Finset ι, S.card ≤ q ∧ (∀ i ∈ S, Good i) ∧
        ∀ i, Good i → ∃ j ∈ S, conicCoefficientDistance b c i j < K⁻¹ := by
  obtain ⟨C₀,hC₀,hcoefficient⟩ := exists_separated_conic_slice_coefficient
  refine ⟨C₀,hC₀,?_⟩
  intro q ι _ P b c g Good K V zeta E hP hK hV hKV hzeta hE hrootBudget hresultBudget
    hdegree hsize hdisc hgraph hfit x y hx hy hlargeP
  classical
  have hK0 : 0 < K := by linarith only [hK]
  have hcard (S : Finset ι) (hS : ∀ i ∈ S, Good i)
      (hpair : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → K⁻¹ ≤ conicCoefficientDistance b c i j) :
      S.card ≤ q := by
    by_contra hn
    have hn' : q+1 ≤ S.card := by omega
    obtain ⟨U,hUS,hU⟩ := Finset.exists_subset_card_eq hn'
    let e : Fin (q+1) ≃ U := (Finset.equivFinOfCardEq hU).symm
    let f : Fin (q+1) → ι := fun i => (e i).1
    have hf (i : Fin (q+1)) : f i ∈ S := hUS (e i).2
    have hg (i : Fin (q+1)) : Good (f i) := hS _ (hf i)
    have hfi (i j : Fin (q+1)) (hij : i ≠ j) : f i ≠ f j := by
      intro hh
      exact hij (e.injective (Subtype.ext hh))
    have hcoeff (i j : Fin (q+1)) (hij : i ≠ j) : ∃ n,
        (conicSliceCount q : ℝ)^16*zeta <
          |(conicResultant (b (f i)) (c (f i)) (b (f j)-b (f i)) (c (f j)-c (f i))).coeff n| := by
      exact hcoefficient _ _ _ _ K (conicSliceCount q) zeta hK hzeta
        (hdegree _ (hg i)).1 (hdegree _ (hg i)).2 (hdegree _ (hg j)).1 (hdegree _ (hg j)).2
        (hsize _ (hg i)).1 (hsize _ (hg i)).2 (hsize _ (hg j)).1 (hsize _ (hg j)).2
        (hdisc _ (hg i)) (hpair _ (hf i) _ (hf j) (hfi i j hij)) hresultBudget
    have hbnd := polynomial_bound_of_conic_graph_fits q P hP (fun i => b (f i)) (fun i => c (f i))
      (fun i => g (f i)) K V zeta E (by linarith only [hK]) hV hKV hzeta hE hrootBudget
      (fun i => (hdegree _ (hg i)).1) (fun i => (hdegree _ (hg i)).2)
      (fun i => (hsize _ (hg i)).1) (fun i t ht => (hgraph _ (hg i) t ht).1)
      (fun i t ht => (hgraph _ (hg i) t ht).2) hcoeff
      (fun i t ht => hfit _ (hg i) t ht) x y hx hy
    exact (not_lt_of_ge hbnd) hlargeP
  let family := Finset.univ.powerset.filter (fun S : Finset ι =>
    (∀ i ∈ S, Good i) ∧ ∀ i ∈ S, ∀ j ∈ S, i ≠ j → K⁻¹ ≤ conicCoefficientDistance b c i j)
  have hne : family.Nonempty := ⟨∅,by simp [family]⟩
  obtain ⟨S,hS,hmax⟩ := family.exists_maximal hne
  have hGood := (Finset.mem_filter.mp hS).2.1
  have hpair := (Finset.mem_filter.mp hS).2.2
  refine ⟨S,hcard S hGood hpair,hGood,?_⟩
  intro i hi
  by_cases his : i ∈ S
  · refine ⟨i,his,?_⟩
    simpa only [conicCoefficientDistance,sub_self,Polynomial.supNorm_zero,max_self] using inv_pos.mpr hK0
  · by_contra! hfar
    have hins : insert i S ∈ family := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),?_,?_⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact hi
        · exact hGood j hj
      · intro j hj k hk hjk
        by_cases hji : j = i
        · subst j
          have hkS : k ∈ S := (Finset.mem_insert.mp hk).resolve_left (Ne.symm hjk)
          exact hfar k hkS
        · have hjS : j ∈ S := (Finset.mem_insert.mp hj).resolve_left hji
          by_cases hki : k = i
          · subst k
            rw [conicCoefficientDistance_symm b c j i]
            exact hfar j hjS
          · have hkS : k ∈ S := (Finset.mem_insert.mp hk).resolve_left hki
            exact hpair j hjS k hkS hjk
    exact his ((hmax hins (Finset.subset_insert i S)) (Finset.mem_insert_self i S))

end

end Submission.Lib.K4ConicFactorNets.ConicFactors
