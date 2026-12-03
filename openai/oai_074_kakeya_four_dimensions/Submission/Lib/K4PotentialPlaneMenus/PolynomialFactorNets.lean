/- Adapted from: here:o267
   Session x0945, commit 0ec669f1, Submission/Obl/k4_original_potential_reference_completion/PolynomialFactorNets.lean.
   General library export; earlier provenance comments are retained below. -/
import Submission.Lib.K4PotentialPlaneMenus.Basic
import Submission.Lib.K4PotentialPlaneMenus.FiniteLineNorming

namespace Submission.Lib.K4PotentialPlaneMenus

open Set
open scoped BigOperators

noncomputable section

/-- The approximate affine factors of a polynomial admit a degree-sized
parameter net whenever its value is larger than the explicit norming error.
The global finite parameter family may have arbitrary cardinality. -/
theorem polynomial_factor_parameter_net (q : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type} [Fintype ι]
      (P : MvPolynomial (Fin 2) ℝ), P.totalDegree ≤ q →
      ∀ (a b : ι → ℝ) (Good : ι → Prop) (K E x y : ℝ),
      1 ≤ K → 0 ≤ E → |x| ≤ 1 → |y| ≤ 1 →
      C * K ^ (2 * q) * E < |MvPolynomial.eval ![x, y] P| →
      (∀ i, Good i → |a i| ≤ K ∧ |b i| ≤ K) →
      (∀ i, Good i → ∀ t ∈ Icc (-1 : ℝ) 1,
        |MvPolynomial.eval ![t, a i * t + b i] P| ≤ E) →
      ∃ S : Finset ι, S.card ≤ q ∧
        (∀ i ∈ S, Good i) ∧
        ∀ i, Good i → ∃ j ∈ S, max |a i - a j| |b i - b j| < K⁻¹ := by
  obtain ⟨C, hC, hnorm⟩ := polynomial_bound_of_finite_line_fits q
  refine ⟨C, hC, ?_⟩
  intro ι inst P hP a b Good K E x y hK hE hx hy hlarge hcoord hfit
  classical
  have hK0 : 0 < K := by linarith
  let sep (i j : ι) : Prop := K⁻¹ ≤ max |a i - a j| |b i - b j|
  have hsymm {i j : ι} : sep i j → sep j i := by
    intro h
    change K⁻¹ ≤ max |a j - a i| |b j - b i|
    rw [abs_sub_comm (a j) (a i), abs_sub_comm (b j) (b i)]
    exact h
  have hcard (S : Finset ι) (hS : ∀ i ∈ S, Good i)
      (hpair : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → sep i j) : S.card ≤ q := by
    by_contra hc
    have hc' : q + 1 ≤ S.card := by omega
    obtain ⟨U, hUS, hU⟩ := Finset.exists_subset_card_eq hc'
    let e : Fin (q + 1) ≃ U := (Finset.equivFinOfCardEq hU).symm
    have hG (i : Fin (q + 1)) : Good (e i).1 := hS _ (hUS (e i).2)
    have hs (i j : Fin (q + 1)) (hij : i ≠ j) :
        K⁻¹ ≤ max |a (e i).1 - a (e j).1| |b (e i).1 - b (e j).1| := by
      apply hpair _ (hUS (e i).2) _ (hUS (e j).2)
      intro he
      exact hij (e.injective (Subtype.ext he))
    have hb := hnorm P hP (fun i => a (e i).1) (fun i => b (e i).1) K E hK hE
      (fun i => (hcoord _ (hG i)).1) (fun i => (hcoord _ (hG i)).2) hs
      (fun i => hfit _ (hG i)) x y hx hy
    exact (not_lt_of_ge hb) hlarge
  let candidates := Finset.univ.powerset.filter (fun S : Finset ι =>
    (∀ i ∈ S, Good i) ∧ ∀ i ∈ S, ∀ j ∈ S, i ≠ j → sep i j)
  have hne : candidates.Nonempty := ⟨∅, by simp [candidates]⟩
  obtain ⟨S, hS, hmax⟩ := candidates.exists_maximal hne
  have hg := (Finset.mem_filter.mp hS).2.1
  have hp := (Finset.mem_filter.mp hS).2.2
  refine ⟨S, hcard S hg hp, hg, ?_⟩
  intro i hi
  by_cases his : i ∈ S
  · refine ⟨i, his, ?_⟩
    simpa using inv_pos.mpr hK0
  · by_contra! hfar
    have hip : ∀ j ∈ S, sep i j := by
      intro j hj
      exact hfar j hj
    have hins : insert i S ∈ candidates := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_, ?_⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact hi
        · exact hg j hj
      · intro j hj k hk hjk
        rcases Finset.mem_insert.mp hj with hji | hjS
        · subst j
          rcases Finset.mem_insert.mp hk with hki | hkS
          · exact False.elim (hjk hki.symm)
          · exact hip k hkS
        · rcases Finset.mem_insert.mp hk with hki | hkS
          · subst k
            exact hsymm (hip j hjS)
          · exact hp j hjS k hkS hjk
    exact his ((hmax hins (Finset.subset_insert i S)) (Finset.mem_insert_self i S))

end

end Submission.Lib.K4PotentialPlaneMenus
