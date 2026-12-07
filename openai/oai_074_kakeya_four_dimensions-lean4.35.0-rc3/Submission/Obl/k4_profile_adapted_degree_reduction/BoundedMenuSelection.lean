import Submission.Obl.k4_scalar_graph_residual_discovery.OriginalWorldChoice

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open scoped BigOperators ENNReal

noncomputable section

/-- Choose at most one menu member per original fragment. An empty menu
uses `none`, so no inhabited palette or positive component is assumed. -/
theorem exists_optional_bounded_menu_selection {I J : Type*} [Fintype I] [Fintype J]
    (menu : I → Finset J) (v : I → J → ENNReal) (K : ℕ)
    (hcard : ∀ i, (menu i).card ≤ K) (hoff : ∀ i j, j ∉ menu i → v i j = 0) :
    ∃ select : I → Option J, ∀ i,
      (∑ j, v i j) ≤ (K : ENNReal)*(select i).elim 0 (v i) := by
  classical
  have hmax (i : I) : ∃ a : Option J, ∀ j : Option J, j.elim 0 (v i) ≤ a.elim 0 (v i) := by
    obtain ⟨a, _, ha⟩ := Finset.exists_max_image (Finset.univ : Finset (Option J))
      (fun j => j.elim 0 (v i)) Finset.univ_nonempty
    exact ⟨a, fun j => ha j (Finset.mem_univ _)⟩
  choose select hselect using hmax
  refine ⟨select, ?_⟩
  intro i
  calc
    (∑ j, v i j) = ∑ j ∈ menu i, v i j :=
      (Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => hoff i j hj)).symm
    _ ≤ ∑ _ ∈ menu i, (select i).elim 0 (v i) :=
      Finset.sum_le_sum fun j _ => hselect i (some j)
    _ = ((menu i).card : ENNReal)*(select i).elim 0 (v i) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (K : ENNReal)*(select i).elim 0 (v i) :=
      mul_le_mul' (by exact_mod_cast hcard i) le_rfl

/-- A finite menu spends only its multiplicity times the sum of the complete
original references. This permits selection against those full references. -/
theorem exists_dense_menu_component {I J : Type*} [Fintype I] [Fintype J]
    (menu : J → Finset I) (weight prior : J → ENNReal) (mass : I → J → ENNReal)
    {K density : ℝ} (hK : 0 < K) (hδ : 0 < density)
    (hmenu : ∀ j, ((menu j).card : ℝ) ≤ K)
    (hprior : ∑ j, weight j * prior j ≤ 1)
    (hmass : ENNReal.ofReal density ≤ ∑ i, ∑ j, weight j * mass i j)
    (hzero : ∀ i j, prior j = 0 → mass i j = 0)
    (hoff : ∀ i j, i ∉ menu j → mass i j = 0) :
    ∃ i j, i ∈ menu j ∧ weight j ≠ 0 ∧ prior j ≠ 0 ∧
      ENNReal.ofReal (density / (2 * K)) * prior j ≤ mass i j := by
  classical
  let a := ENNReal.ofReal K
  have ha : a ≠ 0 := by dsimp [a]; positivity
  have hat : a ≠ ⊤ := ENNReal.ofReal_ne_top
  let w (p : I × J) := a⁻¹ * weight p.2
  let r (p : I × J) := if p.1 ∈ menu p.2 then prior p.2 else 0
  let v (p : I × J) := mass p.1 p.2
  have hbudget : (∑ p : I × J, weight p.2 * r p) ≤ a := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    calc
      (∑ j, ∑ i, weight j * r (i, j)) =
          ∑ j, ((menu j).card : ENNReal) * (weight j * prior j) := by
        apply Finset.sum_congr rfl
        intro j _
        simp only [r, mul_ite, mul_zero, ← Finset.sum_filter]
        simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
          nsmul_eq_mul]
      _ ≤ ∑ j, a * (weight j * prior j) := by
        apply Finset.sum_le_sum
        intro j _
        apply mul_le_mul' _ le_rfl
        simpa only [a, ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal (hmenu j)
      _ = a * (∑ j, weight j * prior j) := (Finset.mul_sum ..).symm
      _ ≤ a * 1 := mul_le_mul' le_rfl hprior
      _ = a := mul_one _
  have hscaled : (∑' p, w p * r p) ≤ 1 := by
    rw [tsum_fintype]
    calc
      _ = a⁻¹ * ∑ p : I × J, weight p.2 * r p := by
        simp only [w, ← mul_assoc, Finset.mul_sum]
      _ ≤ a⁻¹ * a := mul_le_mul' le_rfl hbudget
      _ = 1 := ENNReal.inv_mul_cancel ha hat
  have hscaledMass : ENNReal.ofReal (density / K) ≤ ∑' p, w p * v p := by
    rw [tsum_fintype]
    have hreal : ENNReal.ofReal (density / K) = a⁻¹ * ENNReal.ofReal density := by
      rw [ENNReal.ofReal_div_of_pos hK]
      change ENNReal.ofReal density * a⁻¹ = _
      exact mul_comm _ _
    rw [hreal]
    calc
      _ ≤ a⁻¹ * ∑ i, ∑ j, weight j * mass i j := mul_le_mul' le_rfl hmass
      _ = _ := by
        rw [Fintype.sum_prod_type]
        simp only [w, v, Finset.mul_sum, mul_assoc]
  have hzero' (p : I × J) (hp : r p = 0) : v p = 0 := by
    by_cases hm : p.1 ∈ menu p.2
    · exact hzero _ _ (by simpa only [r, ite_eq_left hm] using hp)
    · exact hoff _ _ hm
  obtain ⟨p, hw, hr, hv⟩ :=
    Submission.Obl.k4_scalar_graph_residual_discovery.exists_original_weighted_dense_component
      w r v (div_pos hδ hK) hscaled hscaledMass hzero'
  have hm : p.1 ∈ menu p.2 := by
    by_contra hn
    exact hr (by simp only [r, ite_eq_right hn])
  refine ⟨p.1, p.2, hm, ?_, ?_, ?_⟩
  · intro hz
    exact hw (by simp only [w, hz, mul_zero])
  · intro hz
    exact hr (by simp only [r, ite_eq_left hm, hz])
  · simpa only [r, v, ite_eq_left hm, div_div, mul_comm K 2] using hv

end
end Submission.Obl.k4_profile_adapted_degree_reduction
