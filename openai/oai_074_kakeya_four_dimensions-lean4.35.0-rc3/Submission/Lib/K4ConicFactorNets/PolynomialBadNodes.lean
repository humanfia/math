/- Adapted from: here:o267
   Session x1028, commit 44cb49b0, Submission/Obl/k4_original_potential_reference_completion/PolynomialBadNodes.lean.
   General conic-factor library export; the proofs are our own. -/
import Submission.Lib.K4PolynomialNorming.LagrangeConditioning

namespace Submission.Lib.K4ConicFactorNets.ConicFactors

noncomputable section

open Polynomial

/-- A polynomial with one large coefficient has at most its degree many
small values on a separated finite grid, at the displayed threshold. -/
theorem polynomial_bad_nodes_card {ι : Type*} [Fintype ι]
    (p : Polynomial ℝ) (D : ℕ) (hp : p.natDegree ≤ D) (x : ι → ℝ) (K eps : ℝ)
    (hK : 2 ≤ K) (heps : 0 ≤ eps) (hx : ∀ i, |x i| ≤ K)
    (hsep : ∀ i j, i ≠ j → K⁻¹ ≤ |x i-x j|)
    (hlarge : ∃ n, K^(4*D)*eps < |p.coeff n|) :
    (Finset.univ.filter (fun i => |p.eval (x i)| ≤ eps)).card ≤ D := by
  classical
  by_contra hn
  have hcard : D+1 ≤ (Finset.univ.filter (fun i => |p.eval (x i)| ≤ eps)).card := by omega
  obtain ⟨S,hS,hcardS⟩ := Finset.exists_subset_card_eq hcard
  let e : Fin (D+1) ≃ S := (Finset.equivFinOfCardEq hcardS).symm
  have hvalues (i : Fin (D+1)) : |p.eval (x (e i).1)| ≤ eps :=
    (Finset.mem_filter.mp (hS (e i).2)).2
  have hse (i j : Fin (D+1)) (hij : i ≠ j) : K⁻¹ ≤ |x (e i).1-x (e j).1| := by
    apply hsep
    intro hh
    exact hij (e.injective (Subtype.ext hh))
  obtain ⟨n,hn⟩ := hlarge
  have hb := Submission.Lib.K4PolynomialNorming.real_polynomial_coeff_le_of_separated_values_power
    p D hp (fun i => x (e i).1) K eps hK heps (fun i => hx _) hse hvalues n
  exact (not_lt_of_ge hb) hn

/-- A common set of slices avoids the small-value nodes of EVERY pair's
bounded-degree resultant. The number of conics, rather than the ambient
parameter family, determines the fixed grid size. -/
theorem exists_common_polynomial_good_nodes (q D : ℕ)
    (x : Fin (D*(q+1)^2+(q+1)) → ℝ) (K eps : ℝ)
    (hK : 2 ≤ K) (heps : 0 ≤ eps) (hx : ∀ i, |x i| ≤ 1)
    (hsep : ∀ i j, i ≠ j → K⁻¹ ≤ |x i-x j|)
    (R : Fin (q+1) → Fin (q+1) → Polynomial ℝ)
    (hdegree : ∀ i j, i ≠ j → (R i j).natDegree ≤ D)
    (hlarge : ∀ i j, i ≠ j → ∃ n, K^(4*D)*eps < |(R i j).coeff n|) :
    ∃ u : Fin (q+1) → ℝ, (∀ i, |u i| ≤ 1) ∧
      (∀ i j, i ≠ j → K⁻¹ ≤ |u i-u j|) ∧
      ∀ k i j, i ≠ j → eps < |(R i j).eval (u k)| := by
  classical
  let bad (i j : Fin (q+1)) : Finset (Fin (D*(q+1)^2+(q+1))) :=
    if i = j then ∅ else Finset.univ.filter (fun k => |(R i j).eval (x k)| ≤ eps)
  have hbad (i j : Fin (q+1)) : (bad i j).card ≤ D := by
    by_cases hij : i = j
    · simp [bad,hij]
    · simpa only [bad,if_neg hij] using
        polynomial_bad_nodes_card (R i j) D (hdegree i j hij) x K eps hK heps (fun i => (hx i).trans (by linarith only [hK])) hsep (hlarge i j hij)
  let B := Finset.univ.biUnion (fun ij : Fin (q+1) × Fin (q+1) => bad ij.1 ij.2)
  have hB : B.card ≤ D*(q+1)^2 := by
    apply Finset.card_biUnion_le.trans
    calc
      _ ≤ ∑ _ij : Fin (q+1) × Fin (q+1), D := Finset.sum_le_sum (fun ij _ => hbad _ _)
      _ = _ := by simp [pow_two]; ring
  have hgood : q+1 ≤ Bᶜ.card := by
    rw [Finset.card_compl,Fintype.card_fin]
    omega
  obtain ⟨S,hSB,hS⟩ := Finset.exists_subset_card_eq hgood
  let e : Fin (q+1) ≃ S := (Finset.equivFinOfCardEq hS).symm
  let u := fun i : Fin (q+1) => x (e i).1
  refine ⟨u,fun i => hx _,?_,?_⟩
  · intro i j hij
    apply hsep
    intro hh
    exact hij (e.injective (Subtype.ext hh))
  · intro k i j hij
    have hout : (e k).1 ∉ B := Finset.mem_compl.mp (hSB (e k).2)
    by_contra hn
    apply hout
    apply Finset.mem_biUnion.mpr
    refine ⟨(i,j),Finset.mem_univ _,?_⟩
    simp only [bad,if_neg hij,Finset.mem_filter,Finset.mem_univ,true_and]
    exact le_of_not_gt hn

end

end Submission.Lib.K4ConicFactorNets.ConicFactors
