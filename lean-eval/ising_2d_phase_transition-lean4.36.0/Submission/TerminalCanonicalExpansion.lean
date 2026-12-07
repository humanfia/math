import Submission.TerminalMatchingExterior

open scoped BigOperators

namespace Submission.TerminalCanonicalExpansion

open LeanEval.Analysis.IsingPhaseTransition
open Submission.Helpers Submission.TerminalCoefficientScaling
open Submission.TerminalCentralPfaffian
open Submission.TerminalDividedExpansion
open Submission.TerminalMatchingExterior

variable {L : ℕ} [NeZero L]

abbrev EvenBondSet (L : ℕ) [NeZero L] :=
  {A : Finset (IsingBond L) // IsEvenSubgraph A}

def halfIncidence (A : EvenBondSet L) (p : IsingSite L) : ℕ :=
  incidenceCount A.1 p / 2

theorem two_mul_halfIncidence
    (A : EvenBondSet L) (p : IsingSite L) :
    2 * halfIncidence A p = incidenceCount A.1 p := by
  rcases A.2 p with ⟨d, hd⟩
  simp only [halfIncidence, hd]
  omega

theorem halfIncidence_le_two
    (A : EvenBondSet L) (p : IsingSite L) :
    halfIncidence A p ≤ 2 := by
  have hdegree := incidenceCount_le_four A.1 p
  have hhalf := two_mul_halfIncidence A p
  omega

def localMultiplicity (A : EvenBondSet L) (p : IsingSite L) : ℕ :=
  2 - halfIncidence A p

theorem localMultiplicity_add_halfIncidence
    (A : EvenBondSet L) (p : IsingSite L) :
    localMultiplicity A p + halfIncidence A p = 2 := by
  rw [localMultiplicity]
  have hle := halfIncidence_le_two A p
  omega

theorem sum_halfIncidence (A : EvenBondSet L) :
    ∑ p : IsingSite L, halfIncidence A p = A.1.card := by
  have hdegree := sum_incidenceCount A.1
  have hrewrite :
      (∑ p : IsingSite L, incidenceCount A.1 p) =
        ∑ p : IsingSite L, 2 * halfIncidence A p := by
    apply Finset.sum_congr rfl
    intro p _
    exact (two_mul_halfIncidence A p).symm
  rw [hrewrite, ← Finset.mul_sum] at hdegree
  omega

theorem sum_localMultiplicity (A : EvenBondSet L) :
    (∑ p : IsingSite L, localMultiplicity A p) + A.1.card =
      2 * L ^ 2 := by
  have hsum :
      (∑ p : IsingSite L, localMultiplicity A p) +
          ∑ p : IsingSite L, halfIncidence A p =
        ∑ _p : IsingSite L, 2 := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _
    exact localMultiplicity_add_halfIncidence A p
  rw [sum_halfIncidence] at hsum
  simpa [Submission.Helpers.card_isingsite L, mul_comm] using hsum

def evenExpansionMultiset (A : EvenBondSet L) :
    Multiset (FormIndex L) :=
  ((Finset.univ : Finset (IsingSite L)).1.bind fun p =>
      Multiset.replicate (localMultiplicity A p) (Sum.inl p)) +
    A.1.1.map Sum.inr

theorem count_evenExpansionMultiset_inl
    (A : EvenBondSet L) (p : IsingSite L) :
    Multiset.count (Sum.inl p) (evenExpansionMultiset A) =
      localMultiplicity A p := by
  classical
  simp [evenExpansionMultiset, Multiset.count_bind,
    Multiset.count_replicate]

theorem count_evenExpansionMultiset_inr
    (A : EvenBondSet L) (e : IsingBond L) :
    Multiset.count (Sum.inr e) (evenExpansionMultiset A) =
      if e ∈ A.1 then 1 else 0 := by
  classical
  rw [evenExpansionMultiset, Multiset.count_add, Multiset.count_bind]
  simp only [Multiset.count_replicate]
  simp
  rw [Multiset.count_map_eq_count' Sum.inr A.1.1 Sum.inr_injective e]
  by_cases he : e ∈ A.1
  · rw [if_pos he]
    exact Multiset.count_eq_one_of_mem A.1.2 he
  · rw [if_neg he]
    exact Multiset.count_eq_zero_of_notMem he

theorem card_evenExpansionMultiset (A : EvenBondSet L) :
    (evenExpansionMultiset A).card = 2 * L ^ 2 := by
  rw [evenExpansionMultiset, Multiset.card_add, Multiset.card_bind,
    Multiset.card_map]
  simp only [Function.comp_apply, Multiset.card_replicate]
  change (∑ p : IsingSite L, localMultiplicity A p) + A.1.card =
    2 * L ^ 2
  exact sum_localMultiplicity A

def evenExpansionSym (A : EvenBondSet L) :
    Sym (FormIndex L) (2 * L ^ 2) :=
  ⟨evenExpansionMultiset A, card_evenExpansionMultiset A⟩

theorem evenExpansionSym_mem (A : EvenBondSet L) :
    evenExpansionSym A ∈
      (Finset.univ : Finset (FormIndex L)).sym (2 * L ^ 2) := by
  apply Finset.mem_sym_iff.2
  simp

theorem edgeSupport_evenExpansionSym (A : EvenBondSet L) :
    edgeSupport
        ((evenExpansionSym A : Sym (FormIndex L) (2 * L ^ 2)) :
          Multiset (FormIndex L)) = A.1 := by
  ext e
  by_cases he : e ∈ A.1 <;>
    simp [edgeSupport, evenExpansionSym,
      count_evenExpansionMultiset_inr, he]

theorem evenExpansionSym_injective :
    Function.Injective (evenExpansionSym (L := L)) := by
  intro A B h
  apply Subtype.ext
  rw [← edgeSupport_evenExpansionSym A,
    ← edgeSupport_evenExpansionSym B, h]

theorem site_count_eq_localMultiplicity_of_coefficient_ne
    {i : Fin 4} {t : ℝ}
    {k : Sym (FormIndex L) (2 * L ^ 2)}
    (hcoeff : centralTopCoefficient
      (expansionTerm i t (k : Multiset (FormIndex L))) ≠ 0)
    (p : IsingSite L) :
    Multiset.count (Sum.inl p) (k : Multiset (FormIndex L)) =
      localMultiplicity
        ⟨edgeSupport (k : Multiset (FormIndex L)),
          edgeSupport_isEvenSubgraph_of_coefficient_ne hcoeff⟩ p := by
  let A : EvenBondSet L :=
    ⟨edgeSupport (k : Multiset (FormIndex L)),
      edgeSupport_isEvenSubgraph_of_coefficient_ne hcoeff⟩
  have hedge (e : IsingBond L) :
      Multiset.count (Sum.inr e) (k : Multiset (FormIndex L)) ≤ 1 :=
    edgeMultiplicity_le_one_of_coefficient_ne hcoeff e
  have hweight := siteWeight_eq_four_of_coefficient_ne hcoeff p
  rw [siteWeight, edgeWeightSum_eq_incidenceCount k hedge p] at hweight
  have hhalf := two_mul_halfIncidence A p
  change Multiset.count (Sum.inl p) (k : Multiset (FormIndex L)) =
    localMultiplicity A p
  rw [localMultiplicity]
  change 2 * halfIncidence A p =
    incidenceCount (edgeSupport (k : Multiset (FormIndex L))) p at hhalf
  omega

theorem eq_evenExpansionSym_of_coefficient_ne
    {i : Fin 4} {t : ℝ}
    {k : Sym (FormIndex L) (2 * L ^ 2)}
    (hcoeff : centralTopCoefficient
      (expansionTerm i t (k : Multiset (FormIndex L))) ≠ 0) :
    k = evenExpansionSym
      ⟨edgeSupport (k : Multiset (FormIndex L)),
        edgeSupport_isEvenSubgraph_of_coefficient_ne hcoeff⟩ := by
  apply Sym.ext
  rw [Multiset.ext]
  intro a
  cases a with
  | inl p =>
      rw [site_count_eq_localMultiplicity_of_coefficient_ne hcoeff p]
      exact (count_evenExpansionMultiset_inl _ p).symm
  | inr e =>
      have hedge :=
        edgeMultiplicity_le_one_of_coefficient_ne hcoeff e
      change Multiset.count (Sum.inr e) (k : Multiset (FormIndex L)) =
        Multiset.count (Sum.inr e)
          (evenExpansionMultiset
            ⟨edgeSupport (k : Multiset (FormIndex L)),
              edgeSupport_isEvenSubgraph_of_coefficient_ne hcoeff⟩)
      rw [count_evenExpansionMultiset_inr,
        count_edge_eq_indicator_of_le_one k (fun e =>
          edgeMultiplicity_le_one_of_coefficient_ne hcoeff e) e]

end Submission.TerminalCanonicalExpansion
