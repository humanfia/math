import Submission.TerminalCanonicalExpansion

open scoped BigOperators

namespace Submission.TerminalCanonicalExterior

open ExteriorAlgebra
open LeanEval.Analysis.IsingPhaseTransition
open Submission.ExteriorCenter Submission.ExteriorPfaffian
open Submission.ExteriorWord
open Submission.Helpers
open Submission.TerminalCanonicalExpansion
open Submission.TerminalCentralForm
open Submission.TerminalCentralPfaffian
open Submission.TerminalCoefficientScaling
open Submission.TerminalDividedExpansion
open Submission.TerminalMatchingExterior
open Submission.TerminalMatrix

variable {L : ℕ} [NeZero L]

def siteMatchingWord
    (A : Finset (IsingBond L)) (p : IsingSite L) :
    List (Terminal L) :=
  match directionSelected A p 0, directionSelected A p 1,
      directionSelected A p 2, directionSelected A p 3 with
  | false, false, false, false => [(p, 0), (p, 1), (p, 2), (p, 3)]
  | true, true, false, false => [(p, 2), (p, 3)]
  | true, false, true, false => [(p, 1), (p, 3)]
  | true, false, false, true => [(p, 1), (p, 2)]
  | false, true, true, false => [(p, 0), (p, 3)]
  | false, true, false, true => [(p, 0), (p, 2)]
  | false, false, true, true => [(p, 0), (p, 1)]
  | true, true, true, true => []
  | _, _, _, _ => [(p, 0), (p, 0)]

theorem coe_localComplementFactor
    (A : Finset (IsingBond L)) (p : IsingSite L) :
    (localComplementFactor A p :
        ExteriorAlgebra ℝ (Coordinate (Terminal L))) =
      wedgeWord coordinateBasis (siteMatchingWord A p) := by
  generalize h0 : directionSelected A p 0 = b0
  generalize h1 : directionSelected A p 1 = b1
  generalize h2 : directionSelected A p 2 = b2
  generalize h3 : directionSelected A p 3 = b3
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
    simp [localComplementFactor, siteMatchingWord, h0, h1, h2, h3,
      wedgeWord, centralSiteTopWedge, edgeWedge, mul_assoc]

theorem centralEdgeWedge_swap
    (a b : Terminal L) :
    centralEdgeWedge b a = -centralEdgeWedge a b := by
  apply Subtype.ext
  exact edgeWedge_swap a b

theorem centralEdgeWedge_mul_same_left
    (a b c : Terminal L) :
    centralEdgeWedge a b * centralEdgeWedge a c = 0 := by
  apply Subtype.ext
  let ea := ExteriorAlgebra.ι ℝ (coordinateBasis a)
  let eb := ExteriorAlgebra.ι ℝ (coordinateBasis b)
  let ec := ExteriorAlgebra.ι ℝ (coordinateBasis c)
  have hswap : eb * ea = -(ea * eb) := by
    rw [eq_neg_iff_add_eq_zero]
    exact ExteriorAlgebra.ι_add_mul_swap _ _
  change (ea * eb) * (ea * ec) = 0
  calc
    (ea * eb) * (ea * ec) = ea * ((eb * ea) * ec) := by
      simp only [mul_assoc]
    _ = ea * (-(ea * eb) * ec) := by rw [hswap]
    _ = 0 := by
      simp only [neg_mul, mul_neg, mul_assoc]
      rw [← mul_assoc ea ea]
      rw [ExteriorAlgebra.ι_sq_zero, zero_mul]
      simp only [neg_zero]

theorem centralEdgeWedge_mul_eq_zero_of_share
    (a b c d : Terminal L)
    (h : a = c ∨ a = d ∨ b = c ∨ b = d) :
    centralEdgeWedge a b * centralEdgeWedge c d = 0 := by
  rcases h with h | h | h | h
  · subst c
    exact centralEdgeWedge_mul_same_left a b d
  · subst d
    rw [centralEdgeWedge_swap a c]
    calc
      centralEdgeWedge a b * -centralEdgeWedge a c =
          -(centralEdgeWedge a b * centralEdgeWedge a c) :=
            mul_neg _ _
      _ = 0 := by rw [centralEdgeWedge_mul_same_left]; simp
  · subst c
    rw [centralEdgeWedge_swap b a]
    calc
      -centralEdgeWedge b a * centralEdgeWedge b d =
          -(centralEdgeWedge b a * centralEdgeWedge b d) :=
            neg_mul _ _
      _ = 0 := by rw [centralEdgeWedge_mul_same_left]; simp
  · subst d
    rw [centralEdgeWedge_swap b a, centralEdgeWedge_swap b c]
    calc
      -centralEdgeWedge b a * -centralEdgeWedge b c =
          centralEdgeWedge b a * centralEdgeWedge b c :=
            neg_mul_neg _ _
      _ = 0 := centralEdgeWedge_mul_same_left b a c

theorem selectedDirection_mul_external_eq_zero
    (A : Finset (IsingBond L)) (p : IsingSite L)
    (d a b : Fin 4)
    (hd : directionSelected A p d = true)
    (hshare : d = a ∨ d = b) :
    centralEdgeWedge (p, a) (p, b) * externalMatchingFactor A = 0 := by
  have hmem : directionBond p d ∈ A := by
    simpa [directionSelected] using hd
  let e := directionBond p d
  let f : IsingBond L → CentralExterior (Terminal L) :=
    fun q => centralEdgeWedge (terminalBondStart q) (terminalBondEnd q)
  have hfactor :
      externalMatchingFactor A =
        f e * ∏ q ∈ A.erase e, f q := by
    rw [externalMatchingFactor]
    exact (Finset.mul_prod_erase A f hmem).symm
  rw [hfactor]
  have hterminal := directionBond_has_terminal p d
  have hzero :
      centralEdgeWedge (p, a) (p, b) *
          centralEdgeWedge (terminalBondStart e) (terminalBondEnd e) = 0 := by
    apply centralEdgeWedge_mul_eq_zero_of_share
    rcases hshare with rfl | rfl <;>
      rcases hterminal with hterminal | hterminal
    · exact Or.inl hterminal.symm
    · exact Or.inr (Or.inl hterminal.symm)
    · exact Or.inr (Or.inr (Or.inl hterminal.symm))
    · exact Or.inr (Or.inr (Or.inr hterminal.symm))
  calc
    centralEdgeWedge (p, a) (p, b) *
        (f e * ∏ q ∈ A.erase e, f q) =
      (centralEdgeWedge (p, a) (p, b) * f e) *
        ∏ q ∈ A.erase e, f q := by rw [mul_assoc]
    _ = 0 := by rw [hzero, zero_mul]

theorem normalizedLocal_mul_external_eq_complement
    (A : EvenBondSet L) (p : IsingSite L) :
    normalizedPower (localMultiplicity A p) (centralSiteLocalForm p) *
        externalMatchingFactor A =
      localComplementFactor A.1 p * externalMatchingFactor A.1 := by
  have hinc := incidenceCount_eq_directionSelected A.1 p
  have hlocal :
      localMultiplicity A p =
        2 - ((directionSelected A.1 p 0).toNat +
          (directionSelected A.1 p 1).toNat +
          (directionSelected A.1 p 2).toNat +
          (directionSelected A.1 p 3).toNat) / 2 := by
    rw [localMultiplicity, halfIncidence, hinc]
  have heven := A.2 p
  generalize h0 :
      directionSelected A.1 p 0 = b0 at hinc hlocal ⊢
  generalize h1 :
      directionSelected A.1 p 1 = b1 at hinc hlocal ⊢
  generalize h2 :
      directionSelected A.1 p 2 = b2 at hinc hlocal ⊢
  generalize h3 :
      directionSelected A.1 p 3 = b3 at hinc hlocal ⊢
  have hzero (a b : Fin 4)
      (hselected :
        directionSelected A.1 p a = true ∨
          directionSelected A.1 p b = true) :
      centralEdgeWedge (p, a) (p, b) *
          externalMatchingFactor A.1 = 0 := by
    rcases hselected with ha | hb
    · exact selectedDirection_mul_external_eq_zero A.1 p a a b ha (Or.inl rfl)
    · exact selectedDirection_mul_external_eq_zero A.1 p b a b hb (Or.inr rfl)
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3
  all_goals simp only [Bool.toNat_false, Bool.toNat_true] at hinc hlocal
  all_goals norm_num at hlocal
  all_goals rcases heven with ⟨m, hm⟩
  all_goals try omega
  all_goals rw [hlocal]
  all_goals try rw [normalizedPower_centralSiteLocalForm_two]
  all_goals simp [
      localComplementFactor, h0, h1, h2, h3,
      normalizedPower_zero, normalizedPower_one,
      centralSiteLocalForm, add_mul, hzero]

noncomputable def canonicalLocalProduct (A : EvenBondSet L) :
    CentralExterior (Terminal L) :=
  ∏ p : IsingSite L,
    normalizedPower (localMultiplicity A p) (centralSiteLocalForm p)

theorem canonicalLocalProduct_mul_external
    (A : EvenBondSet L) :
    canonicalLocalProduct A * externalMatchingFactor A.1 =
      (∏ p : IsingSite L, localComplementFactor A.1 p) *
        externalMatchingFactor A.1 := by
  classical
  have aux (s : Finset (IsingSite L)) :
      (∏ p ∈ s,
          normalizedPower (localMultiplicity A p)
            (centralSiteLocalForm p)) *
          externalMatchingFactor A.1 =
        (∏ p ∈ s, localComplementFactor A.1 p) *
          externalMatchingFactor A.1 := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert p s hp ih =>
        rw [Finset.prod_insert hp, Finset.prod_insert hp]
        calc
          (normalizedPower (localMultiplicity A p)
                (centralSiteLocalForm p) *
              ∏ q ∈ s,
                normalizedPower (localMultiplicity A q)
                  (centralSiteLocalForm q)) *
              externalMatchingFactor A.1 =
            (∏ q ∈ s,
                normalizedPower (localMultiplicity A q)
                  (centralSiteLocalForm q)) *
              (normalizedPower (localMultiplicity A p)
                (centralSiteLocalForm p) *
                externalMatchingFactor A.1) := by
                  ac_rfl
          _ = (∏ q ∈ s,
                normalizedPower (localMultiplicity A q)
                  (centralSiteLocalForm q)) *
              (localComplementFactor A.1 p *
                externalMatchingFactor A.1) := by
                  rw [normalizedLocal_mul_external_eq_complement]
          _ = localComplementFactor A.1 p *
              ((∏ q ∈ s,
                  normalizedPower (localMultiplicity A q)
                    (centralSiteLocalForm q)) *
                externalMatchingFactor A.1) := by
                  ac_rfl
          _ = localComplementFactor A.1 p *
              ((∏ q ∈ s, localComplementFactor A.1 q) *
                externalMatchingFactor A.1) := by rw [ih]
          _ = (localComplementFactor A.1 p *
                ∏ q ∈ s, localComplementFactor A.1 q) *
              externalMatchingFactor A.1 := by
                  ac_rfl
  simpa [canonicalLocalProduct] using
    aux (Finset.univ : Finset (IsingSite L))

theorem expansionTerm_evenExpansion_zero_one
    (A : EvenBondSet L) :
    expansionTerm (0 : Fin 4) 1
        ((evenExpansionSym A : Sym (FormIndex L) (2 * L ^ 2)) :
          Multiset (FormIndex L)) =
      matchingExterior A.1 := by
  rw [expansionTerm, Fintype.prod_sum_type]
  change
    (∏ p : IsingSite L,
        normalizedPower
          (Multiset.count (Sum.inl p) (evenExpansionMultiset A))
          (centralFormTerm (0 : Fin 4) 1 (Sum.inl p))) *
      (∏ e : IsingBond L,
        normalizedPower
          (Multiset.count (Sum.inr e) (evenExpansionMultiset A))
          (centralFormTerm (0 : Fin 4) 1 (Sum.inr e))) =
      matchingExterior A.1
  simp_rw [count_evenExpansionMultiset_inl,
    count_evenExpansionMultiset_inr]
  change canonicalLocalProduct A *
      (∏ e : IsingBond L,
        normalizedPower (if e ∈ A.1 then 1 else 0)
          ((1 * terminalBondSign 0 e) •
            centralEdgeWedge (terminalBondStart e) (terminalBondEnd e))) =
    matchingExterior A.1
  simp only [terminalBondSign, twistHorizontal, twistVertical,
    Bool.false_eq_true, false_and, false_or, if_false, one_mul, one_smul]
  have hnormalized (e : IsingBond L) :
      normalizedPower (if e ∈ A.1 then 1 else 0)
          (centralEdgeWedge (terminalBondStart e) (terminalBondEnd e)) =
        if e ∈ A.1 then
          centralEdgeWedge (terminalBondStart e) (terminalBondEnd e)
        else 1 := by
    by_cases he : e ∈ A.1
    · simp only [if_pos he, normalizedPower_one]
    · simp only [if_neg he, normalizedPower_zero]
  simp_rw [hnormalized]
  rw [Finset.prod_ite_mem_eq]
  change canonicalLocalProduct A * externalMatchingFactor A.1 =
    (∏ p : IsingSite L, localComplementFactor A.1 p) *
      externalMatchingFactor A.1
  exact canonicalLocalProduct_mul_external A

theorem coefficient_evenExpansion_zero_one
    (A : EvenBondSet L) :
    centralTopCoefficient
        (expansionTerm (0 : Fin 4) 1
          ((evenExpansionSym A : Sym (FormIndex L) (2 * L ^ 2)) :
            Multiset (FormIndex L))) =
      matchingCoefficient A.1 := by
  rw [expansionTerm_evenExpansion_zero_one]
  rfl

end Submission.TerminalCanonicalExterior
