import Submission.TerminalCentralPfaffian
import Submission.TerminalSiteScaling

open scoped BigOperators

namespace Submission.TerminalCoefficientScaling

open ExteriorAlgebra
open LeanEval.Analysis.IsingPhaseTransition
open Submission.ExteriorDiagonal Submission.ExteriorPfaffian
open Submission.ExteriorCenter Submission.Helpers
open Submission.TerminalCentralForm
open Submission.TerminalCentralPfaffian
open Submission.TerminalDividedExpansion
open Submission.TerminalMatrix Submission.TerminalSiteScaling

variable {L : ℕ} [NeZero L]

noncomputable def expansionTerm
    (i : Fin 4) (t : ℝ) (k : Multiset (FormIndex L)) :
    CentralExterior (Terminal L) :=
  ∏ a : FormIndex L,
    normalizedPower (Multiset.count a k) (centralFormTerm i t a)

def formTermScaleFactor
    (p : IsingSite L) (r : ℝ) : FormIndex L → ℝ
  | Sum.inl q => if q = p then r ^ 2 else 1
  | Sum.inr e => siteIncidenceWeight p r e

def edgeIncidenceMultiplicity
    (p : IsingSite L) (e : IsingBond L) : ℕ :=
  (if bondStart e = p then 1 else 0) +
    (if bondEnd e = p then 1 else 0)

def siteWeight
    (k : Multiset (FormIndex L)) (p : IsingSite L) : ℕ :=
  2 * Multiset.count (Sum.inl p) k +
    ∑ e : IsingBond L,
      Multiset.count (Sum.inr e) k * edgeIncidenceMultiplicity p e

def edgeSupport (k : Multiset (FormIndex L)) :
    Finset (IsingBond L) :=
  Finset.univ.filter fun e => 0 < Multiset.count (Sum.inr e) k

theorem centralTerminalCoefficient_expansion
    (n : ℕ) (i : Fin 4) (t : ℝ) :
    centralTopCoefficient (L := L)
        (normalizedPower n (centralTerminalForm (L := L) i t)) =
      ((Finset.univ : Finset (FormIndex L)).sym n).sum fun k =>
        centralTopCoefficient
          (expansionTerm i t (k : Multiset (FormIndex L))) := by
  rw [normalizedPower_terminalForm_expansion]
  simp [centralTopCoefficient, expansionTerm]

theorem exteriorMap_normalizedPower_of_map_eq_smul
    (p : IsingSite L) (r s : ℝ) (n : ℕ)
    (x : CentralExterior (Terminal L))
    (hmap :
      ExteriorAlgebra.map (coordinateDiagonal (siteScale p r))
          (x : ExteriorAlgebra ℝ (Coordinate (Terminal L))) =
        s • (x : ExteriorAlgebra ℝ (Coordinate (Terminal L)))) :
    ExteriorAlgebra.map (coordinateDiagonal (siteScale p r))
        (normalizedPower n x :
          ExteriorAlgebra ℝ (Coordinate (Terminal L))) =
        s ^ n •
        (normalizedPower n x :
          ExteriorAlgebra ℝ (Coordinate (Terminal L))) := by
  classical
  let hDP := DividedPowers.RatAlgebra.dividedPowers
    (⊤ : Ideal (CentralExterior (Terminal L)))
  change ExteriorAlgebra.map (coordinateDiagonal (siteScale p r))
      ((hDP.dpow n x :
        CentralExterior (Terminal L)) :
        ExteriorAlgebra ℝ (Coordinate (Terminal L))) =
    s ^ n •
      ((hDP.dpow n x :
        CentralExterior (Terminal L)) :
        ExteriorAlgebra ℝ (Coordinate (Terminal L)))
  have hpow :
      hDP.dpow n x =
        (Ring.inverse (n.factorial : ℚ)) • x ^ n :=
    DividedPowers.RatAlgebra.dpow_eq_inv_fact_smul
      (⊤ : Ideal (CentralExterior (Terminal L)))
      hDP Submodule.mem_top
  rw [hpow, ← Rat.cast_smul_eq_qsmul ℝ]
  simp only [Subalgebra.coe_smul, Subalgebra.coe_pow,
    map_smul, map_pow, hmap, smul_pow, smul_smul]
  module

theorem exteriorMap_centralFormTerm
    (p : IsingSite L) (r : ℝ) (i : Fin 4) (t : ℝ)
    (a : FormIndex L) :
    ExteriorAlgebra.map (coordinateDiagonal (siteScale p r))
        (centralFormTerm i t a :
          ExteriorAlgebra ℝ (Coordinate (Terminal L))) =
      formTermScaleFactor p r a •
        (centralFormTerm i t a :
          ExteriorAlgebra ℝ (Coordinate (Terminal L))) := by
  cases a with
  | inl q =>
      simpa [centralFormTerm, formTermScaleFactor] using
        map_siteLocalForm p q r
  | inr e =>
      simp only [centralFormTerm, formTermScaleFactor,
        Subalgebra.coe_smul, coe_centralEdgeWedge, map_smul]
      rw [map_terminalEdgeWedge]
      module

theorem exteriorMap_normalizedFormTerm
    (p : IsingSite L) (r : ℝ) (i : Fin 4) (t : ℝ)
    (k : Multiset (FormIndex L)) (a : FormIndex L) :
    ExteriorAlgebra.map (coordinateDiagonal (siteScale p r))
        (normalizedPower (Multiset.count a k)
            (centralFormTerm i t a) :
          ExteriorAlgebra ℝ (Coordinate (Terminal L))) =
      formTermScaleFactor p r a ^ Multiset.count a k •
        (normalizedPower (Multiset.count a k)
            (centralFormTerm i t a) :
          ExteriorAlgebra ℝ (Coordinate (Terminal L))) :=
  exteriorMap_normalizedPower_of_map_eq_smul p r
    (formTermScaleFactor p r a) _ _ (exteriorMap_centralFormTerm p r i t a)

theorem exteriorMap_expansionTerm
    (p : IsingSite L) (r : ℝ) (i : Fin 4) (t : ℝ)
    (k : Multiset (FormIndex L)) :
    ExteriorAlgebra.map (coordinateDiagonal (siteScale p r))
        (expansionTerm i t k :
          ExteriorAlgebra ℝ (Coordinate (Terminal L))) =
      (∏ a : FormIndex L,
          formTermScaleFactor p r a ^ Multiset.count a k) •
    (expansionTerm i t k :
          ExteriorAlgebra ℝ (Coordinate (Terminal L))) := by
  classical
  let s : Finset (FormIndex L) := Finset.univ
  change
    ExteriorAlgebra.map (coordinateDiagonal (siteScale p r))
        (((∏ a ∈ s, normalizedPower (Multiset.count a k)
            (centralFormTerm i t a)) : CentralExterior (Terminal L)) :
          ExteriorAlgebra ℝ (Coordinate (Terminal L))) =
      (∏ a ∈ s,
          formTermScaleFactor p r a ^ Multiset.count a k) •
        (((∏ a ∈ s, normalizedPower (Multiset.count a k)
            (centralFormTerm i t a)) : CentralExterior (Terminal L)) :
          ExteriorAlgebra ℝ (Coordinate (Terminal L)))
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha,
        Subalgebra.coe_mul, map_mul,
        exteriorMap_normalizedFormTerm, ih]
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
      rw [mul_comm]

theorem siteIncidenceWeight_two
    (p : IsingSite L) (e : IsingBond L) :
    siteIncidenceWeight p 2 e =
      (2 : ℝ) ^ edgeIncidenceMultiplicity p e := by
  by_cases hs : bondStart e = p <;>
    by_cases he : bondEnd e = p <;>
      simp [siteIncidenceWeight, edgeIncidenceMultiplicity, hs, he];
      norm_num

theorem prod_formTermScaleFactor_two
    (p : IsingSite L) (k : Multiset (FormIndex L)) :
    (∏ a : FormIndex L,
        formTermScaleFactor p 2 a ^ Multiset.count a k) =
      (2 : ℝ) ^ siteWeight k p := by
  classical
  rw [Fintype.prod_sum_type]
  have hsite :
      (∏ q : IsingSite L,
          formTermScaleFactor p 2 (Sum.inl q) ^
            Multiset.count (Sum.inl q) k) =
        (2 : ℝ) ^ (2 * Multiset.count (Sum.inl p) k) := by
    rw [Finset.prod_eq_single p]
    · simp [formTermScaleFactor, pow_mul]
    · intro q _ hqp
      simp [formTermScaleFactor, hqp]
    · simp
  rw [hsite]
  simp only [formTermScaleFactor, siteIncidenceWeight_two, ← pow_mul]
  rw [Finset.prod_pow_eq_pow_sum]
  rw [← pow_add, siteWeight]
  simp only [Nat.mul_comm]

theorem centralTopCoefficient_expansionTerm_eq_zero_of_siteWeight_ne
    (i : Fin 4) (t : ℝ) (k : Multiset (FormIndex L))
    (p : IsingSite L) (hp : siteWeight k p ≠ 4) :
    centralTopCoefficient (expansionTerm i t k) = 0 := by
  have htop := congrArg
    (topCoefficient :
      ExteriorAlgebra ℝ (Coordinate (Terminal L)) → ℝ)
    (exteriorMap_expansionTerm p 2 i t k)
  rw [topCoefficient_map_siteScale,
    topCoefficient_smul, prod_formTermScaleFactor_two] at htop
  have hpow :
      (2 : ℝ) ^ siteWeight k p ≠ (2 : ℝ) ^ 4 := by
    intro h
    exact hp ((pow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)).injective h)
  have hzero :
      ((2 : ℝ) ^ siteWeight k p - (2 : ℝ) ^ 4) *
          centralTopCoefficient (expansionTerm i t k) = 0 := by
    change
      ((2 : ℝ) ^ siteWeight k p - (2 : ℝ) ^ 4) *
          topCoefficient
            (expansionTerm i t k :
              ExteriorAlgebra ℝ (Coordinate (Terminal L))) = 0
    linarith
  rcases mul_eq_zero.mp hzero with h | h
  · exact (hpow (sub_eq_zero.mp h)).elim
  · exact h

theorem edgeMultiplicity_le_one_of_coefficient_ne
    {i : Fin 4} {t : ℝ} {k : Multiset (FormIndex L)}
    (hcoeff : centralTopCoefficient (expansionTerm i t k) ≠ 0)
    (e : IsingBond L) :
    Multiset.count (Sum.inr e) k ≤ 1 := by
  by_contra h
  have he : 2 ≤ Multiset.count (Sum.inr e) k := by omega
  apply hcoeff
  have hzero := expansionTerm_eq_zero_of_edgeMultiplicity i t k e he
  simp [expansionTerm, centralTopCoefficient, hzero]

theorem siteMultiplicity_le_two_of_coefficient_ne
    {i : Fin 4} {t : ℝ} {k : Multiset (FormIndex L)}
    (hcoeff : centralTopCoefficient (expansionTerm i t k) ≠ 0)
    (p : IsingSite L) :
    Multiset.count (Sum.inl p) k ≤ 2 := by
  by_contra h
  have hp : 3 ≤ Multiset.count (Sum.inl p) k := by omega
  apply hcoeff
  have hzero := expansionTerm_eq_zero_of_siteMultiplicity i t k p hp
  simp [expansionTerm, centralTopCoefficient, hzero]

theorem siteWeight_eq_four_of_coefficient_ne
    {i : Fin 4} {t : ℝ} {k : Multiset (FormIndex L)}
    (hcoeff : centralTopCoefficient (expansionTerm i t k) ≠ 0)
    (p : IsingSite L) :
    siteWeight k p = 4 := by
  by_contra hp
  exact hcoeff
    (centralTopCoefficient_expansionTerm_eq_zero_of_siteWeight_ne
      i t k p hp)

theorem count_edge_eq_indicator_of_le_one
    (k : Multiset (FormIndex L))
    (hcount : ∀ e : IsingBond L,
      Multiset.count (Sum.inr e) k ≤ 1)
    (e : IsingBond L) :
    Multiset.count (Sum.inr e) k =
      if e ∈ edgeSupport k then 1 else 0 := by
  by_cases he : e ∈ edgeSupport k
  · have hpos : 0 < Multiset.count (Sum.inr e) k := by
      simpa [edgeSupport] using he
    rw [if_pos he]
    have hle := hcount e
    omega
  · have hnot : ¬0 < Multiset.count (Sum.inr e) k := by
      simpa [edgeSupport] using he
    rw [if_neg he]
    exact Nat.eq_zero_of_not_pos hnot

theorem edgeWeightSum_eq_incidenceCount
    (k : Multiset (FormIndex L))
    (hcount : ∀ e : IsingBond L,
      Multiset.count (Sum.inr e) k ≤ 1)
    (p : IsingSite L) :
    (∑ e : IsingBond L,
        Multiset.count (Sum.inr e) k *
          edgeIncidenceMultiplicity p e) =
      incidenceCount (edgeSupport k) p := by
  classical
  rw [incidenceCount]
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [← Finset.sum_add_distrib]
  rw [edgeSupport, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e _
  rw [count_edge_eq_indicator_of_le_one k hcount e]
  by_cases he : e ∈ edgeSupport k <;>
    by_cases hs : bondStart e = p <;>
      by_cases ht : bondEnd e = p <;>
        simp [edgeIncidenceMultiplicity, he, hs, ht]

theorem edgeSupport_isEvenSubgraph_of_coefficient_ne
    {i : Fin 4} {t : ℝ} {k : Multiset (FormIndex L)}
    (hcoeff : centralTopCoefficient (expansionTerm i t k) ≠ 0) :
    IsEvenSubgraph (edgeSupport k) := by
  intro p
  have hedge (e : IsingBond L) :
      Multiset.count (Sum.inr e) k ≤ 1 :=
    edgeMultiplicity_le_one_of_coefficient_ne hcoeff e
  have hweight := siteWeight_eq_four_of_coefficient_ne hcoeff p
  rw [siteWeight, edgeWeightSum_eq_incidenceCount k hedge p] at hweight
  refine ⟨2 - Multiset.count (Sum.inl p) k, ?_⟩
  omega

end Submission.TerminalCoefficientScaling
