import Submission.ExteriorCombinatorics
import Submission.TerminalExpansion
import Submission.TerminalPfaffian

open scoped BigOperators

namespace Submission.TerminalMatching

open Submission.Helpers Submission.TerminalFourier
open Submission.TerminalMatrix Submission.TerminalPfaffian
open Submission.TorusSectors

abbrev FinBond (L : ℕ) := FinSite L ⊕ FinSite L

def finTerminalBondStart {L : ℕ} : FinBond L → FinTerminal L
  | Sum.inl p => (p, 0)
  | Sum.inr p => (p, 1)

def finTerminalBondEnd {L : ℕ} [NeZero L] : FinBond L → FinTerminal L
  | Sum.inl p => ((cyclicSucc L p.1, p.2), 2)
  | Sum.inr p => ((p.1, cyclicSucc L p.2), 3)

def finBondEquiv (L : ℕ) [NeZero L] :
    FinBond L ≃ IsingBond L :=
  (finSiteEquiv L).sumCongr (finSiteEquiv L)

def finBondStart {L : ℕ} : FinBond L → FinSite L
  | Sum.inl p => p
  | Sum.inr p => p

def finBondEnd {L : ℕ} [NeZero L] : FinBond L → FinSite L
  | Sum.inl p => (cyclicSucc L p.1, p.2)
  | Sum.inr p => (p.1, cyclicSucc L p.2)

@[simp]
theorem bondStart_finBondEquiv (L : ℕ) [NeZero L] (e : FinBond L) :
    bondStart (finBondEquiv L e) = finSiteEquiv L (finBondStart e) := by
  cases e <;> rfl

@[simp]
theorem bondEnd_finBondEquiv (L : ℕ) [NeZero L] (e : FinBond L) :
    bondEnd (finBondEquiv L e) = finSiteEquiv L (finBondEnd e) := by
  cases e with
  | inl p =>
      exact (finSiteEquiv_right L p).symm
  | inr p =>
      exact (finSiteEquiv_up L p).symm

def finIncidenceCount {L : ℕ} [NeZero L]
    (A : Finset (FinBond L)) (p : FinSite L) : ℕ :=
  (A.filter fun e => finBondStart e = p).card +
    (A.filter fun e => finBondEnd e = p).card

def FinIsEvenSubgraph {L : ℕ} [NeZero L]
    (A : Finset (FinBond L)) : Prop :=
  ∀ p : FinSite L, Even (finIncidenceCount A p)

def finCrossesHorizontalSeam {L : ℕ} [NeZero L] : FinBond L → Prop
  | Sum.inl p => p.1 = lastFin L
  | Sum.inr _ => False

def finCrossesVerticalSeam {L : ℕ} [NeZero L] : FinBond L → Prop
  | Sum.inl _ => False
  | Sum.inr p => p.2 = lastFin L

instance instDecidableFinCrossesHorizontalSeam
    {L : ℕ} [NeZero L] (e : FinBond L) :
    Decidable (finCrossesHorizontalSeam e) := by
  cases e with
  | inl p => exact decEq p.1 (lastFin L)
  | inr _ => exact isFalse id

instance instDecidableFinCrossesVerticalSeam
    {L : ℕ} [NeZero L] (e : FinBond L) :
    Decidable (finCrossesVerticalSeam e) := by
  cases e with
  | inl _ => exact isFalse id
  | inr p => exact decEq p.2 (lastFin L)

theorem crossesHorizontalSeam_finBondEquiv
    (L : ℕ) [NeZero L] (e : FinBond L) :
    crossesHorizontalSeam (finBondEquiv L e) ↔
      finCrossesHorizontalSeam e := by
  cases e with
  | inl p =>
      simp [finBondEquiv, finCrossesHorizontalSeam,
        crossesHorizontalSeam, finSiteEquiv,
        finEquiv_eq_neg_one_iff]
  | inr p =>
      simp [finBondEquiv, finCrossesHorizontalSeam,
        crossesHorizontalSeam]

theorem crossesVerticalSeam_finBondEquiv
    (L : ℕ) [NeZero L] (e : FinBond L) :
    crossesVerticalSeam (finBondEquiv L e) ↔
      finCrossesVerticalSeam e := by
  cases e with
  | inl p =>
      simp [finBondEquiv, finCrossesVerticalSeam,
        crossesVerticalSeam]
  | inr p =>
      simp [finBondEquiv, finCrossesVerticalSeam,
        crossesVerticalSeam, finSiteEquiv,
        finEquiv_eq_neg_one_iff]

theorem terminalBondSign_finBondEquiv
    (L : ℕ) [NeZero L] (i : Fin 4) (e : FinBond L) :
    terminalBondSign i (finBondEquiv L e) =
      (if twistHorizontal i = true ∧ finCrossesHorizontalSeam e then
          -1 else 1) *
        (if twistVertical i = true ∧ finCrossesVerticalSeam e then
          -1 else 1) := by
  simp only [terminalBondSign,
    crossesHorizontalSeam_finBondEquiv,
    crossesVerticalSeam_finBondEquiv]
  cases e <;> simp [finCrossesHorizontalSeam,
    finCrossesVerticalSeam] <;> congr

theorem prod_ite_neg_one
    {α : Type*} [DecidableEq α] (A : Finset α)
    (p : α → Prop) [DecidablePred p] :
    (∏ x ∈ A, if p x then (-1 : ℝ) else 1) =
      (-1 : ℝ) ^ (A.filter p).card := by
  rw [← Finset.prod_filter]
  simp

theorem prod_terminalBondSign_finBondEquiv
    (L : ℕ) [NeZero L] (i : Fin 4) (A : Finset (FinBond L)) :
    (∏ e ∈ A, terminalBondSign i (finBondEquiv L e)) =
      (-1 : ℝ) ^
        ((A.filter fun e =>
            twistHorizontal i = true ∧ finCrossesHorizontalSeam e).card +
          (A.filter fun e =>
            twistVertical i = true ∧ finCrossesVerticalSeam e).card) := by
  simp_rw [terminalBondSign_finBondEquiv]
  rw [Finset.prod_mul_distrib]
  rw [prod_ite_neg_one, prod_ite_neg_one, pow_add]

theorem prod_terminalBondSign
    {L : ℕ} [NeZero L] (i : Fin 4) (A : Finset (IsingBond L)) :
    (∏ e ∈ A, terminalBondSign i e) =
      (-1 : ℝ) ^
        ((A.filter fun e =>
            twistHorizontal i = true ∧ crossesHorizontalSeam e).card +
          (A.filter fun e =>
            twistVertical i = true ∧ crossesVerticalSeam e).card) := by
  simp_rw [terminalBondSign]
  have hsplit (e : IsingBond L) :
      (if (twistHorizontal i = true ∧ crossesHorizontalSeam e) ∨
          (twistVertical i = true ∧ crossesVerticalSeam e) then
          (-1 : ℝ) else 1) =
        (if twistHorizontal i = true ∧ crossesHorizontalSeam e then -1 else 1) *
          (if twistVertical i = true ∧ crossesVerticalSeam e then -1 else 1) := by
    cases e <;>
      simp [crossesHorizontalSeam, crossesVerticalSeam] <;> congr
  simp_rw [hsplit, Finset.prod_mul_distrib, prod_ite_neg_one]
  rw [pow_add]

@[simp]
theorem finTerminalEquiv_bondStart (L : ℕ) [NeZero L] (e : FinBond L) :
    finTerminalEquiv L (finTerminalBondStart e) =
      terminalBondStart (finBondEquiv L e) := by
  cases e <;> rfl

@[simp]
theorem finTerminalEquiv_bondEnd (L : ℕ) [NeZero L] (e : FinBond L) :
    finTerminalEquiv L (finTerminalBondEnd e) =
      terminalBondEnd (finBondEquiv L e) := by
  cases e with
  | inl p =>
      simp [finTerminalBondEnd, finBondEquiv, terminalBondEnd,
        finTerminalEquiv_apply, finSiteEquiv_right]
  | inr p =>
      simp [finTerminalBondEnd, finBondEquiv, terminalBondEnd,
        finTerminalEquiv_apply, finSiteEquiv_up]

theorem finTerminalBondStart_ne_end (L : ℕ) [NeZero L] (e : FinBond L) :
    finTerminalBondStart e ≠ finTerminalBondEnd e := by
  cases e <;> intro h <;>
    have hdirection := congrArg (fun x : FinTerminal L => x.2.val) h <;>
    norm_num [finTerminalBondStart, finTerminalBondEnd] at hdirection

def externalEndpoint {L : ℕ} [NeZero L] :
    FinBond L × Fin 2 → FinTerminal L
  | (e, ⟨0, _⟩) => finTerminalBondStart e
  | (e, ⟨1, _⟩) => finTerminalBondEnd e

def externalEndpointInv {L : ℕ} [NeZero L] :
    FinTerminal L → FinBond L × Fin 2
  | (p, ⟨0, _⟩) => (Sum.inl p, 0)
  | (p, ⟨1, _⟩) => (Sum.inr p, 0)
  | (p, ⟨2, _⟩) =>
      (Sum.inl (cyclicPred L p.1, p.2), 1)
  | (p, ⟨3, _⟩) =>
      (Sum.inr (p.1, cyclicPred L p.2), 1)

def externalEndpointEquiv (L : ℕ) [NeZero L] :
    FinBond L × Fin 2 ≃ FinTerminal L where
  toFun := externalEndpoint
  invFun := externalEndpointInv
  left_inv x := by
    rcases x with ⟨e, side⟩
    cases e <;> fin_cases side <;>
      simp [externalEndpoint, externalEndpointInv, finTerminalBondStart,
        finTerminalBondEnd, cyclicPred, cyclicSucc_eq_add_one]
  right_inv x := by
    rcases x with ⟨p, d⟩
    fin_cases d <;>
      simp [externalEndpoint, externalEndpointInv, finTerminalBondStart,
        finTerminalBondEnd, cyclicSucc_cyclicPred]

@[simp]
theorem externalEndpointEquiv_apply_zero (L : ℕ) [NeZero L]
    (e : FinBond L) :
    externalEndpointEquiv L (e, 0) = finTerminalBondStart e := rfl

@[simp]
theorem externalEndpointEquiv_apply_one (L : ℕ) [NeZero L]
    (e : FinBond L) :
    externalEndpointEquiv L (e, 1) = finTerminalBondEnd e := rfl

def endpointSet {L : ℕ} [NeZero L] (A : Finset (FinBond L)) :
    Finset (FinTerminal L) :=
  (A ×ˢ (Finset.univ : Finset (Fin 2))).map
    (externalEndpointEquiv L).toEmbedding

@[simp]
theorem card_endpointSet {L : ℕ} [NeZero L] (A : Finset (FinBond L)) :
    (endpointSet A).card = 2 * A.card := by
  rw [endpointSet, Finset.card_map, Finset.card_product]
  simp
  ring

theorem mem_endpointSet_iff {L : ℕ} [NeZero L]
    {A : Finset (FinBond L)} {x : FinTerminal L} :
    x ∈ endpointSet A ↔ ((externalEndpointEquiv L).symm x).1 ∈ A := by
  rw [endpointSet, Finset.mem_map]
  constructor
  · rintro ⟨es, hes, rfl⟩
    have hes' := Finset.mem_product.mp hes
    simpa using hes'.1
  · intro hx
    refine ⟨(externalEndpointEquiv L).symm x, ?_, ?_⟩
    · exact Finset.mem_product.mpr
        ⟨hx, Finset.mem_univ ((externalEndpointEquiv L).symm x).2⟩
    · exact (externalEndpointEquiv L).apply_symm_apply x

def finBondSetEquiv {L : ℕ} [NeZero L]
    (A : Finset (FinBond L)) : Finset (IsingBond L) :=
  A.map (finBondEquiv L).toEmbedding

@[simp]
theorem card_finBondSetEquiv {L : ℕ} [NeZero L]
    (A : Finset (FinBond L)) :
    (finBondSetEquiv A).card = A.card := by
  simp [finBondSetEquiv]

theorem incidenceCount_finBondSetEquiv {L : ℕ} [NeZero L]
    (A : Finset (FinBond L)) (p : FinSite L) :
    incidenceCount (finBondSetEquiv A) (finSiteEquiv L p) =
      finIncidenceCount A p := by
  have hstart :
      ((finBondSetEquiv A).filter fun e =>
          bondStart e = finSiteEquiv L p).card =
        (A.filter fun e => finBondStart e = p).card := by
    rw [finBondSetEquiv, Finset.filter_map, Finset.card_map]
    congr 1
    ext e
    simp
  have hend :
      ((finBondSetEquiv A).filter fun e =>
          bondEnd e = finSiteEquiv L p).card =
        (A.filter fun e => finBondEnd e = p).card := by
    rw [finBondSetEquiv, Finset.filter_map, Finset.card_map]
    congr 1
    ext e
    simp
  simp only [incidenceCount, finIncidenceCount, hstart, hend]

theorem isEvenSubgraph_finBondSetEquiv {L : ℕ} [NeZero L]
    (A : Finset (FinBond L)) :
    IsEvenSubgraph (finBondSetEquiv A) ↔ FinIsEvenSubgraph A := by
  constructor
  · intro h p
    simpa [incidenceCount_finBondSetEquiv] using h (finSiteEquiv L p)
  · intro h p
    obtain ⟨q, rfl⟩ := (finSiteEquiv L).surjective p
    simpa [incidenceCount_finBondSetEquiv] using h q

@[simp]
theorem finTerminalIndex_bondStart_horizontal_val
    (L : ℕ) (p : FinSite L) :
    (finTerminalIndexEquiv L
      (finTerminalBondStart (Sum.inl p))).val =
        4 * (p.1.val + L * p.2.val) := by
  simp [finTerminalBondStart, finTerminalIndexEquiv_val]

@[simp]
theorem finTerminalIndex_bondStart_vertical_val
    (L : ℕ) (p : FinSite L) :
    (finTerminalIndexEquiv L
      (finTerminalBondStart (Sum.inr p))).val =
        1 + 4 * (p.1.val + L * p.2.val) := by
  simp [finTerminalBondStart, finTerminalIndexEquiv_val]

@[simp]
theorem finTerminalIndex_bondEnd_horizontal_val
    (L : ℕ) [NeZero L] (p : FinSite L) :
    (finTerminalIndexEquiv L
      (finTerminalBondEnd (Sum.inl p))).val =
        2 + 4 * ((cyclicSucc L p.1).val + L * p.2.val) := by
  simp [finTerminalBondEnd, finTerminalIndexEquiv_val]

@[simp]
theorem finTerminalIndex_bondEnd_vertical_val
    (L : ℕ) [NeZero L] (p : FinSite L) :
    (finTerminalIndexEquiv L
      (finTerminalBondEnd (Sum.inr p))).val =
        3 + 4 * (p.1.val + L * (cyclicSucc L p.2).val) := by
  simp [finTerminalBondEnd, finTerminalIndexEquiv_val]

end Submission.TerminalMatching
