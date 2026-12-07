import Mathlib.RingTheory.Noetherian.Basic
import Submission.Escalator.Core

open LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem

namespace Submission.Escalator

open Submission.Helpers

abbrev IntegralSublattice (n : ℕ) := Submodule ℤ (Fin n → ℤ)

def RepresentsIn {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℤ)
    (L : IntegralSublattice n) (m : ℤ) : Prop :=
  ∃ x ∈ L, evalQ Q x = m

def IsUniversalIn {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℤ)
    (L : IntegralSublattice n) : Prop :=
  ∀ m : ℕ, 0 < m → RepresentsIn Q L (m : ℤ)

def MissingIn {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℤ)
    (L : IntegralSublattice n) (m : ℕ) : Prop :=
  0 < m ∧ ¬ RepresentsIn Q L (m : ℤ)

theorem exists_missingIn_of_not_universal {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ}
    {L : IntegralSublattice n} (hL : ¬ IsUniversalIn Q L) : ∃ m, MissingIn Q L m := by
  classical
  simpa [MissingIn, IsUniversalIn] using hL

noncomputable def truantIn {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℤ)
    (L : IntegralSublattice n) (hL : ¬ IsUniversalIn Q L) : ℕ := by
  classical
  exact Nat.find (exists_missingIn_of_not_universal hL)

theorem truantIn_spec {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ}
    {L : IntegralSublattice n} (hL : ¬ IsUniversalIn Q L) :
    MissingIn Q L (truantIn Q L hL) := by
  classical
  exact Nat.find_spec (exists_missingIn_of_not_universal hL)

theorem truantIn_pos {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ}
    {L : IntegralSublattice n} (hL : ¬ IsUniversalIn Q L) : 0 < truantIn Q L hL :=
  (truantIn_spec hL).1

theorem truantIn_not_represents {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ}
    {L : IntegralSublattice n} (hL : ¬ IsUniversalIn Q L) :
    ¬ RepresentsIn Q L (truantIn Q L hL : ℤ) :=
  (truantIn_spec hL).2

theorem representsIn_of_lt_truant {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ}
    {L : IntegralSublattice n} (hL : ¬ IsUniversalIn Q L) {m : ℕ}
    (hmpos : 0 < m) (hm : m < truantIn Q L hL) : RepresentsIn Q L (m : ℤ) := by
  classical
  by_contra hrep
  have hle : truantIn Q L hL ≤ m :=
    Nat.find_min' (exists_missingIn_of_not_universal hL) ⟨hmpos, hrep⟩
  exact (Nat.not_le_of_lt hm) hle

theorem representsIn_mul_sq {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ}
    {L : IntegralSublattice n} {m : ℤ} (hrep : RepresentsIn Q L m) (c : ℤ) :
    RepresentsIn Q L (c ^ 2 * m) := by
  obtain ⟨x, hxL, hx⟩ := hrep
  refine ⟨fun i => c * x i, ?_, ?_⟩
  · exact L.smul_mem c hxL
  · rw [evalQ_smul, hx]

theorem truantIn_squarefree {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ}
    {L : IntegralSublattice n} (hL : ¬ IsUniversalIn Q L) :
    Squarefree (truantIn Q L hL) := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hdiv
  obtain ⟨r, hr⟩ := hdiv
  have hrpos : 0 < r := by
    by_contra hrzero
    have hrzero' : r = 0 := Nat.eq_zero_of_not_pos hrzero
    subst r
    simp at hr
    exact (Nat.ne_of_gt (truantIn_pos hL)) hr
  have hrlt : r < truantIn Q L hL := by
    have hsq : 1 < p * p := by nlinarith [hp.two_le]
    calc
      r = 1 * r := by simp
      _ < (p * p) * r := (Nat.mul_lt_mul_right hrpos).2 hsq
      _ = truantIn Q L hL := hr.symm
  have hrep : RepresentsIn Q L (r : ℤ) := representsIn_of_lt_truant hL hrpos hrlt
  apply truantIn_not_represents hL
  have hcast : (p : ℤ) ^ 2 * (r : ℤ) = (truantIn Q L hL : ℤ) := by
    norm_num [pow_two]
    exact_mod_cast hr.symm
  rw [← hcast]
  exact representsIn_mul_sq hrep p

theorem representsIn_mono {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ}
    {L K : IntegralSublattice n} (hLK : L ≤ K) {m : ℤ} :
    RepresentsIn Q L m → RepresentsIn Q K m := by
  rintro ⟨x, hxL, hx⟩
  exact ⟨x, hLK hxL, hx⟩

theorem universalIn_mono {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ}
    {L K : IntegralSublattice n} (hLK : L ≤ K) :
    IsUniversalIn Q L → IsUniversalIn Q K := by
  intro hL m hm
  exact representsIn_mono hLK (hL m hm)

theorem representsIn_top_iff {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ} {m : ℤ} :
    RepresentsIn Q ⊤ m ↔ Represents Q m := by
  constructor
  · rintro ⟨x, _, hx⟩
    exact ⟨x, hx⟩
  · rintro ⟨x, hx⟩
    exact ⟨x, Submodule.mem_top, hx⟩

theorem universalIn_top_iff {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ} :
    IsUniversalIn Q ⊤ ↔ IsUniversal Q := by
  simp only [IsUniversalIn, IsUniversal, representsIn_top_iff]

structure EscalationEdge {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℤ)
    (parent child : IntegralSublattice n) where
  parent_nonuniversal : ¬ IsUniversalIn Q parent
  vector : Fin n → ℤ
  norm_vector : evalQ Q vector = (truantIn Q parent parent_nonuniversal : ℤ)
  child_eq : child = parent ⊔ Submodule.span ℤ {vector}

theorem EscalationEdge.parent_le {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ}
    {parent child : IntegralSublattice n} (edge : EscalationEdge Q parent child) :
    parent ≤ child := by
  rw [edge.child_eq]
  exact le_sup_left

theorem EscalationEdge.vector_mem_child {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ}
    {parent child : IntegralSublattice n} (edge : EscalationEdge Q parent child) :
    edge.vector ∈ child := by
  let vector := edge.vector
  have hspan : vector ∈ Submodule.span ℤ {vector} :=
    Submodule.subset_span (Set.mem_singleton vector)
  have hsup : vector ∈ parent ⊔ Submodule.span ℤ {vector} :=
    (show Submodule.span ℤ {vector} ≤ parent ⊔ Submodule.span ℤ {vector} from le_sup_right) hspan
  simpa only [vector, edge.child_eq] using hsup

theorem EscalationEdge.vector_not_mem_parent {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ}
    {parent child : IntegralSublattice n} (edge : EscalationEdge Q parent child) :
    edge.vector ∉ parent := by
  intro hmem
  exact truantIn_not_represents edge.parent_nonuniversal ⟨edge.vector, hmem, edge.norm_vector⟩

theorem EscalationEdge.parent_lt {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ}
    {parent child : IntegralSublattice n} (edge : EscalationEdge Q parent child) :
    parent < child := by
  refine lt_of_le_of_ne edge.parent_le ?_
  intro hEq
  apply edge.vector_not_mem_parent
  let vector := edge.vector
  have hmem : vector ∈ child := edge.vector_mem_child
  simpa only [vector, hEq] using hmem

inductive EscalationPath {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℤ) :
    IntegralSublattice n → IntegralSublattice n → Prop
  | refl (L) : EscalationPath Q L L
  | step {L K M} (edge : EscalationEdge Q L K)
      (tail : EscalationPath Q K M) : EscalationPath Q L M

theorem EscalationPath.le {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ}
    {L K : IntegralSublattice n} (path : EscalationPath Q L K) : L ≤ K := by
  induction path with
  | refl => exact le_rfl
  | step edge _ ih => exact edge.parent_le.trans ih

theorem sublattice_wellFounded {n : ℕ} :
    WellFounded ((· > ·) : IntegralSublattice n → IntegralSublattice n → Prop) :=
  IsNoetherian.wf (inferInstance : IsNoetherian ℤ (Fin n → ℤ))

theorem exists_escalation_of_lt_ambient_truant {n : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℤ} (parent : IntegralSublattice n)
    (hparent : ¬ IsUniversalIn Q parent) (hQ : ¬ IsUniversal Q)
    (hlt : truantIn Q parent hparent < truant Q hQ) :
    ∃ child, Nonempty (EscalationEdge Q parent child) := by
  have hrep : Represents Q (truantIn Q parent hparent : ℤ) :=
    represents_of_lt_truant hQ (truantIn_pos hparent) hlt
  obtain ⟨x, hx⟩ := hrep
  let child := parent ⊔ Submodule.span ℤ {x}
  exact ⟨child, ⟨⟨hparent, x, hx, rfl⟩⟩⟩

theorem truantIn_le_ambient {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ}
    (L : IntegralSublattice n) (hL : ¬ IsUniversalIn Q L) (hQ : ¬ IsUniversal Q) :
    truantIn Q L hL ≤ truant Q hQ := by
  classical
  apply Nat.find_min' (exists_missingIn_of_not_universal hL)
  refine ⟨truant_pos hQ, ?_⟩
  intro hrep
  apply truant_not_represents hQ
  exact representsIn_top_iff.mp (representsIn_mono le_top hrep)

theorem exists_terminal_sublattice {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ}
    (hQ : ¬ IsUniversal Q) (L : IntegralSublattice n)
    (hL : ¬ IsUniversalIn Q L) :
    ∃ K, EscalationPath Q L K ∧
      ∃ hK : ¬ IsUniversalIn Q K, truantIn Q K hK = truant Q hQ := by
  classical
  induction L using sublattice_wellFounded.induction with
  | h L ih =>
      have hle := truantIn_le_ambient L hL hQ
      by_cases heq : truantIn Q L hL = truant Q hQ
      · exact ⟨L, .refl L, hL, heq⟩
      · have hlt : truantIn Q L hL < truant Q hQ := lt_of_le_of_ne hle heq
        obtain ⟨child, ⟨edge⟩⟩ := exists_escalation_of_lt_ambient_truant L hL hQ hlt
        have hchild : ¬ IsUniversalIn Q child := by
          intro hchild
          apply hQ
          exact universalIn_top_iff.mp (universalIn_mono le_top hchild)
        obtain ⟨K, path, hK, htruant⟩ := ih child edge.parent_lt hchild
        exact ⟨K, .step edge path, hK, htruant⟩

theorem not_universalIn_bot {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℤ) :
    ¬ IsUniversalIn Q ⊥ := by
  intro h
  obtain ⟨x, hxmem, hx⟩ := h 1 Nat.zero_lt_one
  have hxzero : x = 0 := by simpa using hxmem
  subst x
  simp [evalQ] at hx

theorem exists_terminal_escalator {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ}
    (hQ : ¬ IsUniversal Q) :
    ∃ K, EscalationPath Q ⊥ K ∧
      ∃ hK : ¬ IsUniversalIn Q K, truantIn Q K hK = truant Q hQ :=
  exists_terminal_sublattice hQ ⊥ (not_universalIn_bot Q)

end Submission.Escalator
