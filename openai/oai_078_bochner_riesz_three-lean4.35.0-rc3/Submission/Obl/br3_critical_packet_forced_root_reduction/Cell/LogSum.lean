import Submission.Lib.BR3PacketScore
import Submission.Lib.BR3PacketFinite.Information
import Submission.Lib.BR3PacketCredit.CandidateLaw
import Submission.Lib.BR3PacketAssembly.CandidateInformation

/-!
# Finite log-sum and list bounds for the isotropic repayment cut

Generic finite-law facts used to assemble the cell repayment (paper, Section 11):

* `conditional_add_log_le`: aggregating prescribed masses over each fiber of a
  condition (`H(X|Q) + 𝔼 log a ≤ 𝔼 log B(Q)` when `∑ₓ a(q,x) ≤ B(q)`);
* `conditional_le_log_of_lists`: a uniformly bounded list gives `H(X|Y) ≤ log C`;
* `candidateTable_pos`: the support of the uniform candidate extension.

All entropies are in natural units.
-/

open MeasureTheory Finset
open Submission.Lib.BR3PacketFinite.Information
open Submission.Lib.BR3PacketScore

namespace Submission.Obl.br3_critical_packet_forced_root_reduction.Cell

section LogSum

variable {Ω O Y : Type*} [Fintype Ω] [Fintype O] [Fintype Y] [DecidableEq O] [DecidableEq Y]
  [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [MeasurableSpace O] [MeasurableSingletonClass O]
  [MeasurableSpace Y] [MeasurableSingletonClass Y]

/-- **Conditional log-sum.** Masses `a q x` prescribed for every value, positive on
the support of the law, and with fiber totals at most `B q`, satisfy
`H(X | Q) + 𝔼 log a(Q, X) ≤ 𝔼 log B(Q)`. -/
theorem conditional_add_log_le (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hsum : ∑ ω, p ω = 1)
    (X : Ω → O) (Q : Ω → Y) (a : Y → O → ℝ) (B : Y → ℝ)
    (ha : ∀ y o, 0 ≤ a y o) (hpos : ∀ ω, 0 < p ω → 0 < a (Q ω) (X ω))
    (hB : ∀ y, ∑ o, a y o ≤ B y) :
    conditional (tableMeasure p) X Q + ∑ ω, p ω * Real.log (a (Q ω) (X ω)) ≤
      ∑ ω, p ω * Real.log (B (Q ω)) := by
  classical
  set P2 : Ω → ℝ := fun ω => fiberMass p (fun v => (X v, Q v)) (X ω, Q ω) with hP2
  set P1 : Ω → ℝ := fun ω => fiberMass p Q (Q ω) with hP1
  set m : Ω → ℝ := fun ω => a (Q ω) (X ω) * p ω / P2 ω with hm
  have hP2pos : ∀ ω, 0 < p ω → 0 < P2 ω := fun ω hω =>
    fiber_mass_pos p hp (fun v => (X v, Q v)) ω hω
  have hP2nn : ∀ ω, 0 ≤ P2 ω := fun ω =>
    Finset.sum_nonneg fun v _ => by split_ifs; exact hp v; exact le_rfl
  have hmnn : ∀ ω, 0 ≤ m ω := fun ω =>
    div_nonneg (mul_nonneg (ha _ _) (hp ω)) (hP2nn ω)
  have hmpos : ∀ ω, 0 < p ω → 0 < m ω := fun ω hω =>
    div_pos (mul_pos (hpos ω hω) hω) (hP2pos ω hω)
  have hlog := fiber_log_sum_le Finset.univ p m Q (fun ω _ => hp ω) hsum
    (fun ω _ => hmnn ω) (fun ω _ hω => hmpos ω hω)
  have hfp : ∀ ω, fiberSum Finset.univ Q p (Q ω) = P1 ω := by
    intro ω
    show fiberSum Finset.univ Q p (Q ω) = fiberMass p Q (Q ω)
    simp only [fiberSum, fiberMass, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x _
    congr
  have hfm : ∀ y, fiberSum Finset.univ Q m y ≤ ∑ o, a y o := by
    intro y
    have hsplit : fiberSum Finset.univ Q m y =
        ∑ o, ∑ ω ∈ Finset.univ.filter (fun ω => Q ω = y ∧ X ω = o), m ω := by
      unfold fiberSum
      rw [← Finset.sum_fiberwise (Finset.univ.filter (fun ω => Q ω = y)) X m]
      apply Finset.sum_congr rfl
      intro o _
      rw [Finset.filter_filter]
    rw [hsplit]
    apply Finset.sum_le_sum
    intro o _
    by_cases hz : ∀ ω ∈ Finset.univ.filter (fun ω => Q ω = y ∧ X ω = o), p ω = 0
    · have : ∑ ω ∈ Finset.univ.filter (fun ω => Q ω = y ∧ X ω = o), m ω = 0 := by
        apply Finset.sum_eq_zero
        intro ω hω
        simp [hm, hz ω hω]
      rw [this]; exact ha y o
    · push Not at hz
      obtain ⟨ω₀, hω₀, hpω₀⟩ := hz
      have hω₀' := (Finset.mem_filter.mp hω₀).2
      have hp0 : 0 < p ω₀ := lt_of_le_of_ne (hp ω₀) (Ne.symm hpω₀)
      have hconst : ∀ ω ∈ Finset.univ.filter (fun ω => Q ω = y ∧ X ω = o),
          m ω = a y o * p ω / P2 ω₀ := by
        intro ω hω
        have h := (Finset.mem_filter.mp hω).2
        simp only [hm, hP2, h.1, h.2, hω₀'.1, hω₀'.2]
      rw [Finset.sum_congr rfl hconst, ← Finset.sum_div, ← Finset.mul_sum]
      have hP2eq : P2 ω₀ = ∑ ω ∈ Finset.univ.filter (fun ω => Q ω = y ∧ X ω = o), p ω := by
        simp only [hP2, fiberMass, Finset.sum_filter, hω₀'.1, hω₀'.2]
        apply Finset.sum_congr rfl
        intro ω _
        by_cases h1 : Q ω = y <;> by_cases h2 : X ω = o <;> simp [h1, h2, Prod.mk.injEq]
      rw [← hP2eq, mul_div_assoc, div_self (hP2pos ω₀ hp0).ne', mul_one]
  have hL : ∑ ω ∈ Finset.univ, p ω * (Real.log (m ω) - Real.log (p ω)) =
      ∑ ω, p ω * (Real.log (a (Q ω) (X ω)) - Real.log (P2 ω)) := by
    apply Finset.sum_congr rfl
    intro ω _
    rcases (hp ω).eq_or_lt with h0 | hω
    · simp [← h0]
    · simp only [hm]
      rw [Real.log_div (mul_pos (hpos ω hω) hω).ne' (hP2pos ω hω).ne',
        Real.log_mul (hpos ω hω).ne' hω.ne']
      ring
  have hR : ∑ ω ∈ Finset.univ, p ω * (Real.log (fiberSum Finset.univ Q m (Q ω)) -
        Real.log (fiberSum Finset.univ Q p (Q ω))) ≤
      ∑ ω, p ω * (Real.log (B (Q ω)) - Real.log (P1 ω)) := by
    apply Finset.sum_le_sum
    intro ω _
    rcases (hp ω).eq_or_lt with h0 | hω
    · simp [← h0]
    · apply mul_le_mul_of_nonneg_left _ hω.le
      rw [hfp]
      have hfpos : 0 < fiberSum Finset.univ Q m (Q ω) :=
        lt_of_lt_of_le (hmpos ω hω) (le_fiberSum (fun ω _ => hmnn ω) (Finset.mem_univ ω))
      have := Real.log_le_log hfpos ((hfm (Q ω)).trans (hB (Q ω)))
      linarith
  rw [hL] at hlog
  have hcond := conditional_table_eq_sum p hp hsum X Q
  rw [hcond]
  simp only [mul_sub, Finset.sum_sub_distrib] at hlog hR ⊢
  linarith

omit [Fintype O] [Fintype Y] [DecidableEq O] [DecidableEq Y] [MeasurableSpace Ω]
  [MeasurableSingletonClass Ω] [MeasurableSpace O] [MeasurableSingletonClass O]
  [MeasurableSpace Y] [MeasurableSingletonClass Y] in
/-- Pointwise mass bounds on the support give the averaged logarithmic bound. -/
theorem sum_mul_log_le (p a B : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (hpos : ∀ ω, 0 < p ω → 0 < a ω) (hB : ∀ ω, 0 < p ω → a ω ≤ B ω) :
    ∑ ω, p ω * Real.log (a ω) ≤ ∑ ω, p ω * Real.log (B ω) := by
  apply Finset.sum_le_sum
  intro ω _
  rcases (hp ω).eq_or_lt with h0 | hω
  · simp [← h0]
  · exact mul_le_mul_of_nonneg_left (Real.log_le_log (hpos ω hω) (hB ω hω)) hω.le

end LogSum

section Lists

variable {Ω S T : Type*} [Fintype Ω] [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T]
  [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace T]
  [MeasurableSingletonClass Ω] [MeasurableSingletonClass S] [MeasurableSingletonClass T]

/-- A list of uniformly bounded size containing `X` on the support bounds `H(X | Y)`. -/
theorem conditional_le_log_of_lists (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hsum : ∑ ω, p ω = 1)
    (X : Ω → S) (Y : Ω → T) (list : T → Finset S) {C : ℝ}
    (hmem : ∀ ω, 0 < p ω → X ω ∈ list (Y ω)) (hcard : ∀ y, ((list y).card : ℝ) ≤ C) :
    conditional (tableMeasure p) X Y ≤ Real.log C := by
  have hl := conditional_le_mean_log_lists p hp hsum X Y list hmem
  refine hl.trans ?_
  have hpt : ∀ ω, p ω * Real.log ((list (Y ω)).card : ℝ) ≤ p ω * Real.log C := by
    intro ω
    rcases (hp ω).eq_or_lt with h0 | hω
    · simp [← h0]
    · apply mul_le_mul_of_nonneg_left _ hω.le
      have hc : 0 < (list (Y ω)).card := Finset.card_pos.mpr ⟨_, hmem ω hω⟩
      exact Real.log_le_log (by exact_mod_cast hc) (hcard _)
  have := Finset.sum_le_sum (s := Finset.univ) fun ω _ => hpt ω
  rw [← Finset.sum_mul, hsum, one_mul] at this
  exact this

end Lists

section Candidate

open Submission.Lib.BR3PacketAssembly

/-- The support of the uniform candidate extension. -/
theorem candidateTable_pos {Ω Q T : Type*} [Fintype Ω] [DecidableEq T]
    (p : Ω → ℝ) (query : Ω → Q) (candidates : Q → Finset T) {z : Ω × T}
    (hz : 0 < candidateTable p query candidates z) :
    0 < p z.1 ∧ z.2 ∈ candidates (query z.1) := by
  classical
  simp only [candidateTable, Submission.Lib.BR3PacketCredit.uniformCandidateLaw] at hz
  split_ifs at hz with hmem
  · refine ⟨?_, hmem⟩
    rcases lt_or_ge 0 (p z.1) with h | h
    · exact h
    · have : p z.1 / ((candidates (query z.1)).card : ℝ) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg h (Nat.cast_nonneg _)
      linarith
  · exact absurd hz (lt_irrefl 0)

end Candidate

end Submission.Obl.br3_critical_packet_forced_root_reduction.Cell
