/-
Adapted from: here:o016

Mixed earlier laws with the exact joint class/source marginal.
-/

import Submission.Lib.BR3PacketClasses.AssignedScore
import Submission.Lib.BR3Transport

namespace Submission.Lib.BR3PacketClasses

open Finset
open scoped BigOperators Classical
open Submission.Lib.BR3PacketScore

/-- Mix auxiliary class laws on their actual shared physical source rows.
The class remains an aperture tag and creates no new physical source. -/
noncomputable def assignedMixture {J O : Type*} {A : J → Type*}
    (pi : J → ℝ) (p : ∀ j, O → A j → ℝ) (o : O) (a : (j : J) × A j) : ℝ :=
  pi a.1*p a.1 o a.2

theorem assignedMixture_row {J O : Type*} {A : J → Type*} [Fintype J] [∀ j, Fintype (A j)]
    (pi : J → ℝ) (p : ∀ j, O → A j → ℝ) (o : O) :
    (∑ a, assignedMixture pi p o a)=∑ j, pi j*(∑ a, p j o a) := by
  simp only [assignedMixture,Fintype.sum_sigma,Finset.mul_sum]

theorem assignedMixture_expectation {J O : Type*} {A : J → Type*}
    [Fintype J] [Fintype O] [∀ j, Fintype (A j)]
    (pi : J → ℝ) (p : ∀ j, O → A j → ℝ) (f : O → ((j : J) × A j) → ℝ) :
    (∑ o, ∑ a, assignedMixture pi p o a*f o a)=
      ∑ j, pi j*(∑ o, ∑ a, p j o a*f o ⟨j,a⟩) := by
  simp only [assignedMixture,Fintype.sum_sigma]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Finset.mul_sum,mul_assoc]

/-- Mixing on shared physical rows preserves the mean score. The
aperture tag still records its class, so only the unconditional row
entropy uses concavity. There is no geometric-localizer cardinality cost. -/
theorem assignedMixture_score_ge {J O : Type*} {A : J → Type*}
    [Fintype J] [Fintype O] [∀ j, Fintype (A j)]
    (pi : J → ℝ) (p : ∀ j, O → A j → ℝ)
    (hpi : ∀ j, 0 ≤ pi j) (hprob : ∑ j, pi j=1)
    (hp : ∀ j o a, 0 ≤ p j o a) (m : O → ℝ) (wt : ∀ j, A j → ℝ) (ell : ℝ) :
    (∑ j, pi j*packetScoreNat (p j) m (wt j) ell) ≤
      packetScoreNat (assignedMixture pi p) m (fun a => wt a.1 a.2) ell := by
  classical
  let q := assignedMixture pi p
  let H := fun j => ∑ o, Real.negMulLog (∑ a, p j o a)
  let C := fun j => ∑ o, ∑ a, p j o a*Real.log ((∑ l, p j l a)/p j o a)
  let M := fun j => ∑ o, ∑ a, p j o a*Real.log (m o)
  let W := fun j => ∑ o, ∑ a, p j o a*wt j a
  have hq : ∀ o a, 0 ≤ q o a := fun o a => mul_nonneg (hpi _) (hp _ _ _)
  have hH : (∑ j, pi j*H j) ≤ ∑ o, Real.negMulLog (∑ a, q o a) := by
    have hpoint (o : O) : (∑ j, pi j*Real.negMulLog (∑ a, p j o a)) ≤
        Real.negMulLog (∑ a, q o a) := by
      rw [assignedMixture_row]
      exact Real.concaveOn_negMulLog.le_map_sum (fun j _ => hpi j) hprob
        (fun j _ => show 0 ≤ ∑ a, p j o a from sum_nonneg (fun a _ => hp j o a))
    calc
      _ = ∑ o, ∑ j, pi j*Real.negMulLog (∑ a, p j o a) := by
        dsimp only [H]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
      _ ≤ _ := sum_le_sum (fun o _ => hpoint o)
  have hcol (a : (j : J) × A j) : (∑ l, q l a)=pi a.1*(∑ l, p a.1 l a.2) := by
    dsimp only [q,assignedMixture]
    rw [Finset.mul_sum]
  have hC : (∑ o, ∑ a, q o a*Real.log ((∑ l, q l a)/q o a))=∑ j, pi j*C j := by
    rw [assignedMixture_expectation]
    apply sum_congr rfl
    intro j _
    by_cases hz : pi j=0
    · simp only [hz,zero_mul]
    · apply congrArg (fun x => pi j*x)
      apply sum_congr rfl
      intro o _
      apply sum_congr rfl
      intro a _
      rw [hcol]
      change p j o a*Real.log ((pi j*(∑ l, p j l a))/(pi j*p j o a))=_
      rw [mul_div_mul_left _ _ hz]
  have hM : (∑ o, ∑ a, q o a*Real.log (m o))=∑ j, pi j*M j :=
    assignedMixture_expectation pi p (fun o _ => Real.log (m o))
  have hW : (∑ o, ∑ a, q o a*wt a.1 a.2)=∑ j, pi j*W j :=
    assignedMixture_expectation pi p (fun _ a => wt a.1 a.2)
  have hterm (j : J) : pi j*packetScoreNat (p j) m (wt j) ell =
      pi j*H j+(1/2 : ℝ)*(pi j*C j)+(3/2 : ℝ)*(pi j*M j)+(ell/2)*(pi j*W j) := by
    rw [packetScoreNat_eq_frozen _ (hp j)]
    dsimp only [H,C,M,W]
    ring
  have hlocal : (∑ j, pi j*packetScoreNat (p j) m (wt j) ell)=
      (∑ j, pi j*H j)+(1/2 : ℝ)*(∑ j, pi j*C j)+(3/2 : ℝ)*(∑ j, pi j*M j)+
        (ell/2)*(∑ j, pi j*W j) := by
    simp_rw [hterm,Finset.sum_add_distrib,← Finset.mul_sum]
  change _ ≤ packetScoreNat q m (fun a => wt a.1 a.2) ell
  rw [packetScoreNat_eq_frozen _ hq,hC,hM,hW,hlocal]
  linarith only [hH]

/-- The common auxiliary class entropy is charged once by its actual
finite alphabet; the geometric observation population is unchanged. -/
theorem assignedMixture_score_with_class_entropy {J O : Type*} {A : J → Type*}
    [Fintype J] [Fintype O] [∀ j, Fintype (A j)]
    (pi : J → ℝ) (p : ∀ j, O → A j → ℝ)
    (hpi : ∀ j, 0 ≤ pi j) (hprob : ∑ j, pi j=1)
    (hp : ∀ j o a, 0 ≤ p j o a) (m : O → ℝ) (wt : ∀ j, A j → ℝ) (ell : ℝ) :
    (∑ j, Real.negMulLog (pi j))+(∑ j, pi j*packetScoreNat (p j) m (wt j) ell) ≤
      packetScoreNat (assignedMixture pi p) m (fun a => wt a.1 a.2) ell+
        Real.log (Fintype.card J) := by
  have he := Submission.Lib.BR3Transport.massEntropy_le pi hpi
  simp only [hprob,one_mul,Real.negMulLog_one,add_zero,Submission.Lib.BR3Transport.massEntropy] at he
  exact add_le_add he (assignedMixture_score_ge pi p hpi hprob hp m wt ell) |>.trans_eq (add_comm _ _)

theorem assignedMixture_probability {J O : Type*} {A : J → Type*}
    [Fintype J] [Fintype O] [∀ j, Fintype (A j)]
    (pi : J → ℝ) (p : ∀ j, O → A j → ℝ)
    (hprob : ∑ j, pi j=1)
    (hlocal : ∀ j, pi j ≠ 0 → (∑ o, ∑ a, p j o a)=1) :
    (∑ o, ∑ a, assignedMixture pi p o a)=1 := by
  simp_rw [assignedMixture_row]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  calc
    _ = ∑ j, pi j := by
      apply sum_congr rfl
      intro j _
      by_cases hz : pi j=0
      · rw [hz,zero_mul]
      · rw [hlocal j hz,mul_one]
    _ = 1 := hprob

/-- The aperture tag retains the actual selected class marginal. -/
theorem assignedMixture_class_mass {J O : Type*} {A : J → Type*}
    [Fintype J] [Fintype O] [∀ j, Fintype (A j)]
    (pi : J → ℝ) (p : ∀ j, O → A j → ℝ)
    (hlocal : ∀ j, pi j ≠ 0 → (∑ o, ∑ a, p j o a)=1) (j : J) :
    (∑ o, ∑ a : A j, assignedMixture pi p o ⟨j,a⟩)=pi j := by
  simp only [assignedMixture,← Finset.mul_sum]
  by_cases hz : pi j=0
  · rw [hz,zero_mul]
  · rw [hlocal j hz,mul_one]

/-- The entire current joint (class,source) marginal is preserved. -/
theorem assignedMixture_uniform_class_row {J O : Type*} {A : J → Type*}
    [Fintype J] [Fintype O] [DecidableEq O] [∀ j, Fintype (A j)]
    (pi : J → ℝ) (p : ∀ j, O → A j → ℝ) (classes : J → Finset O)
    (hpi : ∀ j, 0 ≤ pi j)
    (hrow : ∀ j, 0 < pi j → ∀ o,
      (∑ a, p j o a)=if o ∈ classes j then 1/((classes j).card : ℝ) else 0) (j : J) (o : O) :
    (∑ a : A j, assignedMixture pi p o ⟨j,a⟩)=
      if o ∈ classes j then pi j/(classes j).card else 0 := by
  simp only [assignedMixture,← Finset.mul_sum]
  by_cases hj : 0 < pi j
  · rw [hrow j hj]
    split_ifs <;> ring
  · have hz : pi j=0 := le_antisymm (not_lt.mp hj) (hpi j)
    simp only [hz,zero_mul,zero_div,ite_self]

/-- The physical source marginal is exactly the mixture of the actual
uniform retained-source laws, independent of the assigned aperture tags. -/
theorem assignedMixture_uniform_row {J O : Type*} {A : J → Type*}
    [Fintype J] [Fintype O] [DecidableEq O] [∀ j, Fintype (A j)]
    (pi : J → ℝ) (p : ∀ j, O → A j → ℝ) (classes : J → Finset O)
    (hpi : ∀ j, 0 ≤ pi j)
    (hrow : ∀ j, 0 < pi j → ∀ o,
      (∑ a, p j o a)=if o ∈ classes j then 1/((classes j).card : ℝ) else 0) (o : O) :
    (∑ a, assignedMixture pi p o a)=
      ∑ j, if o ∈ classes j then pi j/(classes j).card else 0 := by
  rw [assignedMixture_row]
  apply sum_congr rfl
  intro j _
  by_cases hj : 0 < pi j
  · rw [hrow j hj]
    split_ifs <;> ring
  · have hz : pi j=0 := le_antisymm (not_lt.mp hj) (hpi j)
    simp only [hz,zero_mul,zero_div,ite_self]

end Submission.Lib.BR3PacketClasses
