import Submission.Obl.br3_forced_root_gap_rate_improvement.ExtendedLaw
import Submission.Lib.BR3RootSupremum.KernelExtension

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

open scoped BigOperators Classical
open Submission.Lib.BR3Homogenization
open Submission.Lib.BR3PacketFinite.Information
open Submission.Lib.BR3RootSupremum

section Kernel

variable {Ω B L : Type*} [Fintype Ω] [Fintype B] [Fintype L]

/-- The accepted kernel extension written as a law on the full product
sample space. The first coordinate is the entire old sample. -/
noncomputable def sampleKernel (p : Ω → ℝ) (base : Ω → B) (q : B → L → ℝ)
    (z : Ω × L) : ℝ := adjoinedKernelLaw p base q z.1 z.2

/-- Positivity, normalization by old rows and support of the accepted
kernel extension, with no new physical hypotheses. -/
theorem sampleKernel_spec
    (p : Ω → ℝ) (base : Ω → B) (q : B → L → ℝ)
    (hp : ∀ ω, 0 ≤ p ω) (hq : ∀ b l, 0 ≤ q b l)
    (hrow : ∀ b, ∑ l, q b l = fiberMass p base b) :
    (∀ z, 0 ≤ sampleKernel p base q z) ∧
    (∀ ω, ∑ l, sampleKernel p base q (ω, l) = p ω) ∧
    (∀ z, 0 < sampleKernel p base q z → 0 < p z.1 ∧ 0 < q (base z.1) z.2) := by
  have hs := adjoinedKernelLaw_spec p base q hp hq hrow
  exact ⟨fun z => hs.1 z.1 z.2, hs.2.1, fun z => hs.2.2.2.2 z.1 z.2⟩

/-- The new physical table is exactly the prescribed kernel marginal. -/
theorem sampleKernel_table
    (p : Ω → ℝ) (base : Ω → B) (q : B → L → ℝ)
    (hp : ∀ ω, 0 ≤ p ω) (hq : ∀ b l, 0 ≤ q b l)
    (hrow : ∀ b, ∑ l, q b l = fiberMass p base b) :
    FiniteObservations.table (sampleKernel p base q) (fun z => base z.1) Prod.snd = q := by
  funext b l
  unfold FiniteObservations.table fiberMass
  simp only [Fintype.sum_prod_type, Prod.mk.injEq]
  calc
    (∑ ω, ∑ l', if base ω = b ∧ l' = l then sampleKernel p base q (ω, l') else 0) =
        ∑ ω, if base ω = b then adjoinedKernelLaw p base q ω l else 0 := by
      apply Finset.sum_congr rfl
      intro ω _
      by_cases h : base ω = b <;> simp [h, sampleKernel]
    _ = q b l := (adjoinedKernelLaw_spec p base q hp hq hrow).2.2.1 b l

/-- Every joint distribution of old random labels survives the extension
exactly. This includes stochastic incoming credit labels and old apertures. -/
theorem sampleKernel_old_table {X Y : Type*} [Fintype X] [Fintype Y]
    (p : Ω → ℝ) (base : Ω → B) (q : B → L → ℝ)
    (hp : ∀ ω, 0 ≤ p ω) (hq : ∀ b l, 0 ≤ q b l)
    (hrow : ∀ b, ∑ l, q b l = fiberMass p base b)
    (x : Ω → X) (y : Ω → Y) :
    FiniteObservations.table (sampleKernel p base q)
      (fun z => x z.1) (fun z => y z.1) = FiniteObservations.table p x y := by
  funext a b
  unfold FiniteObservations.table fiberMass
  simp only [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro ω _
  by_cases h : (x ω, y ω) = (a, b)
  · simp only [h, ite_true]
    exact (adjoinedKernelLaw_spec p base q hp hq hrow).2.1 ω
  · simp [h]

end Kernel

section RefinedTransfer

variable {Ω O D L : Type*} [Fintype Ω] [Fintype O] [Fintype D] [Fintype L]

/-- Dropping one coordinate of an observation sums its literal joint table. -/
theorem table_drop_observation (p : Ω → ℝ) (x : Ω → O) (y : Ω → D)
    {A : Type*} [Fintype A] (a : Ω → A) (o : O) (v : A) :
    FiniteObservations.table p x a o v =
      ∑ d, FiniteObservations.table p (fun ω => (x ω, y ω)) a (o, d) v := by
  unfold FiniteObservations.table fiberMass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ω _
  by_cases hx : x ω = o <;> by_cases ha : a ω = v <;>
    simp [Prod.mk.injEq, hx, ha]

/-- Lift a parent-refined physical transfer to a full-sample law. No old
sample coordinate is discarded: the old marginal is exact, the new table is
exact, and the new aperture retains its literal old parent on the support. -/
theorem exists_parent_refined_sample_transfer
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hprob : ∑ ω, p ω = 1)
    (x : Ω → O) (d : Ω → D) (parent : L → D) (q : O → L → ℝ)
    (hq : ∀ o l, 0 ≤ q o l)
    (hparent : ∀ o j, (∑ l, if parent l = j then q o l else 0) =
      FiniteObservations.table p x d o j) :
    ∃ r : (Ω × L) → ℝ,
      (∀ z, 0 ≤ r z) ∧ (∑ z, r z = 1) ∧
      (∀ ω, ∑ l, r (ω, l) = p ω) ∧
      FiniteObservations.table r (fun z => x z.1) Prod.snd = q ∧
      (∀ z, 0 < r z → 0 < p z.1 ∧ 0 < q (x z.1) z.2 ∧ parent z.2 = d z.1) ∧
      (∀ (A B : Type) [Fintype A] [Fintype B] (a : Ω → A) (b : Ω → B),
        FiniteObservations.table r (fun z => a z.1) (fun z => b z.1) =
          FiniteObservations.table p a b) := by
  let base : Ω → O × D := fun ω => (x ω, d ω)
  let Q : (O × D) → L → ℝ := fun z l => if parent l = z.2 then q z.1 l else 0
  have hQ : ∀ z l, 0 ≤ Q z l := by
    intro z l
    dsimp only [Q]
    split_ifs
    · exact hq _ _
    · exact le_rfl
  have hrow : ∀ z, ∑ l, Q z l = fiberMass p base z := by
    intro z
    exact hparent z.1 z.2
  let r := sampleKernel p base Q
  have hs := sampleKernel_spec p base Q hp hQ hrow
  have hr : ∀ z, 0 ≤ r z := hs.1
  have hrprob : ∑ z, r z = 1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [show ∀ ω, (∑ l, r (ω, l)) = p ω from hs.2.1]
    exact hprob
  have htable : FiniteObservations.table r (fun z => base z.1) Prod.snd = Q :=
    sampleKernel_table p base Q hp hQ hrow
  have hnew : FiniteObservations.table r (fun z => x z.1) Prod.snd = q := by
    funext o l
    rw [table_drop_observation r (fun z => x z.1) (fun z => d z.1) Prod.snd o l]
    change (∑ j, FiniteObservations.table r (fun z => base z.1) Prod.snd (o, j) l) = q o l
    rw [htable]
    simp [Q]
  refine ⟨r, hr, hrprob, hs.2.1, hnew, ?_, ?_⟩
  · intro z hz
    obtain ⟨hpz, hQz⟩ := hs.2.2 z hz
    change 0 < if parent z.2 = d z.1 then q (x z.1) z.2 else 0 at hQz
    split_ifs at hQz with he
    · exact ⟨hpz, hQz, he⟩
    · exact (lt_irrefl 0 hQz).elim
  · intro A B _ _ a b
    exact sampleKernel_old_table p base Q hp hQ hrow a b

end RefinedTransfer

end Submission.Obl.br3_forced_root_gap_rate_improvement
