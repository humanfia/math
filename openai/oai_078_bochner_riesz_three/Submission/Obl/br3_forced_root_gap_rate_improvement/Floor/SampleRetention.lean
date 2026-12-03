/-
Adapted from this LOT tree, obligation o060, session x0568, branch x0568 at
c3daf35, file Submission/Obl/br3_finite_synthesis_moment_of_positive_transport/Direct/SampleRetention.lean.
Only the namespace and the module paths were changed.
-/
import Submission.Lib.BR3Homogenization.FiniteObservations
import Submission.Lib.BR3PacketCut.RetainedLaw

/- Adapted from this LOT tree, o149 session x0543, SampleRetention.lean,
branch x0543 at 749eaf3dd21603ab35cc93e08f4135d8494ff705. This raw-sample
version avoids any dependency on that obligation's ExtendedLaw structure.
The actual trimming theorem is imported from accepted BR3PacketCut. -/

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Floor

open scoped BigOperators Classical
open Submission.Lib.BR3Homogenization
open Submission.Lib.BR3PacketFinite.Information

theorem sample_table_div {Ω P W : Type*} [Fintype Ω] [Fintype P] [Fintype W]
    (p : Ω → ℝ) (coarse : Ω → P) (fine : Ω → W) (B : ℝ) :
    FiniteObservations.table (fun ω => p ω / B) coarse fine =
      fun i j => FiniteObservations.table p coarse fine i j / B := by
  funext i j
  unfold FiniteObservations.table fiberMass
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro ω _
  split_ifs <;> simp only [zero_div]

theorem sample_table_restrict_coarse {Ω P W : Type*} [Fintype Ω] [Fintype P] [Fintype W]
    (p : Ω → ℝ) (coarse : Ω → P) (fine : Ω → W) (good : P → Bool) :
    FiniteObservations.table (fun ω => if good (coarse ω) then p ω else 0) coarse fine =
      fun i j => if good i then FiniteObservations.table p coarse fine i j else 0 := by
  funext i j
  unfold FiniteObservations.table fiberMass
  by_cases hg : good i = true
  · simp only [hg, ite_true]
    apply Finset.sum_congr rfl
    intro ω _
    by_cases hc : coarse ω = i <;> by_cases hf : fine ω = j <;>
      simp [Prod.mk.injEq, hc, hf, hg]
  · simp only [hg]
    apply Finset.sum_eq_zero
    intro ω _
    by_cases hc : coarse ω = i <;> by_cases hf : fine ω = j <;>
      simp [Prod.mk.injEq, hc, hf, hg]

/-- Retain an event after discarding only coarse keys with insufficient
retention. The event is on the SAME full sample space and the credit
bound is proved under its literal conditional law. -/
theorem exists_sample_retained_credit_event {Ω P W : Type*}
    [Fintype Ω] [Fintype P] [Fintype W]
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hprob : ∑ ω, p ω = 1)
    (coarse : Ω → P) (fine : Ω → W) (A : Ω → Prop)
    {u z : ℝ} (hA : 0 < ∑ ω, if A ω then p ω else 0)
    (hu : 0 ≤ u) (hz : 0 < z) (hz1 : z < 1)
    (hcredit : ∀ i j, FiniteObservations.table p coarse fine i j ≤
      u * ∑ l, FiniteObservations.table p coarse fine i l) :
    ∃ good : P → Bool,
      let E := fun ω => A ω ∧ good (coarse ω)
      let B := ∑ ω, if E ω then p ω else 0
      let q := fun ω => (if E ω then p ω else 0) / B
      (∑ ω, if A ω then p ω else 0) * (1 - z) ≤ B ∧ 0 < B ∧
      (∀ ω, 0 ≤ q ω) ∧ (∑ ω, q ω = 1) ∧
      ∀ i j, FiniteObservations.table q coarse fine i j ≤
        (u / ((∑ ω, if A ω then p ω else 0) * z)) *
          ∑ l, FiniteObservations.table q coarse fine i l := by
  let pA := ∑ ω, if A ω then p ω else 0
  let aω := fun ω => if A ω then p ω else 0
  let original := FiniteObservations.table p coarse fine
  let restricted := FiniteObservations.table aω coarse fine
  have haω : ∀ ω, 0 ≤ aω ω := by
    intro ω
    dsimp [aω]
    split_ifs
    · exact hp ω
    · exact le_rfl
  have hdomω : ∀ ω, aω ω ≤ 1 * p ω := by
    intro ω
    dsimp only [aω]
    split_ifs
    · simp only [one_mul, le_refl]
    · simpa only [one_mul] using hp ω
  have hdom : ∀ i j, restricted i j ≤ original i j := by
    intro i j
    simpa only [one_mul] using FiniteObservations.table_domination hdomω coarse fine i j
  have horiginal := FiniteObservations.table_nonneg hp coarse fine
  have hrestricted := FiniteObservations.table_nonneg haω coarse fine
  have horiginal_total : (∑ i, ∑ j, original i j) = 1 := by
    rw [FiniteObservations.table_total, hprob]
  have hA_total : pA = ∑ i, ∑ j, restricted i j := by
    rw [FiniteObservations.table_total]
  obtain ⟨B, b, hBbound, hBpos, hb, -, hbtotal, hbcredit⟩ :=
    Submission.Lib.BR3PacketCut.exists_retained_credit_law original restricted
      horiginal hrestricted hdom horiginal_total hA_total hA hu hz hz1 hcredit
  let good : P → Bool := fun i => decide (pA * z * ∑ j, original i j ≤ ∑ j, restricted i j)
  let kept : Ω → ℝ := fun ω => if good (coarse ω) then aω ω else 0
  have htable_kept : FiniteObservations.table kept coarse fine =
      fun i j => if good i then restricted i j else 0 :=
    sample_table_restrict_coarse aω coarse fine good
  have hkept_total : (∑ ω, kept ω) = B := by
    rw [← FiniteObservations.table_total kept coarse fine, htable_kept]
    have h := congrArg (fun x : ℝ => B * x) hbtotal
    simp_rw [Finset.mul_sum, hb, mul_div_cancel₀ _ hBpos.ne'] at h
    simpa only [good, decide_eq_true_eq, mul_one] using h
  let E := fun ω => A ω ∧ good (coarse ω)
  have hkept : kept = fun ω => if E ω then p ω else 0 := by
    funext ω
    dsimp only [E, kept, aω]
    by_cases hωA : A ω <;> by_cases hg : good (coarse ω) = true <;> simp [hωA, hg]
  have hEprob : (∑ ω, if E ω then p ω else 0) = B := by rw [← hkept]; exact hkept_total
  have hqtable : FiniteObservations.table (fun ω => kept ω / B) coarse fine = b := by
    rw [sample_table_div, htable_kept]
    funext i j
    simpa only [good, decide_eq_true_eq] using (hb i j).symm
  refine ⟨good, ?_⟩
  change pA * (1 - z) ≤ _ ∧ _
  rw [hEprob]
  refine ⟨hBbound, hBpos, ?_, ?_, ?_⟩
  · intro ω
    apply div_nonneg _ hBpos.le
    split_ifs
    · exact hp ω
    · exact le_rfl
  · have htotal : (∑ ω, kept ω / B) = 1 := by
      rw [← FiniteObservations.table_total (fun ω => kept ω / B) coarse fine, hqtable]
      exact hbtotal
    simpa only [hkept] using htotal
  · have hcreditq : ∀ i j, FiniteObservations.table (fun ω => kept ω / B) coarse fine i j ≤
        (u / (pA * z)) * ∑ l,
          FiniteObservations.table (fun ω => kept ω / B) coarse fine i l := by
      rw [hqtable]
      exact hbcredit
    simpa only [hkept] using hcreditq

end Submission.Obl.br3_forced_root_gap_rate_improvement.Floor
