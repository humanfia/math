import Submission.Obl.br3_forced_root_gap_rate_improvement.SampleSplit
import Submission.Lib.BR3PacketCut.RetainedLaw

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

open scoped BigOperators
open Submission.Lib.BR3Homogenization

theorem sample_table_div
    {Ω P W : Type*} [Fintype Ω] [Fintype P] [Fintype W]
    (p : Ω → ℝ) (coarse : Ω → P) (fine : Ω → W) (B : ℝ) :
    FiniteObservations.table (fun ω => p ω / B) coarse fine =
      fun i j => FiniteObservations.table p coarse fine i j / B := by
  classical
  funext i j
  unfold FiniteObservations.table Submission.Lib.BR3PacketFinite.Information.fiberMass
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro ω _
  split_ifs <;> simp only [zero_div]

theorem sample_table_restrict_coarse
    {Ω P W : Type*} [Fintype Ω] [Fintype P] [Fintype W]
    (p : Ω → ℝ) (coarse : Ω → P) (fine : Ω → W)
    (good : P → Bool) :
    FiniteObservations.table (fun ω => if good (coarse ω) then p ω else 0) coarse fine =
      fun i j => if good i then FiniteObservations.table p coarse fine i j else 0 := by
  classical
  funext i j
  unfold FiniteObservations.table Submission.Lib.BR3PacketFinite.Information.fiberMass
  by_cases hg : good i = true
  · simp only [hg, ite_true]
    apply Finset.sum_congr rfl
    intro ω _
    by_cases hc : coarse ω = i <;> by_cases hf : fine ω = j <;>
      simp [Prod.mk.injEq, hc, hf, hg]
  · simp only [hg, ite_false]
    apply Finset.sum_eq_zero
    intro ω _
    by_cases hc : coarse ω = i <;> by_cases hf : fine ω = j <;>
      simp [Prod.mk.injEq, hc, hf, hg]

namespace ExtendedLaw

variable {S : PacketSystem} {k : ℕ} {D : Fin k → Aperture}
  {Ω : Type*} [Fintype Ω]

/-- Lift the accepted coarse-fiber retention construction back to the entire
physical sample law. All incoming labels and randomness remain available on
the same carrier; the physical sites and aperture labels are unchanged. -/
theorem exists_retained_credit_extension (p : ExtendedLaw S D Ω)
    {P W : Type*} [Fintype P] [Fintype W]
    (coarse : Ω → P) (fine : Ω → W) (A : Ω → Prop) [DecidablePred A]
    {u z : ℝ} (hA : 0 < p.eventMass A) (hu : 0 ≤ u) (hz : 0 < z) (hz1 : z < 1)
    (hcredit : ∀ i j, FiniteObservations.table p.probability coarse fine i j ≤
      u * ∑ l, FiniteObservations.table p.probability coarse fine i l) :
    ∃ (good : P → Bool) (B : ℝ) (q : ExtendedLaw S D Ω),
      p.eventMass A * (1 - z) ≤ B ∧ 0 < B ∧
      q.site = p.site ∧ q.label = p.label ∧
      (∀ ω, q.probability ω =
        (if A ω ∧ good (coarse ω) then p.probability ω else 0) / B) ∧
      ∀ i j, FiniteObservations.table q.probability coarse fine i j ≤
        (u / (p.eventMass A * z)) * ∑ l, FiniteObservations.table q.probability coarse fine i l := by
  classical
  let aω := fun ω => if A ω then p.probability ω else 0
  let original := FiniteObservations.table p.probability coarse fine
  let restricted := FiniteObservations.table aω coarse fine
  have haω : ∀ ω, 0 ≤ aω ω := by
    intro ω
    dsimp [aω]
    split_ifs; exact p.nonneg ω; exact le_rfl
  have hdomω : ∀ ω, aω ω ≤ 1 * p.probability ω := by
    intro ω
    dsimp only [aω]
    split_ifs
    · simp only [one_mul, le_refl]
    · simpa only [one_mul] using p.nonneg ω
  have hdom : ∀ i j, restricted i j ≤ original i j := by
    intro i j
    have h := FiniteObservations.table_domination (K := 1)
      (p := p.probability) (q := aω) hdomω coarse fine i j
    simpa only [one_mul] using h
  have horiginal := FiniteObservations.table_nonneg p.nonneg coarse fine
  have hrestricted := FiniteObservations.table_nonneg haω coarse fine
  have horiginal_total : (∑ i, ∑ j, original i j) = 1 := by
    rw [FiniteObservations.table_total, p.total]
  have hA_total : p.eventMass A = ∑ i, ∑ j, restricted i j := by
    rw [FiniteObservations.table_total]
    rfl
  obtain ⟨B, b, hBbound, hBpos, hb, hbnonneg, hbtotal, hbcredit⟩ :=
    Submission.Lib.BR3PacketCut.exists_retained_credit_law original restricted
      horiginal hrestricted hdom horiginal_total hA_total hA hu hz hz1 hcredit
  let good : P → Bool := fun i =>
    decide (p.eventMass A * z * ∑ j, original i j ≤ ∑ j, restricted i j)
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
  have hEprob : p.eventMass E = B := by
    rw [← hkept_total]
    unfold eventMass
    apply Finset.sum_congr rfl
    intro ω _
    dsimp only [E, kept, aω]
    by_cases hωA : A ω <;> by_cases hg : good (coarse ω) = true <;> simp [hωA, hg]
  have hEpos : 0 < p.eventMass E := hEprob.symm ▸ hBpos
  let q := p.condition E hEpos
  have hqprob : q.probability = fun ω => kept ω / B := by
    funext ω
    change (if E ω then p.probability ω / p.eventMass E else 0) = kept ω / B
    rw [hEprob]
    dsimp only [E, kept, aω]
    by_cases hωA : A ω <;> by_cases hg : good (coarse ω) = true <;> simp [hωA, hg]
  have hqtable : FiniteObservations.table q.probability coarse fine = b := by
    rw [hqprob, sample_table_div, htable_kept]
    funext i j
    simpa only [good, decide_eq_true_eq] using (hb i j).symm
  refine ⟨good, B, q, hBbound, hBpos, rfl, rfl, ?_, ?_⟩
  · intro ω
    rw [hqprob]
    dsimp only [kept, aω]
    by_cases hωA : A ω <;> by_cases hg : good (coarse ω) = true <;> simp [hωA, hg]
  · simpa only [hqtable] using hbcredit

end ExtendedLaw

end Submission.Obl.br3_forced_root_gap_rate_improvement
