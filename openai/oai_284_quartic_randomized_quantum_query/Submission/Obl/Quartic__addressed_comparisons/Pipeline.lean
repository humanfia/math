import Submission.Obl.Quartic__addressed_comparisons.Statements
import Submission.Obl.Quartic__addressed_comparisons.Trees
import Submission.Obl.Quartic__addressed_comparisons.Measurement

set_option autoImplicit false

noncomputable section

namespace Submission.Obl.Quartic__addressed_comparisons

open Submission.Lib.QuarticCertificate QueryComplexity

/-- The flag component alone supplies a nonempty global oracle. -/
theorem input_size_pos {m r l N S : ℕ} (hm : 1 ≤ m) :
    1 ≤ Fintype.card (BitIndex m r l N S) := by
  apply Nat.succ_le_of_lt
  apply Fintype.card_pos_iff.mpr
  exact ⟨Sum.inl (⟨0, by omega⟩, ⟨0, by omega⟩)⟩

/-- Two fresh decoded addresses followed by their bounded pointer comparison. -/
theorem comparison_pipeline
    (hlift : LiftStatement) (hprod : ProductStatement) (hcont : ContinuationStatement)
    (m r l N S w q : ℕ) (A : QuantumAlgorithm N w q)
    (decode : (Fin l → Bool) ≃ Fin m) (hm : 1 ≤ m) (hN : 1 ≤ N) :
    ∃ (W : ℕ)
      (comp : Fin m → Fin m → QuantumAlgorithm
        (Fintype.card (BitIndex m r l N S)) W (2 * (r * q) + 2 * (2 * l + 2) + 1)),
      (∀ (x : Fin (Fintype.card (BitIndex m r l N S)) → Bool) (i : Fin m) (h : Fin r),
        0 ≤ A.acceptProb (columnInput (readInput x) i h) ∧
          A.acceptProb (columnInput (readInput x) i h) ≤ 1) ∧
      (∀ (x : Fin (Fintype.card (BitIndex m r l N S)) → Bool) (i j : Fin m),
        (comp i j).acceptProb x = comparisonProbability decode (readInput x)
          (fun k (s : Fin r → Bool) => ∏ h,
            if s h then A.acceptProb (columnInput (readInput x) k h)
            else 1 - A.acceptProb (columnInput (readInput x) k h)) i j) := by
  classical
  let n := Fintype.card (BitIndex m r l N S)
  have hn : 1 ≤ n := input_size_pos hm
  obtain ⟨w₀, B₀, hB₀, hnorm⟩ := hlift n N w q (Fin m × Fin r) A
    (fun ih a => Fintype.equivFin _ (inputIndex ih.1 ih.2 a)) hn hN
  have hprob : ∀ (x : Fin n → Bool) i h,
      (B₀ (i, h)).acceptProb x = A.acceptProb (columnInput (readInput x) i h) := by
    intro x i h
    exact hB₀ (i, h) x
  have hb : ∀ (x : Fin n → Bool) i h,
      0 ≤ A.acceptProb (columnInput (readInput x) i h) ∧
        A.acceptProb (columnInput (readInput x) i h) ≤ 1 := by
    intro x i h
    rw [← hprob]
    exact acceptance_bounds _ _ (hnorm (i, h) x)
  have hx₁ := hprod n w₀ q
    (Fin r) (Fin m) Bool (fun i h => B₀ (i, h)) (fun i h => (B₀ (i, h)).accept) hn
  rw [Fintype.card_fin] at hx₁
  obtain ⟨w₁, B₁, out₁, htotal₁, hdist₁⟩ := hx₁
  let p := fun (x : Fin n → Bool) (i : Fin m) (s : Fin r → Bool) =>
    ∏ h, if s h then A.acceptProb (columnInput (readInput x) i h)
      else 1 - A.acceptProb (columnInput (readInput x) i h)
  have hd₁ : ∀ (x : Fin n → Bool) (i : Fin m) (s : Fin r → Bool),
      (∑ z, if out₁ i z = s then Complex.normSq ((B₁ i).finalState x z) else 0) =
        p x i s := by
    intro x i s
    rw [hdist₁]
    apply Finset.prod_congr rfl
    intro h _
    rw [boolean_outcome_mass _ _ (hnorm (i, h) x) (s h)]
    change (if s h then (B₀ (i, h)).acceptProb x else 1 - (B₀ (i, h)).acceptProb x) = _
    rw [hprob]
  let pick := fun (ij : Fin m × Fin m) (b : Bool) => if b then ij.2 else ij.1
  have hx₂ := hprod n w₁ (r * q)
    Bool (Fin m × Fin m) (Fin r → Bool)
    (fun ij b => B₁ (pick ij b)) (fun ij b => out₁ (pick ij b)) hn
  rw [Fintype.card_bool] at hx₂
  obtain ⟨w₂, B₂, out₂, htotal₂, hdist₂⟩ := hx₂
  have hd₂ : ∀ (x : Fin n → Bool) (ij : Fin m × Fin m) (v : Bool → Fin r → Bool),
      (∑ z, if out₂ ij z = v then Complex.normSq ((B₂ ij).finalState x z) else 0) =
        p x ij.1 (v false) * p x ij.2 (v true) := by
    intro x ij v
    rw [hdist₂]
    rw [Fintype.prod_bool]
    rw [hd₁ x (pick ij true) (v true), hd₁ x (pick ij false) (v false)]
    exact mul_comm _ _
  obtain ⟨W, comp, hcomp⟩ := hcont n w₂ (2 * (r * q)) (2 * l + 2)
    (Fin m × Fin m) (Bool → Fin r → Bool) B₂ out₂
    (fun ij v => comparisonTree decode ij.1 (v false) ij.2 (v true)) hn
    (fun ij v => comparisonTree_depth _ _ _ _ _)
  refine ⟨W, fun i j => comp (i, j), hb, ?_⟩
  intro x i j
  rw [hcomp]
  rw [continuation_by_output (fun z => Complex.normSq ((B₂ (i, j)).finalState x z))
    (out₂ (i, j)) (fun v => (comparisonTree decode i (v false) j (v true)).eval x)]
  simp only [hd₂, comparisonTree_eval]
  change (∑ v : Bool → Fin r → Bool,
    if compareLeft decode (readInput x) i (v false) j (v true)
      then p x i (v false) * p x j (v true) else 0) = _
  rw [← (Equiv.boolArrowEquivProd (Fin r → Bool)).symm.sum_comp]
  rw [Fintype.sum_prod_type]
  rfl

end Submission.Obl.Quartic__addressed_comparisons
