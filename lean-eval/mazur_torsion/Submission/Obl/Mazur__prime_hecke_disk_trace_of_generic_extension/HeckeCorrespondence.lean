import Submission.Obl.Mazur__prime_hecke_disk_trace_of_generic_extension.HeckeBranches
namespace Submission.Obl.Mazur__prime_hecke_disk_trace_of_generic_extension
open Submission.Lib.ModularCuspChart Submission.Lib.ModularPolynomialChart
open Submission.Lib.PrimeModularPolynomial
open scoped PowerSeries
noncomputable section
/-- Exponent of the triangular Hecke nome after clearing its denominator. -/
def heckeWidth (l : ℕ) [NeZero l] : Option (ZMod l) → ℕ+
  | none => ⟨l*l, Nat.mul_pos (NeZero.pos l) (NeZero.pos l)⟩
  | some _ => 1
/-- Leading root of unity in the triangular Hecke nome. -/
def heckePhase (l : ℕ) : Option (ZMod l) → ℂ
  | none => 1
  | some b => zetaM l ^ b.val
theorem heckePhase_ne_zero (l : ℕ) (i : Option (ZMod l)) : heckePhase l i ≠ 0 := by
  cases i <;> simp [heckePhase, zetaM_ne_zero]
private theorem heckePhase_pow (l : ℕ) [NeZero l] (i : Option (ZMod l)) : heckePhase l i ^ l = 1 := by
  cases i with
  | none => simp [heckePhase]
  | some b => rw [heckePhase, ← pow_mul, Nat.mul_comm, pow_mul, zetaM_pow_m, one_pow]
theorem primeCuspBranches_at_one (l d : ℕ) [Fact l.Prime] [NeZero d] (i : Option (ZMod l)) :
    primeCuspBranches l d 1 i = branchJ ((heckeWidth l i : ℕ)*d) (heckePhase l i) := by
  cases i <;> simp [primeCuspBranches, heckePhase, heckeWidth, Nat.mul_comm, Nat.mul_left_comm]
/-- On the two-coordinate modular chart the Hecke branch sends q to its actual triangular nome. -/
def heckeBranchEmbedding (p l : ℕ) [NeZero p] [NeZero l] (i : Option (ZMod l)) :
    FractionRing (PowerSeries BaseRing) →+* CuspLaurentField :=
  chartBranchMap ((heckeWidth l i : ℕ)*p) (heckePhase l i) (heckePhase_ne_zero l i)
def heckeChartPair (p l : ℕ) [NeZero p] [NeZero l] (i : Option (ZMod l)) :
    CuspLaurentField × CuspLaurentField :=
  (branchJ ((heckeWidth l i : ℕ)*p) (heckePhase l i),
    branchJ ((heckeWidth l i : ℕ)*p*p) ((heckePhase l i)^p))
/-- These are the images of the two function-field generators under one and the same embedding. -/
theorem heckeChartPair_coordinates (p l : ℕ) [NeZero p] [NeZero l] (i : Option (ZMod l)) :
    let e := heckeBranchEmbedding p l i
    let ι := algebraMap (PowerSeries BaseRing) (FractionRing (PowerSeries BaseRing))
    (e (ι invJ)⁻¹, e (ι (PowerSeries.subst (PowerSeries.X^p) invJ))⁻¹) = heckeChartPair p l i := by
  exact Prod.ext (chartBranchMap_j _ _ _) (chartBranchMap_jp _ _ _ _)
private theorem other_width_ne {p l : ℕ} [Fact p.Prime] [Fact l.Prime] (hne : p ≠ l)
    (i k : Option (ZMod l)) : (heckeWidth l k : ℕ)*(p*p) ≠ (heckeWidth l i : ℕ) := by
  have hp := (Fact.out : p.Prime).one_lt
  have hpp : 1 < p*p := one_lt_mul_of_lt_of_le hp hp.le
  have hll : 0 < l*l := Nat.mul_pos (NeZero.pos l) (NeZero.pos l)
  cases i <;> cases k <;> simp only [heckeWidth, PNat.val_ofNat, one_mul]
  · exact (lt_mul_of_one_lt_right hll hpp).ne'
  · intro h
    exact hne ((Nat.mul_self_inj).mp h)
  · exact (one_lt_mul_of_le_of_lt (Nat.one_le_of_lt hll) hpp).ne'
  · exact hpp.ne'
private theorem pair_satisfies (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (i : Option (ZMod l)) :
    let u := branchJ (p*l) 1
    let v := branchJ (p*l*p) 1
    let x := heckeChartPair p l i
    bivarEval (phi l) u x.1 = 0 ∧ bivarEval (phi l) v x.2 = 0 ∧ bivarEval (phi p) x.1 x.2 = 0 := by
  refine ⟨?_,?_,(branchJ_modular_equations p _ (heckePhase l i) (heckePhase_ne_zero l i)).1⟩
  · have h := (primeCuspBranches_complete (RingHom.id _) l p 1 one_ne_zero (heckeChartPair p l i).1).mpr
      ⟨i,(primeCuspBranches_at_one l p i).symm⟩
    simpa only [RingHom.id_apply,one_pow] using h
  · cases i with
    | none =>
      have h := (branchJ_modular_equations l (p*l*p) 1 one_ne_zero).1
      simpa [heckeChartPair, heckeWidth, heckePhase, Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using h
    | some b =>
      have h := (branchJ_modular_equations l (p*p) ((heckePhase l (some b))^p)
        (pow_ne_zero _ (heckePhase_ne_zero _ _))).2
      have hpow : ((heckePhase l (some b))^p)^l = 1 := by
        rw [← pow_mul,Nat.mul_comm,pow_mul,heckePhase_pow,one_pow]
      simpa only [hpow, heckeChartPair, heckeWidth, PNat.val_ofNat, one_mul,
        Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h
/-- At distinct primes, the two horizontal modular equations and the vertical one
cut out exactly the paired Hecke branches in every extension of the Laurent field. -/
theorem heckeChartPair_incidence {L : Type*} [Field L] (e : CuspLaurentField →+* L)
    (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (hne : p ≠ l) (x y : L) :
    (bivarEval (phi l) (e (branchJ (p*l) 1)) x = 0 ∧
      bivarEval (phi l) (e (branchJ (p*l*p) 1)) y = 0 ∧ bivarEval (phi p) x y = 0) ↔
      ∃ i, x = e (heckeChartPair p l i).1 ∧ y = e (heckeChartPair p l i).2 := by
  constructor
  · rintro ⟨hx,hy,hxy⟩
    obtain ⟨i, rfl⟩ := (primeCuspBranches_complete e l p 1 one_ne_zero x).mp (by simpa using hx)
    obtain ⟨k, rfl⟩ := (primeCuspBranches_complete e l (p*p) 1 one_ne_zero y).mp
      (by simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hy)
    rw [← map_bivarEval, map_eq_zero_iff e e.injective, primeCuspBranches_at_one, primeCuspBranches_at_one] at hxy
    obtain ⟨hw,hz⟩ | ⟨hw,-⟩ := (branchJ_adjacency p (heckeWidth l i) ((heckeWidth l k : ℕ)*(p*p))
      _ _ (heckePhase_ne_zero _ _) (heckePhase_ne_zero _ _)).mp hxy
    · refine ⟨i, congrArg e (primeCuspBranches_at_one _ _ _), congrArg e ?_⟩
      rw [primeCuspBranches_at_one]
      exact (branchJ_eq_iff (heckePhase_ne_zero _ _) (pow_ne_zero _ (heckePhase_ne_zero _ _))).mpr ⟨hw,hz⟩
    · exact (other_width_ne hne i k hw).elim
  · rintro ⟨i,rfl,rfl⟩
    obtain ⟨hx,hy,hxy⟩ := pair_satisfies p l i
    simp only [← map_bivarEval, hx,hy,hxy,map_zero,and_self]
/-- At the level prime, U_p omits the distinguished neighbor. The return
edge goes to the original j-coordinate on each of the other p branches. -/
theorem upChartPair_incidence {L : Type*} [Field L] (e : CuspLaurentField →+* L)
    (p : ℕ) [Fact p.Prime] (x y : L) :
    (bivarEval (phi p) (e (branchJ (p*p) 1)) x = 0 ∧
      x ≠ e (branchJ (p*p*p) 1) ∧ y = e (branchJ (p*p) 1)) ↔
      ∃ b : ZMod p, x = e (heckeChartPair p p (some b)).1 ∧ y = e (heckeChartPair p p (some b)).2 := by
  have hfst (i : Option (ZMod p)) : primeCuspBranches p p 1 i = (heckeChartPair p p i).1 :=
    primeCuspBranches_at_one p p i
  have hnone : primeCuspBranches p p 1 none = branchJ (p*p*p) 1 := by simp [primeCuspBranches]
  have hsnd (b : ZMod p) : (heckeChartPair p p (some b)).2 = branchJ (p*p) 1 := by
    simp only [heckeChartPair,heckeWidth,PNat.val_ofNat,one_mul,heckePhase_pow]
  constructor
  · rintro ⟨hx,hn,rfl⟩
    obtain ⟨i,rfl⟩ := (primeCuspBranches_complete e p p 1 one_ne_zero x).mp (by simpa using hx)
    cases i with
    | none => exact (hn (congrArg e hnone)).elim
    | some b => exact ⟨b, congrArg e (hfst _),congrArg e (hsnd b).symm⟩
  · rintro ⟨b,rfl,rfl⟩
    refine ⟨?_,?_,congrArg e (hsnd b)⟩
    · simpa using (primeCuspBranches_complete e p p 1 one_ne_zero _).mpr
        ⟨some b, congrArg e (hfst _).symm⟩
    · intro h
      exact Option.some_ne_none b (primeCuspBranches_injective p p 1 one_ne_zero
        ((hfst _).trans ((e.injective h).trans hnone.symm)))
end
end Submission.Obl.Mazur__prime_hecke_disk_trace_of_generic_extension
