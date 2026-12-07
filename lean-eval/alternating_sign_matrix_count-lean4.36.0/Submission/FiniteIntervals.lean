import Submission.ChainRecursion
import Submission.GeneralizedTriangle

open scoped BigOperators

namespace Submission.Helpers

def FinInterval {N : ℕ} (a b : Fin N) :=
  { x : Fin N // a ≤ x ∧ x ≤ b }

instance instFiniteFinInterval {N : ℕ} (a b : Fin N) :
    Finite (FinInterval a b) :=
  Finite.of_injective (fun x => x.1) Subtype.val_injective

noncomputable instance instFintypeFinInterval {N : ℕ} (a b : Fin N) :
    Fintype (FinInterval a b) :=
  Fintype.ofFinite _

def IntFinInterval {N : ℕ} (a b : Fin N) :=
  { x : ℤ // x ∈ Finset.Icc (a.1 : ℤ) (b.1 : ℤ) }

def intFinIntervalEquiv {N : ℕ} (a b : Fin N) :
    IntFinInterval a b ≃ FinInterval a b where
  toFun x := by
    have hxmem := Finset.mem_Icc.mp x.property
    have hxnonneg : 0 ≤ x.1 := by
      have ha : 0 ≤ (a.1 : ℤ) := by omega
      omega
    have hxlt : x.1.toNat < N := by
      have hb : (b.1 : ℤ) < N := by exact_mod_cast b.2
      have hcast : (x.1.toNat : ℤ) = x.1 :=
        Int.toNat_of_nonneg hxnonneg
      exact_mod_cast (show (x.1.toNat : ℤ) < N by omega)
    refine ⟨⟨x.1.toNat, hxlt⟩, ?_⟩
    constructor
    · change a.1 ≤ x.1.toNat
      exact_mod_cast (show (a.1 : ℤ) ≤ (x.1.toNat : ℤ) by
        rw [Int.toNat_of_nonneg hxnonneg]
        exact hxmem.1)
    · change x.1.toNat ≤ b.1
      exact_mod_cast (show (x.1.toNat : ℤ) ≤ (b.1 : ℤ) by
        rw [Int.toNat_of_nonneg hxnonneg]
        exact hxmem.2)
  invFun x :=
    ⟨(x.1.1 : ℤ), by
      rw [Finset.mem_Icc]
      constructor
      · exact_mod_cast x.property.1
      · exact_mod_cast x.property.2⟩
  left_inv x := by
    apply Subtype.ext
    dsimp
    apply Int.toNat_of_nonneg
    have hxmem := Finset.mem_Icc.mp x.property
    have ha : 0 ≤ (a.1 : ℤ) := by omega
    omega
  right_inv x := by
    apply Subtype.ext
    apply Fin.ext
    simp

lemma extendedSum_finInterval {N : ℕ} (a b : Fin N)
    (hab : a ≤ b) (g : ℤ → ℤ) :
    extendedSum (a.1 : ℤ) (b.1 : ℤ) g =
      ∑ x : FinInterval a b, g (x.1.1 : ℤ) := by
  letI : Fintype (IntFinInterval a b) :=
    Finset.Subtype.fintype (Finset.Icc (a.1 : ℤ) (b.1 : ℤ))
  rw [extendedSum_of_le (by exact_mod_cast hab)]
  rw [← Finset.sum_attach]
  change (∑ x : IntFinInterval a b, g x.1) =
    ∑ x : FinInterval a b, g (x.1.1 : ℤ)
  exact Fintype.sum_equiv (intFinIntervalEquiv a b)
    (fun x => g x.1) (fun x => g (x.1.1 : ℤ)) (fun x => by
      dsimp [intFinIntervalEquiv]
      congr 1
      symm
      apply Int.toNat_of_nonneg
      have hxmem := Finset.mem_Icc.mp x.property
      have ha : 0 ≤ (a.1 : ℤ) := by omega
      omega)

end Submission.Helpers
