/-
Adapted from: here:o040
Source: Submission/Obl/br3_transport_of_cap_bounds/SimultaneousTupleCores.lean,
branch x0145 through eba1ea21. Earlier attributions are retained below.
-/

import Submission.Lib.BR3FiniteCore.Products
import Submission.Lib.BR3OriginalMiddle.NormalizedFiniteCore

namespace Submission.Lib.BR3OriginalMiddle

open Finset Submission.Lib.BR3FiniteCore
open scoped Classical

universe u

def simultaneousTupleValue {ι : Type*} (S : Type u) {I : Type*}
    (V : I → Type u) (k : ℕ) : (ι × Fin k) ⊕ I → Type u
  | .inl _ => S
  | .inr i => V i

/-- One point restriction restores every named tuple product at once,
including products in different coordinate frames. Extra prefix floors
are imposed in that same restriction. -/
theorem exists_simultaneous_tuple_core {Ω ι I : Type*}
    [Fintype ι] [Fintype I] {S : Type u} [DecidableEq S]
    {V : I → Type u} [∀ i, DecidableEq (V i)] {k : ℕ}
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (U H : Finset Ω) (hHU : H ⊆ U)
    (G : ι → Fin k → Ω → S) (w : ι → Fin k → S → ℝ)
    (hw : ∀ i j a, 0 ≤ w i j a)
    (hw1 : ∀ i j (B : Finset S), ∑ a ∈ B, w i j a ≤ 1)
    (F : ∀ i, Ω → V i) (v : ∀ i, V i → ℝ)
    (hv : ∀ i a, 0 ≤ v i a)
    (hv1 : ∀ i (B : Finset (V i)), ∑ a ∈ B, v i a ≤ 1)
    (A : ι → ℝ) (hA : ∀ i, 0 ≤ A i) {δ : ℝ} (hδ : 0 < δ)
    (hcomp : ∀ i ω, ω ∈ H → 0 < p ω →
      fiberIn p U (fun ω => fun j => G i j ω) (fun j => G i j ω) ≤
        A i * ∏ j, w i j (G i j ω)) :
    ∃ T : Finset Ω, T ⊆ H ∧
      setMass p H - δ * (Fintype.card ι * k + Fintype.card I) ≤ setMass p T ∧
      (∀ i a, fiberIn p T (fun ω => fun j => G i j ω) a ≤
        (A i / δ ^ k) * ∏ j, fiberIn p T (G i j) (a j)) ∧
      (∀ i j a, fiberIn p T (G i j) a = 0 ∨
        δ * w i j a ≤ fiberIn p T (G i j) a) ∧
      (∀ i a, fiberIn p T (F i) a = 0 ∨ δ * v i a ≤ fiberIn p T (F i) a) := by
  letI : ∀ a : (ι × Fin k) ⊕ I, DecidableEq (simultaneousTupleValue S V k a) := fun a =>
    match a with
    | .inl _ => inferInstanceAs (DecidableEq S)
    | .inr i => inferInstanceAs (DecidableEq (V i))
  let F' : ∀ a : (ι × Fin k) ⊕ I, Ω → simultaneousTupleValue S V k a
    | .inl (i, j) => G i j
    | .inr i => F i
  let w' : ∀ a : (ι × Fin k) ⊕ I, simultaneousTupleValue S V k a → ℝ
    | .inl (i, j) => w i j
    | .inr i => v i
  have hw' : ∀ a b, 0 ≤ w' a b := by
    intro a b
    rcases a with ⟨i, j⟩ | i
    · exact hw i j b
    · exact hv i b
  have hw1' : ∀ a (B : Finset (simultaneousTupleValue S V k a)), ∑ b ∈ B, w' a b ≤ 1 := by
    intro a B
    rcases a with ⟨i, j⟩ | i
    · exact hw1 i j B
    · exact hv1 i B
  obtain ⟨T, hTH, hfloor, hloss⟩ := exists_floor_restriction p hp F' w' hw' hw1' hδ.le H
  have hG (i : ι) (j : Fin k) := hfloor (.inl (i, j))
  have hF (i : I) := hfloor (.inr i)
  dsimp only [F', w', simultaneousTupleValue] at hG hF
  refine ⟨T, hTH, ?_, ?_, hG, hF⟩
  · have hcard : (Fintype.card ((ι × Fin k) ⊕ I) : ℝ) =
        Fintype.card ι * k + Fintype.card I := by
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Nat.cast_add, Nat.cast_mul]
    rw [hcard] at hloss
    linarith only [hloss]
  · intro i a
    exact tuple_product_of_floors hp U T (hTH.trans hHU) (G i) (w i) (hw i)
      (hA i) hδ (fun ω hω hpos => hcomp i ω (hTH hω) hpos) (hG i) a

/-- Normalizing the one final restriction preserves a tuple product,
with its exact retained-mass factor. -/
theorem finiteCoreNormalizedLaw_tuple_product {Ω S : Type*}
    [Fintype Ω] [DecidableEq S] {k : ℕ} (hk : 0 < k)
    (p : Ω → ℝ) (T : Finset Ω) (hM : 0 < setMass p T)
    (G : Fin k → Ω → S) {K : ℝ}
    (hprod : ∀ a, fiberIn p T (fun ω => fun j => G j ω) a ≤
      K * ∏ j, fiberIn p T (G j) (a j)) (a : Fin k → S) :
    fiberIn (finiteCoreNormalizedLaw p T) univ (fun ω => fun j => G j ω) a ≤
      (K * setMass p T ^ (k - 1)) *
        ∏ j, fiberIn (finiteCoreNormalizedLaw p T) univ (G j) (a j) := by
  simp_rw [finiteCoreNormalizedLaw_fiber, prod_div_distrib]
  simp only [prod_const, card_univ, Fintype.card_fin]
  have hpow : setMass p T ^ k = setMass p T ^ (k - 1) * setMass p T := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
  calc
    _ ≤ (K * ∏ j, fiberIn p T (G j) (a j)) / setMass p T :=
      div_le_div_of_nonneg_right (hprod a) hM.le
    _ = _ := by rw [hpow]; field_simp

/-- A final restriction of a probability introduces no further product
loss when it is normalized. -/
theorem finiteCoreNormalizedLaw_tuple_product_le {Ω S : Type*}
    [Fintype Ω] [DecidableEq S] {k : ℕ} (hk : 0 < k)
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (T : Finset Ω)
    (hM : 0 < setMass p T) (hM1 : setMass p T ≤ 1)
    (G : Fin k → Ω → S) {K : ℝ} (hK : 0 ≤ K)
    (hprod : ∀ a, fiberIn p T (fun ω => fun j => G j ω) a ≤
      K * ∏ j, fiberIn p T (G j) (a j)) (a : Fin k → S) :
    fiberIn (finiteCoreNormalizedLaw p T) univ (fun ω => fun j => G j ω) a ≤
      K * ∏ j, fiberIn (finiteCoreNormalizedLaw p T) univ (G j) (a j) := by
  have hK' : K * setMass p T ^ (k - 1) ≤ K := by
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (pow_le_one₀ hM.le hM1) hK
  exact (finiteCoreNormalizedLaw_tuple_product hk p T hM G hprod a).trans
    (mul_le_mul_of_nonneg_right hK' (prod_nonneg fun j _ =>
      fiberIn_nonneg (finiteCoreNormalizedLaw_nonneg p hp T hM) _ _ _))

end Submission.Lib.BR3OriginalMiddle
