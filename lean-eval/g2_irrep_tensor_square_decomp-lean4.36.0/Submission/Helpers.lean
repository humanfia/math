import ChallengeDeps
import Mathlib.Algebra.Lie.Sl2
import Mathlib.Algebra.Lie.Weights.IsSimple
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.RootSystem.GeckConstruction.Basis
import Mathlib.Tactic.LinearCombination

/-!
This file contains the finite `G₂` calculation used by the submitted witness.

Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
The adapted material identified below is released under the Apache 2.0 license as described in
TauCeti's `LICENSE`; its authors are the Tau Ceti contributors.

The ordering of the roots, coroots, and reflections follows
`TauCeti/LinearAlgebra/RootSystem/SimplyConnectedRootDatum/G2/Basic.lean` at commit
`6efdf55ff8a3cf3a99c5726c7fae5144180b1986`. All declarations below are reproved over `ℂ`
against the mathlib version pinned by this project.
-/

namespace Submission.Helpers

open Function Matrix Module Set Submodule

noncomputable section

/-- The integral root-coordinate table underlying the complex construction. -/
def g2RootZ : Fin 12 ↪ (Fin 2 → ℤ) where
  toFun := ![
    ![2, -1], ![-3, 2], ![-1, 1], ![1, 0], ![3, -1], ![0, 1],
    ![-2, 1], ![3, -2], ![1, -1], ![-1, 0], ![-3, 1], ![0, -1]]
  inj' := by decide

/-- The integral coroot-coordinate table underlying the complex construction. -/
def g2CorootZ : Fin 12 ↪ (Fin 2 → ℤ) where
  toFun := ![
    ![1, 0], ![0, 1], ![1, 3], ![2, 3], ![1, 1], ![1, 2],
    ![-1, 0], ![0, -1], ![-1, -3], ![-2, -3], ![-1, -1], ![-1, -2]]
  inj' := by decide

/-- The roots of `G₂`, in complex fundamental-weight coordinates. -/
def g2Root : Fin 12 ↪ (Fin 2 → ℂ) where
  toFun i j := (g2RootZ i j : ℂ)
  inj' := by
    intro i j hij
    apply g2RootZ.injective
    funext k
    exact Int.cast_injective (congrFun hij k)

/-- The coroots of `G₂`, in complex dual coordinates. -/
def g2Coroot : Fin 12 ↪ (Fin 2 → ℂ) where
  toFun i j := (g2CorootZ i j : ℂ)
  inj' := by
    intro i j hij
    apply g2CorootZ.injective
    funext k
    exact Int.cast_injective (congrFun hij k)

@[simp] lemma g2Root_apply (i : Fin 12) (j : Fin 2) :
    g2Root i j = (g2RootZ i j : ℂ) := rfl

@[simp] lemma g2Coroot_apply (i : Fin 12) (j : Fin 2) :
    g2Coroot i j = (g2CorootZ i j : ℂ) := rfl

lemma g2Root_three : g2Root 3 = ![1, 0] := by
  have hz : g2RootZ 3 = ![1, 0] := by decide
  ext k
  simp only [g2Root_apply, hz]
  fin_cases k <;> norm_num

lemma g2Root_five : g2Root 5 = ![0, 1] := by
  have hz : g2RootZ 5 = ![0, 1] := by decide
  ext k
  simp only [g2Root_apply, hz]
  fin_cases k <;> norm_num

lemma g2Coroot_zero : g2Coroot 0 = ![1, 0] := by
  have hz : g2CorootZ 0 = ![1, 0] := by decide
  ext k
  simp only [g2Coroot_apply, hz]
  fin_cases k <;> norm_num

lemma g2Coroot_one : g2Coroot 1 = ![0, 1] := by
  have hz : g2CorootZ 1 = ![0, 1] := by decide
  ext k
  simp only [g2Coroot_apply, hz]
  fin_cases k <;> norm_num

/-- The permutation table for the twelve root reflections. -/
def g2ReflectionIndex : Fin 12 → Fin 12 → Fin 12 := ![
  ![6, 4, 3, 2, 1, 5, 0, 10, 9, 8, 7, 11],
  ![2, 7, 0, 3, 5, 4, 8, 1, 6, 9, 11, 10],
  ![3, 11, 8, 0, 4, 7, 9, 5, 2, 6, 10, 1],
  ![8, 1, 6, 9, 11, 10, 2, 7, 0, 3, 5, 4],
  ![9, 5, 2, 6, 10, 1, 3, 11, 8, 0, 4, 7],
  ![0, 10, 9, 8, 7, 11, 6, 4, 3, 2, 1, 5],
  ![6, 4, 3, 2, 1, 5, 0, 10, 9, 8, 7, 11],
  ![2, 7, 0, 3, 5, 4, 8, 1, 6, 9, 11, 10],
  ![3, 11, 8, 0, 4, 7, 9, 5, 2, 6, 10, 1],
  ![8, 1, 6, 9, 11, 10, 2, 7, 0, 3, 5, 4],
  ![9, 5, 2, 6, 10, 1, 3, 11, 8, 0, 4, 7],
  ![0, 10, 9, 8, 7, 11, 6, 4, 3, 2, 1, 5]]

/-- Reflection in one tabulated root, as a permutation of all roots. -/
def g2ReflectionPerm (i : Fin 12) : Fin 12 ≃ Fin 12 :=
  Function.Involutive.toPerm (g2ReflectionIndex i)
    (fun j => by fin_cases i <;> fin_cases j <;> rfl)

@[simp] lemma g2ReflectionPerm_apply (i j : Fin 12) :
    g2ReflectionPerm i j = g2ReflectionIndex i j := rfl

lemma g2ReflectionIndex_rootZ (i j : Fin 12) :
    g2RootZ j - (g2RootZ j ⬝ᵥ g2CorootZ i) • g2RootZ i =
      g2RootZ (g2ReflectionIndex i j) := by
  decide +revert

lemma g2ReflectionIndex_corootZ (i j : Fin 12) :
    g2CorootZ j - (g2RootZ i ⬝ᵥ g2CorootZ j) • g2CorootZ i =
      g2CorootZ (g2ReflectionIndex i j) := by
  decide +revert

/-- The explicit complex root pairing of type `G₂`. -/
def g2RootPairing : RootPairing (Fin 12) ℂ (Fin 2 → ℂ) (Fin 2 → ℂ) where
  toLinearMap := (dotProductEquiv ℂ (Fin 2)).toLinearMap
  root := g2Root
  coroot := g2Coroot
  root_coroot_two := by
    intro i
    fin_cases i <;> norm_num [g2Root, g2RootZ, g2Coroot, g2CorootZ, dotProduct]
  reflectionPerm := g2ReflectionPerm
  reflectionPerm_root := by
    intro i j
    ext k
    have h := congrFun (g2ReflectionIndex_rootZ i j) k
    rw [show ((dotProductEquiv ℂ (Fin 2)).toLinearMap (g2Root j)) (g2Coroot i) =
      g2Root j ⬝ᵥ g2Coroot i by rfl]
    simp only [Pi.sub_apply, Pi.smul_apply, g2Root_apply, g2Coroot_apply,
      dotProduct, Fin.sum_univ_two, smul_eq_mul, g2ReflectionPerm_apply]
    simpa using congrArg (fun z : ℤ => (z : ℂ)) h
  reflectionPerm_coroot := by
    intro i j
    ext k
    have h := congrFun (g2ReflectionIndex_corootZ i j) k
    rw [show ((dotProductEquiv ℂ (Fin 2)).toLinearMap (g2Root i)) (g2Coroot j) =
      g2Root i ⬝ᵥ g2Coroot j by rfl]
    simp only [Pi.sub_apply, Pi.smul_apply, g2Root_apply, g2Coroot_apply,
      dotProduct, Fin.sum_univ_two, smul_eq_mul, g2ReflectionPerm_apply]
    simpa using congrArg (fun z : ℤ => (z : ℂ)) h

@[simp] lemma g2RootPairing_root (i : Fin 12) : g2RootPairing.root i = g2Root i := rfl

@[simp] lemma g2RootPairing_coroot (i : Fin 12) : g2RootPairing.coroot i = g2Coroot i := rfl

@[simp] lemma g2RootPairing_pairing (i j : Fin 12) :
    g2RootPairing.pairing i j = (g2RootZ i ⬝ᵥ g2CorootZ j : ℤ) := by
  rw [← g2RootPairing.root_coroot_eq_pairing]
  change ((dotProductEquiv ℂ (Fin 2)).toLinearMap (g2Root i)) (g2Coroot j) = _
  rw [show ((dotProductEquiv ℂ (Fin 2)).toLinearMap (g2Root i)) (g2Coroot j) =
    g2Root i ⬝ᵥ g2Coroot j by rfl]
  simp [dotProduct, Fin.sum_univ_two]

instance : g2RootPairing.IsCrystallographic where
  exists_value i j := ⟨g2RootZ i ⬝ᵥ g2CorootZ j, by simp⟩

instance : g2RootPairing.IsReduced := by
  constructor
  intro i j hdependent
  have hproduct :
      g2RootPairing.pairing i j * g2RootPairing.pairing j i = 4 := by
    simpa only [RootPairing.coxeterWeight] using
      (g2RootPairing.coxeterWeight_eq_four_iff_not_linearIndependent.mpr hdependent)
  have hproductZ :
      (g2RootZ i ⬝ᵥ g2CorootZ j) * (g2RootZ j ⬝ᵥ g2CorootZ i) = 4 := by
    simp only [g2RootPairing_pairing] at hproduct
    norm_cast at hproduct
  have htable : ∀ i j : Fin 12,
      (g2RootZ i ⬝ᵥ g2CorootZ j) * (g2RootZ j ⬝ᵥ g2CorootZ i) = 4 →
        g2RootZ i = g2RootZ j ∨ g2RootZ i = -g2RootZ j := by
    decide
  rcases htable i j hproductZ with hij | hij
  · left
    ext k
    simp only [g2RootPairing_root, g2Root_apply]
    exact congrArg (fun z : ℤ => (z : ℂ)) (congrFun hij k)
  · right
    ext k
    simp only [g2RootPairing_root, Pi.neg_apply, g2Root_apply]
    simpa using congrArg (fun z : ℤ => (z : ℂ)) (congrFun hij k)

lemma span_range_g2Root_eq_top : span ℂ (range g2Root) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have h3 : g2Root 3 ∈ span ℂ (range g2Root) := subset_span ⟨3, rfl⟩
  have h5 : g2Root 5 ∈ span ℂ (range g2Root) := subset_span ⟨5, rfl⟩
  rw [show x = x 0 • g2Root 3 + x 1 • g2Root 5 by
    ext k
    fin_cases k <;> simp [g2Root_three, g2Root_five]]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ h3) (Submodule.smul_mem _ _ h5)

lemma span_range_g2Coroot_eq_top : span ℂ (range g2Coroot) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have h0 : g2Coroot 0 ∈ span ℂ (range g2Coroot) := subset_span ⟨0, rfl⟩
  have h1 : g2Coroot 1 ∈ span ℂ (range g2Coroot) := subset_span ⟨1, rfl⟩
  rw [show x = x 0 • g2Coroot 0 + x 1 • g2Coroot 1 by
    ext k
    fin_cases k <;> simp [g2Coroot_zero, g2Coroot_one]]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ h0) (Submodule.smul_mem _ _ h1)

instance : g2RootPairing.IsRootSystem where
  span_root_eq_top := by
    change span ℂ (range g2Root) = ⊤
    exact span_range_g2Root_eq_top
  span_coroot_eq_top := by
    change span ℂ (range g2Coroot) = ⊤
    exact span_range_g2Coroot_eq_top

private lemma mem_or_neg_mem_of_table (f : Fin 12 → (Fin 2 → ℂ))
    (t : Fin 12 → Bool × ℕ × ℕ)
    (ht : ∀ i, (t i).2.1 • f 0 + (t i).2.2 • f 1 = cond (t i).1 (f i) (-f i))
    (i : Fin 12) :
    f i ∈ AddSubmonoid.closure (f '' (↑({0, 1} : Finset (Fin 12)) : Set (Fin 12))) ∨
      -f i ∈ AddSubmonoid.closure (f '' (↑({0, 1} : Finset (Fin 12)) : Set (Fin 12))) := by
  set C := AddSubmonoid.closure (f '' (↑({0, 1} : Finset (Fin 12)) : Set (Fin 12)))
  have h0 : f 0 ∈ C := AddSubmonoid.subset_closure ⟨0, by simp, rfl⟩
  have h1 : f 1 ∈ C := AddSubmonoid.subset_closure ⟨1, by simp, rfl⟩
  have comb : (t i).2.1 • f 0 + (t i).2.2 • f 1 ∈ C :=
    C.add_mem (C.nsmul_mem h0 _) (C.nsmul_mem h1 _)
  rw [ht i] at comb
  cases hs : (t i).1 <;> rw [hs] at comb
  · exact Or.inr comb
  · exact Or.inl comb

private def g2RootTable : Fin 12 → Bool × ℕ × ℕ := ![
  (true, 1, 0), (true, 0, 1), (true, 1, 1), (true, 2, 1),
  (true, 3, 1), (true, 3, 2), (false, 1, 0), (false, 0, 1),
  (false, 1, 1), (false, 2, 1), (false, 3, 1), (false, 3, 2)]

private def g2CorootTable : Fin 12 → Bool × ℕ × ℕ := ![
  (true, 1, 0), (true, 0, 1), (true, 1, 3), (true, 2, 3),
  (true, 1, 1), (true, 1, 2), (false, 1, 0), (false, 0, 1),
  (false, 1, 3), (false, 2, 3), (false, 1, 1), (false, 1, 2)]

private lemma g2Root_mem_or_neg_mem (i : Fin 12) :
    g2Root i ∈ AddSubmonoid.closure
        (g2Root '' (↑({0, 1} : Finset (Fin 12)) : Set (Fin 12))) ∨
      -g2Root i ∈ AddSubmonoid.closure
        (g2Root '' (↑({0, 1} : Finset (Fin 12)) : Set (Fin 12))) := by
  apply mem_or_neg_mem_of_table g2Root g2RootTable
  intro j
  fin_cases j <;> ext k <;> fin_cases k <;>
    norm_num [g2RootTable, g2Root, g2RootZ]

private lemma g2Coroot_mem_or_neg_mem (i : Fin 12) :
    g2Coroot i ∈ AddSubmonoid.closure
        (g2Coroot '' (↑({0, 1} : Finset (Fin 12)) : Set (Fin 12))) ∨
      -g2Coroot i ∈ AddSubmonoid.closure
        (g2Coroot '' (↑({0, 1} : Finset (Fin 12)) : Set (Fin 12))) := by
  apply mem_or_neg_mem_of_table g2Coroot g2CorootTable
  intro j
  fin_cases j <;> ext k <;> fin_cases k <;>
    norm_num [g2CorootTable, g2Coroot, g2CorootZ]

/-- The two tabulated simple roots form the pinned base. -/
def g2Base : g2RootPairing.Base where
  support := {0, 1}
  linearIndepOn_root := by
    rw [Finset.coe_insert, Finset.coe_singleton]
    refine (LinearIndepOn.pair_iff g2RootPairing.root (by decide : (0 : Fin 12) ≠ 1)).2 ?_
    intro c d h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp [g2Root, g2RootZ] at h0 h1
    constructor
    · linear_combination 2 * h0 + 3 * h1
    · linear_combination h0 + 2 * h1
  linearIndepOn_coroot := by
    rw [Finset.coe_insert, Finset.coe_singleton]
    refine (LinearIndepOn.pair_iff g2RootPairing.coroot (by decide : (0 : Fin 12) ≠ 1)).2 ?_
    intro c d h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simpa [g2Coroot, g2CorootZ] using And.intro h0 h1
  root_mem_or_neg_mem := by
    change ∀ i, g2Root i ∈ AddSubmonoid.closure (g2Root '' (↑({0, 1} : Finset (Fin 12)))) ∨
      -g2Root i ∈ AddSubmonoid.closure (g2Root '' (↑({0, 1} : Finset (Fin 12))))
    exact g2Root_mem_or_neg_mem
  coroot_mem_or_neg_mem := by
    change ∀ i, g2Coroot i ∈ AddSubmonoid.closure (g2Coroot '' (↑({0, 1} : Finset (Fin 12)))) ∨
      -g2Coroot i ∈ AddSubmonoid.closure (g2Coroot '' (↑({0, 1} : Finset (Fin 12))))
    exact g2Coroot_mem_or_neg_mem

lemma span_simple_g2Root_eq_top : span ℂ {g2Root 0, g2Root 1} = ⊤ := by
  let W := span ℂ {g2Root 0, g2Root 1}
  have h0 : g2Root 0 ∈ W := subset_span (by simp)
  have h1 : g2Root 1 ∈ W := subset_span (by simp)
  rw [eq_top_iff]
  intro x _
  let a := 2 * x 0 + 3 * x 1
  let b := x 0 + 2 * x 1
  rw [show x = a • g2Root 0 + b • g2Root 1 by
    ext k
    fin_cases k <;> simp [a, b, g2Root, g2RootZ] <;> ring]
  exact W.add_mem (W.smul_mem a h0) (W.smul_mem b h1)

lemma g2Coroot'_zero_apply (x : Fin 2 → ℂ) : g2RootPairing.coroot' 0 x = x 0 := by
  change ((dotProductEquiv ℂ (Fin 2)).toLinearMap.flip (g2Coroot 0)) x = x 0
  rw [show ((dotProductEquiv ℂ (Fin 2)).toLinearMap.flip (g2Coroot 0)) x =
    x ⬝ᵥ g2Coroot 0 by rfl, g2Coroot_zero]
  simp [dotProduct, Fin.sum_univ_two]

lemma g2Coroot'_one_apply (x : Fin 2 → ℂ) : g2RootPairing.coroot' 1 x = x 1 := by
  change ((dotProductEquiv ℂ (Fin 2)).toLinearMap.flip (g2Coroot 1)) x = x 1
  rw [show ((dotProductEquiv ℂ (Fin 2)).toLinearMap.flip (g2Coroot 1)) x =
    x ⬝ᵥ g2Coroot 1 by rfl, g2Coroot_one]
  simp [dotProduct, Fin.sum_univ_two]

private lemma root_mem_of_pairing_ne_zero {q : Submodule ℂ (Fin 2 → ℂ)} {u v : Fin 12}
    (hinvv : q ∈ Module.End.invtSubmodule (g2RootPairing.reflection v))
    (hpair : g2RootPairing.pairing u v ≠ 0) (hu : g2RootPairing.root u ∈ q) :
    g2RootPairing.root v ∈ q := by
  have hrefl : g2RootPairing.reflection v (g2RootPairing.root u) ∈ q :=
    (Module.End.mem_invtSubmodule _).mp hinvv hu
  have hsmul : g2RootPairing.pairing u v • g2RootPairing.root v ∈ q := by
    simpa only [g2RootPairing.reflection_apply_root, sub_sub_cancel] using q.sub_mem hu hrefl
  exact (q.smul_mem_iff hpair).mp hsmul

instance : g2RootPairing.IsIrreducible := by
  apply RootPairing.IsIrreducible.mk' g2RootPairing
  intro q hinv hq
  have hsimple : g2RootPairing.root 0 ∈ q ∨ g2RootPairing.root 1 ∈ q := by
    by_cases h0 : g2RootPairing.root 0 ∈ q
    · exact Or.inl h0
    by_cases h1 : g2RootPairing.root 1 ∈ q
    · exact Or.inr h1
    exfalso
    apply hq
    apply eq_bot_iff.mpr
    intro x hx
    have hle0 : q ≤ LinearMap.ker (g2RootPairing.coroot' 0) :=
      (Submodule.mem_invtSubmodule_reflection_iff
        (g2RootPairing.flip.root_coroot_two 0)
        (Submodule.disjoint_span_singleton_of_notMem h0)).mp (hinv 0)
    have hle1 : q ≤ LinearMap.ker (g2RootPairing.coroot' 1) :=
      (Submodule.mem_invtSubmodule_reflection_iff
        (g2RootPairing.flip.root_coroot_two 1)
        (Submodule.disjoint_span_singleton_of_notMem h1)).mp (hinv 1)
    have hx0 : g2RootPairing.coroot' 0 x = 0 := LinearMap.mem_ker.mp (hle0 hx)
    have hx1 : g2RootPairing.coroot' 1 x = 0 := LinearMap.mem_ker.mp (hle1 hx)
    funext k
    fin_cases k
    · change x 0 = 0
      simpa only [g2Coroot'_zero_apply] using hx0
    · change x 1 = 0
      simpa only [g2Coroot'_one_apply] using hx1
  have hpair01 : g2RootPairing.pairing 0 1 ≠ 0 := by
    norm_num [g2RootPairing_pairing, g2RootZ, g2CorootZ, dotProduct]
  have hpair10 : g2RootPairing.pairing 1 0 ≠ 0 := by
    norm_num [g2RootPairing_pairing, g2RootZ, g2CorootZ, dotProduct]
  obtain ⟨h0, h1⟩ : g2RootPairing.root 0 ∈ q ∧ g2RootPairing.root 1 ∈ q := by
    rcases hsimple with h0 | h1
    · exact ⟨h0, root_mem_of_pairing_ne_zero (hinv 1) hpair01 h0⟩
    · exact ⟨root_mem_of_pairing_ne_zero (hinv 0) hpair10 h1, h1⟩
  apply top_unique
  rw [← span_simple_g2Root_eq_top]
  apply span_le.mpr
  intro x hx
  rcases hx with (rfl | rfl)
  · exact h0
  · exact h1

private lemma weightEquiv_reflection
    {ι ι' K M N M' N' : Type*} [Field K]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    [AddCommGroup M'] [Module K M'] [AddCommGroup N'] [Module K N']
    {P : RootPairing ι K M N} {Q : RootPairing ι' K M' N'}
    (e : P.Equiv Q) (i : ι) (x : M) :
    e.weightEquiv (P.reflection i x) =
      Q.reflection (e.indexEquiv i) (e.weightEquiv x) := by
  have htranspose := RootPairing.Hom.weight_coweight_transpose_apply P Q
    (Q.coroot (e.indexEquiv i)) e.toHom
  have hscalar : P.coroot' i x =
      Q.coroot' (e.indexEquiv i) (e.toHom.weightMap x) := by
    have hx := DFunLike.congr_fun htranspose x
    have hc : e.toHom.coweightMap (Q.coroot (e.indexEquiv i)) = P.coroot i := by
      simpa using RootPairing.Hom.coroot_coweightMap_apply P Q (e.indexEquiv i) e.toHom
    rw [hc] at hx
    simpa [RootPairing.Equiv.weightEquiv_apply] using hx.symm
  simp only [P.reflection_apply, Q.reflection_apply, map_sub, map_smul,
    RootPairing.Equiv.weightEquiv_apply]
  rw [hscalar, RootPairing.Hom.root_weightMap_apply]

private theorem isIrreducible_of_equiv
    {ι ι' K M N M' N' : Type*} [Field K]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    [AddCommGroup M'] [Module K M'] [AddCommGroup N'] [Module K N']
    {P : RootPairing ι K M N} {Q : RootPairing ι' K M' N'} [P.IsIrreducible]
    (e : P.Equiv Q) : Q.IsIrreducible := by
  let _ : Nontrivial M := RootPairing.IsIrreducible.nontrivial P
  let _ : Nontrivial M' := e.weightEquiv.symm.toEquiv.nontrivial
  apply RootPairing.IsIrreducible.mk' Q
  intro q hinv hq
  let q' : Submodule K M := q.comap e.weightEquiv.toLinearMap
  have hinv' : ∀ i, q' ∈ Module.End.invtSubmodule (P.reflection i) := by
    intro i
    apply (Module.End.mem_invtSubmodule _).mpr
    intro x hx
    change e.weightEquiv (P.reflection i x) ∈ q
    rw [weightEquiv_reflection]
    apply (Module.End.mem_invtSubmodule _).mp (hinv (e.indexEquiv i))
    exact hx
  have hq' : q' ≠ ⊥ := by
    intro hbot
    apply hq
    apply eq_bot_iff.mpr
    intro y hy
    obtain ⟨x, rfl⟩ := e.bijective_weightMap.2 y
    have hx : x ∈ q' := hy
    rw [hbot] at hx
    simp only [Submodule.mem_bot] at hx
    simp [hx]
  have htop : q' = ⊤ :=
    RootPairing.IsIrreducible.eq_top_of_invtSubmodule_reflection q' hinv' hq'
  apply top_unique
  intro y _
  obtain ⟨x, rfl⟩ := e.bijective_weightMap.2 y
  have hx : x ∈ q' := by rw [htop]; simp
  exact hx

/-- The concrete complex Lie algebra supplied by Geck's construction for the pinned base. -/
abbrev ConcreteG2 := RootPairing.GeckConstruction.lieAlgebra g2Base

/-- Its pinned Lie-algebra basis data. -/
noncomputable def concreteG2Basis :
    LieAlgebra.Basis g2Base.support (RootPairing.GeckConstruction.cartanSubalgebra' g2Base) :=
  RootPairing.GeckConstruction.basis g2Base

theorem concreteG2_isSimple : LieAlgebra.IsSimple ℂ ConcreteG2 := by
  let H := RootPairing.GeckConstruction.cartanSubalgebra' g2Base
  have hroot : (LieAlgebra.IsKilling.rootSystem H).IsIrreducible :=
    isIrreducible_of_equiv (RootPairing.GeckConstruction.equivRootSystem g2Base)
  exact (LieAlgebra.IsKilling.isSimple_iff_isIrreducible (H := H)).mp hroot

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under the Apache 2.0 license as described in TauCeti's `LICENSE`.
Authors: The Tau Ceti contributors.

The following dimension bridge is adapted from
`TauCeti/Algebra/Lie/Weights/Dimension.lean` and
`TauCeti/LinearAlgebra/Dimension/DirectSum.lean` at commit
`6efdf55ff8a3cf3a99c5726c7fae5144180b1986`.
-/

open scoped DirectSum

private theorem finrank_eq_sum_finrank_of_isInternal
    {K M ι : Type*} [DivisionRing K] [AddCommGroup M] [Module K M]
    [Fintype ι] [DecidableEq ι] {V : ι → Submodule K M}
    [∀ i, Module.Finite K (V i)] (hint : DirectSum.IsInternal V) :
    Module.finrank K M = ∑ i, Module.finrank K (V i) := by
  rw [← (LinearEquiv.ofBijective (DirectSum.coeLinearMap V) hint).finrank_eq,
    Module.finrank_directSum]

private theorem isInternal_rootSpace
    {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
    (H : LieSubalgebra K L) [LieRing.IsNilpotent H]
    [LieModule.IsTriangularizable K H L] [DecidableEq (LieModule.Weight K H L)] :
    DirectSum.IsInternal fun α : LieModule.Weight K H L ↦
      (LieAlgebra.rootSpace H (α : H → K)).toSubmodule := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
  · rw [LieSubmodule.iSupIndep_toSubmodule]
    exact LieModule.iSupIndep_genWeightSpace' K H L
  · rw [← LieSubmodule.iSup_toSubmodule, LieModule.iSup_genWeightSpace_eq_top' K H L]
    simp

@[simp] private theorem finrank_lieSubmodule_toSubmodule
    {R L M : Type*} [CommRing R] [LieRing L]
    [AddCommGroup M] [Module R M] [LieRingModule L M] (N : LieSubmodule R L M) :
    Module.finrank R N.toSubmodule = Module.finrank R N := rfl

@[simp] private theorem finrank_lieSubalgebra_toLieSubmodule
    {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (H : LieSubalgebra R L) : Module.finrank R H.toLieSubmodule = Module.finrank R H := rfl

private theorem finrank_rootSpace_zero_eq_finrank_cartan
    {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [IsNoetherian R L]
    (H : LieSubalgebra R L) [H.IsCartanSubalgebra] :
    Module.finrank R (LieAlgebra.rootSpace H (0 : H → R)) = Module.finrank R H := by
  rw [LieAlgebra.rootSpace_zero_eq R L H, finrank_lieSubalgebra_toLieSubmodule]

private theorem finrank_eq_finrank_cartan_add_card_root
    {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
    [LieAlgebra.IsKilling K L] [FiniteDimensional K L]
    (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
    [LieModule.IsTriangularizable K H L] :
    Module.finrank K L = Module.finrank K H + H.root.card := by
  classical
  have hroot :
      ∑ α ∈ H.root, Module.finrank K (LieAlgebra.rootSpace H (α : H → K)) = H.root.card := by
    rw [Finset.sum_congr rfl fun α hα ↦
      LieAlgebra.IsKilling.finrank_rootSpace_eq_one α
        (H.isNonZero_coe_root ⟨α, hα⟩), Finset.sum_const, smul_eq_mul, mul_one]
  have hcompl :
      ∑ α ∈ H.rootᶜ, Module.finrank K (LieAlgebra.rootSpace H (α : H → K)) =
        Module.finrank K H := by
    have hmem : ∀ α : LieModule.Weight K H L, α ∈ H.rootᶜ ↔ (α : H → K) = 0 :=
      fun α ↦ by simp
    by_cases hzero : LieAlgebra.rootSpace H (0 : H → K) = ⊥
    · have hH : Module.finrank K H = 0 := by
        rw [← finrank_rootSpace_zero_eq_finrank_cartan H,
          ← finrank_lieSubmodule_toSubmodule, hzero, LieSubmodule.bot_toSubmodule]
        simp
      have hempty : (H.rootᶜ : Finset (LieModule.Weight K H L)) = ∅ := by
        refine Finset.eq_empty_of_forall_notMem fun α hα ↦
          LieModule.Weight.genWeightSpace_ne_bot L α ?_
        rw [(hmem α).mp hα]
        exact hzero
      rw [hempty, Finset.sum_empty, hH]
    · have hsingle : (H.rootᶜ : Finset (LieModule.Weight K H L)) = {⟨0, hzero⟩} := by
        ext α
        rw [hmem α, Finset.mem_singleton, ← LieModule.Weight.ext_iff']
        simp
      rw [hsingle, Finset.sum_singleton]
      exact finrank_rootSpace_zero_eq_finrank_cartan H
  rw [finrank_eq_sum_finrank_of_isInternal (isInternal_rootSpace H)]
  simp only [finrank_lieSubmodule_toSubmodule]
  rw [← Finset.sum_compl_add_sum H.root fun α : LieModule.Weight K H L ↦
      Module.finrank K (LieAlgebra.rootSpace H (α : H → K)), hcompl, hroot]

theorem concreteG2_finrank : Module.finrank ℂ ConcreteG2 = 14 := by
  let H := RootPairing.GeckConstruction.cartanSubalgebra' g2Base
  let e := RootPairing.GeckConstruction.equivRootSystem g2Base
  have hdim := finrank_eq_finrank_cartan_add_card_root H
  have hH : Module.finrank ℂ H = 2 := by
    rw [e.coweightEquiv.finrank_eq]
    simp
  have hroot : H.root.card = 12 := by
    calc
      H.root.card = Fintype.card H.root := (Fintype.card_coe H.root).symm
      _ = 12 := (Fintype.card_congr e.indexEquiv).symm
  calc
    Module.finrank ℂ ConcreteG2 = Module.finrank ℂ H + H.root.card := hdim
    _ = 14 := by rw [hH, hroot]

@[simp] lemma g2Base_support : g2Base.support = {0, 1} := rfl

private lemma g2Base_support_value (i : g2Base.support) :
    (i : Fin 12) = 0 ∨ (i : Fin 12) = 1 := by
  simpa only [g2Base_support, Finset.mem_insert, Finset.mem_singleton] using i.property

/-- The pinned base support, ordered short root first, is `Fin 2`. -/
def simpleIndexEquiv : Fin 2 ≃ g2Base.support :=
  { toFun := fun i ↦ ⟨Fin.castLE (by omega) i, by fin_cases i <;> decide⟩
    invFun := fun i ↦ ⟨i, by
      rcases g2Base_support_value i with hi | hi <;> omega⟩
    left_inv := by
      intro i
      apply Fin.ext
      simp
    right_inv := by
      intro i
      apply Subtype.ext
      apply Fin.ext
      simp }

@[simp] lemma coe_simpleIndexEquiv (i : Fin 2) :
    (simpleIndexEquiv i : Fin 12) = Fin.castLE (by omega) i := rfl

lemma concreteG2Basis_A_transpose (i j : Fin 2) :
    concreteG2Basis.A (simpleIndexEquiv j) (simpleIndexEquiv i) = CartanMatrix.G₂ i j := by
  change g2Base.cartanMatrix (simpleIndexEquiv j) (simpleIndexEquiv i) = CartanMatrix.G₂ i j
  apply (Int.cast_injective : Function.Injective (fun z : ℤ => (z : ℂ)))
  change algebraMap ℤ ℂ
      (g2RootPairing.pairingIn ℤ (simpleIndexEquiv j) (simpleIndexEquiv i)) = _
  rw [g2RootPairing.algebraMap_pairingIn]
  simp only [g2RootPairing_pairing]
  have htable : ∀ i j : Fin 2,
      g2RootZ (Fin.castLE (by omega) j) ⬝ᵥ g2CorootZ (Fin.castLE (by omega) i) =
        CartanMatrix.G₂ i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> decide
  exact_mod_cast htable i j

/-- The two pinned Cartan generators. -/
noncomputable def pinnedH (i : Fin 2) : ConcreteG2 :=
  concreteG2Basis.h (simpleIndexEquiv i)

/-- The two pinned positive Chevalley generators. -/
noncomputable def pinnedE (i : Fin 2) : ConcreteG2 :=
  concreteG2Basis.e (simpleIndexEquiv i)

/-- The two pinned negative Chevalley generators. -/
noncomputable def pinnedF (i : Fin 2) : ConcreteG2 :=
  concreteG2Basis.f (simpleIndexEquiv i)

theorem linearIndependent_pinnedH : LinearIndependent ℂ pinnedH := by
  exact concreteG2Basis.linInd.comp simpleIndexEquiv simpleIndexEquiv.injective

theorem lieSpan_pinnedE_union_pinnedF :
    LieSubalgebra.lieSpan ℂ ConcreteG2 (range pinnedE ∪ range pinnedF) = ⊤ := by
  have he : range pinnedE = range concreteG2Basis.e := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨simpleIndexEquiv i, rfl⟩
    · rintro ⟨i, rfl⟩
      obtain ⟨j, rfl⟩ := simpleIndexEquiv.surjective i
      exact ⟨j, rfl⟩
  have hf : range pinnedF = range concreteG2Basis.f := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨simpleIndexEquiv i, rfl⟩
    · rintro ⟨i, rfl⟩
      obtain ⟨j, rfl⟩ := simpleIndexEquiv.surjective i
      exact ⟨j, rfl⟩
  rw [he, hf]
  exact concreteG2Basis.span_ef

theorem lie_pinnedH_pinnedH (i j : Fin 2) : ⁅pinnedH i, pinnedH j⁆ = 0 :=
  concreteG2Basis.lie_h_h (simpleIndexEquiv i) (simpleIndexEquiv j)

theorem lie_pinnedH_pinnedE (i j : Fin 2) :
    ⁅pinnedH i, pinnedE j⁆ = (CartanMatrix.G₂ i j) • pinnedE j := by
  simpa only [pinnedH, pinnedE, concreteG2Basis_A_transpose] using
    concreteG2Basis.lie_h_e (simpleIndexEquiv j) (simpleIndexEquiv i)

theorem lie_pinnedH_pinnedF (i j : Fin 2) :
    ⁅pinnedH i, pinnedF j⁆ = (-(CartanMatrix.G₂ i j)) • pinnedF j := by
  simpa only [pinnedH, pinnedF, concreteG2Basis_A_transpose, neg_smul] using
    concreteG2Basis.lie_h_f (simpleIndexEquiv j) (simpleIndexEquiv i)

theorem lie_pinnedE_pinnedF_self (i : Fin 2) : ⁅pinnedE i, pinnedF i⁆ = pinnedH i := by
  exact (concreteG2Basis.sl2 (simpleIndexEquiv i)).lie_e_f

theorem lie_pinnedE_pinnedF_of_ne (i j : Fin 2) (hij : i ≠ j) :
    ⁅pinnedE i, pinnedF j⁆ = 0 := by
  exact concreteG2Basis.lie_e_f_ne (simpleIndexEquiv i) (simpleIndexEquiv j)
    (fun h ↦ hij (simpleIndexEquiv.injective h))

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under the Apache 2.0 license as described in TauCeti's `LICENSE`.
Authors: The Tau Ceti contributors.

The following three private `sl₂` helpers are adapted, respectively, from
`TauCeti/Algebra/Lie/Sl2/WeightString.lean` lines 96–103, 211–218, and 229–244 at commit
`6efdf55ff8a3cf3a99c5726c7fae5144180b1986`.
-/

private theorem hasPrimitiveVectorWith_symm
    {K L M : Type*} [CommRing K] [LieRing L]
    [AddCommGroup M] [Module K M] [LieRingModule L M]
    {h e f : L} {m : M} {a : K}
    (ht : IsSl2Triple h e f) (hm : m ≠ 0)
    (hhm : ⁅h, m⁆ = a • m) (hfm : ⁅f, m⁆ = 0) :
    ht.symm.HasPrimitiveVectorWith (M := M) m (-a) where
  ne_zero := hm
  lie_h := by rw [neg_lie, hhm, neg_smul]
  lie_e := hfm

private theorem pow_toEnd_f_toNat_add_one_eq_zero
    {K L M : Type*} [CommRing K] [IsDomain K] [CharZero K]
    [LieRing L] [LieAlgebra K L]
    [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    [IsTorsionFree K M] [IsNoetherian K M]
    {h e f : L} {t : IsSl2Triple h e f} {m : M} {n : ℤ}
    (P : t.HasPrimitiveVectorWith (M := M) m ((n : ℤ) : K)) :
    ((LieModule.toEnd K L M f) ^ (n.toNat + 1)) m = 0 := by
  obtain ⟨k, hk⟩ := P.exists_nat
  have hnk : n = (k : ℤ) := by exact_mod_cast hk
  have htn : n.toNat = k := by omega
  rw [htn]
  exact P.pow_toEnd_f_eq_zero_of_eq_nat hk

private theorem ad_pow_lie_eq_zero_of_isSl2Triple
    {K L : Type*} [CommRing K] [IsDomain K] [CharZero K]
    [LieRing L] [LieAlgebra K L] [Module.IsTorsionFree K L] [IsNoetherian K L]
    {h e f m : L} {a : ℤ}
    (ht : IsSl2Triple h e f)
    (hhm : ⁅h, m⁆ = ((a : ℤ) : K) • m) (hfm : ⁅f, m⁆ = 0) :
    ((LieAlgebra.ad K L e) ^ (-a).toNat) ⁅e, m⁆ = 0 := by
  by_cases hm : m = 0
  · subst m
    simp
  · have P : ht.symm.HasPrimitiveVectorWith (M := L) m (((-a : ℤ) : K)) := by
      simpa only [Int.cast_neg] using hasPrimitiveVectorWith_symm ht hm hhm hfm
    have hzero := pow_toEnd_f_toNat_add_one_eq_zero P
    rw [pow_succ, Module.End.mul_apply, LieModule.toEnd_apply_apply] at hzero
    exact hzero

theorem ad_pow_lie_pinnedE_pinnedE (i j : Fin 2) :
    (LieAlgebra.ad ℂ ConcreteG2 (pinnedE i) ^ (-CartanMatrix.G₂ i j).toNat)
      ⁅pinnedE i, pinnedE j⁆ = 0 := by
  by_cases hij : i = j
  · subst j
    have hdiag : (-CartanMatrix.G₂ i i).toNat = 0 := by fin_cases i <;> decide
    rw [hdiag, pow_zero, Module.End.one_apply, lie_self]
  · refine ad_pow_lie_eq_zero_of_isSl2Triple (K := ℂ)
      (concreteG2Basis.sl2 (simpleIndexEquiv i)) ?_ ?_
    · change ⁅pinnedH i, pinnedE j⁆ =
        ((CartanMatrix.G₂ i j : ℤ) : ℂ) • pinnedE j
      simpa only [Int.cast_smul_eq_zsmul] using lie_pinnedH_pinnedE i j
    · change ⁅pinnedF i, pinnedE j⁆ = 0
      rw [← lie_skew, lie_pinnedE_pinnedF_of_ne j i (Ne.symm hij), neg_zero]

theorem ad_pow_lie_pinnedF_pinnedF (i j : Fin 2) :
    (LieAlgebra.ad ℂ ConcreteG2 (pinnedF i) ^ (-CartanMatrix.G₂ i j).toNat)
      ⁅pinnedF i, pinnedF j⁆ = 0 := by
  by_cases hij : i = j
  · subst j
    have hdiag : (-CartanMatrix.G₂ i i).toNat = 0 := by fin_cases i <;> decide
    rw [hdiag, pow_zero, Module.End.one_apply, lie_self]
  · refine ad_pow_lie_eq_zero_of_isSl2Triple (K := ℂ)
      (concreteG2Basis.sl2 (simpleIndexEquiv i)).symm (a := CartanMatrix.G₂ i j) ?_ ?_
    · change ⁅-pinnedH i, pinnedF j⁆ =
        ((CartanMatrix.G₂ i j : ℤ) : ℂ) • pinnedF j
      rw [neg_lie, lie_pinnedH_pinnedF]
      simp only [neg_smul, neg_neg, Int.cast_smul_eq_zsmul]
    · change ⁅pinnedE i, pinnedF j⁆ = 0
      exact lie_pinnedE_pinnedF_of_ne i j hij

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under the Apache 2.0 license as described in TauCeti's `LICENSE`.
Authors: The Tau Ceti contributors.

The remaining quotient construction adapts `map_ad_pow` from
`TauCeti/Algebra/Lie/Basic.lean`, the quotient lift from
`TauCeti/Algebra/Lie/Quotient.lean`, and the Serre relation/kernel and surjectivity argument from
`TauCeti/Algebra/Lie/Presentation/Serre.lean`, all at commit
`6efdf55ff8a3cf3a99c5726c7fae5144180b1986`.
-/

@[simp] private theorem map_ad_pow
    {R L L' : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    [LieRing L'] [LieAlgebra R L'] (f : L →ₗ⁅R⁆ L') (x : L) (n : ℕ) (y : L) :
    f ((LieAlgebra.ad R L x ^ n) y) =
      (LieAlgebra.ad R L' (f x) ^ n) (f y) := by
  induction n generalizing y with
  | zero => simp
  | succ n ih =>
    simp only [pow_succ, Module.End.mul_apply, LieAlgebra.ad_apply] at ih ⊢
    rw [ih, f.map_lie]

private def lieIdealLiftQ
    {R L L' : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    [LieRing L'] [LieAlgebra R L'] (I : LieIdeal R L)
    (f : L →ₗ⁅R⁆ L') (h : I ≤ f.ker) : L ⧸ I →ₗ⁅R⁆ L' where
  __ := I.toSubmodule.liftQ f.toLinearMap h
  map_lie' {x y} := by
    induction x using Quotient.inductionOn' with | _ x
    induction y using Quotient.inductionOn' with | _ y
    exact f.map_lie x y

private def g2SerreGeneratorMap : CartanMatrix.Generators (Fin 2) → ConcreteG2
  | .H i => pinnedH i
  | .E i => pinnedE i
  | .F i => pinnedF i

private noncomputable def g2FreeLift :
    FreeLieAlgebra ℂ (CartanMatrix.Generators (Fin 2)) →ₗ⁅ℂ⁆ ConcreteG2 :=
  FreeLieAlgebra.lift ℂ g2SerreGeneratorMap

private theorem g2Relations_le_ker :
    CartanMatrix.Relations.toIdeal ℂ CartanMatrix.G₂ ≤ g2FreeLift.ker := by
  refine LieSubmodule.lieSpan_le.mpr ?_
  simp only [CartanMatrix.Relations.toSet, Set.union_subset_iff, Set.range_subset_iff,
    SetLike.mem_coe, LieHom.mem_ker, Prod.forall]
  and_intros
  · intro i j
    change g2FreeLift
      ⁅FreeLieAlgebra.of ℂ (CartanMatrix.Generators.H i),
        FreeLieAlgebra.of ℂ (CartanMatrix.Generators.H j)⁆ = 0
    rw [LieHom.map_lie, g2FreeLift, FreeLieAlgebra.lift_of_apply,
      FreeLieAlgebra.lift_of_apply]
    exact lie_pinnedH_pinnedH i j
  · intro i j
    rcases eq_or_ne i j with rfl | hij
    · simp only [CartanMatrix.Relations.EF, Function.uncurry, Function.comp_apply, if_pos]
      rw [map_sub, LieHom.map_lie, g2FreeLift, FreeLieAlgebra.lift_of_apply,
        FreeLieAlgebra.lift_of_apply, FreeLieAlgebra.lift_of_apply, sub_eq_zero]
      exact lie_pinnedE_pinnedF_self i
    · simp only [CartanMatrix.Relations.EF, Function.uncurry, Function.comp_apply, if_neg hij]
      rw [LieHom.map_lie, g2FreeLift, FreeLieAlgebra.lift_of_apply,
        FreeLieAlgebra.lift_of_apply]
      exact lie_pinnedE_pinnedF_of_ne i j hij
  · intro i j
    simp only [CartanMatrix.Relations.HE, Function.uncurry, Function.comp_apply]
    rw [map_sub, LieHom.map_lie, map_zsmul, g2FreeLift,
      FreeLieAlgebra.lift_of_apply, FreeLieAlgebra.lift_of_apply, sub_eq_zero]
    exact lie_pinnedH_pinnedE i j
  · intro i j
    simp only [CartanMatrix.Relations.HF, Function.uncurry, Function.comp_apply]
    rw [map_add, LieHom.map_lie, map_zsmul, g2FreeLift,
      FreeLieAlgebra.lift_of_apply, FreeLieAlgebra.lift_of_apply, add_eq_zero_iff_eq_neg]
    change ⁅pinnedH i, pinnedF j⁆ = -(CartanMatrix.G₂ i j • pinnedF j)
    simpa only [neg_smul] using lie_pinnedH_pinnedF i j
  · intro i j
    simp only [CartanMatrix.Relations.adE, Function.uncurry, Function.comp_apply,
      g2FreeLift, map_ad_pow, LieHom.map_lie, FreeLieAlgebra.lift_of_apply,
      g2SerreGeneratorMap]
    exact ad_pow_lie_pinnedE_pinnedE i j
  · intro i j
    simp only [CartanMatrix.Relations.adF, Function.uncurry, Function.comp_apply,
      g2FreeLift, map_ad_pow, LieHom.map_lie, FreeLieAlgebra.lift_of_apply,
      g2SerreGeneratorMap]
    exact ad_pow_lie_pinnedF_pinnedF i j

/-- The homomorphism from the Serre presentation onto the concrete pinned `G₂` algebra. -/
noncomputable def g2QuotientMap : LieAlgebra.g₂ ℂ →ₗ⁅ℂ⁆ ConcreteG2 :=
  lieIdealLiftQ (CartanMatrix.Relations.toIdeal ℂ CartanMatrix.G₂) g2FreeLift
    g2Relations_le_ker

private noncomputable def g2SerreE (i : Fin 2) : LieAlgebra.g₂ ℂ :=
  LieSubmodule.Quotient.mk
    (FreeLieAlgebra.of ℂ (CartanMatrix.Generators.E i))

private noncomputable def g2SerreF (i : Fin 2) : LieAlgebra.g₂ ℂ :=
  LieSubmodule.Quotient.mk
    (FreeLieAlgebra.of ℂ (CartanMatrix.Generators.F i))

private lemma g2QuotientMap_g2SerreE (i : Fin 2) :
    g2QuotientMap (g2SerreE i) = pinnedE i := by
  change g2FreeLift (FreeLieAlgebra.of ℂ (CartanMatrix.Generators.E i)) = pinnedE i
  rw [g2FreeLift, FreeLieAlgebra.lift_of_apply]
  rfl

private lemma g2QuotientMap_g2SerreF (i : Fin 2) :
    g2QuotientMap (g2SerreF i) = pinnedF i := by
  change g2FreeLift (FreeLieAlgebra.of ℂ (CartanMatrix.Generators.F i)) = pinnedF i
  rw [g2FreeLift, FreeLieAlgebra.lift_of_apply]
  rfl

theorem g2QuotientMap_surjective : Function.Surjective g2QuotientMap := by
  rw [← LieHom.range_eq_top, eq_top_iff, ← lieSpan_pinnedE_union_pinnedF,
    LieSubalgebra.lieSpan_le]
  rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
  · exact ⟨g2SerreE i, g2QuotientMap_g2SerreE i⟩
  · exact ⟨g2SerreF i, g2QuotientMap_g2SerreF i⟩
end

end Submission.Helpers
