/-
Copyright 2026 Google LLC

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

import Mathlib
import Formal.Cl3SecondMoment.D_rank2_pair
import Formal.Cl3SecondMoment.D_rank2_datum
import Formal.Cl3SecondMoment.D_P12
import Formal.Cl3SecondMoment.D_local_type
import Formal.Cl3SecondMoment.D_bad_data
import Formal.Cl3SecondMoment.L2_2b
import Formal.Cl3SecondMoment.L3_5
import Formal.Cl3SecondMoment.L5_5a
import Formal.Cl3SecondMoment.L5_8a
import Formal.Cl3SecondMoment.L5_8b
import Formal.Cl3SecondMoment.D_arith_funcs
import Formal.Cl3SecondMoment.D_cl_torsion
import Formal.Cl3SecondMoment.D_ideal_prim_conj
import Formal.Cl3SecondMoment.D_imag_quad
import Formal.Cl3SecondMoment.D_minkowski_red_ideal
import Formal.Cl3SecondMoment.D_neg_fund_disc

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3SecondMoment

private def polyDeg6 {R : Type*} [CommRing R] (V1 Q2 Q3 Q4 : R) : MvPolynomial (Fin 3) R :=
  polyP12 (MvPolynomial.C V1) (MvPolynomial.C Q2) (MvPolynomial.C Q3) (MvPolynomial.C Q4)
    (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2)

private def polyDeg4 {R : Type*} [CommRing R] (V1 Q2 Q3 : R) : MvPolynomial (Fin 3) R :=
  MvPolynomial.C Q2 ^ 2 * MvPolynomial.C Q3 ^ 2 * MvPolynomial.X (2 : Fin 3) ^ 4 -
    6 * MvPolynomial.C Q2 * MvPolynomial.C Q3 * MvPolynomial.C V1 ^ 2 *
      MvPolynomial.X (0 : Fin 3) * MvPolynomial.X (1 : Fin 3) * MvPolynomial.X (2 : Fin 3) ^ 2 +
    4 * MvPolynomial.C Q2 * MvPolynomial.C V1 ^ 3 *
      MvPolynomial.X (1 : Fin 3) ^ 3 * MvPolynomial.X (2 : Fin 3) +
    4 * MvPolynomial.C Q3 * MvPolynomial.C V1 ^ 3 *
      MvPolynomial.X (0 : Fin 3) ^ 3 * MvPolynomial.X (2 : Fin 3) -
    3 * MvPolynomial.C V1 ^ 4 *
      MvPolynomial.X (0 : Fin 3) ^ 2 * MvPolynomial.X (1 : Fin 3) ^ 2

private def polyDeg2 {R : Type*} [CommRing R] (V1 Q2 : R) : MvPolynomial (Fin 3) R :=
  4 * MvPolynomial.C Q2 * MvPolynomial.X (1 : Fin 3) * MvPolynomial.X (2 : Fin 3) -
    3 * MvPolynomial.C V1 * MvPolynomial.X (0 : Fin 3) ^ 2

private lemma isHomogeneous_ofNat {R : Type*} [CommRing R] (n : ℕ) [n.AtLeastTwo] :
    (OfNat.ofNat n : MvPolynomial (Fin 3) R).IsHomogeneous 0 := by
  rw [← map_ofNat MvPolynomial.C n]
  exact MvPolynomial.isHomogeneous_C _ _

private lemma isHomogeneous_polyDeg2 {R : Type*} [CommRing R] (V1 Q2 : R) :
    (polyDeg2 V1 Q2).IsHomogeneous 2 := by
  unfold polyDeg2
  have hC : ∀ r : R, (MvPolynomial.C r : MvPolynomial (Fin 3) R).IsHomogeneous 0 :=
    MvPolynomial.isHomogeneous_C (Fin 3)
  have hX : ∀ i : Fin 3, (MvPolynomial.X i : MvPolynomial (Fin 3) R).IsHomogeneous 1 :=
    MvPolynomial.isHomogeneous_X R
  have t1 : (4 * MvPolynomial.C Q2 * MvPolynomial.X (1 : Fin 3) *
      MvPolynomial.X (2 : Fin 3)).IsHomogeneous 2 := by
    simpa using (((isHomogeneous_ofNat (R := R) 4).mul (hC Q2)).mul (hX 1)).mul (hX 2)
  have t2 : (3 * MvPolynomial.C V1 * MvPolynomial.X (0 : Fin 3) ^ 2).IsHomogeneous 2 := by
    simpa using ((isHomogeneous_ofNat (R := R) 3).mul (hC V1)).mul ((hX 0).pow 2)
  exact t1.sub t2

private lemma isHomogeneous_polyDeg4 {R : Type*} [CommRing R] (V1 Q2 Q3 : R) :
    (polyDeg4 V1 Q2 Q3).IsHomogeneous 4 := by
  unfold polyDeg4
  have hC : ∀ r : R, (MvPolynomial.C r : MvPolynomial (Fin 3) R).IsHomogeneous 0 :=
    MvPolynomial.isHomogeneous_C (Fin 3)
  have hX : ∀ i : Fin 3, (MvPolynomial.X i : MvPolynomial (Fin 3) R).IsHomogeneous 1 :=
    MvPolynomial.isHomogeneous_X R
  have t1 : (MvPolynomial.C Q2 ^ 2 * MvPolynomial.C Q3 ^ 2 *
      MvPolynomial.X (2 : Fin 3) ^ 4).IsHomogeneous 4 := by
    simpa using (((hC Q2).pow 2).mul ((hC Q3).pow 2)).mul ((hX 2).pow 4)
  have t2 : (6 * MvPolynomial.C Q2 * MvPolynomial.C Q3 * MvPolynomial.C V1 ^ 2 *
      MvPolynomial.X (0 : Fin 3) * MvPolynomial.X (1 : Fin 3) *
      MvPolynomial.X (2 : Fin 3) ^ 2).IsHomogeneous 4 := by
    simpa using ((((((isHomogeneous_ofNat (R := R) 6).mul (hC Q2)).mul (hC Q3)).mul
      ((hC V1).pow 2)).mul (hX 0)).mul (hX 1)).mul ((hX 2).pow 2)
  have t3 : (4 * MvPolynomial.C Q2 * MvPolynomial.C V1 ^ 3 *
      MvPolynomial.X (1 : Fin 3) ^ 3 * MvPolynomial.X (2 : Fin 3)).IsHomogeneous 4 := by
    simpa using ((((isHomogeneous_ofNat (R := R) 4).mul (hC Q2)).mul ((hC V1).pow 3)).mul
      ((hX 1).pow 3)).mul (hX 2)
  have t4 : (4 * MvPolynomial.C Q3 * MvPolynomial.C V1 ^ 3 *
      MvPolynomial.X (0 : Fin 3) ^ 3 * MvPolynomial.X (2 : Fin 3)).IsHomogeneous 4 := by
    simpa using ((((isHomogeneous_ofNat (R := R) 4).mul (hC Q3)).mul ((hC V1).pow 3)).mul
      ((hX 0).pow 3)).mul (hX 2)
  have t5 : (3 * MvPolynomial.C V1 ^ 4 * MvPolynomial.X (0 : Fin 3) ^ 2 *
      MvPolynomial.X (1 : Fin 3) ^ 2).IsHomogeneous 4 := by
    simpa using (((isHomogeneous_ofNat (R := R) 3).mul ((hC V1).pow 4)).mul
      ((hX 0).pow 2)).mul ((hX 1).pow 2)
  exact (((t1.sub t2).add t3).add t4).sub t5

private lemma isHomogeneous_polyDeg6 {R : Type*} [CommRing R] (V1 Q2 Q3 Q4 : R) :
    (polyDeg6 V1 Q2 Q3 Q4).IsHomogeneous 6 := by
  unfold polyDeg6 polyP12
  have hC : ∀ r : R, (MvPolynomial.C r : MvPolynomial (Fin 3) R).IsHomogeneous 0 :=
    MvPolynomial.isHomogeneous_C (Fin 3)
  have hX : ∀ i : Fin 3, (MvPolynomial.X i : MvPolynomial (Fin 3) R).IsHomogeneous 1 :=
    MvPolynomial.isHomogeneous_X R
  have t1 : (MvPolynomial.X (0 : Fin 3) ^ 6 * MvPolynomial.C Q3 ^ 2 *
      MvPolynomial.C Q4 ^ 2).IsHomogeneous 6 := by
    simpa using (((hX 0).pow 6).mul ((hC Q3).pow 2)).mul ((hC Q4).pow 2)
  have t2 : (MvPolynomial.X (1 : Fin 3) ^ 6 * MvPolynomial.C Q2 ^ 2 *
      MvPolynomial.C Q4 ^ 2).IsHomogeneous 6 := by
    simpa using (((hX 1).pow 6).mul ((hC Q2).pow 2)).mul ((hC Q4).pow 2)
  have t3 : (MvPolynomial.X (2 : Fin 3) ^ 6 * MvPolynomial.C Q2 ^ 2 *
      MvPolynomial.C Q3 ^ 2).IsHomogeneous 6 := by
    simpa using (((hX 2).pow 6).mul ((hC Q2).pow 2)).mul ((hC Q3).pow 2)
  have t4a : (6 * MvPolynomial.X (0 : Fin 3) * MvPolynomial.X (1 : Fin 3) *
      MvPolynomial.X (2 : Fin 3) * MvPolynomial.C V1 ^ 2).IsHomogeneous 3 := by
    simpa using ((((isHomogeneous_ofNat (R := R) 6).mul (hX 0)).mul (hX 1)).mul (hX 2)).mul
      ((hC V1).pow 2)
  have t4b : (MvPolynomial.X (0 : Fin 3) ^ 3 * MvPolynomial.C Q3 * MvPolynomial.C Q4 +
      MvPolynomial.X (1 : Fin 3) ^ 3 * MvPolynomial.C Q2 * MvPolynomial.C Q4 +
      MvPolynomial.X (2 : Fin 3) ^ 3 * MvPolynomial.C Q2 * MvPolynomial.C Q3).IsHomogeneous 3 := by
    have s1 : (MvPolynomial.X (0 : Fin 3) ^ 3 * MvPolynomial.C Q3 *
        MvPolynomial.C Q4).IsHomogeneous 3 := by
      simpa using (((hX 0).pow 3).mul (hC Q3)).mul (hC Q4)
    have s2 : (MvPolynomial.X (1 : Fin 3) ^ 3 * MvPolynomial.C Q2 *
        MvPolynomial.C Q4).IsHomogeneous 3 := by
      simpa using (((hX 1).pow 3).mul (hC Q2)).mul (hC Q4)
    have s3 : (MvPolynomial.X (2 : Fin 3) ^ 3 * MvPolynomial.C Q2 *
        MvPolynomial.C Q3).IsHomogeneous 3 := by
      simpa using (((hX 2).pow 3).mul (hC Q2)).mul (hC Q3)
    exact (s1.add s2).add s3
  have t4 : (6 * MvPolynomial.X (0 : Fin 3) * MvPolynomial.X (1 : Fin 3) *
      MvPolynomial.X (2 : Fin 3) * MvPolynomial.C V1 ^ 2 *
      (MvPolynomial.X (0 : Fin 3) ^ 3 * MvPolynomial.C Q3 * MvPolynomial.C Q4 +
        MvPolynomial.X (1 : Fin 3) ^ 3 * MvPolynomial.C Q2 * MvPolynomial.C Q4 +
        MvPolynomial.X (2 : Fin 3) ^ 3 * MvPolynomial.C Q2 * MvPolynomial.C Q3)).IsHomogeneous 6 := by
    simpa using t4a.mul t4b
  have t5a : (-2 * MvPolynomial.C Q2 * MvPolynomial.C Q3 * MvPolynomial.C Q4 +
      4 * MvPolynomial.C V1 ^ 3 : MvPolynomial (Fin 3) R).IsHomogeneous 0 := by
    have hneg2 : (-2 : MvPolynomial (Fin 3) R).IsHomogeneous 0 := by
      rw [show (-2 : MvPolynomial (Fin 3) R) = MvPolynomial.C (-2) by rw [map_neg, map_ofNat]]
      exact hC (-2)
    have s1 : (-2 * MvPolynomial.C Q2 * MvPolynomial.C Q3 * MvPolynomial.C Q4 :
        MvPolynomial (Fin 3) R).IsHomogeneous 0 := by
      simpa using ((hneg2.mul (hC Q2)).mul (hC Q3)).mul (hC Q4)
    have s2 : (4 * MvPolynomial.C V1 ^ 3 : MvPolynomial (Fin 3) R).IsHomogeneous 0 := by
      simpa using (isHomogeneous_ofNat (R := R) 4).mul ((hC V1).pow 3)
    exact s1.add s2
  have t5b : (MvPolynomial.X (0 : Fin 3) ^ 3 * MvPolynomial.X (1 : Fin 3) ^ 3 * MvPolynomial.C Q4 +
      MvPolynomial.X (0 : Fin 3) ^ 3 * MvPolynomial.X (2 : Fin 3) ^ 3 * MvPolynomial.C Q3 +
      MvPolynomial.X (1 : Fin 3) ^ 3 * MvPolynomial.X (2 : Fin 3) ^ 3 *
        MvPolynomial.C Q2).IsHomogeneous 6 := by
    have s1 : (MvPolynomial.X (0 : Fin 3) ^ 3 * MvPolynomial.X (1 : Fin 3) ^ 3 *
        MvPolynomial.C Q4).IsHomogeneous 6 := by
      simpa using (((hX 0).pow 3).mul ((hX 1).pow 3)).mul (hC Q4)
    have s2 : (MvPolynomial.X (0 : Fin 3) ^ 3 * MvPolynomial.X (2 : Fin 3) ^ 3 *
        MvPolynomial.C Q3).IsHomogeneous 6 := by
      simpa using (((hX 0).pow 3).mul ((hX 2).pow 3)).mul (hC Q3)
    have s3 : (MvPolynomial.X (1 : Fin 3) ^ 3 * MvPolynomial.X (2 : Fin 3) ^ 3 *
        MvPolynomial.C Q2).IsHomogeneous 6 := by
      simpa using (((hX 1).pow 3).mul ((hX 2).pow 3)).mul (hC Q2)
    exact (s1.add s2).add s3
  have t5 : ((-2 * MvPolynomial.C Q2 * MvPolynomial.C Q3 * MvPolynomial.C Q4 +
      4 * MvPolynomial.C V1 ^ 3) *
      (MvPolynomial.X (0 : Fin 3) ^ 3 * MvPolynomial.X (1 : Fin 3) ^ 3 * MvPolynomial.C Q4 +
        MvPolynomial.X (0 : Fin 3) ^ 3 * MvPolynomial.X (2 : Fin 3) ^ 3 * MvPolynomial.C Q3 +
        MvPolynomial.X (1 : Fin 3) ^ 3 * MvPolynomial.X (2 : Fin 3) ^ 3 *
          MvPolynomial.C Q2)).IsHomogeneous 6 := by
    simpa using t5a.mul t5b
  have t6a : (3 * MvPolynomial.X (0 : Fin 3) ^ 2 * MvPolynomial.X (1 : Fin 3) ^ 2 *
      MvPolynomial.X (2 : Fin 3) ^ 2 * MvPolynomial.C V1).IsHomogeneous 6 := by
    simpa using ((((isHomogeneous_ofNat (R := R) 3).mul ((hX 0).pow 2)).mul ((hX 1).pow 2)).mul
      ((hX 2).pow 2)).mul (hC V1)
  have t6b : (4 * MvPolynomial.C Q2 * MvPolynomial.C Q3 * MvPolynomial.C Q4 -
      MvPolynomial.C V1 ^ 3 : MvPolynomial (Fin 3) R).IsHomogeneous 0 := by
    have s1 : (4 * MvPolynomial.C Q2 * MvPolynomial.C Q3 * MvPolynomial.C Q4 :
        MvPolynomial (Fin 3) R).IsHomogeneous 0 := by
      simpa using (((isHomogeneous_ofNat (R := R) 4).mul (hC Q2)).mul (hC Q3)).mul (hC Q4)
    have s2 : (MvPolynomial.C V1 ^ 3 : MvPolynomial (Fin 3) R).IsHomogeneous 0 := by
      simpa using (hC V1).pow 3
    exact s1.sub s2
  have t6 : (3 * MvPolynomial.X (0 : Fin 3) ^ 2 * MvPolynomial.X (1 : Fin 3) ^ 2 *
      MvPolynomial.X (2 : Fin 3) ^ 2 * MvPolynomial.C V1 *
      (4 * MvPolynomial.C Q2 * MvPolynomial.C Q3 * MvPolynomial.C Q4 -
        MvPolynomial.C V1 ^ 3)).IsHomogeneous 6 := by
    simpa using t6a.mul t6b
  exact ((((t1.add t2).add t3).sub t4).add t5).add t6

private def substPermScale {R : Type*} [CommRing R]
    (σ : Equiv.Perm (Fin 3)) (c : Fin 3 → R) :
    MvPolynomial (Fin 3) R →ₐ[R] MvPolynomial (Fin 3) R :=
  MvPolynomial.aeval (fun i => MvPolynomial.C (c i) * MvPolynomial.X (σ i))

private lemma eval_substPermScale {R : Type*} [CommRing R]
    (σ : Equiv.Perm (Fin 3)) (c u : Fin 3 → R) (P : MvPolynomial (Fin 3) R) :
    MvPolynomial.eval u (substPermScale σ c P) =
      MvPolynomial.eval (fun i => c i * u (σ i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp [substPermScale]
  | add p q hp hq =>
    simp [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, hp]
    simp [substPermScale]

private lemma map_substPermScale {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (σ : Equiv.Perm (Fin 3)) (c : Fin 3 → R) (P : MvPolynomial (Fin 3) R) :
    MvPolynomial.map f (substPermScale σ c P) =
      substPermScale σ (f ∘ c) (MvPolynomial.map f P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp [substPermScale]
  | add p q hp hq =>
    simp [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, map_mul, hp]
    simp [substPermScale]

private lemma substPermScale_comp_inv {K : Type*} [Field K]
    (σ : Equiv.Perm (Fin 3)) (c : Fin 3 → K) (hc : ∀ i, c i ≠ 0)
    (P : MvPolynomial (Fin 3) K) :
    substPermScale σ.symm (fun j => (c (σ.symm j))⁻¹) (substPermScale σ c P) = P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp [substPermScale]
  | add p q hp hq =>
    simp [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp]
    congr 1
    simp only [substPermScale, MvPolynomial.aeval_X, map_mul, MvPolynomial.aeval_C,
      MvPolynomial.algebraMap_eq, Equiv.symm_apply_apply]
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ (hc i), map_one, one_mul]

private lemma isHomogeneous_finset_sum {R ι : Type*} [CommRing R] (t : Finset ι)
    (f : ι → MvPolynomial (Fin 3) R) (n : ℕ)
    (hf : ∀ i ∈ t, (f i).IsHomogeneous n) :
    (∑ i ∈ t, f i).IsHomogeneous n := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simpa using MvPolynomial.isHomogeneous_zero (Fin 3) R n
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma isHomogeneous_finset_prod {R ι : Type*} [CommRing R] (t : Finset ι)
    (f : ι → MvPolynomial (Fin 3) R) (d : ι → ℕ)
    (hf : ∀ i ∈ t, (f i).IsHomogeneous (d i)) :
    (∏ i ∈ t, f i).IsHomogeneous (∑ i ∈ t, d i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simpa using MvPolynomial.isHomogeneous_one (Fin 3) R
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma isHomogeneous_substPermScale_monomial {R : Type*} [CommRing R]
    (σ : Equiv.Perm (Fin 3)) (c : Fin 3 → R) (s : Fin 3 →₀ ℕ) (a : R) :
    (substPermScale σ c (MvPolynomial.monomial s a)).IsHomogeneous (s.sum fun _ e => e) := by
  rw [MvPolynomial.monomial_eq, map_mul]
  have h1 : (substPermScale σ c (MvPolynomial.C a)).IsHomogeneous 0 := by
    simp only [substPermScale, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
    exact MvPolynomial.isHomogeneous_C _ _
  have h2 : (substPermScale σ c (s.prod fun i e => MvPolynomial.X i ^ e)).IsHomogeneous
      (s.sum fun _ e => e) := by
    unfold Finsupp.prod Finsupp.sum
    rw [map_prod]
    refine isHomogeneous_finset_prod s.support _ (fun i => s i) fun i _ => ?_
    rw [map_pow]
    have hX : (substPermScale σ c (MvPolynomial.X i)).IsHomogeneous 1 := by
      simp only [substPermScale, MvPolynomial.aeval_X]
      simpa using (MvPolynomial.isHomogeneous_C (Fin 3) (c i)).mul
        (MvPolynomial.isHomogeneous_X R (σ i))
    simpa using hX.pow (s i)
  simpa using h1.mul h2

private lemma isHomogeneous_substPermScale {R : Type*} [CommRing R]
    (σ : Equiv.Perm (Fin 3)) (c : Fin 3 → R) {P : MvPolynomial (Fin 3) R} {n : ℕ}
    (hP : P.IsHomogeneous n) :
    (substPermScale σ c P).IsHomogeneous n := by
  rw [P.as_sum, map_sum]
  refine isHomogeneous_finset_sum _ _ _ fun s hs => ?_
  have hdeg : (s.sum fun _ e => e) = n := by
    have hcoeff : P.coeff s ≠ 0 := MvPolynomial.mem_support_iff.mp hs
    have h := hP hcoeff
    simpa [Finsupp.weight, Finsupp.linearCombination_apply, Finsupp.sum] using h
  rw [← hdeg]
  exact isHomogeneous_substPermScale_monomial σ c s (P.coeff s)

private lemma totalDegree_substPermScale_le {R : Type*} [CommRing R]
    (σ : Equiv.Perm (Fin 3)) (c : Fin 3 → R) (P : MvPolynomial (Fin 3) R) :
    (substPermScale σ c P).totalDegree ≤ P.totalDegree := by
  conv_lhs => rw [P.as_sum, map_sum]
  refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) ?_
  rw [Finset.sup_le_iff]
  intro s hs
  have hhom := isHomogeneous_substPermScale_monomial σ c s (P.coeff s)
  have hle1 : (substPermScale σ c (MvPolynomial.monomial s (P.coeff s))).totalDegree ≤
      s.sum (fun _ e => e) := by
    by_cases h0 : substPermScale σ c (MvPolynomial.monomial s (P.coeff s)) = 0
    · rw [h0, MvPolynomial.totalDegree_zero]
      exact Nat.zero_le _
    · rw [hhom.totalDegree h0]
  have hle2 : s.sum (fun _ e => e) ≤ P.totalDegree :=
    Finset.le_sup (f := fun s : Fin 3 →₀ ℕ => s.sum fun _ e => e) hs
  exact le_trans hle1 hle2

private lemma totalDegree_substPermScale_eq {K : Type*} [Field K]
    (σ : Equiv.Perm (Fin 3)) (c : Fin 3 → K) (hc : ∀ i, c i ≠ 0)
    (P : MvPolynomial (Fin 3) K) :
    (substPermScale σ c P).totalDegree = P.totalDegree := by
  apply le_antisymm (totalDegree_substPermScale_le σ c P)
  have hinv := substPermScale_comp_inv σ c hc P
  calc P.totalDegree
      = (substPermScale σ.symm (fun j => (c (σ.symm j))⁻¹) (substPermScale σ c P)).totalDegree := by
        rw [hinv]
    _ ≤ (substPermScale σ c P).totalDegree :=
        totalDegree_substPermScale_le _ _ _

private lemma substPermScale_props
    {p : ℕ} (hp_prime : p.Prime) (P : MvPolynomial (Fin 3) ℤ) (dp : ℕ)
    (σ : Equiv.Perm (Fin 3)) (c : Fin 3 → ℤ)
    (hP_hom : P.IsHomogeneous dp)
    (hc : ∀ i : Fin 3, ¬ ((p : ℤ) ∣ c i))
    (hP_nolin : ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K p],
      MvPolynomial.map (Int.castRingHom K) P ≠ 0 ∧
      ∀ L : MvPolynomial (Fin 3) K, L.totalDegree = 1 →
        ¬ (L ∣ MvPolynomial.map (Int.castRingHom K) P)) :
    (substPermScale σ c P).IsHomogeneous dp ∧
    MvPolynomial.map (Int.castRingHom (ZMod p)) (substPermScale σ c P) ≠ 0 ∧
    (∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K p],
      ∀ L : MvPolynomial (Fin 3) K, L.totalDegree = 1 →
        ¬ (L ∣ MvPolynomial.map (Int.castRingHom K) (substPermScale σ c P))) := by
  refine ⟨isHomogeneous_substPermScale σ c hP_hom, ?_, ?_⟩
  · have : Fact p.Prime := ⟨hp_prime⟩
    have : CharP (AlgebraicClosure (ZMod p)) p :=
      ⟨fun n => by
        rw [← map_natCast (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))),
          map_eq_zero_iff _ (RingHom.injective _), CharP.cast_eq_zero_iff (ZMod p) p n]⟩
    have hK_ne : MvPolynomial.map (Int.castRingHom (AlgebraicClosure (ZMod p)))
        (substPermScale σ c P) ≠ 0 := by
      rw [map_substPermScale]
      have hcK : ∀ i : Fin 3, (Int.castRingHom (AlgebraicClosure (ZMod p)) ∘ c) i ≠ 0 := by
        intro i hi
        have hcast : ((c i : ℤ) : AlgebraicClosure (ZMod p)) = 0 := hi
        exact hc i ((CharP.intCast_eq_zero_iff (AlgebraicClosure (ZMod p)) p (c i)).mp hcast)
      intro h0
      have h1 := congrArg
        (substPermScale σ.symm (fun j => ((Int.castRingHom (AlgebraicClosure (ZMod p)) ∘ c) (σ.symm j))⁻¹))
        h0
      rw [substPermScale_comp_inv σ _ hcK, map_zero] at h1
      exact (hP_nolin (AlgebraicClosure (ZMod p))).1 h1
    intro h0
    apply hK_ne
    have hcomp : Int.castRingHom (AlgebraicClosure (ZMod p)) =
        (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).comp (Int.castRingHom (ZMod p)) :=
      Subsingleton.elim _ _
    rw [hcomp, ← MvPolynomial.map_map, h0, map_zero]
  · intro K _ _ _ L hL hdvd
    rw [map_substPermScale] at hdvd
    have hcK : ∀ i : Fin 3, (Int.castRingHom K ∘ c) i ≠ 0 := by
      intro i hi
      have hcast : ((c i : ℤ) : K) = 0 := hi
      exact hc i ((CharP.intCast_eq_zero_iff K p (c i)).mp hcast)
    let c' : Fin 3 → K := fun j => ((Int.castRingHom K ∘ c) (σ.symm j))⁻¹
    have hc' : ∀ j : Fin 3, c' j ≠ 0 := fun j => inv_ne_zero (hcK (σ.symm j))
    rcases hdvd with ⟨Q, hQ⟩
    have hQ' := congrArg (substPermScale σ.symm c') hQ
    rw [substPermScale_comp_inv σ _ hcK, map_mul] at hQ'
    have hdeg : (substPermScale σ.symm c' L).totalDegree = 1 := by
      rw [totalDegree_substPermScale_eq σ.symm c' hc' L, hL]
    exact (hP_nolin K).2 (substPermScale σ.symm c' L) hdeg ⟨substPermScale σ.symm c' Q, hQ'⟩

private lemma polyP12_perm {R : Type*} [CommRing R] (V1 : R) (Q X : Fin 3 → R)
    (σ : Equiv.Perm (Fin 3)) :
    polyP12 V1 (Q (σ 0)) (Q (σ 1)) (Q (σ 2)) (X (σ 0)) (X (σ 1)) (X (σ 2)) =
      polyP12 V1 (Q 0) (Q 1) (Q 2) (X 0) (X 1) (X 2) := by
  have h01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  have h02 : σ 0 ≠ σ 2 := σ.injective.ne (by decide)
  have h12 : σ 1 ≠ σ 2 := σ.injective.ne (by decide)
  have hfin : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  rcases hfin (σ 0) with ha | ha | ha <;>
  rcases hfin (σ 1) with hb | hb | hb <;>
  rcases hfin (σ 2) with hc | hc | hc <;>
  simp only [ha, hb, hc] at h01 h02 h12 ⊢ <;>
  first
  | exact absurd rfl h01
  | exact absurd rfl h02
  | exact absurd rfl h12
  | (dsimp only [polyP12]; ring)

private lemma truncValNat_eq_one_props {p : ℕ} (hp : p.Prime) {x : ℤ}
    (hx : truncValNat p 3 x = 1) :
    x = (p : ℤ) * (x / (p : ℤ)) ∧ ¬ ((p : ℤ) ∣ x / (p : ℤ)) ∧ ¬ ((p : ℤ) ^ 2 ∣ x) := by
  have hx0 : x ≠ 0 := by
    intro h0
    rw [h0, truncValNat_zero] at hx
    omega
  rw [truncValNat_of_ne_zero hx0] at hx
  have hfac : x.natAbs.factorization p = 1 := by omega
  have hdvd : (p : ℤ) ∣ x := by
    have h1 : p ∣ x.natAbs := by
      simpa using (hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hx0)).mpr
        (by omega : 1 ≤ x.natAbs.factorization p)
    simpa [← Int.natAbs_dvd_natAbs] using h1
  have hndvd2 : ¬ ((p : ℤ) ^ 2 ∣ x) := by
    intro h2
    have h2' : p ^ 2 ∣ x.natAbs := by
      have : ((p ^ 2 : ℕ) : ℤ) ∣ x := by simpa using h2
      simpa [← Int.natAbs_dvd_natAbs] using this
    have hle := (hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hx0)).mp h2'
    omega
  have heq : x = (p : ℤ) * (x / (p : ℤ)) := (Int.mul_ediv_cancel' hdvd).symm
  have hndvd_q : ¬ ((p : ℤ) ∣ x / (p : ℤ)) := by
    rintro ⟨k, hk⟩
    apply hndvd2
    refine ⟨k, ?_⟩
    rw [heq, hk]
    ring
  exact ⟨heq, hndvd_q, hndvd2⟩

private lemma truncValNat_ge_two_props {p : ℕ} (hp : p.Prime) {x : ℤ}
    (hx : 2 ≤ truncValNat p 3 x) :
    x = (p : ℤ) * (x / (p : ℤ)) ∧ (p : ℤ) ∣ x / (p : ℤ) := by
  have hdvd2 : (p : ℤ) ^ 2 ∣ x := by
    by_cases hx0 : x = 0
    · rw [hx0]; exact dvd_zero _
    · rw [truncValNat_of_ne_zero hx0] at hx
      have h1 : p ^ 2 ∣ x.natAbs :=
        (hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hx0)).mpr (by omega)
      have h2 : ((p ^ 2 : ℕ) : ℤ) ∣ x := by simpa [← Int.natAbs_dvd_natAbs] using h1
      simpa using h2
  rcases hdvd2 with ⟨k, hk⟩
  have hdvd : (p : ℤ) ∣ x := ⟨(p : ℤ) * k, by rw [hk]; ring⟩
  have heq : x = (p : ℤ) * (x / (p : ℤ)) := (Int.mul_ediv_cancel' hdvd).symm
  have hp0 : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hq : x / (p : ℤ) = (p : ℤ) * k := by
    apply mul_left_cancel₀ hp0
    rw [← heq, hk]
    ring
  exact ⟨heq, ⟨k, hq⟩⟩

theorem family3_nonlinear_cong
    {g0 : ℕ} {S : BadPrimeSpec} {v1 q2 q3 q4 : ℤ} {p : ℕ}
    (hreal : ∃ (pair : Rank2Pair) (d : Rank2Datum pair), d.Realizes g0 S v1 q2 q3 q4)
    (hp : p ∈ S.primes) (hp7 : 7 ≤ p)
    (he : (S.tau p).e = 3) (ha : (S.tau p).a = 1) (hextra : (S.tau p).extra = 0)
    (hf2 : (S.tau p).f2 = 1) (hf3 : (S.tau p).f3 = 1) (hf4 : (S.tau p).f4 = 1)
    (hb2 : 1 ≤ (S.tau p).b2 ∧ (S.tau p).b2 ≤ 3)
    (hb3 : 1 ≤ (S.tau p).b3 ∧ (S.tau p).b3 ≤ 3)
    (hb4 : 1 ≤ (S.tau p).b4 ∧ (S.tau p).b4 ≤ 3) :
    min (S.tau p).b2 (min (S.tau p).b3 (S.tau p).b4) = 1 ∧
      ∃ (Hp : MvPolynomial (Fin 3) ℤ) (dp : ℕ),
        Hp.IsHomogeneous dp ∧
        (dp = 2 ∨ dp = 4 ∨ dp = 6) ∧
        MvPolynomial.map (Int.castRingHom (ZMod p)) Hp ≠ 0 ∧
        (∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K p],
          ∀ L : MvPolynomial (Fin 3) K, L.totalDegree = 1 →
            ¬ (L ∣ MvPolynomial.map (Int.castRingHom K) Hp)) ∧
        ∀ (pair : Rank2Pair) (d : Rank2Datum pair),
          d.Realizes g0 S v1 q2 q3 q4 → (p : ℤ) ∣ MvPolynomial.eval d.uF Hp := by
  have hp_prime : p.Prime := S.prime_of_mem_primes hp
  have : Fact p.Prime := ⟨hp_prime⟩
  have hp_ne : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
  rcases hreal with ⟨pair0, d0, hd0⟩
  have htau_eq : ∀ (pair : Rank2Pair) (d : Rank2Datum pair),
      d.Realizes g0 S v1 q2 q3 q4 → d.localTypeAt p = S.tau p := by
    intro pair d hd
    rcases hd with ⟨_, _, hS, _, _, _, _⟩
    have hp_bad : p ∈ d.badPrimes := by
      rw [← d.badPrimeSpec_primes, hS]
      exact hp
    rw [← d.badPrimeSpec_tau hp_bad, hS]
  have htau0 : d0.localTypeAt p = S.tau p := htau_eq pair0 d0 hd0
  have hM1_fac : d0.M1.natAbs.factorization p = 3 := by
    have := congrArg LocalType.e htau0
    simpa [Rank2Datum.localTypeAt, he] using this
  have hv1_trunc : truncValNat p 3 v1 = 1 := by
    have := congrArg LocalType.a htau0
    rcases hd0 with ⟨_, _, _, hv1, _, _, _⟩
    simpa [Rank2Datum.localTypeAt, hM1_fac, hv1, ha] using this
  have hq2_trunc : truncValNat p 3 q2 = (S.tau p).b2 := by
    have := congrArg LocalType.b2 htau0
    rcases hd0 with ⟨_, _, _, _, hq2, _, _⟩
    simpa [Rank2Datum.localTypeAt, hM1_fac, hq2] using this
  have hq3_trunc : truncValNat p 3 q3 = (S.tau p).b3 := by
    have := congrArg LocalType.b3 htau0
    rcases hd0 with ⟨_, _, _, _, _, hq3, _⟩
    simpa [Rank2Datum.localTypeAt, hM1_fac, hq3] using this
  have hq4_trunc : truncValNat p 3 q4 = (S.tau p).b4 := by
    have := congrArg LocalType.b4 htau0
    rcases hd0 with ⟨_, _, _, _, _, _, hq4⟩
    simpa [Rank2Datum.localTypeAt, hM1_fac, hq4] using this
  let V1 : ℤ := v1 / (p : ℤ)
  let Q : Fin 3 → ℤ := ![q2 / (p : ℤ), q3 / (p : ℤ), q4 / (p : ℤ)]
  let qVec : Fin 3 → ℤ := ![q2, q3, q4]
  have hV1_props := truncValNat_eq_one_props hp_prime hv1_trunc
  have hv1_eq : v1 = (p : ℤ) * V1 := hV1_props.1
  have hV1_ndvd : ¬ ((p : ℤ) ∣ V1) := hV1_props.2.1
  have hq_trunc : ∀ i : Fin 3, truncValNat p 3 (qVec i) = (S.tau p).bF i := by
    intro i
    fin_cases i
    · exact hq2_trunc
    · exact hq3_trunc
    · exact hq4_trunc
  have hb_ge1 : ∀ i : Fin 3, 1 ≤ (S.tau p).bF i := by
    intro i
    fin_cases i
    · exact hb2.1
    · exact hb3.1
    · exact hb4.1
  have hQ_eq : ∀ i : Fin 3, qVec i = (p : ℤ) * Q i := by
    intro i
    have hbi := hb_ge1 i
    by_cases h1 : (S.tau p).bF i = 1
    · have htr : truncValNat p 3 (qVec i) = 1 := (hq_trunc i).trans h1
      have hpr := truncValNat_eq_one_props hp_prime htr
      fin_cases i <;> exact hpr.1
    · have hge2 : 2 ≤ truncValNat p 3 (qVec i) := by
        rw [hq_trunc i]; omega
      have hpr := truncValNat_ge_two_props hp_prime hge2
      fin_cases i <;> exact hpr.1
  have hQ_ndvd_of_eq1 : ∀ i : Fin 3, (S.tau p).bF i = 1 → ¬ ((p : ℤ) ∣ Q i) := by
    intro i h1
    have htr : truncValNat p 3 (qVec i) = 1 := (hq_trunc i).trans h1
    have hpr := truncValNat_eq_one_props hp_prime htr
    fin_cases i <;> exact hpr.2.1
  have hQ_dvd_of_ge2 : ∀ i : Fin 3, 2 ≤ (S.tau p).bF i → (p : ℤ) ∣ Q i := by
    intro i h2
    have htr : 2 ≤ truncValNat p 3 (qVec i) := by rw [hq_trunc i]; exact h2
    have hpr := truncValNat_ge_two_props hp_prime htr
    fin_cases i <;> exact hpr.2
  have hM1'_ndvd : ¬ ((p : ℤ) ∣ Q 0 * Q 1 * Q 2 - V1 ^ 3) := by
    rintro ⟨k, hk⟩
    have hM1_eq : d0.M1 = (p : ℤ) ^ 4 * k := by
      have h1 : d0.M1 = q2 * q3 * q4 - v1 ^ 3 := hd0.M1_eq
      have hq2' : q2 = (p : ℤ) * Q 0 := hQ_eq 0
      have hq3' : q3 = (p : ℤ) * Q 1 := hQ_eq 1
      have hq4' : q4 = (p : ℤ) * Q 2 := hQ_eq 2
      rw [h1, hq2', hq3', hq4', hv1_eq]
      calc (p : ℤ) * Q 0 * ((p : ℤ) * Q 1) * ((p : ℤ) * Q 2) - ((p : ℤ) * V1) ^ 3
          = (p : ℤ) ^ 3 * (Q 0 * Q 1 * Q 2 - V1 ^ 3) := by ring
        _ = (p : ℤ) ^ 3 * ((p : ℤ) * k) := by rw [hk]
        _ = (p : ℤ) ^ 4 * k := by ring
    have hdvd4 : p ^ 4 ∣ d0.M1.natAbs := by
      have : ((p ^ 4 : ℕ) : ℤ) ∣ d0.M1 := ⟨k, by simpa using hM1_eq⟩
      simpa [← Int.natAbs_dvd_natAbs] using this
    have hM1_ne : d0.M1 ≠ 0 := hd0.1.2.1
    have hle := (hp_prime.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hM1_ne)).mp hdvd4
    omega
  -- Rescaling factors Ftilde_i = F_i / p
  let Ftilde : Fin 3 → ℕ :=
    fun i => g0 * ∏ r ∈ S.primes.erase p, r ^ ((S.tau r).fF i + (S.tau r).extra)
  have hf_eq1 : ∀ i : Fin 3, (S.tau p).fF i = 1 := by
    intro i
    fin_cases i
    · exact hf2
    · exact hf3
    · exact hf4
  have hFF_eq : ∀ i : Fin 3, S.FF g0 i = p * Ftilde i := by
    intro i
    rw [S.FF_eq]
    have hsplit : ∏ r ∈ S.primes, r ^ ((S.tau r).fF i + (S.tau r).extra) =
        p ^ ((S.tau p).fF i + (S.tau p).extra) *
          ∏ r ∈ S.primes.erase p, r ^ ((S.tau r).fF i + (S.tau r).extra) :=
      (Finset.mul_prod_erase S.primes _ hp).symm
    rw [hsplit, hf_eq1 i, hextra]
    dsimp only [Ftilde]
    ring
  have hg0_ndvd : ¬ (p ∣ g0) := by
    have hcop : Nat.Coprime d0.g0 d0.M1.natAbs := (bad_data_valid_and_local_factor d0 hd0.1).2.2.2.1
    rw [hd0.2.1] at hcop
    have hp_dvd_M1 : p ∣ d0.M1.natAbs := by
      have hM1_ne : d0.M1 ≠ 0 := hd0.1.2.1
      have h1 : p ^ 1 ∣ d0.M1.natAbs :=
        (hp_prime.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hM1_ne)).mpr (by omega)
      simpa using h1
    intro hpg0
    have h1 : p ∣ Nat.gcd g0 d0.M1.natAbs := Nat.dvd_gcd hpg0 hp_dvd_M1
    rw [hcop.gcd_eq_one] at h1
    exact hp_prime.not_dvd_one h1
  have hFtilde_ndvd : ∀ i : Fin 3, ¬ ((p : ℤ) ∣ (Ftilde i : ℤ)) := by
    intro i hdvd
    have hdvd_nat : p ∣ Ftilde i := by simpa [← Int.natAbs_dvd_natAbs] using hdvd
    dsimp only [Ftilde] at hdvd_nat
    rcases hp_prime.dvd_mul.mp hdvd_nat with hpg0 | hpprod
    · exact hg0_ndvd hpg0
    · rw [hp_prime.prime.dvd_finsetProd_iff] at hpprod
      rcases hpprod with ⟨r, hr, hpr⟩
      have hpr' : p ∣ r := hp_prime.dvd_of_dvd_pow hpr
      have hr_mem : r ∈ S.primes := Finset.mem_of_mem_erase hr
      have hr_ne : r ≠ p := Finset.ne_of_mem_erase hr
      have hr_prime : r.Prime := S.prime_of_mem_primes hr_mem
      have heq := (Nat.prime_dvd_prime_iff_eq hp_prime hr_prime).mp hpr'
      exact hr_ne heq.symm
  -- Universal properties of any realizing datum
  have hdatum : ∀ (pair : Rank2Pair) (d : Rank2Datum pair),
      d.Realizes g0 S v1 q2 q3 q4 →
      (∀ i : Fin 3, ¬ ((p : ℤ) ∣ (Ftilde i : ℤ) * d.uF i)) ∧
      polyP12 (V1 : ZMod p) (Q 0 : ZMod p) (Q 1 : ZMod p) (Q 2 : ZMod p)
        (((Ftilde 0 : ℤ) * d.uF 0 : ℤ) : ZMod p)
        (((Ftilde 1 : ℤ) * d.uF 1 : ℤ) : ZMod p)
        (((Ftilde 2 : ℤ) * d.uF 2 : ℤ) : ZMod p) = 0 := by
    intro pair d hd
    have htau := htau_eq pair d hd
    have hM1_fac_d : d.M1.natAbs.factorization p = 3 := by
      have := congrArg LocalType.e htau
      simpa [Rank2Datum.localTypeAt, he] using this
    have hFF_dvd : ∀ i : Fin 3, (d.FF i : ℤ) ∣ d.nF i :=
      (bad_data_valid_and_local_factor d hd.1).2.2.2.2.2.2.2.2.2.2.1
    have hn_eq : ∀ i : Fin 3, d.nF i = (p : ℤ) * ((Ftilde i : ℤ) * d.uF i) := by
      intro i
      have h1 : (d.FF i : ℤ) * d.uF i = d.nF i := Int.mul_ediv_cancel' (hFF_dvd i)
      have hFF_d : d.FF i = S.FF g0 i := by
        dsimp only [Rank2Datum.FF]
        rw [hd.2.1, hd.2.2.1]
      rw [← h1, hFF_d, hFF_eq i]
      push_cast
      ring
    have hX_ndvd : ∀ i : Fin 3, ¬ ((p : ℤ) ∣ (Ftilde i : ℤ) * d.uF i) := by
      intro i hdiv
      have htr : truncValNat p 3 (d.nF i) = 1 := by
        fin_cases i
        · have := congrArg LocalType.f2 htau
          simpa [Rank2Datum.localTypeAt, hM1_fac_d, hf2] using this
        · have := congrArg LocalType.f3 htau
          simpa [Rank2Datum.localTypeAt, hM1_fac_d, hf3] using this
        · have := congrArg LocalType.f4 htau
          simpa [Rank2Datum.localTypeAt, hM1_fac_d, hf4] using this
      have hndvd2 := (truncValNat_eq_one_props hp_prime htr).2.2
      apply hndvd2
      rcases hdiv with ⟨k, hk⟩
      exact ⟨k, by rw [hn_eq i, hk]; ring⟩
    refine ⟨hX_ndvd, ?_⟩
    have hrat := (datum_rational_formulas d hd.1).2.2
    have hdv1 : d.v1 = (p : ℤ) * V1 := by rw [hd.2.2.2.1]; exact hv1_eq
    have hdq2 : d.q2 = (p : ℤ) * Q 0 := by rw [hd.2.2.2.2.1]; exact hQ_eq 0
    have hdq3 : d.q3 = (p : ℤ) * Q 1 := by rw [hd.2.2.2.2.2.1]; exact hQ_eq 1
    have hdq4 : d.q4 = (p : ℤ) * Q 2 := by rw [hd.2.2.2.2.2.2]; exact hQ_eq 2
    have hdn2 : d.n2 = (p : ℤ) * ((Ftilde 0 : ℤ) * d.uF 0) := hn_eq 0
    have hdn3 : d.n3 = (p : ℤ) * ((Ftilde 1 : ℤ) * d.uF 1) := hn_eq 1
    have hdn4 : d.n4 = (p : ℤ) * ((Ftilde 2 : ℤ) * d.uF 2) := hn_eq 2
    have hdM1 : d.M1 = (p : ℤ) ^ 3 * (Q 0 * Q 1 * Q 2 - V1 ^ 3) := by
      have : d.M1 = d.q2 * d.q3 * d.q4 - d.v1 ^ 3 := rfl
      rw [this, hdq2, hdq3, hdq4, hdv1]
      ring
    have hscaled : (p : ℤ) ^ 10 * ((p : ℤ) ^ 2 * (-(pair.D : ℤ) * (Q 0 * Q 1 * Q 2 - V1 ^ 3) ^ 4)) =
        (p : ℤ) ^ 10 * polyP12 V1 (Q 0) (Q 1) (Q 2)
          ((Ftilde 0 : ℤ) * d.uF 0) ((Ftilde 1 : ℤ) * d.uF 1) ((Ftilde 2 : ℤ) * d.uF 2) := by
      calc (p : ℤ) ^ 10 * ((p : ℤ) ^ 2 * (-(pair.D : ℤ) * (Q 0 * Q 1 * Q 2 - V1 ^ 3) ^ 4))
          = -(pair.D : ℤ) * d.M1 ^ 4 := by rw [hdM1]; ring
        _ = polyP12 d.v1 d.q2 d.q3 d.q4 d.n2 d.n3 d.n4 := hrat
        _ = (p : ℤ) ^ 10 * polyP12 V1 (Q 0) (Q 1) (Q 2)
              ((Ftilde 0 : ℤ) * d.uF 0) ((Ftilde 1 : ℤ) * d.uF 1) ((Ftilde 2 : ℤ) * d.uF 2) := by
            rw [hdv1, hdq2, hdq3, hdq4, hdn2, hdn3, hdn4]
            dsimp only [polyP12]
            ring
    have hcancel := mul_left_cancel₀ (pow_ne_zero 10 hp_ne) hscaled
    have hdvdP : (p : ℤ) ∣ polyP12 V1 (Q 0) (Q 1) (Q 2)
        ((Ftilde 0 : ℤ) * d.uF 0) ((Ftilde 1 : ℤ) * d.uF 1) ((Ftilde 2 : ℤ) * d.uF 2) := by
      rw [← hcancel]
      exact ⟨(p : ℤ) * (-(pair.D : ℤ) * (Q 0 * Q 1 * Q 2 - V1 ^ 3) ^ 4), by ring⟩
    have hz : ((polyP12 V1 (Q 0) (Q 1) (Q 2)
        ((Ftilde 0 : ℤ) * d.uF 0) ((Ftilde 1 : ℤ) * d.uF 1) ((Ftilde 2 : ℤ) * d.uF 2) : ℤ) :
        ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvdP
    simpa [polyP12] using hz
  -- First prove min(b2, b3, b4) = 1
  have hnot_all_ge2 : ¬ (2 ≤ (S.tau p).b2 ∧ 2 ≤ (S.tau p).b3 ∧ 2 ≤ (S.tau p).b4) := by
    rintro ⟨h2, h3, h4⟩
    have h0 := hdatum pair0 d0 hd0
    have hQ0z : (Q 0 : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hQ_dvd_of_ge2 0 h2)
    have hQ1z : (Q 1 : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hQ_dvd_of_ge2 1 h3)
    have hQ2z : (Q 2 : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hQ_dvd_of_ge2 2 h4)
    have hP0 := h0.2
    rw [hQ0z, hQ1z, hQ2z] at hP0
    have hsimp : -(3 : ZMod p) * (V1 : ZMod p) ^ 4 *
        (((Ftilde 0 : ℤ) * d0.uF 0 : ℤ) : ZMod p) ^ 2 *
        (((Ftilde 1 : ℤ) * d0.uF 1 : ℤ) : ZMod p) ^ 2 *
        (((Ftilde 2 : ℤ) * d0.uF 2 : ℤ) : ZMod p) ^ 2 = 0 := by
      have : polyP12 (V1 : ZMod p) 0 0 0
          (((Ftilde 0 : ℤ) * d0.uF 0 : ℤ) : ZMod p)
          (((Ftilde 1 : ℤ) * d0.uF 1 : ℤ) : ZMod p)
          (((Ftilde 2 : ℤ) * d0.uF 2 : ℤ) : ZMod p) =
        -(3 : ZMod p) * (V1 : ZMod p) ^ 4 *
          (((Ftilde 0 : ℤ) * d0.uF 0 : ℤ) : ZMod p) ^ 2 *
          (((Ftilde 1 : ℤ) * d0.uF 1 : ℤ) : ZMod p) ^ 2 *
          (((Ftilde 2 : ℤ) * d0.uF 2 : ℤ) : ZMod p) ^ 2 := by
        dsimp only [polyP12]; ring
      rw [← this]
      exact hP0
    have h3ne : (3 : ZMod p) ≠ 0 := by
      intro h30
      have h3dvd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h30)
      have := Nat.le_of_dvd (by decide) h3dvd
      omega
    have hV1ne : (V1 : ZMod p) ≠ 0 := by
      intro h; exact hV1_ndvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
    have hXne : ∀ i : Fin 3, (((Ftilde i : ℤ) * d0.uF i : ℤ) : ZMod p) ≠ 0 := by
      intro i h; exact h0.1 i ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
    have hprod_ne : -(3 : ZMod p) * (V1 : ZMod p) ^ 4 *
        (((Ftilde 0 : ℤ) * d0.uF 0 : ℤ) : ZMod p) ^ 2 *
        (((Ftilde 1 : ℤ) * d0.uF 1 : ℤ) : ZMod p) ^ 2 *
        (((Ftilde 2 : ℤ) * d0.uF 2 : ℤ) : ZMod p) ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr h3ne)
        (pow_ne_zero 4 hV1ne)) (pow_ne_zero 2 (hXne 0)))
        (pow_ne_zero 2 (hXne 1))) (pow_ne_zero 2 (hXne 2))
    exact hprod_ne hsimp
  have hmin : min (S.tau p).b2 (min (S.tau p).b3 (S.tau p).b4) = 1 := by omega
  refine ⟨hmin, ?_⟩
  -- Helper for Case 1 (degree 6)
  have case_deg6 : (S.tau p).b2 = 1 → (S.tau p).b3 = 1 → (S.tau p).b4 = 1 →
      ∃ (Hp : MvPolynomial (Fin 3) ℤ) (dp : ℕ),
        Hp.IsHomogeneous dp ∧ (dp = 2 ∨ dp = 4 ∨ dp = 6) ∧
        MvPolynomial.map (Int.castRingHom (ZMod p)) Hp ≠ 0 ∧
        (∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K p],
          ∀ L : MvPolynomial (Fin 3) K, L.totalDegree = 1 →
            ¬ (L ∣ MvPolynomial.map (Int.castRingHom K) Hp)) ∧
        ∀ (pair : Rank2Pair) (d : Rank2Datum pair),
          d.Realizes g0 S v1 q2 q3 q4 → (p : ℤ) ∣ MvPolynomial.eval d.uF Hp := by
    intro h2 h3 h4
    let P := polyDeg6 V1 (Q 0) (Q 1) (Q 2)
    let c : Fin 3 → ℤ := fun i => (Ftilde i : ℤ)
    refine ⟨substPermScale 1 c P, 6, ?_⟩
    have hprops := substPermScale_props hp_prime P 6 1 c (isHomogeneous_polyDeg6 _ _ _ _)
      hFtilde_ndvd (by
        intro K _ _ _
        have hmap : MvPolynomial.map (Int.castRingHom K) P =
            polyP12 (MvPolynomial.C (V1 : K)) (MvPolynomial.C (Q 0 : K))
              (MvPolynomial.C (Q 1 : K)) (MvPolynomial.C (Q 2 : K))
              (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2) := by
          simp [P, polyDeg6, polyP12]
        rw [hmap]
        have hV1K : (V1 : K) ≠ 0 := by
          intro h; exact hV1_ndvd ((CharP.intCast_eq_zero_iff K p V1).mp h)
        have hQ0K : (Q 0 : K) ≠ 0 := by
          intro h; exact hQ_ndvd_of_eq1 0 h2 ((CharP.intCast_eq_zero_iff K p (Q 0)).mp h)
        have hQ1K : (Q 1 : K) ≠ 0 := by
          intro h; exact hQ_ndvd_of_eq1 1 h3 ((CharP.intCast_eq_zero_iff K p (Q 1)).mp h)
        have hQ2K : (Q 2 : K) ≠ 0 := by
          intro h; exact hQ_ndvd_of_eq1 2 h4 ((CharP.intCast_eq_zero_iff K p (Q 2)).mp h)
        have hneq : (Q 0 : K) * (Q 1 : K) * (Q 2 : K) ≠ (V1 : K) ^ 3 := by
          intro h
          apply hM1'_ndvd
          rw [← CharP.intCast_eq_zero_iff K p]
          push_cast
          exact sub_eq_zero.mpr h
        exact polyP12_no_linear_factor hp7 hV1K hQ0K hQ1K hQ2K hneq)
    refine ⟨hprops.1, Or.inr (Or.inr rfl), hprops.2.1, hprops.2.2, ?_⟩
    intro pair d hd
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, eval_substPermScale]
    have hev : MvPolynomial.eval (fun i => c i * d.uF ((1 : Equiv.Perm (Fin 3)) i)) P =
        polyP12 V1 (Q 0) (Q 1) (Q 2)
          ((Ftilde 0 : ℤ) * d.uF 0) ((Ftilde 1 : ℤ) * d.uF 1) ((Ftilde 2 : ℤ) * d.uF 2) := by
      simp [P, polyDeg6, polyP12, c]
    rw [hev]
    simpa [polyP12] using (hdatum pair d hd).2
  -- Helper for Case 2 (degree 4)
  have case_deg4 : ∀ (σ : Equiv.Perm (Fin 3)),
      (S.tau p).bF (σ 0) = 1 → (S.tau p).bF (σ 1) = 1 → 2 ≤ (S.tau p).bF (σ 2) →
      ∃ (Hp : MvPolynomial (Fin 3) ℤ) (dp : ℕ),
        Hp.IsHomogeneous dp ∧ (dp = 2 ∨ dp = 4 ∨ dp = 6) ∧
        MvPolynomial.map (Int.castRingHom (ZMod p)) Hp ≠ 0 ∧
        (∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K p],
          ∀ L : MvPolynomial (Fin 3) K, L.totalDegree = 1 →
            ¬ (L ∣ MvPolynomial.map (Int.castRingHom K) Hp)) ∧
        ∀ (pair : Rank2Pair) (d : Rank2Datum pair),
          d.Realizes g0 S v1 q2 q3 q4 → (p : ℤ) ∣ MvPolynomial.eval d.uF Hp := by
    intro σ hb0 hb1 hb2'
    let P := polyDeg4 V1 (Q (σ 0)) (Q (σ 1))
    let c : Fin 3 → ℤ := fun i => (Ftilde (σ i) : ℤ)
    refine ⟨substPermScale σ c P, 4, ?_⟩
    have hprops := substPermScale_props hp_prime P 4 σ c (isHomogeneous_polyDeg4 _ _ _)
      (fun i => hFtilde_ndvd (σ i)) (by
        intro K _ _ _
        have hmap : MvPolynomial.map (Int.castRingHom K) P =
            polyDeg4 (V1 : K) (Q (σ 0) : K) (Q (σ 1) : K) := by
          simp [P, polyDeg4]
        rw [hmap]
        have hV1K : (V1 : K) ≠ 0 := by
          intro h; exact hV1_ndvd ((CharP.intCast_eq_zero_iff K p V1).mp h)
        have hQ0K : (Q (σ 0) : K) ≠ 0 := by
          intro h; exact hQ_ndvd_of_eq1 (σ 0) hb0 ((CharP.intCast_eq_zero_iff K p (Q (σ 0))).mp h)
        have hQ1K : (Q (σ 1) : K) ≠ 0 := by
          intro h; exact hQ_ndvd_of_eq1 (σ 1) hb1 ((CharP.intCast_eq_zero_iff K p (Q (σ 1))).mp h)
        exact (family3_deg2_deg4_no_linear_factor hp7 (V1 : K) (Q (σ 0) : K) (Q (σ 1) : K)
          hV1K hQ0K hQ1K).2)
    refine ⟨hprops.1, Or.inr (Or.inl rfl), hprops.2.1, hprops.2.2, ?_⟩
    intro pair d hd
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, eval_substPermScale]
    have hd_res := hdatum pair d hd
    let Xz : Fin 3 → ZMod p := fun i => (((Ftilde i : ℤ) * d.uF i : ℤ) : ZMod p)
    let Qz : Fin 3 → ZMod p := fun i => (Q i : ZMod p)
    have hPperm : polyP12 (V1 : ZMod p) (Qz (σ 0)) (Qz (σ 1)) (Qz (σ 2))
        (Xz (σ 0)) (Xz (σ 1)) (Xz (σ 2)) = 0 := by
      rw [polyP12_perm (V1 : ZMod p) Qz Xz σ]
      exact hd_res.2
    have hQ2z : Qz (σ 2) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hQ_dvd_of_ge2 (σ 2) hb2')
    rw [hQ2z] at hPperm
    have hfac : Xz (σ 2) ^ 2 *
        ((MvPolynomial.eval (fun i => c i * d.uF (σ i)) P : ℤ) : ZMod p) = 0 := by
      have hid : polyP12 (V1 : ZMod p) (Qz (σ 0)) (Qz (σ 1)) 0
          (Xz (σ 0)) (Xz (σ 1)) (Xz (σ 2)) =
        Xz (σ 2) ^ 2 * ((MvPolynomial.eval (fun i => c i * d.uF (σ i)) P : ℤ) : ZMod p) := by
        simp only [P, polyDeg4, polyP12, c, Qz, Xz, map_sub, map_add, map_mul, map_pow,
          map_ofNat, MvPolynomial.eval_C, MvPolynomial.eval_X, Int.cast_sub, Int.cast_add,
          Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
        ring
      rw [← hid]
      exact hPperm
    have hX2ne : Xz (σ 2) ≠ 0 := by
      intro h
      exact hd_res.1 (σ 2) ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
    exact (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero 2 hX2ne)
  -- Helper for Case 3 (degree 2)
  have case_deg2 : ∀ (σ : Equiv.Perm (Fin 3)),
      (S.tau p).bF (σ 0) = 1 → 2 ≤ (S.tau p).bF (σ 1) → 2 ≤ (S.tau p).bF (σ 2) →
      ∃ (Hp : MvPolynomial (Fin 3) ℤ) (dp : ℕ),
        Hp.IsHomogeneous dp ∧ (dp = 2 ∨ dp = 4 ∨ dp = 6) ∧
        MvPolynomial.map (Int.castRingHom (ZMod p)) Hp ≠ 0 ∧
        (∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K p],
          ∀ L : MvPolynomial (Fin 3) K, L.totalDegree = 1 →
            ¬ (L ∣ MvPolynomial.map (Int.castRingHom K) Hp)) ∧
        ∀ (pair : Rank2Pair) (d : Rank2Datum pair),
          d.Realizes g0 S v1 q2 q3 q4 → (p : ℤ) ∣ MvPolynomial.eval d.uF Hp := by
    intro σ hb0 hb1' hb2'
    let P := polyDeg2 V1 (Q (σ 0))
    let c : Fin 3 → ℤ := fun i => (Ftilde (σ i) : ℤ)
    refine ⟨substPermScale σ c P, 2, ?_⟩
    have hprops := substPermScale_props hp_prime P 2 σ c (isHomogeneous_polyDeg2 _ _)
      (fun i => hFtilde_ndvd (σ i)) (by
        intro K _ _ _
        have hmap : MvPolynomial.map (Int.castRingHom K) P =
            polyDeg2 (V1 : K) (Q (σ 0) : K) := by
          simp [P, polyDeg2]
        rw [hmap]
        have hV1K : (V1 : K) ≠ 0 := by
          intro h; exact hV1_ndvd ((CharP.intCast_eq_zero_iff K p V1).mp h)
        have hQ0K : (Q (σ 0) : K) ≠ 0 := by
          intro h; exact hQ_ndvd_of_eq1 (σ 0) hb0 ((CharP.intCast_eq_zero_iff K p (Q (σ 0))).mp h)
        exact (family3_deg2_deg4_no_linear_factor hp7 (V1 : K) (Q (σ 0) : K) (1 : K)
          hV1K hQ0K one_ne_zero).1)
    refine ⟨hprops.1, Or.inl rfl, hprops.2.1, hprops.2.2, ?_⟩
    intro pair d hd
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, eval_substPermScale]
    have hd_res := hdatum pair d hd
    let Xz : Fin 3 → ZMod p := fun i => (((Ftilde i : ℤ) * d.uF i : ℤ) : ZMod p)
    let Qz : Fin 3 → ZMod p := fun i => (Q i : ZMod p)
    have hPperm : polyP12 (V1 : ZMod p) (Qz (σ 0)) (Qz (σ 1)) (Qz (σ 2))
        (Xz (σ 0)) (Xz (σ 1)) (Xz (σ 2)) = 0 := by
      rw [polyP12_perm (V1 : ZMod p) Qz Xz σ]
      exact hd_res.2
    have hQ1z : Qz (σ 1) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hQ_dvd_of_ge2 (σ 1) hb1')
    have hQ2z : Qz (σ 2) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hQ_dvd_of_ge2 (σ 2) hb2')
    rw [hQ1z, hQ2z] at hPperm
    have hfac : ((V1 : ZMod p) ^ 3 * Xz (σ 1) ^ 2 * Xz (σ 2) ^ 2) *
        ((MvPolynomial.eval (fun i => c i * d.uF (σ i)) P : ℤ) : ZMod p) = 0 := by
      have hid : polyP12 (V1 : ZMod p) (Qz (σ 0)) 0 0
          (Xz (σ 0)) (Xz (σ 1)) (Xz (σ 2)) =
        ((V1 : ZMod p) ^ 3 * Xz (σ 1) ^ 2 * Xz (σ 2) ^ 2) *
          ((MvPolynomial.eval (fun i => c i * d.uF (σ i)) P : ℤ) : ZMod p) := by
        simp only [P, polyDeg2, polyP12, c, Qz, Xz, map_sub, map_mul, map_pow,
          map_ofNat, MvPolynomial.eval_C, MvPolynomial.eval_X, Int.cast_sub,
          Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
        ring
      rw [← hid]
      exact hPperm
    have hV1ne : (V1 : ZMod p) ≠ 0 := by
      intro h; exact hV1_ndvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
    have hX1ne : Xz (σ 1) ≠ 0 := by
      intro h; exact hd_res.1 (σ 1) ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
    have hX2ne : Xz (σ 2) ≠ 0 := by
      intro h; exact hd_res.1 (σ 2) ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
    have hpre_ne : (V1 : ZMod p) ^ 3 * Xz (σ 1) ^ 2 * Xz (σ 2) ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero 3 hV1ne) (pow_ne_zero 2 hX1ne))
        (pow_ne_zero 2 hX2ne)
    exact (mul_eq_zero.mp hfac).resolve_left hpre_ne
  -- Case split on (b2 = 1, b3 = 1, b4 = 1)
  by_cases h0 : (S.tau p).b2 = 1 <;>
  by_cases h1 : (S.tau p).b3 = 1 <;>
  by_cases h2 : (S.tau p).b4 = 1
  · exact case_deg6 h0 h1 h2
  · exact case_deg4 1 h0 h1 (by simp; omega)
  · exact case_deg4 (Equiv.swap 1 2) (by simp [Equiv.swap_apply_def, h0])
      (by simp [h2]) (by simp; omega)
  · exact case_deg2 1 h0 (by simp; omega) (by simp; omega)
  · exact case_deg4 (Equiv.swap 0 2) (by simp [h2])
      (by simp [Equiv.swap_apply_def, h1]) (by simp; omega)
  · exact case_deg2 (Equiv.swap 0 1) (by simp [h1])
      (by simp; omega) (by simp [Equiv.swap_apply_def]; omega)
  · exact case_deg2 (Equiv.swap 0 2) (by simp [h2])
      (by simp [Equiv.swap_apply_def]; omega) (by simp; omega)
  · exfalso; omega

end Cl3SecondMoment
end
