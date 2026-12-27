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

set_option autoImplicit false
set_option maxHeartbeats 1000000
open Real

noncomputable section
namespace Cl3SecondMoment

private lemma isHomogeneous_finset_sum {R σ ι : Type*} [CommSemiring R]
    (t : Finset ι) (g : ι → MvPolynomial σ R) (d : ℕ)
    (hg : ∀ i ∈ t, (g i).IsHomogeneous d) :
    (∑ i ∈ t, g i).IsHomogeneous d := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using MvPolynomial.isHomogeneous_zero σ R d
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih (fun i hi => hg i (Finset.mem_insert_of_mem hi)))

private lemma isHomogeneous_finset_prod {R σ ι : Type*} [CommSemiring R]
    (t : Finset ι) (g : ι → MvPolynomial σ R) (deg : ι → ℕ)
    (hg : ∀ i ∈ t, (g i).IsHomogeneous (deg i)) :
    (∏ i ∈ t, g i).IsHomogeneous (∑ i ∈ t, deg i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using MvPolynomial.isHomogeneous_one σ R
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).mul
      (ih (fun i hi => hg i (Finset.mem_insert_of_mem hi)))

private lemma isHomogeneous_support_sum {R σ : Type*} [CommSemiring R]
    {P : MvPolynomial σ R} {d : ℕ} (hP : P.IsHomogeneous d)
    {s : σ →₀ ℕ} (hs : s ∈ P.support) :
    ∑ i ∈ s.support, s i = d := by
  have h := hP (MvPolynomial.mem_support_iff.mp hs)
  simpa [Finsupp.weight_apply, Finsupp.linearCombination_apply, Finsupp.sum] using h

private lemma isHomogeneous_bind₁ {R σ τ : Type*} [CommSemiring R]
    {f : σ → MvPolynomial τ R} (hf : ∀ i, (f i).IsHomogeneous 1)
    {P : MvPolynomial σ R} {d : ℕ} (hP : P.IsHomogeneous d) :
    (MvPolynomial.bind₁ f P).IsHomogeneous d := by
  rw [P.as_sum, map_sum]
  apply isHomogeneous_finset_sum
  intro s hs
  rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.bind₁_C_right]
  have hprod : MvPolynomial.bind₁ f (s.prod fun n e => MvPolynomial.X n ^ e) =
      ∏ n ∈ s.support, (f n) ^ (s n) := by
    rw [Finsupp.prod, map_prod]
    refine Finset.prod_congr rfl fun n _ => ?_
    rw [map_pow, MvPolynomial.bind₁_X_right]
  rw [hprod]
  have hdeg : 0 + ∑ n ∈ s.support, 1 * s n = d := by
    simpa using isHomogeneous_support_sum hP hs
  rw [← hdeg]
  exact (MvPolynomial.isHomogeneous_C τ (P.coeff s)).mul
    (isHomogeneous_finset_prod s.support (fun n => (f n) ^ (s n)) (fun n => 1 * s n)
      (fun n _ => (hf n).pow (s n)))

private def linSubst {R : Type*} [CommSemiring R] (M : Matrix (Fin 3) (Fin 3) R) :
    MvPolynomial (Fin 3) R →ₐ[R] MvPolynomial (Fin 3) R :=
  MvPolynomial.bind₁
    (fun i : Fin 3 =>
      ∑ j : Fin 3, MvPolynomial.C (M i j) *
        (MvPolynomial.X j : MvPolynomial (Fin 3) R))

private lemma linSubst_C {R : Type*} [CommSemiring R] (M : Matrix (Fin 3) (Fin 3) R)
    (a : R) :
    linSubst M (MvPolynomial.C a) = MvPolynomial.C a := by
  simp [linSubst]

private lemma linSubst_X {R : Type*} [CommSemiring R] (M : Matrix (Fin 3) (Fin 3) R)
    (i : Fin 3) :
    linSubst M (MvPolynomial.X i) =
      ∑ j : Fin 3, MvPolynomial.C (M i j) * MvPolynomial.X j := by
  simp [linSubst]

private lemma linSubst_one {R : Type*} [CommSemiring R] (P : MvPolynomial (Fin 3) R) :
    linSubst (1 : Matrix (Fin 3) (Fin 3) R) P = P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [linSubst]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, hp, linSubst_X]
    have hX : (∑ j : Fin 3, MvPolynomial.C ((1 : Matrix (Fin 3) (Fin 3) R) i j) *
        MvPolynomial.X j) = MvPolynomial.X i := by
      simp [Matrix.one_apply]
    rw [hX]

private lemma linSubst_comp {R : Type*} [CommSemiring R]
    (M N : Matrix (Fin 3) (Fin 3) R) (P : MvPolynomial (Fin 3) R) :
    linSubst N (linSubst M P) = linSubst (M * N) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [linSubst]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    have hX : linSubst N (linSubst M (MvPolynomial.X i)) =
        linSubst (M * N) (MvPolynomial.X i) := by
      rw [linSubst_X, linSubst_X, map_sum]
      calc
        ∑ j : Fin 3, linSubst N (MvPolynomial.C (M i j) * MvPolynomial.X j)
            = ∑ j : Fin 3, MvPolynomial.C (M i j) *
                ∑ k : Fin 3, MvPolynomial.C (N j k) * MvPolynomial.X k := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [map_mul, linSubst_C, linSubst_X]
        _ = ∑ j : Fin 3, ∑ k : Fin 3,
                MvPolynomial.C (M i j * N j k) * MvPolynomial.X k := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [← mul_assoc, ← map_mul]
        _ = ∑ k : Fin 3, ∑ j : Fin 3,
                MvPolynomial.C (M i j * N j k) * MvPolynomial.X k := Finset.sum_comm
        _ = ∑ k : Fin 3, MvPolynomial.C ((M * N) i k) * MvPolynomial.X k := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [← Finset.sum_mul, ← map_sum, Matrix.mul_apply]
    simp only [map_mul, hp, hX]

private lemma map_linSubst {R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (M : Matrix (Fin 3) (Fin 3) R) (P : MvPolynomial (Fin 3) R) :
    MvPolynomial.map φ (linSubst M P) =
      linSubst (M.map φ) (MvPolynomial.map φ P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [linSubst]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    have hX : MvPolynomial.map φ (linSubst M (MvPolynomial.X i)) =
        linSubst (M.map φ) (MvPolynomial.X i) := by
      rw [linSubst_X, linSubst_X, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, MvPolynomial.map_C, MvPolynomial.map_X, Matrix.map_apply]
    simp only [map_mul, MvPolynomial.map_X, hp, hX]

private lemma matrix_map_mul {R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (M N : Matrix (Fin 3) (Fin 3) R) :
    M.map φ * N.map φ = (M * N).map φ := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.map_apply, map_sum, map_mul]

private lemma matrix_map_one {R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) :
    (1 : Matrix (Fin 3) (Fin 3) R).map φ = 1 := by
  ext i j
  simp only [Matrix.map_apply, Matrix.one_apply]
  split_ifs <;> simp

private lemma isHomogeneous_linSubst {R : Type*} [CommSemiring R]
    (M : Matrix (Fin 3) (Fin 3) R) {P : MvPolynomial (Fin 3) R} {d : ℕ}
    (hP : P.IsHomogeneous d) :
    (linSubst M P).IsHomogeneous d := by
  apply isHomogeneous_bind₁ _ hP
  intro i
  apply isHomogeneous_finset_sum
  intro j _
  have h1 : (MvPolynomial.C (M i j) * (MvPolynomial.X j : MvPolynomial (Fin 3) R)).IsHomogeneous
      (0 + 1) :=
    (MvPolynomial.isHomogeneous_C (Fin 3) (M i j)).mul (MvPolynomial.isHomogeneous_X R j)
  simpa using h1

private lemma eval₂_bind₁_eq {R S σ τ : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (h : τ → S) (g : σ → MvPolynomial τ R) (P : MvPolynomial σ R) :
    MvPolynomial.eval₂ φ h (MvPolynomial.bind₁ g P) =
      MvPolynomial.eval₂ φ (fun i => MvPolynomial.eval₂ φ h (g i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp => simp [map_mul, hp]

private lemma eval₂_finset_sum {R S σ ι : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (g : σ → S) (t : Finset ι) (f : ι → MvPolynomial σ R) :
    MvPolynomial.eval₂ φ g (∑ i ∈ t, f i) = ∑ i ∈ t, MvPolynomial.eval₂ φ g (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma eval₂_finset_prod {R S σ ι : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (g : σ → S) (t : Finset ι) (f : ι → MvPolynomial σ R) :
    MvPolynomial.eval₂ φ g (∏ i ∈ t, f i) = ∏ i ∈ t, MvPolynomial.eval₂ φ g (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.prod_insert ha, ih]

private lemma poly_eval_eval₂_eq {R σ : Type*} [CommSemiring R]
    (g : σ → Polynomial R) (P : MvPolynomial σ R) (x : R) :
    Polynomial.eval x (MvPolynomial.eval₂ Polynomial.C g P) =
      MvPolynomial.eval (fun i => Polynomial.eval x (g i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp => simp [map_mul, hp]

private lemma eval₂_C_vec_eq_sum {R : Type*} [CommSemiring R]
    (F : MvPolynomial (Fin 3) R) (x₂ x₃ : R) :
    MvPolynomial.eval₂ (Polynomial.C : R →+* Polynomial R)
        ![(Polynomial.X : Polynomial R), Polynomial.C x₂, Polynomial.C x₃] F =
      ∑ s ∈ F.support,
        Polynomial.C (F.coeff s * x₂ ^ (s 1) * x₃ ^ (s 2)) *
          Polynomial.X ^ (s 0) := by
  conv_lhs => rw [F.as_sum]
  rw [eval₂_finset_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [MvPolynomial.monomial_eq, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _), eval₂_finset_prod, Fin.prod_univ_three]
  simp [MvPolynomial.eval₂_pow]
  ring

private lemma X2_dvd_of_eval_X_one_zero_eq_zero {R : Type*} [CommRing R]
    {G : MvPolynomial (Fin 3) R} {d : ℕ} (hG_hom : G.IsHomogeneous d)
    (hG_zero :
      MvPolynomial.eval₂ (Polynomial.C : R →+* Polynomial R)
        ![(Polynomial.X : Polynomial R), Polynomial.C 1, Polynomial.C 0] G = 0) :
    MvPolynomial.X 2 ∣ G := by
  have hpos : ∀ s ∈ G.support, 1 ≤ s 2 := by
    intro s hs
    by_contra hlt
    have hs2 : s 2 = 0 := by omega
    have hcoeff :
        (MvPolynomial.eval₂ (Polynomial.C : R →+* Polynomial R)
          ![(Polynomial.X : Polynomial R), Polynomial.C 1, Polynomial.C 0] G).coeff (s 0) =
          G.coeff s := by
      rw [eval₂_C_vec_eq_sum, Polynomial.finsetSum_coeff]
      rw [Finset.sum_eq_single s]
      · simp [hs2]
      · intro t ht hts
        rw [Polynomial.coeff_C_mul_X_pow]
        split_ifs with h0
        · have ht2 : t 2 ≠ 0 := by
            intro ht20
            apply hts
            have hsum_s : s 0 + s 1 + s 2 = d := by
              have h := isHomogeneous_support_sum hG_hom hs
              have h' : ∑ i ∈ s.support, s i = ∑ i : Fin 3, s i :=
                Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by simpa using hi)
              rw [h', Fin.sum_univ_three] at h
              exact h
            have hsum_t : t 0 + t 1 + t 2 = d := by
              have h := isHomogeneous_support_sum hG_hom ht
              have h' : ∑ i ∈ t.support, t i = ∑ i : Fin 3, t i :=
                Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by simpa using hi)
              rw [h', Fin.sum_univ_three] at h
              exact h
            ext i
            fin_cases i <;> simp <;> omega
          simp [zero_pow ht2]
        · rfl
      · intro hnot
        exact absurd hs hnot
    rw [hG_zero, Polynomial.coeff_zero] at hcoeff
    exact MvPolynomial.mem_support_iff.mp hs hcoeff.symm
  rw [G.as_sum]
  apply Finset.dvd_sum
  intro s hs
  have hs2 : 1 ≤ s 2 := hpos s hs
  refine ⟨MvPolynomial.monomial (s - Finsupp.single 2 1) (G.coeff s), ?_⟩
  rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
  have hadd : Finsupp.single (2 : Fin 3) 1 + (s - Finsupp.single 2 1) = s := by
    ext i
    simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
    by_cases hi : (2 : Fin 3) = i
    · subst hi; simp; omega
    · simp [hi]
  rw [hadd]

theorem ternary_no_lin_factor_roots
    (p : ℕ) [Fact p.Prime]
    (F : MvPolynomial (Fin 3) (ZMod p)) (d : ℕ)
    (hF_ne : F ≠ 0) (hF_hom : F.IsHomogeneous d) (hd : 1 ≤ d)
    (hF_no_lin : ∀ L : MvPolynomial (Fin 3) (AlgebraicClosure (ZMod p)),
      L ≠ 0 → L.IsHomogeneous 1 →
        ¬ L ∣ MvPolynomial.map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) F) :
    (∀ A : Matrix.GeneralLinearGroup (Fin 3) (ZMod p),
      let FA : MvPolynomial (Fin 3) (ZMod p) :=
        MvPolynomial.bind₁
          (fun i : Fin 3 =>
            ∑ j : Fin 3, MvPolynomial.C (A.val i j) *
              (MvPolynomial.X j : MvPolynomial (Fin 3) (ZMod p))) F
      FA ≠ 0 ∧ FA.IsHomogeneous d ∧
        ∀ L : MvPolynomial (Fin 3) (AlgebraicClosure (ZMod p)),
          L ≠ 0 → L.IsHomogeneous 1 →
            ¬ L ∣ MvPolynomial.map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) FA) ∧
    (∀ x₂ x₃ : ZMod p, (x₂, x₃) ≠ (0, 0) →
      let f : Polynomial (ZMod p) :=
        MvPolynomial.eval₂ (Polynomial.C : ZMod p →+* Polynomial (ZMod p))
          ![(Polynomial.X : Polynomial (ZMod p)), Polynomial.C x₂, Polynomial.C x₃] F
      f ≠ 0 ∧ f.natDegree ≤ d ∧
        (Finset.filter (fun x₁ : ZMod p => MvPolynomial.eval ![x₁, x₂, x₃] F = 0)
          Finset.univ).card ≤ d) ∧
    (let F₀ : MvPolynomial (Fin 2) (ZMod p) :=
      MvPolynomial.bind₁
        ![(MvPolynomial.X 0 : MvPolynomial (Fin 2) (ZMod p)), MvPolynomial.X 1, 0] F
    F₀ ≠ 0 ∧ F₀.IsHomogeneous d ∧
      ∀ x₂ : ZMod p, x₂ ≠ 0 →
        (Finset.filter (fun x₁ : ZMod p => MvPolynomial.eval ![x₁, x₂, 0] F = 0)
          Finset.univ).card ≤ d) := by
  let ι : ZMod p →+* AlgebraicClosure (ZMod p) :=
    algebraMap (ZMod p) (AlgebraicClosure (ZMod p))
  -- Part (1)
  have hpart1 : ∀ A : Matrix.GeneralLinearGroup (Fin 3) (ZMod p),
      let FA : MvPolynomial (Fin 3) (ZMod p) :=
        MvPolynomial.bind₁
          (fun i : Fin 3 =>
            ∑ j : Fin 3, MvPolynomial.C (A.val i j) *
              (MvPolynomial.X j : MvPolynomial (Fin 3) (ZMod p))) F
      FA ≠ 0 ∧ FA.IsHomogeneous d ∧
        ∀ L : MvPolynomial (Fin 3) (AlgebraicClosure (ZMod p)),
          L ≠ 0 → L.IsHomogeneous 1 →
            ¬ L ∣ MvPolynomial.map ι FA := by
    intro A
    dsimp only
    change linSubst A.val F ≠ 0 ∧ (linSubst A.val F).IsHomogeneous d ∧
      ∀ L : MvPolynomial (Fin 3) (AlgebraicClosure (ZMod p)),
        L ≠ 0 → L.IsHomogeneous 1 → ¬ L ∣ MvPolynomial.map ι (linSubst A.val F)
    refine ⟨?_, isHomogeneous_linSubst A.val hF_hom, ?_⟩
    · intro hzero
      apply hF_ne
      calc
        F = linSubst (1 : Matrix (Fin 3) (Fin 3) (ZMod p)) F := (linSubst_one F).symm
        _ = linSubst (A.val * A.inv) F := by rw [A.val_inv]
        _ = linSubst A.inv (linSubst A.val F) := (linSubst_comp A.val A.inv F).symm
        _ = 0 := by rw [hzero, map_zero]
    · intro L hL_ne hL_hom hL_dvd
      rcases hL_dvd with ⟨Q, hQ⟩
      have hmul1 : A.val.map ι * A.inv.map ι = 1 := by
        rw [matrix_map_mul, A.val_inv, matrix_map_one]
      have hmul2 : A.inv.map ι * A.val.map ι = 1 := by
        rw [matrix_map_mul, A.inv_val, matrix_map_one]
      let L' : MvPolynomial (Fin 3) (AlgebraicClosure (ZMod p)) :=
        linSubst (A.inv.map ι) L
      have hL'_ne : L' ≠ 0 := by
        intro h0
        apply hL_ne
        calc
          L = linSubst 1 L := (linSubst_one L).symm
          _ = linSubst (A.inv.map ι * A.val.map ι) L := by rw [hmul2]
          _ = linSubst (A.val.map ι) L' := (linSubst_comp (A.inv.map ι) (A.val.map ι) L).symm
          _ = 0 := by rw [h0, map_zero]
      have hL'_hom : L'.IsHomogeneous 1 := isHomogeneous_linSubst (A.inv.map ι) hL_hom
      have hL'_dvd : L' ∣ MvPolynomial.map ι F := by
        refine ⟨linSubst (A.inv.map ι) Q, ?_⟩
        calc
          MvPolynomial.map ι F = linSubst 1 (MvPolynomial.map ι F) := (linSubst_one _).symm
          _ = linSubst (A.val.map ι * A.inv.map ι) (MvPolynomial.map ι F) := by rw [hmul1]
          _ = linSubst (A.inv.map ι) (linSubst (A.val.map ι) (MvPolynomial.map ι F)) :=
              (linSubst_comp _ _ _).symm
          _ = linSubst (A.inv.map ι) (MvPolynomial.map ι (linSubst A.val F)) := by
              rw [map_linSubst]
          _ = linSubst (A.inv.map ι) (L * Q) := by rw [hQ]
          _ = L' * linSubst (A.inv.map ι) Q := map_mul _ L Q
      exact hF_no_lin L' hL'_ne hL'_hom hL'_dvd
  -- Part (2)
  have hpart2 : ∀ x₂ x₃ : ZMod p, (x₂, x₃) ≠ (0, 0) →
      let f : Polynomial (ZMod p) :=
        MvPolynomial.eval₂ (Polynomial.C : ZMod p →+* Polynomial (ZMod p))
          ![(Polynomial.X : Polynomial (ZMod p)), Polynomial.C x₂, Polynomial.C x₃] F
      f ≠ 0 ∧ f.natDegree ≤ d ∧
        (Finset.filter (fun x₁ : ZMod p => MvPolynomial.eval ![x₁, x₂, x₃] F = 0)
          Finset.univ).card ≤ d := by
    intro x₂ x₃ hx
    dsimp only
    set f : Polynomial (ZMod p) :=
      MvPolynomial.eval₂ (Polynomial.C : ZMod p →+* Polynomial (ZMod p))
        ![(Polynomial.X : Polynomial (ZMod p)), Polynomial.C x₂, Polynomial.C x₃] F
    have hf_ne : f ≠ 0 := by
      intro hf0
      have hgl : ∃ A : Matrix.GeneralLinearGroup (Fin 3) (ZMod p),
          MvPolynomial.eval₂ (Polynomial.C : ZMod p →+* Polynomial (ZMod p))
            ![(Polynomial.X : Polynomial (ZMod p)), Polynomial.C 1, Polynomial.C 0]
            (linSubst A.val F) = f := by
        by_cases hx₂ : x₂ = 0
        · subst hx₂
          have hx₃ : x₃ ≠ 0 := fun h3 => hx (Prod.ext rfl h3)
          let M : Matrix (Fin 3) (Fin 3) (ZMod p) :=
            ![![1, 0, 0], ![0, 0, 1], ![0, x₃, 0]]
          let N : Matrix (Fin 3) (Fin 3) (ZMod p) :=
            ![![1, 0, 0], ![0, 0, x₃⁻¹], ![0, 1, 0]]
          have hMN : M * N = 1 := by
            ext i j
            rw [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_three]
            fin_cases i <;> fin_cases j <;> simp [M, N, mul_inv_cancel₀ hx₃]
          have hNM : N * M = 1 := by
            ext i j
            rw [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_three]
            fin_cases i <;> fin_cases j <;> simp [M, N, inv_mul_cancel₀ hx₃]
          refine ⟨⟨M, N, hMN, hNM⟩, ?_⟩
          rw [linSubst, eval₂_bind₁_eq]
          congr 1
          ext i
          fin_cases i <;> simp [M, Fin.sum_univ_three]
        · let M : Matrix (Fin 3) (Fin 3) (ZMod p) :=
            ![![1, 0, 0], ![0, x₂, 0], ![0, x₃, 1]]
          let N : Matrix (Fin 3) (Fin 3) (ZMod p) :=
            ![![1, 0, 0], ![0, x₂⁻¹, 0], ![0, -x₃ * x₂⁻¹, 1]]
          have hMN : M * N = 1 := by
            ext i j
            rw [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_three]
            fin_cases i <;> fin_cases j <;> simp [M, N, mul_inv_cancel₀ hx₂]
          have hNM : N * M = 1 := by
            ext i j
            rw [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_three]
            fin_cases i <;> fin_cases j <;>
              simp [M, N, mul_assoc, inv_mul_cancel₀ hx₂]
          refine ⟨⟨M, N, hMN, hNM⟩, ?_⟩
          rw [linSubst, eval₂_bind₁_eq]
          congr 1
          ext i
          fin_cases i <;> simp [M, Fin.sum_univ_three]
      rcases hgl with ⟨A, hA⟩
      rcases hpart1 A with ⟨_, hFA_hom, hFA_no_lin⟩
      have hX2_dvd : MvPolynomial.X 2 ∣ linSubst A.val F :=
        X2_dvd_of_eval_X_one_zero_eq_zero hFA_hom (by rw [hA, hf0])
      rcases hX2_dvd with ⟨Q, hQ⟩
      have hX2_dvd_map :
          (MvPolynomial.X 2 : MvPolynomial (Fin 3) (AlgebraicClosure (ZMod p))) ∣
            MvPolynomial.map ι (linSubst A.val F) := by
        refine ⟨MvPolynomial.map ι Q, ?_⟩
        rw [hQ, map_mul, MvPolynomial.map_X]
      exact hFA_no_lin (MvPolynomial.X 2) (MvPolynomial.X_ne_zero 2)
        (MvPolynomial.isHomogeneous_X _ 2) hX2_dvd_map
    have hf_deg : f.natDegree ≤ d := by
      rw [show f = ∑ s ∈ F.support,
          Polynomial.C (F.coeff s * x₂ ^ (s 1) * x₃ ^ (s 2)) *
            Polynomial.X ^ (s 0) from eval₂_C_vec_eq_sum F x₂ x₃]
      apply Polynomial.natDegree_sum_le_of_forall_le
      intro s hs
      have hs0 : s 0 ≤ d := by
        have h := isHomogeneous_support_sum hF_hom hs
        have h' : ∑ i ∈ s.support, s i = ∑ i : Fin 3, s i :=
          Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by simpa using hi)
        rw [h', Fin.sum_univ_three] at h
        omega
      exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans hs0
    have hf_card :
        (Finset.filter (fun x₁ : ZMod p => MvPolynomial.eval ![x₁, x₂, x₃] F = 0)
          Finset.univ).card ≤ d := by
      have hsub :
          Finset.filter (fun x₁ : ZMod p => MvPolynomial.eval ![x₁, x₂, x₃] F = 0) Finset.univ ⊆
            f.roots.toFinset := by
        intro x₁ hx₁
        rw [Finset.mem_filter] at hx₁
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hf_ne, Polynomial.IsRoot]
        have hev : Polynomial.eval x₁ f = MvPolynomial.eval ![x₁, x₂, x₃] F := by
          rw [poly_eval_eval₂_eq]
          have hvec : (fun i : Fin 3 => Polynomial.eval x₁
              (![(Polynomial.X : Polynomial (ZMod p)), Polynomial.C x₂, Polynomial.C x₃] i)) =
              ![x₁, x₂, x₃] := by
            ext i
            fin_cases i <;> simp
          rw [hvec]
        rw [hev, hx₁.2]
      calc
        (Finset.filter (fun x₁ : ZMod p => MvPolynomial.eval ![x₁, x₂, x₃] F = 0)
            Finset.univ).card
            ≤ f.roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ f.roots.card := Multiset.toFinset_card_le _
        _ ≤ f.natDegree := Polynomial.card_roots' f
        _ ≤ d := hf_deg
    exact ⟨hf_ne, hf_deg, hf_card⟩
  -- Part (3)
  refine ⟨hpart1, hpart2, ?_⟩
  dsimp only
  set F₀ : MvPolynomial (Fin 2) (ZMod p) :=
    MvPolynomial.bind₁
      ![(MvPolynomial.X 0 : MvPolynomial (Fin 2) (ZMod p)), MvPolynomial.X 1, 0] F
  refine ⟨?_, ?_, ?_⟩
  · intro hF₀
    have h10 : ((1 : ZMod p), (0 : ZMod p)) ≠ (0, 0) := by
      intro h
      exact one_ne_zero (congr_arg Prod.fst h)
    have hf10_ne := (hpart2 1 0 h10).1
    apply hf10_ne
    have heq :
        MvPolynomial.eval₂ (Polynomial.C : ZMod p →+* Polynomial (ZMod p))
          ![(Polynomial.X : Polynomial (ZMod p)), Polynomial.C 1, Polynomial.C 0] F =
        MvPolynomial.eval₂ (Polynomial.C : ZMod p →+* Polynomial (ZMod p))
          ![(Polynomial.X : Polynomial (ZMod p)), 1] F₀ := by
      rw [show F₀ = MvPolynomial.bind₁
            ![(MvPolynomial.X 0 : MvPolynomial (Fin 2) (ZMod p)), MvPolynomial.X 1, 0] F from rfl,
          eval₂_bind₁_eq]
      congr 1
      ext i
      fin_cases i <;> simp
    rw [heq, hF₀]
    simp
  · apply isHomogeneous_bind₁ _ hF_hom
    intro i
    fin_cases i
    · simpa using MvPolynomial.isHomogeneous_X (ZMod p) (0 : Fin 2)
    · simpa using MvPolynomial.isHomogeneous_X (ZMod p) (1 : Fin 2)
    · simpa using MvPolynomial.isHomogeneous_zero (Fin 2) (ZMod p) 1
  · intro x₂ hx₂
    have hx : (x₂, (0 : ZMod p)) ≠ (0, 0) := by
      intro h
      exact hx₂ (congr_arg Prod.fst h)
    exact (hpart2 x₂ 0 hx).2.2

end Cl3SecondMoment
end
