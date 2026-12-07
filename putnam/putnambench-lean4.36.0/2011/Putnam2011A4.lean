import Mathlib

open Topology Filter Matrix

abbrev putnam_2011_a4_solution : Set ℕ := {n | Odd n}
-- {n : ℕ | Odd n}

private lemma putnam_2011_a4_zmod_two_int_even {z : ℤ} (h : Even z) :
    (z : ZMod 2) = 0 := by
  rcases h with ⟨k, hk⟩
  rw [hk, Int.cast_add]
  change (k : ZMod 2) + (k : ZMod 2) = 0
  rw [← two_mul, show (2 : ZMod 2) = 0 by decide]
  simp

private lemma putnam_2011_a4_zmod_two_int_odd {z : ℤ} (h : Odd z) :
    (z : ZMod 2) = 1 := by
  rcases h with ⟨k, hk⟩
  rw [hk, Int.cast_add, Int.cast_mul]
  change (2 : ZMod 2) * (k : ZMod 2) + 1 = 1
  rw [show (2 : ZMod 2) = 0 by decide]
  simp

private lemma putnam_2011_a4_zmod_two_mul_self (x : ZMod 2) : x * x = x := by
  fin_cases x <;> rfl

private lemma putnam_2011_a4_cast_dot {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n) :
    (((A i) ⬝ᵥ (A j) : ℤ) : ZMod 2) =
      ((fun k => (A i k : ZMod 2)) ⬝ᵥ (fun k => (A j k : ZMod 2))) := by
  simp [dotProduct]

private def putnam_2011_a4_matrix (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => if i = j then 0 else 1

private lemma putnam_2011_a4_one_erased_card {n : ℕ} (r : Fin n) :
    (Finset.univ.filter fun x : Fin n => r ≠ x).card = n - 1 := by
  have hfilter : (Finset.univ.filter fun x : Fin n => r ≠ x) = Finset.univ.erase r := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    constructor
    · intro h
      exact ⟨fun hx => h hx.symm, trivial⟩
    · intro h
      exact fun hx => h.1 hx.symm
  rw [hfilter, Finset.card_erase_of_mem]
  · simp
  · simp

private lemma putnam_2011_a4_two_erased_card {n : ℕ} {r1 r2 : Fin n} (hne : r1 ≠ r2) :
    (Finset.univ.filter fun x : Fin n => r1 ≠ x ∧ r2 ≠ x).card = n - 2 := by
  have hfilter : (Finset.univ.filter fun x : Fin n => r1 ≠ x ∧ r2 ≠ x) =
      (Finset.univ.erase r1).erase r2 := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    constructor
    · intro h
      exact ⟨fun hx => h.2 hx.symm, ⟨fun hx => h.1 hx.symm, trivial⟩⟩
    · intro h
      exact ⟨fun hx => h.2.1 hx.symm, fun hx => h.1 hx.symm⟩
  rw [hfilter, Finset.card_erase_of_mem]
  · rw [Finset.card_erase_of_mem]
    · simp
      omega
    · simp
  · simp [hne.symm]

private lemma putnam_2011_a4_self_dot {n : ℕ} (r : Fin n) :
    (putnam_2011_a4_matrix n r) ⬝ᵥ (putnam_2011_a4_matrix n r) =
      (((n - 1 : ℕ) : ℤ)) := by
  unfold putnam_2011_a4_matrix
  calc
    ((fun j : Fin n => if r = j then (0 : ℤ) else 1) ⬝ᵥ
        (fun j : Fin n => if r = j then (0 : ℤ) else 1))
        = ∑ x : Fin n, if r = x then (0 : ℤ) else 1 := by
          simp [dotProduct]
          apply Finset.sum_congr rfl
          intro x _
          by_cases h : r = x <;> simp [h]
    _ = (((Finset.univ.filter fun x : Fin n => r ≠ x).card : ℕ) : ℤ) := by
      calc
        (∑ x : Fin n, if r = x then (0 : ℤ) else 1)
            = ∑ x : Fin n, if r ≠ x then (1 : ℤ) else 0 := by
              apply Finset.sum_congr rfl
              intro x _
              by_cases h : r = x <;> simp [h]
        _ = (((Finset.univ.filter fun x : Fin n => r ≠ x).card : ℕ) : ℤ) := by
          simpa using
            (Finset.sum_boole (R := ℤ) (fun x : Fin n => r ≠ x) Finset.univ)
    _ = (((n - 1 : ℕ) : ℤ)) := by rw [putnam_2011_a4_one_erased_card r]

private lemma putnam_2011_a4_off_dot {n : ℕ} {r1 r2 : Fin n} (hne : r1 ≠ r2) :
    (putnam_2011_a4_matrix n r1) ⬝ᵥ (putnam_2011_a4_matrix n r2) =
      (((n - 2 : ℕ) : ℤ)) := by
  unfold putnam_2011_a4_matrix
  calc
    ((fun j : Fin n => if r1 = j then (0 : ℤ) else 1) ⬝ᵥ
        (fun j : Fin n => if r2 = j then (0 : ℤ) else 1))
        = ∑ x : Fin n, if r2 = x then (0 : ℤ) else if r1 = x then 0 else 1 := by
          simp [dotProduct]
    _ = (((Finset.univ.filter fun x : Fin n => r1 ≠ x ∧ r2 ≠ x).card : ℕ) : ℤ) := by
      calc
        (∑ x : Fin n, if r2 = x then (0 : ℤ) else if r1 = x then 0 else 1)
            = ∑ x : Fin n, if r1 ≠ x ∧ r2 ≠ x then (1 : ℤ) else 0 := by
              apply Finset.sum_congr rfl
              intro x _
              by_cases h1 : r1 = x <;> by_cases h2 : r2 = x <;> simp [h1, h2]
        _ = (((Finset.univ.filter fun x : Fin n => r1 ≠ x ∧ r2 ≠ x).card : ℕ) :
              ℤ) := by
          exact
            (Finset.sum_boole (R := ℤ) (fun x : Fin n => r1 ≠ x ∧ r2 ≠ x)
              Finset.univ)
    _ = (((n - 2 : ℕ) : ℤ)) := by rw [putnam_2011_a4_two_erased_card hne]

private lemma putnam_2011_a4_exists_of_odd {n : ℕ} (hodd : Odd n) :
    ∃ A : Matrix (Fin n) (Fin n) ℤ,
      (∀ r, Even ((A r) ⬝ᵥ (A r))) ∧
      Pairwise fun r1 r2 ↦ Odd ((A r1) ⬝ᵥ (A r2)) := by
  refine ⟨putnam_2011_a4_matrix n, ?_, ?_⟩
  · intro r
    rw [putnam_2011_a4_self_dot]
    have hnat : Even (n - 1) := Nat.Odd.sub_odd hodd (by norm_num : Odd 1)
    exact_mod_cast hnat
  · intro r1 r2 hne
    rw [putnam_2011_a4_off_dot hne]
    have h2 : 2 ≤ n := by
      have hcard : 1 < Fintype.card (Fin n) :=
        Fintype.one_lt_card_iff.mpr ⟨r1, r2, hne⟩
      rw [Fintype.card_fin] at hcard
      omega
    have hnat : Odd (n - 2) := Nat.Odd.sub_even h2 hodd (by norm_num : Even 2)
    exact_mod_cast hnat

private lemma putnam_2011_a4_no_even {n : ℕ} (npos : 0 < n) (hneven : Even n)
    (A : Matrix (Fin n) (Fin n) ℤ)
    (hA : (∀ r, Even ((A r) ⬝ᵥ (A r))) ∧
        Pairwise fun r1 r2 ↦ Odd ((A r1) ⬝ᵥ (A r2))) : False := by
  classical
  let row : Fin n → (Fin n → ZMod 2) := fun i j => (A i j : ZMod 2)
  have hdiag : ∀ i, row i ⬝ᵥ row i = 0 := by
    intro i
    simpa [row, putnam_2011_a4_cast_dot A i i] using
      putnam_2011_a4_zmod_two_int_even (hA.1 i)
  have hoff : ∀ {i j : Fin n}, i ≠ j → row i ⬝ᵥ row j = 1 := by
    intro i j hij
    simpa [row, putnam_2011_a4_cast_dot A i j] using
      putnam_2011_a4_zmod_two_int_odd (hA.2 hij)
  have hlin : LinearIndependent (ZMod 2) row := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    let total : ZMod 2 := ∑ k, g k
    have htotal_eq : ∀ i, total = g i := by
      intro i
      have hdot_zero : row i ⬝ᵥ (∑ k, g k • row k) = 0 := by
        rw [hg]
        simp
      have hsumdot : (∑ k, g k * (row i ⬝ᵥ row k)) = 0 := by
        simpa [dotProduct_sum] using hdot_zero
      have hrowdot : ∀ k, row i ⬝ᵥ row k = if k = i then 0 else 1 := by
        intro k
        by_cases hk : k = i
        · subst k
          simp [hdiag]
        · have hik : i ≠ k := fun h => hk h.symm
          simp [hk, hoff hik]
      have hsum : (∑ k, g k * (if k = i then (0 : ZMod 2) else 1)) = 0 := by
        simpa [hrowdot] using hsumdot
      have hif : (∑ x : Fin n, if x = i then (0 : ZMod 2) else g x) = 0 := by
        simpa using hsum
      have herase : (∑ x : Fin n, if x = i then (0 : ZMod 2) else g x) =
          ∑ x ∈ Finset.univ.erase i, g x := by
        calc
          (∑ x : Fin n, if x = i then (0 : ZMod 2) else g x)
              = ∑ x : Fin n, if x ≠ i then g x else 0 := by
                apply Finset.sum_congr rfl
                intro x _
                by_cases h : x = i <;> simp [h]
          _ = ∑ x ∈ Finset.univ.filter (fun x : Fin n => x ≠ i), g x := by
            rw [Finset.sum_filter]
          _ = ∑ x ∈ Finset.univ.erase i, g x := by
            congr 1
            ext x
            simp
      have herase_zero : (∑ x ∈ Finset.univ.erase i, g x) = 0 := by
        rwa [herase] at hif
      have hadd :=
        Finset.sum_erase_add (s := Finset.univ) (f := g) (a := i) (Finset.mem_univ i)
      rw [herase_zero, zero_add] at hadd
      exact hadd.symm
    have htotal_zero : total = 0 := by
      calc
        total = ∑ k : Fin n, total := by
          dsimp [total]
          apply Finset.sum_congr rfl
          intro k _
          exact (htotal_eq k).symm
        _ = 0 := by
          simp [Finset.sum_const, Fintype.card_fin, nsmul_eq_mul]
          rw [show (n : ZMod 2) = 0 by
            rw [CharP.cast_eq_zero_iff (ZMod 2) 2]
            simpa [even_iff_two_dvd] using hneven]
          simp
    exact (htotal_eq i).symm.trans htotal_zero
  let sumMap : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun v => ∑ j, v j
      map_add' := by intro x y; simp [Finset.sum_add_distrib]
      map_smul' := by intro a x; simp [Finset.mul_sum] }
  have hrow_mem : ∀ i, row i ∈ sumMap.ker := by
    intro i
    change sumMap (row i) = 0
    change (∑ j, row i j) = 0
    have hsq : row i ⬝ᵥ row i = ∑ j, row i j := by
      simp [dotProduct, putnam_2011_a4_zmod_two_mul_self]
    simpa [hsq] using hdiag i
  have hker_ne_top : sumMap.ker ≠ ⊤ := by
    intro htop
    let i0 : Fin n := ⟨0, npos⟩
    have hmem : Pi.single i0 (1 : ZMod 2) ∈ sumMap.ker := by
      rw [htop]
      trivial
    change sumMap (Pi.single i0 (1 : ZMod 2)) = 0 at hmem
    simp [sumMap, i0] at hmem
  let rowKer : Fin n → sumMap.ker := fun i => ⟨row i, hrow_mem i⟩
  have hlinKer : LinearIndependent (ZMod 2) rowKer := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hg' : (∑ j, g j • row j) = 0 := by
      have hcoerce := congrArg (fun x : sumMap.ker => (x : Fin n → ZMod 2)) hg
      simpa [rowKer] using hcoerce
    exact (Fintype.linearIndependent_iff.mp hlin) g hg' i
  have hcard : n ≤ Module.finrank (ZMod 2) sumMap.ker := by
    simpa [Fintype.card_fin] using hlinKer.fintype_card_le_finrank
  have hlt : Module.finrank (ZMod 2) sumMap.ker < n := by
    simpa [Module.finrank_fin_fun] using (Submodule.finrank_lt hker_ne_top)
  exact (not_lt_of_ge hcard) hlt
/--
For which positive integers $n$ is there an $n \times n$ matrix with integer entries such that every dot product of a row with itself is even, while every dot product of two different rows is odd?
-/
theorem putnam_2011_a4
    (nmat : ℕ → Prop)
    (hnmat : ∀ n, nmat n ↔
      ∃ A : Matrix (Fin n) (Fin n) ℤ,
        (∀ r, Even ((A r) ⬝ᵥ (A r))) ∧
        Pairwise fun r1 r2 ↦ Odd ((A r1) ⬝ᵥ (A r2)))
    (n : ℕ) (npos : 0 < n) :
    nmat n ↔ n ∈ putnam_2011_a4_solution :=
  by
  rw [putnam_2011_a4_solution]
  constructor
  · intro hn
    rcases (hnmat n).mp hn with ⟨A, hA⟩
    by_contra hnot
    exact putnam_2011_a4_no_even npos (Nat.not_odd_iff_even.mp hnot) A hA
  · intro hodd
    exact (hnmat n).mpr (putnam_2011_a4_exists_of_odd hodd)
