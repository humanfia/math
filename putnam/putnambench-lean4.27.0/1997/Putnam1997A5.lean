import Mathlib

open Filter Topology
open scoped BigOperators

abbrev putnam_1997_a5_solution : Prop := True
-- True

private lemma putnam_1997_a5_finite_pnat_le_real (R : ℝ) :
    ({a : ℕ+ | ((a : ℕ) : ℝ) ≤ R}).Finite := by
  obtain ⟨K, hK⟩ := exists_nat_ge R
  refine Set.Finite.of_finite_image (f := fun a : ℕ+ => (a : ℕ)) ?_ ?_
  · exact (Set.finite_le_nat K).subset (by
      rintro n ⟨a, ha, rfl⟩
      exact_mod_cast ha.trans hK)
  · intro a _ b _ h
    exact PNat.coe_injective h

private lemma putnam_1997_a5_egyptian_finite :
    ∀ n : ℕ, ∀ L : ℕ+, ∀ r : ℝ,
      ({t : Fin n → ℕ+ |
          (∀ i : Fin n, L ≤ t i) ∧
          (∑ i : Fin n, (1 : ℝ) / (t i) = r)} : Set (Fin n → ℕ+)).Finite := by
  intro n
  induction n with
  | zero =>
      intro L r
      exact Set.toFinite _
  | succ n ih =>
      intro L r
      classical
      by_cases hr : 0 < r
      · let J : Set (Fin (n + 1) × ℕ+) :=
          {ja | L ≤ ja.2 ∧ ((ja.2 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) / r}
        have hJ : J.Finite := by
          have hA : ({a : ℕ+ | ((a : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) / r}).Finite :=
            putnam_1997_a5_finite_pnat_le_real (((n + 1 : ℕ) : ℝ) / r)
          have hprod : (Set.univ ×ˢ ({a : ℕ+ | ((a : ℕ) : ℝ) ≤
              ((n + 1 : ℕ) : ℝ) / r}) : Set (Fin (n + 1) × ℕ+)).Finite :=
            (Set.toFinite (Set.univ : Set (Fin (n + 1)))).prod hA
          exact hprod.subset (by
            rintro ⟨j, a⟩ hja
            exact ⟨trivial, hja.2⟩)
        have hUnion :
            (⋃ ja ∈ J,
              (fun u : Fin n → ℕ+ =>
                  Fin.insertNth (α := fun _ : Fin (n + 1) => ℕ+) ja.1 ja.2
                    (fun i => u i)) ''
                ({u : Fin n → ℕ+ |
                  (∀ i : Fin n, ja.2 ≤ u i) ∧
                  (∑ i : Fin n, (1 : ℝ) / (u i) =
                    r - (1 : ℝ) / ja.2)} : Set (Fin n → ℕ+))).Finite := by
          refine hJ.biUnion ?_
          intro ja hja
          exact (ih ja.2 (r - (1 : ℝ) / ja.2)).image
            (fun u : Fin n → ℕ+ =>
              Fin.insertNth (α := fun _ : Fin (n + 1) => ℕ+) ja.1 ja.2
                (fun i => u i))
        refine hUnion.subset ?_
        intro t ht
        obtain ⟨j, _hjmem, hjmin⟩ :=
          Finset.exists_min_image (Finset.univ : Finset (Fin (n + 1))) (fun i => t i)
            (by simp)
        have hmin : ∀ i : Fin (n + 1), t j ≤ t i := by
          intro i
          exact hjmin i (by simp)
        have hterm_le : ∀ i : Fin (n + 1), (1 : ℝ) / (t i) ≤ (1 : ℝ) / (t j) := by
          intro i
          have hpos : (0 : ℝ) < (t j) := by positivity
          have hle : ((t j : ℕ) : ℝ) ≤ (t i : ℕ) := by exact_mod_cast hmin i
          exact one_div_le_one_div_of_le hpos hle
        have hsum_le :
            (∑ i : Fin (n + 1), (1 : ℝ) / (t i)) ≤
              ∑ i : Fin (n + 1), (1 : ℝ) / (t j) :=
          Finset.sum_le_sum fun i _ => hterm_le i
        have hconst :
            (∑ i : Fin (n + 1), (1 : ℝ) / (t j)) =
              ((n + 1 : ℕ) : ℝ) / (t j) := by
          simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
        have hr_le : r ≤ ((n + 1 : ℕ) : ℝ) / (t j) := by
          calc
            r = ∑ i : Fin (n + 1), (1 : ℝ) / (t i) := ht.2.symm
            _ ≤ ∑ i : Fin (n + 1), (1 : ℝ) / (t j) := hsum_le
            _ = ((n + 1 : ℕ) : ℝ) / (t j) := hconst
        have hj_upper : ((t j : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) / r := by
          have hposj : (0 : ℝ) < (t j) := by positivity
          have hmul : r * ((t j : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
            rwa [le_div_iff₀ hposj] at hr_le
          rw [le_div_iff₀ hr]
          nlinarith
        let u : Fin n → ℕ+ := fun i => t (j.succAbove i)
        have hu_lower : ∀ i : Fin n, t j ≤ u i := by
          intro i
          exact hmin (j.succAbove i)
        have hu_sum :
            (∑ i : Fin n, (1 : ℝ) / (u i)) = r - (1 : ℝ) / (t j) := by
          have hsplit := Fin.sum_univ_succAbove
            (fun i : Fin (n + 1) => (1 : ℝ) / (t i)) j
          dsimp [u]
          linarith [hsplit, ht.2]
        refine Set.mem_iUnion.2 ⟨(j, t j), ?_⟩
        refine Set.mem_iUnion.2 ⟨⟨ht.1 j, hj_upper⟩, ?_⟩
        refine ⟨u, ⟨hu_lower, hu_sum⟩, ?_⟩
        exact ((Fin.eq_insertNth_iff
          (p := j) (a := t j) (f := fun i : Fin n => u i) (g := t)).2 ⟨rfl, rfl⟩).symm
      · refine (Set.finite_empty).subset ?_
        intro t ht
        exfalso
        have hsum_pos : 0 < ∑ i : Fin (n + 1), (1 : ℝ) / (t i) := by
          have hsingle :
              (1 : ℝ) / (t (0 : Fin (n + 1))) ≤
                ∑ i : Fin (n + 1), (1 : ℝ) / (t i) := by
            simpa using
              (Finset.single_le_sum
                (s := (Finset.univ : Finset (Fin (n + 1))))
                (f := fun i : Fin (n + 1) => (1 : ℝ) / (t i))
                (a := (0 : Fin (n + 1)))
                (by
                  intro i _
                  positivity)
                (Finset.mem_univ _))
          exact lt_of_lt_of_le (by positivity) hsingle
        have : 0 < r := by
          rw [ht.2] at hsum_pos
          exact hsum_pos
        exact hr this

private lemma putnam_1997_a5_odd_ncard_fixed_iff
    {α : Type*} [DecidableEq α] {s : Set α} (hs : s.Finite)
    (τ : α → α) (hττ : Function.Involutive τ)
    (hτs : ∀ x ∈ s, τ x ∈ s) :
    Odd s.ncard ↔ Odd ({x | x ∈ s ∧ τ x = x} : Set α).ncard := by
  classical
  let sf : Finset α := hs.toFinset
  let fixed : Finset α := sf.filter fun x => τ x = x
  let moved : Finset α := sf.filter fun x => τ x ≠ x
  have hmoved_even : Even moved.card := by
    have hsum_zero : (∑ x ∈ moved, (1 : ZMod 2)) = 0 := by
      refine Finset.sum_involution
        (s := moved) (f := fun _ : α => (1 : ZMod 2))
        (g := fun x _ => τ x) ?hg1 ?hg3 ?gmem ?hg4
      · intro x hx
        change ((1 : ZMod 2) + 1) = 0
        decide
      · intro x hx _
        exact (Finset.mem_filter.mp hx).2
      · intro x hx
        rcases Finset.mem_filter.mp hx with ⟨hxsf, hxmove⟩
        refine Finset.mem_filter.mpr ⟨?_, ?_⟩
        · exact (Set.Finite.mem_toFinset hs).2
            (hτs x ((Set.Finite.mem_toFinset hs).1 hxsf))
        · intro hfix
          have : x = τ x := by
            simpa [hττ x] using hfix
          exact hxmove this.symm
      · intro x hx
        exact hττ x
    have hcard_zmod : ((moved.card : ℕ) : ZMod 2) = 0 := by
      rw [Finset.cast_card]
      exact hsum_zero
    exact (even_iff_two_dvd).2
      ((ZMod.natCast_eq_zero_iff moved.card 2).1 hcard_zmod)
  have hsplit : fixed.card + moved.card = sf.card := by
    simpa [fixed, moved] using
      (Finset.card_filter_add_card_filter_not
        (s := sf) (p := fun x : α => τ x = x))
  have hfixed_finite : ({x | x ∈ s ∧ τ x = x} : Set α).Finite :=
    hs.subset (by
      intro x hx
      exact hx.1)
  have hs_card : s.ncard = sf.card := by
    simpa [sf] using Set.ncard_eq_toFinset_card s hs
  have hfixed_toFinset : hfixed_finite.toFinset = fixed := by
    ext x
    simp [fixed, sf, Set.Finite.mem_toFinset]
  have hfixed_card :
      ({x | x ∈ s ∧ τ x = x} : Set α).ncard = fixed.card := by
    rw [Set.ncard_eq_toFinset_card _ hfixed_finite, hfixed_toFinset]
  have hodd_finset : Odd sf.card ↔ Odd fixed.card := by
    constructor
    · intro hodd
      exact ((Nat.odd_add).1 (by simpa [hsplit] using hodd)).mpr hmoved_even
    · intro hodd
      rw [← hsplit]
      exact (Nat.odd_add).2 ⟨fun _ => hmoved_even, fun _ => hodd⟩
  rw [hs_card, hfixed_card]
  exact hodd_finset

private def putnam_1997_a5_tau₁ (t : Fin 10 → ℕ+) : Fin 10 → ℕ+ :=
  ![t 1, t 0, t 3, t 2, t 5, t 4, t 7, t 6, t 9, t 8]

private def putnam_1997_a5_tau₂ (t : Fin 10 → ℕ+) : Fin 10 → ℕ+ :=
  ![t 2, t 3, t 0, t 1, t 6, t 7, t 4, t 5, t 8, t 9]

private def putnam_1997_a5_tau₃ (t : Fin 10 → ℕ+) : Fin 10 → ℕ+ :=
  ![t 4, t 5, t 6, t 7, t 0, t 1, t 2, t 3, t 8, t 9]

private lemma putnam_1997_a5_tau₁_involutive :
    Function.Involutive putnam_1997_a5_tau₁ := by
  intro t
  ext i
  fin_cases i <;> rfl

private lemma putnam_1997_a5_tau₂_involutive :
    Function.Involutive putnam_1997_a5_tau₂ := by
  intro t
  ext i
  fin_cases i <;> rfl

private lemma putnam_1997_a5_tau₃_involutive :
    Function.Involutive putnam_1997_a5_tau₃ := by
  intro t
  ext i
  fin_cases i <;> rfl

private lemma putnam_1997_a5_tau₁_sum (t : Fin 10 → ℕ+) :
    (∑ i : Fin 10, (1 : ℝ) / (putnam_1997_a5_tau₁ t i)) =
      ∑ i : Fin 10, (1 : ℝ) / (t i) := by
  simp [Fin.sum_univ_succ, putnam_1997_a5_tau₁]
  abel

private lemma putnam_1997_a5_tau₂_sum (t : Fin 10 → ℕ+) :
    (∑ i : Fin 10, (1 : ℝ) / (putnam_1997_a5_tau₂ t i)) =
      ∑ i : Fin 10, (1 : ℝ) / (t i) := by
  simp [Fin.sum_univ_succ, putnam_1997_a5_tau₂]
  abel

private lemma putnam_1997_a5_tau₃_sum (t : Fin 10 → ℕ+) :
    (∑ i : Fin 10, (1 : ℝ) / (putnam_1997_a5_tau₃ t i)) =
      ∑ i : Fin 10, (1 : ℝ) / (t i) := by
  simp [Fin.sum_univ_succ, putnam_1997_a5_tau₃]
  abel

private def putnam_1997_a5_tuple (x y : ℕ+) : Fin 10 → ℕ+ :=
  ![x, x, x, x, x, x, x, x, y, y]

private lemma putnam_1997_a5_tuple_sum (x y : ℕ+) :
    (∑ i : Fin 10, (1 : ℝ) / (putnam_1997_a5_tuple x y i)) =
      (8 : ℝ) / x + (2 : ℝ) / y := by
  simp [Fin.sum_univ_succ, putnam_1997_a5_tuple]
  ring_nf

private def putnam_1997_a5_final_tuple : Fin 5 → Fin 10 → ℕ+ :=
  ![putnam_1997_a5_tuple 9 18, putnam_1997_a5_tuple 10 10,
    putnam_1997_a5_tuple 12 6, putnam_1997_a5_tuple 16 4,
    putnam_1997_a5_tuple 24 3]

private lemma putnam_1997_a5_final_tuple_injective :
    Function.Injective putnam_1997_a5_final_tuple := by
  intro a b h
  fin_cases a <;> fin_cases b <;>
    first
    | rfl
    | exfalso
      have h0 := congr_fun h (0 : Fin 10)
      norm_num [putnam_1997_a5_final_tuple, putnam_1997_a5_tuple] at h0

private def putnam_1997_a5_baseSet : Set (Fin 10 → ℕ+) :=
  {t | ∑ i : Fin 10, (1 : ℝ) / (t i) = 1}

private def putnam_1997_a5_pairFixed (t : Fin 10 → ℕ+) : Prop :=
  t 1 = t 0 ∧ t 3 = t 2 ∧ t 5 = t 4 ∧ t 7 = t 6 ∧ t 9 = t 8

private def putnam_1997_a5_quadFixed (t : Fin 10 → ℕ+) : Prop :=
  t 1 = t 0 ∧ t 2 = t 0 ∧ t 3 = t 0 ∧
    t 5 = t 4 ∧ t 6 = t 4 ∧ t 7 = t 4 ∧ t 9 = t 8

private def putnam_1997_a5_blockFixed (t : Fin 10 → ℕ+) : Prop :=
  t 1 = t 0 ∧ t 2 = t 0 ∧ t 3 = t 0 ∧ t 4 = t 0 ∧
    t 5 = t 0 ∧ t 6 = t 0 ∧ t 7 = t 0 ∧ t 9 = t 8

private def putnam_1997_a5_pairSet : Set (Fin 10 → ℕ+) :=
  {t | t ∈ putnam_1997_a5_baseSet ∧ putnam_1997_a5_pairFixed t}

private def putnam_1997_a5_quadSet : Set (Fin 10 → ℕ+) :=
  {t | t ∈ putnam_1997_a5_baseSet ∧ putnam_1997_a5_quadFixed t}

private def putnam_1997_a5_blockSet : Set (Fin 10 → ℕ+) :=
  {t | t ∈ putnam_1997_a5_baseSet ∧ putnam_1997_a5_blockFixed t}

private lemma putnam_1997_a5_fixed₁_eq_pairSet :
    ({t | t ∈ putnam_1997_a5_baseSet ∧ putnam_1997_a5_tau₁ t = t} :
        Set (Fin 10 → ℕ+)) = putnam_1997_a5_pairSet := by
  ext t
  constructor
  · rintro ⟨hsum, hfix⟩
    have h10 : t 1 = t 0 := by
      simpa [putnam_1997_a5_tau₁] using congr_fun hfix (0 : Fin 10)
    have h32 : t 3 = t 2 := by
      simpa [putnam_1997_a5_tau₁] using congr_fun hfix (2 : Fin 10)
    have h54 : t 5 = t 4 := by
      simpa [putnam_1997_a5_tau₁] using congr_fun hfix (4 : Fin 10)
    have h76 : t 7 = t 6 := by
      simpa [putnam_1997_a5_tau₁] using congr_fun hfix (6 : Fin 10)
    have h98 : t 9 = t 8 := by
      simpa [putnam_1997_a5_tau₁] using congr_fun hfix (8 : Fin 10)
    exact ⟨hsum, h10, h32, h54, h76, h98⟩
  · rintro ⟨hsum, h10, h32, h54, h76, h98⟩
    refine ⟨hsum, ?_⟩
    ext i
    fin_cases i <;> simp [putnam_1997_a5_tau₁, h10, h32, h54, h76, h98]

private lemma putnam_1997_a5_fixed₂_eq_quadSet :
    ({t | t ∈ putnam_1997_a5_pairSet ∧ putnam_1997_a5_tau₂ t = t} :
        Set (Fin 10 → ℕ+)) = putnam_1997_a5_quadSet := by
  ext t
  constructor
  · rintro ⟨⟨hsum, h10, h32, h54, h76, h98⟩, hfix⟩
    have h20 : t 2 = t 0 := by
      simpa [putnam_1997_a5_tau₂] using congr_fun hfix (0 : Fin 10)
    have h64 : t 6 = t 4 := by
      simpa [putnam_1997_a5_tau₂] using congr_fun hfix (4 : Fin 10)
    exact ⟨hsum, h10, h20, h32.trans h20, h54, h64, h76.trans h64, h98⟩
  · rintro ⟨hsum, h10, h20, h30, h54, h64, h74, h98⟩
    refine ⟨?_, ?_⟩
    · exact ⟨hsum, h10, h30.trans h20.symm, h54, h74.trans h64.symm, h98⟩
    · ext i
      fin_cases i <;>
        simp [putnam_1997_a5_tau₂, h10, h20, h30, h54, h64, h74, h98]

private lemma putnam_1997_a5_fixed₃_eq_blockSet :
    ({t | t ∈ putnam_1997_a5_quadSet ∧ putnam_1997_a5_tau₃ t = t} :
        Set (Fin 10 → ℕ+)) = putnam_1997_a5_blockSet := by
  ext t
  constructor
  · rintro ⟨⟨hsum, h10, h20, h30, h54, h64, h74, h98⟩, hfix⟩
    have h40 : t 4 = t 0 := by
      simpa [putnam_1997_a5_tau₃] using congr_fun hfix (0 : Fin 10)
    exact ⟨hsum, h10, h20, h30, h40, h54.trans h40, h64.trans h40,
      h74.trans h40, h98⟩
  · rintro ⟨hsum, h10, h20, h30, h40, h50, h60, h70, h98⟩
    refine ⟨?_, ?_⟩
    · exact ⟨hsum, h10, h20, h30, h50.trans h40.symm,
        h60.trans h40.symm, h70.trans h40.symm, h98⟩
    · ext i
      fin_cases i <;>
        simp [putnam_1997_a5_tau₃, h10, h20, h30, h40, h50, h60, h70, h98]

private lemma putnam_1997_a5_pair_classify (x y : ℕ+)
    (h : (8 : ℝ) / x + (2 : ℝ) / y = 1) :
    (x = 9 ∧ y = 18) ∨ (x = 10 ∧ y = 10) ∨ (x = 12 ∧ y = 6) ∨
      (x = 16 ∧ y = 4) ∨ (x = 24 ∧ y = 3) := by
  have hxpos : (0 : ℝ) < x := by positivity
  have hypos : (0 : ℝ) < y := by positivity
  have hmul := congrArg (fun z : ℝ => z * x * y) h
  field_simp [hxpos.ne', hypos.ne'] at hmul
  ring_nf at hmul
  have hnat : (y : ℕ) * 8 + (x : ℕ) * 2 = (y : ℕ) * (x : ℕ) := by
    exact_mod_cast hmul
  have hZ : (y : ℤ) * 8 + (x : ℤ) * 2 = (y : ℤ) * (x : ℤ) := by
    exact_mod_cast hnat
  have hfac : ((x : ℤ) - 8) * ((y : ℤ) - 2) = 16 := by
    nlinarith
  have hxZpos : (0 : ℤ) < (x : ℤ) := by exact_mod_cast x.2
  have hyZpos : (0 : ℤ) < (y : ℤ) := by exact_mod_cast y.2
  have hxsub_pos : (0 : ℤ) < (x : ℤ) - 8 := by
    have hprod : 0 < ((x : ℤ) - 8) * (y : ℤ) := by nlinarith
    exact (mul_pos_iff_of_pos_right hyZpos).1 hprod
  have hysub_pos : (0 : ℤ) < (y : ℤ) - 2 := by
    have hprod : 0 < (x : ℤ) * ((y : ℤ) - 2) := by nlinarith
    exact (mul_pos_iff_of_pos_left hxZpos).1 hprod
  have hxlo : 9 ≤ (x : ℕ) := by omega
  have hylo : 3 ≤ (y : ℕ) := by omega
  have hxhi : (x : ℕ) ≤ 24 := by
    have : (x : ℤ) - 8 ≤ 16 := by nlinarith
    omega
  have hyhi : (y : ℕ) ≤ 18 := by
    have : (y : ℤ) - 2 ≤ 16 := by nlinarith
    omega
  interval_cases hxv : (x : ℕ) <;> interval_cases hyv : (y : ℕ) <;> try omega
  · exact Or.inl ⟨PNat.eq hxv, PNat.eq hyv⟩
  · exact Or.inr (Or.inl ⟨PNat.eq hxv, PNat.eq hyv⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨PNat.eq hxv, PNat.eq hyv⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨PNat.eq hxv, PNat.eq hyv⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨PNat.eq hxv, PNat.eq hyv⟩)))

private lemma putnam_1997_a5_blockSet_ncard :
    putnam_1997_a5_blockSet.ncard = 5 := by
  refine Set.ncard_eq_of_bijective
    (s := putnam_1997_a5_blockSet) (n := 5)
    (fun i hi => putnam_1997_a5_final_tuple ⟨i, hi⟩) ?surj ?mem ?inj
  · intro t ht
    rcases ht with ⟨hsum, h10, h20, h30, h40, h50, h60, h70, h98⟩
    change (∑ i : Fin 10, (1 : ℝ) / (t i)) = 1 at hsum
    have ht_eq : t = putnam_1997_a5_tuple (t 0) (t 8) := by
      ext i
      fin_cases i <;>
        simp [putnam_1997_a5_tuple, h10, h20, h30, h40, h50, h60, h70, h98]
    have hxy : (8 : ℝ) / (t 0) + (2 : ℝ) / (t 8) = 1 := by
      rw [ht_eq] at hsum
      rw [putnam_1997_a5_tuple_sum] at hsum
      exact hsum
    rcases putnam_1997_a5_pair_classify (t 0) (t 8) hxy with
      ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact ⟨0, by norm_num, by rw [ht_eq, hx, hy]; rfl⟩
    · exact ⟨1, by norm_num, by rw [ht_eq, hx, hy]; rfl⟩
    · exact ⟨2, by norm_num, by rw [ht_eq, hx, hy]; rfl⟩
    · exact ⟨3, by norm_num, by rw [ht_eq, hx, hy]; rfl⟩
    · exact ⟨4, by norm_num, by rw [ht_eq, hx, hy]; rfl⟩
  · intro i hi
    interval_cases i <;>
      simp [putnam_1997_a5_blockSet, putnam_1997_a5_baseSet,
        putnam_1997_a5_blockFixed, putnam_1997_a5_final_tuple,
        putnam_1997_a5_tuple, Fin.sum_univ_succ] <;>
      norm_num
  · intro i j hi hj h
    have hfin : (⟨i, hi⟩ : Fin 5) = ⟨j, hj⟩ :=
      putnam_1997_a5_final_tuple_injective h
    simpa using congrArg Fin.val hfin
/--
Let $N_n$ denote the number of ordered $n$-tuples of positive integers $(a_1,a_2,\ldots,a_n)$ such that $1/a_1 + 1/a_2 +\ldots + 1/a_n=1$.  Determine whether $N_{10}$ is even or odd.
-/
theorem putnam_1997_a5
(N : (n : ℕ+) → Set (Fin n → ℕ+))
(hN : N = fun (n : ℕ+) => {t : Fin n → ℕ+ | (∑ i : Fin n, (1 : ℝ)/(t i) = 1) })
: Odd (N 10).ncard ↔ putnam_1997_a5_solution :=
by
  classical
  rw [hN]
  change Odd putnam_1997_a5_baseSet.ncard ↔ True
  have hbase_finite : putnam_1997_a5_baseSet.Finite := by
    have hfinite :=
      putnam_1997_a5_egyptian_finite 10 (1 : ℕ+) (1 : ℝ)
    exact hfinite.subset (by
      intro t ht
      exact ⟨by
        intro i
        change (1 : ℕ) ≤ (t i : ℕ)
        exact (t i).2, ht⟩)
  have hpair_finite : putnam_1997_a5_pairSet.Finite :=
    hbase_finite.subset (by
      intro t ht
      exact ht.1)
  have hquad_finite : putnam_1997_a5_quadSet.Finite :=
    hbase_finite.subset (by
      intro t ht
      exact ht.1)
  have h₁ : Odd putnam_1997_a5_baseSet.ncard ↔
      Odd putnam_1997_a5_pairSet.ncard := by
    simpa [putnam_1997_a5_fixed₁_eq_pairSet] using
      (putnam_1997_a5_odd_ncard_fixed_iff hbase_finite
        putnam_1997_a5_tau₁ putnam_1997_a5_tau₁_involutive
        (by
          intro t ht
          change (∑ i : Fin 10, (1 : ℝ) / (putnam_1997_a5_tau₁ t i)) = 1
          change (∑ i : Fin 10, (1 : ℝ) / (t i)) = 1 at ht
          rw [putnam_1997_a5_tau₁_sum]
          exact ht))
  have h₂ : Odd putnam_1997_a5_pairSet.ncard ↔
      Odd putnam_1997_a5_quadSet.ncard := by
    simpa [putnam_1997_a5_fixed₂_eq_quadSet] using
      (putnam_1997_a5_odd_ncard_fixed_iff hpair_finite
        putnam_1997_a5_tau₂ putnam_1997_a5_tau₂_involutive
        (by
          intro t ht
          rcases ht with ⟨hsum, h10, h32, h54, h76, h98⟩
          change (∑ i : Fin 10, (1 : ℝ) / (t i)) = 1 at hsum
          refine ⟨?_, ?_⟩
          · change (∑ i : Fin 10, (1 : ℝ) / (putnam_1997_a5_tau₂ t i)) = 1
            rw [putnam_1997_a5_tau₂_sum]
            exact hsum
          · simp [putnam_1997_a5_pairFixed, putnam_1997_a5_tau₂,
              h10, h32, h54, h76, h98]))
  have h₃ : Odd putnam_1997_a5_quadSet.ncard ↔
      Odd putnam_1997_a5_blockSet.ncard := by
    simpa [putnam_1997_a5_fixed₃_eq_blockSet] using
      (putnam_1997_a5_odd_ncard_fixed_iff hquad_finite
        putnam_1997_a5_tau₃ putnam_1997_a5_tau₃_involutive
        (by
          intro t ht
          rcases ht with ⟨hsum, h10, h20, h30, h54, h64, h74, h98⟩
          change (∑ i : Fin 10, (1 : ℝ) / (t i)) = 1 at hsum
          refine ⟨?_, ?_⟩
          · change (∑ i : Fin 10, (1 : ℝ) / (putnam_1997_a5_tau₃ t i)) = 1
            rw [putnam_1997_a5_tau₃_sum]
            exact hsum
          · simp [putnam_1997_a5_quadFixed, putnam_1997_a5_tau₃,
              h10, h20, h30, h54, h64, h74, h98]))
  have hblock_odd : Odd putnam_1997_a5_blockSet.ncard := by
    rw [putnam_1997_a5_blockSet_ncard]
    norm_num
  have hbase_odd : Odd putnam_1997_a5_baseSet.ncard :=
    h₁.mpr (h₂.mpr (h₃.mpr hblock_odd))
  exact ⟨fun _ => trivial, fun _ => hbase_odd⟩
